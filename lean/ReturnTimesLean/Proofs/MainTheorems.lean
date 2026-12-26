-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Proofs.Theorem13Part2
public import ReturnTimesLean.Proofs.BoundedHKOrders
public import ReturnTimesLean.Proofs.Holder
public import ReturnTimesLean.Proofs.Truncation
public import ReturnTimesLean.Proofs.CenteredTail
import ReturnTimesLean.Infra.Birkhoff

/-!
# Main Theorems of the paper (`Theorems 1.1, 1.2, 1.3(1), 1.3(2)` and `Corollary 1.4`)

All statements live on the paper's real mathematical objects (`orbitStep`, `intIter`, `cesaro`,
non-circular cube-measure `hostKraFactor` and `hostKraFactorGeneral`, real Lie-group nilmanifolds
and nilsequences `IsNilsequenceOfStep` / `IsNilsequence`), parameterized by the typed
`PublishedInputs` record (zero extra-kernel postulates, no main theorem assumed; see
`PublishedInputs.lean` for per-field provenance).
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter Topology Finset
open scoped ENNReal

/-! ### Helper lemmas on nilsequence boundedness -/

private lemma isBasicNilsequence_bdd {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖v n‖ ≤ U := by
  rcases hv with ⟨_, M, ψ, hψ⟩
  obtain ⟨U, hU⟩ := (isCompact_range ψ.continuous).isBounded.exists_pos_norm_le
  refine ⟨U, le_of_lt hU.1, fun n => ?_⟩
  rw [hψ n]
  exact hU.2 _ ⟨_, rfl⟩

private lemma isNilsequenceOfStep_bdd {q : ℕ} {u : ℤ → ℂ} (hu : IsNilsequenceOfStep q u) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖u n‖ ≤ U := by
  unfold IsNilsequenceOfStep at hu
  split_ifs at hu with hq
  · rcases hu with ⟨c, hc⟩
    exact ⟨‖c‖, norm_nonneg c, fun n => by rw [hc n]⟩
  · obtain ⟨v, hv, huv⟩ := hu 1 zero_lt_one
    obtain ⟨U, hU0, hU⟩ := isBasicNilsequence_bdd hv
    refine ⟨U + 1, by linarith, fun n => ?_⟩
    have h1 : ‖u n‖ ≤ ‖u n - v n‖ + ‖v n‖ := by
      simpa using norm_add_le (u n - v n) (v n)
    linarith [huv n, hU n]

private lemma isNilsequence_bdd {u : ℤ → ℂ} (hu : IsNilsequence u) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖u n‖ ≤ U := by
  rcases hu with ⟨q, hq⟩
  exact isNilsequenceOfStep_bdd hq

private lemma cesaro_congr {𝕜 : Type*} [DivisionRing 𝕜] (N : ℕ) {F₁ F₂ : ℕ → 𝕜}
    (h : ∀ n, F₁ n = F₂ n) : cesaro N F₁ = cesaro N F₂ := by
  unfold cesaro
  congr 1
  exact Finset.sum_congr rfl fun n _ => h n

/-! ### Part 1: Shared stage-advancement engine for Theorems 1.1 and 1.2 (§6.2) -/

private structure ReturnStageState (usedBudget : ENNReal) (w : ℕ → ℂ) where
  O : OrbitSpace
  hO : AdmissibleOrbit O
  G : ℕ → C(O.Space, ℂ)
  c : ℂ
  numLp : ℕ
  numInf : ℕ
  p : Fin numLp → ℝ
  hp : ∀ s, 1 ≤ p s
  hbudget : ∑ s : Fin numLp, ENNReal.ofReal (1 / p s) ≤ usedBudget
  f : Fin numLp → ℕ → ℂ
  g : Fin numLp → ℕ → ℕ → ℂ
  hgf : ∀ s R n, ‖g s R n‖ ≤ ‖f s n‖
  h : Fin numInf → ℕ → ℂ
  C : Fin numInf → ℝ
  hC : ∀ t, 0 ≤ C t
  hh : ∀ t n, ‖h t n‖ ≤ C t
  hw : ∀ n : ℕ, w n = c * (∏ s : Fin numLp, f s n) * (∏ t : Fin numInf, h t n)
  hG : ∀ (R : ℕ) (n : ℕ),
    c * G R (O.point (n : ℤ)) = c * (∏ s : Fin numLp, g s R n) * (∏ t : Fin numInf, h t n)
  M : Fin numLp → ℝ
  hM_nonneg : ∀ s, 0 ≤ M s
  hM : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖f s n‖ ^ p s)) atTop (𝓝 (M s))
  δ : Fin numLp → ℕ → ℝ
  hδ_nonneg : ∀ s R, 0 ≤ δ s R
  hδ : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖f s n - g s R n‖ ^ p s)) atTop (𝓝 (δ s R))
  hδ0 : ∀ s, Tendsto (δ s) atTop (𝓝 0)

private noncomputable def empty_return_stage (hPub : PublishedInputs) :
    ReturnStageState 0 (fun _ => 1) where
  O := emptyOrbit
  hO := emptyOrbit_admissible hPub
  G := fun _ => ⟨fun _ => 1, continuous_const⟩
  c := 1
  numLp := 0
  numInf := 0
  p := Fin.elim0
  hp := fun s => Fin.elim0 s
  hbudget := by simp
  f := Fin.elim0
  g := Fin.elim0
  hgf := fun s => Fin.elim0 s
  h := Fin.elim0
  C := Fin.elim0
  hC := fun t => Fin.elim0 t
  hh := fun t => Fin.elim0 t
  hw := fun _ => by simp
  hG := fun _ _ => by simp
  M := Fin.elim0
  hM_nonneg := fun s => Fin.elim0 s
  hM := fun s => Fin.elim0 s
  δ := Fin.elim0
  hδ_nonneg := fun s => Fin.elim0 s
  hδ := fun s => Fin.elim0 s
  hδ0 := fun s => Fin.elim0 s

private theorem finish_return_stage {usedBudget : ENNReal} {w : ℕ → ℂ}
    (S : ReturnStageState usedBudget w) (hused : usedBudget ≤ 1)
    (u : ℤ → ℂ) (hu : IsNilsequence u) :
    ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * w n)) atTop (𝓝 L) := by
  obtain ⟨U, hU0, hU⟩ := isNilsequence_bdd hu
  let A : ℕ → ℂ := fun N => cesaro N (fun n : ℕ => u n * w n)
  let B : ℕ → ℕ → ℂ := fun R N => cesaro N (fun n : ℕ => u n * (S.c * S.G R (S.O.point n)))
  let ε : ℕ → ℝ := fun R =>
    (U * ‖S.c‖) * (∏ t : Fin S.numInf, S.C t) *
      ∑ s₀ : Fin S.numLp, (S.δ s₀ R) ^ (1 / S.p s₀) *
        ∏ s ∈ Finset.univ.erase s₀, (S.M s) ^ (1 / S.p s)
  have hB : ∀ R, ∃ L, Tendsto (B R) atTop (𝓝 L) := by
    intro R
    let FR : C(S.O.Space, ℂ) := S.c • S.G R
    have hAd := (S.hO 1 Nat.one_pos 0).1 FR u hu
    rcases hAd with ⟨L, hL⟩
    refine ⟨L, hL.congr fun N => ?_⟩
    refine cesaro_congr N fun n => ?_
    simp [FR]
  have hsum_real : ∑ s : Fin S.numLp, 1 / S.p s ≤ 1 := by
    have h1 : ENNReal.ofReal (∑ s : Fin S.numLp, 1 / S.p s) ≤ 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact S.hbudget.trans hused
      · intro s _
        have := S.hp s
        positivity
    exact ENNReal.ofReal_le_one.mp h1
  have hbound : ∀ R, ∀ δ > 0, ∀ᶠ N in atTop, ‖A N - B R N‖ ≤ ε R + δ := by
    intro R δ hδpos
    let limF : ℕ → ℝ := fun N =>
      (U * ‖S.c‖) * (∏ t : Fin S.numInf, S.C t) *
        ∑ s₀ : Fin S.numLp, (cesaro N (fun n => ‖S.f s₀ n - S.g s₀ R n‖ ^ S.p s₀)) ^ (1 / S.p s₀) *
          ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖S.f s n‖ ^ S.p s)) ^ (1 / S.p s)
    have hlimF : Tendsto limF atTop (𝓝 (ε R)) := by
      refine Tendsto.const_mul _ ?_
      refine tendsto_finset_sum _ fun s₀ _ => ?_
      refine Tendsto.mul ?_ ?_
      · refine Tendsto.rpow_const (S.hδ s₀ R) ?_
        right; have := S.hp s₀; positivity
      · refine tendsto_finset_prod _ fun s _ => ?_
        refine Tendsto.rpow_const (S.hM s) ?_
        right; have := S.hp s; positivity
    have hEv : ∀ᶠ N in atTop, limF N < ε R + δ :=
      hlimF.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hEv, eventually_gt_atTop 0] with N hNlt hNpos
    have htel := holder_telescope_proof N hNpos
      (fun n => u n * S.c) (U * ‖S.c‖)
      (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hU n) (norm_nonneg _))
      S.f (fun s => S.g s R) (fun s n => S.hgf s R n)
      S.h S.C S.hh S.p S.hp hsum_real
    have hAeq : A N = cesaro N (fun n => (u n * S.c) * (∏ s, S.f s n) * ∏ t, S.h t n) := by
      refine cesaro_congr N fun n => ?_
      rw [S.hw n]; ring
    have hBeq : B R N = cesaro N (fun n => (u n * S.c) * (∏ s, S.g s R n) * ∏ t, S.h t n) := by
      refine cesaro_congr N fun n => ?_
      rw [S.hG R n]; ring
    rw [hAeq, hBeq]
    exact htel.trans (le_of_lt hNlt)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    suffices Tendsto (fun R => ∑ s₀ : Fin S.numLp, (S.δ s₀ R) ^ (1 / S.p s₀) *
        ∏ s ∈ Finset.univ.erase s₀, (S.M s) ^ (1 / S.p s)) atTop (𝓝 0) by
      simpa [ε] using this.const_mul ((U * ‖S.c‖) * ∏ t : Fin S.numInf, S.C t)
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin S.numLp)))]
    refine tendsto_finset_sum _ fun s₀ _ => ?_
    have hp_pos : (0 : ℝ) < 1 / S.p s₀ := by have := S.hp s₀; positivity
    have h1 : Tendsto (fun R => (S.δ s₀ R) ^ (1 / S.p s₀)) atTop (𝓝 ((0 : ℝ) ^ (1 / S.p s₀))) := by
      refine Tendsto.rpow_const (S.hδ0 s₀) ?_
      right; exact le_of_lt hp_pos
    rw [Real.zero_rpow (ne_of_gt hp_pos)] at h1
    simpa using h1.mul_const (∏ s ∈ Finset.univ.erase s₀, (S.M s) ^ (1 / S.p s))
  exact truncation_limit_proof A B ε hB hbound hε0

/-! ### Helper lemmas for stage advancement (§§6.2–6.3) -/

private lemma exists_measurable_conull_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ A : Set α, MeasurableSet A ∧ μ A = 1 ∧ ∀ x ∈ A, P x := by
  obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  refine ⟨Nᶜ, hNm.compl, ?_, fun x hx => by_contra fun h => hx (hNP h)⟩
  rw [prob_compl_eq_one_iff hNm]
  exact hN0

private lemma exists_measurable_memLp_rep {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ENNReal} {f : α → ℂ}
    (hf : MemLp f p μ) :
    ∃ f' : α → ℂ, Measurable f' ∧ f =ᵐ[μ] f' ∧ MemLp f' p μ ∧
      (p = ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f' x‖ ≤ C) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff₀ : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀Lp : MemLp f₀ p μ := hf.ae_eq hff₀
  by_cases hp : p = ⊤
  · subst hp
    let C : ℝ := (eLpNorm f₀ ⊤ μ).toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hae_le : ∀ᵐ x ∂μ, ‖f₀ x‖ ≤ C := by
      have h1 : ∀ᵐ x ∂μ, ‖f₀ x‖ₑ ≤ eLpNorm f₀ ⊤ μ := by
        rw [eLpNorm_exponent_top]
        exact ae_le_eLpNormEssSup
        all_goals exact hf₀m.aestronglyMeasurable
      have hfin : eLpNorm f₀ ⊤ μ ≠ ⊤ := hf₀Lp.eLpNorm_lt_top.ne
      filter_upwards [h1] with x hx
      have hx' := ENNReal.toReal_mono hfin hx
      simpa [C] using hx'
    let f' : α → ℂ := fun x => if ‖f₀ x‖ ≤ C then f₀ x else 0
    have hf'm : Measurable f' :=
      Measurable.ite (measurableSet_le hf₀m.norm measurable_const) hf₀m measurable_const
    have hf₀f' : f₀ =ᵐ[μ] f' := by
      filter_upwards [hae_le] with x hx
      simp [f', hx]
    have hff' : f =ᵐ[μ] f' := hff₀.trans hf₀f'
    refine ⟨f', hf'm, hff', hf.ae_eq hff', fun _ => ⟨C, hC0, fun x => ?_⟩⟩
    dsimp [f']
    split_ifs with h
    · exact h
    · simpa using hC0
  · exact ⟨f₀, hf₀m, hff₀, hf₀Lp, fun h => absurd h hp⟩

private lemma memLp_finset_prod_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (p : ι → ENNReal)
    (hf : ∀ j ∈ s, MemLp (f j) (p j) μ) (hs : s.Nonempty) :
    MemLp (fun x => ∏ j ∈ s, f j x) (∑ j ∈ s, (p j)⁻¹)⁻¹ μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa [inv_inv] using hf j (Finset.mem_singleton_self j)
  | cons a t ha ht ih =>
    have hta : MemLp (fun x => ∏ j ∈ t, f j x) (∑ j ∈ t, (p j)⁻¹)⁻¹ μ :=
      ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    have hfa : MemLp (f a) (p a) μ := hf a (Finset.mem_cons_self a t)
    set q : ENNReal := (∑ j ∈ t, (p j)⁻¹)⁻¹
    set r : ENNReal := ((p a)⁻¹ + ∑ j ∈ t, (p j)⁻¹)⁻¹
    have htriple : ENNReal.HolderTriple (p a) q r := by
      refine ⟨?_⟩
      simp [q, r, inv_inv]
    have hmul : MemLp (fun x => f a x * ∏ j ∈ t, f j x) r μ :=
      hfa.fun_mul hta (hpqr := htriple)
    convert hmul using 1
    · funext x; rw [Finset.prod_cons]
    · simp [r, Finset.sum_cons]

private lemma measurePreserving_orbitStep {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {k : ℤ} (hk : 0 ≤ k ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T) :
    MeasurePreserving (orbitStep T k) μ μ := by
  rcases hk with hk0 | ⟨e, rfl⟩
  · have heq : orbitStep T k = T^[k.toNat] := funext (orbitStep_of_nonneg T hk0)
    rw [heq]
    exact hT.iterate k.toNat
  · have heq : orbitStep (e : X → X) k = intIter e k := funext (orbitStep_eq_intIter e k)
    rw [heq]
    exact measurePreserving_intIter e hT k

private lemma orbitStep_iterate_mul {X : Type*} [MeasurableSpace X]
    {T : X → X} {a : ℤ} (ha : 0 ≤ a ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T) (n : ℕ) (x : X) :
    (orbitStep T a)^[n] x = orbitStep T (a * (n : ℤ)) x := by
  rcases ha with ha0 | ⟨e, rfl⟩
  · have hstep : orbitStep T a = T^[a.toNat] := funext (orbitStep_of_nonneg T ha0)
    have hmul : 0 ≤ a * (n : ℤ) := mul_nonneg ha0 (Nat.cast_nonneg n)
    rw [hstep, orbitStep_of_nonneg T hmul, ← Function.iterate_mul]
    congr 1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    rw [Int.toNat_natCast, ← Nat.cast_mul, Int.toNat_natCast, mul_comm]
  · have hstep : orbitStep (e : X → X) a = intIter e a := funext (orbitStep_eq_intIter e a)
    rw [hstep, orbitStep_eq_intIter]
    induction n with
    | zero => simp [intIter_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, mul_add, mul_one, add_comm, intIter_add]

private lemma cesaro_eq_birkhoffAverage {α : Type*} (S : α → α) (g : α → ℝ) (N : ℕ) (x : α) :
    cesaro N (fun n => g (S^[n] x)) = birkhoffAverage ℝ S g N x := by
  simp [cesaro, birkhoffAverage, birkhoffSum]

private lemma integrable_norm_rpow_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ENNReal} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : α → ℂ} (hf : MemLp f p μ) :
    Integrable (fun x => ‖f x‖ ^ p.toReal) μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have h1 := hf.integrable_norm_rpow hp0 hptop
  exact h1

private lemma condExp_antitone_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (m : SubSigma α)
    (g : ℕ → α → ℝ) (hg_meas : ∀ R, Measurable (g R))
    (hg_nonneg : ∀ R x, 0 ≤ g R x) (hg_anti : ∀ R x, g (R + 1) x ≤ g R x)
    (hg_int : Integrable (g 0) μ)
    (hg_zero : ∀ x, Tendsto (fun R => g R x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun R => (μ[g R | m.ms]) x) atTop (𝓝 0) := by
  have hle0 : ∀ R x, g R x ≤ g 0 x := by
    intro R x
    induction R with
    | zero => exact le_rfl
    | succ R ih => exact (hg_anti R x).trans ih
  have hg_intR : ∀ R, Integrable (g R) μ := fun R =>
    hg_int.mono' (hg_meas R).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hg_nonneg R x)]; exact hle0 R x)
  have hE_nonneg : ∀ᵐ x ∂μ, ∀ R, 0 ≤ (μ[g R | m.ms]) x := by
    rw [ae_all_iff]
    exact fun R => condExp_nonneg (Filter.Eventually.of_forall (hg_nonneg R))
  have hE_anti : ∀ᵐ x ∂μ, ∀ R, (μ[g (R + 1) | m.ms]) x ≤ (μ[g R | m.ms]) x := by
    rw [ae_all_iff]
    exact fun R => condExp_mono (hg_intR (R + 1)) (hg_intR R)
      (Filter.Eventually.of_forall (hg_anti R))
  let L : α → ℝ := fun x => ⨅ R : ℕ, (μ[g R | m.ms]) x
  have hL_meas : AEStronglyMeasurable L μ := by
    have hmR : ∀ R, Measurable (μ[g R | m.ms]) := fun R =>
      stronglyMeasurable_condExp.measurable.mono m.le le_rfl
    exact (Measurable.iInf hmR).aestronglyMeasurable
  have hE_tendsto_L : ∀ᵐ x ∂μ, Tendsto (fun R => (μ[g R | m.ms]) x) atTop (𝓝 (L x)) := by
    filter_upwards [hE_nonneg, hE_anti] with x hnn hanti
    have hanti' : Antitone (fun R => (μ[g R | m.ms]) x) := antitone_nat_of_succ_le hanti
    have hbdd : BddBelow (Set.range fun R => (μ[g R | m.ms]) x) := ⟨0, by rintro _ ⟨R, rfl⟩; exact hnn R⟩
    exact tendsto_atTop_ciInf hanti' hbdd
  have hL_nonneg : ∀ᵐ x ∂μ, 0 ≤ L x := by
    filter_upwards [hE_nonneg, hE_tendsto_L] with x hnn ht
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hnn)
  have hL_le : ∀ R, ∀ᵐ x ∂μ, L x ≤ (μ[g R | m.ms]) x := by
    intro R
    filter_upwards [hE_nonneg] with x hnn
    exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn k⟩ R
  have hL_int : Integrable L μ := by
    refine (integrable_condExp (m := m.ms) (f := g 0)).mono' hL_meas ?_
    filter_upwards [hL_nonneg, hL_le 0] with x h1 h2
    rw [Real.norm_of_nonneg h1]
    exact h2
  have hint_g0 : Tendsto (fun R => ∫ x, g R x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (g 0)
      (fun R => (hg_meas R).aestronglyMeasurable) hg_int
      (fun R => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hg_nonneg R x)]; exact hle0 R x)
      (Filter.Eventually.of_forall hg_zero)
    simpa using h
  have hint_E : ∀ R, ∫ x, (μ[g R | m.ms]) x ∂μ = ∫ x, g R x ∂μ := fun R => integral_condExp m.le
  have hint_L_le : ∀ R, ∫ x, L x ∂μ ≤ ∫ x, g R x ∂μ := fun R => by
    rw [← hint_E R]
    exact integral_mono_ae hL_int integrable_condExp (hL_le R)
  have hint_L_le0 : ∫ x, L x ∂μ ≤ 0 :=
    ge_of_tendsto hint_g0 (Filter.Eventually.of_forall hint_L_le)
  have hint_L_ge0 : 0 ≤ ∫ x, L x ∂μ := integral_nonneg_of_ae hL_nonneg
  have hint_L0 : ∫ x, L x ∂μ = 0 := le_antisymm hint_L_le0 hint_L_ge0
  have hL0 : L =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hL_nonneg hL_int).mp hint_L0
  filter_upwards [hE_tendsto_L, hL0] with x ht hLx
  simpa [hLx] using ht

local instance (c : OrbitCoord) : MetricSpace c.K := c.metric

private def orbitCoordHomeo {c₁ c₂ : OrbitCoord} (h : c₁ = c₂) : c₁.K ≃ₜ c₂.K :=
  h ▸ Homeomorph.refl c₁.K

private lemma orbitCoordHomeo_iter {c₁ c₂ : OrbitCoord} (h : c₁ = c₂) (n : ℤ) :
    orbitCoordHomeo h ((c₁.U.toEquiv ^ n) c₁.z₀) = (c₂.U.toEquiv ^ n) c₂.z₀ := by
  subst h; rfl

private def appendOrbitCoord (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (i : Fin (O.r + K)) : OrbitCoord :=
  if h : i.val < O.r then
    { K := O.K ⟨i.val, h⟩
      metric := O.metric ⟨i.val, h⟩
      compact := O.compact ⟨i.val, h⟩
      borel := O.borel ⟨i.val, h⟩
      borelEq := O.borelEq ⟨i.val, h⟩
      standard := O.standard ⟨i.val, h⟩
      U := O.U ⟨i.val, h⟩
      z₀ := O.z₀ ⟨i.val, h⟩ }
  else
    { K := Y
      U := homeoZPow S (b ⟨i.val - O.r, by omega⟩)
      z₀ := y }

private lemma appendOrbitCoord_left (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (i : Fin O.r) :
    appendOrbitCoord O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ =
      { K := O.K i
        metric := O.metric i
        compact := O.compact i
        borel := O.borel i
        borelEq := O.borelEq i
        standard := O.standard i
        U := O.U i
        z₀ := O.z₀ i } :=
  dif_pos i.isLt

private lemma appendOrbitCoord_right (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (k : Fin K) :
    appendOrbitCoord O Y S b y ⟨O.r + k.val, Nat.add_lt_add_left k.isLt O.r⟩ =
      { K := Y
        U := homeoZPow S (b k)
        z₀ := y } := by
  have hnot : ¬ (O.r + k.val < O.r) := by omega
  have h1 : appendOrbitCoord O Y S b y ⟨O.r + k.val, Nat.add_lt_add_left k.isLt O.r⟩ =
      { K := Y
        U := homeoZPow S (b ⟨O.r + k.val - O.r, by omega⟩)
        z₀ := y } := dif_neg hnot
  have hidx : (⟨O.r + k.val - O.r, by omega⟩ : Fin K) = k := by
    ext; exact Nat.add_sub_cancel_left O.r k.val
  rw [h1, hidx]

private def appendOrbitProjLeft (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) :
    C((appendOrbit O Y S b y).Space, O.Space) where
  toFun := fun w i =>
    orbitCoordHomeo (appendOrbitCoord_left O Y S b y i) (w ⟨i.val, Nat.lt_add_right K i.isLt⟩)
  continuous_toFun := continuous_pi fun i =>
    (orbitCoordHomeo (appendOrbitCoord_left O Y S b y i)).continuous.comp (continuous_apply _)

private lemma appendOrbitProjLeft_point (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (n : ℤ) :
    appendOrbitProjLeft O Y S b y ((appendOrbit O Y S b y).point n) = O.point n := by
  funext i
  exact orbitCoordHomeo_iter (appendOrbitCoord_left O Y S b y i) n

private def appendOrbitProjRight (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (k : Fin K) :
    C((appendOrbit O Y S b y).Space, Y) where
  toFun := fun w =>
    orbitCoordHomeo (appendOrbitCoord_right O Y S b y k)
      (w ⟨O.r + k.val, Nat.add_lt_add_left k.isLt O.r⟩)
  continuous_toFun :=
    (orbitCoordHomeo (appendOrbitCoord_right O Y S b y k)).continuous.comp (continuous_apply _)

private lemma appendOrbitProjRight_point (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) (k : Fin K) (n : ℤ) :
    appendOrbitProjRight O Y S b y k ((appendOrbit O Y S b y).point n) =
      intIter S.toMeasurableEquiv (b k * n) y := by
  have h := orbitCoordHomeo_iter (appendOrbitCoord_right O Y S b y k) n
  change orbitCoordHomeo (appendOrbitCoord_right O Y S b y k)
      (((appendOrbitCoord O Y S b y ⟨O.r + k.val, Nat.add_lt_add_left k.isLt O.r⟩).U.toEquiv ^ n)
        (appendOrbitCoord O Y S b y ⟨O.r + k.val, Nat.add_lt_add_left k.isLt O.r⟩).z₀) = _
  rw [h]
  change ((homeoZPow S (b k)).toEquiv ^ n) y = ((S.toMeasurableEquiv).toEquiv ^ (b k * n)) y
  simp only [homeoZPow, ← zpow_mul]
  rfl

private def appendReturnStageState
    {usedBudget extraBudget : ENNReal} {w wExtra : ℕ → ℂ}
    (S : ReturnStageState usedBudget w)
    (O' : OrbitSpace) (hO' : AdmissibleOrbit O')
    (G' : ℕ → C(O'.Space, ℂ))
    (cExtra : ℂ)
    (nLp nInf : ℕ)
    (pNew : Fin nLp → ℝ) (hpNew : ∀ s, 1 ≤ pNew s)
    (hbudNew : ∑ s : Fin nLp, ENNReal.ofReal (1 / pNew s) ≤ extraBudget)
    (fNew : Fin nLp → ℕ → ℂ) (gNew : Fin nLp → ℕ → ℕ → ℂ)
    (hgfNew : ∀ s R n, ‖gNew s R n‖ ≤ ‖fNew s n‖)
    (hNew : Fin nInf → ℕ → ℂ) (CNew : Fin nInf → ℝ)
    (hCNew : ∀ t, 0 ≤ CNew t) (hhNew : ∀ t n, ‖hNew t n‖ ≤ CNew t)
    (hwExtra : ∀ n, wExtra n = cExtra * (∏ s : Fin nLp, fNew s n) * (∏ t : Fin nInf, hNew t n))
    (hG' : ∀ (R n : ℕ), G' R (O'.point (n : ℤ)) =
      S.G R (S.O.point (n : ℤ)) * (∏ s : Fin nLp, gNew s R n) * (∏ t : Fin nInf, hNew t n))
    (MNew : Fin nLp → ℝ) (hMNew0 : ∀ s, 0 ≤ MNew s)
    (hMNew : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖fNew s n‖ ^ pNew s)) atTop (𝓝 (MNew s)))
    (δNew : Fin nLp → ℕ → ℝ) (hδNew0 : ∀ s R, 0 ≤ δNew s R)
    (hδNew : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖fNew s n - gNew s R n‖ ^ pNew s))
      atTop (𝓝 (δNew s R)))
    (hδNewTend : ∀ s, Tendsto (δNew s) atTop (𝓝 0)) :
    ReturnStageState (usedBudget + extraBudget) (fun n => w n * wExtra n) where
  O := O'
  hO := hO'
  G := G'
  c := S.c * cExtra
  numLp := S.numLp + nLp
  numInf := S.numInf + nInf
  p := Fin.addCases S.p pNew
  hp := fun s => Fin.addCases (fun s₁ => by simpa using S.hp s₁)
    (fun s₂ => by simpa using hpNew s₂) s
  hbudget := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    exact add_le_add S.hbudget hbudNew
  f := Fin.addCases S.f fNew
  g := Fin.addCases S.g gNew
  hgf := fun s R n => Fin.addCases (fun s₁ => by simpa using S.hgf s₁ R n)
    (fun s₂ => by simpa using hgfNew s₂ R n) s
  h := Fin.addCases S.h hNew
  C := Fin.addCases S.C CNew
  hC := fun t => Fin.addCases (fun t₁ => by simpa using S.hC t₁)
    (fun t₂ => by simpa using hCNew t₂) t
  hh := fun t n => Fin.addCases (fun t₁ => by simpa using S.hh t₁ n)
    (fun t₂ => by simpa using hhNew t₂ n) t
  hw := fun n => by
    rw [S.hw n, hwExtra n, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  hG := fun R n => by
    rw [hG' R n, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have h1 : (S.c * cExtra) * (S.G R (S.O.point (n : ℤ)) *
        (∏ s : Fin nLp, gNew s R n) * (∏ t : Fin nInf, hNew t n)) =
        cExtra * (S.c * S.G R (S.O.point (n : ℤ))) *
        (∏ s : Fin nLp, gNew s R n) * (∏ t : Fin nInf, hNew t n) := by ring
    rw [h1, S.hG R n]
    ring
  M := Fin.addCases S.M MNew
  hM_nonneg := fun s => Fin.addCases (fun s₁ => by simpa using S.hM_nonneg s₁)
    (fun s₂ => by simpa using hMNew0 s₂) s
  hM := fun s => Fin.addCases (fun s₁ => by simpa using S.hM s₁)
    (fun s₂ => by simpa using hMNew s₂) s
  δ := Fin.addCases S.δ δNew
  hδ_nonneg := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ_nonneg s₁ R)
    (fun s₂ => by simpa using hδNew0 s₂ R) s
  hδ := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ s₁ R)
    (fun s₂ => by simpa using hδNew s₂ R) s
  hδ0 := fun s => Fin.addCases (fun s₁ => by simpa using S.hδ0 s₁)
    (fun s₂ => by simpa using hδNewTend s₂) s

set_option maxHeartbeats 800000 in
private theorem advance_return_stage
    (hPub : PublishedInputs)
    {usedBudget : ENNReal} {w : ℕ → ℂ}
    (S : ReturnStageState usedBudget w)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (a : Fin J → ℤ) (ha : SpeedsAdmissible T a)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j)
    (hbudget : usedBudget + ∑ j : Fin J, (p j)⁻¹ ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', Nonempty (ReturnStageState (usedBudget + ∑ j : Fin J, (p j)⁻¹)
        (fun n => w n * ∏ j : Fin J, f j (orbitStep T (a j * n) x))) := by
  classical
  -- Step 0: replace each `f j` by a measurable representative `f' j`.
  choose f' hf'm hff' hf'Lp _ using fun j => exists_measurable_memLp_rep (hf j)
  have hmp_step : ∀ (k : ℤ), (0 ≤ k ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T) →
      MeasurePreserving (orbitStep T k) μ μ :=
    fun k hk => measurePreserving_orbitStep hT hk
  have ha_each : ∀ j : Fin J, 0 ≤ a j ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T := fun j =>
    ha.imp (fun h => h j) id
  have hae_rep : ∀ᵐ x ∂μ, ∀ (j : Fin J) (n : ℕ),
      f j (orbitStep T (a j * (n : ℤ)) x) = f' j (orbitStep T (a j * (n : ℤ)) x) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro n
    have hkn : 0 ≤ a j * (n : ℤ) ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T :=
      (ha_each j).imp (fun h => mul_nonneg h (Nat.cast_nonneg n)) id
    exact (hmp_step _ hkn).quasiMeasurePreserving.ae (hff' j)
  -- Step A: group zero speeds and distinct nonzero speeds.
  let Z0 : Finset (Fin J) := Finset.univ.filter fun j => a j = 0
  let Anz : Finset ℤ := (Finset.univ.image a).erase 0
  let J' : ℕ := Anz.card
  let eA : Fin J' ≃ Anz := (Fintype.equivFinOfCardEq (Fintype.card_coe Anz)).symm
  let a' : Fin J' → ℤ := fun k => (eA k).1
  have ha'_inj : Function.Injective a' := fun k₁ k₂ h => eA.injective (Subtype.ext h)
  have ha'_nz : ∀ k : Fin J', a' k ≠ 0 := fun k => (Finset.mem_erase.mp (eA k).2).1
  have ha'_each : ∀ k : Fin J', 0 ≤ a' k ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T := by
    intro k
    have hmem : a' k ∈ Finset.univ.image a := (Finset.mem_erase.mp (eA k).2).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [← hj]
    exact ha_each j
  let B : Fin J' → Finset (Fin J) := fun k => Finset.univ.filter fun j => a j = a' k
  have hB_ne : ∀ k : Fin J', (B k).Nonempty := by
    intro k
    have hmem : a' k ∈ Finset.univ.image a := (Finset.mem_erase.mp (eA k).2).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let F : Fin J' → X → ℂ := fun k x => ∏ j ∈ B k, f' j x
  have hFm : ∀ k, Measurable (F k) := fun k => Finset.measurable_prod _ fun j _ => hf'm j
  have hprod_split : ∀ (x : X) (n : ℕ),
      ∏ j : Fin J, f' j (orbitStep T (a j * (n : ℤ)) x) =
        (∏ j ∈ Z0, f' j x) * ∏ k : Fin J', F k (orbitStep T (a' k * (n : ℤ)) x) := by
    intro x n
    have huniv : (Finset.univ : Finset (Fin J)) = Z0 ∪ (Finset.univ.biUnion B) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        true_and, true_iff, Z0, B]
      by_cases hj0 : a j = 0
      · exact Or.inl hj0
      · right
        have hmem : a j ∈ Anz := Finset.mem_erase.mpr ⟨hj0, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩
        refine ⟨eA.symm ⟨a j, hmem⟩, ?_⟩
        simp [a']
    have hdisj0 : Disjoint Z0 (Finset.univ.biUnion B) := by
      rw [Finset.disjoint_left]
      intro j hj0 hju
      rw [Finset.mem_biUnion] at hju
      rcases hju with ⟨k, _, hjk⟩
      have h1 : a j = 0 := (Finset.mem_filter.mp hj0).2
      have h2 : a j = a' k := (Finset.mem_filter.mp hjk).2
      exact ha'_nz k (h2.symm.trans h1)
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J')) : Set (Fin J')) B := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne (ha'_inj ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
    rw [huniv, Finset.prod_union hdisj0, Finset.prod_biUnion hpw]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj0 : a j = 0 := (Finset.mem_filter.mp hj).2
      rw [hj0, zero_mul, orbitStep_of_nonneg T le_rfl]
      simp
    · refine Finset.prod_congr rfl fun k _ => ?_
      dsimp [F]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
  -- Case J' = 0: all speeds are zero, no new orbit needed.
  by_cases hJ'0 : J' = 0
  · obtain ⟨X', hX'm, hX'1, hX'⟩ := exists_measurable_conull_of_ae hae_rep
    refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
    have hprod_eq : ∀ n : ℕ, ∏ j : Fin J, f j (orbitStep T (a j * (n : ℤ)) x) = ∏ j ∈ Z0, f' j x := by
      intro n
      have h1 : ∏ j : Fin J, f j (orbitStep T (a j * (n : ℤ)) x) =
          ∏ j : Fin J, f' j (orbitStep T (a j * (n : ℤ)) x) :=
        Finset.prod_congr rfl fun j _ => hX' x hx j n
      rw [h1, hprod_split x n]
      have hFempty : ∏ k : Fin J', F k (orbitStep T (a' k * (n : ℤ)) x) = 1 := by
        have h : IsEmpty (Fin J') := hJ'0 ▸ inferInstance
        exact Finset.prod_of_isEmpty _
      rw [hFempty, mul_one]
    exact ⟨{
      O := S.O
      hO := S.hO
      G := S.G
      c := S.c * ∏ j ∈ Z0, f' j x
      numLp := S.numLp
      numInf := S.numInf
      p := S.p
      hp := S.hp
      hbudget := S.hbudget.trans le_self_add
      f := S.f
      g := S.g
      hgf := S.hgf
      h := S.h
      C := S.C
      hC := S.hC
      hh := S.hh
      hw := fun n => by rw [hprod_eq n, S.hw n]; ring
      hG := fun R n => by
        calc (S.c * ∏ j ∈ Z0, f' j x) * S.G R (S.O.point (n : ℤ))
            = (∏ j ∈ Z0, f' j x) * (S.c * S.G R (S.O.point (n : ℤ))) := by ring
          _ = (∏ j ∈ Z0, f' j x) * (S.c * (∏ s, S.g s R n) * ∏ t, S.h t n) := by rw [S.hG R n]
          _ = _ := by ring
      M := S.M
      hM_nonneg := S.hM_nonneg
      hM := S.hM
      δ := S.δ
      hδ_nonneg := S.hδ_nonneg
      hδ := S.hδ
      hδ0 := S.hδ0
    }⟩
  -- Case J' ≥ 1: build grouped Hölder exponents, truncations, compact shift coding, and closure.
  have hJ' : 1 ≤ J' := Nat.one_le_iff_ne_zero.mpr hJ'0
  let invP : Fin J' → ENNReal := fun k => ∑ j ∈ B k, (p j)⁻¹
  let P : Fin J' → ENNReal := fun k => (invP k)⁻¹
  have hFLp : ∀ k : Fin J', MemLp (F k) (P k) μ := fun k =>
    memLp_finset_prod_inv (B k) f' p (fun j _ => hf'Lp j) (hB_ne k)
  have hsum_invP : ∑ k : Fin J', invP k ≤ ∑ j : Fin J, (p j)⁻¹ := by
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J')) : Set (Fin J')) B := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne (ha'_inj ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
    rw [← Finset.sum_biUnion hpw]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  have hinvP_le1 : ∀ k : Fin J', invP k ≤ 1 := fun k => by
    have h1 : invP k ≤ ∑ k' : Fin J', invP k' :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
    exact (h1.trans hsum_invP).trans (le_add_self.trans hbudget)
  have hP_ge1 : ∀ k : Fin J', 1 ≤ P k := fun k => by
    dsimp [P]
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr (hinvP_le1 k)
  -- Replace each `F k` with a clean bounded/measurable representative `F0 k`.
  choose F0 hF0m hFF0 hF0Lp hF0top using fun k => exists_measurable_memLp_rep (hFLp k)
  have hae_F0 : ∀ᵐ x ∂μ, ∀ (k : Fin J') (n : ℕ),
      F k (orbitStep T (a' k * (n : ℤ)) x) = F0 k (orbitStep T (a' k * (n : ℤ)) x) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro n
    have hkn : 0 ≤ a' k * (n : ℤ) ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T :=
      (ha'_each k).imp (fun h => mul_nonneg h (Nat.cast_nonneg n)) id
    exact (hmp_step _ hkn).quasiMeasurePreserving.ae (hFF0 k)
  -- Define `R`-truncations `FR k R` (exact `F0 k` when `P k = ⊤`, else radius-`R` truncation).
  let FR : Fin J' → ℕ → X → ℂ := fun k R x =>
    if P k = ⊤ then F0 k x else if ‖F0 k x‖ ≤ (R : ℝ) then F0 k x else 0
  have hFRm : ∀ k R, Measurable (FR k R) := by
    intro k R
    dsimp [FR]
    by_cases hPk : P k = ⊤
    · simp only [hPk, ↓reduceIte]; exact hF0m k
    · simp only [hPk, ↓reduceIte]
      exact Measurable.ite (measurableSet_le (hF0m k).norm measurable_const)
        (hF0m k) measurable_const
  have hFR_bdd : ∀ k R, MemLp (FR k R) ⊤ μ := by
    intro k R
    dsimp [FR]
    by_cases hPk : P k = ⊤
    · simp only [hPk, ↓reduceIte]; exact hPk ▸ hF0Lp k
    · simp only [hPk, ↓reduceIte]
      refine memLp_top_of_bound (Measurable.ite (measurableSet_le (hF0m k).norm measurable_const)
        (hF0m k) measurable_const).aestronglyMeasurable (R : ℝ)
        (Filter.Eventually.of_forall fun x => ?_)
      split_ifs with h
      · exact h
      · simp
  have hFR_le : ∀ k R x, ‖FR k R x‖ ≤ ‖F0 k x‖ := by
    intro k R x
    dsimp [FR]
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · simp
  -- Split indices into finite-`P` (`LpIdx`) and infinite-`P` (`InfIdx`).
  let LpSet : Finset (Fin J') := Finset.univ.filter fun k => P k ≠ ⊤
  let InfSet : Finset (Fin J') := Finset.univ.filter fun k => P k = ⊤
  let nLp : ℕ := LpSet.card
  let nInf : ℕ := InfSet.card
  let eLp : Fin nLp ≃ LpSet := (Fintype.equivFinOfCardEq (Fintype.card_coe LpSet)).symm
  let eInf : Fin nInf ≃ InfSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InfSet)).symm
  let kLp : Fin nLp → Fin J' := fun s => (eLp s).1
  let kInf : Fin nInf → Fin J' := fun t => (eInf t).1
  have hkLp_ne : ∀ s, P (kLp s) ≠ ⊤ := fun s => (Finset.mem_filter.mp (eLp s).2).2
  have hkInf_eq : ∀ t, P (kInf t) = ⊤ := fun t => (Finset.mem_filter.mp (eInf t).2).2
  choose Cinf hCinf0 hCinf using fun t : Fin nInf => hF0top (kInf t) (hkInf_eq t)
  -- Birkhoff + monotone condExp vanishing for each `s : Fin nLp`.
  let pR : Fin nLp → ℝ := fun s => (P (kLp s)).toReal
  have hpR_ge1 : ∀ s, 1 ≤ pR s := fun s => by
    dsimp [pR]
    have h1 := ENNReal.toReal_mono (hkLp_ne s) (hP_ge1 (kLp s))
    simpa using h1
  let Ta : Fin J' → X → X := fun k => orbitStep T (a' k)
  have hTa_mp : ∀ k, MeasurePreserving (Ta k) μ μ := fun k => hmp_step (a' k) (ha'_each k)
  let Mfn : Fin nLp → X → ℝ := fun s =>
    μ[fun x => ‖F0 (kLp s) x‖ ^ pR s | StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  let δfn : Fin nLp → ℕ → X → ℝ := fun s R =>
    μ[fun x => ‖F0 (kLp s) x - FR (kLp s) R x‖ ^ pR s |
      StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  have hae_birk : ∀ᵐ x ∂μ,
      (∀ s : Fin nLp, 0 ≤ Mfn s x ∧
        Tendsto (fun N => cesaro N (fun n => ‖F0 (kLp s) (orbitStep T (a' (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (Mfn s x))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R x ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖F0 (kLp s) (orbitStep T (a' (kLp s) * (n : ℤ)) x) -
            FR (kLp s) R (orbitStep T (a' (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (δfn s R x))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R x) atTop (𝓝 0)) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro s
      have hint : Integrable (fun x => ‖F0 (kLp s) x‖ ^ pR s) μ :=
        integrable_norm_rpow_of_memLp (hP_ge1 (kLp s)) (hkLp_ne s) (hF0Lp (kLp s))
      have hnn : ∀ᵐ x ∂μ, 0 ≤ Mfn s x :=
        condExp_nonneg (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by rw [orbitStep_iterate_mul (ha'_each (kLp s)) n x]
    · rw [ae_all_iff]; intro s
      rw [ae_all_iff]; intro R
      have hdiffLp : MemLp (fun x => F0 (kLp s) x - FR (kLp s) R x) (P (kLp s)) μ :=
        (hF0Lp (kLp s)).sub ((hFR_bdd (kLp s) R).mono_exponent le_top)
      have hint : Integrable (fun x => ‖F0 (kLp s) x - FR (kLp s) R x‖ ^ pR s) μ :=
        integrable_norm_rpow_of_memLp (hP_ge1 (kLp s)) (hkLp_ne s) hdiffLp
      have hnn : ∀ᵐ x ∂μ, 0 ≤ δfn s R x :=
        condExp_nonneg (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by rw [orbitStep_iterate_mul (ha'_each (kLp s)) n x]
    · rw [ae_all_iff]; intro s
      have hpos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      let gR : ℕ → X → ℝ := fun R x => ‖F0 (kLp s) x - FR (kLp s) R x‖ ^ pR s
      have hgR_eq : ∀ R x, gR R x = if ‖F0 (kLp s) x‖ ≤ (R : ℝ) then 0 else ‖F0 (kLp s) x‖ ^ pR s := by
        intro R x
        dsimp [gR, FR]
        simp only [hkLp_ne s, ↓reduceIte]
        split_ifs with h
        · simp [Real.zero_rpow hpos.ne']
        · simp
      have hgR_meas : ∀ R, Measurable (gR R) := fun R =>
        (((hF0m (kLp s)).sub (hFRm (kLp s) R)).norm).pow_const (pR s)
      have hgR_nn : ∀ R x, 0 ≤ gR R x := fun R x => Real.rpow_nonneg (norm_nonneg _) _
      have hgR_anti : ∀ R x, gR (R + 1) x ≤ gR R x := by
        intro R x
        rw [hgR_eq (R + 1) x, hgR_eq R x]
        by_cases h2 : ‖F0 (kLp s) x‖ ≤ (R : ℝ)
        · have h1 : ‖F0 (kLp s) x‖ ≤ (R : ℝ) + 1 := by linarith
          simp [h1, h2]
        · simp only [h2, ↓reduceIte]
          split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
      have hgR_int0 : Integrable (gR 0) μ := by
        have hdiff0 : MemLp (fun x => F0 (kLp s) x - FR (kLp s) 0 x) (P (kLp s)) μ :=
          (hF0Lp (kLp s)).sub ((hFR_bdd (kLp s) 0).mono_exponent le_top)
        exact integrable_norm_rpow_of_memLp (hP_ge1 (kLp s)) (hkLp_ne s) hdiff0
      have hgR_zero : ∀ x, Tendsto (fun R => gR R x) atTop (𝓝 0) := by
        intro x
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖F0 (kLp s) x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hle : ‖F0 (kLp s) x‖ ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
        simp [hgR_eq R x, hle]
      exact condExp_antitone_tendsto_zero
        ⟨StatLean.TimeSeries.invariantSigma (Ta (kLp s)), StatLean.TimeSeries.invariantSigma_le _⟩
        gR hgR_meas hgR_nn hgR_anti hgR_int0 hgR_zero
  -- Enumerate `{FR k R}` into `hcod : ℕ → X → ℂ` via `Nat.pair k.val R`.
  let hcod : ℕ → X → ℂ := fun m =>
    if hk : (Nat.unpair m).1 < J' then FR ⟨(Nat.unpair m).1, hk⟩ (Nat.unpair m).2 else fun _ => 0
  have hhcod : ∀ m, MemLp (hcod m) ⊤ μ := by
    intro m
    dsimp [hcod]
    split_ifs with hk
    · exact hFR_bdd ⟨(Nat.unpair m).1, hk⟩ (Nat.unpair m).2
    · exact memLp_const (0 : ℂ)
  have hhcod_pair : ∀ (k : Fin J') (R : ℕ), hcod (Nat.pair k.val R) = FR k R := by
    intro k R
    simp [hcod, Nat.unpair_pair, k.isLt]
  -- Obtain a compact metric coding `(K, ν, S_K, φ)` + conull `X_cod` with lifts `yhat ∈ Yhat`.
  have hcod_exists :
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
        (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : StandardBorelSpace K)
        (S_K : K ≃ₜ K) (φ : ℕ → C(K, ℂ))
        (X_cod : Set X), MeasurableSet X_cod ∧ μ X_cod = 1 ∧
        ∀ x ∈ X_cod, ∃ yhat : K,
          AdmissibleOrbit (appendOrbit S.O K S_K a' yhat) ∧
          ∀ (k : Fin J') (R n : ℕ),
            φ (Nat.pair k.val R) (intIter S_K.toMeasurableEquiv (a' k * (n : ℤ)) yhat) =
              FR k R (orbitStep T (a' k * (n : ℤ)) x) := by
    rcases ha with ha_nonneg | ⟨e, rfl⟩
    · -- Non-invertible case: `∀ k, 0 < a' k`; use natural-extension descent!
      obtain ⟨K, _, _, _, _, _, ν, _, S_K, hSK, φ, _, hdesc⟩ :=
        exists_natural_extension_descent μ T hT hcod hhcod
      obtain ⟨Yhat, hYhatm, hYhat1, hYhat⟩ :=
        thm_5_5_closure hPub S.O S.hO K ν S_K hSK J' hJ' a' ha'_inj ha'_nz
      obtain ⟨X_cod, hXcm, hXc1, hXc⟩ := hdesc Yhat hYhatm hYhat1
      refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        S_K, φ, X_cod, hXcm, hXc1, fun x hx => ?_⟩
      obtain ⟨yhat, hyhat, hmatch⟩ := hXc x hx
      refine ⟨yhat, hYhat yhat hyhat, fun k R n => ?_⟩
      have ha'k_pos : 0 ≤ a' k := by
        have hmem : a' k ∈ Finset.univ.image a := (Finset.mem_erase.mp (eA k).2).2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        rw [← hj]; exact ha_nonneg j
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha'k_pos
      have hmul : a' k * (n : ℤ) = ((m * n : ℕ) : ℤ) := by rw [hm]; push_cast; rfl
      rw [hmul, orbitStep_of_nonneg T (Nat.cast_nonneg _), Int.toNat_natCast]
      simpa [hhcod_pair k R] using hmatch (Nat.pair k.val R) (m * n)
    · -- Invertible case: use `exists_compact_shift_coding_inv`!
      obtain ⟨K, _, _, _, _, _, ν, _, S_K, hSK, Φ, φ, hΦ, hΦeq, hΦae, _⟩ :=
        exists_compact_shift_coding_inv μ e hT hcod hhcod
      obtain ⟨Yhat, hYhatm, hYhat1, hYhat⟩ :=
        thm_5_5_closure hPub S.O S.hO K ν S_K hSK J' hJ' a' ha'_inj ha'_nz
      have hΦiter : ∀ (m : ℤ) (x : X),
          Φ (intIter e m x) = intIter S_K.toMeasurableEquiv m (Φ x) := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp [intIter_zero]
        | succ n ih =>
          intro x
          rw [add_comm, intIter_add, intIter_one, hΦeq, ih, intIter_add, intIter_one]
          rfl
        | pred n ih =>
          intro x
          have hinv : ∀ y, Φ (e.symm y) = S_K.symm (Φ y) := fun y => by
            apply S_K.injective
            rw [S_K.apply_symm_apply, ← hΦeq, e.apply_symm_apply]
          rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add, intIter_add]
          change Φ (e.symm (intIter e (-(n : ℤ)) x)) =
            S_K.symm (intIter S_K.toMeasurableEquiv (-(n : ℤ)) (Φ x))
          rw [hinv, ih]
      have hae_match : ∀ᵐ x ∂μ,
          Φ x ∈ Yhat ∧
          ∀ (k : Fin J') (R n : ℕ),
            φ (Nat.pair k.val R) (intIter S_K.toMeasurableEquiv (a' k * (n : ℤ)) (Φ x)) =
              FR k R (orbitStep (e : X → X) (a' k * (n : ℤ)) x) := by
        refine Eventually.and ?_ ?_
        · rw [ae_iff]
          have hset : {x | Φ x ∉ Yhat} = Φ ⁻¹' Yhatᶜ := rfl
          rw [hset, ← Measure.map_apply hΦ.measurable hYhatm.compl, hΦ.map_eq]
          exact (prob_compl_eq_zero_iff hYhatm).mpr hYhat1
        · rw [ae_all_iff]; intro k
          rw [ae_all_iff]; intro R
          rw [ae_all_iff]; intro n
          have h1 := (measurePreserving_intIter e hT (a' k * (n : ℤ))).quasiMeasurePreserving.ae
            (hΦae (Nat.pair k.val R))
          filter_upwards [h1] with x hx
          rw [orbitStep_eq_intIter, ← hΦiter, ← hhcod_pair k R]
          exact hx
      obtain ⟨X_cod, hXcm, hXc1, hXc⟩ := exists_measurable_conull_of_ae hae_match
      exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        S_K, φ, X_cod, hXcm, hXc1, fun x hx => ⟨Φ x, hYhat (Φ x) (hXc x hx).1, (hXc x hx).2⟩⟩
  obtain ⟨K, _, _, _, _, _, S_K, φ, X_cod, hXcm, hXc1, hXc⟩ := hcod_exists
  -- Intersect `X_cod` with measurable conull sets for `hae_rep`, `hae_F0`, and `hae_birk`.
  have hae_all : ∀ᵐ x ∂μ,
      x ∈ X_cod ∧
      (∀ (j : Fin J) (n : ℕ),
        f j (orbitStep T (a j * (n : ℤ)) x) = f' j (orbitStep T (a j * (n : ℤ)) x)) ∧
      (∀ (k : Fin J') (n : ℕ),
        F k (orbitStep T (a' k * (n : ℤ)) x) = F0 k (orbitStep T (a' k * (n : ℤ)) x)) ∧
      (∀ s : Fin nLp, 0 ≤ Mfn s x ∧
        Tendsto (fun N => cesaro N (fun n => ‖F0 (kLp s) (orbitStep T (a' (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (Mfn s x))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R x ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖F0 (kLp s) (orbitStep T (a' (kLp s) * (n : ℤ)) x) -
            FR (kLp s) R (orbitStep T (a' (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (δfn s R x))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R x) atTop (𝓝 0)) := by
    have hXcod_ae : ∀ᵐ x ∂μ, x ∈ X_cod := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff hXcm).mpr hXc1
    filter_upwards [hXcod_ae, hae_rep, hae_F0, hae_birk] with x h1 h2 h3 ⟨h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨X', hX'm, hX'1, hX'⟩ := exists_measurable_conull_of_ae hae_all
  refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
  rcases hX' x hx with ⟨hx_cod, hx_rep, hx_F0, hx_M, hx_δ, hx_δ0⟩
  obtain ⟨yhat, hyhat_adm, hyhat_match⟩ := hXc x hx_cod
  let O' : OrbitSpace := appendOrbit S.O K S_K a' yhat
  let G' : ℕ → C(O'.Space, ℂ) := fun R =>
    (S.G R).comp (appendOrbitProjLeft S.O K S_K a' yhat) *
      ∏ k : Fin J', (φ (Nat.pair k.val R)).comp (appendOrbitProjRight S.O K S_K a' yhat k)
  -- Helper: split product over `Fin J'` into `Fin nLp` and `Fin nInf`.
  have hprod_Lp_Inf : ∀ (val : Fin J' → ℂ),
      (∏ k : Fin J', val k) = (∏ s : Fin nLp, val (kLp s)) * (∏ t : Fin nInf, val (kInf t)) := by
    intro val
    have hdisj : Disjoint LpSet InfSet := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
    have hunion : LpSet ∪ InfSet = Finset.univ := by
      ext k
      simp only [LpSet, InfSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq (P k) ⊤
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_coe_sort LpSet]
      exact (Fintype.prod_equiv eLp (fun s => val (kLp s)) (fun k => val k.1) (fun _ => rfl)).symm
    · rw [← Finset.prod_coe_sort InfSet]
      exact (Fintype.prod_equiv eInf (fun t => val (kInf t)) (fun k => val k.1) (fun _ => rfl)).symm
  -- Budget check for the appended Lp exponents.
  have hsum_Lp : ∑ s : Fin nLp, ENNReal.ofReal (1 / pR s) ≤ ∑ j : Fin J, (p j)⁻¹ := by
    have hterm : ∀ s : Fin nLp, ENNReal.ofReal (1 / pR s) = invP (kLp s) := by
      intro s
      have hpR_pos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      have h1 : ENNReal.ofReal (1 / pR s) = (ENNReal.ofReal (pR s))⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hpR_pos]
      rw [h1, ENNReal.ofReal_toReal (hkLp_ne s)]
      simp [P, inv_inv]
    simp_rw [hterm]
    refine le_trans ?_ hsum_invP
    calc ∑ s : Fin nLp, invP (kLp s)
        = ∑ k ∈ LpSet, invP k := by
          rw [← Finset.sum_coe_sort LpSet]
          exact Fintype.sum_equiv eLp (fun s => invP (kLp s)) (fun k => invP k.1) (fun _ => rfl)
      _ ≤ ∑ k : Fin J', invP k := Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  refine ⟨appendReturnStageState S O' hyhat_adm G' (∏ j ∈ Z0, f' j x) nLp nInf
    pR hpR_ge1 hsum_Lp
    (fun s n => F0 (kLp s) (orbitStep T (a' (kLp s) * (n : ℤ)) x))
    (fun s R n => FR (kLp s) R (orbitStep T (a' (kLp s) * (n : ℤ)) x))
    (fun s R n => hFR_le (kLp s) R _)
    (fun t n => F0 (kInf t) (orbitStep T (a' (kInf t) * (n : ℤ)) x))
    Cinf hCinf0 (fun t n => hCinf t _)
    (fun n => by
      have h1 : ∏ j : Fin J, f j (orbitStep T (a j * (n : ℤ)) x) =
          (∏ j ∈ Z0, f' j x) * ∏ k : Fin J', F0 k (orbitStep T (a' k * (n : ℤ)) x) := by
        calc ∏ j : Fin J, f j (orbitStep T (a j * (n : ℤ)) x)
            = ∏ j : Fin J, f' j (orbitStep T (a j * (n : ℤ)) x) :=
              Finset.prod_congr rfl fun j _ => hx_rep j n
          _ = (∏ j ∈ Z0, f' j x) * ∏ k : Fin J', F k (orbitStep T (a' k * (n : ℤ)) x) :=
              hprod_split x n
          _ = (∏ j ∈ Z0, f' j x) * ∏ k : Fin J', F0 k (orbitStep T (a' k * (n : ℤ)) x) := by
              congr 1; exact Finset.prod_congr rfl fun k _ => hx_F0 k n
      rw [h1, hprod_Lp_Inf (fun k => F0 k (orbitStep T (a' k * (n : ℤ)) x))]
      ring)
    (fun R n => by
      have hG'eval : G' R (O'.point (n : ℤ)) =
          S.G R (S.O.point (n : ℤ)) *
            ∏ k : Fin J', FR k R (orbitStep T (a' k * (n : ℤ)) x) := by
        simp only [G', O', ContinuousMap.mul_apply, ContinuousMap.comp_apply,
          ContinuousMap.prod_apply, appendOrbitProjLeft_point, appendOrbitProjRight_point]
        congr 1
        exact Finset.prod_congr rfl fun k _ => hyhat_match k R n
      have hFR_inf : ∀ t : Fin nInf,
          FR (kInf t) R (orbitStep T (a' (kInf t) * (n : ℤ)) x) =
            F0 (kInf t) (orbitStep T (a' (kInf t) * (n : ℤ)) x) := by
        intro t; simp [FR, hkInf_eq t]
      rw [hG'eval, hprod_Lp_Inf (fun k => FR k R (orbitStep T (a' k * (n : ℤ)) x))]
      simp_rw [hFR_inf]
      ring)
    (fun s => Mfn s x) (fun s => (hx_M s).1) (fun s => (hx_M s).2)
    (fun s R => δfn s R x) (fun s R => (hx_δ s R).1) (fun s R => (hx_δ s R).2)
    hx_δ0⟩

private theorem iterated_return_times_from_state
    (hPub : PublishedInputs) :
    ∀ (sizes : List ℕ) (usedBudget : ENNReal) (budget : ENNReal) (w : ℕ → ℂ),
      usedBudget + budget ≤ 1 →
      ReturnStageState usedBudget w →
      IteratedReturnTimes sizes budget w
  | [], usedBudget, budget, w, hsum, S => by
    intro u hu
    exact finish_return_stage S ((le_self_add).trans hsum) u hu
  | J :: rest, usedBudget, budget, w, hsum, S => by
    intro X _ μ _ T hT a ha p hp hpbud f hf
    have hused' : usedBudget + ∑ j : Fin J, (p j)⁻¹ ≤ 1 :=
      (add_le_add_right hpbud usedBudget).trans hsum
    obtain ⟨X', hX'm, hX'1, hX'⟩ :=
      advance_return_stage hPub S X μ T hT J a ha p hp hused' f hf
    refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
    obtain ⟨S'⟩ := hX' x hx
    have hsum' : (usedBudget + ∑ j : Fin J, (p j)⁻¹) + (budget - ∑ j : Fin J, (p j)⁻¹) ≤ 1 := by
      rw [add_assoc, add_tsub_cancel_of_le hpbud]
      exact hsum
    exact iterated_return_times_from_state hPub rest
      (usedBudget + ∑ j : Fin J, (p j)⁻¹) (budget - ∑ j : Fin J, (p j)⁻¹) _ hsum' S'

/-- **Theorem 1.1** (Full multiple-source to multiple-target universal return times):
for any probability-preserving system `(X, μ, T)`, `J ≥ 1`, integer speeds `a₁, …, a_J` (nonnegative
if `T` is non-invertible), and `f_j ∈ L^{p_j}(μ)` with `∑ 1/p_j ≤ 1`, there exists a single
measurable full-measure set `X' ⊆ X` such that for every `x ∈ X'`, every probability-preserving
system `(Y, ν, S)`, every `K ≥ 1`, every admissible speed tuple `b₁, …, b_K`, and every
`g_i ∈ L^{q_i}(ν)` satisfying `∑ 1/p_j + ∑ 1/q_i ≤ 1`, there exists a single measurable `ν`-conull
set `Y' ⊆ Y` on which the averages weighted by any nilsequence `(u_n)` converge simultaneously for
all nilsequences `(u_n)` (including `u_n ≡ 1`). -/
theorem theorem_1_1_proof
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : SpeedsAdmissible T a)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (K : ℕ), 0 < K → ∀ (b : Fin K → ℤ), SpeedsAdmissible S b →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
            ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
              ∀ y ∈ Y', ∀ u : ℤ → ℂ, IsNilsequence u →
                ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
                  u n * (∏ j : Fin J, f j (orbitStep T (a j * n) x)) *
                    (∏ i : Fin K, g i (orbitStep S (b i * n) y)))) atTop (𝓝 L) := by
  have _ := hJ
  have hbud1 : (0 : ENNReal) + ∑ j : Fin J, (p j)⁻¹ ≤ 1 := by simpa using hpsum
  obtain ⟨X', hX'm, hX'1, hX'⟩ :=
    advance_return_stage hPub (empty_return_stage hPub) X μ T hT J a ha p hp hbud1 f hf
  refine ⟨X', hX'm, hX'1, fun x hx Y _ ν _ S hS K _ b hb q hq hqsum g hg => ?_⟩
  obtain ⟨S₁⟩ := hX' x hx
  have hbud2 : (0 + ∑ j : Fin J, (p j)⁻¹) + ∑ i : Fin K, (q i)⁻¹ ≤ 1 := by simpa using hqsum
  obtain ⟨Y', hY'm, hY'1, hY'⟩ :=
    advance_return_stage hPub S₁ Y ν S hS K b hb q hq hbud2 g hg
  refine ⟨Y', hY'm, hY'1, fun y hy u hu => ?_⟩
  obtain ⟨S₂⟩ := hY' y hy
  obtain ⟨L, hL⟩ := finish_return_stage S₂ hbud2 u hu
  refine ⟨L, hL.congr fun N => ?_⟩
  refine cesaro_congr N fun n => ?_
  simp only [one_mul, mul_assoc]

/-- **Theorem 1.2** (Iterated multi-stage multilinear return times):
for any `M ≥ 1` and block lengths `J₁, …, J_M ≥ 1` (`sizes ≠ []`, `∀ J ∈ sizes, 0 < J`),
nested measurable conull sets yield almost-everywhere convergence of the full `M`-system product
against every nilsequence simultaneously throughout the complete Hölder duality range
`∑_{m=1}^M ∑_{j=1}^{J_m} 1/p_{m,j} ≤ 1`. -/
theorem theorem_1_2_proof
    (hPub : PublishedInputs)
    (sizes : List ℕ) (hsizes : sizes ≠ []) (hpos : ∀ J ∈ sizes, 0 < J) :
    IteratedReturnTimes sizes 1 (fun _ => 1) := by
  have _ := hsizes; have _ := hpos
  exact iterated_return_times_from_state hPub sizes 0 1 (fun _ => 1) (by simp)
    (empty_return_stage hPub)

/-! ### Part 2: Optimal Host--Kra orders across the complete Hölder range (§6.3, Theorem 1.3(1)) -/

private lemma intIter_iterate_eq {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (k : ℤ) (n : ℕ) (x : X) :
    (intIter T k)^[n] x = intIter T (k * (n : ℤ)) x := by
  have hfun : orbitStep (T : X → X) k = intIter T k := funext (orbitStep_eq_intIter T k)
  rw [← hfun]
  simpa [orbitStep_eq_intIter] using
    orbitStep_iterate_mul (T := (T : X → X)) (a := k) (Or.inr ⟨T, rfl⟩) n x

private lemma condExp_antitone_ae_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (m : SubSigma α)
    (g : ℕ → α → ℝ) (hg_int : ∀ R, Integrable (g R) μ)
    (hg_nn : ∀ R, 0 ≤ᵐ[μ] g R) (hg_anti : ∀ R, g (R + 1) ≤ᵐ[μ] g R)
    (hg_int0 : Tendsto (fun R => ∫ x, g R x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun R => (μ[g R | m.ms]) x) atTop (𝓝 0) := by
  have hE_nonneg : ∀ᵐ x ∂μ, ∀ R, 0 ≤ (μ[g R | m.ms]) x := by
    rw [ae_all_iff]
    exact fun R => condExp_nonneg (hg_nn R)
  have hE_anti : ∀ᵐ x ∂μ, ∀ R, (μ[g (R + 1) | m.ms]) x ≤ (μ[g R | m.ms]) x := by
    rw [ae_all_iff]
    exact fun R => condExp_mono (hg_int (R + 1)) (hg_int R) (hg_anti R)
  let L : α → ℝ := fun x => ⨅ R : ℕ, (μ[g R | m.ms]) x
  have hL_meas : AEStronglyMeasurable L μ := by
    have hmR : ∀ R, Measurable (μ[g R | m.ms]) := fun R =>
      stronglyMeasurable_condExp.measurable.mono m.le le_rfl
    exact (Measurable.iInf hmR).aestronglyMeasurable
  have hE_tendsto_L : ∀ᵐ x ∂μ, Tendsto (fun R => (μ[g R | m.ms]) x) atTop (𝓝 (L x)) := by
    filter_upwards [hE_nonneg, hE_anti] with x hnn hanti
    have hanti' : Antitone (fun R => (μ[g R | m.ms]) x) := antitone_nat_of_succ_le hanti
    have hbdd : BddBelow (Set.range fun R => (μ[g R | m.ms]) x) :=
      ⟨0, by rintro _ ⟨R, rfl⟩; exact hnn R⟩
    exact tendsto_atTop_ciInf hanti' hbdd
  have hL_nonneg : ∀ᵐ x ∂μ, 0 ≤ L x := by
    filter_upwards [hE_nonneg, hE_tendsto_L] with x hnn ht
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hnn)
  have hL_le : ∀ R, ∀ᵐ x ∂μ, L x ≤ (μ[g R | m.ms]) x := by
    intro R
    filter_upwards [hE_nonneg] with x hnn
    exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn k⟩ R
  have hL_int : Integrable L μ := by
    refine (integrable_condExp (m := m.ms) (f := g 0)).mono' hL_meas ?_
    filter_upwards [hL_nonneg, hL_le 0] with x h1 h2
    rw [Real.norm_of_nonneg h1]
    exact h2
  have hint_E : ∀ R, ∫ x, (μ[g R | m.ms]) x ∂μ = ∫ x, g R x ∂μ := fun R => integral_condExp m.le
  have hint_L_le : ∀ R, ∫ x, L x ∂μ ≤ ∫ x, g R x ∂μ := fun R => by
    rw [← hint_E R]
    exact integral_mono_ae hL_int integrable_condExp (hL_le R)
  have hint_L_le0 : ∫ x, L x ∂μ ≤ 0 :=
    ge_of_tendsto hg_int0 (Filter.Eventually.of_forall hint_L_le)
  have hint_L_ge0 : 0 ≤ ∫ x, L x ∂μ := integral_nonneg_of_ae hL_nonneg
  have hint_L0 : ∫ x, L x ∂μ = 0 := le_antisymm hint_L_le0 hint_L_ge0
  have hL0 : L =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hL_nonneg hL_int).mp hint_L0
  filter_upwards [hE_tendsto_L, hL0] with x ht hLx
  simpa [hLx] using ht

private lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
  rw [Real.mul_rpow (by positivity) (le_trans ha (le_max_left a b))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hba]
    linarith [Real.rpow_nonneg hb p]

private lemma centered_trunc_data {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (m : SubSigma X)
    {p : ENNReal} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : X → ℂ} (hfm : Measurable f) (hfLp : MemLp f p μ) (hcent : μ[f | m.ms] =ᵐ[μ] 0) :
    ∃ (fC : ℕ → X → ℂ) (maj : ℕ → X → ℝ),
      (∀ R, Measurable (fC R) ∧ MemLp (fC R) ⊤ μ ∧ μ[fC R | m.ms] =ᵐ[μ] 0) ∧
      (∀ R, Integrable (maj R) μ ∧ 0 ≤ᵐ[μ] maj R) ∧
      (∀ R, maj (R + 1) ≤ᵐ[μ] maj R) ∧
      Tendsto (fun R => ∫ x, maj R x ∂μ) atTop (𝓝 0) ∧
      (∀ R, ∀ᵐ x ∂μ, ‖f x - fC R x‖ ^ p.toReal ≤ maj R x) := by
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hpRpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpR1
  have hfInt : Integrable f μ := hfLp.integrable hp1
  let fR : ℕ → X → ℂ := fun R x => if ‖f x‖ ≤ (R : ℝ) then f x else 0
  have hfRm : ∀ R, Measurable (fR R) := fun R =>
    Measurable.ite (measurableSet_le hfm.norm measurable_const) hfm measurable_const
  have hfR_bd : ∀ R x, ‖fR R x‖ ≤ (R : ℝ) := fun R x => by
    dsimp [fR]; split_ifs with h; exact h; simp
  have hfRLpTop : ∀ R, MemLp (fR R) ⊤ μ := fun R =>
    memLp_top_of_bound (hfRm R).aestronglyMeasurable (R : ℝ)
      (Filter.Eventually.of_forall (hfR_bd R))
  let r : ℕ → X → ℂ := fun R x => f x - fR R x
  have hrm : ∀ R, Measurable (r R) := fun R => hfm.sub (hfRm R)
  have hrLp : ∀ R, MemLp (r R) p μ := fun R => hfLp.sub ((hfRLpTop R).mono_exponent le_top)
  have hrInt : ∀ R, Integrable (r R) μ := fun R => (hrLp R).integrable hp1
  have hr_eq : ∀ R x, ‖r R x‖ = if ‖f x‖ ≤ (R : ℝ) then 0 else ‖f x‖ := fun R x => by
    dsimp [r, fR]; split_ifs with h <;> simp
  have hr_rpow_int : ∀ R, Integrable (fun x => ‖r R x‖ ^ p.toReal) μ := fun R =>
    integrable_norm_rpow_of_memLp hp1 hptop (hrLp R)
  have hr_rpow_anti : ∀ R x, ‖r (R + 1) x‖ ^ p.toReal ≤ ‖r R x‖ ^ p.toReal := by
    intro R x
    rw [hr_eq (R + 1) x, hr_eq R x]
    by_cases h2 : ‖f x‖ ≤ (R : ℝ)
    · have h1 : ‖f x‖ ≤ (R : ℝ) + 1 := by linarith
      simp [h1, h2]
    · simp only [h2, ↓reduceIte]
      split_ifs
      · rw [Real.zero_rpow hpRpos.ne']
        exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
  have hr_rpow_int0 : Tendsto (fun R => ∫ x, ‖r R x‖ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hdom := hr_rpow_int 0
    have hle : ∀ R x, ‖‖r R x‖ ^ p.toReal‖ ≤ ‖r 0 x‖ ^ p.toReal := by
      intro R x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      induction R with
      | zero => exact le_rfl
      | succ R ih => exact (hr_rpow_anti R x).trans ih
    have hpt0 : ∀ x, Tendsto (fun R => ‖r R x‖ ^ p.toReal) atTop (𝓝 0) := by
      intro x
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖f x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hleR : ‖f x‖ ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
      simp [hr_eq R x, hleR, Real.zero_rpow hpRpos.ne']
    have h := tendsto_integral_of_dominated_convergence (fun x => ‖r 0 x‖ ^ p.toReal)
      (fun R => ((hrm R).norm.pow_const p.toReal).aestronglyMeasurable) hdom
      (fun R => Filter.Eventually.of_forall (hle R))
      (Filter.Eventually.of_forall hpt0)
    simpa using h
  -- Centered truncations `fC R := fR R - μ[fR R | m.ms]`
  let fC : ℕ → X → ℂ := fun R x => fR R x - (μ[fR R | m.ms]) x
  have hfCm : ∀ R, Measurable (fC R) := fun R =>
    (hfRm R).sub (stronglyMeasurable_condExp.measurable.mono m.le le_rfl)
  have hfCLpTop : ∀ R, MemLp (fC R) ⊤ μ := by
    intro R
    have hce_le : ∀ᵐ x ∂μ, ‖(μ[fR R | m.ms]) x‖ ≤ (R : ℝ) := by
      have h1 : (fun x => ‖(μ[fR R | m.ms]) x‖) ≤ᵐ[μ] μ[fun y => ‖fR R y‖ | m.ms] :=
        norm_condExp_le (m := m.ms) (μ := μ) (fR R)
      have h2 : μ[fun y => ‖fR R y‖ | m.ms] ≤ᵐ[μ] μ[fun _ => (R : ℝ) | m.ms] :=
        condExp_mono ((hfRLpTop R).integrable le_top).norm (integrable_const (R : ℝ))
          (Filter.Eventually.of_forall (hfR_bd R))
      have h3 : μ[fun _ => (R : ℝ) | m.ms] =ᵐ[μ] fun _ => (R : ℝ) := by
        rw [condExp_const m.le]
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact hx1.trans (hx2.trans (le_of_eq hx3))
    refine memLp_top_of_bound (hfCm R).aestronglyMeasurable (2 * (R : ℝ)) ?_
    filter_upwards [hce_le] with x hx
    dsimp [fC]
    calc ‖fR R x - (μ[fR R | m.ms]) x‖ ≤ ‖fR R x‖ + ‖(μ[fR R | m.ms]) x‖ := norm_sub_le _ _
      _ ≤ (R : ℝ) + (R : ℝ) := add_le_add (hfR_bd R x) hx
      _ = 2 * (R : ℝ) := by ring
  have hfC_cent : ∀ R, μ[fC R | m.ms] =ᵐ[μ] 0 := by
    intro R
    have h1 := condExp_sub ((hfRLpTop R).integrable le_top)
      (integrable_condExp (m := m.ms) (f := fR R)) m.ms
    have h2 : μ[μ[fR R | m.ms] | m.ms] =ᵐ[μ] μ[fR R | m.ms] :=
      condExp_condExp_of_le le_rfl m.le
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Pi.sub_apply, Pi.zero_apply] at hx1 hx2 ⊢
    change (μ[fR R - μ[fR R | m.ms] | m.ms]) x = 0
    rw [hx1, hx2, sub_self]
  -- Antitone majorant `maj R x := 2^p * (‖r R x‖^p + μ[‖r R‖^p | m.ms] x)`
  let maj : ℕ → X → ℝ := fun R x =>
    (2 : ℝ) ^ p.toReal * (‖r R x‖ ^ p.toReal + (μ[fun y => ‖r R y‖ ^ p.toReal | m.ms]) x)
  have hmaj_int : ∀ R, Integrable (maj R) μ := fun R =>
    ((hr_rpow_int R).add integrable_condExp).const_mul _
  have hmaj_nn : ∀ R, 0 ≤ᵐ[μ] maj R := by
    intro R
    have hce_nn : 0 ≤ᵐ[μ] μ[fun y => ‖r R y‖ ^ p.toReal | m.ms] :=
      condExp_nonneg (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
    filter_upwards [hce_nn] with x hx
    dsimp [maj]
    exact mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx)
  have hmaj_anti : ∀ R, maj (R + 1) ≤ᵐ[μ] maj R := by
    intro R
    have hce_anti : μ[fun y => ‖r (R + 1) y‖ ^ p.toReal | m.ms] ≤ᵐ[μ]
        μ[fun y => ‖r R y‖ ^ p.toReal | m.ms] :=
      condExp_mono (hr_rpow_int (R + 1)) (hr_rpow_int R)
        (Filter.Eventually.of_forall (hr_rpow_anti R))
    filter_upwards [hce_anti] with x hx
    dsimp [maj]
    exact mul_le_mul_of_nonneg_left (add_le_add (hr_rpow_anti R x) hx) (by positivity)
  have hmaj_int0 : Tendsto (fun R => ∫ x, maj R x ∂μ) atTop (𝓝 0) := by
    have heq : ∀ R, ∫ x, maj R x ∂μ =
        ((2 : ℝ) ^ p.toReal * 2) * ∫ x, ‖r R x‖ ^ p.toReal ∂μ := by
      intro R
      dsimp [maj]
      rw [integral_const_mul, integral_add (hr_rpow_int R) integrable_condExp,
        integral_condExp m.le]
      ring
    simp_rw [heq]
    simpa using hr_rpow_int0.const_mul ((2 : ℝ) ^ p.toReal * 2)
  have hmaj_bound : ∀ R, ∀ᵐ x ∂μ, ‖f x - fC R x‖ ^ p.toReal ≤ maj R x := by
    intro R
    have hdecomp : f = fR R + r R := by funext x; simp [r]
    have htail := centered_tail_proof m.le f (fR R) (r R) hfInt (hrInt R) hdecomp hcent
    have hce_nn : 0 ≤ᵐ[μ] μ[fun y => ‖r R y‖ | m.ms] :=
      condExp_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
    have hjens : (fun x => ‖(μ[fun y => ‖r R y‖ | m.ms]) x‖ ^ p.toReal) ≤ᵐ[μ]
        μ[fun y => ‖‖r R y‖‖ ^ p.toReal | m.ms] :=
      Integrable.norm_condExp_rpow_le hpR1 (by simpa using hr_rpow_int R)
    filter_upwards [htail, hce_nn, hjens] with x hx_tail hx_nn hx_jens
    have hnorm_eq : ‖(μ[fun y => ‖r R y‖ | m.ms]) x‖ = (μ[fun y => ‖r R y‖ | m.ms]) x :=
      Real.norm_of_nonneg hx_nn
    have hjens' : ((μ[fun y => ‖r R y‖ | m.ms]) x) ^ p.toReal ≤
        (μ[fun y => ‖r R y‖ ^ p.toReal | m.ms]) x := by
      simpa [hnorm_eq] using hx_jens
    calc ‖f x - fC R x‖ ^ p.toReal
        ≤ (‖r R x‖ + (μ[fun y => ‖r R y‖ | m.ms]) x) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hx_tail hpRpos.le
      _ ≤ (2 : ℝ) ^ p.toReal * (‖r R x‖ ^ p.toReal + ((μ[fun y => ‖r R y‖ | m.ms]) x) ^ p.toReal) :=
          add_rpow_le_two_rpow (norm_nonneg _) hx_nn hpRpos.le
      _ ≤ maj R x := mul_le_mul_of_nonneg_left (add_le_add le_rfl hjens') (by positivity)
  exact ⟨fC, maj, fun R => ⟨hfCm R, hfCLpTop R, hfC_cent R⟩,
    fun R => ⟨hmaj_int R, hmaj_nn R⟩, hmaj_anti, hmaj_int0, hmaj_bound⟩

/-- Core telescoping-to-zero lemma with at most one distinguished (possibly centered-truncated)
`L^p` slot, `numLp` ordinary `L^p` slots (`‖g s R n‖ ≤ ‖f s n‖`), and `numInf` `L^∞` slots. -/
private lemma tendsto_zero_of_hk_approx
    (u : ℕ → ℂ) (U : ℝ) (hU0 : 0 ≤ U) (hu : ∀ n, ‖u n‖ ≤ U)
    (hasDist : Bool) (pDist : ℝ) (hpDist : 1 ≤ pDist)
    (fDist : ℕ → ℂ) (gDist : ℕ → ℕ → ℂ)
    (hNoDist : hasDist = false → (∀ n, fDist n = 1) ∧ (∀ R n, gDist R n = 1))
    (MDist : ℝ) (hMDist0 : 0 ≤ MDist)
    (hMDist : hasDist = true → Tendsto (fun N => cesaro N (fun n => ‖fDist n‖ ^ pDist)) atTop (𝓝 MDist))
    (majDist : ℕ → ℕ → ℝ) (hmajDist : hasDist = true → ∀ R n, ‖fDist n - gDist R n‖ ^ pDist ≤ majDist R n)
    (δDist : ℕ → ℝ) (hδDist0 : ∀ R, 0 ≤ δDist R)
    (hδDist : hasDist = true → ∀ R, Tendsto (fun N => cesaro N (fun n => majDist R n)) atTop (𝓝 (δDist R)))
    (hδDistTend : hasDist = true → Tendsto δDist atTop (𝓝 0))
    (numLp numInf : ℕ)
    (p : Fin numLp → ℝ) (hp : ∀ s, 1 ≤ p s)
    (hsum : (if hasDist then 1 / pDist else 0) + ∑ s : Fin numLp, 1 / p s ≤ 1)
    (f : Fin numLp → ℕ → ℂ) (g : Fin numLp → ℕ → ℕ → ℂ)
    (hgf : ∀ s R n, ‖g s R n‖ ≤ ‖f s n‖)
    (h : Fin numInf → ℕ → ℂ) (C : Fin numInf → ℝ)
    (hC : ∀ t, 0 ≤ C t) (hh : ∀ t n, ‖h t n‖ ≤ C t)
    (M : Fin numLp → ℝ) (hM0 : ∀ s, 0 ≤ M s)
    (hM : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖f s n‖ ^ p s)) atTop (𝓝 (M s)))
    (δ : Fin numLp → ℕ → ℝ) (hδ0 : ∀ s R, 0 ≤ δ s R)
    (hδ : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖f s n - g s R n‖ ^ p s)) atTop (𝓝 (δ s R)))
    (hδTend : ∀ s, Tendsto (δ s) atTop (𝓝 0))
    (hB0 : ∀ R, Tendsto (fun N => cesaro N (fun n =>
      u n * (gDist R n * (∏ s : Fin numLp, g s R n) * ∏ t : Fin numInf, h t n))) atTop (𝓝 0)) :
    Tendsto (fun N => cesaro N (fun n =>
      u n * (fDist n * (∏ s : Fin numLp, f s n) * ∏ t : Fin numInf, h t n))) atTop (𝓝 0) := by
  let A : ℕ → ℂ := fun N => cesaro N (fun n =>
    u n * (fDist n * (∏ s : Fin numLp, f s n) * ∏ t : Fin numInf, h t n))
  let B : ℕ → ℕ → ℂ := fun R N => cesaro N (fun n =>
    u n * (gDist R n * (∏ s : Fin numLp, g s R n) * ∏ t : Fin numInf, h t n))
  -- Reduce to finding `ε R → 0` with `∀ R, ∀ η > 0, ∀ᶠ N, ‖A N - B R N‖ ≤ ε R + η`.
  suffices happrox : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ R, ∀ η > 0, ∀ᶠ N in atTop, ‖A N - B R N‖ ≤ ε R + η by
    rcases happrox with ⟨ε, hε0, hbound⟩
    rw [Metric.tendsto_atTop]
    intro e he
    have he3 : 0 < e / 3 := by positivity
    obtain ⟨R, hR⟩ := (hε0.eventually (eventually_lt_nhds he3)).exists
    have hBR : ∀ᶠ N in atTop, ‖B R N‖ < e / 3 := by
      have h1 := (Metric.tendsto_atTop.mp (hB0 R)) (e / 3) he3
      obtain ⟨N₁, hN₁⟩ := h1
      filter_upwards [eventually_ge_atTop N₁] with N hN
      simpa [dist_zero_right] using hN₁ N hN
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hbound R (e / 3) he3, hBR] with N h1 h2
    rw [dist_zero_right]
    have htri : ‖A N‖ ≤ ‖A N - B R N‖ + ‖B R N‖ := by
      simpa using norm_add_le (A N - B R N) (B R N)
    linarith
  cases hasDist with
  | false =>
    obtain ⟨hfD, hgD⟩ := hNoDist rfl
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hsum
    let ε : ℕ → ℝ := fun R =>
      U * (∏ t : Fin numInf, C t) *
        ∑ s₀ : Fin numLp, (δ s₀ R) ^ (1 / p s₀) *
          ∏ s ∈ Finset.univ.erase s₀, (M s) ^ (1 / p s)
    refine ⟨ε, ?_, fun R η hη => ?_⟩
    · suffices Tendsto (fun R => ∑ s₀ : Fin numLp, (δ s₀ R) ^ (1 / p s₀) *
          ∏ s ∈ Finset.univ.erase s₀, (M s) ^ (1 / p s)) atTop (𝓝 0) by
        simpa [ε] using this.const_mul (U * ∏ t : Fin numInf, C t)
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin numLp)))]
      refine tendsto_finsetSum _ fun s₀ _ => ?_
      have hp_pos : (0 : ℝ) < 1 / p s₀ := by have := hp s₀; positivity
      have h1 : Tendsto (fun R => (δ s₀ R) ^ (1 / p s₀)) atTop (𝓝 ((0 : ℝ) ^ (1 / p s₀))) :=
        (hδTend s₀).rpow_const (Or.inr hp_pos.le)
      rw [Real.zero_rpow hp_pos.ne'] at h1
      simpa using h1.mul_const _
    · let limF : ℕ → ℝ := fun N =>
        U * (∏ t : Fin numInf, C t) *
          ∑ s₀ : Fin numLp, (cesaro N (fun n => ‖f s₀ n - g s₀ R n‖ ^ p s₀)) ^ (1 / p s₀) *
            ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s)
      have hlimF : Tendsto limF atTop (𝓝 (ε R)) := by
        refine Tendsto.const_mul _ (tendsto_finsetSum _ fun s₀ _ => Tendsto.mul ?_ ?_)
        · exact (hδ s₀ R).rpow_const (Or.inr (by have := hp s₀; positivity))
        · exact tendsto_finsetProd _ fun s _ =>
            (hM s).rpow_const (Or.inr (by have := hp s; positivity))
      filter_upwards [hlimF.eventually (gt_mem_nhds (lt_add_of_pos_right (ε R) hη)),
          eventually_gt_atTop 0] with N hNlt hNpos
      have htel := holder_telescope_proof N hNpos u U hu f (fun s => g s R) (fun s n => hgf s R n)
        h C hh p hp hsum
      have hAeq : A N = cesaro N (fun n => u n * (∏ s, f s n) * ∏ t, h t n) :=
        cesaro_congr N fun n => by rw [hfD n]; ring
      have hBeq : B R N = cesaro N (fun n => u n * (∏ s, g s R n) * ∏ t, h t n) :=
        cesaro_congr N fun n => by rw [hgD R n]; ring
      rw [hAeq, hBeq]
      exact htel.trans hNlt.le
  | true =>
    simp only [↓reduceIte] at hsum
    have hMD := hMDist rfl
    have hmaj := hmajDist rfl
    have hδD := hδDist rfl
    have hδDT := hδDistTend rfl
    let pOpt : Option (Fin numLp) → ℝ := Option.elim' pDist p
    have hpOpt : ∀ o, 1 ≤ pOpt o := fun o => by cases o <;> simp [pOpt, hpDist, hp]
    have hsumOpt : ∑ o : Option (Fin numLp), 1 / pOpt o ≤ 1 := by
      rw [Fintype.sum_option]; exact hsum
    let ε : ℕ → ℝ := fun R =>
      U * (∏ t : Fin numInf, C t) *
        ((MDist ^ (1 / pDist) *
          ∑ s₀ : Fin numLp, (δ s₀ R) ^ (1 / p s₀) *
            ∏ s ∈ Finset.univ.erase s₀, (M s) ^ (1 / p s)) +
         (δDist R) ^ (1 / pDist) * ∏ s : Fin numLp, (M s) ^ (1 / p s))
    refine ⟨ε, ?_, fun R η hη => ?_⟩
    · have hterm1 : Tendsto (fun R => MDist ^ (1 / pDist) *
          ∑ s₀ : Fin numLp, (δ s₀ R) ^ (1 / p s₀) *
            ∏ s ∈ Finset.univ.erase s₀, (M s) ^ (1 / p s)) atTop (𝓝 0) := by
        suffices Tendsto (fun R => ∑ s₀ : Fin numLp, (δ s₀ R) ^ (1 / p s₀) *
            ∏ s ∈ Finset.univ.erase s₀, (M s) ^ (1 / p s)) atTop (𝓝 0) by
          simpa using this.const_mul (MDist ^ (1 / pDist))
        rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin numLp)))]
        refine tendsto_finsetSum _ fun s₀ _ => ?_
        have hp_pos : (0 : ℝ) < 1 / p s₀ := by have := hp s₀; positivity
        have h1 : Tendsto (fun R => (δ s₀ R) ^ (1 / p s₀)) atTop (𝓝 ((0 : ℝ) ^ (1 / p s₀))) :=
          (hδTend s₀).rpow_const (Or.inr hp_pos.le)
        rw [Real.zero_rpow hp_pos.ne'] at h1
        simpa using h1.mul_const _
      have hterm2 : Tendsto (fun R => (δDist R) ^ (1 / pDist) *
          ∏ s : Fin numLp, (M s) ^ (1 / p s)) atTop (𝓝 0) := by
        have hp_pos : (0 : ℝ) < 1 / pDist := by positivity
        have h1 : Tendsto (fun R => (δDist R) ^ (1 / pDist)) atTop (𝓝 ((0 : ℝ) ^ (1 / pDist))) :=
          hδDT.rpow_const (Or.inr hp_pos.le)
        rw [Real.zero_rpow hp_pos.ne'] at h1
        simpa using h1.mul_const _
      simpa [ε] using (hterm1.add hterm2).const_mul (U * ∏ t : Fin numInf, C t)
    · let limF : ℕ → ℝ := fun N =>
        U * (∏ t : Fin numInf, C t) *
          (((cesaro N (fun n => ‖fDist n‖ ^ pDist)) ^ (1 / pDist) *
            ∑ s₀ : Fin numLp, (cesaro N (fun n => ‖f s₀ n - g s₀ R n‖ ^ p s₀)) ^ (1 / p s₀) *
              ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s)) +
           (cesaro N (fun n => majDist R n)) ^ (1 / pDist) *
             ∏ s : Fin numLp, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s))
      have hlimF : Tendsto limF atTop (𝓝 (ε R)) := by
        refine Tendsto.const_mul _ (Tendsto.add ?_ ?_)
        · refine Tendsto.mul (hMD.rpow_const (Or.inr (by positivity))) ?_
          refine tendsto_finsetSum _ fun s₀ _ => Tendsto.mul ?_ ?_
          · exact (hδ s₀ R).rpow_const (Or.inr (by have := hp s₀; positivity))
          · exact tendsto_finsetProd _ fun s _ =>
              (hM s).rpow_const (Or.inr (by have := hp s; positivity))
        · refine Tendsto.mul ((hδD R).rpow_const (Or.inr (by positivity))) ?_
          exact tendsto_finsetProd _ fun s _ =>
            (hM s).rpow_const (Or.inr (by have := hp s; positivity))
      filter_upwards [hlimF.eventually (gt_mem_nhds (lt_add_of_pos_right (ε R) hη)),
          eventually_gt_atTop 0] with N hNlt hNpos
      -- Intermediate average `mid N`: keep `fDist` fixed, truncate `f s` to `g s R`.
      let midN : ℂ := cesaro N (fun n =>
        u n * (fDist n * (∏ s : Fin numLp, g s R n) * ∏ t : Fin numInf, h t n))
      -- Bound 1: `‖A N - midN‖` via `holder_telescope_proof` on `Option (Fin numLp)`.
      have hbound1 : ‖A N - midN‖ ≤
          U * (∏ t : Fin numInf, C t) *
            ((cesaro N (fun n => ‖fDist n‖ ^ pDist)) ^ (1 / pDist) *
              ∑ s₀ : Fin numLp, (cesaro N (fun n => ‖f s₀ n - g s₀ R n‖ ^ p s₀)) ^ (1 / p s₀) *
                ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s)) := by
        let f1 : Option (Fin numLp) → ℕ → ℂ := Option.elim' fDist f
        let g1 : Option (Fin numLp) → ℕ → ℂ := Option.elim' fDist (fun s => g s R)
        have hgf1 : ∀ o n, ‖g1 o n‖ ≤ ‖f1 o n‖ := fun o n => by
          cases o with
          | none => exact le_rfl
          | some s => exact hgf s R n
        have htel1 := holder_telescope_proof N hNpos u U hu f1 g1 hgf1 h C hh pOpt hpOpt hsumOpt
        have hA1 : A N = cesaro N (fun n => u n * (∏ o, f1 o n) * ∏ t, h t n) :=
          cesaro_congr N fun n => by rw [Fintype.prod_option]; simp [f1]; ring
        have hM1 : midN = cesaro N (fun n => u n * (∏ o, g1 o n) * ∏ t, h t n) :=
          cesaro_congr N fun n => by rw [Fintype.prod_option]; simp [g1]; ring
        rw [hA1, hM1]
        refine htel1.trans (le_of_eq ?_)
        congr 1
        rw [Fintype.sum_option]
        have hnone0 : (cesaro N (fun n => ‖f1 none n - g1 none n‖ ^ pOpt none)) ^ (1 / pOpt none) = 0 := by
          have hppos : (0 : ℝ) < pDist := lt_of_lt_of_le zero_lt_one hpDist
          have h1pos : (0 : ℝ) < 1 / pDist := by positivity
          have hzero : cesaro N (fun n => ‖fDist n - fDist n‖ ^ pDist) = 0 := by
            simp [cesaro, Real.zero_rpow hppos.ne']
          simp only [f1, g1, pOpt, Option.elim'_none]
          rw [hzero, Real.zero_rpow h1pos.ne']
        rw [hnone0, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        have herase : ∏ o ∈ Finset.univ.erase (some s₀),
              (cesaro N (fun n => ‖f1 o n‖ ^ pOpt o)) ^ (1 / pOpt o) =
            (cesaro N (fun n => ‖fDist n‖ ^ pDist)) ^ (1 / pDist) *
              ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) := by
          have hmem : (none : Option (Fin numLp)) ∈ Finset.univ.erase (some s₀) := by simp
          rw [← Finset.mul_prod_erase _ _ hmem]
          congr 1
          have heq_set : (Finset.univ.erase (some s₀)).erase none =
              (Finset.univ.erase s₀).map ⟨some, Option.some_injective _⟩ := by
            ext o; cases o <;> simp
          rw [heq_set, Finset.prod_map]
          rfl
        rw [herase]
        simp only [f1, g1, pOpt, Option.elim'_some]
        ring
      -- Bound 2: `‖midN - B R N‖` via `holder_telescope_proof` on `Option (Fin numLp)`.
      have hbound2 : ‖midN - B R N‖ ≤
          U * (∏ t : Fin numInf, C t) *
            ((cesaro N (fun n => majDist R n)) ^ (1 / pDist) *
              ∏ s : Fin numLp, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s)) := by
        let f2 : Option (Fin numLp) → ℕ → ℂ := Option.elim' (fun n => fDist n - gDist R n) (fun s => g s R)
        let g2 : Option (Fin numLp) → ℕ → ℂ := Option.elim' (fun _ => 0) (fun s => g s R)
        have hgf2 : ∀ o n, ‖g2 o n‖ ≤ ‖f2 o n‖ := fun o n => by
          cases o with
          | none => simp [g2]
          | some s => exact le_rfl
        have htel2 := holder_telescope_proof N hNpos u U hu f2 g2 hgf2 h C hh pOpt hpOpt hsumOpt
        have hdiff_eq : midN - B R N =
            cesaro N (fun n => u n * (∏ o, f2 o n) * ∏ t, h t n) -
            cesaro N (fun n => u n * (∏ o, g2 o n) * ∏ t, h t n) := by
          have hg2zero : cesaro N (fun n => u n * (∏ o, g2 o n) * ∏ t, h t n) = 0 := by
            have : ∀ n, u n * (∏ o, g2 o n) * ∏ t, h t n = 0 := fun n => by
              rw [Fintype.prod_option]; simp [g2]
            simp_rw [this]
            simp [cesaro]
          rw [hg2zero, sub_zero]
          unfold midN B cesaro
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only
          rw [Fintype.prod_option]
          simp only [f2, Option.elim'_none, Option.elim'_some]
          ring
        rw [hdiff_eq]
        refine htel2.trans ?_
        have hCprod : 0 ≤ U * ∏ t : Fin numInf, C t :=
          mul_nonneg hU0 (Finset.prod_nonneg fun t _ => hC t)
        refine mul_le_mul_of_nonneg_left ?_ hCprod
        rw [Fintype.sum_option]
        have hsome0 : ∑ s₀ : Fin numLp,
            (cesaro N (fun n => ‖f2 (some s₀) n - g2 (some s₀) n‖ ^ pOpt (some s₀))) ^ (1 / pOpt (some s₀)) *
              ∏ o ∈ Finset.univ.erase (some s₀), (cesaro N (fun n => ‖f2 o n‖ ^ pOpt o)) ^ (1 / pOpt o) = 0 := by
          refine Finset.sum_eq_zero fun s₀ _ => ?_
          have hppos : (0 : ℝ) < p s₀ := lt_of_lt_of_le zero_lt_one (hp s₀)
          have h1pos : (0 : ℝ) < 1 / p s₀ := by positivity
          have hzero : cesaro N (fun n => ‖g s₀ R n - g s₀ R n‖ ^ p s₀) = 0 := by
            simp [cesaro, Real.zero_rpow hppos.ne']
          simp only [f2, g2, pOpt, Option.elim'_some]
          rw [hzero, Real.zero_rpow h1pos.ne', zero_mul]
        rw [hsome0, add_zero]
        have herase_none : ∏ o ∈ Finset.univ.erase (none : Option (Fin numLp)),
              (cesaro N (fun n => ‖f2 o n‖ ^ pOpt o)) ^ (1 / pOpt o) =
            ∏ s : Fin numLp, (cesaro N (fun n => ‖g s R n‖ ^ p s)) ^ (1 / p s) := by
          have heq_set : Finset.univ.erase (none : Option (Fin numLp)) =
              Finset.univ.map ⟨some, Option.some_injective _⟩ := by
            ext o; cases o <;> simp
          rw [heq_set, Finset.prod_map]
          rfl
        rw [herase_none]
        simp only [f2, g2, pOpt, Option.elim'_none, sub_zero]
        have hdist_le : (cesaro N (fun n => ‖fDist n - gDist R n‖ ^ pDist)) ^ (1 / pDist) ≤
            (cesaro N (fun n => majDist R n)) ^ (1 / pDist) := by
          refine Real.rpow_le_rpow ?_ ?_ (by positivity)
          · unfold cesaro
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (norm_nonneg _) _)
          · unfold cesaro
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun n _ => hmaj R n) (by positivity)
        have hprod_le : ∏ s : Fin numLp, (cesaro N (fun n => ‖g s R n‖ ^ p s)) ^ (1 / p s) ≤
            ∏ s : Fin numLp, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) := by
          have hnn : ∀ s : Fin numLp, 0 ≤ (cesaro N (fun n => ‖g s R n‖ ^ p s)) ^ (1 / p s) :=
            fun s => Real.rpow_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (norm_nonneg _) _)) _
          have hle : ∀ s : Fin numLp,
              (cesaro N (fun n => ‖g s R n‖ ^ p s)) ^ (1 / p s) ≤
              (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) := fun s =>
            Real.rpow_le_rpow
              (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (norm_nonneg _) _))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
                Real.rpow_le_rpow (norm_nonneg _) (hgf s R n) (by have := hp s; linarith))
                (by positivity))
              (by have := hp s; positivity)
          have hind : ∀ S : Finset (Fin numLp),
              ∏ s ∈ S, (cesaro N (fun n => ‖g s R n‖ ^ p s)) ^ (1 / p s) ≤
              ∏ s ∈ S, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) := fun S => by
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun s _ => hnn s)
                ((hnn a).trans (hle a))
          exact hind Finset.univ
        refine mul_le_mul hdist_le hprod_le ?_ ?_
        · exact Finset.prod_nonneg fun s _ => Real.rpow_nonneg
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (norm_nonneg _) _)) _
        · refine Real.rpow_nonneg ?_ _
          unfold cesaro
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
            (Real.rpow_nonneg (norm_nonneg _) _).trans (hmaj R n))
      have htri : ‖A N - B R N‖ ≤ ‖A N - midN‖ + ‖midN - B R N‖ := by
        have hsub : A N - B R N = (A N - midN) + (midN - B R N) := by ring
        rw [hsub]; exact norm_add_le _ _
      have hsum_le : ‖A N - midN‖ + ‖midN - B R N‖ ≤ limF N := by
        dsimp [limF]; linarith
      exact (htri.trans hsum_le).trans hNlt.le

private structure HKVanishState (usedBudget : ENNReal) (step : ℕ) (w : ℕ → ℂ) where
  O : OrbitSpace
  hO : AdmissibleOrbit O
  G : ℕ → C(O.Space, ℂ)
  hVan : ∀ R, ∀ u : ℤ → ℂ, IsNilsequenceOfStep step u →
    Tendsto (fun N => cesaro N (fun n : ℕ => u n * G R (O.point (n : ℤ)))) atTop (𝓝 0)
  hasDist : Bool
  pDist : ℝ
  hpDist : 1 ≤ pDist
  fDist : ℕ → ℂ
  gDist : ℕ → ℕ → ℂ
  hNoDist : hasDist = false → (∀ n, fDist n = 1) ∧ (∀ R n, gDist R n = 1)
  MDist : ℝ
  hMDist0 : 0 ≤ MDist
  hMDist : hasDist = true → Tendsto (fun N => cesaro N (fun n => ‖fDist n‖ ^ pDist)) atTop (𝓝 MDist)
  majDist : ℕ → ℕ → ℝ
  hmajDist : hasDist = true → ∀ R n, ‖fDist n - gDist R n‖ ^ pDist ≤ majDist R n
  δDist : ℕ → ℝ
  hδDist0 : ∀ R, 0 ≤ δDist R
  hδDist : hasDist = true → ∀ R, Tendsto (fun N => cesaro N (fun n => majDist R n)) atTop (𝓝 (δDist R))
  hδDistTend : hasDist = true → Tendsto δDist atTop (𝓝 0)
  numLp : ℕ
  numInf : ℕ
  p : Fin numLp → ℝ
  hp : ∀ s, 1 ≤ p s
  hbudget : (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
      ∑ s : Fin numLp, ENNReal.ofReal (1 / p s) ≤ usedBudget
  f : Fin numLp → ℕ → ℂ
  g : Fin numLp → ℕ → ℕ → ℂ
  hgf : ∀ s R n, ‖g s R n‖ ≤ ‖f s n‖
  h : Fin numInf → ℕ → ℂ
  C : Fin numInf → ℝ
  hC : ∀ t, 0 ≤ C t
  hh : ∀ t n, ‖h t n‖ ≤ C t
  hw : ∀ n : ℕ, w n = fDist n * (∏ s : Fin numLp, f s n) * (∏ t : Fin numInf, h t n)
  hG : ∀ (R n : ℕ), G R (O.point (n : ℤ)) =
    gDist R n * (∏ s : Fin numLp, g s R n) * (∏ t : Fin numInf, h t n)
  M : Fin numLp → ℝ
  hM_nonneg : ∀ s, 0 ≤ M s
  hM : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖f s n‖ ^ p s)) atTop (𝓝 (M s))
  δ : Fin numLp → ℕ → ℝ
  hδ_nonneg : ∀ s R, 0 ≤ δ s R
  hδ : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖f s n - g s R n‖ ^ p s)) atTop (𝓝 (δ s R))
  hδ0 : ∀ s, Tendsto (δ s) atTop (𝓝 0)

private theorem finish_hk_vanish_stage {usedBudget : ENNReal} {step : ℕ} {w : ℕ → ℂ}
    (S : HKVanishState usedBudget step w) (hused : usedBudget ≤ 1)
    (u : ℤ → ℂ) (hu : IsNilsequenceOfStep step u) :
    Tendsto (fun N => cesaro N (fun n : ℕ => u n * w n)) atTop (𝓝 0) := by
  obtain ⟨U, hU0, hU⟩ := isNilsequenceOfStep_bdd hu
  have hsum_real : (if S.hasDist then 1 / S.pDist else 0) + ∑ s : Fin S.numLp, 1 / S.p s ≤ 1 := by
    have h1 : ENNReal.ofReal ((if S.hasDist then 1 / S.pDist else 0) +
        ∑ s : Fin S.numLp, 1 / S.p s) ≤ 1 := by
      rw [ENNReal.ofReal_add (by split_ifs <;> have := S.hpDist <;> positivity)
          (Finset.sum_nonneg fun s _ => by have := S.hp s; positivity),
        ENNReal.ofReal_sum_of_nonneg (fun s _ => by have := S.hp s; positivity)]
      have hite : ENNReal.ofReal (if S.hasDist then 1 / S.pDist else 0) =
          if S.hasDist then ENNReal.ofReal (1 / S.pDist) else 0 := by
        split_ifs <;> simp
      rw [hite]
      exact S.hbudget.trans hused
    exact ENNReal.ofReal_le_one.mp h1
  have hres := tendsto_zero_of_hk_approx (fun n : ℕ => u (n : ℤ)) U hU0 (fun n => hU (n : ℤ))
    S.hasDist S.pDist S.hpDist S.fDist S.gDist S.hNoDist S.MDist S.hMDist0 S.hMDist
    S.majDist S.hmajDist S.δDist S.hδDist0 S.hδDist S.hδDistTend
    S.numLp S.numInf S.p S.hp hsum_real S.f S.g S.hgf S.h S.C S.hC S.hh
    S.M S.hM_nonneg S.hM S.δ S.hδ_nonneg S.hδ S.hδ0
    (fun R => (S.hVan R u hu).congr fun N => cesaro_congr N fun n => by rw [S.hG R n])
  exact hres.congr fun N => cesaro_congr N fun n => by rw [S.hw n]

private def mkHKVanishFromReturn
    {usedBudget extraBudget : ENNReal} {w wExtra : ℕ → ℂ} {step : ℕ}
    (S : ReturnStageState usedBudget w) (hSc : S.c = 1)
    (O' : OrbitSpace) (hO' : AdmissibleOrbit O')
    (G' : ℕ → C(O'.Space, ℂ))
    (hVan' : ∀ R, ∀ u : ℤ → ℂ, IsNilsequenceOfStep step u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * G' R (O'.point (n : ℤ)))) atTop (𝓝 0))
    (hasDist : Bool) (pDist : ℝ) (hpDist : 1 ≤ pDist)
    (fDist : ℕ → ℂ) (gDist : ℕ → ℕ → ℂ)
    (hNoDist : hasDist = false → (∀ n, fDist n = 1) ∧ (∀ R n, gDist R n = 1))
    (MDist : ℝ) (hMDist0 : 0 ≤ MDist)
    (hMDist : hasDist = true → Tendsto (fun N => cesaro N (fun n => ‖fDist n‖ ^ pDist)) atTop (𝓝 MDist))
    (majDist : ℕ → ℕ → ℝ) (hmajDist : hasDist = true → ∀ R n, ‖fDist n - gDist R n‖ ^ pDist ≤ majDist R n)
    (δDist : ℕ → ℝ) (hδDist0 : ∀ R, 0 ≤ δDist R)
    (hδDist : hasDist = true → ∀ R, Tendsto (fun N => cesaro N (fun n => majDist R n)) atTop (𝓝 (δDist R)))
    (hδDistTend : hasDist = true → Tendsto δDist atTop (𝓝 0))
    (nLp nInf : ℕ)
    (pNew : Fin nLp → ℝ) (hpNew : ∀ s, 1 ≤ pNew s)
    (hbudNew : (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
      ∑ s : Fin nLp, ENNReal.ofReal (1 / pNew s) ≤ extraBudget)
    (fNew : Fin nLp → ℕ → ℂ) (gNew : Fin nLp → ℕ → ℕ → ℂ)
    (hgfNew : ∀ s R n, ‖gNew s R n‖ ≤ ‖fNew s n‖)
    (hNew : Fin nInf → ℕ → ℂ) (CNew : Fin nInf → ℝ)
    (hCNew : ∀ t, 0 ≤ CNew t) (hhNew : ∀ t n, ‖hNew t n‖ ≤ CNew t)
    (hwExtra : ∀ n, wExtra n = fDist n * (∏ s : Fin nLp, fNew s n) * (∏ t : Fin nInf, hNew t n))
    (hG' : ∀ (R n : ℕ), G' R (O'.point (n : ℤ)) =
      S.G R (S.O.point (n : ℤ)) * (gDist R n * (∏ s : Fin nLp, gNew s R n) * (∏ t : Fin nInf, hNew t n)))
    (MNew : Fin nLp → ℝ) (hMNew0 : ∀ s, 0 ≤ MNew s)
    (hMNew : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖fNew s n‖ ^ pNew s)) atTop (𝓝 (MNew s)))
    (δNew : Fin nLp → ℕ → ℝ) (hδNew0 : ∀ s R, 0 ≤ δNew s R)
    (hδNew : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖fNew s n - gNew s R n‖ ^ pNew s))
      atTop (𝓝 (δNew s R)))
    (hδNewTend : ∀ s, Tendsto (δNew s) atTop (𝓝 0)) :
    HKVanishState (usedBudget + extraBudget) step (fun n => w n * wExtra n) where
  O := O'
  hO := hO'
  G := G'
  hVan := hVan'
  hasDist := hasDist
  pDist := pDist
  hpDist := hpDist
  fDist := fDist
  gDist := gDist
  hNoDist := hNoDist
  MDist := MDist
  hMDist0 := hMDist0
  hMDist := hMDist
  majDist := majDist
  hmajDist := hmajDist
  δDist := δDist
  hδDist0 := hδDist0
  hδDist := hδDist
  hδDistTend := hδDistTend
  numLp := S.numLp + nLp
  numInf := S.numInf + nInf
  p := Fin.addCases S.p pNew
  hp := fun s => Fin.addCases (fun s₁ => by simpa using S.hp s₁)
    (fun s₂ => by simpa using hpNew s₂) s
  hbudget := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    calc (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
            ((∑ s, ENNReal.ofReal (1 / S.p s)) + ∑ s, ENNReal.ofReal (1 / pNew s))
        = (∑ s, ENNReal.ofReal (1 / S.p s)) +
            ((if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
              ∑ s, ENNReal.ofReal (1 / pNew s)) := by ac_rfl
      _ ≤ usedBudget + extraBudget := add_le_add S.hbudget hbudNew
  f := Fin.addCases S.f fNew
  g := Fin.addCases S.g gNew
  hgf := fun s R n => Fin.addCases (fun s₁ => by simpa using S.hgf s₁ R n)
    (fun s₂ => by simpa using hgfNew s₂ R n) s
  h := Fin.addCases S.h hNew
  C := Fin.addCases S.C CNew
  hC := fun t => Fin.addCases (fun t₁ => by simpa using S.hC t₁)
    (fun t₂ => by simpa using hCNew t₂) t
  hh := fun t n => Fin.addCases (fun t₁ => by simpa using S.hh t₁ n)
    (fun t₂ => by simpa using hhNew t₂ n) t
  hw := fun n => by
    have hSw := S.hw n
    rw [hSc, one_mul] at hSw
    rw [hSw, hwExtra n, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  hG := fun R n => by
    have hSG := S.hG R n
    rw [hSc, one_mul, one_mul] at hSG
    rw [hG' R n, hSG, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  M := Fin.addCases S.M MNew
  hM_nonneg := fun s => Fin.addCases (fun s₁ => by simpa using S.hM_nonneg s₁)
    (fun s₂ => by simpa using hMNew0 s₂) s
  hM := fun s => Fin.addCases (fun s₁ => by simpa using S.hM s₁)
    (fun s₂ => by simpa using hMNew s₂) s
  δ := Fin.addCases S.δ δNew
  hδ_nonneg := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ_nonneg s₁ R)
    (fun s₂ => by simpa using hδNew0 s₂ R) s
  hδ := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ s₁ R)
    (fun s₂ => by simpa using hδNew s₂ R) s
  hδ0 := fun s => Fin.addCases (fun s₁ => by simpa using S.hδ0 s₁)
    (fun s₂ => by simpa using hδNewTend s₂) s

private def appendHKVanishState
    {usedBudget extraBudget : ENNReal} {w wExtra : ℕ → ℂ} {stepOld stepNew : ℕ}
    (S : HKVanishState usedBudget stepOld w)
    (O' : OrbitSpace) (hO' : AdmissibleOrbit O')
    (G' : ℕ → C(O'.Space, ℂ))
    (hVan' : ∀ R, ∀ u : ℤ → ℂ, IsNilsequenceOfStep stepNew u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * G' R (O'.point (n : ℤ)))) atTop (𝓝 0))
    (nLp nInf : ℕ)
    (pNew : Fin nLp → ℝ) (hpNew : ∀ s, 1 ≤ pNew s)
    (hbudNew : ∑ s : Fin nLp, ENNReal.ofReal (1 / pNew s) ≤ extraBudget)
    (fNew : Fin nLp → ℕ → ℂ) (gNew : Fin nLp → ℕ → ℕ → ℂ)
    (hgfNew : ∀ s R n, ‖gNew s R n‖ ≤ ‖fNew s n‖)
    (hNew : Fin nInf → ℕ → ℂ) (CNew : Fin nInf → ℝ)
    (hCNew : ∀ t, 0 ≤ CNew t) (hhNew : ∀ t n, ‖hNew t n‖ ≤ CNew t)
    (hwExtra : ∀ n, wExtra n = (∏ s : Fin nLp, fNew s n) * (∏ t : Fin nInf, hNew t n))
    (hG' : ∀ (R n : ℕ), G' R (O'.point (n : ℤ)) =
      S.G R (S.O.point (n : ℤ)) * ((∏ s : Fin nLp, gNew s R n) * (∏ t : Fin nInf, hNew t n)))
    (MNew : Fin nLp → ℝ) (hMNew0 : ∀ s, 0 ≤ MNew s)
    (hMNew : ∀ s, Tendsto (fun N => cesaro N (fun n => ‖fNew s n‖ ^ pNew s)) atTop (𝓝 (MNew s)))
    (δNew : Fin nLp → ℕ → ℝ) (hδNew0 : ∀ s R, 0 ≤ δNew s R)
    (hδNew : ∀ s R, Tendsto (fun N => cesaro N (fun n => ‖fNew s n - gNew s R n‖ ^ pNew s))
      atTop (𝓝 (δNew s R)))
    (hδNewTend : ∀ s, Tendsto (δNew s) atTop (𝓝 0)) :
    HKVanishState (usedBudget + extraBudget) stepNew (fun n => w n * wExtra n) where
  O := O'
  hO := hO'
  G := G'
  hVan := hVan'
  hasDist := S.hasDist
  pDist := S.pDist
  hpDist := S.hpDist
  fDist := S.fDist
  gDist := S.gDist
  hNoDist := S.hNoDist
  MDist := S.MDist
  hMDist0 := S.hMDist0
  hMDist := S.hMDist
  majDist := S.majDist
  hmajDist := S.hmajDist
  δDist := S.δDist
  hδDist0 := S.hδDist0
  hδDist := S.hδDist
  hδDistTend := S.hδDistTend
  numLp := S.numLp + nLp
  numInf := S.numInf + nInf
  p := Fin.addCases S.p pNew
  hp := fun s => Fin.addCases (fun s₁ => by simpa using S.hp s₁)
    (fun s₂ => by simpa using hpNew s₂) s
  hbudget := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [← add_assoc]
    exact add_le_add S.hbudget hbudNew
  f := Fin.addCases S.f fNew
  g := Fin.addCases S.g gNew
  hgf := fun s R n => Fin.addCases (fun s₁ => by simpa using S.hgf s₁ R n)
    (fun s₂ => by simpa using hgfNew s₂ R n) s
  h := Fin.addCases S.h hNew
  C := Fin.addCases S.C CNew
  hC := fun t => Fin.addCases (fun t₁ => by simpa using S.hC t₁)
    (fun t₂ => by simpa using hCNew t₂) t
  hh := fun t n => Fin.addCases (fun t₁ => by simpa using S.hh t₁ n)
    (fun t₂ => by simpa using hhNew t₂ n) t
  hw := fun n => by
    rw [S.hw n, hwExtra n, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  hG := fun R n => by
    rw [hG' R n, S.hG R n, Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  M := Fin.addCases S.M MNew
  hM_nonneg := fun s => Fin.addCases (fun s₁ => by simpa using S.hM_nonneg s₁)
    (fun s₂ => by simpa using hMNew0 s₂) s
  hM := fun s => Fin.addCases (fun s₁ => by simpa using S.hM s₁)
    (fun s₂ => by simpa using hMNew s₂) s
  δ := Fin.addCases S.δ δNew
  hδ_nonneg := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ_nonneg s₁ R)
    (fun s₂ => by simpa using hδNew0 s₂ R) s
  hδ := fun s R => Fin.addCases (fun s₁ => by simpa using S.hδ s₁ R)
    (fun s₂ => by simpa using hδNew s₂ R) s
  hδ0 := fun s => Fin.addCases (fun s₁ => by simpa using S.hδ0 s₁)
    (fun s₂ => by simpa using hδNewTend s₂) s

private lemma advance_return_stage_inv_unit
    (hPub : PublishedInputs)
    {usedBudget : ENNReal} {w : ℕ → ℂ}
    (S : ReturnStageState usedBudget w) (hSc : S.c = 1)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', ∃ S' : ReturnStageState (usedBudget + ∑ j : Fin J, (p j)⁻¹)
        (fun n => w n * ∏ j : Fin J, f j (intIter T (a j * n) x)), S'.c = 1 := by
  classical
  choose f0 hf0m hff0 hf0Lp hf0top using fun j => exists_measurable_memLp_rep (hf j)
  have hae_rep : ∀ᵐ x ∂μ, ∀ (j : Fin J) (n : ℕ),
      f j (intIter T (a j * (n : ℤ)) x) = f0 j (intIter T (a j * (n : ℤ)) x) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae (hff0 j)
  let FR : Fin J → ℕ → X → ℂ := fun j R x =>
    if p j = ⊤ then f0 j x else if ‖f0 j x‖ ≤ (R : ℝ) then f0 j x else 0
  have hFRm : ∀ j R, Measurable (FR j R) := fun j R => by
    dsimp [FR]; by_cases hpj : p j = ⊤
    · simp only [hpj, ↓reduceIte]; exact hf0m j
    · simp only [hpj, ↓reduceIte]
      exact Measurable.ite (measurableSet_le (hf0m j).norm measurable_const) (hf0m j) measurable_const
  have hFR_bdd : ∀ j R, MemLp (FR j R) ⊤ μ := fun j R => by
    dsimp [FR]; by_cases hpj : p j = ⊤
    · simp only [hpj, ↓reduceIte]; exact hpj ▸ hf0Lp j
    · simp only [hpj, ↓reduceIte]
      refine memLp_top_of_bound (Measurable.ite (measurableSet_le (hf0m j).norm measurable_const)
        (hf0m j) measurable_const).aestronglyMeasurable (R : ℝ)
        (Filter.Eventually.of_forall fun x => by split_ifs with h; exact h; simp)
  have hFR_le : ∀ j R x, ‖FR j R x‖ ≤ ‖f0 j x‖ := fun j R x => by
    dsimp [FR]; split_ifs <;> simp
  let LpSet : Finset (Fin J) := Finset.univ.filter fun j => p j ≠ ⊤
  let InfSet : Finset (Fin J) := Finset.univ.filter fun j => p j = ⊤
  let nLp : ℕ := LpSet.card
  let nInf : ℕ := InfSet.card
  let eLp : Fin nLp ≃ LpSet := (Fintype.equivFinOfCardEq (Fintype.card_coe LpSet)).symm
  let eInf : Fin nInf ≃ InfSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InfSet)).symm
  let kLp : Fin nLp → Fin J := fun s => (eLp s).1
  let kInf : Fin nInf → Fin J := fun t => (eInf t).1
  have hkLp_ne : ∀ s, p (kLp s) ≠ ⊤ := fun s => (Finset.mem_filter.mp (eLp s).2).2
  have hkInf_eq : ∀ t, p (kInf t) = ⊤ := fun t => (Finset.mem_filter.mp (eInf t).2).2
  choose Cinf hCinf0 hCinf using fun t : Fin nInf => hf0top (kInf t) (hkInf_eq t)
  let pR : Fin nLp → ℝ := fun s => (p (kLp s)).toReal
  have hpR_ge1 : ∀ s, 1 ≤ pR s := fun s => by
    simpa [pR] using ENNReal.toReal_mono (hkLp_ne s) (hp (kLp s))
  let Ta : Fin J → X → X := fun j => intIter T (a j)
  have hTa_mp : ∀ j, MeasurePreserving (Ta j) μ μ := fun j => measurePreserving_intIter T hT (a j)
  let Mfn : Fin nLp → X → ℝ := fun s =>
    μ[fun x => ‖f0 (kLp s) x‖ ^ pR s | StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  let δfn : Fin nLp → ℕ → X → ℝ := fun s R =>
    μ[fun x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s |
      StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  have hae_birk : ∀ᵐ x ∂μ,
      (∀ s : Fin nLp, 0 ≤ Mfn s x ∧
        Tendsto (fun N => cesaro N (fun n => ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (Mfn s x))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R x ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x) -
            FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (δfn s R x))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R x) atTop (𝓝 0)) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro s
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) (hf0Lp (kLp s))
      have hnn : ∀ᵐ x ∂μ, 0 ≤ Mfn s x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro R
      have hdiffLp : MemLp (fun x => f0 (kLp s) x - FR (kLp s) R x) (p (kLp s)) μ :=
        (hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) R).mono_exponent le_top)
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) hdiffLp
      have hnn : ∀ᵐ x ∂μ, 0 ≤ δfn s R x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s
      have hpos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      let gR : ℕ → X → ℝ := fun R x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s
      have hgR_eq : ∀ R x, gR R x = if ‖f0 (kLp s) x‖ ≤ (R : ℝ) then 0 else ‖f0 (kLp s) x‖ ^ pR s := by
        intro R x; dsimp [gR, FR]; simp only [hkLp_ne s, ↓reduceIte]
        split_ifs with h; simp [Real.zero_rpow hpos.ne']; simp
      have hgR_anti : ∀ R x, gR (R + 1) x ≤ gR R x := by
        intro R x; rw [hgR_eq (R + 1) x, hgR_eq R x]
        by_cases h2 : ‖f0 (kLp s) x‖ ≤ (R : ℝ)
        · have h1 : ‖f0 (kLp s) x‖ ≤ (R : ℝ) + 1 := by linarith
          simp [h1, h2]
        · simp only [h2, ↓reduceIte]; split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
      have hgR_int0 : Integrable (gR 0) μ :=
        integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s)
          ((hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) 0).mono_exponent le_top))
      have hgR_zero : ∀ x, Tendsto (fun R => gR R x) atTop (𝓝 0) := fun x => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖f0 (kLp s) x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        simp [hgR_eq R x, hR₀.trans (Nat.cast_le.mpr hR)]
      exact condExp_antitone_tendsto_zero
        ⟨StatLean.TimeSeries.invariantSigma (Ta (kLp s)), StatLean.TimeSeries.invariantSigma_le _⟩
        gR (fun R => (((hf0m (kLp s)).sub (hFRm (kLp s) R)).norm).pow_const (pR s))
        (fun R x => Real.rpow_nonneg (norm_nonneg _) _) hgR_anti hgR_int0 hgR_zero
  let hcod : ℕ → X → ℂ := fun m =>
    if hk : (Nat.unpair m).1 < J then FR ⟨(Nat.unpair m).1, hk⟩ (Nat.unpair m).2 else fun _ => 0
  have hhcod : ∀ m, MemLp (hcod m) ⊤ μ := fun m => by
    dsimp [hcod]; split_ifs with hk; exact hFR_bdd ⟨(Nat.unpair m).1, hk⟩ _; exact memLp_const 0
  have hhcod_pair : ∀ (j : Fin J) (R : ℕ), hcod (Nat.pair j.val R) = FR j R := fun j R => by
    simp [hcod, Nat.unpair_pair, j.isLt]
  obtain ⟨K, _, _, _, _, _, ν, _, S_K, hSK, Φ, φ, hΦ, hΦeq, hΦae, _⟩ :=
    exists_compact_shift_coding_inv μ T hT hcod hhcod
  obtain ⟨Yhat, hYhatm, hYhat1, hYhat⟩ :=
    thm_5_5_closure hPub S.O S.hO K ν S_K hSK J hJ a ha ha0
  have hΦiter : ∀ (m : ℤ) (x : X), Φ (intIter T m x) = intIter S_K.toMeasurableEquiv m (Φ x) := by
    intro m; induction m using Int.induction_on with
    | zero => intro x; simp [intIter_zero]
    | succ n ih =>
      intro x; rw [add_comm, intIter_add, intIter_one, hΦeq, ih, intIter_add, intIter_one]; rfl
    | pred n ih =>
      intro x
      have hinv : ∀ y, Φ (T.symm y) = S_K.symm (Φ y) := fun y => by
        apply S_K.injective; rw [S_K.apply_symm_apply, ← hΦeq, T.apply_symm_apply]
      rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add, intIter_add]
      change Φ (T.symm (intIter T (-(n : ℤ)) x)) =
        S_K.symm (intIter S_K.toMeasurableEquiv (-(n : ℤ)) (Φ x))
      rw [hinv, ih]
  have hae_cod : ∀ᵐ x ∂μ, Φ x ∈ Yhat ∧
      ∀ (j : Fin J) (R n : ℕ),
        φ (Nat.pair j.val R) (intIter S_K.toMeasurableEquiv (a j * (n : ℤ)) (Φ x)) =
          FR j R (intIter T (a j * (n : ℤ)) x) := by
    refine Eventually.and ?_ ?_
    · rw [ae_iff]
      change μ (Φ ⁻¹' Yhatᶜ) = 0
      rw [← Measure.map_apply hΦ.measurable hYhatm.compl, hΦ.map_eq]
      exact (prob_compl_eq_zero_iff hYhatm).mpr hYhat1
    · rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro n
      have h1 := (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae
        (hΦae (Nat.pair j.val R))
      filter_upwards [h1] with x hx
      rw [← hΦiter, ← hhcod_pair j R]; exact hx
  have hae_all := hae_cod.and (hae_rep.and hae_birk)
  obtain ⟨X', hX'm, hX'1, hX'⟩ := exists_measurable_conull_of_ae hae_all
  refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
  rcases hX' x hx with ⟨⟨hx_Y, hx_match⟩, hx_rep, ⟨hx_M, hx_δ, hx_δ0⟩⟩
  let O' : OrbitSpace := appendOrbit S.O K S_K a (Φ x)
  let G' : ℕ → C(O'.Space, ℂ) := fun R =>
    (S.G R).comp (appendOrbitProjLeft S.O K S_K a (Φ x)) *
      ∏ j : Fin J, (φ (Nat.pair j.val R)).comp (appendOrbitProjRight S.O K S_K a (Φ x) j)
  have hprod_Lp_Inf : ∀ (val : Fin J → ℂ),
      (∏ j : Fin J, val j) = (∏ s : Fin nLp, val (kLp s)) * (∏ t : Fin nInf, val (kInf t)) := by
    intro val
    have hdisj : Disjoint LpSet InfSet := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
    have hunion : LpSet ∪ InfSet = Finset.univ := by
      ext k; simp only [LpSet, InfSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact ne_or_eq (p k) ⊤
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_coe_sort LpSet]
      exact (Fintype.prod_equiv eLp (fun s => val (kLp s)) (fun k => val k.1) (fun _ => rfl)).symm
    · rw [← Finset.prod_coe_sort InfSet]
      exact (Fintype.prod_equiv eInf (fun t => val (kInf t)) (fun k => val k.1) (fun _ => rfl)).symm
  have hsum_Lp : ∑ s : Fin nLp, ENNReal.ofReal (1 / pR s) ≤ ∑ j : Fin J, (p j)⁻¹ := by
    have hterm : ∀ s : Fin nLp, ENNReal.ofReal (1 / pR s) = (p (kLp s))⁻¹ := fun s => by
      have hpR_pos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      rw [one_div, ENNReal.ofReal_inv_of_pos hpR_pos, ENNReal.ofReal_toReal (hkLp_ne s)]
    simp_rw [hterm]
    calc ∑ s : Fin nLp, (p (kLp s))⁻¹
        = ∑ j ∈ LpSet, (p j)⁻¹ := by
          rw [← Finset.sum_coe_sort LpSet]
          exact Fintype.sum_equiv eLp (fun s => (p (kLp s))⁻¹) (fun k => (p k.1)⁻¹) (fun _ => rfl)
      _ ≤ ∑ j : Fin J, (p j)⁻¹ := Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  refine ⟨appendReturnStageState S O' (hYhat (Φ x) hx_Y) G' 1 nLp nInf
    pR hpR_ge1 hsum_Lp
    (fun s n => f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => hFR_le (kLp s) R _)
    (fun t n => f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x))
    Cinf hCinf0 (fun t n => hCinf t _)
    (fun n => by
      have h1 : ∏ j : Fin J, f j (intIter T (a j * (n : ℤ)) x) =
          ∏ j : Fin J, f0 j (intIter T (a j * (n : ℤ)) x) :=
        Finset.prod_congr rfl fun j _ => hx_rep j n
      rw [h1, hprod_Lp_Inf (fun j => f0 j (intIter T (a j * (n : ℤ)) x)), one_mul])
    (fun R n => by
      have hG'eval : G' R (O'.point (n : ℤ)) =
          S.G R (S.O.point (n : ℤ)) *
            ∏ j : Fin J, FR j R (intIter T (a j * (n : ℤ)) x) := by
        simp only [G', O', ContinuousMap.mul_apply, ContinuousMap.comp_apply,
          ContinuousMap.prod_apply, appendOrbitProjLeft_point, appendOrbitProjRight_point]
        congr 1; exact Finset.prod_congr rfl fun j _ => hx_match j R n
      have hFR_inf : ∀ t : Fin nInf,
          FR (kInf t) R (intIter T (a (kInf t) * (n : ℤ)) x) =
            f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x) := fun t => by simp [FR, hkInf_eq t]
      rw [hG'eval, hprod_Lp_Inf (fun j => FR j R (intIter T (a j * (n : ℤ)) x))]
      simp_rw [hFR_inf]; ring)
    (fun s => Mfn s x) (fun s => (hx_M s).1) (fun s => (hx_M s).2)
    (fun s R => δfn s R x) (fun s R => (hx_δ s R).1) (fun s R => (hx_δ s R).2)
    hx_δ0, ?_⟩
  simp [appendReturnStageState, hSc]

private lemma enter_hk_vanish_stage
    (hPub : PublishedInputs)
    {usedBudget : ENNReal} {w : ℕ → ℂ}
    (isFirst : Bool) (S : ReturnStageState usedBudget w) (hSc : S.c = 1)
    (hFirstG : isFirst = true → ∀ R z, S.G R z = 1)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ)
    (s_next : ℕ) (hs_next : isFirst = true → 1 ≤ s_next)
    (j₀ : Fin J) (hj₀ : μ[f j₀ | hostKraFactor μ T (J + s_next - if isFirst then 1 else 0)] =ᵐ[μ] 0) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', Nonempty (HKVanishState (usedBudget + ∑ j : Fin J, (p j)⁻¹) s_next
        (fun n => w n * ∏ j : Fin J, f j (intIter T (a j * n) x))) := by
  classical
  let d : ℕ := J + s_next - if isFirst then 1 else 0
  let mHK : SubSigma X := ⟨hostKraFactor μ T d, hostKraFactor_le μ T d⟩
  choose f0 hf0m hff0 hf0Lp hf0top using fun j => exists_measurable_memLp_rep (hf j)
  have hj₀0 : μ[f0 j₀ | mHK.ms] =ᵐ[μ] 0 := (condExp_congr_ae (hff0 j₀).symm).trans hj₀
  have hae_rep : ∀ᵐ x ∂μ, ∀ (j : Fin J) (n : ℕ),
      f j (intIter T (a j * (n : ℤ)) x) = f0 j (intIter T (a j * (n : ℤ)) x) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae (hff0 j)
  -- Build centered truncation for `j₀` if `p j₀ ≠ ⊤`, else exact `f0 j₀`.
  have hDistData :
      ∃ (hasDist : Bool) (fC0 : ℕ → X → ℂ) (maj0 : ℕ → X → ℝ),
        (hasDist = decide (p j₀ ≠ ⊤)) ∧
        (∀ R, Measurable (fC0 R) ∧ MemLp (fC0 R) ⊤ μ ∧ μ[fC0 R | mHK.ms] =ᵐ[μ] 0) ∧
        (p j₀ = ⊤ → ∀ R, fC0 R = f0 j₀) ∧
        (p j₀ ≠ ⊤ →
          (∀ R, Integrable (maj0 R) μ ∧ 0 ≤ᵐ[μ] maj0 R) ∧
          (∀ R, maj0 (R + 1) ≤ᵐ[μ] maj0 R) ∧
          Tendsto (fun R => ∫ x, maj0 R x ∂μ) atTop (𝓝 0) ∧
          (∀ R, ∀ᵐ x ∂μ, ‖f0 j₀ x - fC0 R x‖ ^ (p j₀).toReal ≤ maj0 R x)) := by
    by_cases hpj₀ : p j₀ = ⊤
    · refine ⟨false, fun _ => f0 j₀, fun _ _ => 0, by simp [hpj₀],
        fun _ => ⟨hf0m j₀, hpj₀ ▸ hf0Lp j₀, hj₀0⟩, fun _ _ => rfl, fun h => absurd hpj₀ h⟩
    · obtain ⟨fC, maj, hfC, hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩ :=
        centered_trunc_data mHK (hp j₀) hpj₀ (hf0m j₀) (hf0Lp j₀) hj₀0
      exact ⟨true, fC, maj, by simp [hpj₀], hfC, fun h => absurd h hpj₀,
        fun _ => ⟨hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩⟩
  obtain ⟨hasDist, fC0, maj0, hhasDist_eq, hfC0, hfC0_top, hfC0_fin⟩ := hDistData
  -- Truncated observable at every slot `j : Fin J`: centered at `j₀`, ordinary elsewhere.
  let FR : Fin J → ℕ → X → ℂ := fun j R x =>
    if j = j₀ then fC0 R x
    else if p j = ⊤ then f0 j x
    else if ‖f0 j x‖ ≤ (R : ℝ) then f0 j x else 0
  have hFRm : ∀ j R, Measurable (FR j R) := fun j R => by
    dsimp [FR]; by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte]; exact (hfC0 R).1
    · simp only [hj, ↓reduceIte]; by_cases hpj : p j = ⊤
      · simp only [hpj, ↓reduceIte]; exact hf0m j
      · simp only [hpj, ↓reduceIte]
        exact Measurable.ite (measurableSet_le (hf0m j).norm measurable_const) (hf0m j) measurable_const
  have hFR_bdd : ∀ j R, MemLp (FR j R) ⊤ μ := fun j R => by
    dsimp [FR]; by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte]; exact (hfC0 R).2.1
    · simp only [hj, ↓reduceIte]; by_cases hpj : p j = ⊤
      · simp only [hpj, ↓reduceIte]; exact hpj ▸ hf0Lp j
      · simp only [hpj, ↓reduceIte]
        refine memLp_top_of_bound (Measurable.ite (measurableSet_le (hf0m j).norm measurable_const)
          (hf0m j) measurable_const).aestronglyMeasurable (R : ℝ)
          (Filter.Eventually.of_forall fun x => by split_ifs with h; exact h; simp)
  have hFR_j₀ : ∀ R, FR j₀ R = fC0 R := fun R => by funext x; simp [FR]
  -- Index sets: exclude `j₀` from `LpSet` (if `hasDist = true`, `j₀` is handled as `Dist`).
  let LpSet : Finset (Fin J) := Finset.univ.filter fun j => p j ≠ ⊤ ∧ j ≠ j₀
  let InfSet : Finset (Fin J) := Finset.univ.filter fun j => p j = ⊤
  let nLp : ℕ := LpSet.card
  let nInf : ℕ := InfSet.card
  let eLp : Fin nLp ≃ LpSet := (Fintype.equivFinOfCardEq (Fintype.card_coe LpSet)).symm
  let eInf : Fin nInf ≃ InfSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InfSet)).symm
  let kLp : Fin nLp → Fin J := fun s => (eLp s).1
  let kInf : Fin nInf → Fin J := fun t => (eInf t).1
  have hkLp_ne : ∀ s, p (kLp s) ≠ ⊤ := fun s => (Finset.mem_filter.mp (eLp s).2).2.1
  have hkLp_nej₀ : ∀ s, kLp s ≠ j₀ := fun s => (Finset.mem_filter.mp (eLp s).2).2.2
  have hkInf_eq : ∀ t, p (kInf t) = ⊤ := fun t => (Finset.mem_filter.mp (eInf t).2).2
  choose Cinf hCinf0 hCinf using fun t : Fin nInf => hf0top (kInf t) (hkInf_eq t)
  have hFR_Lp_le : ∀ s R x, ‖FR (kLp s) R x‖ ≤ ‖f0 (kLp s) x‖ := fun s R x => by
    dsimp [FR]; simp only [hkLp_nej₀ s, hkLp_ne s, ↓reduceIte]; split_ifs <;> simp
  have hFR_Inf_eq : ∀ t R x, FR (kInf t) R x = f0 (kInf t) x := fun t R x => by
    dsimp [FR]; by_cases hj : kInf t = j₀
    · simp only [hj, ↓reduceIte]; rw [hfC0_top (hj ▸ hkInf_eq t) R]
    · simp [hj, hkInf_eq t]
  -- Birkhoff for ordinary `LpSet` slots
  let pR : Fin nLp → ℝ := fun s => (p (kLp s)).toReal
  have hpR_ge1 : ∀ s, 1 ≤ pR s := fun s => by
    simpa [pR] using ENNReal.toReal_mono (hkLp_ne s) (hp (kLp s))
  let Ta : Fin J → X → X := fun j => intIter T (a j)
  have hTa_mp : ∀ j, MeasurePreserving (Ta j) μ μ := fun j => measurePreserving_intIter T hT (a j)
  let Mfn : Fin nLp → X → ℝ := fun s =>
    μ[fun x => ‖f0 (kLp s) x‖ ^ pR s | StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  let δfn : Fin nLp → ℕ → X → ℝ := fun s R =>
    μ[fun x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s |
      StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  have hae_birk_ord : ∀ᵐ x ∂μ,
      (∀ s : Fin nLp, 0 ≤ Mfn s x ∧
        Tendsto (fun N => cesaro N (fun n => ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (Mfn s x))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R x ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x) -
            FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (δfn s R x))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R x) atTop (𝓝 0)) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro s
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) (hf0Lp (kLp s))
      have hnn : ∀ᵐ x ∂μ, 0 ≤ Mfn s x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro R
      have hdiffLp : MemLp (fun x => f0 (kLp s) x - FR (kLp s) R x) (p (kLp s)) μ :=
        (hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) R).mono_exponent le_top)
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) hdiffLp
      have hnn : ∀ᵐ x ∂μ, 0 ≤ δfn s R x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s
      have hpos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      let gR : ℕ → X → ℝ := fun R x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s
      have hgR_eq : ∀ R x, gR R x = if ‖f0 (kLp s) x‖ ≤ (R : ℝ) then 0 else ‖f0 (kLp s) x‖ ^ pR s := by
        intro R x; dsimp [gR, FR]; simp only [hkLp_nej₀ s, hkLp_ne s, ↓reduceIte]
        split_ifs with h; simp [Real.zero_rpow hpos.ne']; simp
      have hgR_anti : ∀ R x, gR (R + 1) x ≤ gR R x := by
        intro R x; rw [hgR_eq (R + 1) x, hgR_eq R x]
        by_cases h2 : ‖f0 (kLp s) x‖ ≤ (R : ℝ)
        · have h1 : ‖f0 (kLp s) x‖ ≤ (R : ℝ) + 1 := by linarith
          simp [h1, h2]
        · simp only [h2, ↓reduceIte]; split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
      have hgR_int0 : Integrable (gR 0) μ :=
        integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s)
          ((hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) 0).mono_exponent le_top))
      have hgR_zero : ∀ x, Tendsto (fun R => gR R x) atTop (𝓝 0) := fun x => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖f0 (kLp s) x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        simp [hgR_eq R x, hR₀.trans (Nat.cast_le.mpr hR)]
      exact condExp_antitone_tendsto_zero
        ⟨StatLean.TimeSeries.invariantSigma (Ta (kLp s)), StatLean.TimeSeries.invariantSigma_le _⟩
        gR (fun R => (((hf0m (kLp s)).sub (hFRm (kLp s) R)).norm).pow_const (pR s))
        (fun R x => Real.rpow_nonneg (norm_nonneg _) _) hgR_anti hgR_int0 hgR_zero
  -- Birkhoff for the distinguished slot `j₀` (only active when `hasDist = true`, i.e., `p j₀ ≠ ⊤`).
  let pDist : ℝ := if p j₀ = ⊤ then 1 else (p j₀).toReal
  have hpDist : 1 ≤ pDist := by
    dsimp [pDist]; split_ifs with h
    · exact le_rfl
    · simpa using ENNReal.toReal_mono h (hp j₀)
  let MDistFn : X → ℝ :=
    μ[fun x => ‖f0 j₀ x‖ ^ pDist | StatLean.TimeSeries.invariantSigma (Ta j₀)]
  let δDistFn : ℕ → X → ℝ := fun R =>
    μ[maj0 R | StatLean.TimeSeries.invariantSigma (Ta j₀)]
  have hae_birk_dist : ∀ᵐ x ∂μ,
      (hasDist = true →
        0 ≤ MDistFn x ∧
        Tendsto (fun N => cesaro N (fun n => ‖f0 j₀ (intIter T (a j₀ * (n : ℤ)) x)‖ ^ pDist))
          atTop (𝓝 (MDistFn x)) ∧
        (∀ (R n : ℕ), ‖f0 j₀ (intIter T (a j₀ * (n : ℤ)) x) - fC0 R (intIter T (a j₀ * (n : ℤ)) x)‖ ^ pDist ≤
          maj0 R (intIter T (a j₀ * (n : ℤ)) x)) ∧
        (∀ R, 0 ≤ δDistFn R x ∧
          Tendsto (fun N => cesaro N (fun n => maj0 R (intIter T (a j₀ * (n : ℤ)) x)))
            atTop (𝓝 (δDistFn R x))) ∧
        Tendsto (fun R => δDistFn R x) atTop (𝓝 0)) := by
    by_cases hpj₀ : p j₀ = ⊤
    · refine Filter.Eventually.of_forall fun _ h => ?_
      rw [hhasDist_eq] at h; simp [hpj₀] at h
    · have hpDist_eq : pDist = (p j₀).toReal := by simp [pDist, hpj₀]
      obtain ⟨hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩ := hfC0_fin hpj₀
      have hM_int : Integrable (fun x => ‖f0 j₀ x‖ ^ pDist) μ := by
        rw [hpDist_eq]; exact integrable_norm_rpow_of_memLp (hp j₀) hpj₀ (hf0Lp j₀)
      have hM_nn : ∀ᵐ x ∂μ, 0 ≤ MDistFn x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hM_birk := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp j₀) (hTa_mp j₀).measurable hM_int
      have hbd_ae : ∀ᵐ x ∂μ, ∀ (R n : ℕ),
          ‖f0 j₀ (intIter T (a j₀ * (n : ℤ)) x) - fC0 R (intIter T (a j₀ * (n : ℤ)) x)‖ ^ pDist ≤
            maj0 R (intIter T (a j₀ * (n : ℤ)) x) := by
        rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro n
        have h1 := (measurePreserving_intIter T hT (a j₀ * (n : ℤ))).quasiMeasurePreserving.ae
          (hmaj_bd R)
        filter_upwards [h1] with x hx
        simpa [hpDist_eq] using hx
      have hδ_birk : ∀ᵐ x ∂μ, ∀ R, 0 ≤ δDistFn R x ∧
          Tendsto (fun N => cesaro N (fun n => maj0 R (intIter T (a j₀ * (n : ℤ)) x)))
            atTop (𝓝 (δDistFn R x)) := by
        rw [ae_all_iff]; intro R
        have hnn : ∀ᵐ x ∂μ, 0 ≤ δDistFn R x := condExp_nonneg (hmaj_int R).2
        have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
          (hTa_mp j₀) (hTa_mp j₀).measurable (hmaj_int R).1
        filter_upwards [hnn, hb] with x h1 h2
        refine ⟨h1, h2.congr fun N => ?_⟩
        rw [← cesaro_eq_birkhoffAverage]
        exact cesaro_congr N fun n => by
          dsimp only [Ta]
          rw [intIter_iterate_eq]
      have hδ_zero : ∀ᵐ x ∂μ, Tendsto (fun R => δDistFn R x) atTop (𝓝 0) :=
        condExp_antitone_ae_tendsto_zero
          ⟨StatLean.TimeSeries.invariantSigma (Ta j₀), StatLean.TimeSeries.invariantSigma_le _⟩
          maj0 (fun R => (hmaj_int R).1) (fun R => (hmaj_int R).2) hmaj_anti hmaj_int0
      filter_upwards [hM_nn, hM_birk, hbd_ae, hδ_birk, hδ_zero] with x h1 h2 h3 h4 h5 _
      refine ⟨h1, h2.congr fun N => ?_, h3, h4, h5⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
  -- Compact shift coding + `thm_5_5_closure`
  let hcod : ℕ → X → ℂ := fun m =>
    if hk : (Nat.unpair m).1 < J then FR ⟨(Nat.unpair m).1, hk⟩ (Nat.unpair m).2 else fun _ => 0
  have hhcod : ∀ m, MemLp (hcod m) ⊤ μ := fun m => by
    dsimp [hcod]; split_ifs with hk; exact hFR_bdd ⟨(Nat.unpair m).1, hk⟩ _; exact memLp_const 0
  have hhcod_pair : ∀ (j : Fin J) (R : ℕ), hcod (Nat.pair j.val R) = FR j R := fun j R => by
    simp [hcod, Nat.unpair_pair, j.isLt]
  obtain ⟨K, _, _, _, _, _, ν, _, S_K, hSK, Φ, φ, hΦ, hΦeq, hΦae, _⟩ :=
    exists_compact_shift_coding_inv μ T hT hcod hhcod
  obtain ⟨Yhat, hYhatm, hYhat1, hYhat⟩ :=
    thm_5_5_closure hPub S.O S.hO K ν S_K hSK J hJ a ha ha0
  have hΦiter : ∀ (m : ℤ) (x : X), Φ (intIter T m x) = intIter S_K.toMeasurableEquiv m (Φ x) := by
    intro m; induction m using Int.induction_on with
    | zero => intro x; simp [intIter_zero]
    | succ n ih =>
      intro x; rw [add_comm, intIter_add, intIter_one, hΦeq, ih, intIter_add, intIter_one]; rfl
    | pred n ih =>
      intro x
      have hinv : ∀ y, Φ (T.symm y) = S_K.symm (Φ y) := fun y => by
        apply S_K.injective; rw [S_K.apply_symm_apply, ← hΦeq, T.apply_symm_apply]
      rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add, intIter_add]
      change Φ (T.symm (intIter T (-(n : ℤ)) x)) =
        S_K.symm (intIter S_K.toMeasurableEquiv (-(n : ℤ)) (Φ x))
      rw [hinv, ih]
  have hae_cod : ∀ᵐ x ∂μ, Φ x ∈ Yhat ∧
      ∀ (j : Fin J) (R n : ℕ),
        φ (Nat.pair j.val R) (intIter S_K.toMeasurableEquiv (a j * (n : ℤ)) (Φ x)) =
          FR j R (intIter T (a j * (n : ℤ)) x) := by
    refine Eventually.and ?_ ?_
    · rw [ae_iff]; change μ (Φ ⁻¹' Yhatᶜ) = 0
      rw [← Measure.map_apply hΦ.measurable hYhatm.compl, hΦ.map_eq]
      exact (prob_compl_eq_zero_iff hYhatm).mpr hYhat1
    · rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro n
      have h1 := (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae
        (hΦae (Nat.pair j.val R))
      filter_upwards [h1] with x hx
      rw [← hΦiter, ← hhcod_pair j R]; exact hx
  -- One-block killing for EVERY `R : ℕ` via `thm_6_2_one_block`!
  have hae_kill : ∀ᵐ x ∂μ, ∀ (R : ℕ) (u : ℤ → ℂ), IsNilsequenceOfStep s_next u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        u (n : ℤ) * (S.G R (S.O.point (n : ℤ)) * ∏ j : Fin J, FR j R (intIter T (a j * (n : ℤ)) x))))
        atTop (𝓝 0) := by
    rw [ae_all_iff]; intro R
    obtain ⟨XR, hXRm, hXR1, hXR⟩ := thm_6_2_one_block hPub isFirst S.O S.hO (S.G R)
      (fun hf1 z => hFirstG hf1 R z) X μ T hT J hJ a ha ha0 (fun j => FR j R) (fun j => hFR_bdd j R)
      s_next hs_next j₀ (by rw [hFR_j₀ R]; exact (hfC0 R).2.2)
    have hmem : ∀ᵐ x ∂μ, x ∈ XR := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff hXRm).mpr hXR1
    filter_upwards [hmem] with x hx
    exact hXR x hx
  have hae_all := hae_cod.and (hae_rep.and (hae_birk_ord.and (hae_birk_dist.and hae_kill)))
  obtain ⟨X', hX'm, hX'1, hX'⟩ := exists_measurable_conull_of_ae hae_all
  refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
  rcases hX' x hx with ⟨⟨hx_Y, hx_match⟩, hx_rep, ⟨hx_M, hx_δ, hx_δ0⟩, hx_dist, hx_kill⟩
  let O' : OrbitSpace := appendOrbit S.O K S_K a (Φ x)
  let G' : ℕ → C(O'.Space, ℂ) := fun R =>
    (S.G R).comp (appendOrbitProjLeft S.O K S_K a (Φ x)) *
      ∏ j : Fin J, (φ (Nat.pair j.val R)).comp (appendOrbitProjRight S.O K S_K a (Φ x) j)
  have hG'eval : ∀ (R n : ℕ), G' R (O'.point (n : ℤ)) =
      S.G R (S.O.point (n : ℤ)) * ∏ j : Fin J, FR j R (intIter T (a j * (n : ℤ)) x) := fun R n => by
    simp only [G', O', ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.prod_apply,
      appendOrbitProjLeft_point, appendOrbitProjRight_point]
    congr 1; exact Finset.prod_congr rfl fun j _ => hx_match j R n
  have hVan' : ∀ R, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s_next u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * G' R (O'.point (n : ℤ)))) atTop (𝓝 0) := by
    intro R u hu
    exact (hx_kill R u hu).congr fun N => cesaro_congr N fun n => by rw [hG'eval R n]
  -- Product split: `∏ j, val j = (if hasDist then val j₀ else 1) * (∏ s, val (kLp s)) * (∏ t, val (kInf t))`
  have hprod_split3 : ∀ (val : Fin J → ℂ),
      (∏ j : Fin J, val j) =
        (if hasDist then val j₀ else 1) *
          (∏ s : Fin nLp, val (kLp s)) * (∏ t : Fin nInf, val (kInf t)) := by
    intro val
    have hdisj : Disjoint LpSet InfSet := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2.1 (Finset.mem_filter.mp hk2).2
    have hLp_eq : ∏ s : Fin nLp, val (kLp s) = ∏ j ∈ LpSet, val j := by
      rw [← Finset.prod_coe_sort LpSet]
      exact Fintype.prod_equiv eLp (fun s => val (kLp s)) (fun k => val k.1) (fun _ => rfl)
    have hInf_eq : ∏ t : Fin nInf, val (kInf t) = ∏ j ∈ InfSet, val j := by
      rw [← Finset.prod_coe_sort InfSet]
      exact Fintype.prod_equiv eInf (fun t => val (kInf t)) (fun k => val k.1) (fun _ => rfl)
    rw [hLp_eq, hInf_eq]
    by_cases hpj₀ : p j₀ = ⊤
    · have hhd : hasDist = false := by rw [hhasDist_eq]; simp [hpj₀]
      simp only [hhd, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hunion : LpSet ∪ InfSet = Finset.univ := by
        ext j; simp only [LpSet, InfSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases h : p j = ⊤
        · exact Or.inr h
        · exact Or.inl ⟨h, fun hj => h (hj ▸ hpj₀)⟩
      rw [← Finset.prod_union hdisj, hunion]
    · have hhd : hasDist = true := by rw [hhasDist_eq]; simp [hpj₀]
      simp only [hhd, ↓reduceIte]
      have hj₀_not_mem : j₀ ∉ LpSet ∪ InfSet := by
        simp [LpSet, InfSet, hpj₀]
      have hunion : insert j₀ (LpSet ∪ InfSet) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, LpSet, InfSet]
        by_cases hj : j = j₀
        · exact Or.inl hj
        · by_cases h : p j = ⊤
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl ⟨h, hj⟩)
      rw [mul_assoc, ← Finset.prod_union hdisj, ← Finset.prod_insert hj₀_not_mem, hunion]
  -- Budget check
  have hbud_extra :
      (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
        ∑ s : Fin nLp, ENNReal.ofReal (1 / pR s) ≤ ∑ j : Fin J, (p j)⁻¹ := by
    have hterm : ∀ s : Fin nLp, ENNReal.ofReal (1 / pR s) = (p (kLp s))⁻¹ := fun s => by
      have hpR_pos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      rw [one_div, ENNReal.ofReal_inv_of_pos hpR_pos, ENNReal.ofReal_toReal (hkLp_ne s)]
    simp_rw [hterm]
    have hLp_sum : ∑ s : Fin nLp, (p (kLp s))⁻¹ = ∑ j ∈ LpSet, (p j)⁻¹ := by
      rw [← Finset.sum_coe_sort LpSet]
      exact Fintype.sum_equiv eLp (fun s => (p (kLp s))⁻¹) (fun k => (p k.1)⁻¹) (fun _ => rfl)
    rw [hLp_sum]
    by_cases hpj₀ : p j₀ = ⊤
    · have hhd : hasDist = false := by rw [hhasDist_eq]; simp [hpj₀]
      simp only [hhd, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
    · have hhd : hasDist = true := by rw [hhasDist_eq]; simp [hpj₀]
      simp only [hhd, ↓reduceIte]
      have hpDist_pos : 0 < pDist := lt_of_lt_of_le zero_lt_one hpDist
      have hterm0 : ENNReal.ofReal (1 / pDist) = (p j₀)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hpDist_pos]
        simp [pDist, hpj₀, ENNReal.ofReal_toReal hpj₀]
      rw [hterm0]
      have hj₀_not_Lp : j₀ ∉ LpSet := by simp [LpSet]
      rw [← Finset.sum_insert (f := fun j => (p j)⁻¹) hj₀_not_Lp]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  let fDist : ℕ → ℂ := fun n => if hasDist then f0 j₀ (intIter T (a j₀ * (n : ℤ)) x) else 1
  let gDist : ℕ → ℕ → ℂ := fun R n => if hasDist then fC0 R (intIter T (a j₀ * (n : ℤ)) x) else 1
  let MDistVal : ℝ := if hasDist then MDistFn x else 0
  let δDistVal : ℕ → ℝ := fun R => if hasDist then δDistFn R x else 0
  refine ⟨mkHKVanishFromReturn S hSc O' (hYhat (Φ x) hx_Y) G' hVan'
    hasDist pDist hpDist fDist gDist
    (fun h => ⟨fun n => by simp [fDist, h], fun R n => by simp [gDist, h]⟩)
    MDistVal (if h : hasDist = true then by simpa [MDistVal, h] using (hx_dist h).1 else by simp [MDistVal, h])
    (fun h => by simpa [fDist, MDistVal, h] using (hx_dist h).2.1)
    (fun R n => maj0 R (intIter T (a j₀ * (n : ℤ)) x))
    (fun h R n => by simpa [fDist, gDist, h] using (hx_dist h).2.2.1 R n)
    δDistVal (fun R => if h : hasDist = true then by simpa [δDistVal, h] using ((hx_dist h).2.2.2.1 R).1 else by simp [δDistVal, h])
    (fun h R => by simpa [δDistVal, h] using ((hx_dist h).2.2.2.1 R).2)
    (fun h => by simpa [δDistVal, h] using (hx_dist h).2.2.2.2)
    nLp nInf pR hpR_ge1 hbud_extra
    (fun s n => f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => hFR_Lp_le s R _)
    (fun t n => f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x))
    Cinf hCinf0 (fun t n => hCinf t _)
    (fun n => by
      have h1 : ∏ j : Fin J, f j (intIter T (a j * (n : ℤ)) x) =
          ∏ j : Fin J, f0 j (intIter T (a j * (n : ℤ)) x) :=
        Finset.prod_congr rfl fun j _ => hx_rep j n
      rw [h1, hprod_split3 (fun j => f0 j (intIter T (a j * (n : ℤ)) x))])
    (fun R n => by
      rw [hG'eval R n, hprod_split3 (fun j => FR j R (intIter T (a j * (n : ℤ)) x))]
      congr 1
      have h1 : (if hasDist then FR j₀ R (intIter T (a j₀ * (n : ℤ)) x) else 1) = gDist R n := by
        simp [gDist, hFR_j₀ R]
      have h2 : (∏ t : Fin nInf, FR (kInf t) R (intIter T (a (kInf t) * (n : ℤ)) x)) =
          ∏ t : Fin nInf, f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x) :=
        Finset.prod_congr rfl fun t _ => hFR_Inf_eq t R _
      rw [h1, h2])
    (fun s => Mfn s x) (fun s => (hx_M s).1) (fun s => (hx_M s).2)
    (fun s R => δfn s R x) (fun s R => (hx_δ s R).1) (fun s R => (hx_δ s R).2)
    hx_δ0⟩

private lemma propagate_hk_vanish_stage
    (hPub : PublishedInputs)
    {usedBudget : ENNReal} {w : ℕ → ℂ} {s_next : ℕ}
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ)
    (S : HKVanishState usedBudget (J + s_next) w) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', Nonempty (HKVanishState (usedBudget + ∑ j : Fin J, (p j)⁻¹) s_next
        (fun n => w n * ∏ j : Fin J, f j (intIter T (a j * n) x))) := by
  classical
  choose f0 hf0m hff0 hf0Lp hf0top using fun j => exists_measurable_memLp_rep (hf j)
  have hae_rep : ∀ᵐ x ∂μ, ∀ (j : Fin J) (n : ℕ),
      f j (intIter T (a j * (n : ℤ)) x) = f0 j (intIter T (a j * (n : ℤ)) x) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae (hff0 j)
  let FR : Fin J → ℕ → X → ℂ := fun j R x =>
    if p j = ⊤ then f0 j x else if ‖f0 j x‖ ≤ (R : ℝ) then f0 j x else 0
  have hFRm : ∀ j R, Measurable (FR j R) := fun j R => by
    dsimp [FR]; by_cases hpj : p j = ⊤
    · simp only [hpj, ↓reduceIte]; exact hf0m j
    · simp only [hpj, ↓reduceIte]
      exact Measurable.ite (measurableSet_le (hf0m j).norm measurable_const) (hf0m j) measurable_const
  have hFR_bdd : ∀ j R, MemLp (FR j R) ⊤ μ := fun j R => by
    dsimp [FR]; by_cases hpj : p j = ⊤
    · simp only [hpj, ↓reduceIte]; exact hpj ▸ hf0Lp j
    · simp only [hpj, ↓reduceIte]
      refine memLp_top_of_bound (Measurable.ite (measurableSet_le (hf0m j).norm measurable_const)
        (hf0m j) measurable_const).aestronglyMeasurable (R : ℝ)
        (Filter.Eventually.of_forall fun x => by split_ifs with h; exact h; simp)
  have hFR_le : ∀ j R x, ‖FR j R x‖ ≤ ‖f0 j x‖ := fun j R x => by
    dsimp [FR]; split_ifs <;> simp
  let LpSet : Finset (Fin J) := Finset.univ.filter fun j => p j ≠ ⊤
  let InfSet : Finset (Fin J) := Finset.univ.filter fun j => p j = ⊤
  let nLp : ℕ := LpSet.card
  let nInf : ℕ := InfSet.card
  let eLp : Fin nLp ≃ LpSet := (Fintype.equivFinOfCardEq (Fintype.card_coe LpSet)).symm
  let eInf : Fin nInf ≃ InfSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InfSet)).symm
  let kLp : Fin nLp → Fin J := fun s => (eLp s).1
  let kInf : Fin nInf → Fin J := fun t => (eInf t).1
  have hkLp_ne : ∀ s, p (kLp s) ≠ ⊤ := fun s => (Finset.mem_filter.mp (eLp s).2).2
  have hkInf_eq : ∀ t, p (kInf t) = ⊤ := fun t => (Finset.mem_filter.mp (eInf t).2).2
  choose Cinf hCinf0 hCinf using fun t : Fin nInf => hf0top (kInf t) (hkInf_eq t)
  let pR : Fin nLp → ℝ := fun s => (p (kLp s)).toReal
  have hpR_ge1 : ∀ s, 1 ≤ pR s := fun s => by
    simpa [pR] using ENNReal.toReal_mono (hkLp_ne s) (hp (kLp s))
  let Ta : Fin J → X → X := fun j => intIter T (a j)
  have hTa_mp : ∀ j, MeasurePreserving (Ta j) μ μ := fun j => measurePreserving_intIter T hT (a j)
  let Mfn : Fin nLp → X → ℝ := fun s =>
    μ[fun x => ‖f0 (kLp s) x‖ ^ pR s | StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  let δfn : Fin nLp → ℕ → X → ℝ := fun s R =>
    μ[fun x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s |
      StatLean.TimeSeries.invariantSigma (Ta (kLp s))]
  have hae_birk : ∀ᵐ x ∂μ,
      (∀ s : Fin nLp, 0 ≤ Mfn s x ∧
        Tendsto (fun N => cesaro N (fun n => ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (Mfn s x))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R x ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x) -
            FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x)‖ ^ pR s))
          atTop (𝓝 (δfn s R x))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R x) atTop (𝓝 0)) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro s
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) (hf0Lp (kLp s))
      have hnn : ∀ᵐ x ∂μ, 0 ≤ Mfn s x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro R
      have hdiffLp : MemLp (fun x => f0 (kLp s) x - FR (kLp s) R x) (p (kLp s)) μ :=
        (hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) R).mono_exponent le_top)
      have hint := integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s) hdiffLp
      have hnn : ∀ᵐ x ∂μ, 0 ≤ δfn s R x :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hTa_mp (kLp s)) (hTa_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb] with x h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Ta]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s
      have hpos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      let gR : ℕ → X → ℝ := fun R x => ‖f0 (kLp s) x - FR (kLp s) R x‖ ^ pR s
      have hgR_eq : ∀ R x, gR R x = if ‖f0 (kLp s) x‖ ≤ (R : ℝ) then 0 else ‖f0 (kLp s) x‖ ^ pR s := by
        intro R x; dsimp [gR, FR]; simp only [hkLp_ne s, ↓reduceIte]
        split_ifs with h; simp [Real.zero_rpow hpos.ne']; simp
      have hgR_anti : ∀ R x, gR (R + 1) x ≤ gR R x := by
        intro R x; rw [hgR_eq (R + 1) x, hgR_eq R x]
        by_cases h2 : ‖f0 (kLp s) x‖ ≤ (R : ℝ)
        · have h1 : ‖f0 (kLp s) x‖ ≤ (R : ℝ) + 1 := by linarith
          simp [h1, h2]
        · simp only [h2, ↓reduceIte]; split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
      have hgR_int0 : Integrable (gR 0) μ :=
        integrable_norm_rpow_of_memLp (hp (kLp s)) (hkLp_ne s)
          ((hf0Lp (kLp s)).sub ((hFR_bdd (kLp s) 0).mono_exponent le_top))
      have hgR_zero : ∀ x, Tendsto (fun R => gR R x) atTop (𝓝 0) := fun x => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖f0 (kLp s) x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        simp [hgR_eq R x, hR₀.trans (Nat.cast_le.mpr hR)]
      exact condExp_antitone_tendsto_zero
        ⟨StatLean.TimeSeries.invariantSigma (Ta (kLp s)), StatLean.TimeSeries.invariantSigma_le _⟩
        gR (fun R => (((hf0m (kLp s)).sub (hFRm (kLp s) R)).norm).pow_const (pR s))
        (fun R x => Real.rpow_nonneg (norm_nonneg _) _) hgR_anti hgR_int0 hgR_zero
  let hcod : ℕ → X → ℂ := fun m =>
    if hk : (Nat.unpair m).1 < J then FR ⟨(Nat.unpair m).1, hk⟩ (Nat.unpair m).2 else fun _ => 0
  have hhcod : ∀ m, MemLp (hcod m) ⊤ μ := fun m => by
    dsimp [hcod]; split_ifs with hk; exact hFR_bdd ⟨(Nat.unpair m).1, hk⟩ _; exact memLp_const 0
  have hhcod_pair : ∀ (j : Fin J) (R : ℕ), hcod (Nat.pair j.val R) = FR j R := fun j R => by
    simp [hcod, Nat.unpair_pair, j.isLt]
  obtain ⟨K, _, _, _, _, _, ν, _, S_K, hSK, Φ, φ, hΦ, hΦeq, hΦae, _⟩ :=
    exists_compact_shift_coding_inv μ T hT hcod hhcod
  obtain ⟨Yhat, hYhatm, hYhat1, hYhat⟩ :=
    thm_5_5_closure hPub S.O S.hO K ν S_K hSK J hJ a ha ha0
  have hΦiter : ∀ (m : ℤ) (x : X), Φ (intIter T m x) = intIter S_K.toMeasurableEquiv m (Φ x) := by
    intro m; induction m using Int.induction_on with
    | zero => intro x; simp [intIter_zero]
    | succ n ih =>
      intro x; rw [add_comm, intIter_add, intIter_one, hΦeq, ih, intIter_add, intIter_one]; rfl
    | pred n ih =>
      intro x
      have hinv : ∀ y, Φ (T.symm y) = S_K.symm (Φ y) := fun y => by
        apply S_K.injective; rw [S_K.apply_symm_apply, ← hΦeq, T.apply_symm_apply]
      rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add, intIter_add]
      change Φ (T.symm (intIter T (-(n : ℤ)) x)) =
        S_K.symm (intIter S_K.toMeasurableEquiv (-(n : ℤ)) (Φ x))
      rw [hinv, ih]
  have hae_cod : ∀ᵐ x ∂μ, Φ x ∈ Yhat ∧
      ∀ (j : Fin J) (R n : ℕ),
        φ (Nat.pair j.val R) (intIter S_K.toMeasurableEquiv (a j * (n : ℤ)) (Φ x)) =
          FR j R (intIter T (a j * (n : ℤ)) x) := by
    refine Eventually.and ?_ ?_
    · rw [ae_iff]; change μ (Φ ⁻¹' Yhatᶜ) = 0
      rw [← Measure.map_apply hΦ.measurable hYhatm.compl, hΦ.map_eq]
      exact (prob_compl_eq_zero_iff hYhatm).mpr hYhat1
    · rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro n
      have h1 := (measurePreserving_intIter T hT (a j * (n : ℤ))).quasiMeasurePreserving.ae
        (hΦae (Nat.pair j.val R))
      filter_upwards [h1] with x hx
      rw [← hΦiter, ← hhcod_pair j R]; exact hx
  -- Propagation for EVERY `R : ℕ` via `thm_6_2_propagate`!
  have hae_prop : ∀ᵐ x ∂μ, ∀ (R : ℕ) (u : ℤ → ℂ), IsNilsequenceOfStep s_next u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        u (n : ℤ) * (S.G R (S.O.point (n : ℤ)) * ∏ j : Fin J, FR j R (intIter T (a j * (n : ℤ)) x))))
        atTop (𝓝 0) := by
    rw [ae_all_iff]; intro R
    obtain ⟨XR, hXRm, hXR1, hXR⟩ := thm_6_2_propagate hPub S.O S.hO (S.G R)
      X μ T hT J hJ a ha ha0 (fun j => FR j R) (fun j => hFR_bdd j R) s_next (S.hVan R)
    have hmem : ∀ᵐ x ∂μ, x ∈ XR := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff hXRm).mpr hXR1
    filter_upwards [hmem] with x hx
    exact hXR x hx
  have hae_all := hae_cod.and (hae_rep.and (hae_birk.and hae_prop))
  obtain ⟨X', hX'm, hX'1, hX'⟩ := exists_measurable_conull_of_ae hae_all
  refine ⟨X', hX'm, hX'1, fun x hx => ?_⟩
  rcases hX' x hx with ⟨⟨hx_Y, hx_match⟩, hx_rep, ⟨hx_M, hx_δ, hx_δ0⟩, hx_prop⟩
  let O' : OrbitSpace := appendOrbit S.O K S_K a (Φ x)
  let G' : ℕ → C(O'.Space, ℂ) := fun R =>
    (S.G R).comp (appendOrbitProjLeft S.O K S_K a (Φ x)) *
      ∏ j : Fin J, (φ (Nat.pair j.val R)).comp (appendOrbitProjRight S.O K S_K a (Φ x) j)
  have hG'eval : ∀ (R n : ℕ), G' R (O'.point (n : ℤ)) =
      S.G R (S.O.point (n : ℤ)) * ∏ j : Fin J, FR j R (intIter T (a j * (n : ℤ)) x) := fun R n => by
    simp only [G', O', ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.prod_apply,
      appendOrbitProjLeft_point, appendOrbitProjRight_point]
    congr 1; exact Finset.prod_congr rfl fun j _ => hx_match j R n
  have hVan' : ∀ R, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s_next u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * G' R (O'.point (n : ℤ)))) atTop (𝓝 0) :=
    fun R u hu => (hx_prop R u hu).congr fun N => cesaro_congr N fun n => by rw [hG'eval R n]
  have hprod_Lp_Inf : ∀ (val : Fin J → ℂ),
      (∏ j : Fin J, val j) = (∏ s : Fin nLp, val (kLp s)) * (∏ t : Fin nInf, val (kInf t)) := by
    intro val
    have hdisj : Disjoint LpSet InfSet := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
    have hunion : LpSet ∪ InfSet = Finset.univ := by
      ext k; simp only [LpSet, InfSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact ne_or_eq (p k) ⊤
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_coe_sort LpSet]
      exact (Fintype.prod_equiv eLp (fun s => val (kLp s)) (fun k => val k.1) (fun _ => rfl)).symm
    · rw [← Finset.prod_coe_sort InfSet]
      exact (Fintype.prod_equiv eInf (fun t => val (kInf t)) (fun k => val k.1) (fun _ => rfl)).symm
  have hsum_Lp : ∑ s : Fin nLp, ENNReal.ofReal (1 / pR s) ≤ ∑ j : Fin J, (p j)⁻¹ := by
    have hterm : ∀ s : Fin nLp, ENNReal.ofReal (1 / pR s) = (p (kLp s))⁻¹ := fun s => by
      have hpR_pos : 0 < pR s := lt_of_lt_of_le zero_lt_one (hpR_ge1 s)
      rw [one_div, ENNReal.ofReal_inv_of_pos hpR_pos, ENNReal.ofReal_toReal (hkLp_ne s)]
    simp_rw [hterm]
    calc ∑ s : Fin nLp, (p (kLp s))⁻¹
        = ∑ j ∈ LpSet, (p j)⁻¹ := by
          rw [← Finset.sum_coe_sort LpSet]
          exact Fintype.sum_equiv eLp (fun s => (p (kLp s))⁻¹) (fun k => (p k.1)⁻¹) (fun _ => rfl)
      _ ≤ ∑ j : Fin J, (p j)⁻¹ := Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  refine ⟨appendHKVanishState S O' (hYhat (Φ x) hx_Y) G' hVan' nLp nInf
    pR hpR_ge1 hsum_Lp
    (fun s n => f0 (kLp s) (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => FR (kLp s) R (intIter T (a (kLp s) * (n : ℤ)) x))
    (fun s R n => hFR_le (kLp s) R _)
    (fun t n => f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x))
    Cinf hCinf0 (fun t n => hCinf t _)
    (fun n => by
      have h1 : ∏ j : Fin J, f j (intIter T (a j * (n : ℤ)) x) =
          ∏ j : Fin J, f0 j (intIter T (a j * (n : ℤ)) x) :=
        Finset.prod_congr rfl fun j _ => hx_rep j n
      rw [h1, hprod_Lp_Inf (fun j => f0 j (intIter T (a j * (n : ℤ)) x))])
    (fun R n => by
      have hFR_inf : ∀ t : Fin nInf,
          FR (kInf t) R (intIter T (a (kInf t) * (n : ℤ)) x) =
            f0 (kInf t) (intIter T (a (kInf t) * (n : ℤ)) x) := fun t => by simp [FR, hkInf_eq t]
      rw [hG'eval R n, hprod_Lp_Inf (fun j => FR j R (intIter T (a j * (n : ℤ)) x))]
      simp_rw [hFR_inf])
    (fun s => Mfn s x) (fun s => (hx_M s).1) (fun s => (hx_M s).2)
    (fun s R => δfn s R x) (fun s R => (hx_δ s R).1) (fun s R => (hx_δ s R).2)
    hx_δ0⟩

private theorem iterated_hk_vanish_from_vanished (hPub : PublishedInputs) (q : ℕ) :
    ∀ (sizes : List ℕ) (usedBudget budget : ENNReal) (w : ℕ → ℂ),
      (∀ J ∈ sizes, 0 < J) →
      usedBudget + budget ≤ 1 →
      HKVanishState usedBudget (q + sizes.sum) w →
      IteratedHKVanish q false true sizes budget w
  | [], usedBudget, budget, w, _, hsum, S => by
    intro _ u hu
    simp only [List.sum_nil, add_zero] at S
    exact finish_hk_vanish_stage S (le_self_add.trans hsum) u hu
  | J :: rest, usedBudget, budget, w, hpos, hsum, S => by
    intro X _ _ μ _ T hT a ha ha0 p hp hpbud f hf
    have hJ : 1 ≤ J := hpos J (List.mem_cons_self ..)
    have hrest : ∀ J' ∈ rest, 0 < J' := fun J' hJ' => hpos J' (List.mem_cons_of_mem _ hJ')
    have hS' : HKVanishState usedBudget (J + (q + rest.sum)) w := by
      have heq : q + (J :: rest).sum = J + (q + rest.sum) := by simp [List.sum_cons]; omega
      exact heq ▸ S
    obtain ⟨X', hX'm, hX'1, hX'⟩ :=
      propagate_hk_vanish_stage hPub X μ T hT J hJ a ha ha0 p hp f hf hS'
    refine ⟨X', hX'm, hX'1, fun x hx hit _ => ?_⟩
    obtain ⟨S'⟩ := hX' x hx
    have hsum' : (usedBudget + ∑ j : Fin J, (p j)⁻¹) + (budget - ∑ j : Fin J, (p j)⁻¹) ≤ 1 := by
      rw [add_assoc, add_tsub_cancel_of_le hpbud]; exact hsum
    have hbool : (true || hit) = true := by simp
    rw [hbool]
    exact iterated_hk_vanish_from_vanished hPub q rest
      (usedBudget + ∑ j : Fin J, (p j)⁻¹) (budget - ∑ j : Fin J, (p j)⁻¹) _ hrest hsum' S'

private theorem iterated_hk_vanish_from_return (hPub : PublishedInputs) (q : ℕ) :
    ∀ (isFirst : Bool) (sizes : List ℕ) (usedBudget budget : ENNReal) (w : ℕ → ℂ),
      (∀ J ∈ sizes, 0 < J) →
      (isFirst = true → ∃ J₁ rest, sizes = J₁ :: rest ∧ rest ≠ []) →
      usedBudget + budget ≤ 1 →
      (S : ReturnStageState usedBudget w) → S.c = 1 →
      (isFirst = true → ∀ R z, S.G R z = 1) →
      IteratedHKVanish q isFirst false sizes budget w
  | _, [], _, _, _, _, _, _, _, _, _ => by
    intro hfalse; exact absurd hfalse Bool.false_ne_true
  | isFirst, J :: rest, usedBudget, budget, w, hpos, hfirst_ne, hsum, S, hSc, hFirstG => by
    classical
    intro X _ _ μ _ T hT a ha ha0 p hp hpbud f hf
    have hJ : 1 ≤ J := hpos J (List.mem_cons_self ..)
    have hrest : ∀ J' ∈ rest, 0 < J' := fun J' hJ' => hpos J' (List.mem_cons_of_mem _ hJ')
    have hs_next : isFirst = true → 1 ≤ q + rest.sum := by
      intro hf1
      rcases hfirst_ne hf1 with ⟨J₁, rest', hEq, hne⟩
      have hrest_eq : rest = rest' := (List.cons.inj hEq).2
      cases rest with
      | nil => exact absurd hrest_eq.symm hne
      | cons J₂ r₂ =>
        have hJ₂ : 0 < J₂ := hrest J₂ (List.mem_cons_self ..)
        simp only [List.sum_cons]; omega
    let d : ℕ := J + (q + rest.sum) - if isFirst then 1 else 0
    obtain ⟨X₁, hX₁m, hX₁1, hX₁⟩ :=
      advance_return_stage_inv_unit hPub S hSc X μ T hT J hJ a ha ha0 p hp f hf
    by_cases hHitEx : ∃ j : Fin J, μ[f j | hostKraFactor μ T d] =ᵐ[μ] 0
    · obtain ⟨j₀, hj₀⟩ := hHitEx
      obtain ⟨X₂, hX₂m, hX₂1, hX₂⟩ :=
        enter_hk_vanish_stage hPub isFirst S hSc hFirstG X μ T hT J hJ a ha ha0 p hp f hf
          (q + rest.sum) hs_next j₀ hj₀
      refine ⟨X₁ ∩ X₂, hX₁m.inter hX₂m, ?_, fun x ⟨hx₁, hx₂⟩ hit hhit => ?_⟩
      · refine (prob_compl_eq_zero_iff (hX₁m.inter hX₂m)).mp ?_
        rw [Set.compl_inter]
        exact measure_union_null ((prob_compl_eq_zero_iff hX₁m).mpr hX₁1)
          ((prob_compl_eq_zero_iff hX₂m).mpr hX₂1)
      · have hsum' : (usedBudget + ∑ j : Fin J, (p j)⁻¹) + (budget - ∑ j : Fin J, (p j)⁻¹) ≤ 1 := by
          rw [add_assoc, add_tsub_cancel_of_le hpbud]; exact hsum
        cases hit with
        | false =>
          obtain ⟨S₁, hS₁c⟩ := hX₁ x hx₁
          exact iterated_hk_vanish_from_return hPub q false rest
            (usedBudget + ∑ j : Fin J, (p j)⁻¹) (budget - ∑ j : Fin J, (p j)⁻¹) _
            hrest (fun h => absurd h Bool.false_ne_true) hsum' S₁ hS₁c
            (fun h => absurd h Bool.false_ne_true)
        | true =>
          obtain ⟨S₂⟩ := hX₂ x hx₂
          exact iterated_hk_vanish_from_vanished hPub q rest
            (usedBudget + ∑ j : Fin J, (p j)⁻¹) (budget - ∑ j : Fin J, (p j)⁻¹) _
            hrest hsum' S₂
    · refine ⟨X₁, hX₁m, hX₁1, fun x hx₁ hit hhit => ?_⟩
      cases hit with
      | false =>
        have hsum' : (usedBudget + ∑ j : Fin J, (p j)⁻¹) + (budget - ∑ j : Fin J, (p j)⁻¹) ≤ 1 := by
          rw [add_assoc, add_tsub_cancel_of_le hpbud]; exact hsum
        obtain ⟨S₁, hS₁c⟩ := hX₁ x hx₁
        exact iterated_hk_vanish_from_return hPub q false rest
          (usedBudget + ∑ j : Fin J, (p j)⁻¹) (budget - ∑ j : Fin J, (p j)⁻¹) _
          hrest (fun h => absurd h Bool.false_ne_true) hsum' S₁ hS₁c
          (fun h => absurd h Bool.false_ne_true)
      | true =>
        exact absurd (hhit rfl) hHitEx

/-- **Theorem 1.3(1)** (Optimal universal Host--Kra characteristic factors `Z_{d_m}(T_m)` across
the complete Hölder range for standard invertible systems):
for `M ≥ 2` (`rest ≠ []`), `q ≥ 0`, `J₁, …, J_M ≥ 1`, and distinct nonzero speeds within each
stage, if `E_{μ_m}(f_{m,j} | Z_{d_m}(T_m)) = 0` for any single slot `(m, j)` (where
`d_m = J_m + q + ∑_{r > m} J_r - 1_{m=1}`), then the averages weighted by any `q`-step nilsequence
converge to `0` simultaneously for all `q`-step nilsequences. -/
theorem theorem_1_3_part1_proof
    (hPub : PublishedInputs)
    (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ []) (hrest : ∀ J ∈ rest, 0 < J) :
    IteratedHKVanish q true false (J₁ :: rest) 1 (fun _ => 1) := by
  have hpos : ∀ J ∈ J₁ :: rest, 0 < J := by
    intro J hJ
    rcases List.mem_cons.mp hJ with rfl | hmem
    · exact hJ₁
    · exact hrest J hmem
  exact iterated_hk_vanish_from_return hPub q true (J₁ :: rest) 0 1 (fun _ => 1)
    hpos (fun _ => ⟨J₁, rest, rfl, hM⟩) (by simp)
    (empty_return_stage hPub) rfl (fun _ _ _ => rfl)

set_option maxHeartbeats 800000 in
/-- **Theorem 1.3(1), non-standard ergodic target clause (`M = 2, q = 0`)**:
at `M = 2, q = 0`, the universal target characteristic factor `Z_K(S)` (`hostKraFactorGeneral`)
extends to arbitrary invertible ergodic targets `(Y, ν, S)` (including non-standard ones) across
the complete Hölder range `∑ 1/p_j + ∑ 1/q_i ≤ 1`. -/
theorem theorem_1_3_part1_nonstandard_target_proof
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y ≃ᵐ Y), Ergodic S ν →
          ∀ (K : ℕ), 0 < K →
          ∀ (b : Fin K → ℤ), Function.Injective b → (∀ i, b i ≠ 0) →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
          (∃ i₀ : Fin K, ν[g i₀ | hostKraFactorGeneral ν S K] =ᵐ[ν] 0) →
            ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (intIter T (a j * n) x)) *
                (∏ i : Fin K, g i (intIter S (b i * n) y)))) atTop (𝓝 0) := by
  classical
  -- Stage 1: build `S₁ : ReturnStageState` on standard `(X, μ, T)` independent of Stage 2.
  obtain ⟨X', hX'm, hX'1, hX'⟩ :=
    advance_return_stage_inv_unit hPub (empty_return_stage hPub) rfl X μ T hT J hJ a ha ha0 p hp f hf
  refine ⟨X', hX'm, hX'1, fun x hx Y _ ν _ S hS K hK b hb hb0 q hq hqsum g hg ⟨i₀, hi₀⟩ => ?_⟩
  obtain ⟨S₁, hS₁c⟩ := hX' x hx
  have hSmp : MeasurePreserving S ν ν := hS.toMeasurePreserving
  let mHK : SubSigma Y := ⟨hostKraFactorGeneral ν S K, hostKraFactorGeneral_le ν S K⟩
  choose g0 hg0m hgg0 hg0Lp hg0top using fun i => exists_measurable_memLp_rep (hg i)
  have hi₀0 : ν[g0 i₀ | mHK.ms] =ᵐ[ν] 0 := (condExp_congr_ae (hgg0 i₀).symm).trans hi₀
  have hae_rep : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ),
      g i (intIter S (b i * (n : ℤ)) y) = g0 i (intIter S (b i * (n : ℤ)) y) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter S hSmp (b i * (n : ℤ))).quasiMeasurePreserving.ae (hgg0 i)
  -- Centered truncation for `i₀` if `q i₀ ≠ ⊤`, else exact `g0 i₀`.
  have hDistData :
      ∃ (hasDist : Bool) (gC0 : ℕ → Y → ℂ) (maj0 : ℕ → Y → ℝ),
        (hasDist = decide (q i₀ ≠ ⊤)) ∧
        (∀ R, Measurable (gC0 R) ∧ MemLp (gC0 R) ⊤ ν ∧ ν[gC0 R | mHK.ms] =ᵐ[ν] 0) ∧
        (q i₀ = ⊤ → ∀ R, gC0 R = g0 i₀) ∧
        (q i₀ ≠ ⊤ →
          (∀ R, Integrable (maj0 R) ν ∧ 0 ≤ᵐ[ν] maj0 R) ∧
          (∀ R, maj0 (R + 1) ≤ᵐ[ν] maj0 R) ∧
          Tendsto (fun R => ∫ y, maj0 R y ∂ν) atTop (𝓝 0) ∧
          (∀ R, ∀ᵐ y ∂ν, ‖g0 i₀ y - gC0 R y‖ ^ (q i₀).toReal ≤ maj0 R y)) := by
    by_cases hqi₀ : q i₀ = ⊤
    · refine ⟨false, fun _ => g0 i₀, fun _ _ => 0, by simp [hqi₀],
        fun _ => ⟨hg0m i₀, hqi₀ ▸ hg0Lp i₀, hi₀0⟩, fun _ _ => rfl, fun h => absurd hqi₀ h⟩
    · obtain ⟨gC, maj, hgC, hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩ :=
        centered_trunc_data mHK (hq i₀) hqi₀ (hg0m i₀) (hg0Lp i₀) hi₀0
      exact ⟨true, gC, maj, by simp [hqi₀], hgC, fun h => absurd h hqi₀,
        fun _ => ⟨hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩⟩
  obtain ⟨hasDist, gC0, maj0, hhasDist_eq, hgC0, hgC0_top, hgC0_fin⟩ := hDistData
  let GR : Fin K → ℕ → Y → ℂ := fun i R y =>
    if i = i₀ then gC0 R y
    else if q i = ⊤ then g0 i y
    else if ‖g0 i y‖ ≤ (R : ℝ) then g0 i y else 0
  have hGRm : ∀ i R, Measurable (GR i R) := fun i R => by
    dsimp [GR]; by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; exact (hgC0 R).1
    · simp only [hi, ↓reduceIte]; by_cases hqi : q i = ⊤
      · simp only [hqi, ↓reduceIte]; exact hg0m i
      · simp only [hqi, ↓reduceIte]
        exact Measurable.ite (measurableSet_le (hg0m i).norm measurable_const) (hg0m i) measurable_const
  have hGR_bdd : ∀ i R, MemLp (GR i R) ⊤ ν := fun i R => by
    dsimp [GR]; by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; exact (hgC0 R).2.1
    · simp only [hi, ↓reduceIte]; by_cases hqi : q i = ⊤
      · simp only [hqi, ↓reduceIte]; exact hqi ▸ hg0Lp i
      · simp only [hqi, ↓reduceIte]
        refine memLp_top_of_bound (Measurable.ite (measurableSet_le (hg0m i).norm measurable_const)
          (hg0m i) measurable_const).aestronglyMeasurable (R : ℝ)
          (Filter.Eventually.of_forall fun y => by split_ifs with h; exact h; simp)
  have hGR_i₀ : ∀ R, GR i₀ R = gC0 R := fun R => by funext y; simp [GR]
  -- Index sets on `Y`
  let LpSet : Finset (Fin K) := Finset.univ.filter fun i => q i ≠ ⊤ ∧ i ≠ i₀
  let InfSet : Finset (Fin K) := Finset.univ.filter fun i => q i = ⊤
  let nLp : ℕ := LpSet.card
  let nInf : ℕ := InfSet.card
  let eLp : Fin nLp ≃ LpSet := (Fintype.equivFinOfCardEq (Fintype.card_coe LpSet)).symm
  let eInf : Fin nInf ≃ InfSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InfSet)).symm
  let kLp : Fin nLp → Fin K := fun s => (eLp s).1
  let kInf : Fin nInf → Fin K := fun t => (eInf t).1
  have hkLp_ne : ∀ s, q (kLp s) ≠ ⊤ := fun s => (Finset.mem_filter.mp (eLp s).2).2.1
  have hkLp_nei₀ : ∀ s, kLp s ≠ i₀ := fun s => (Finset.mem_filter.mp (eLp s).2).2.2
  have hkInf_eq : ∀ t, q (kInf t) = ⊤ := fun t => (Finset.mem_filter.mp (eInf t).2).2
  choose Cinf hCinf0 hCinf using fun t : Fin nInf => hg0top (kInf t) (hkInf_eq t)
  have hGR_Lp_le : ∀ s R y, ‖GR (kLp s) R y‖ ≤ ‖g0 (kLp s) y‖ := fun s R y => by
    dsimp [GR]; simp only [hkLp_nei₀ s, hkLp_ne s, ↓reduceIte]; split_ifs <;> simp
  have hGR_Inf_eq : ∀ t R y, GR (kInf t) R y = g0 (kInf t) y := fun t R y => by
    dsimp [GR]; by_cases hi : kInf t = i₀
    · simp only [hi, ↓reduceIte]; rw [hgC0_top (hi ▸ hkInf_eq t) R]
    · simp [hi, hkInf_eq t]
  -- Birkhoff for ordinary `LpSet` slots on `Y`
  let qR : Fin nLp → ℝ := fun s => (q (kLp s)).toReal
  have hqR_ge1 : ∀ s, 1 ≤ qR s := fun s => by
    simpa [qR] using ENNReal.toReal_mono (hkLp_ne s) (hq (kLp s))
  let Sb : Fin K → Y → Y := fun i => intIter S (b i)
  have hSb_mp : ∀ i, MeasurePreserving (Sb i) ν ν := fun i => measurePreserving_intIter S hSmp (b i)
  let Mfn : Fin nLp → Y → ℝ := fun s =>
    ν[fun y => ‖g0 (kLp s) y‖ ^ qR s | StatLean.TimeSeries.invariantSigma (Sb (kLp s))]
  let δfn : Fin nLp → ℕ → Y → ℝ := fun s R =>
    ν[fun y => ‖g0 (kLp s) y - GR (kLp s) R y‖ ^ qR s |
      StatLean.TimeSeries.invariantSigma (Sb (kLp s))]
  have hae_birk_ord : ∀ᵐ y ∂ν,
      (∀ s : Fin nLp, 0 ≤ Mfn s y ∧
        Tendsto (fun N => cesaro N (fun n => ‖g0 (kLp s) (intIter S (b (kLp s) * (n : ℤ)) y)‖ ^ qR s))
          atTop (𝓝 (Mfn s y))) ∧
      (∀ (s : Fin nLp) (R : ℕ), 0 ≤ δfn s R y ∧
        Tendsto (fun N => cesaro N (fun n =>
          ‖g0 (kLp s) (intIter S (b (kLp s) * (n : ℤ)) y) -
            GR (kLp s) R (intIter S (b (kLp s) * (n : ℤ)) y)‖ ^ qR s))
          atTop (𝓝 (δfn s R y))) ∧
      (∀ s : Fin nLp, Tendsto (fun R => δfn s R y) atTop (𝓝 0)) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro s
      have hint := integrable_norm_rpow_of_memLp (hq (kLp s)) (hkLp_ne s) (hg0Lp (kLp s))
      have hnn : ∀ᵐ y ∂ν, 0 ≤ Mfn s y :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb' := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hSb_mp (kLp s)) (hSb_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb'] with y h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Sb]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro R
      have hdiffLp : MemLp (fun y => g0 (kLp s) y - GR (kLp s) R y) (q (kLp s)) ν :=
        (hg0Lp (kLp s)).sub ((hGR_bdd (kLp s) R).mono_exponent le_top)
      have hint := integrable_norm_rpow_of_memLp (hq (kLp s)) (hkLp_ne s) hdiffLp
      have hnn : ∀ᵐ y ∂ν, 0 ≤ δfn s R y :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hb' := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hSb_mp (kLp s)) (hSb_mp (kLp s)).measurable hint
      filter_upwards [hnn, hb'] with y h1 h2
      refine ⟨h1, h2.congr fun N => ?_⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Sb]
        rw [intIter_iterate_eq]
    · rw [ae_all_iff]; intro s
      have hpos : 0 < qR s := lt_of_lt_of_le zero_lt_one (hqR_ge1 s)
      let gR' : ℕ → Y → ℝ := fun R y => ‖g0 (kLp s) y - GR (kLp s) R y‖ ^ qR s
      have hgR_eq : ∀ R y, gR' R y = if ‖g0 (kLp s) y‖ ≤ (R : ℝ) then 0 else ‖g0 (kLp s) y‖ ^ qR s := by
        intro R y; dsimp [gR', GR]; simp only [hkLp_nei₀ s, hkLp_ne s, ↓reduceIte]
        split_ifs with h; simp [Real.zero_rpow hpos.ne']; simp
      have hgR_anti : ∀ R y, gR' (R + 1) y ≤ gR' R y := by
        intro R y; rw [hgR_eq (R + 1) y, hgR_eq R y]
        by_cases h2 : ‖g0 (kLp s) y‖ ≤ (R : ℝ)
        · have h1 : ‖g0 (kLp s) y‖ ≤ (R : ℝ) + 1 := by linarith
          simp [h1, h2]
        · simp only [h2, ↓reduceIte]; split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
      have hgR_int0 : Integrable (gR' 0) ν :=
        integrable_norm_rpow_of_memLp (hq (kLp s)) (hkLp_ne s)
          ((hg0Lp (kLp s)).sub ((hGR_bdd (kLp s) 0).mono_exponent le_top))
      have hgR_zero : ∀ y, Tendsto (fun R => gR' R y) atTop (𝓝 0) := fun y => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖g0 (kLp s) y‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        simp [hgR_eq R y, hR₀.trans (Nat.cast_le.mpr hR)]
      exact condExp_antitone_tendsto_zero
        ⟨StatLean.TimeSeries.invariantSigma (Sb (kLp s)), StatLean.TimeSeries.invariantSigma_le _⟩
        gR' (fun R => (((hg0m (kLp s)).sub (hGRm (kLp s) R)).norm).pow_const (qR s))
        (fun R y => Real.rpow_nonneg (norm_nonneg _) _) hgR_anti hgR_int0 hgR_zero
  -- Birkhoff for distinguished slot `i₀`
  let pDist : ℝ := if q i₀ = ⊤ then 1 else (q i₀).toReal
  have hpDist : 1 ≤ pDist := by
    dsimp [pDist]; split_ifs with h; exact le_rfl; simpa using ENNReal.toReal_mono h (hq i₀)
  let MDistFn : Y → ℝ :=
    ν[fun y => ‖g0 i₀ y‖ ^ pDist | StatLean.TimeSeries.invariantSigma (Sb i₀)]
  let δDistFn : ℕ → Y → ℝ := fun R =>
    ν[maj0 R | StatLean.TimeSeries.invariantSigma (Sb i₀)]
  have hae_birk_dist : ∀ᵐ y ∂ν,
      (hasDist = true →
        0 ≤ MDistFn y ∧
        Tendsto (fun N => cesaro N (fun n => ‖g0 i₀ (intIter S (b i₀ * (n : ℤ)) y)‖ ^ pDist))
          atTop (𝓝 (MDistFn y)) ∧
        (∀ (R n : ℕ), ‖g0 i₀ (intIter S (b i₀ * (n : ℤ)) y) - gC0 R (intIter S (b i₀ * (n : ℤ)) y)‖ ^ pDist ≤
          maj0 R (intIter S (b i₀ * (n : ℤ)) y)) ∧
        (∀ R, 0 ≤ δDistFn R y ∧
          Tendsto (fun N => cesaro N (fun n => maj0 R (intIter S (b i₀ * (n : ℤ)) y)))
            atTop (𝓝 (δDistFn R y))) ∧
        Tendsto (fun R => δDistFn R y) atTop (𝓝 0)) := by
    by_cases hqi₀ : q i₀ = ⊤
    · refine Filter.Eventually.of_forall fun _ h => ?_
      rw [hhasDist_eq] at h; simp [hqi₀] at h
    · have hpDist_eq : pDist = (q i₀).toReal := by simp [pDist, hqi₀]
      obtain ⟨hmaj_int, hmaj_anti, hmaj_int0, hmaj_bd⟩ := hgC0_fin hqi₀
      have hM_int : Integrable (fun y => ‖g0 i₀ y‖ ^ pDist) ν := by
        rw [hpDist_eq]; exact integrable_norm_rpow_of_memLp (hq i₀) hqi₀ (hg0Lp i₀)
      have hM_nn : ∀ᵐ y ∂ν, 0 ≤ MDistFn y :=
        condExp_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hM_birk := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
        (hSb_mp i₀) (hSb_mp i₀).measurable hM_int
      have hbd_ae : ∀ᵐ y ∂ν, ∀ (R n : ℕ),
          ‖g0 i₀ (intIter S (b i₀ * (n : ℤ)) y) - gC0 R (intIter S (b i₀ * (n : ℤ)) y)‖ ^ pDist ≤
            maj0 R (intIter S (b i₀ * (n : ℤ)) y) := by
        rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro n
        have h1 := (measurePreserving_intIter S hSmp (b i₀ * (n : ℤ))).quasiMeasurePreserving.ae
          (hmaj_bd R)
        filter_upwards [h1] with y hy; simpa [hpDist_eq] using hy
      have hδ_birk : ∀ᵐ y ∂ν, ∀ R, 0 ≤ δDistFn R y ∧
          Tendsto (fun N => cesaro N (fun n => maj0 R (intIter S (b i₀ * (n : ℤ)) y)))
            atTop (𝓝 (δDistFn R y)) := by
        rw [ae_all_iff]; intro R
        have hnn : ∀ᵐ y ∂ν, 0 ≤ δDistFn R y := condExp_nonneg (hmaj_int R).2
        have hb' := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
          (hSb_mp i₀) (hSb_mp i₀).measurable (hmaj_int R).1
        filter_upwards [hnn, hb'] with y h1 h2
        refine ⟨h1, h2.congr fun N => ?_⟩
        rw [← cesaro_eq_birkhoffAverage]
        exact cesaro_congr N fun n => by
          dsimp only [Sb]
          rw [intIter_iterate_eq]
      have hδ_zero : ∀ᵐ y ∂ν, Tendsto (fun R => δDistFn R y) atTop (𝓝 0) :=
        condExp_antitone_ae_tendsto_zero
          ⟨StatLean.TimeSeries.invariantSigma (Sb i₀), StatLean.TimeSeries.invariantSigma_le _⟩
          maj0 (fun R => (hmaj_int R).1) (fun R => (hmaj_int R).2) hmaj_anti hmaj_int0
      filter_upwards [hM_nn, hM_birk, hbd_ae, hδ_birk, hδ_zero] with y h1 h2 h3 h4 h5 _
      refine ⟨h1, h2.congr fun N => ?_, h3, h4, h5⟩
      rw [← cesaro_eq_birkhoffAverage]
      exact cesaro_congr N fun n => by
        dsimp only [Sb]
        rw [intIter_iterate_eq]
  -- For EVERY `R : ℕ`, the bounded truncated average converges to `0` `ν`-a.e. by
  -- `advance_return_stage` + `finish_return_stage` + `thm_6_2_nonstandard_target_bounded`!
  have hae_kill : ∀ᵐ y ∂ν, ∀ R : ℕ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        S₁.G R (S₁.O.point (n : ℤ)) * ∏ i : Fin K, GR i R (intIter S (b i * (n : ℤ)) y)))
        atTop (𝓝 0) := by
    rw [ae_all_iff]; intro R
    -- Build a bounded-weight `ReturnStageState` for `w_R n := S₁.G R (S₁.O.point n)`!
    let S_R : ReturnStageState 0 (fun n : ℕ => S₁.G R (S₁.O.point (n : ℤ))) := {
      O := S₁.O, hO := S₁.hO, G := fun _ => S₁.G R, c := 1, numLp := 0, numInf := 1,
      p := Fin.elim0, hp := fun s => Fin.elim0 s, hbudget := by simp,
      f := Fin.elim0, g := Fin.elim0, hgf := fun s => Fin.elim0 s,
      h := fun _ n => S₁.G R (S₁.O.point (n : ℤ)),
      C := fun _ => (isCompact_range (S₁.G R).continuous).isBounded.exists_pos_norm_le.choose,
      hC := fun _ => le_of_lt (isCompact_range (S₁.G R).continuous).isBounded.exists_pos_norm_le.choose_spec.1,
      hh := fun _ n => (isCompact_range (S₁.G R).continuous).isBounded.exists_pos_norm_le.choose_spec.2
        _ ⟨_, rfl⟩,
      hw := fun n => by simp, hG := fun _ n => by simp,
      M := Fin.elim0, hM_nonneg := fun s => Fin.elim0 s, hM := fun s => Fin.elim0 s,
      δ := Fin.elim0, hδ_nonneg := fun s => Fin.elim0 s, hδ := fun s => Fin.elim0 s,
      hδ0 := fun s => Fin.elim0 s }
    have hconvR : ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        S₁.G R (S₁.O.point (n : ℤ)) * ∏ i : Fin K, GR i R (intIter S (b i * (n : ℤ)) y)))
        atTop (𝓝 L) := by
      have hbudR : (0 : ENNReal) + ∑ _ : Fin K, (⊤ : ENNReal)⁻¹ ≤ 1 := by simp
      obtain ⟨Y', hY'm, hY'1, hY'⟩ := advance_return_stage hPub S_R Y ν S hSmp K b
        (Or.inr ⟨S, rfl⟩) (fun _ => ⊤) (fun _ => le_top) hbudR (fun i => GR i R) (fun i => hGR_bdd i R)
      have hmem : ∀ᵐ y ∂ν, y ∈ Y' := by
        rw [ae_iff]; exact (prob_compl_eq_zero_iff hY'm).mpr hY'1
      filter_upwards [hmem] with y hy
      obtain ⟨S₂⟩ := hY' y hy
      obtain ⟨L, hL⟩ := finish_return_stage S₂ hbudR (fun _ => 1) ⟨0, by simp [IsNilsequenceOfStep]⟩
      refine ⟨L, hL.congr fun N => cesaro_congr N fun n => ?_⟩
      simp only [one_mul, orbitStep_eq_intIter]
    have hwR_bd : ∃ M : ℝ, ∀ n : ℕ, ‖S₁.G R (S₁.O.point (n : ℤ))‖ ≤ M := by
      obtain ⟨M, _, hM⟩ := (isCompact_range (S₁.G R).continuous).isBounded.exists_pos_norm_le
      exact ⟨M, fun n => hM _ ⟨_, rfl⟩⟩
    exact thm_6_2_nonstandard_target_bounded hPub Y ν S hS K hK b hb hb0
      (fun n => S₁.G R (S₁.O.point (n : ℤ))) hwR_bd (fun i => GR i R) (fun i => hGR_bdd i R)
      hconvR i₀ (by rw [hGR_i₀ R]; exact (hgC0 R).2.2)
  -- Product split & budget sum across `S₁` + `Y`
  have hprod_split3 : ∀ (val : Fin K → ℂ),
      (∏ i : Fin K, val i) =
        (if hasDist then val i₀ else 1) *
          (∏ s : Fin nLp, val (kLp s)) * (∏ t : Fin nInf, val (kInf t)) := by
    intro val
    have hdisj : Disjoint LpSet InfSet := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2.1 (Finset.mem_filter.mp hk2).2
    have hLp_eq : ∏ s : Fin nLp, val (kLp s) = ∏ i ∈ LpSet, val i := by
      rw [← Finset.prod_coe_sort LpSet]
      exact Fintype.prod_equiv eLp (fun s => val (kLp s)) (fun k => val k.1) (fun _ => rfl)
    have hInf_eq : ∏ t : Fin nInf, val (kInf t) = ∏ i ∈ InfSet, val i := by
      rw [← Finset.prod_coe_sort InfSet]
      exact Fintype.prod_equiv eInf (fun t => val (kInf t)) (fun k => val k.1) (fun _ => rfl)
    rw [hLp_eq, hInf_eq]
    by_cases hqi₀ : q i₀ = ⊤
    · have hhd : hasDist = false := by rw [hhasDist_eq]; simp [hqi₀]
      simp only [hhd, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hunion : LpSet ∪ InfSet = Finset.univ := by
        ext i; simp only [LpSet, InfSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases h : q i = ⊤
        · exact Or.inr h
        · exact Or.inl ⟨h, fun hi => h (hi ▸ hqi₀)⟩
      rw [← Finset.prod_union hdisj, hunion]
    · have hhd : hasDist = true := by rw [hhasDist_eq]; simp [hqi₀]
      simp only [hhd, ↓reduceIte]
      have hi₀_not_mem : i₀ ∉ LpSet ∪ InfSet := by simp [LpSet, InfSet, hqi₀]
      have hunion : insert i₀ (LpSet ∪ InfSet) = Finset.univ := by
        ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, LpSet, InfSet]
        by_cases hi : i = i₀
        · exact Or.inl hi
        · by_cases h : q i = ⊤
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl ⟨h, hi⟩)
      rw [mul_assoc, ← Finset.prod_union hdisj, ← Finset.prod_insert hi₀_not_mem, hunion]
  have hsum_real :
      (if hasDist then 1 / pDist else 0) +
        ∑ s : Fin (S₁.numLp + nLp), 1 / Fin.addCases S₁.p qR s ≤ 1 := by
    have hbud_Y : (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
        ∑ s : Fin nLp, ENNReal.ofReal (1 / qR s) ≤ ∑ i : Fin K, (q i)⁻¹ := by
      have hterm : ∀ s : Fin nLp, ENNReal.ofReal (1 / qR s) = (q (kLp s))⁻¹ := fun s => by
        have hqR_pos : 0 < qR s := lt_of_lt_of_le zero_lt_one (hqR_ge1 s)
        rw [one_div, ENNReal.ofReal_inv_of_pos hqR_pos, ENNReal.ofReal_toReal (hkLp_ne s)]
      simp_rw [hterm]
      have hLp_sum : ∑ s : Fin nLp, (q (kLp s))⁻¹ = ∑ i ∈ LpSet, (q i)⁻¹ := by
        rw [← Finset.sum_coe_sort LpSet]
        exact Fintype.sum_equiv eLp (fun s => (q (kLp s))⁻¹) (fun k => (q k.1)⁻¹) (fun _ => rfl)
      rw [hLp_sum]
      by_cases hqi₀ : q i₀ = ⊤
      · have hhd : hasDist = false := by rw [hhasDist_eq]; simp [hqi₀]
        simp only [hhd, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
      · have hhd : hasDist = true := by rw [hhasDist_eq]; simp [hqi₀]
        simp only [hhd, ↓reduceIte]
        have hpDist_pos : 0 < pDist := lt_of_lt_of_le zero_lt_one hpDist
        have hterm0 : ENNReal.ofReal (1 / pDist) = (q i₀)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hpDist_pos]
          simp [pDist, hqi₀, ENNReal.ofReal_toReal hqi₀]
        rw [hterm0]
        have hi₀_not_Lp : i₀ ∉ LpSet := by simp [LpSet]
        rw [← Finset.sum_insert (f := fun i => (q i)⁻¹) hi₀_not_Lp]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
    have h1 : ENNReal.ofReal ((if hasDist then 1 / pDist else 0) +
        ∑ s : Fin (S₁.numLp + nLp), 1 / Fin.addCases S₁.p qR s) ≤ 1 := by
      have hpAll : ∀ s : Fin (S₁.numLp + nLp), (1 : ℝ) ≤ Fin.addCases S₁.p qR s :=
        fun s => Fin.addCases (fun s₁ => by simpa using S₁.hp s₁) (fun s₂ => by simpa using hqR_ge1 s₂) s
      rw [ENNReal.ofReal_add (by split_ifs <;> positivity)
          (Finset.sum_nonneg fun s _ => by have := hpAll s; positivity),
        ENNReal.ofReal_sum_of_nonneg (fun s _ => by have := hpAll s; positivity),
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hite : ENNReal.ofReal (if hasDist then 1 / pDist else 0) =
          if hasDist then ENNReal.ofReal (1 / pDist) else 0 := by split_ifs <;> simp
      rw [hite]
      calc (if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
              ((∑ s, ENNReal.ofReal (1 / S₁.p s)) + ∑ s, ENNReal.ofReal (1 / qR s))
          = (∑ s, ENNReal.ofReal (1 / S₁.p s)) +
              ((if hasDist then ENNReal.ofReal (1 / pDist) else 0) +
                ∑ s, ENNReal.ofReal (1 / qR s)) := by ac_rfl
        _ ≤ (0 + ∑ j : Fin J, (p j)⁻¹) + ∑ i : Fin K, (q i)⁻¹ := add_le_add S₁.hbudget hbud_Y
        _ = (∑ j : Fin J, (p j)⁻¹) + ∑ i : Fin K, (q i)⁻¹ := by simp
        _ ≤ 1 := hqsum
    exact ENNReal.ofReal_le_one.mp h1
  filter_upwards [hae_rep, hae_birk_ord, hae_birk_dist, hae_kill] with
    y hy_rep ⟨hy_M, hy_δ, hy_δ0⟩ hy_dist hy_kill
  let fDist : ℕ → ℂ := fun n => if hasDist then g0 i₀ (intIter S (b i₀ * (n : ℤ)) y) else 1
  let gDist : ℕ → ℕ → ℂ := fun R n => if hasDist then gC0 R (intIter S (b i₀ * (n : ℤ)) y) else 1
  let MDistVal : ℝ := if hasDist then MDistFn y else 0
  let δDistVal : ℕ → ℝ := fun R => if hasDist then δDistFn R y else 0
  have hres := tendsto_zero_of_hk_approx (fun _ : ℕ => (1 : ℂ)) 1 zero_le_one (fun _ => by simp)
    hasDist pDist hpDist fDist gDist
    (fun h => ⟨fun n => by simp [fDist, h], fun R n => by simp [gDist, h]⟩)
    MDistVal (if h : hasDist = true then by simpa [MDistVal, h] using (hy_dist h).1 else by simp [MDistVal, h])
    (fun h => by simpa [fDist, MDistVal, h] using (hy_dist h).2.1)
    (fun R n => maj0 R (intIter S (b i₀ * (n : ℤ)) y))
    (fun h R n => by simpa [fDist, gDist, h] using (hy_dist h).2.2.1 R n)
    δDistVal (fun R => if h : hasDist = true then by simpa [δDistVal, h] using ((hy_dist h).2.2.2.1 R).1 else by simp [δDistVal, h])
    (fun h R => by simpa [δDistVal, h] using ((hy_dist h).2.2.2.1 R).2)
    (fun h => by simpa [δDistVal, h] using (hy_dist h).2.2.2.2)
    (S₁.numLp + nLp) (S₁.numInf + nInf)
    (Fin.addCases S₁.p qR)
    (fun s => Fin.addCases (fun s₁ => by simpa using S₁.hp s₁) (fun s₂ => by simpa using hqR_ge1 s₂) s)
    hsum_real
    (Fin.addCases S₁.f (fun s n => g0 (kLp s) (intIter S (b (kLp s) * (n : ℤ)) y)))
    (Fin.addCases S₁.g (fun s R n => GR (kLp s) R (intIter S (b (kLp s) * (n : ℤ)) y)))
    (fun s R n => Fin.addCases (fun s₁ => by simpa using S₁.hgf s₁ R n)
      (fun s₂ => by simpa using hGR_Lp_le s₂ R _) s)
    (Fin.addCases S₁.h (fun t n => g0 (kInf t) (intIter S (b (kInf t) * (n : ℤ)) y)))
    (Fin.addCases S₁.C Cinf)
    (fun t => Fin.addCases (fun t₁ => by simpa using S₁.hC t₁) (fun t₂ => by simpa using hCinf0 t₂) t)
    (fun t n => Fin.addCases (fun t₁ => by simpa using S₁.hh t₁ n)
      (fun t₂ => by simpa using hCinf t₂ _) t)
    (Fin.addCases S₁.M (fun s => Mfn s y))
    (fun s => Fin.addCases (fun s₁ => by simpa using S₁.hM_nonneg s₁)
      (fun s₂ => by simpa using (hy_M s₂).1) s)
    (fun s => Fin.addCases (fun s₁ => by simpa using S₁.hM s₁)
      (fun s₂ => by simpa using (hy_M s₂).2) s)
    (Fin.addCases S₁.δ (fun s R => δfn s R y))
    (fun s R => Fin.addCases (fun s₁ => by simpa using S₁.hδ_nonneg s₁ R)
      (fun s₂ => by simpa using (hy_δ s₂ R).1) s)
    (fun s R => Fin.addCases (fun s₁ => by simpa using S₁.hδ s₁ R)
      (fun s₂ => by simpa using (hy_δ s₂ R).2) s)
    (fun s => Fin.addCases (fun s₁ => by simpa using S₁.hδ0 s₁)
      (fun s₂ => by simpa using hy_δ0 s₂) s)
    (fun R => (hy_kill R).congr fun N => cesaro_congr N fun n => by
      have hSG := S₁.hG R n
      rw [hS₁c, one_mul, one_mul] at hSG
      rw [hSG, hprod_split3 (fun i => GR i R (intIter S (b i * (n : ℤ)) y)),
        Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, one_mul]
      have h1 : (if hasDist then GR i₀ R (intIter S (b i₀ * (n : ℤ)) y) else 1) = gDist R n := by
        simp [gDist, hGR_i₀ R]
      have h2 : (∏ t : Fin nInf, GR (kInf t) R (intIter S (b (kInf t) * (n : ℤ)) y)) =
          ∏ t : Fin nInf, g0 (kInf t) (intIter S (b (kInf t) * (n : ℤ)) y) :=
        Finset.prod_congr rfl fun t _ => hGR_Inf_eq t R _
      rw [h1, h2]; ring)
  refine hres.congr fun N => cesaro_congr N fun n => ?_
  have hSw := S₁.hw n
  rw [hS₁c, one_mul, one_mul] at hSw
  have hgy : ∏ i : Fin K, g i (intIter S (b i * (n : ℤ)) y) =
      ∏ i : Fin K, g0 i (intIter S (b i * (n : ℤ)) y) :=
    Finset.prod_congr rfl fun i _ => hy_rep i n
  rw [hSw, hgy, hprod_split3 (fun i => g0 i (intIter S (b i * (n : ℤ)) y)),
    Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, one_mul, fDist]
  ring

/-- **Corollary 1.4(1)** (Unconditional resolution of the Assani--Folks--Moore problem,
`[AFM25, Eq. (3)]`). -/
theorem corollary_1_4_part1_proof
    (hPub : PublishedInputs)
    (J K : ℕ) (hJ : 0 < J) (hK : 0 < K)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (g : Fin K → Y → ℂ), (∀ k, MemLp (g k) ⊤ ν) →
            ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (T^[((j : ℕ) + 1) * n] x)) *
                (∏ k : Fin K, g k (S^[((k : ℕ) + 1) * n] y)))) atTop (𝓝 L) := by
  have ha : SpeedsAdmissible T (fun j : Fin J => ((j : ℕ) + 1 : ℤ)) :=
    Or.inl (fun j => by positivity)
  have hpsum : (∑ _ : Fin J, (⊤ : ENNReal)⁻¹) ≤ 1 := by simp
  obtain ⟨X', hX'm, hX'1, hX'⟩ :=
    theorem_1_1_proof hPub X μ T hT J hJ (fun j => ((j : ℕ) + 1 : ℤ)) ha
      (fun _ => ⊤) (fun _ => le_top) hpsum f hf
  refine ⟨X', hX'm, hX'1, fun x hx Y _ ν _ S hS g hg => ?_⟩
  have hb : SpeedsAdmissible S (fun k : Fin K => ((k : ℕ) + 1 : ℤ)) :=
    Or.inl (fun k => by positivity)
  have hqsum : (∑ _ : Fin J, (⊤ : ENNReal)⁻¹) + (∑ _ : Fin K, (⊤ : ENNReal)⁻¹) ≤ 1 := by simp
  obtain ⟨Y', hY'm, hY'1, hY'⟩ :=
    hX' x hx Y ν S hS K hK (fun k => ((k : ℕ) + 1 : ℤ)) hb
      (fun _ => ⊤) (fun _ => le_top) hqsum g hg
  have hmem : ∀ᵐ y ∂ν, y ∈ Y' := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hY'm).mpr hY'1
  filter_upwards [hmem] with y hy
  have hu : IsNilsequence (fun _ : ℤ => (1 : ℂ)) := ⟨0, by simp [IsNilsequenceOfStep]⟩
  obtain ⟨L, hL⟩ := hY' y hy (fun _ => 1) hu
  refine ⟨L, ?_⟩
  refine hL.congr fun N => ?_
  refine cesaro_congr N fun n => ?_
  have hstep1 : ∀ j : Fin J, orbitStep T (((j : ℕ) + 1 : ℤ) * (n : ℤ)) x =
      T^[((j : ℕ) + 1) * n] x := fun j => by
    rw [orbitStep_of_nonneg T (by positivity)]
    congr 1
  have hstep2 : ∀ k : Fin K, orbitStep S (((k : ℕ) + 1 : ℤ) * (n : ℤ)) y =
      S^[((k : ℕ) + 1) * n] y := fun k => by
    rw [orbitStep_of_nonneg S (by positivity)]
    congr 1
  simp only [one_mul, hstep1, hstep2]

/-- **Corollary 1.4(2)** (Resolution of Problem 6 of Fornal--Krause `[FK26, p. 17]`). -/
theorem corollary_1_4_part2_proof
    (hPub : PublishedInputs)
    (Ω : Type) [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    (S : Ω → Ω) (hS : MeasurePreserving S μ₀ μ₀)
    (h : Ω → ℂ) (hh : MemLp h ⊤ μ₀) :
    ∃ Ωh : Set Ω, MeasurableSet Ωh ∧ μ₀ Ωh = 1 ∧
      ∀ ω ∈ Ωh,
        ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ (f g : X → ℂ), MemLp f ⊤ μ → MemLp g ⊤ μ →
            ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              h (S^[n] ω) * f (intIter T (n : ℤ) x) * g (intIter T (-(n : ℤ)) x)))
              atTop (𝓝 L) := by
  have ha : SpeedsAdmissible S (fun _ : Fin 1 => (1 : ℤ)) := Or.inl (fun _ => by positivity)
  have hpsum : (∑ _ : Fin 1, (⊤ : ENNReal)⁻¹) ≤ 1 := by simp
  obtain ⟨Ωh, hΩm, hΩ1, hΩ⟩ :=
    theorem_1_1_proof hPub Ω μ₀ S hS 1 Nat.one_pos (fun _ => 1) ha
      (fun _ => ⊤) (fun _ => le_top) hpsum (fun _ => h) (fun _ => hh)
  refine ⟨Ωh, hΩm, hΩ1, fun ω hω X _ μ _ T hT f g hf hg => ?_⟩
  let b : Fin 2 → ℤ := ![1, -1]
  have hb : SpeedsAdmissible (T : X → X) b := Or.inr ⟨T, rfl⟩
  have hqsum : (∑ _ : Fin 1, (⊤ : ENNReal)⁻¹) + (∑ _ : Fin 2, (⊤ : ENNReal)⁻¹) ≤ 1 := by simp
  let fg : Fin 2 → X → ℂ := ![f, g]
  have hfg : ∀ i : Fin 2, MemLp (fg i) ⊤ μ := fun i => by fin_cases i <;> assumption
  obtain ⟨X', hX'm, hX'1, hX'⟩ :=
    hΩ ω hω X μ T hT 2 (by norm_num) b hb (fun _ => ⊤) (fun _ => le_top) hqsum fg hfg
  have hmem : ∀ᵐ x ∂μ, x ∈ X' := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hX'm).mpr hX'1
  filter_upwards [hmem] with x hx
  have hu : IsNilsequence (fun _ : ℤ => (1 : ℂ)) := ⟨0, by simp [IsNilsequenceOfStep]⟩
  obtain ⟨L, hL⟩ := hX' x hx (fun _ => 1) hu
  refine ⟨L, ?_⟩
  refine hL.congr fun N => ?_
  refine cesaro_congr N fun n => ?_
  have hs : orbitStep S (n : ℤ) ω = S^[n] ω := by
    rw [orbitStep_of_nonneg S (by positivity)]
    simp
  simp only [Fin.prod_univ_one, Fin.prod_univ_two, one_mul, b, fg, Matrix.cons_val_zero,
    Matrix.cons_val_one, hs, orbitStep_eq_intIter, neg_mul, mul_assoc]

end ReturnTimes
