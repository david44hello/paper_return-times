-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.ErgodicDecomposition

/-!
# Appendix A — Self-Contained Distal Towers and Orthonormal Fiber Bases

Proves the three Furstenberg--Zimmer structural lemmas of the paper Appendix A:
1. `lem_A_3_part1` and `lem_A_3_part3` (Lemma A.3): bounded fiberwise orthonormal bases `e_1, ..., e_d` with
   `∑ |e_r(y)|^2 = d` a.e., bounded projection `‖P_M g‖_∞ ≤ √d ‖g‖_∞`, and `L^2`-density of
   finite-rank modules preserving `Z_∞`-orthogonality.
2. `lem_A_1_fz_dichotomy` (Lemma A.1): self-contained Furstenberg--Zimmer dichotomy and existence
   of a maximal distal factor `D(Y, S)` for every ergodic invertible standard system.
3. `lem_A_2_rel_tower` (Lemma A.2): relativized distal tower over `Z_∞(Y, S)` (`IsDistalOver ν S
   Z_∞ (SubSigma.top Y)` for any ergodic invertible distal standard system `(Y, ν, S)`).
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal

/-! ### Section 1: Basic algebraic, `SubSigma`, `IsInvFactor`, and ergodicity helpers -/

private theorem mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have him : (z * conj z).im = 0 := by simp [Complex.mul_im]; ring
  have hre : 0 ≤ (z * conj z).re := by simp [Complex.mul_re]; nlinarith
  have hnorm : ‖z * conj z‖ = ‖z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, sq]
  have heq : z * conj z = (((z * conj z).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [heq, Complex.norm_real, Real.norm_of_nonneg hre] at hnorm
  rw [heq, hnorm]

theorem dt_subSigma_ext {Y : Type*} [MeasurableSpace Y] {A B : SubSigma Y}
    (h : A.ms = B.ms) : A = B := by
  cases A; cases B; cases h; rfl

theorem mp_symm {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) : MeasurePreserving T.symm μ μ := by
  refine ⟨T.symm.measurable, ?_⟩
  conv_lhs => rw [← hT.map_eq]
  rw [Measure.map_map T.symm.measurable T.measurable]
  have hid : (T.symm : X → X) ∘ (T : X → X) = id := by funext x; simp
  rw [hid, Measure.map_id]

theorem dt_isInvFactor_bot {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) :
    IsInvFactor S (SubSigma.bot Y) := by
  unfold IsInvFactor SubSigma.bot
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
  constructor
  · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · exact ⟨Set.univ, Or.inr rfl, rfl⟩

theorem dt_isInvFactor_top {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) :
    IsInvFactor S (SubSigma.top Y) := by
  unfold IsInvFactor SubSigma.top
  ext s
  simp only [MeasurableSpace.measurableSet_comap]
  refine ⟨?_, fun hs => ⟨S.symm ⁻¹' s, S.symm.measurable hs, by ext y; simp⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact S.measurable ht

theorem isInvFactor_measurable {Y : Type*} [MeasurableSpace Y]
    {S : Y ≃ᵐ Y} {A : SubSigma Y} (hA : IsInvFactor S A) :
    @Measurable Y Y A.ms A.ms S := by
  intro s hs
  rw [← hA]
  exact ⟨s, hs, rfl⟩

theorem isInvFactor_measurable_symm {Y : Type*} [MeasurableSpace Y]
    {S : Y ≃ᵐ Y} {A : SubSigma Y} (hA : IsInvFactor S A) :
    @Measurable Y Y A.ms A.ms S.symm := by
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap S A.ms] s := by rwa [hA]
  rcases hs' with ⟨t, ht, rfl⟩
  convert ht using 1
  ext y; simp

private theorem comap_equiv_le_iff {Y : Type*} {m₁ m₂ : MeasurableSpace Y} [MeasurableSpace Y]
    (S : Y ≃ᵐ Y) :
    MeasurableSpace.comap S m₁ ≤ m₂ ↔ m₁ ≤ MeasurableSpace.comap S.symm m₂ := by
  constructor
  · intro h s hs
    refine ⟨S ⁻¹' s, h (S ⁻¹' s) ⟨s, hs, rfl⟩, ?_⟩
    ext y
    simp only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  · intro h s hs
    rcases hs with ⟨t, ht, rfl⟩
    rcases h t ht with ⟨u, hu, hu_eq⟩
    convert hu using 1
    ext y
    have hmem := congrArg (fun E : Set Y => S y ∈ E) hu_eq
    simp only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply] at hmem
    exact (eq_iff_iff.mp hmem).symm

private theorem comap_equiv_sup {Y : Type*} {m₁ m₂ : MeasurableSpace Y} [MeasurableSpace Y]
    (S : Y ≃ᵐ Y) :
    MeasurableSpace.comap S (m₁ ⊔ m₂) =
      MeasurableSpace.comap S m₁ ⊔ MeasurableSpace.comap S m₂ := by
  apply le_antisymm
  · rw [comap_equiv_le_iff]
    refine sup_le ?_ ?_
    · rw [← comap_equiv_le_iff]; exact le_sup_left
    · rw [← comap_equiv_le_iff]; exact le_sup_right
  · exact sup_le (MeasurableSpace.comap_mono le_sup_left)
      (MeasurableSpace.comap_mono le_sup_right)

theorem comap_equiv_iSup {Y : Type*} [MeasurableSpace Y] {ι : Sort*} (S : Y ≃ᵐ Y)
    (m : ι → MeasurableSpace Y) :
    MeasurableSpace.comap S (⨆ i, m i) = ⨆ i, MeasurableSpace.comap S (m i) := by
  apply le_antisymm
  · rw [comap_equiv_le_iff]
    refine iSup_le fun i => ?_
    rw [← comap_equiv_le_iff]
    exact le_iSup (fun j => MeasurableSpace.comap S (m j)) i
  · exact iSup_le fun i => MeasurableSpace.comap_mono (le_iSup m i)

theorem dt_isInvFactor_sup {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y}
    {A B : SubSigma Y} (hA : IsInvFactor S A) (hB : IsInvFactor S B) :
    IsInvFactor S (A.sup B) := by
  unfold IsInvFactor SubSigma.sup at *
  rw [comap_equiv_sup, hA, hB]

private theorem isInvFactor_iSup {Y : Type*} [MeasurableSpace Y] {ι : Sort*}
    {S : Y ≃ᵐ Y} {F : ι → SubSigma Y} (hF : ∀ i, IsInvFactor S (F i)) :
    IsInvFactor S (SubSigma.iSup F) := by
  unfold IsInvFactor SubSigma.iSup at *
  rw [comap_equiv_iSup]
  congr 1; funext i; exact hF i

theorem dt_isInvFactor_of_isDistalOver {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ C : SubSigma Y}
    (h : IsDistalOver ν S A₀ C) : IsInvFactor S C := by
  induction h with
  | base h0 => exact h0
  | compact _ hComp _ => exact hComp.2.1
  | limit _ _ ih => exact isInvFactor_iSup ih

theorem dt_isDistalOver_trans {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ A₁ A₂ : SubSigma Y}
    (h₁ : IsDistalOver ν S A₀ A₁) (h₂ : IsDistalOver ν S A₁ A₂) :
    IsDistalOver ν S A₀ A₂ := by
  induction h₂ with
  | base _ => exact h₁
  | compact _ hComp ih => exact IsDistalOver.compact ih hComp
  | limit hMono _ ih => exact IsDistalOver.limit hMono ih

private theorem ae_empty_or_univ_of_ae_inv {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : Ergodic S ν)
    {s : Set Y} (hs : MeasurableSet s) (hinv : (S ⁻¹' s : Set Y) =ᵐ[ν] s) :
    ν s = 0 ∨ ν s = 1 := by
  let s' : Set Y := ⋂ N : ℕ, ⋃ n : ℕ, (S^[N + n]) ⁻¹' s
  have hs'_meas : MeasurableSet s' :=
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      (S.measurable.iterate (N + n)) hs
  have hs'_inv : (S : Y → Y) ⁻¹' s' = s' := by
    ext y
    simp only [s', Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h N
      obtain ⟨n, hn⟩ := h N
      refine ⟨n + 1, ?_⟩
      have heq : (S : Y → Y)^[N + (n + 1)] y = (S : Y → Y)^[N + n] (S y) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply]
      rwa [heq]
    · intro h N
      obtain ⟨n, hn⟩ := h (N + 1)
      refine ⟨n, ?_⟩
      have heq : (S : Y → Y)^[N + 1 + n] y = (S : Y → Y)^[N + n] (S y) := by
        rw [Nat.add_right_comm, Function.iterate_succ_apply]
      rwa [← heq]
  have hiter : ∀ k : ℕ, (((S : Y → Y)^[k]) ⁻¹' s : Set Y) =ᵐ[ν] s := by
    intro k
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ k ih =>
      have hcomp : (((S : Y → Y)^[k + 1]) ⁻¹' s : Set Y) =
          (S : Y → Y) ⁻¹' (((S : Y → Y)^[k]) ⁻¹' s) := by
        ext y; simp [Function.iterate_succ_apply]
      rw [hcomp]
      have h1 : ((S : Y → Y) ⁻¹' (((S : Y → Y)^[k]) ⁻¹' s) : Set Y) =ᵐ[ν]
          ((S : Y → Y) ⁻¹' s : Set Y) :=
        hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp ih
      exact h1.trans hinv
  have hall : ∀ᵐ y ∂ν, ∀ k : ℕ, (S : Y → Y)^[k] y ∈ s ↔ y ∈ s := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hiter k] with y hy
    exact eq_iff_iff.mp hy
  have hs'_ae : s' =ᵐ[ν] s := by
    filter_upwards [hall] with y hy
    apply propext
    simp only [s', Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h 0
      exact (hy (0 + n)).mp hn
    · intro h N
      exact ⟨0, (hy (N + 0)).mpr h⟩
  rcases hS.ae_empty_or_univ hs'_meas.nullMeasurableSet (EventuallyEq.of_eq hs'_inv) with h0 | h1
  · left
    have : s =ᵐ[ν] (∅ : Set Y) := hs'_ae.symm.trans h0
    rw [measure_congr this, measure_empty]
  · right
    have : s =ᵐ[ν] (Set.univ : Set Y) := hs'_ae.symm.trans h1
    rw [measure_congr this, measure_univ]

theorem ae_eq_const_of_ergodic {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : Ergodic S ν)
    {f : Y → ℝ} (hf : Measurable f) (hinv : (f ∘ S) =ᵐ[ν] f) :
    ∃ c : ℝ, f =ᵐ[ν] fun _ => c := by
  let E : ℝ → Set Y := fun t => { y | f y ≤ t }
  have hE01 : ∀ t : ℝ, ν (E t) = 0 ∨ ν (E t) = 1 := by
    intro t
    refine ae_empty_or_univ_of_ae_inv hS (hf measurableSet_Iic) ?_
    filter_upwards [hinv] with y hy
    change (f (S y) ≤ t) = (f y ≤ t)
    rw [show f (S y) = f y from hy]
  let T : Set ℝ := { t : ℝ | ν (E t) = 1 }
  have hT_ne : T.Nonempty := by
    by_contra hne
    have h0 : ∀ n : ℕ, ν (E (n : ℝ)) = 0 := by
      intro n
      rcases hE01 (n : ℝ) with h | h
      · exact h
      · exfalso; exact hne ⟨(n : ℝ), h⟩
    have huniv : (Set.univ : Set Y) = ⋃ n : ℕ, E (n : ℝ) := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, true_iff, E, Set.mem_setOf_eq]
      exact exists_nat_ge (f y)
    have h1 : ν Set.univ = 0 := by
      rw [huniv]; exact measure_iUnion_null h0
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have hT_bdd : BddBelow T := by
    have hex : ∃ N : ℕ, ν (E (-(N : ℝ))) = 0 := by
      by_contra hall
      push_neg at hall
      have h1 : ∀ n : ℕ, ν (E (-(n : ℝ))) = 1 := fun n =>
        (hE01 _).resolve_left (hall n)
      have hc0 : ∀ n : ℕ, ν (E (-(n : ℝ)))ᶜ = 0 := by
        intro n
        rw [measure_compl (show MeasurableSet (E (-(n : ℝ))) from hf measurableSet_Iic)
          (measure_ne_top ν _), measure_univ, h1 n, tsub_self]
      have huniv : (Set.univ : Set Y) = ⋃ n : ℕ, (E (-(n : ℝ)))ᶜ := by
        ext y
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_compl_iff, E, Set.mem_setOf_eq,
          not_le, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt (-f y)
        exact ⟨n, by linarith⟩
      have hzero : ν Set.univ = 0 := by
        rw [huniv]; exact measure_iUnion_null hc0
      rw [measure_univ] at hzero
      exact one_ne_zero hzero
    obtain ⟨N, hN⟩ := hex
    refine ⟨-(N : ℝ), fun t ht => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hsub : E t ⊆ E (-(N : ℝ)) := fun y hy => le_trans hy (le_of_lt hlt)
    have hle : ν (E t) ≤ ν (E (-(N : ℝ))) := measure_mono hsub
    rw [ht, hN] at hle
    exact not_le_of_gt zero_lt_one hle
  let c : ℝ := sInf T
  have hup : ∀ n : ℕ, ∀ᵐ y ∂ν, f y ≤ c + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htT, htlt⟩ := (csInf_lt_iff hT_bdd hT_ne).mp (lt_add_of_pos_right c hpos)
    have hsub : E t ⊆ E (c + 1 / ((n : ℝ) + 1)) := fun y hy => le_trans hy (le_of_lt htlt)
    have hle : (1 : ℝ≥0∞) ≤ ν (E (c + 1 / ((n : ℝ) + 1))) := by
      rw [← htT]; exact measure_mono hsub
    have heq : ν (E (c + 1 / ((n : ℝ) + 1))) = 1 :=
      le_antisymm (by rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)) hle
    have hc0 : ν (E (c + 1 / ((n : ℝ) + 1)))ᶜ = 0 := by
      rw [measure_compl (show MeasurableSet (E (c + 1 / ((n : ℝ) + 1))) from hf measurableSet_Iic)
        (measure_ne_top ν _), measure_univ, heq, tsub_self]
    exact mem_ae_iff.mpr hc0
  have hlo : ∀ n : ℕ, ∀ᵐ y ∂ν, c - 1 / ((n : ℝ) + 1) < f y := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : c - 1 / ((n : ℝ) + 1) ∉ T := by
      intro hmem
      have := csInf_le hT_bdd hmem
      linarith
    have h0 : ν (E (c - 1 / ((n : ℝ) + 1))) = 0 := (hE01 _).resolve_right hnot
    have hc0 : ν { y | c - 1 / ((n : ℝ) + 1) < f y }ᶜ = 0 := by
      convert h0 using 2
      ext y; simp [E]
    exact mem_ae_iff.mpr hc0
  refine ⟨c, ?_⟩
  filter_upwards [ae_all_iff.mpr hup, ae_all_iff.mpr hlo] with y hyu hyl
  apply le_antisymm
  · by_contra hgt
    push_neg at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have := hyu n
    linarith
  · by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := hyl n
    linarith

/-! ### Section 2: `L^2` norm, conditional expectation, and simple-function helpers -/

theorem eLpNorm_two_sq_eq_integral {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (eLpNorm f 2 ν).toReal ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  let u : Lp ℝ 2 ν := hf.norm.toLp (fun y => ‖f y‖)
  have hu_ae : (u : Y → ℝ) =ᵐ[ν] fun y => ‖f y‖ := hf.norm.coeFn_toLp
  have hnorm : ‖u‖ = (eLpNorm f 2 ν).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu_ae, eLpNorm_norm]
    exact hf.aestronglyMeasurable
  rw [← hnorm, CantorSzemeredi.Proof.ErgodicDecomp.norm_sq_Lp u]
  refine integral_congr_ae ?_
  filter_upwards [hu_ae] with y hy
  rw [hy]

theorem eLpNorm_two_add_le {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f g : Y → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (eLpNorm (f + g) 2 ν).toReal ≤ (eLpNorm f 2 ν).toReal + (eLpNorm g 2 ν).toReal := by
  have hfg : (hf.toLp f + hg.toLp g : Lp ℂ 2 ν) =ᵐ[ν] f + g :=
    (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  have h1 : (eLpNorm (f + g) 2 ν).toReal = ‖hf.toLp f + hg.toLp g‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  have h2 : (eLpNorm f 2 ν).toReal = ‖hf.toLp f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have h3 : (eLpNorm g 2 ν).toReal = ‖hg.toLp g‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  rw [h1, h2, h3]
  exact norm_add_le _ _

theorem eLpNorm_two_sub_triangle {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f g h : Y → ℂ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
    (eLpNorm (f - h) 2 ν).toReal ≤
      (eLpNorm (f - g) 2 ν).toReal + (eLpNorm (g - h) 2 ν).toReal := by
  have heq : f - h = (f - g) + (g - h) := by funext y; simp
  rw [heq]
  exact eLpNorm_two_add_le (hf.sub hg) (hg.sub hh)

theorem eLpNorm_two_neg_toReal {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (eLpNorm (-f) 2 ν).toReal = (eLpNorm f 2 ν).toReal := by
  have hneg : MemLp (-f) 2 ν :=
    hf.mono hf.aestronglyMeasurable.neg (ae_of_all _ fun y => by simp)
  have h1 := eLpNorm_two_sq_eq_integral hneg
  have h2 := eLpNorm_two_sq_eq_integral hf
  have hint : ∫ y, ‖(-f) y‖ ^ 2 ∂ν = ∫ y, ‖f y‖ ^ 2 ∂ν :=
    integral_congr_ae (ae_of_all _ fun y => by simp)
  have hsq : (eLpNorm (-f) 2 ν).toReal ^ 2 = (eLpNorm f 2 ν).toReal ^ 2 := by
    rw [h1, hint, ← h2]
  have hprod : ((eLpNorm (-f) 2 ν).toReal - (eLpNorm f 2 ν).toReal) *
      ((eLpNorm (-f) 2 ν).toReal + (eLpNorm f 2 ν).toReal) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h <;>
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (-f) 2 ν),
      ENNReal.toReal_nonneg (a := eLpNorm f 2 ν)]

theorem eLpNorm_two_const_mul_toReal {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (a : ℂ) {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (eLpNorm (fun y => a * f y) 2 ν).toReal = ‖a‖ * (eLpNorm f 2 ν).toReal := by
  have haf : MemLp (fun y => a * f y) 2 ν := hf.const_mul a
  have h1 := eLpNorm_two_sq_eq_integral haf
  have h2 := eLpNorm_two_sq_eq_integral hf
  have hint : ∫ y, ‖a * f y‖ ^ 2 ∂ν = ‖a‖ ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂ν := by
    have hfun : (fun y => ‖a * f y‖ ^ 2) = fun y => ‖a‖ ^ 2 * ‖f y‖ ^ 2 := by
      funext y; rw [norm_mul, mul_pow]
    rw [hfun, integral_const_mul]
  have hsq : (eLpNorm (fun y => a * f y) 2 ν).toReal ^ 2 = (‖a‖ * (eLpNorm f 2 ν).toReal) ^ 2 := by
    rw [h1, hint, ← h2, mul_pow]
  have hprod : ((eLpNorm (fun y => a * f y) 2 ν).toReal - ‖a‖ * (eLpNorm f 2 ν).toReal) *
      ((eLpNorm (fun y => a * f y) 2 ν).toReal + ‖a‖ * (eLpNorm f 2 ν).toReal) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h <;>
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun y => a * f y) 2 ν),
      mul_nonneg (norm_nonneg a) (ENNReal.toReal_nonneg (a := eLpNorm f 2 ν))]

theorem eLpNorm_two_comp_mp_toReal {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (eLpNorm (f ∘ S) 2 ν).toReal = (eLpNorm f 2 ν).toReal := by
  have hfS : MemLp (f ∘ S) 2 ν := hf.comp_measurePreserving hS
  have h1 := eLpNorm_two_sq_eq_integral hfS
  have h2 := eLpNorm_two_sq_eq_integral hf
  have hint : ∫ y, ‖(f ∘ S) y‖ ^ 2 ∂ν = ∫ y, ‖f y‖ ^ 2 ∂ν := by
    have := hS.setIntegral_preimage_emb S.measurableEmbedding (fun y => ‖f y‖ ^ 2) Set.univ
    simpa [Measure.restrict_univ, Function.comp_apply] using this
  have hsq : (eLpNorm (f ∘ S) 2 ν).toReal ^ 2 = (eLpNorm f 2 ν).toReal ^ 2 := by
    rw [h1, hint, ← h2]
  have hprod : ((eLpNorm (f ∘ S) 2 ν).toReal - (eLpNorm f 2 ν).toReal) *
      ((eLpNorm (f ∘ S) 2 ν).toReal + (eLpNorm f 2 ν).toReal) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h <;>
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (f ∘ S) 2 ν),
      ENNReal.toReal_nonneg (a := eLpNorm f 2 ν)]

private theorem integrable_comp_mp {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {E : Type*} [NormedAddCommGroup E] {f : Y → E} (hf : Integrable f ν) :
    Integrable (fun y => f (S y)) ν :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hS)

theorem integral_indicator_one_real {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {s : Set Y} (hs : MeasurableSet s) :
    ∫ y, s.indicator (fun _ => (1 : ℝ)) y ∂ν = (ν s).toReal := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

theorem tendsto_measure_tail_disjoint_toReal {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : ℕ → Set Y}
    (hdisj : Pairwise (Function.onFun Disjoint F)) (hFm : ∀ n, MeasurableSet (F n)) :
    Tendsto (fun N : ℕ => (ν (⋃ n ≥ N, F n)).toReal) atTop (𝓝 0) := by
  have hT_m : ∀ N : ℕ, MeasurableSet (⋃ n ≥ N, F n) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hFm n
  have heq : (fun N : ℕ => (ν (⋃ n ≥ N, F n)).toReal) =
      fun N => ∫ y, (⋃ n ≥ N, F n).indicator (fun _ => (1 : ℝ)) y ∂ν := by
    funext N; exact (integral_indicator_one_real (hT_m N)).symm
  rw [heq]
  have htend : Tendsto (fun N : ℕ => ∫ y, (⋃ n ≥ N, F n).indicator (fun _ => (1 : ℝ)) y ∂ν)
      atTop (𝓝 (∫ _y : Y, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (measurable_const.indicator (hT_m N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N => ae_of_all _ fun y => by by_cases hy : y ∈ ⋃ n ≥ N, F n <;> simp [hy])
      (ae_of_all _ fun y => ?_)
    by_cases hm : ∃ m, y ∈ F m
    · obtain ⟨m, hm⟩ := hm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      have hnot : y ∉ ⋃ n ≥ N, F n := by
        simp only [Set.mem_iUnion, not_exists]
        intro n hn hyn
        exact Set.disjoint_left.mp (hdisj (by omega : m ≠ n)) hm hyn
      simp [hnot]
    · push_neg at hm
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
      have hnot : y ∉ ⋃ n ≥ N, F n := by
        simp only [Set.mem_iUnion, not_exists]
        intro n _ hyn; exact hm n hyn
      simp [hnot]
  simpa using htend

theorem integrable_mul_of_memLp_two {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f g : Y → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun y => f y * g y) ν := by
  have hf2 : Integrable (fun y => ‖f y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun y => ‖g y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  have hsq : 0 ≤ (‖f y‖ - ‖g y‖) ^ 2 := sq_nonneg _
  dsimp only [Pi.add_apply]
  linarith

theorem ae_norm_le_eLpNorm_top {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f ⊤ ν) :
    ∀ᵐ y ∂ν, ‖f y‖ ≤ (eLpNorm f ⊤ ν).toReal := by
  have htop : eLpNorm f ⊤ ν = eLpNormEssSup f ν := by
    rw [eLpNorm_exponent_top]
    exact hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
  rw [← htop] at hy
  have h1 := ENNReal.toReal_mono (ne_of_lt hf.eLpNorm_lt_top) hy
  simpa [ENNReal.toReal_ofReal (norm_nonneg (f y))] using h1

theorem memLp_conj {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {p : ℝ≥0∞} {f : Y → ℂ} (hf : MemLp f p ν) :
    MemLp (fun y => conj (f y)) p ν := by
  refine hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Complex.norm_conj]

theorem memLp_two_mul_of_top {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {c f : Y → ℂ} (hc : MemLp c ⊤ ν) (hf : MemLp f 2 ν) :
    MemLp (fun y => c y * f y) 2 ν := by
  let C : ℝ := (eLpNorm c ⊤ ν).toReal
  have hbound : ∀ᵐ y ∂ν, ‖c y‖ ≤ C := ae_norm_le_eLpNorm_top hc
  refine (hf.const_mul (C : ℂ)).mono (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hbound] with y hy
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem memLp_top_mul {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f g : Y → ℂ} (hf : MemLp f ⊤ ν) (hg : MemLp g ⊤ ν) :
    MemLp (fun y => f y * g y) ⊤ ν := by
  refine memLp_top_of_bound (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((eLpNorm f ⊤ ν).toReal * (eLpNorm g ⊤ ν).toReal) ?_
  filter_upwards [ae_norm_le_eLpNorm_top hf, ae_norm_le_eLpNorm_top hg] with y hyf hyg
  rw [norm_mul]
  exact mul_le_mul hyf hyg (norm_nonneg _) ENNReal.toReal_nonneg

theorem dt_memLp_two_of_top {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → ℂ} (hf : MemLp f ⊤ ν) :
    MemLp f 2 ν :=
  hf.mono_exponent (by simp)

theorem integrable_of_memLp_two {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → ℂ} (hf : MemLp f 2 ν) :
    Integrable f ν :=
  memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))

theorem integral_condExp_eq {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ mY)
    {f : Y → E} (hf : Integrable f ν) :
    ∫ y, (ν[f | m]) y ∂ν = ∫ y, f y ∂ν := by
  have := setIntegral_condExp hm hf (@MeasurableSet.univ Y m)
  simpa [Measure.restrict_univ] using this

private theorem condExp_clm_comp {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hm : m ≤ mY) (L : E →L[ℝ] F)
    {f : Y → E} (hf : Integrable f ν) :
    (fun y => L ((ν[f | m]) y)) =ᵐ[ν] ν[fun y => L (f y) | m] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hf)
    (fun _ _ _ => (L.integrable_comp integrable_condExp).integrableOn)
    (fun s hs _ => ?_)
    (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
  rw [L.integral_comp_comm integrable_condExp.integrableOn,
    setIntegral_condExp hm hf hs,
    ← L.integral_comp_comm hf.integrableOn]

private theorem condExp_conj {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℂ} (hf : Integrable f ν) :
    (fun y => conj ((ν[f | m]) y)) =ᵐ[ν] ν[fun y => conj (f y) | m] :=
  condExp_clm_comp hm Complex.conjCLE.toContinuousLinearMap hf

private theorem condExp_re {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℂ} (hf : Integrable f ν) :
    (fun y => ((ν[f | m]) y).re) =ᵐ[ν] ν[fun y => (f y).re | m] :=
  condExp_clm_comp hm Complex.reCLM hf

theorem condExp_ofReal {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℝ} (hf : Integrable f ν) :
    (fun y => ((ν[f | m]) y : ℂ)) =ᵐ[ν] ν[fun y => (f y : ℂ) | m] :=
  condExp_clm_comp hm Complex.ofRealCLM hf

theorem condExp_of_measurable_ae {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℂ} (hfm : Measurable[m] f) (hf : Integrable f ν) :
    ν[f | m] =ᵐ[ν] f :=
  (ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => hf.integrableOn) (fun _ _ _ => rfl)
    hfm.stronglyMeasurable.aestronglyMeasurable).symm

private theorem condExp_mono_ae {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {f g : Y → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hfg : f ≤ᵐ[ν] g) :
    ν[f | m] ≤ᵐ[ν] ν[g | m] := by
  have hnn : (0 : Y → ℝ) ≤ᵐ[ν] ν[g - f | m] :=
    condExp_nonneg (by
      filter_upwards [hfg] with y hy
      simp only [Pi.zero_apply, Pi.sub_apply]
      linarith)
  have hsub := condExp_sub hg hf m
  filter_upwards [hnn, hsub] with y hyn hys
  simp only [Pi.zero_apply, Pi.sub_apply] at hyn hys
  linarith

theorem aesm_finset_sum {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} {ι : Type*} (s : Finset ι) {f : ι → Y → ℂ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) ν) :
    AEStronglyMeasurable[m] (fun y => ∑ i ∈ s, f i y) ν := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (aestronglyMeasurable_const (m := m) (μ := ν) (b := (0 : ℂ)))
  | cons a s ha ih =>
    have hfun : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by funext y; exact Finset.sum_cons ha
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem condExp_finset_sum_ae {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) {f : ι → Y → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[∑ i ∈ s, f i | m] =ᵐ[ν] ∑ i ∈ s, ν[f i | m] := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_const (0 : E))
      (fun _ _ _ => (integrable_const (0 : E)).integrableOn) (fun _ _ _ => rfl)
      aestronglyMeasurable_const).symm
  | cons a s ha ih =>
    have hfa : Integrable (f a) ν := hf a (Finset.mem_cons_self a s)
    have hfs : Integrable (∑ i ∈ s, f i) ν :=
      integrable_finset_sum' s fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hih : ν[∑ i ∈ s, f i | m] =ᵐ[ν] ∑ i ∈ s, ν[f i | m] :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons]
    have hadd := condExp_add hfa hfs m
    filter_upwards [hadd, hih] with y hy1 hy2
    simp only [Pi.add_apply] at hy1 ⊢
    rw [hy1, hy2]

private theorem setIntegral_indicator_mul_condExp {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {s t : Set Y} (hs : MeasurableSet[m] s) (ht : MeasurableSet[m] t)
    (a : ℂ) {f : Y → ℂ} (hf : Integrable f ν) :
    ∫ y in t, s.indicator (fun _ => a) y * (ν[f | m]) y ∂ν =
      ∫ y in t, s.indicator (fun _ => a) y * f y ∂ν := by
  have h1 : (fun y => s.indicator (fun _ => a) y * (ν[f | m]) y) =
      s.indicator (fun y => a * (ν[f | m]) y) := by
    funext y; by_cases hy : y ∈ s <;> simp [hy]
  have h2 : (fun y => s.indicator (fun _ => a) y * f y) =
      s.indicator (fun y => a * f y) := by
    funext y; by_cases hy : y ∈ s <;> simp [hy]
  rw [h1, h2, setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs),
    integral_const_mul, integral_const_mul, setIntegral_condExp hm hf (ht.inter hs)]

private theorem setIntegral_bdd_real_mul_condExp {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {t : Set Y} (ht : MeasurableSet[m] t) {u : Y → ℝ} (hu : Measurable[m] u)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, |u y| ≤ C) {f : Y → ℂ} (hf : Integrable f ν) :
    ∫ y in t, (u y : ℂ) * (ν[f | m]) y ∂ν = ∫ y in t, (u y : ℂ) * f y ∂ν := by
  let un : ℕ → Y → ℝ := fun n y => ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hun_meas : ∀ n, Measurable[m] (un n) := fun n =>
    ((measurable_from_top : Measurable (fun k : ℤ => (k : ℝ))).comp
      (Int.measurable_floor.comp (measurable_const.mul hu))).div_const _
  have hun_diff : ∀ n y, |un n y - u y| ≤ (1 / 2 : ℝ) ^ n := by
    intro n y
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * u y := Int.floor_le _
    have hlt : (2 : ℝ) ^ n * u y < ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hsub1 : un n y - u y ≤ 0 := by
      dsimp only [un]
      rw [div_sub' (ne_of_gt h2)]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h2)
    have hsub2 : -((1 / 2 : ℝ) ^ n) ≤ un n y - u y := by
      dsimp only [un]
      rw [one_div, inv_pow, div_sub' (ne_of_gt h2)]
      have : -1 ≤ ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) - (2 : ℝ) ^ n * u y := by linarith
      calc -((2 : ℝ) ^ n)⁻¹ = (-1) / (2 : ℝ) ^ n := by ring
        _ ≤ (((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) - (2 : ℝ) ^ n * u y) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right this (le_of_lt h2)
    rw [abs_le]
    exact ⟨hsub2, le_trans hsub1 (by positivity)⟩
  have hun_bound : ∀ n y, |un n y| ≤ C + 1 := by
    intro n y
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 := hun_diff n y
    have h3 := hC y
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  have heq_n : ∀ n : ℕ,
      ∫ y in t, (un n y : ℂ) * (ν[f | m]) y ∂ν = ∫ y in t, (un n y : ℂ) * f y ∂ν := by
    intro n
    let K : ℕ := Nat.ceil ((2 : ℝ) ^ n * C) + 1
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    let S : ℤ → Set Y := fun k => { y | ⌊(2 : ℝ) ^ n * u y⌋ = k }
    have hS_meas : ∀ k, MeasurableSet[m] (S k) := fun k =>
      (Int.measurable_floor.comp (measurable_const.mul hu)) (MeasurableSet.singleton k)
    have hfun : ∀ y, (un n y : ℂ) =
        ∑ k ∈ I, (S k).indicator (fun _ => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) y := by
      intro y
      have hmem : ⌊(2 : ℝ) ^ n * u y⌋ ∈ I := by
        simp only [I, Finset.mem_Icc]
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have huy : |u y| ≤ C := hC y
        rw [abs_le] at huy
        have hceil : (2 : ℝ) ^ n * C ≤ (Nat.ceil ((2 : ℝ) ^ n * C) : ℝ) := Nat.le_ceil _
        have hK : ((K : ℤ) : ℝ) = (Nat.ceil ((2 : ℝ) ^ n * C) : ℝ) + 1 := by
          dsimp only [K]; push_cast; rfl
        constructor
        · have h1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * u y - 1 := by
            rw [Int.cast_neg, hK]; nlinarith
          have h2' : ((-(K : ℤ) : ℤ) : ℝ) < ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) :=
            lt_of_le_of_lt h1 (Int.sub_one_lt_floor _)
          exact le_of_lt (Int.cast_lt.mp h2')
        · have h1 : ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by
            calc ((⌊(2 : ℝ) ^ n * u y⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * u y := Int.floor_le _
              _ ≤ (2 : ℝ) ^ n * C := by nlinarith
              _ ≤ ((K : ℤ) : ℝ) := by rw [hK]; linarith
          exact Int.cast_le.mp h1
      rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * u y⌋]
      · simp [S, un]
      · intro k _ hk
        simp [S, Ne.symm hk]
      · intro hnot; exact (hnot hmem).elim
    have hL : (fun y => (un n y : ℂ) * (ν[f | m]) y) =
        fun y => ∑ k ∈ I, (S k).indicator (fun _ => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) y *
          (ν[f | m]) y := by
      funext y; rw [hfun y, Finset.sum_mul]
    have hR : (fun y => (un n y : ℂ) * f y) =
        fun y => ∑ k ∈ I, (S k).indicator (fun _ => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) y *
          f y := by
      funext y; rw [hfun y, Finset.sum_mul]
    rw [hL, hR, integral_finset_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact setIntegral_indicator_mul_condExp hm (hS_meas k) ht _ hf
    · intro k _
      have : (fun y => (S k).indicator (fun _ => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) y * f y) =
          (S k).indicator (fun y => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * f y) := by
        funext y; by_cases hy : y ∈ S k <;> simp [hy]
      rw [this]
      exact (hf.const_mul _).integrableOn.indicator (hm _ (hS_meas k))
    · intro k _
      have : (fun y => (S k).indicator (fun _ => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) y *
          (ν[f | m]) y) =
          (S k).indicator (fun y => (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * (ν[f | m]) y) := by
        funext y; by_cases hy : y ∈ S k <;> simp [hy]
      rw [this]
      exact (integrable_condExp.const_mul _).integrableOn.indicator (hm _ (hS_meas k))
  have htend_u : ∀ y, Tendsto (fun n => (un n y : ℂ)) atTop (𝓝 (u y : ℂ)) := by
    intro y
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |un n y - u y| ≤ (1 / 2 : ℝ) ^ n := hun_diff n y
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN
  have htend_L : Tendsto (fun n => ∫ y in t, (un n y : ℂ) * (ν[f | m]) y ∂ν)
      atTop (𝓝 (∫ y in t, (u y : ℂ) * (ν[f | m]) y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (C + 1) * ‖(ν[f | m]) y‖) ?_ ?_ ?_ ?_
    · intro n
      exact (((Complex.continuous_ofReal.measurable.comp ((hun_meas n).mono hm le_rfl)).aestronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).restrict)
    · exact integrable_condExp.norm.const_mul (C + 1) |>.integrableOn
    · intro n
      refine ae_of_all _ fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hun_bound n y) (norm_nonneg _)
    · exact ae_of_all _ fun y => (htend_u y).mul tendsto_const_nhds
  have htend_R : Tendsto (fun n => ∫ y in t, (un n y : ℂ) * f y ∂ν)
      atTop (𝓝 (∫ y in t, (u y : ℂ) * f y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (C + 1) * ‖f y‖) ?_ ?_ ?_ ?_
    · intro n
      exact (((Complex.continuous_ofReal.measurable.comp ((hun_meas n).mono hm le_rfl)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).restrict)
    · exact hf.norm.const_mul (C + 1) |>.integrableOn
    · intro n
      refine ae_of_all _ fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hun_bound n y) (norm_nonneg _)
    · exact ae_of_all _ fun y => (htend_u y).mul tendsto_const_nhds
  have htend_R' : Tendsto (fun n => ∫ y in t, (un n y : ℂ) * (ν[f | m]) y ∂ν)
      atTop (𝓝 (∫ y in t, (u y : ℂ) * f y ∂ν)) := by
    simpa only [heq_n] using htend_R
  exact tendsto_nhds_unique htend_L htend_R'

theorem condExp_mul_bdd_measurable_left {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {c f : Y → ℂ} (hc : Measurable[m] c) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖c y‖ ≤ C)
    (hf : Integrable f ν) :
    ν[fun y => c y * f y | m] =ᵐ[ν] fun y => c y * (ν[f | m]) y := by
  have hcf : Integrable (fun y => c y * f y) ν := by
    refine (hf.norm.const_mul C).mono' ((hc.mono hm le_rfl).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  have hce_int : Integrable (ν[f | m]) ν := integrable_condExp
  have hcg : Integrable (fun y => c y * (ν[f | m]) y) ν := by
    refine (hce_int.norm.const_mul C).mono' ((hc.mono hm le_rfl).aestronglyMeasurable.mul
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hcf
    (fun _ _ _ => hcg.integrableOn) (fun t ht _ => ?_)
    (hc.stronglyMeasurable.mul stronglyMeasurable_condExp).aestronglyMeasurable).symm
  have hre : Measurable[m] (fun y => (c y).re) := Complex.continuous_re.measurable.comp hc
  have him : Measurable[m] (fun y => (c y).im) := Complex.continuous_im.measurable.comp hc
  have hre_le : ∀ y, |(c y).re| ≤ C := fun y => le_trans (Complex.abs_re_le_norm _) (hC y)
  have him_le : ∀ y, |(c y).im| ≤ C := fun y => le_trans (Complex.abs_im_le_norm _) (hC y)
  have h1 := setIntegral_bdd_real_mul_condExp hm ht hre hC0 hre_le hf
  have h2 := setIntegral_bdd_real_mul_condExp hm ht him hC0 him_le hf
  have hdecomp_L : (fun y => c y * (ν[f | m]) y) =
      fun y => ((c y).re : ℂ) * (ν[f | m]) y + Complex.I * (((c y).im : ℂ) * (ν[f | m]) y) := by
    funext y
    conv_lhs => rw [← Complex.re_add_im (c y)]
    ring
  have hdecomp_R : (fun y => c y * f y) =
      fun y => ((c y).re : ℂ) * f y + Complex.I * (((c y).im : ℂ) * f y) := by
    funext y
    conv_lhs => rw [← Complex.re_add_im (c y)]
    ring
  have hint_re_L : IntegrableOn (fun y => ((c y).re : ℂ) * (ν[f | m]) y) t ν := by
    refine (hce_int.norm.const_mul C).integrableOn.mono'
      (((Complex.continuous_ofReal.measurable.comp (hre.mono hm le_rfl)).aestronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).restrict) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hre_le y) (norm_nonneg _)
  have hint_im_L : IntegrableOn (fun y => ((c y).im : ℂ) * (ν[f | m]) y) t ν := by
    refine (hce_int.norm.const_mul C).integrableOn.mono'
      (((Complex.continuous_ofReal.measurable.comp (him.mono hm le_rfl)).aestronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).restrict) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (him_le y) (norm_nonneg _)
  have hint_re_R : IntegrableOn (fun y => ((c y).re : ℂ) * f y) t ν := by
    refine (hf.norm.const_mul C).integrableOn.mono'
      (((Complex.continuous_ofReal.measurable.comp (hre.mono hm le_rfl)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).restrict) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hre_le y) (norm_nonneg _)
  have hint_im_R : IntegrableOn (fun y => ((c y).im : ℂ) * f y) t ν := by
    refine (hf.norm.const_mul C).integrableOn.mono'
      (((Complex.continuous_ofReal.measurable.comp (him.mono hm le_rfl)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).restrict) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (him_le y) (norm_nonneg _)
  rw [hdecomp_L, hdecomp_R, integral_add hint_re_L (hint_im_L.const_mul Complex.I),
    integral_add hint_re_R (hint_im_R.const_mul Complex.I),
    integral_const_mul, integral_const_mul, h1, h2]

private theorem condExp_mul_measurable_left {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {c f : Y → ℂ} (hc : Measurable[m] c)
    (hcf : Integrable (fun y => c y * f y) ν) (hf : Integrable f ν) :
    ν[fun y => c y * f y | m] =ᵐ[ν] fun y => c y * (ν[f | m]) y := by
  let E : ℕ → Set Y := fun N => { y | ‖c y‖ ≤ (N : ℝ) }
  have hE_meas : ∀ N, MeasurableSet[m] (E N) := fun N =>
    (continuous_norm.measurable.comp hc) measurableSet_Iic
  have hN : ∀ N : ℕ, ∀ᵐ y ∂ν, y ∈ E N →
      (ν[fun z => c z * f z | m]) y = c y * (ν[f | m]) y := by
    intro N
    have h1 := condExp_mul_bdd_measurable_left hm
      ((measurable_const : Measurable[m] (fun _ : Y => (1 : ℂ))).indicator (hE_meas N))
      zero_le_one (fun y => by by_cases hy : y ∈ E N <;> simp [hy]) hcf
    have h2 := condExp_mul_bdd_measurable_left hm (hc.indicator (hE_meas N))
      (Nat.cast_nonneg N) (fun y => by
        by_cases hy : y ∈ E N
        · rw [Set.indicator_of_mem hy]; exact hy
        · simp [hy]) hf
    have heq : (fun y => (E N).indicator (fun _ => (1 : ℂ)) y * (c y * f y)) =
        fun y => (E N).indicator c y * f y := by
      funext y; by_cases hy : y ∈ E N <;> simp [hy]
    rw [heq] at h1
    filter_upwards [h1, h2] with y hy1 hy2 hyE
    have := hy1.symm.trans hy2
    simpa [hyE] using this
  filter_upwards [ae_all_iff.mpr hN] with y hy
  obtain ⟨N, hNy⟩ := exists_nat_ge ‖c y‖
  exact hy N hNy

private theorem condExp_mul_measurable_left_real {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {c f : Y → ℝ} (hc : Measurable[m] c)
    (hcf : Integrable (fun y => c y * f y) ν) (hf : Integrable f ν) :
    ν[fun y => c y * f y | m] =ᵐ[ν] fun y => c y * (ν[f | m]) y := by
  have h1 := condExp_mul_measurable_left hm (Complex.continuous_ofReal.measurable.comp hc)
    (by simpa [Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hcf)
    (Complex.ofRealCLM.integrable_comp hf)
  have h2 := condExp_ofReal hm hcf
  have h3 := condExp_ofReal hm hf
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have h4 : ((ν[fun z => c z * f z | m]) y : ℂ) = (c y : ℂ) * ((ν[f | m]) y : ℂ) := by
    calc ((ν[fun z => c z * f z | m]) y : ℂ)
        = (ν[fun z => ((c z * f z : ℝ) : ℂ) | m]) y := hy2
      _ = (ν[fun z => (c z : ℂ) * (f z : ℂ) | m]) y := by simp only [Complex.ofReal_mul]
      _ = (c y : ℂ) * (ν[fun z => (f z : ℂ) | m]) y := hy1
      _ = (c y : ℂ) * ((ν[f | m]) y : ℂ) := by rw [← hy3]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h4)

theorem dt_condExp_comp_invFactor {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A : SubSigma Y} (hA : IsInvFactor S A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Y → E} (hf : Integrable f ν) :
    ν[fun y => f (S y) | A.ms] =ᵐ[ν] fun y => (ν[f | A.ms]) (S y) := by
  have hS_A : @Measurable Y Y A.ms A.ms S := isInvFactor_measurable hA
  have hS_symm_A : @Measurable Y Y A.ms A.ms S.symm := isInvFactor_measurable_symm hA
  have hfS : Integrable (fun y => f (S y)) ν := integrable_comp_mp hS hf
  have hce_int : Integrable (ν[f | A.ms]) ν := integrable_condExp
  have hgS : Integrable (fun y => (ν[f | A.ms]) (S y)) ν := integrable_comp_mp hS hce_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq A.le hfS
    (fun _ _ _ => hgS.integrableOn) (fun t ht _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable hS_A).aestronglyMeasurable).symm
  have ht_eq : t = S ⁻¹' (S.symm ⁻¹' t) := by ext y; simp
  rw [ht_eq, hS.setIntegral_preimage_emb S.measurableEmbedding (ν[f | A.ms]) (S.symm ⁻¹' t),
    hS.setIntegral_preimage_emb S.measurableEmbedding f (S.symm ⁻¹' t),
    setIntegral_condExp A.le hf (hS_symm_A ht)]

private theorem condExp_cauchy_schwarz {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f g : Y → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∀ᵐ y ∂ν, ‖(ν[fun z => f z * conj (g z) | m]) y‖ ^ 2 ≤
      (ν[fun z => ‖f z‖ ^ 2 | m]) y * (ν[fun z => ‖g z‖ ^ 2 | m]) y := by
  let c : Y → ℂ := ν[fun z => f z * conj (g z) | m]
  let a : Y → ℝ := ν[fun z => ‖f z‖ ^ 2 | m]
  let d : Y → ℝ := ν[fun z => ‖g z‖ ^ 2 | m]
  have hc_meas : Measurable[m] c := stronglyMeasurable_condExp.measurable
  let α : Y → ℂ := fun y => if c y = 0 then 0 else conj (c y) / (‖c y‖ : ℂ)
  have hα_meas : Measurable[m] α :=
    Measurable.ite (hc_meas (MeasurableSet.singleton 0)) measurable_const
      ((Complex.continuous_conj.measurable.comp hc_meas).div
        (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hc_meas)))
  have hα_le : ∀ y, ‖α y‖ ≤ 1 := by
    intro y
    dsimp only [α]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hα_mul : ∀ y, (α y * c y).re = ‖c y‖ := by
    intro y
    dsimp only [α]
    split_ifs with h0
    · simp [h0]
    · have hne : (‖c y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have heq : conj (c y) / (‖c y‖ : ℂ) * c y = ((‖c y‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm, mul_conj_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ hne]
      rw [heq, Complex.ofReal_re]
  have hf2 : Integrable (fun z => ‖f z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun z => ‖g z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfg : Integrable (fun z => f z * conj (g z)) ν :=
    integrable_mul_of_memLp_two hf (memLp_conj hg)
  have ha0 : 0 ≤ᵐ[ν] a := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  have hd0 : 0 ≤ᵐ[ν] d := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  have hαfg_int : Integrable (fun z => α z * (f z * conj (g z))) ν := by
    refine hfg.norm.mono' ((hα_meas.mono hm le_rfl).aestronglyMeasurable.mul
      hfg.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hα_le z)
  have hαg2_int : Integrable (fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2) ν := by
    refine hg2.mono' (((continuous_norm.measurable.comp (hα_meas.mono hm le_rfl)).pow_const 2).aestronglyMeasurable.mul
      hg2.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hα_le z, norm_nonneg (α z)])
  have hmid : ν[fun z => (α z * (f z * conj (g z))).re | m] =ᵐ[ν] fun y => ‖c y‖ := by
    have h1 := (condExp_re hm hαfg_int).symm
    have h2 := condExp_mul_bdd_measurable_left hm hα_meas zero_le_one hα_le hfg
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2, hα_mul y]
  have hlast : ν[fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2 | m] =ᵐ[ν] fun y => ‖α y‖ ^ 2 * d y :=
    condExp_mul_measurable_left_real hm ((continuous_norm.measurable.comp hα_meas).pow_const 2)
      hαg2_int hg2
  have hq : ∀ t : ℚ, ∀ᵐ y ∂ν, 0 ≤ a y - 2 * (t : ℝ) * ‖c y‖ + (t : ℝ) ^ 2 * d y := by
    intro t
    have hexp : ∀ z, ‖f z - (t : ℂ) * conj (α z) * g z‖ ^ 2 =
        ‖f z‖ ^ 2 - 2 * (t : ℝ) * (α z * (f z * conj (g z))).re +
          (t : ℝ) ^ 2 * (‖α z‖ ^ 2 * ‖g z‖ ^ 2) := by
      intro z
      have hsub : ((‖f z - (t : ℂ) * conj (α z) * g z‖ ^ 2 : ℝ) : ℂ) =
          (f z - (t : ℂ) * conj (α z) * g z) * conj (f z - (t : ℂ) * conj (α z) * g z) :=
        (mul_conj_eq_norm_sq _).symm
      have hre_eq := congrArg Complex.re hsub
      simp only [Complex.ofReal_re, map_sub, map_mul, Complex.conj_conj] at hre_eq
      have htconj : conj (t : ℂ) = (t : ℂ) := by
        rw [show (t : ℂ) = ((t : ℝ) : ℂ) by simp, Complex.conj_ofReal]
      rw [htconj] at hre_eq
      have hring : (f z - (t : ℂ) * conj (α z) * g z) *
          (conj (f z) - (t : ℂ) * α z * conj (g z)) =
          f z * conj (f z) - (t : ℂ) * (α z * (f z * conj (g z))) -
          (t : ℂ) * conj (α z * (f z * conj (g z))) +
          ((t : ℝ) ^ 2 * (‖α z‖ ^ 2 * ‖g z‖ ^ 2) : ℝ) := by
        have h1 : conj (α z * (f z * conj (g z))) = conj (α z) * (conj (f z) * g z) := by
          simp [map_mul]
        have h2 : ((t : ℂ) * conj (α z) * g z) * ((t : ℂ) * α z * conj (g z)) =
            ((t : ℝ) ^ 2 * (‖α z‖ ^ 2 * ‖g z‖ ^ 2) : ℝ) := by
          have : ((t : ℂ) * conj (α z) * g z) * ((t : ℂ) * α z * conj (g z)) =
              ((t : ℝ) : ℂ) ^ 2 * (α z * conj (α z)) * (g z * conj (g z)) := by
            simp only [Complex.ofReal_ratCast]; ring
          rw [this, mul_conj_eq_norm_sq (α z), mul_conj_eq_norm_sq (g z)]
          push_cast; ring
        rw [h1, ← h2]; ring
      rw [hring, mul_conj_eq_norm_sq (f z)] at hre_eq
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre_eq
      have htr1 : ((t : ℂ) * (α z * (f z * conj (g z)))).re =
          (t : ℝ) * (α z * (f z * conj (g z))).re := by
        rw [show (t : ℂ) = ((t : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
      have htr2 : ((t : ℂ) * conj (α z * (f z * conj (g z)))).re =
          (t : ℝ) * (α z * (f z * conj (g z))).re := by
        rw [show (t : ℂ) = ((t : ℝ) : ℂ) by simp, Complex.re_ofReal_mul, Complex.conj_re]
      rw [htr1, htr2] at hre_eq
      linarith
    have hnn : 0 ≤ᵐ[ν] ν[fun z => ‖f z - (t : ℂ) * conj (α z) * g z‖ ^ 2 | m] :=
      condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    have hre_int : Integrable (fun z => (α z * (f z * conj (g z))).re) ν :=
      Complex.reCLM.integrable_comp hαfg_int
    have hlin : ν[fun z => ‖f z - (t : ℂ) * conj (α z) * g z‖ ^ 2 | m] =ᵐ[ν]
        fun y => a y - 2 * (t : ℝ) * (ν[fun z => (α z * (f z * conj (g z))).re | m]) y +
          (t : ℝ) ^ 2 * (ν[fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2 | m]) y := by
      have hfun : (fun z => ‖f z - (t : ℂ) * conj (α z) * g z‖ ^ 2) =
          ((fun z => ‖f z‖ ^ 2) - (2 * (t : ℝ)) • (fun z => (α z * (f z * conj (g z))).re)) +
            ((t : ℝ) ^ 2) • (fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2) := by
        funext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; exact hexp z
      rw [hfun]
      have hadd := condExp_add (hf2.sub (hre_int.smul (2 * (t : ℝ))))
        (hαg2_int.smul ((t : ℝ) ^ 2)) m
      have hsub := condExp_sub hf2 (hre_int.smul (2 * (t : ℝ))) m
      have hsm1 : ν[(2 * (t : ℝ)) • (fun z => (α z * (f z * conj (g z))).re) | m] =ᵐ[ν]
          (2 * (t : ℝ)) • ν[fun z => (α z * (f z * conj (g z))).re | m] :=
        condExp_smul (2 * (t : ℝ)) (fun z => (α z * (f z * conj (g z))).re) m
      have hsm2 : ν[((t : ℝ) ^ 2) • (fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2) | m] =ᵐ[ν]
          ((t : ℝ) ^ 2) • ν[fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2 | m] :=
        condExp_smul ((t : ℝ) ^ 2) (fun z => ‖α z‖ ^ 2 * ‖g z‖ ^ 2) m
      filter_upwards [hadd, hsub, hsm1, hsm2] with y hy1 hy2 hy3 hy4
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy1 hy2 hy3 hy4 ⊢
      rw [hy1, hy2, hy3, hy4]
    filter_upwards [hnn, hlin, hmid, hlast, hd0] with y hyn hyl hym hyla hyd
    simp only [Pi.zero_apply] at hyn hyd
    have h1 : 0 ≤ a y - 2 * (t : ℝ) * ‖c y‖ + (t : ℝ) ^ 2 * (‖α y‖ ^ 2 * d y) := by
      rw [hyl, hym, hyla] at hyn; exact hyn
    have h2 : ‖α y‖ ^ 2 * d y ≤ d y :=
      mul_le_of_le_one_left hyd (by nlinarith [hα_le y, norm_nonneg (α y)])
    nlinarith [sq_nonneg (t : ℝ)]
  filter_upwards [ha0, hd0, ae_all_iff.mpr hq] with y hya hyd hyq
  simp only [Pi.zero_apply] at hya hyd
  have hreal : ∀ t : ℝ, 0 ≤ a y - 2 * t * ‖c y‖ + t ^ 2 * d y := by
    intro t
    by_contra hlt
    push_neg at hlt
    have hcont : Continuous (fun s : ℝ => a y - 2 * s * ‖c y‖ + s ^ 2 * d y) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont t (-(a y - 2 * t * ‖c y‖ + t ^ 2 * d y)) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hdist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hq_lt := hδ (q : ℝ) hdist
    rw [Real.dist_eq, abs_lt] at hq_lt
    linarith [hyq q]
  rcases eq_or_lt_of_le hyd with hd_eq | hd_pos
  · have hc0 : ‖c y‖ = 0 := by
      by_contra hne
      have hcpos : 0 < ‖c y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have := hreal ((a y + 1) / (2 * ‖c y‖))
      rw [← hd_eq] at this
      have hcancel : 2 * ((a y + 1) / (2 * ‖c y‖)) * ‖c y‖ = a y + 1 := by field_simp
      linarith
    change ‖c y‖ ^ 2 ≤ a y * d y
    rw [hc0, ← hd_eq]; norm_num
  · have := hreal (‖c y‖ / d y)
    have h1 : 2 * (‖c y‖ / d y) * ‖c y‖ = 2 * (‖c y‖ ^ 2 / d y) := by ring
    have h2 : (‖c y‖ / d y) ^ 2 * d y = ‖c y‖ ^ 2 / d y := by field_simp
    rw [h1, h2] at this
    have h3 : ‖c y‖ ^ 2 / d y ≤ a y := by linarith
    exact (div_le_iff₀ hd_pos).mp h3

/-- `L^2` approximation of any `m`-measurable function by finite linear combinations of
`m`-measurable indicator functions. -/
theorem exists_simple_approx_L2 {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℂ} (hf_meas : AEStronglyMeasurable[m] f ν) (hf2 : MemLp f 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (E : Fin k → Set Y),
      (∀ i, MeasurableSet[m] (E i)) ∧
      (eLpNorm (f - fun y => ∑ i : Fin k, a i * (E i).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal < ε := by
  let f₀ : Y → ℂ := hf_meas.mk f
  have hf₀_sm : StronglyMeasurable[m] f₀ := hf_meas.stronglyMeasurable_mk
  have hf₀_m : Measurable[m] f₀ := hf₀_sm.measurable
  have hf₀_ae : f =ᵐ[ν] f₀ := hf_meas.ae_eq_mk
  have hf₀2 : MemLp f₀ 2 ν := hf2.ae_eq hf₀_ae
  -- Step 1: truncate `f₀` to bounded `f_R` within `ε / 2` in `L^2`.
  let fR : ℕ → Y → ℂ := fun R y => if ‖f₀ y‖ ≤ (R : ℝ) then f₀ y else 0
  have hfR_m : ∀ R, Measurable[m] (fR R) := fun R =>
    Measurable.ite ((continuous_norm.measurable.comp hf₀_m) measurableSet_Iic) hf₀_m measurable_const
  have hfR_bdd : ∀ R y, ‖fR R y‖ ≤ (R : ℝ) := by
    intro R y; dsimp only [fR]; split_ifs with h; exact h; simp
  have hfR2 : ∀ R, MemLp (fR R) 2 ν := fun R =>
    dt_memLp_two_of_top (memLp_top_of_bound ((hfR_m R).mono hm le_rfl).aestronglyMeasurable (R : ℝ)
      (ae_of_all _ (hfR_bdd R)))
  have htend_R : Tendsto (fun R : ℕ => ∫ y, ‖f₀ y - fR R y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y : Y, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f₀ y‖ ^ 2) ?_ ?_ ?_ ?_
    · intro R
      exact ((continuous_norm.measurable.comp
        ((hf₀_m.mono hm le_rfl).sub ((hfR_m R).mono hm le_rfl))).pow_const 2).aestronglyMeasurable
    · exact (memLp_two_iff_integrable_sq_norm hf₀2.aestronglyMeasurable).mp hf₀2
    · intro R
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [fR]; split_ifs <;> simp
    · refine ae_of_all _ fun y => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖f₀ y‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with R hR
      dsimp only [fR]
      rw [if_pos (le_trans hN (Nat.cast_le.mpr hR)), sub_self, norm_zero, zero_pow two_ne_zero]
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend_R) ((ε / 2) ^ 2) hε2
  have hR_int : ∫ y, ‖f₀ y - fR R y‖ ^ 2 ∂ν < (ε / 2) ^ 2 := by
    have := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
    exact this
  have hR_L2 : (eLpNorm (f₀ - fR R) 2 ν).toReal < ε / 2 := by
    have hsq : (eLpNorm (f₀ - fR R) 2 ν).toReal ^ 2 < (ε / 2) ^ 2 := by
      rw [eLpNorm_two_sq_eq_integral (hf₀2.sub (hfR2 R))]; exact hR_int
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f₀ - fR R) 2 ν)]
  -- Step 2: dyadic rounding of `fR R` within `ε / 2` uniformly.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let K : ℕ := Nat.ceil ((2 : ℝ) ^ n * (R : ℝ)) + 1
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let Sre : ℤ → Set Y := fun k => { y | ⌊(2 : ℝ) ^ n * (fR R y).re⌋ = k }
  let Sim : ℤ → Set Y := fun k => { y | ⌊(2 : ℝ) ^ n * (fR R y).im⌋ = k }
  have hSre_m : ∀ k, MeasurableSet[m] (Sre k) := fun k =>
    (Int.measurable_floor.comp (measurable_const.mul
      (Complex.continuous_re.measurable.comp (hfR_m R)))) (MeasurableSet.singleton k)
  have hSim_m : ∀ k, MeasurableSet[m] (Sim k) := fun k =>
    (Int.measurable_floor.comp (measurable_const.mul
      (Complex.continuous_im.measurable.comp (hfR_m R)))) (MeasurableSet.singleton k)
  let g_re : Y → ℝ := fun y => ((⌊(2 : ℝ) ^ n * (fR R y).re⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n
  let g_im : Y → ℝ := fun y => ((⌊(2 : ℝ) ^ n * (fR R y).im⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n
  let g : Y → ℂ := fun y => (g_re y : ℂ) + Complex.I * (g_im y : ℂ)
  have hmem_I : ∀ x : ℝ, |x| ≤ (R : ℝ) → ⌊(2 : ℝ) ^ n * x⌋ ∈ I := by
    intro x hx
    simp only [I, Finset.mem_Icc]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_le] at hx
    have hceil : (2 : ℝ) ^ n * (R : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ n * (R : ℝ)) : ℝ) := Nat.le_ceil _
    have hK : ((K : ℤ) : ℝ) = (Nat.ceil ((2 : ℝ) ^ n * (R : ℝ)) : ℝ) + 1 := by
      dsimp only [K]; push_cast; rfl
    constructor
    · have h1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x - 1 := by
        rw [Int.cast_neg, hK]; nlinarith
      exact le_of_lt (Int.cast_lt.mp (lt_of_le_of_lt h1 (Int.sub_one_lt_floor _)))
    · have h1 : ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by
        calc ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
          _ ≤ (2 : ℝ) ^ n * (R : ℝ) := by nlinarith
          _ ≤ ((K : ℤ) : ℝ) := by rw [hK]; linarith
      exact Int.cast_le.mp h1
  have hgre_sum : ∀ y, (g_re y : ℂ) =
      ∑ k ∈ I, (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * (Sre k).indicator (fun _ => (1 : ℂ)) y := by
    intro y
    rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * (fR R y).re⌋]
    · simp [Sre, g_re]
    · intro k _ hk; simp [Sre, Ne.symm hk]
    · intro hnot
      exact (hnot (hmem_I _ (le_trans (Complex.abs_re_le_norm _) (hfR_bdd R y)))).elim
  have hgim_sum : ∀ y, Complex.I * (g_im y : ℂ) =
      ∑ k ∈ I, (Complex.I * (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) *
        (Sim k).indicator (fun _ => (1 : ℂ)) y := by
    intro y
    rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * (fR R y).im⌋]
    · simp [Sim, g_im]
    · intro k _ hk; simp [Sim, Ne.symm hk]
    · intro hnot
      exact (hnot (hmem_I _ (le_trans (Complex.abs_im_le_norm _) (hfR_bdd R y)))).elim
  let eI : Fin I.card ≃ { x // x ∈ I } := (I.equivFin).symm
  let k_tot : ℕ := I.card + I.card
  let a : Fin k_tot → ℂ := fun i =>
    if hi : i.1 < I.card then
      ((((eI ⟨i.1, hi⟩).1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)
    else
      Complex.I * ((((eI ⟨i.1 - I.card, by omega⟩).1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)
  let E : Fin k_tot → Set Y := fun i =>
    if hi : i.1 < I.card then Sre (eI ⟨i.1, hi⟩).1
    else Sim (eI ⟨i.1 - I.card, by omega⟩).1
  have hE_meas : ∀ i, MeasurableSet[m] (E i) := by
    intro i; dsimp only [E]; split_ifs; exact hSre_m _; exact hSim_m _
  have hg_eq : g = fun y => ∑ i : Fin k_tot, a i * (E i).indicator (fun _ => (1 : ℂ)) y := by
    funext y
    dsimp only [g]
    rw [hgre_sum y, hgim_sum y, Fin.sum_univ_add]
    congr 1
    · rw [← Finset.sum_attach I]
      refine (Equiv.sum_comp eI (fun x : { z // z ∈ I } =>
        (((x.1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * (Sre x.1).indicator (fun _ => (1 : ℂ)) y)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [a, E, j.2]
    · rw [← Finset.sum_attach I]
      refine (Equiv.sum_comp eI (fun x : { z // z ∈ I } =>
        (Complex.I * (((x.1 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ)) *
          (Sim x.1).indicator (fun _ => (1 : ℂ)) y)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : ¬ (I.card + j.1 < I.card) := by omega
      simp [a, E, hlt]
  have hdiff_bound : ∀ y, ‖fR R y - g y‖ ≤ ε / 2 := by
    intro y
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hstep : ∀ x : ℝ, |x - ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n := by
      intro x
      have hle : ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
      have hlt : (2 : ℝ) ^ n * x < ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
      have hge0 : 0 ≤ x - ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n := by
        rw [sub_nonneg, div_le_iff₀ h2]; linarith
      rw [abs_of_nonneg hge0, one_div, inv_pow, ← one_div]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
    have hre_d := hstep (fR R y).re
    have him_d := hstep (fR R y).im
    have hdecomp : fR R y - g y =
        (((fR R y).re - g_re y : ℝ) : ℂ) + Complex.I * (((fR R y).im - g_im y : ℝ) : ℂ) := by
      dsimp only [g]
      conv_lhs => rw [← Complex.re_add_im (fR R y)]
      push_cast; ring
    rw [hdecomp]
    calc ‖(((fR R y).re - g_re y : ℝ) : ℂ) + Complex.I * (((fR R y).im - g_im y : ℝ) : ℂ)‖
        ≤ ‖(((fR R y).re - g_re y : ℝ) : ℂ)‖ +
            ‖Complex.I * (((fR R y).im - g_im y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |(fR R y).re - g_re y| + |(fR R y).im - g_im y| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := add_le_add hre_d him_d
      _ ≤ ε / 2 := by linarith
  have hg2 : MemLp g 2 ν := by
    rw [hg_eq]
    refine memLp_finset_sum Finset.univ fun i _ => ?_
    refine dt_memLp_two_of_top (memLp_top_of_bound ?_ ‖a i‖ (ae_of_all _ fun y => ?_))
    · exact (aestronglyMeasurable_const.mul
        (aestronglyMeasurable_const.indicator (hm _ (hE_meas i))))
    · by_cases hy : y ∈ E i <;> simp [hy]
  have hg_L2 : (eLpNorm (fR R - g) 2 ν).toReal ≤ ε / 2 := by
    have hsq : (eLpNorm (fR R - g) 2 ν).toReal ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [eLpNorm_two_sq_eq_integral ((hfR2 R).sub hg2)]
      calc ∫ y, ‖fR R y - g y‖ ^ 2 ∂ν
          ≤ ∫ _y : Y, (ε / 2) ^ 2 ∂ν := by
            refine integral_mono ((memLp_two_iff_integrable_sq_norm
              ((hfR2 R).sub hg2).aestronglyMeasurable).mp ((hfR2 R).sub hg2))
              (integrable_const _) fun y => ?_
            exact sq_le_sq' (by linarith [norm_nonneg (fR R y - g y)]) (hdiff_bound y)
        _ = (ε / 2) ^ 2 := by simp
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fR R - g) 2 ν)]
  refine ⟨k_tot, a, E, hE_meas, ?_⟩
  rw [← hg_eq]
  have hcongr : eLpNorm (f - g) 2 ν = eLpNorm (f₀ - g) 2 ν :=
    eLpNorm_congr_ae (hf₀_ae.sub EventuallyEq.rfl)
  rw [hcongr]
  calc (eLpNorm (f₀ - g) 2 ν).toReal
      ≤ (eLpNorm (f₀ - fR R) 2 ν).toReal + (eLpNorm (fR R - g) 2 ν).toReal :=
        eLpNorm_two_sub_triangle hf₀2 (hfR2 R) hg2
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hR_L2 hg_L2
    _ = ε := add_halves ε

/-! ### Section 3: Sequential conditional Gram--Schmidt and Lemma A.3(1) -/

/-- One normalization step in conditional Gram--Schmidt: given `u ∈ L^2(B, ν)`, normalize `u`
where `n(y) := E[‖u‖^2 | A](y) > 0`. -/
private theorem condGS_normalize {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {A B : SubSigma Y} (hAB : A.ms ≤ B.ms)
    {u : Y → ℂ} (hu_m : Measurable[B.ms] u) (hu2 : MemLp u 2 ν) :
    let n_re : Y → ℝ := ν[fun z => ‖u z‖ ^ 2 | A.ms]
    let P : Set Y := { y | 0 < n_re y }
    let sc : Y → ℂ := fun y => if 0 < n_re y then (((Real.sqrt (n_re y))⁻¹ : ℝ) : ℂ) else 0
    let v : Y → ℂ := fun y => sc y * u y
    Measurable[A.ms] sc ∧ MeasurableSet[A.ms] P ∧
      Measurable[B.ms] v ∧ MemLp v 2 ν ∧
      ν[fun y => v y * conj (v y) | A.ms] =ᵐ[ν] P.indicator (fun _ => (1 : ℂ)) ∧
      u =ᵐ[ν] fun y => ((Real.sqrt (n_re y) : ℝ) : ℂ) * v y := by
  intro n_re P sc v
  have hn_m : Measurable[A.ms] n_re := stronglyMeasurable_condExp.measurable
  have hP_m : MeasurableSet[A.ms] P := hn_m measurableSet_Ioi
  have hsc_m : Measurable[A.ms] sc :=
    Measurable.ite hP_m
      (Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_sqrt.measurable.comp hn_m).inv))
      measurable_const
  have hv_m : Measurable[B.ms] v := (hsc_m.mono hAB le_rfl).mul hu_m
  have hu_sq : Integrable (fun z => ‖u z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).mp hu2
  have hn0 : 0 ≤ᵐ[ν] n_re := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  -- Truncate to `P_m := { y | 1 / (m + 1) ≤ n_re y }` and apply monotone convergence.
  let Pm : ℕ → Set Y := fun m => { y | (1 : ℝ) / ((m : ℝ) + 1) ≤ n_re y }
  have hPm_m : ∀ m, MeasurableSet[A.ms] (Pm m) := fun m => hn_m measurableSet_Ici
  have hPm_sub : ∀ m, Pm m ⊆ P := fun m y hy =>
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) hy
  have hPm_mono : Monotone Pm := by
    intro m₁ m₂ hle y hy
    change (1 : ℝ) / ((m₁ : ℝ) + 1) ≤ n_re y at hy
    change (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ n_re y
    refine le_trans ?_ hy
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  have hPm_union : ⋃ m : ℕ, Pm m = P := by
    ext y
    simp only [Set.mem_iUnion, Pm, P, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, hm⟩; exact lt_of_lt_of_le (by positivity) hm
    · intro hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hy
      exact ⟨m, le_of_lt hm⟩
  have hv_sq_eq : ∀ y, ‖v y‖ ^ 2 = if 0 < n_re y then (n_re y)⁻¹ * ‖u y‖ ^ 2 else 0 := by
    intro y
    dsimp only [v, sc]
    split_ifs with hy
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_pow, Real.sq_sqrt (le_of_lt hy)]
    · simp
  have hPm_int : ∀ (F : Set Y), MeasurableSet[A.ms] F → ∀ m : ℕ,
      ∫ y in F ∩ Pm m, ‖v y‖ ^ 2 ∂ν = ν.real (F ∩ Pm m) := by
    intro F hF m
    let c_m : Y → ℝ := (Pm m).indicator (fun y => (n_re y)⁻¹)
    have hcm_m : Measurable[A.ms] c_m := (hn_m.inv).indicator (hPm_m m)
    have hcm_bdd : ∀ y, |c_m y| ≤ (m : ℝ) + 1 := by
      intro y
      dsimp only [c_m]
      by_cases hy : y ∈ Pm m
      · rw [Set.indicator_of_mem hy]
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hny : 0 < n_re y := lt_of_lt_of_le hpos hy
        rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt hny))]
        calc (n_re y)⁻¹ ≤ (1 / ((m : ℝ) + 1))⁻¹ := inv_anti₀ hpos hy
          _ = (m : ℝ) + 1 := by simp
      · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
    have hcm_u : Integrable (fun y => c_m y * ‖u y‖ ^ 2) ν := by
      refine (hu_sq.const_mul ((m : ℝ) + 1)).mono'
        ((hcm_m.mono A.le le_rfl).aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u y‖)]
      exact mul_le_mul_of_nonneg_right (hcm_bdd y) (sq_nonneg _)
    have hpull := condExp_mul_measurable_left_real A.le hcm_m hcm_u hu_sq
    have hset1 : ∫ y in F ∩ Pm m, ‖v y‖ ^ 2 ∂ν = ∫ y in F ∩ Pm m, c_m y * ‖u y‖ ^ 2 ∂ν := by
      refine setIntegral_congr_fun (A.le _ (hF.inter (hPm_m m))) fun y hy => ?_
      have hpos : 0 < n_re y := hPm_sub m hy.2
      rw [hv_sq_eq y, if_pos hpos]
      simp [c_m, hy.2]
    rw [hset1, ← setIntegral_condExp A.le hcm_u (hF.inter (hPm_m m))]
    have hset2 : ∫ y in F ∩ Pm m, (ν[fun z => c_m z * ‖u z‖ ^ 2 | A.ms]) y ∂ν =
        ∫ y in F ∩ Pm m, (1 : ℝ) ∂ν := by
      refine setIntegral_congr_ae (A.le _ (hF.inter (hPm_m m))) ?_
      filter_upwards [hpull] with y hy hyF
      change (ν[fun z => c_m z * ‖u z‖ ^ 2 | A.ms]) y = 1
      rw [hy]
      have hpos : 0 < n_re y := hPm_sub m hyF.2
      change c_m y * n_re y = 1
      dsimp only [c_m]
      rw [Set.indicator_of_mem hyF.2, inv_mul_cancel₀ (ne_of_gt hpos)]
    rw [hset2, setIntegral_const, smul_eq_mul, mul_one]
  have hlint : ∀ (F : Set Y), MeasurableSet[A.ms] F →
      ∫⁻ y in F, ENNReal.ofReal (‖v y‖ ^ 2) ∂ν = ν (F ∩ P) := by
    intro F hF
    let g : ℕ → Y → ℝ≥0∞ := fun m y => (Pm m).indicator (fun z => ENNReal.ofReal (‖v z‖ ^ 2)) y
    have hg_m : ∀ m, Measurable (g m) := fun m =>
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm.measurable.comp (hv_m.mono B.le le_rfl)).pow_const 2)).indicator
        (A.le _ (hPm_m m))
    have hg_mono : Monotone g := fun m₁ m₂ hle y => by
      dsimp only [g]
      by_cases hy : y ∈ Pm m₁
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hPm_mono hle hy)]
      · rw [Set.indicator_of_notMem hy]; exact bot_le
    have hsup : ∀ y, ENNReal.ofReal (‖v y‖ ^ 2) = ⨆ m : ℕ, g m y := by
      intro y
      by_cases hy : y ∈ P
      · rw [← hPm_union] at hy
        obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hy
        apply le_antisymm
        · calc ENNReal.ofReal (‖v y‖ ^ 2) = g m₀ y := by simp [g, hm₀]
            _ ≤ ⨆ m, g m y := le_iSup (fun m => g m y) m₀
        · refine iSup_le fun m => ?_
          dsimp only [g]; by_cases h : y ∈ Pm m <;> simp [h]
      · have hnot0 : ¬ (0 < n_re y) := hy
        have hv0 : ‖v y‖ ^ 2 = 0 := by rw [hv_sq_eq y, if_neg hnot0]
        rw [hv0, ENNReal.ofReal_zero]
        symm
        refine le_antisymm (iSup_le fun m => ?_) bot_le
        have hnot : y ∉ Pm m := fun h => hy (hPm_sub m h)
        simp [g, hnot]
    simp_rw [hsup]
    rw [lintegral_iSup hg_m hg_mono]
    have hterm : ∀ m : ℕ, ∫⁻ y in F, g m y ∂ν = ν (F ∩ Pm m) := by
      intro m
      dsimp only [g]
      rw [lintegral_indicator (A.le _ (hPm_m m)), Measure.restrict_restrict (A.le _ (hPm_m m))]
      have hcomm : Pm m ∩ F = F ∩ Pm m := Set.inter_comm _ _
      rw [hcomm]
      have hint_on : IntegrableOn (fun y => ‖v y‖ ^ 2) (F ∩ Pm m) ν := by
        have hle_m : ∀ y ∈ F ∩ Pm m, ‖v y‖ ^ 2 ≤ ((m : ℝ) + 1) * ‖u y‖ ^ 2 := by
          intro y hy
          have hpos' : 0 < n_re y := hPm_sub m hy.2
          rw [hv_sq_eq y, if_pos hpos']
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hinv : (n_re y)⁻¹ ≤ (m : ℝ) + 1 := by
            calc (n_re y)⁻¹ ≤ (1 / ((m : ℝ) + 1))⁻¹ := inv_anti₀ hpos hy.2
              _ = (m : ℝ) + 1 := by simp
          exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        refine (hu_sq.const_mul ((m : ℝ) + 1)).integrableOn.mono'
          ((continuous_norm.measurable.comp (hv_m.mono B.le le_rfl)).pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (A.le _ (hF.inter (hPm_m m)))] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle_m y hy
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ => sq_nonneg _),
        hPm_int F hF m, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    simp_rw [hterm]
    have hU : ⋃ m : ℕ, (F ∩ Pm m) = F ∩ P := by
      rw [← Set.inter_iUnion, hPm_union]
    have hmono' : Monotone (fun m => F ∩ Pm m) :=
      fun m₁ m₂ hle => Set.inter_subset_inter_right F (hPm_mono hle)
    rw [← hU]
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun m₁ m₂ hle => measure_mono (hmono' hle))
      (tendsto_measure_iUnion_atTop hmono')
  have hv_sq_int : Integrable (fun y => ‖v y‖ ^ 2) ν := by
    refine ⟨((continuous_norm.measurable.comp (hv_m.mono B.le le_rfl)).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    have := hlint Set.univ (@MeasurableSet.univ Y A.ms)
    rw [Measure.restrict_univ, Set.univ_inter] at this
    rw [this]
    exact measure_lt_top ν P
  have hv2 : MemLp v 2 ν :=
    (memLp_two_iff_integrable_sq_norm (hv_m.mono B.le le_rfl).aestronglyMeasurable).mpr hv_sq_int
  have hv_cond : ν[fun y => v y * conj (v y) | A.ms] =ᵐ[ν] P.indicator (fun _ => (1 : ℂ)) := by
    have hvc_eq : (fun y => v y * conj (v y)) = fun y => ((‖v y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; exact mul_conj_eq_norm_sq (v y)
    rw [hvc_eq]
    have hreal_cond : ν[fun y => ‖v y‖ ^ 2 | A.ms] =ᵐ[ν] P.indicator (fun _ => (1 : ℝ)) := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq A.le hv_sq_int
        (fun _ _ _ => ((integrable_const (1 : ℝ)).indicator (A.le _ hP_m)).integrableOn)
        (fun F hF _ => ?_)
        (stronglyMeasurable_const.indicator hP_m).aestronglyMeasurable).symm
      rw [setIntegral_indicator (A.le _ hP_m), setIntegral_const, smul_eq_mul, mul_one]
      have h1 := hlint F hF
      rw [← ofReal_integral_eq_lintegral_ofReal hv_sq_int.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _)] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h2
      exact h2.symm
    have hofR := condExp_ofReal A.le hv_sq_int
    filter_upwards [hofR, hreal_cond] with y hy1 hy2
    rw [← hy1, hy2]
    by_cases hy : y ∈ P <;> simp [hy]
  have hu_eq : u =ᵐ[ν] fun y => ((Real.sqrt (n_re y) : ℝ) : ℂ) * v y := by
    have hu_zero_compl : ∀ᵐ y ∂ν, y ∈ Pᶜ → u y = 0 := by
      have h0_ae : ∀ᵐ y ∂ν, y ∈ Pᶜ → n_re y = 0 := by
        filter_upwards [hn0] with y hy0 hyP
        simp only [Pi.zero_apply] at hy0
        have hle : n_re y ≤ 0 := not_lt.mp hyP
        exact le_antisymm hle hy0
      have hint0' : ∫ y in Pᶜ, ‖u y‖ ^ 2 ∂ν = 0 := by
        rw [← setIntegral_condExp A.le hu_sq hP_m.compl]
        have : ∫ y in Pᶜ, n_re y ∂ν = ∫ _y in Pᶜ, (0 : ℝ) ∂ν :=
          setIntegral_congr_ae (A.le _ hP_m.compl) h0_ae
        rw [this, integral_zero]
      have hae0 : ∀ᵐ y ∂(ν.restrict Pᶜ), ‖u y‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
          hu_sq.integrableOn).mp hint0'
      rw [ae_restrict_iff' (A.le _ hP_m.compl)] at hae0
      filter_upwards [hae0] with y hy hyP
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hyP))
    filter_upwards [hu_zero_compl] with y hy0
    by_cases hyP : y ∈ P
    · have hpos : 0 < n_re y := hyP
      dsimp only [v, sc]
      rw [if_pos hpos, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Complex.ofReal_one, one_mul]
    · have := hy0 hyP
      simp [v, sc, hyP, this]
  exact ⟨hsc_m, hP_m, hv_m, hv2, hv_cond, hu_eq⟩

/-- Sequential conditional Gram--Schmidt on `h : Fin d₀ → Y → ℂ` over `A.ms`. -/
private theorem condGS_build {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {A B : SubSigma Y} (hAB : A.ms ≤ B.ms)
    {d₀ : ℕ} (h : Fin d₀ → Y → ℂ)
    (hh : ∀ r, Measurable[B.ms] (h r) ∧ MemLp (h r) 2 ν) :
    ∀ k : ℕ, (hk : k ≤ d₀) →
      ∃ (v : Fin k → Y → ℂ) (P : Fin k → Set Y),
        (∀ j, Measurable[B.ms] (v j) ∧ MemLp (v j) 2 ν) ∧
        (∀ j, MeasurableSet[A.ms] (P j)) ∧
        (∀ i j, ν[fun y => v i y * conj (v j y) | A.ms] =ᵐ[ν]
          fun y => if i = j then (P i).indicator (fun _ => (1 : ℂ)) y else 0) ∧
        (∀ j : Fin k, ∃ c : Fin k → Y → ℂ, (∀ i, Measurable[A.ms] (c i)) ∧
          h ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =ᵐ[ν] fun y => ∑ i : Fin k, c i y * v i y) ∧
        (∀ j : Fin k, ∃ a : Fin k → Y → ℂ, (∀ i, Measurable[A.ms] (a i)) ∧
          v j =ᵐ[ν] fun y => ∑ i : Fin k, a i y * h ⟨i.1, lt_of_lt_of_le i.2 hk⟩ y) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, P, hv, hP, horth, hspan_h, hspan_v⟩ := ih (Nat.le_of_succ_le hk)
    let g : Y → ℂ := h ⟨k, hk⟩
    have hg_m : Measurable[B.ms] g := (hh ⟨k, hk⟩).1
    have hg2 : MemLp g 2 ν := (hh ⟨k, hk⟩).2
    let c : Fin k → Y → ℂ := fun j => ν[fun y => g y * conj (v j y) | A.ms]
    have hc_m : ∀ j, Measurable[A.ms] (c j) := fun _ => stronglyMeasurable_condExp.measurable
    -- Show each `c j * v j ∈ L^2(ν)` via conditional Cauchy--Schwarz and monotone convergence.
    have hcv2 : ∀ j : Fin k, MemLp (fun y => c j y * v j y) 2 ν := by
      intro j
      have hcs := condExp_cauchy_schwarz A.le hg2 (hv j).2
      have hvv_real : ν[fun y => ‖v j y‖ ^ 2 | A.ms] =ᵐ[ν] (P j).indicator (fun _ => (1 : ℝ)) := by
        have h1 := horth j j
        simp only [↓reduceIte] at h1
        have h2 : (fun y => v j y * conj (v j y)) = fun y => ((‖v j y‖ ^ 2 : ℝ) : ℂ) := by
          funext y; exact mul_conj_eq_norm_sq _
        rw [h2] at h1
        have h3 := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
          (hv j).2.aestronglyMeasurable).mp (hv j).2)
        filter_upwards [h1, h3] with y hy1 hy3
        have : ((ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y : ℂ) = (P j).indicator (fun _ => (1 : ℂ)) y :=
          hy3.trans hy1
        by_cases hy : y ∈ P j
        · simp only [Set.indicator_of_mem hy] at this ⊢; exact Complex.ofReal_injective this
        · simp only [Set.indicator_of_notMem hy] at this ⊢
          exact Complex.ofReal_injective (by simpa using this)
      have hcv_m : Measurable[B.ms] (fun y => c j y * v j y) :=
        ((hc_m j).mono hAB le_rfl).mul (hv j).1
      let EN : ℕ → Set Y := fun N => { y | ‖c j y‖ ≤ (N : ℝ) }
      have hEN_m : ∀ N, MeasurableSet[A.ms] (EN N) := fun N =>
        (continuous_norm.measurable.comp (hc_m j)) measurableSet_Iic
      have hEN_mono : Monotone EN := fun N₁ N₂ hle y hy => by
        change ‖c j y‖ ≤ (N₁ : ℝ) at hy
        change ‖c j y‖ ≤ (N₂ : ℝ)
        exact le_trans hy (Nat.cast_le.mpr hle)
      have hEN_int : ∀ N, ∫ y in EN N, ‖c j y * v j y‖ ^ 2 ∂ν ≤ ∫ y, ‖g y‖ ^ 2 ∂ν := by
        intro N
        let wN : Y → ℝ := (EN N).indicator (fun y => ‖c j y‖ ^ 2)
        have hwN_m : Measurable[A.ms] wN :=
          ((continuous_norm.measurable.comp (hc_m j)).pow_const 2).indicator (hEN_m N)
        have hvsq : Integrable (fun y => ‖v j y‖ ^ 2) ν :=
          (memLp_two_iff_integrable_sq_norm (hv j).2.aestronglyMeasurable).mp (hv j).2
        have hgsq : Integrable (fun y => ‖g y‖ ^ 2) ν :=
          (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
        have hwv_int : Integrable (fun y => wN y * ‖v j y‖ ^ 2) ν := by
          refine (hvsq.const_mul ((N : ℝ) ^ 2)).mono'
            ((hwN_m.mono A.le le_rfl).aestronglyMeasurable.mul hvsq.aestronglyMeasurable)
            (ae_of_all _ fun y => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (by
            dsimp only [wN]; by_cases hy : y ∈ EN N <;> simp [hy, sq_nonneg]) (sq_nonneg _))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          dsimp only [wN]
          by_cases hy : y ∈ EN N
          · rw [Set.indicator_of_mem hy]
            exact sq_le_sq' (by linarith [norm_nonneg (c j y)]) hy
          · rw [Set.indicator_of_notMem hy]; positivity
        have hpull := condExp_mul_measurable_left_real A.le hwN_m hwv_int hvsq
        have h1 : ∫ y in EN N, ‖c j y * v j y‖ ^ 2 ∂ν = ∫ y, wN y * ‖v j y‖ ^ 2 ∂ν := by
          rw [← integral_indicator (A.le _ (hEN_m N))]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only [wN]
          by_cases hy : y ∈ EN N
          · simp [hy, norm_mul, mul_pow]
          · simp [hy]
        rw [h1, ← integral_condExp_eq A.le hwv_int]
        calc ∫ y, (ν[fun z => wN z * ‖v j z‖ ^ 2 | A.ms]) y ∂ν
            = ∫ y, wN y * (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y ∂ν := integral_congr_ae hpull
          _ ≤ ∫ y, (ν[fun z => ‖g z‖ ^ 2 | A.ms]) y ∂ν := by
            have hce_wv : Integrable (ν[fun z => wN z * ‖v j z‖ ^ 2 | A.ms]) ν := integrable_condExp
            have hce_g2 : Integrable (ν[fun z => ‖g z‖ ^ 2 | A.ms]) ν := integrable_condExp
            have hgnn : (0 : Y → ℝ) ≤ᵐ[ν] ν[fun z => ‖g z‖ ^ 2 | A.ms] :=
              condExp_nonneg (ae_of_all _ fun z => sq_nonneg ‖g z‖)
            refine integral_mono_ae (hce_wv.congr hpull) hce_g2 ?_
            filter_upwards [hcs, hvv_real, hgnn] with y hcsy hvy hgy
            simp only [Pi.zero_apply] at hgy
            dsimp only [wN]
            by_cases hy : y ∈ EN N
            · rw [Set.indicator_of_mem hy]
              have hvy01 : (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y ≤ 1 := by
                rw [hvy]; by_cases hP' : y ∈ P j <;> simp [hP']
              have hvy0 : 0 ≤ (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y := by
                rw [hvy]; by_cases hP' : y ∈ P j <;> simp [hP']
              calc ‖c j y‖ ^ 2 * (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y
                  ≤ ((ν[fun z => ‖g z‖ ^ 2 | A.ms]) y * (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y) *
                      (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y :=
                    mul_le_mul_of_nonneg_right hcsy hvy0
                _ ≤ (ν[fun z => ‖g z‖ ^ 2 | A.ms]) y * 1 * 1 := by
                    have hstep : (ν[fun z => ‖g z‖ ^ 2 | A.ms]) y *
                        (ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y ≤ (ν[fun z => ‖g z‖ ^ 2 | A.ms]) y :=
                      mul_le_of_le_one_right hgy hvy01
                    nlinarith
                _ = (ν[fun z => ‖g z‖ ^ 2 | A.ms]) y := by ring
            · rw [Set.indicator_of_notMem hy, zero_mul]; exact hgy
          _ = ∫ y, ‖g y‖ ^ 2 ∂ν := integral_condExp_eq A.le hgsq
      have hsq_int : Integrable (fun y => ‖c j y * v j y‖ ^ 2) ν := by
        refine ⟨((continuous_norm.measurable.comp (hcv_m.mono B.le le_rfl)).pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
        let qN : ℕ → Y → ℝ≥0∞ := fun N y =>
          (EN N).indicator (fun z => ENNReal.ofReal (‖c j z * v j z‖ ^ 2)) y
        have hqN_m : ∀ N, Measurable (qN N) := fun N =>
          (ENNReal.measurable_ofReal.comp
            ((continuous_norm.measurable.comp (hcv_m.mono B.le le_rfl)).pow_const 2)).indicator
            (A.le _ (hEN_m N))
        have hqN_mono : Monotone qN := fun N₁ N₂ hle y => by
          dsimp only [qN]
          by_cases hy : y ∈ EN N₁
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hEN_mono hle hy)]
          · rw [Set.indicator_of_notMem hy]; exact bot_le
        have hsup : ∀ y, ENNReal.ofReal (‖c j y * v j y‖ ^ 2) = ⨆ N : ℕ, qN N y := by
          intro y
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖c j y‖
          apply le_antisymm
          · calc ENNReal.ofReal (‖c j y * v j y‖ ^ 2) = qN N₀ y := by simp [qN, EN, hN₀]
              _ ≤ ⨆ N, qN N y := le_iSup (fun N => qN N y) N₀
          · refine iSup_le fun N => ?_
            dsimp only [qN]; by_cases hy : y ∈ EN N <;> simp [hy]
        simp_rw [hsup]
        rw [lintegral_iSup hqN_m hqN_mono]
        refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y, ‖g y‖ ^ 2 ∂ν))
        dsimp only [qN]
        rw [lintegral_indicator (A.le _ (hEN_m N))]
        have hint_N : IntegrableOn (fun y => ‖c j y * v j y‖ ^ 2) (EN N) ν := by
          have hvsq : Integrable (fun y => ‖v j y‖ ^ 2) ν :=
            (memLp_two_iff_integrable_sq_norm (hv j).2.aestronglyMeasurable).mp (hv j).2
          refine (hvsq.const_mul ((N : ℝ) ^ 2)).integrableOn.mono'
            ((continuous_norm.measurable.comp (hcv_m.mono B.le le_rfl)).pow_const 2).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (A.le _ (hEN_m N))] with y hy
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (c j y)]) hy) (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hEN_int N)
      exact (memLp_two_iff_integrable_sq_norm (hcv_m.mono B.le le_rfl).aestronglyMeasurable).mpr hsq_int
    let u : Y → ℂ := fun y => g y - ∑ j : Fin k, c j y * v j y
    have hu_m : Measurable[B.ms] u :=
      hg_m.sub (Finset.measurable_sum Finset.univ fun j _ => ((hc_m j).mono hAB le_rfl).mul (hv j).1)
    have hu2 : MemLp u 2 ν :=
      hg2.sub (memLp_finset_sum Finset.univ fun j _ => hcv2 j)
    -- Show `u` is conditionally orthogonal to every `v j` (`j : Fin k`).
    have hu_orth : ∀ j : Fin k, ν[fun y => u y * conj (v j y) | A.ms] =ᵐ[ν] 0 := by
      intro j
      have hterm_int : ∀ i : Fin k, Integrable (fun y => (c i y * v i y) * conj (v j y)) ν :=
        fun i => integrable_mul_of_memLp_two (hcv2 i) (memLp_conj (hv j).2)
      have hgv_int : Integrable (fun y => g y * conj (v j y)) ν :=
        integrable_mul_of_memLp_two hg2 (memLp_conj (hv j).2)
      have hfun : (fun y => u y * conj (v j y)) =
          (fun y => g y * conj (v j y)) -
            ∑ i : Fin k, (fun y => c i y * (v i y * conj (v j y))) := by
        funext y
        simp only [u, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul, mul_assoc]
      rw [hfun]
      have hterm_int' : ∀ i : Fin k, Integrable (fun y => c i y * (v i y * conj (v j y))) ν :=
        fun i => by simpa [mul_assoc] using hterm_int i
      have h1 := condExp_sub hgv_int (integrable_finset_sum' Finset.univ fun i _ => hterm_int' i) A.ms
      have h2 := condExp_finset_sum_ae A.le Finset.univ (fun i _ => hterm_int' i)
      have h3 : ∀ i : Fin k, ν[fun y => c i y * (v i y * conj (v j y)) | A.ms] =ᵐ[ν]
          fun y => c i y * (if i = j then (P i).indicator (fun _ => (1 : ℂ)) y else 0) := by
        intro i
        have hp := condExp_mul_measurable_left A.le (hc_m i)
          (by simpa [mul_assoc] using hterm_int i)
          (integrable_mul_of_memLp_two (hv i).2 (memLp_conj (hv j).2))
        filter_upwards [hp, horth i j] with y hyp hyo
        rw [hyp, hyo]
      -- Also `c j = 0` a.e. off `P j` by conditional Cauchy--Schwarz.
      have hcj_supp : ∀ᵐ y ∂ν, c j y * (P j).indicator (fun _ => (1 : ℂ)) y = c j y := by
        have hcs := condExp_cauchy_schwarz A.le hg2 (hv j).2
        have hvv_real : ν[fun y => ‖v j y‖ ^ 2 | A.ms] =ᵐ[ν] (P j).indicator (fun _ => (1 : ℝ)) := by
          have hjj := horth j j; simp only [↓reduceIte] at hjj
          have h2' : (fun y => v j y * conj (v j y)) = fun y => ((‖v j y‖ ^ 2 : ℝ) : ℂ) := by
            funext y; exact mul_conj_eq_norm_sq _
          rw [h2'] at hjj
          have h3' := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
            (hv j).2.aestronglyMeasurable).mp (hv j).2)
          filter_upwards [hjj, h3'] with y hy1 hy3
          have : ((ν[fun z => ‖v j z‖ ^ 2 | A.ms]) y : ℂ) = (P j).indicator (fun _ => (1 : ℂ)) y :=
            hy3.trans hy1
          by_cases hy : y ∈ P j
          · simp only [Set.indicator_of_mem hy] at this ⊢; exact Complex.ofReal_injective this
          · simp only [Set.indicator_of_notMem hy] at this ⊢
            exact Complex.ofReal_injective (by simpa using this)
        filter_upwards [hcs, hvv_real] with y hcsy hvy
        by_cases hy : y ∈ P j
        · simp [hy]
        · rw [Set.indicator_of_notMem hy] at hvy
          rw [hvy, mul_zero] at hcsy
          have hc0 : c j y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcsy (sq_nonneg _)))
          simp [hy, hc0]
      filter_upwards [h1, h2, ae_all_iff.mpr h3, hcj_supp] with y hy1 hy2 hy3 hys
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hy1 hy2 ⊢
      rw [hy1, hy2]
      have hsum : ∑ i : Fin k, (ν[fun z => c i z * (v i z * conj (v j z)) | A.ms]) y =
          c j y * (P j).indicator (fun _ => (1 : ℂ)) y := by
        calc ∑ i : Fin k, (ν[fun z => c i z * (v i z * conj (v j z)) | A.ms]) y
            = ∑ i : Fin k, c i y * (if i = j then (P i).indicator (fun _ => (1 : ℂ)) y else 0) :=
              Finset.sum_congr rfl fun i _ => hy3 i
          _ = c j y * (P j).indicator (fun _ => (1 : ℂ)) y := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij]
              · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      rw [hsum, hys, sub_self]
    -- Normalize `u` to get `vk` and `Pk`.
    obtain ⟨hsc_m, hPk_m, hvk_m, hvk2, hvk_cond, hu_eq⟩ := condGS_normalize hAB hu_m hu2
    let n_re : Y → ℝ := ν[fun z => ‖u z‖ ^ 2 | A.ms]
    let Pk : Set Y := { y | 0 < n_re y }
    let sc : Y → ℂ := fun y => if 0 < n_re y then (((Real.sqrt (n_re y))⁻¹ : ℝ) : ℂ) else 0
    let vk : Y → ℂ := fun y => sc y * u y
    have hsc_m' : Measurable[A.ms] sc := hsc_m
    have hPk_m' : MeasurableSet[A.ms] Pk := hPk_m
    have hvk_m' : Measurable[B.ms] vk := hvk_m
    have hvk2' : MemLp vk 2 ν := hvk2
    have hvk_cond' : ν[fun y => vk y * conj (vk y) | A.ms] =ᵐ[ν] Pk.indicator (fun _ => (1 : ℂ)) := hvk_cond
    let v' : Fin (k + 1) → Y → ℂ := Fin.snoc v vk
    let P' : Fin (k + 1) → Set Y := Fin.snoc P Pk
    refine ⟨v', P', ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [v', Fin.snoc_last] using And.intro hvk_m' hvk2'
      · intro i; simpa only [v', Fin.snoc_castSucc] using hv i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [P', Fin.snoc_last] using hPk_m'
      · intro i; simpa only [P', Fin.snoc_castSucc] using hP i
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · simpa only [v', P', Fin.snoc_last, ↓reduceIte] using hvk_cond'
        · intro j'
          have hne : (Fin.last k : Fin (k + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          have hmul_int : Integrable (fun y => sc y * (u y * conj (v j' y))) ν := by
            have := integrable_mul_of_memLp_two hvk2' (memLp_conj (hv j').2)
            exact this.congr (ae_of_all _ fun y => by simp only [vk, mul_assoc])
          have hp := condExp_mul_measurable_left A.le hsc_m' hmul_int
            (integrable_mul_of_memLp_two hu2 (memLp_conj (hv j').2))
          have hfun : (fun y => vk y * conj (v j' y)) =
              fun y => sc y * (u y * conj (v j' y)) := by funext y; simp [vk, mul_assoc]
          rw [hfun]
          filter_upwards [hp, hu_orth j'] with y hyp hyo
          simp only [Pi.zero_apply] at hyo
          rw [hyp, hyo, mul_zero]
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · have hne : i'.castSucc ≠ (Fin.last k : Fin (k + 1)) := (Fin.castSucc_lt_last i').ne
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          have h1 : (fun y => v i' y * conj (vk y)) = fun y => conj (vk y * conj (v i' y)) := by
            funext y; simp [map_mul, mul_comm]
          rw [h1]
          have hmul_int : Integrable (fun y => sc y * (u y * conj (v i' y))) ν := by
            have := integrable_mul_of_memLp_two hvk2' (memLp_conj (hv i').2)
            exact this.congr (ae_of_all _ fun y => by simp only [vk, mul_assoc])
          have hconj := (condExp_conj A.le (integrable_mul_of_memLp_two hvk2' (memLp_conj (hv i').2))).symm
          have hp := condExp_mul_measurable_left A.le hsc_m' hmul_int
            (integrable_mul_of_memLp_two hu2 (memLp_conj (hv i').2))
          have hfun : (fun y => vk y * conj (v i' y)) =
              fun y => sc y * (u y * conj (v i' y)) := by funext y; simp [vk, mul_assoc]
          have hp' : ν[fun y => vk y * conj (v i' y) | A.ms] =ᵐ[ν]
              fun y => sc y * (ν[fun y => u y * conj (v i' y) | A.ms]) y := by
            rwa [← hfun] at hp
          filter_upwards [hconj, hp', hu_orth i'] with y hyc hyp hyo
          simp only [Pi.zero_apply] at hyo
          rw [hyc, hyp, hyo, mul_zero, map_zero]
        · intro j'
          have hiff : (i'.castSucc = j'.castSucc) ↔ (i' = j') := Fin.castSucc_inj
          simp only [v', P', Fin.snoc_castSucc, hiff]
          exact horth i' j'
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · refine ⟨Fin.snoc c (fun y => ((Real.sqrt (n_re y) : ℝ) : ℂ)), ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]
            exact Complex.continuous_ofReal.measurable.comp
              (Real.continuous_sqrt.measurable.comp stronglyMeasurable_condExp.measurable)
          · intro i'; simpa using hc_m i'
        · filter_upwards [hu_eq] with y hy
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, v']
          have hsub : g y = u y + ∑ i : Fin k, c i y * v i y := by dsimp only [u]; ring
          change g y = (∑ i : Fin k, c i y * v i y) + ((Real.sqrt (n_re y) : ℝ) : ℂ) * vk y
          rw [hsub, hy, add_comm]
      · intro j'
        obtain ⟨cj, hcj_m, hcj_eq⟩ := hspan_h j'
        refine ⟨Fin.snoc cj (fun _ => 0), ?_, ?_⟩
        · intro i
          refine Fin.lastCases (by simp) (fun i' => by simpa using hcj_m i') i
        · filter_upwards [hcj_eq] with y hy
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, v']
          exact hy
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · choose a ha_m ha_eq using hspan_v
        let coef : Fin (k + 1) → Y → ℂ :=
          Fin.snoc (fun i y => -sc y * ∑ r : Fin k, c r y * a r i y) sc
        refine ⟨coef, ?_, ?_⟩
        · intro i
          refine Fin.lastCases (by simpa only [coef, Fin.snoc_last] using hsc_m') (fun i' => by
            simp only [coef, Fin.snoc_castSucc]
            exact hsc_m'.neg.mul (Finset.measurable_sum Finset.univ fun r _ =>
              (hc_m r).mul (ha_m r i'))) i
        · filter_upwards [ae_all_iff.mpr ha_eq] with y hy
          rw [Fin.sum_univ_castSucc]
          simp only [coef, Fin.snoc_castSucc, Fin.snoc_last, v', Fin.val_last, Fin.val_castSucc]
          dsimp only [vk, u]
          have hsum : ∑ r : Fin k, c r y * v r y =
              ∑ i : Fin k, (∑ r : Fin k, c r y * a r i y) *
                h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ y := by
            calc ∑ r : Fin k, c r y * v r y
                = ∑ r : Fin k, c r y *
                    ∑ i : Fin k, a r i y * h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ y :=
                  Finset.sum_congr rfl fun r _ => by rw [hy r]
              _ = ∑ r : Fin k, ∑ i : Fin k,
                    (c r y * a r i y) * h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ y :=
                  Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
              _ = ∑ i : Fin k, ∑ r : Fin k,
                    (c r y * a r i y) * h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ y :=
                  Finset.sum_comm
              _ = ∑ i : Fin k, (∑ r : Fin k, c r y * a r i y) *
                    h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ y :=
                  Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          have hg_eq : g y = h ⟨k, hk⟩ y := rfl
          rw [mul_sub, hsum, Finset.mul_sum, hg_eq]
          have hneg : -(∑ x : Fin k, sc y * ((∑ r : Fin k, c r y * a r x y) *
              h ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩ y)) =
              ∑ x : Fin k, (-sc y * ∑ r : Fin k, c r y * a r x y) *
                h ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩ y := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [sub_eq_add_neg, hneg, add_comm]
      · intro j'
        obtain ⟨aj, haj_m, haj_eq⟩ := hspan_v j'
        refine ⟨Fin.snoc aj (fun _ => 0), ?_, ?_⟩
        · intro i
          refine Fin.lastCases (by simp) (fun i' => by simpa using haj_m i') i
        · filter_upwards [haj_eq] with y hy
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, v']
          exact hy

/-- Extracting coefficients from an expansion in a conditionally orthonormal family over `A.ms`. -/
private theorem condExp_coeff_of_expansion {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {A : SubSigma Y}
    {d : ℕ} {e : Fin d → Y → ℂ} (he2 : ∀ r, MemLp (e r) 2 ν)
    (horth : ∀ r s, ν[fun y => e r y * conj (e s y) | A.ms] =ᵐ[ν]
      fun _ => if r = s then (1 : ℂ) else 0)
    {f : Y → ℂ} (hf2 : MemLp f 2 ν) {c : Fin d → Y → ℂ} (hc : ∀ r, Measurable[A.ms] (c r))
    (hspan : f =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y) :
    ∀ s : Fin d, ν[fun y => f y * conj (e s y) | A.ms] =ᵐ[ν] c s := by
  intro s
  let EN : ℕ → Set Y := fun N => ⋂ r : Fin d, { y | ‖c r y‖ ≤ (N : ℝ) }
  have hEN_m : ∀ N, MeasurableSet[A.ms] (EN N) := fun N =>
    MeasurableSet.iInter fun r => (continuous_norm.measurable.comp (hc r)) measurableSet_Iic
  have hN : ∀ N : ℕ, ∀ᵐ y ∂ν, y ∈ EN N →
      (ν[fun z => f z * conj (e s z) | A.ms]) y = c s y := by
    intro N
    have h1 := condExp_mul_bdd_measurable_left A.le
      ((measurable_const : Measurable[A.ms] (fun _ : Y => (1 : ℂ))).indicator (hEN_m N))
      zero_le_one (fun y => by by_cases hy : y ∈ EN N <;> simp [hy])
      (integrable_mul_of_memLp_two hf2 (memLp_conj (he2 s)))
    have hcr_bdd : ∀ r : Fin d, ∀ y, ‖(EN N).indicator (c r) y‖ ≤ (N : ℝ) := by
      intro r y
      by_cases hy : y ∈ EN N
      · rw [Set.indicator_of_mem hy]
        exact (Set.mem_iInter.mp hy r)
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact Nat.cast_nonneg N
    have hcr_int : ∀ r : Fin d,
        Integrable (fun y => (EN N).indicator (c r) y * (e r y * conj (e s y))) ν := by
      intro r
      have hee := integrable_mul_of_memLp_two (he2 r) (memLp_conj (he2 s))
      refine (hee.norm.const_mul (N : ℝ)).mono'
        ((((hc r).indicator (hEN_m N)).mono A.le le_rfl).aestronglyMeasurable.mul
          hee.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcr_bdd r y) (norm_nonneg _)
    have hprod_ae : (fun y => (EN N).indicator (fun _ => (1 : ℂ)) y * (f y * conj (e s y))) =ᵐ[ν]
        ∑ r : Fin d, (fun y => (EN N).indicator (c r) y * (e r y * conj (e s y))) := by
      filter_upwards [hspan] with y hy
      simp only [Finset.sum_apply]
      by_cases hyE : y ∈ EN N
      · simp only [Set.indicator_of_mem hyE, one_mul, hy, Finset.sum_mul, mul_assoc]
      · simp [hyE]
    have h2 : ν[fun y => (EN N).indicator (fun _ => (1 : ℂ)) y * (f y * conj (e s y)) | A.ms] =ᵐ[ν]
        ν[∑ r : Fin d, (fun y => (EN N).indicator (c r) y * (e r y * conj (e s y))) | A.ms] :=
      condExp_congr_ae hprod_ae
    have h3 := condExp_finset_sum_ae A.le Finset.univ (fun r _ => hcr_int r)
    have h4 : ∀ r : Fin d, ν[fun y => (EN N).indicator (c r) y * (e r y * conj (e s y)) | A.ms] =ᵐ[ν]
        fun y => (EN N).indicator (c r) y * (if r = s then (1 : ℂ) else 0) := by
      intro r
      have hp := condExp_mul_bdd_measurable_left A.le ((hc r).indicator (hEN_m N))
        (Nat.cast_nonneg N) (hcr_bdd r) (integrable_mul_of_memLp_two (he2 r) (memLp_conj (he2 s)))
      filter_upwards [hp, horth r s] with y hyp hyo
      rw [hyp, hyo]
    filter_upwards [h1, h2, h3, ae_all_iff.mpr h4] with y hy1 hy2 hy3 hy4 hyE
    have hL : (ν[fun z => f z * conj (e s z) | A.ms]) y =
        (ν[fun z => (EN N).indicator (fun _ => (1 : ℂ)) z * (f z * conj (e s z)) | A.ms]) y := by
      simpa [hyE] using hy1.symm
    rw [hL, hy2, hy3]
    simp only [Finset.sum_apply]
    calc ∑ r : Fin d, (ν[fun z => (EN N).indicator (c r) z * (e r z * conj (e s z)) | A.ms]) y
        = ∑ r : Fin d, (EN N).indicator (c r) y * (if r = s then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun r _ => hy4 r
      _ = (EN N).indicator (c s) y := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [hrs]
          · intro hnot; exact (hnot (Finset.mem_univ s)).elim
      _ = c s y := Set.indicator_of_mem hyE _
  filter_upwards [ae_all_iff.mpr hN] with y hy
  obtain ⟨N, hN_le⟩ := exists_nat_ge (Finset.univ.sup' (by
    by_cases hd : 0 < d
    · exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    · exfalso; exact absurd s.2 (by omega)) (fun r : Fin d => ‖c r y‖))
  have hyE : y ∈ EN N := by
    refine Set.mem_iInter.mpr fun r => ?_
    exact le_trans (Finset.le_sup' (fun r : Fin d => ‖c r y‖) (Finset.mem_univ r)) hN_le
  exact hy N hyE

/-- Unitary cocycle identity and `S.symm` expansion for an orthonormal fiber basis. -/
theorem fiber_basis_unitary_and_symm {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A : SubSigma Y} (hA : IsInvFactor S A)
    {d : ℕ} {e : Fin d → Y → ℂ} (he2 : ∀ r, MemLp (e r) 2 ν)
    (horth : ∀ r s, ν[fun y => e r y * conj (e s y) | A.ms] =ᵐ[ν]
      fun _ => if r = s then (1 : ℂ) else 0)
    (hinv : ∀ r, (e r ∘ S) =ᵐ[ν] fun y =>
      ∑ s : Fin d, (ν[fun y' => (e r (S y')) * conj (e s y') | A.ms]) y * e s y) :
    let U : Fin d → Fin d → Y → ℂ := fun r s => ν[fun y' => (e r (S y')) * conj (e s y') | A.ms]
    (∀ᵐ y ∂ν, ∀ s₁ s₂ : Fin d, ∑ r : Fin d, conj (U r s₁ y) * U r s₂ y =
      if s₁ = s₂ then (1 : ℂ) else 0) ∧
    (∀ r : Fin d, (e r ∘ S.symm) =ᵐ[ν] fun y =>
      ∑ s : Fin d, conj (U s r (S.symm y)) * e s y) := by
  intro U
  have hU_m : ∀ r s, Measurable[A.ms] (U r s) := fun _ _ => stronglyMeasurable_condExp.measurable
  have hU_bdd : ∀ r s, ∀ᵐ y ∂ν, ‖U r s y‖ ≤ 1 := by
    intro r s
    have hcs := condExp_cauchy_schwarz A.le ((he2 r).comp_measurePreserving hS) (he2 s)
    have h1 : ν[fun y => ‖e r (S y)‖ ^ 2 | A.ms] =ᵐ[ν] fun _ => (1 : ℝ) := by
      have hc := dt_condExp_comp_invFactor hS hA ((memLp_two_iff_integrable_sq_norm
        (he2 r).aestronglyMeasurable).mp (he2 r))
      have hrr := horth r r; simp only [↓reduceIte] at hrr
      have hsq : (fun y => e r y * conj (e r y)) = fun y => ((‖e r y‖ ^ 2 : ℝ) : ℂ) := by
        funext y; exact mul_conj_eq_norm_sq _
      rw [hsq] at hrr
      have hofR := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
        (he2 r).aestronglyMeasurable).mp (he2 r))
      have hr1 : ν[fun y => ‖e r y‖ ^ 2 | A.ms] =ᵐ[ν] fun _ => (1 : ℝ) := by
        filter_upwards [hofR, hrr] with y hy1 hy2
        exact Complex.ofReal_injective (hy1.trans hy2)
      exact hc.trans (hS.quasiMeasurePreserving.ae_eq_comp hr1)
    have h2 : ν[fun y => ‖e s y‖ ^ 2 | A.ms] =ᵐ[ν] fun _ => (1 : ℝ) := by
      have hss := horth s s; simp only [↓reduceIte] at hss
      have hsq : (fun y => e s y * conj (e s y)) = fun y => ((‖e s y‖ ^ 2 : ℝ) : ℂ) := by
        funext y; exact mul_conj_eq_norm_sq _
      rw [hsq] at hss
      have hofR := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
        (he2 s).aestronglyMeasurable).mp (he2 s))
      filter_upwards [hofR, hss] with y hy1 hy2
      exact Complex.ofReal_injective (hy1.trans hy2)
    filter_upwards [hcs, h1, h2] with y hyc hy1 hy2
    simp only [Function.comp_apply] at hyc
    rw [hy1, hy2, mul_one] at hyc
    nlinarith [norm_nonneg (U r s y)]
  -- `U * Uᴴ = 1` a.e.
  have hrow : ∀ r₁ r₂ : Fin d, ∀ᵐ y ∂ν,
      ∑ s : Fin d, U r₁ s y * conj (U r₂ s y) = if r₁ = r₂ then (1 : ℂ) else 0 := by
    intro r₁ r₂
    have hU_memLp : ∀ r s, MemLp (U r s) ⊤ ν := fun r s =>
      memLp_top_of_bound ((hU_m r s).mono A.le le_rfl).aestronglyMeasurable 1 (hU_bdd r s)
    have hLHS : ν[fun y => e r₁ (S y) * conj (e r₂ (S y)) | A.ms] =ᵐ[ν]
        fun _ => if r₁ = r₂ then (1 : ℂ) else 0 := by
      have hc := dt_condExp_comp_invFactor hS hA
        (integrable_mul_of_memLp_two (he2 r₁) (memLp_conj (he2 r₂)))
      exact hc.trans (hS.quasiMeasurePreserving.ae_eq_comp (horth r₁ r₂))
    have hprod_ae : (fun y => e r₁ (S y) * conj (e r₂ (S y))) =ᵐ[ν]
        ∑ s : Fin d, ∑ t : Fin d,
          (fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y))) := by
      filter_upwards [hinv r₁, hinv r₂] with y hy1 hy2
      simp only [Finset.sum_apply]
      change e r₁ (S y) * conj (e r₂ (S y)) = _
      rw [show e r₁ (S y) = ∑ s, U r₁ s y * e s y from hy1,
        show e r₂ (S y) = ∑ t, U r₂ t y * e t y from hy2,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by simp [map_mul]; ring
    have hterm_int : ∀ s t : Fin d,
        Integrable (fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y))) ν := by
      intro s t
      exact integrable_mul_of_memLp_two
        (memLp_two_mul_of_top (hU_memLp r₁ s) (he2 s))
        (memLp_two_mul_of_top (memLp_conj (hU_memLp r₂ t)) (memLp_conj (he2 t))) |>.congr
        (ae_of_all _ fun y => by ring)
    have h1 : ν[fun y => e r₁ (S y) * conj (e r₂ (S y)) | A.ms] =ᵐ[ν]
        ν[∑ s : Fin d, ∑ t : Fin d,
          (fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y))) | A.ms] :=
      condExp_congr_ae hprod_ae
    have h2 := condExp_finset_sum_ae A.le Finset.univ
      (fun s _ => integrable_finset_sum' Finset.univ fun t _ => hterm_int s t)
    have h3 : ∀ s : Fin d,
        ν[∑ t : Fin d, (fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y))) | A.ms] =ᵐ[ν]
        ∑ t : Fin d, ν[fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y)) | A.ms] :=
      fun s => condExp_finset_sum_ae A.le Finset.univ (fun t _ => hterm_int s t)
    have h4 : ∀ s t : Fin d,
        ν[fun y => (U r₁ s y * conj (U r₂ t y)) * (e s y * conj (e t y)) | A.ms] =ᵐ[ν]
        fun y => (U r₁ s y * conj (U r₂ t y)) * (if s = t then (1 : ℂ) else 0) := by
      intro s t
      have hp := condExp_mul_measurable_left A.le
        ((hU_m r₁ s).mul (Complex.continuous_conj.measurable.comp (hU_m r₂ t)))
        (hterm_int s t) (integrable_mul_of_memLp_two (he2 s) (memLp_conj (he2 t)))
      filter_upwards [hp, horth s t] with y hyp hyo
      simp only [Pi.mul_apply, Function.comp_apply] at hyp
      rw [hyp, hyo]
    filter_upwards [hLHS, h1, h2, ae_all_iff.mpr h3,
      ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => h4 s t] with y hyL hy1 hy2 hy3 hy4
    rw [← hyL, hy1, hy2]
    simp only [Finset.sum_apply]
    calc ∑ s : Fin d, U r₁ s y * conj (U r₂ s y)
        = ∑ s : Fin d, ∑ t : Fin d,
            (U r₁ s y * conj (U r₂ t y)) * (if s = t then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; simp [Ne.symm hts]
          · intro hnot; exact (hnot (Finset.mem_univ s)).elim
      _ = ∑ s : Fin d, ∑ t : Fin d,
            (ν[fun z => (U r₁ s z * conj (U r₂ t z)) * (e s z * conj (e t z)) | A.ms]) y := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => (hy4 s t).symm
      _ = ∑ s : Fin d,
            (ν[∑ t : Fin d, (fun z => (U r₁ s z * conj (U r₂ t z)) *
              (e s z * conj (e t z))) | A.ms]) y := by
          refine Finset.sum_congr rfl fun s _ => by
            have := hy3 s; simp only [Finset.sum_apply] at this; exact this.symm
  -- Flip `U * Uᴴ = 1` to `Uᴴ * U = 1` via `Matrix.mul_eq_one_comm`.
  have hcol : ∀ᵐ y ∂ν, ∀ s₁ s₂ : Fin d,
      ∑ r : Fin d, conj (U r s₁ y) * U r s₂ y = if s₁ = s₂ then (1 : ℂ) else 0 := by
    filter_upwards [ae_all_iff.mpr fun r₁ => ae_all_iff.mpr fun r₂ => hrow r₁ r₂] with y hy
    let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun r s => U r s y)
    have hMM : M * M.conjTranspose = 1 := by
      ext r₁ r₂
      simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hy r₁ r₂
    have hM'M : M.conjTranspose * M = 1 := by
      have hsurj : Function.Surjective M.mulVecLin := fun v =>
        ⟨M.conjTranspose.mulVec v, by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]⟩
      have hinj : Function.Injective M.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
      ext s₁ s₂
      have hvec : (M.conjTranspose * M).mulVec (Pi.single s₂ 1) =
          (1 : Matrix (Fin d) (Fin d) ℂ).mulVec (Pi.single s₂ 1) := by
        apply hinj
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMM,
          Matrix.one_mul, Matrix.mul_one]
      simpa [Matrix.mulVec_single] using congrFun hvec s₁
    intro s₁ s₂
    have := congrArg (fun N : Matrix (Fin d) (Fin d) ℂ => N s₁ s₂) hM'M
    simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  refine ⟨hcol, fun r => ?_⟩
  have hback : e r =ᵐ[ν] fun y => ∑ s : Fin d, conj (U s r y) * e s (S y) := by
    filter_upwards [hcol, ae_all_iff.mpr hinv] with y hyc hyi
    symm
    calc ∑ s : Fin d, conj (U s r y) * e s (S y)
        = ∑ s : Fin d, conj (U s r y) * ∑ t : Fin d, U s t y * e t y :=
          Finset.sum_congr rfl fun s _ => by rw [show e s (S y) = _ from hyi s]
      _ = ∑ s : Fin d, ∑ t : Fin d, (conj (U s r y) * U s t y) * e t y :=
          Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = ∑ t : Fin d, (∑ s : Fin d, conj (U s r y) * U s t y) * e t y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ t : Fin d, (if r = t then (1 : ℂ) else 0) * e t y :=
          Finset.sum_congr rfl fun t _ => by rw [hyc r t]
      _ = e r y := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro t _ htr; simp [Ne.symm htr]
          · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  have hcomp := (mp_symm hS).quasiMeasurePreserving.ae_eq_comp hback
  filter_upwards [hcomp] with y hy
  simpa using hy

/-- **Lemma A.3(1)** (Bounded fiberwise orthonormal basis for a finite-rank invariant submodule):
every closed `S`-invariant `L^∞(A)`-submodule `M ⊆ L^2(Y, ν)` of finite fiber rank over an ergodic
invertible standard system `(Y, ν, S)` admits a finite rank `d ≥ 0` and measurable functions
`e_1, ..., e_d ∈ M` satisfying `E(e_r conj(e_s) | A) = δ_{r,s}` a.e., `∑ |e_r(y)|^2 = d` a.e.,
and spanning every `f ∈ M` via `f = ∑_r E(f conj(e_r) | A) * e_r` a.e. -/
theorem lem_A_3_part1
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (A B : SubSigma Y) (M : Set (Y → ℂ)) (hM : IsFiniteRankModule ν S A B M) :
    ∃ (d : ℕ) (e : Fin d → Y → ℂ),
      (∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ Measurable (e r) ∧ MemLp (e r) ⊤ ν) ∧
      (∀ r s, ν[fun y => e r y * conj (e s y) | A.ms] =ᵐ[ν]
        fun _ => if r = s then (1 : ℂ) else 0) ∧
      (∀ᵐ y ∂ν, ∑ r : Fin d, ‖e r y‖ ^ 2 = (d : ℝ)) ∧
      (∀ r, (e r ∘ S) =ᵐ[ν] fun y =>
        ∑ s : Fin d, (ν[fun y' => (e r (S y')) * conj (e s y') | A.ms]) y * e s y) ∧
      (∀ f ∈ M, f =ᵐ[ν] fun y => ∑ r : Fin d, (ν[fun y' => f y' * conj (e r y') | A.ms]) y * e r y) := by
  rcases hM with ⟨hAinv, hBinv, hAB, hM_mem, hM_S, hM_add, hM_mul, d₀, h₀, hh₀_mem, hh₀_span⟩
  -- Replace each generator `h₀ r` by a strictly `B.ms`-measurable representative `h r`.
  let h : Fin d₀ → Y → ℂ := fun r => (hM_mem (h₀ r) (hh₀_mem r)).1.mk (h₀ r)
  have hh_ae : ∀ r, h₀ r =ᵐ[ν] h r := fun r => (hM_mem (h₀ r) (hh₀_mem r)).1.ae_eq_mk
  have hh : ∀ r, Measurable[B.ms] (h r) ∧ MemLp (h r) 2 ν := fun r =>
    ⟨(hM_mem (h₀ r) (hh₀_mem r)).1.stronglyMeasurable_mk.measurable,
      (hM_mem (h₀ r) (hh₀_mem r)).2.ae_eq (hh_ae r)⟩
  -- Run sequential conditional Gram--Schmidt on `h`.
  obtain ⟨v, P, hv, hP, horth, hspan_h, hspan_v⟩ := condGS_build hAB h hh d₀ le_rfl
  -- Note `v k = 0` a.e. off `P k`.
  have hv_zero_off : ∀ k : Fin d₀, ∀ᵐ y ∂ν, y ∉ P k → v k y = 0 := by
    intro k
    have hkk := horth k k; simp only [↓reduceIte] at hkk
    have hsq : (fun y => v k y * conj (v k y)) = fun y => ((‖v k y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; exact mul_conj_eq_norm_sq _
    rw [hsq] at hkk
    have hvsq : Integrable (fun y => ‖v k y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (hv k).2.aestronglyMeasurable).mp (hv k).2
    have hofR := condExp_ofReal A.le hvsq
    have hint0 : ∫ y in (P k)ᶜ, ‖v k y‖ ^ 2 ∂ν = 0 := by
      rw [← setIntegral_condExp A.le hvsq (hP k).compl]
      have h0_ae : ∀ᵐ y ∂ν, y ∈ (P k)ᶜ → (ν[fun z => ‖v k z‖ ^ 2 | A.ms]) y = 0 := by
        filter_upwards [hofR, hkk] with y hy1 hy2 hyc
        have : ((ν[fun z => ‖v k z‖ ^ 2 | A.ms]) y : ℂ) = 0 := by
          rw [hy1.trans hy2, Set.indicator_of_notMem hyc]
        exact Complex.ofReal_injective this
      rw [setIntegral_congr_ae (A.le _ (hP k).compl) h0_ae, integral_zero]
    have hae0 : ∀ᵐ y ∂(ν.restrict (P k)ᶜ), ‖v k y‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hvsq.integrableOn).mp hint0
    rw [ae_restrict_iff' (A.le _ (hP k).compl)] at hae0
    filter_upwards [hae0] with y hy hyc
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hyc))
  -- Every `f ∈ M` is spanned by `v` over `A.ms`-measurable coefficients.
  have hM_span_v : ∀ f ∈ M, ∃ c : Fin d₀ → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
      f =ᵐ[ν] fun y => ∑ k : Fin d₀, c k y * v k y := by
    intro f hf
    obtain ⟨b, hb_m, hb_eq⟩ := hh₀_span f hf
    choose a ha_m ha_eq using hspan_h
    refine ⟨fun k y => ∑ r : Fin d₀, b r y * a r k y,
      fun k => Finset.measurable_sum Finset.univ fun r _ => (hb_m r).mul (ha_m r k), ?_⟩
    filter_upwards [hb_eq, ae_all_iff.mpr hh_ae, ae_all_iff.mpr ha_eq] with y hyb hyh hya
    calc f y = ∑ r : Fin d₀, b r y * h₀ r y := hyb
      _ = ∑ r : Fin d₀, b r y * h r y := Finset.sum_congr rfl fun r _ => by rw [hyh r]
      _ = ∑ r : Fin d₀, b r y * ∑ k : Fin d₀, a r k y * v k y :=
        Finset.sum_congr rfl fun r _ => by rw [hya r]
      _ = ∑ r : Fin d₀, ∑ k : Fin d₀, (b r y * a r k y) * v k y :=
        Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = ∑ k : Fin d₀, (∑ r : Fin d₀, b r y * a r k y) * v k y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  -- Hence every `v j ∘ S` is spanned by `v` over `A.ms`-measurable coefficients.
  have hvS_span : ∀ j : Fin d₀, ∃ c : Fin d₀ → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
      (v j ∘ S) =ᵐ[ν] fun y => ∑ k : Fin d₀, c k y * v k y := by
    intro j
    obtain ⟨a, ha_m, ha_eq⟩ := hspan_v j
    have hhS : ∀ i : Fin d₀, ∃ b : Fin d₀ → Y → ℂ, (∀ k, Measurable[A.ms] (b k)) ∧
        (h i ∘ S) =ᵐ[ν] fun y => ∑ k : Fin d₀, b k y * v k y := by
      intro i
      obtain ⟨b, hb_m, hb_eq⟩ := hM_span_v (h₀ i ∘ S) (hM_S (h₀ i) (hh₀_mem i)).1
      refine ⟨b, hb_m, ?_⟩
      exact (hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (hh_ae i).symm).trans hb_eq
    choose b hb_m hb_eq using hhS
    have hS_A : @Measurable Y Y A.ms A.ms S := isInvFactor_measurable hAinv
    refine ⟨fun k y => ∑ i : Fin d₀, a i (S y) * b i k y,
      fun k => Finset.measurable_sum Finset.univ fun i _ => ((ha_m i).comp hS_A).mul (hb_m i k), ?_⟩
    have ha_comp := hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp ha_eq
    filter_upwards [ha_comp, ae_all_iff.mpr hb_eq] with y hya hyb
    change v j (S y) = _
    calc v j (S y) = ∑ i : Fin d₀, a i (S y) * h i (S y) := hya
      _ = ∑ i : Fin d₀, a i (S y) * ∑ k : Fin d₀, b i k y * v k y :=
        Finset.sum_congr rfl fun i _ => by rw [show h i (S y) = _ from hyb i]
      _ = ∑ i : Fin d₀, ∑ k : Fin d₀, (a i (S y) * b i k y) * v k y :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = ∑ k : Fin d₀, (∑ i : Fin d₀, a i (S y) * b i k y) * v k y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  -- Fiber rank `rk(y) := ∑ k, 1_{P k}(y)` is `S`-invariant (hence constant a.e. by ergodicity).
  let indP : Fin d₀ → Y → ℝ := fun k => (P k).indicator (fun _ => (1 : ℝ))
  let rk : Y → ℝ := fun y => ∑ k : Fin d₀, indP k y
  have hrk_m : Measurable rk :=
    Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.indicator (A.le _ (hP k))
  -- Show `rk (S y) ≤ rk y` a.e. via conditional Bessel on `W j k := E[(v j ∘ S) * conj(v k) | A]`.
  let W : Fin d₀ → Fin d₀ → Y → ℂ := fun j k => ν[fun y => v j (S y) * conj (v k y) | A.ms]
  have hW_m : ∀ j k, Measurable[A.ms] (W j k) := fun _ _ => stronglyMeasurable_condExp.measurable
  have hv_sq_cond : ∀ k : Fin d₀, ν[fun y => ‖v k y‖ ^ 2 | A.ms] =ᵐ[ν] indP k := by
    intro k
    have hkk := horth k k; simp only [↓reduceIte] at hkk
    have hsq : (fun y => v k y * conj (v k y)) = fun y => ((‖v k y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; exact mul_conj_eq_norm_sq _
    rw [hsq] at hkk
    have hofR := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
      (hv k).2.aestronglyMeasurable).mp (hv k).2)
    filter_upwards [hofR, hkk] with y hy1 hy2
    have hEq := hy1.trans hy2
    by_cases hy : y ∈ P k
    · simp only [indP, Set.indicator_of_mem hy] at hEq ⊢; exact Complex.ofReal_injective hEq
    · simp only [indP, Set.indicator_of_notMem hy] at hEq ⊢
      exact Complex.ofReal_injective (by simpa using hEq)
  have hW_bdd : ∀ j k, ∀ᵐ y ∂ν, ‖W j k y‖ ≤ 1 := by
    intro j k
    have hcs := condExp_cauchy_schwarz A.le ((hv j).2.comp_measurePreserving hS.toMeasurePreserving) (hv k).2
    have h1 : ν[fun y => ‖v j (S y)‖ ^ 2 | A.ms] =ᵐ[ν] fun y => indP j (S y) :=
      (dt_condExp_comp_invFactor hS.toMeasurePreserving hAinv
        ((memLp_two_iff_integrable_sq_norm (hv j).2.aestronglyMeasurable).mp (hv j).2)).trans
        (hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (hv_sq_cond j))
    filter_upwards [hcs, h1, hv_sq_cond k] with y hyc hy1 hy2
    simp only [Function.comp_apply] at hyc
    rw [hy1, hy2] at hyc
    have h1le : indP j (S y) ≤ 1 := by dsimp only [indP]; by_cases h : S y ∈ P j <;> simp [h]
    have h2le : indP k y ≤ 1 := by dsimp only [indP]; by_cases h : y ∈ P k <;> simp [h]
    have h1ge : 0 ≤ indP j (S y) := by dsimp only [indP]; by_cases h : S y ∈ P j <;> simp [h]
    have h2ge : 0 ≤ indP k y := by dsimp only [indP]; by_cases h : y ∈ P k <;> simp [h]
    nlinarith [norm_nonneg (W j k y)]
  have hW_top : ∀ j k, MemLp (W j k) ⊤ ν := fun j k =>
    memLp_top_of_bound ((hW_m j k).mono A.le le_rfl).aestronglyMeasurable 1 (hW_bdd j k)
  -- Express `v j ∘ S =ᵐ ∑ k, W j k * v k`!
  have hvS_W : ∀ j : Fin d₀, (v j ∘ S) =ᵐ[ν] fun y => ∑ k : Fin d₀, W j k y * v k y := by
    intro j
    obtain ⟨c, hc_m, hc_eq⟩ := hvS_span j
    -- Truncate `c` on `EN N` to identify `W j k =ᵐ c k * 1_{P k}`.
    let EN : ℕ → Set Y := fun N => ⋂ k : Fin d₀, { y | ‖c k y‖ ≤ (N : ℝ) }
    have hEN_m : ∀ N, MeasurableSet[A.ms] (EN N) := fun N =>
      MeasurableSet.iInter fun k => (continuous_norm.measurable.comp (hc_m k)) measurableSet_Iic
    have hW_eq_c : ∀ k : Fin d₀, W j k =ᵐ[ν] fun y => c k y * (P k).indicator (fun _ => (1 : ℂ)) y := by
      intro k
      have hN : ∀ N : ℕ, ∀ᵐ y ∂ν, y ∈ EN N →
          W j k y = c k y * (P k).indicator (fun _ => (1 : ℂ)) y := by
        intro N
        have h1 := condExp_mul_bdd_measurable_left A.le
          ((measurable_const : Measurable[A.ms] (fun _ : Y => (1 : ℂ))).indicator (hEN_m N))
          zero_le_one (fun y => by by_cases hy : y ∈ EN N <;> simp [hy])
          (integrable_mul_of_memLp_two ((hv j).2.comp_measurePreserving hS.toMeasurePreserving)
            (memLp_conj (hv k).2))
        have hcr_bdd : ∀ r : Fin d₀, ∀ y, ‖(EN N).indicator (c r) y‖ ≤ (N : ℝ) := by
          intro r y
          by_cases hy : y ∈ EN N
          · rw [Set.indicator_of_mem hy]; exact Set.mem_iInter.mp hy r
          · rw [Set.indicator_of_notMem hy, norm_zero]; exact Nat.cast_nonneg N
        have hcr_int : ∀ r : Fin d₀,
            Integrable (fun y => (EN N).indicator (c r) y * (v r y * conj (v k y))) ν := by
          intro r
          have hvv := integrable_mul_of_memLp_two (hv r).2 (memLp_conj (hv k).2)
          refine (hvv.norm.const_mul (N : ℝ)).mono'
            ((((hc_m r).indicator (hEN_m N)).mono A.le le_rfl).aestronglyMeasurable.mul
              hvv.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hcr_bdd r y) (norm_nonneg _)
        have hprod_ae : (fun y => (EN N).indicator (fun _ => (1 : ℂ)) y * (v j (S y) * conj (v k y))) =ᵐ[ν]
            ∑ r : Fin d₀, (fun y => (EN N).indicator (c r) y * (v r y * conj (v k y))) := by
          filter_upwards [hc_eq] with y hy
          simp only [Finset.sum_apply]
          by_cases hyE : y ∈ EN N
          · simp only [Set.indicator_of_mem hyE, one_mul, show v j (S y) = _ from hy,
              Finset.sum_mul, mul_assoc]
          · simp [hyE]
        have h2 : ν[fun y => (EN N).indicator (fun _ => (1 : ℂ)) y * (v j (S y) * conj (v k y)) | A.ms] =ᵐ[ν]
            ν[∑ r : Fin d₀, (fun y => (EN N).indicator (c r) y * (v r y * conj (v k y))) | A.ms] :=
          condExp_congr_ae hprod_ae
        have h3 := condExp_finset_sum_ae A.le Finset.univ (fun r _ => hcr_int r)
        have h4 : ∀ r : Fin d₀,
            ν[fun y => (EN N).indicator (c r) y * (v r y * conj (v k y)) | A.ms] =ᵐ[ν]
            fun y => (EN N).indicator (c r) y *
              (if r = k then (P r).indicator (fun _ => (1 : ℂ)) y else 0) := by
          intro r
          have hp := condExp_mul_bdd_measurable_left A.le ((hc_m r).indicator (hEN_m N))
            (Nat.cast_nonneg N) (hcr_bdd r)
            (integrable_mul_of_memLp_two (hv r).2 (memLp_conj (hv k).2))
          filter_upwards [hp, horth r k] with y hyp hyo
          rw [hyp, hyo]
        filter_upwards [h1, h2, h3, ae_all_iff.mpr h4] with y hy1 hy2 hy3 hy4 hyE
        have hL : W j k y = (ν[fun z => (EN N).indicator (fun _ => (1 : ℂ)) z *
            (v j (S z) * conj (v k z)) | A.ms]) y := by simpa [W, hyE] using hy1.symm
        rw [hL, hy2, hy3]
        simp only [Finset.sum_apply]
        calc ∑ r : Fin d₀, (ν[fun z => (EN N).indicator (c r) z * (v r z * conj (v k z)) | A.ms]) y
            = ∑ r : Fin d₀, (EN N).indicator (c r) y *
                (if r = k then (P r).indicator (fun _ => (1 : ℂ)) y else 0) :=
              Finset.sum_congr rfl fun r _ => hy4 r
          _ = (EN N).indicator (c k) y * (P k).indicator (fun _ => (1 : ℂ)) y := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro r _ hrk; simp [hrk]
              · intro hnot; exact (hnot (Finset.mem_univ k)).elim
          _ = c k y * (P k).indicator (fun _ => (1 : ℂ)) y := by rw [Set.indicator_of_mem hyE]
      filter_upwards [ae_all_iff.mpr hN] with y hy
      obtain ⟨N, hN_le⟩ := exists_nat_ge (Finset.univ.sup' ⟨k, Finset.mem_univ k⟩
        (fun r : Fin d₀ => ‖c r y‖))
      exact hy N (Set.mem_iInter.mpr fun r =>
        le_trans (Finset.le_sup' (fun r : Fin d₀ => ‖c r y‖) (Finset.mem_univ r)) hN_le)
    filter_upwards [hc_eq, ae_all_iff.mpr hW_eq_c, ae_all_iff.mpr hv_zero_off] with y hyc hyW hyv0
    change v j (S y) = _
    rw [show v j (S y) = _ from hyc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hyW k]
    by_cases hyP : y ∈ P k
    · simp [hyP]
    · simp [hyP, hyv0 k hyP]
  -- Row identity: `indP j (S y) = ∑ k, ‖W j k y‖^2` a.e.
  have hrow_W : ∀ j : Fin d₀, ∀ᵐ y ∂ν, indP j (S y) = ∑ k : Fin d₀, ‖W j k y‖ ^ 2 := by
    intro j
    have hLHS : ν[fun y => v j (S y) * conj (v j (S y)) | A.ms] =ᵐ[ν]
        fun y => ((indP j (S y) : ℝ) : ℂ) := by
      have hc := dt_condExp_comp_invFactor hS.toMeasurePreserving hAinv
        (integrable_mul_of_memLp_two (hv j).2 (memLp_conj (hv j).2))
      have hjj := horth j j; simp only [↓reduceIte] at hjj
      have hjj' : ν[fun y => v j y * conj (v j y) | A.ms] =ᵐ[ν] fun y => ((indP j y : ℝ) : ℂ) := by
        filter_upwards [hjj] with y hy
        rw [hy]; dsimp only [indP]; by_cases h : y ∈ P j <;> simp [h]
      exact hc.trans (hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hjj')
    have hprod_ae : (fun y => v j (S y) * conj (v j (S y))) =ᵐ[ν]
        ∑ k : Fin d₀, ∑ l : Fin d₀,
          (fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y))) := by
      filter_upwards [hvS_W j] with y hy
      simp only [Finset.sum_apply]
      rw [show v j (S y) = _ from hy, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by simp [map_mul]; ring
    have hterm_int : ∀ k l : Fin d₀,
        Integrable (fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y))) ν := fun k l =>
      (integrable_mul_of_memLp_two
        (memLp_two_mul_of_top (hW_top j k) (hv k).2)
        (memLp_two_mul_of_top (memLp_conj (hW_top j l)) (memLp_conj (hv l).2))).congr
        (ae_of_all _ fun y => by ring)
    have h1 : ν[fun y => v j (S y) * conj (v j (S y)) | A.ms] =ᵐ[ν]
        ν[∑ k : Fin d₀, ∑ l : Fin d₀,
          (fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y))) | A.ms] :=
      condExp_congr_ae hprod_ae
    have h2 := condExp_finset_sum_ae A.le Finset.univ
      (fun k _ => integrable_finset_sum' Finset.univ fun l _ => hterm_int k l)
    have h3 : ∀ k : Fin d₀,
        ν[∑ l : Fin d₀, (fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y))) | A.ms] =ᵐ[ν]
        ∑ l : Fin d₀, ν[fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y)) | A.ms] :=
      fun k => condExp_finset_sum_ae A.le Finset.univ (fun l _ => hterm_int k l)
    have h4 : ∀ k l : Fin d₀,
        ν[fun y => (W j k y * conj (W j l y)) * (v k y * conj (v l y)) | A.ms] =ᵐ[ν]
        fun y => (W j k y * conj (W j l y)) *
          (if k = l then (P k).indicator (fun _ => (1 : ℂ)) y else 0) := by
      intro k l
      have hp := condExp_mul_measurable_left A.le
        ((hW_m j k).mul (Complex.continuous_conj.measurable.comp (hW_m j l)))
        (hterm_int k l) (integrable_mul_of_memLp_two (hv k).2 (memLp_conj (hv l).2))
      filter_upwards [hp, horth k l] with y hyp hyo
      simp only [Pi.mul_apply, Function.comp_apply] at hyp
      rw [hyp, hyo]
    -- Also `W j k = 0` a.e. off `P k`.
    have hW_off : ∀ k : Fin d₀, ∀ᵐ y ∂ν, y ∉ P k → W j k y = 0 := by
      intro k
      have hcs := condExp_cauchy_schwarz A.le
        ((hv j).2.comp_measurePreserving hS.toMeasurePreserving) (hv k).2
      filter_upwards [hcs, hv_sq_cond k] with y hyc hy2 hyP
      rw [hy2] at hyc
      simp only [indP, Set.indicator_of_notMem hyP, mul_zero] at hyc
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hyc (sq_nonneg _)))
    filter_upwards [hLHS, h1, h2, ae_all_iff.mpr h3,
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => h4 k l,
      ae_all_iff.mpr hW_off] with y hyL hy1 hy2 hy3 hy4 hyoff
    apply Complex.ofReal_injective
    rw [← hyL, hy1, hy2]
    simp only [Finset.sum_apply, Complex.ofReal_sum]
    calc ∑ k : Fin d₀,
          (ν[∑ l : Fin d₀, (fun z => (W j k z * conj (W j l z)) *
            (v k z * conj (v l z))) | A.ms]) y
        = ∑ k : Fin d₀, ∑ l : Fin d₀,
            (W j k y * conj (W j l y)) *
              (if k = l then (P k).indicator (fun _ => (1 : ℂ)) y else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h3k := hy3 k; simp only [Finset.sum_apply] at h3k
          rw [h3k]
          exact Finset.sum_congr rfl fun l _ => hy4 k l
      _ = ∑ k : Fin d₀, (W j k y * conj (W j k y)) * (P k).indicator (fun _ => (1 : ℂ)) y := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hnot; exact (hnot (Finset.mem_univ k)).elim
      _ = ∑ k : Fin d₀, ((‖W j k y‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_conj_eq_norm_sq]
          by_cases hyP : y ∈ P k
          · simp [hyP]
          · simp [hyP, hyoff k hyP]
  -- Column Bessel inequality: `∑ j, ‖W j k y‖^2 ≤ indP k y` a.e.
  have hcol_W : ∀ k : Fin d₀, ∀ᵐ y ∂ν, ∑ j : Fin d₀, ‖W j k y‖ ^ 2 ≤ indP k y := by
    intro k
    let rem : Y → ℂ := fun y => v k y - ∑ j : Fin d₀, conj (W j k y) * v j (S y)
    have hrem2 : MemLp rem 2 ν :=
      (hv k).2.sub (memLp_finset_sum Finset.univ fun j _ =>
        memLp_two_mul_of_top (memLp_conj (hW_top j k))
          ((hv j).2.comp_measurePreserving hS.toMeasurePreserving))
    have hnn : 0 ≤ᵐ[ν] ν[fun y => ‖rem y‖ ^ 2 | A.ms] :=
      condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    have hrem_sq : Integrable (fun y => ‖rem y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm hrem2.aestronglyMeasurable).mp hrem2
    -- Compute `ν[rem * conj rem | A.ms]`!
    have hW_offS : ∀ j : Fin d₀, ∀ᵐ y ∂ν, S y ∉ P j → W j k y = 0 := by
      intro j
      have hcs := condExp_cauchy_schwarz A.le
        ((hv j).2.comp_measurePreserving hS.toMeasurePreserving) (hv k).2
      have h1 : ν[fun y => ‖v j (S y)‖ ^ 2 | A.ms] =ᵐ[ν] fun y => indP j (S y) :=
        (dt_condExp_comp_invFactor hS.toMeasurePreserving hAinv
          ((memLp_two_iff_integrable_sq_norm (hv j).2.aestronglyMeasurable).mp (hv j).2)).trans
          (hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (hv_sq_cond j))
      filter_upwards [hcs, h1] with y hyc hy1 hyP
      simp only [Function.comp_apply] at hyc
      rw [hy1] at hyc
      simp only [indP, Set.indicator_of_notMem hyP, zero_mul] at hyc
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hyc (sq_nonneg _)))
    have horthS : ∀ j₁ j₂ : Fin d₀,
        ν[fun y => v j₁ (S y) * conj (v j₂ (S y)) | A.ms] =ᵐ[ν]
        fun y => if j₁ = j₂ then (P j₁).indicator (fun _ => (1 : ℂ)) (S y) else 0 := by
      intro j₁ j₂
      exact (dt_condExp_comp_invFactor hS.toMeasurePreserving hAinv
        (integrable_mul_of_memLp_two (hv j₁).2 (memLp_conj (hv j₂).2))).trans
        (hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp (horth j₁ j₂))
    have hcross1 : ∀ j : Fin d₀,
        ν[fun y => W j k y * (v k y * conj (v j (S y))) | A.ms] =ᵐ[ν]
        fun y => ((‖W j k y‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      have hint : Integrable (fun y => W j k y * (v k y * conj (v j (S y)))) ν :=
        (integrable_mul_of_memLp_two (memLp_two_mul_of_top (hW_top j k) (hv k).2)
          (memLp_conj ((hv j).2.comp_measurePreserving hS.toMeasurePreserving))).congr
          (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
      have hp := condExp_mul_measurable_left A.le (hW_m j k) hint
        (integrable_mul_of_memLp_two (hv k).2
          (memLp_conj ((hv j).2.comp_measurePreserving hS.toMeasurePreserving)))
      have hconj := (condExp_conj A.le (integrable_mul_of_memLp_two
        ((hv j).2.comp_measurePreserving hS.toMeasurePreserving) (memLp_conj (hv k).2))).symm
      have hswap : (fun y => conj ((v j ∘ S) y * conj (v k y))) =
          fun y => v k y * conj (v j (S y)) := by funext y; simp [map_mul, mul_comm]
      rw [hswap] at hconj
      filter_upwards [hp, hconj] with y hyp hyc
      simp only [Function.comp_apply] at hyc
      rw [hyp, hyc, mul_conj_eq_norm_sq]
    have hcross2 : ∀ j : Fin d₀,
        ν[fun y => conj (W j k y) * (v j (S y) * conj (v k y)) | A.ms] =ᵐ[ν]
        fun y => ((‖W j k y‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      have hint : Integrable (fun y => conj (W j k y) * (v j (S y) * conj (v k y))) ν :=
        (integrable_mul_of_memLp_two
          (memLp_two_mul_of_top (memLp_conj (hW_top j k))
            ((hv j).2.comp_measurePreserving hS.toMeasurePreserving))
          (memLp_conj (hv k).2)).congr (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
      have hp := condExp_mul_measurable_left A.le
        (Complex.continuous_conj.measurable.comp (hW_m j k)) hint
        (integrable_mul_of_memLp_two
          ((hv j).2.comp_measurePreserving hS.toMeasurePreserving) (memLp_conj (hv k).2))
      filter_upwards [hp] with y hyp
      simp only [Function.comp_apply] at hyp
      rw [hyp, mul_comm, mul_conj_eq_norm_sq]
    have hquad : ∀ j₁ j₂ : Fin d₀,
        ν[fun y => (conj (W j₁ k y) * W j₂ k y) * (v j₁ (S y) * conj (v j₂ (S y))) | A.ms] =ᵐ[ν]
        fun y => if j₁ = j₂ then ((‖W j₁ k y‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j₁ j₂
      have hint : Integrable (fun y => (conj (W j₁ k y) * W j₂ k y) *
          (v j₁ (S y) * conj (v j₂ (S y)))) ν :=
        (integrable_mul_of_memLp_two
          (memLp_two_mul_of_top (memLp_conj (hW_top j₁ k))
            ((hv j₁).2.comp_measurePreserving hS.toMeasurePreserving))
          (memLp_two_mul_of_top (hW_top j₂ k)
            (memLp_conj ((hv j₂).2.comp_measurePreserving hS.toMeasurePreserving)))).congr
          (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
      have hp := condExp_mul_measurable_left A.le
        ((Complex.continuous_conj.measurable.comp (hW_m j₁ k)).mul (hW_m j₂ k)) hint
        (integrable_mul_of_memLp_two
          ((hv j₁).2.comp_measurePreserving hS.toMeasurePreserving)
          (memLp_conj ((hv j₂).2.comp_measurePreserving hS.toMeasurePreserving)))
      filter_upwards [hp, horthS j₁ j₂, hW_offS j₁] with y hyp hyo hyoff
      simp only [Pi.mul_apply, Function.comp_apply] at hyp
      rw [hyp, hyo]
      split_ifs with heq
      · subst heq
        rw [mul_comm (conj _), mul_conj_eq_norm_sq]
        by_cases hyP : S y ∈ P j₁
        · simp [hyP]
        · simp [hyP, hyoff hyP]
      · simp
    have hfun : (fun y => ((‖rem y‖ ^ 2 : ℝ) : ℂ)) =
        (((fun y => v k y * conj (v k y)) -
          ∑ j : Fin d₀, (fun y => W j k y * (v k y * conj (v j (S y))))) -
          ∑ j : Fin d₀, (fun y => conj (W j k y) * (v j (S y) * conj (v k y)))) +
          ∑ j₁ : Fin d₀, ∑ j₂ : Fin d₀,
            (fun y => (conj (W j₁ k y) * W j₂ k y) * (v j₁ (S y) * conj (v j₂ (S y)))) := by
      funext y
      rw [← mul_conj_eq_norm_sq (rem y)]
      simp only [rem, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, map_mul,
        Complex.conj_conj, sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul]
      have h1 : ∑ j : Fin d₀, v k y * (W j k y * conj (v j (S y))) =
          ∑ j : Fin d₀, W j k y * (v k y * conj (v j (S y))) :=
        Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin d₀, conj (W j k y) * v j (S y) * conj (v k y) =
          ∑ j : Fin d₀, conj (W j k y) * (v j (S y) * conj (v k y)) :=
        Finset.sum_congr rfl fun j _ => by ring
      have h3 : ∑ j₂ : Fin d₀, ∑ j₁ : Fin d₀,
          conj (W j₁ k y) * v j₁ (S y) * (W j₂ k y * conj (v j₂ (S y))) =
          ∑ j₁ : Fin d₀, ∑ j₂ : Fin d₀,
            conj (W j₁ k y) * W j₂ k y * (v j₁ (S y) * conj (v j₂ (S y))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
      rw [Finset.sum_sub_distrib, h1, h2, h3]; ring
    have hi0 := integrable_mul_of_memLp_two (hv k).2 (memLp_conj (hv k).2)
    have hi1 : ∀ j : Fin d₀, Integrable (fun y => W j k y * (v k y * conj (v j (S y)))) ν :=
      fun j => (integrable_mul_of_memLp_two (memLp_two_mul_of_top (hW_top j k) (hv k).2)
        (memLp_conj ((hv j).2.comp_measurePreserving hS.toMeasurePreserving))).congr
        (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
    have hi2 : ∀ j : Fin d₀, Integrable (fun y => conj (W j k y) * (v j (S y) * conj (v k y))) ν :=
      fun j => (integrable_mul_of_memLp_two
        (memLp_two_mul_of_top (memLp_conj (hW_top j k))
          ((hv j).2.comp_measurePreserving hS.toMeasurePreserving))
        (memLp_conj (hv k).2)).congr (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
    have hi3 : ∀ j₁ j₂ : Fin d₀,
        Integrable (fun y => (conj (W j₁ k y) * W j₂ k y) * (v j₁ (S y) * conj (v j₂ (S y)))) ν :=
      fun j₁ j₂ => (integrable_mul_of_memLp_two
        (memLp_two_mul_of_top (memLp_conj (hW_top j₁ k))
          ((hv j₁).2.comp_measurePreserving hS.toMeasurePreserving))
        (memLp_two_mul_of_top (hW_top j₂ k)
          (memLp_conj ((hv j₂).2.comp_measurePreserving hS.toMeasurePreserving)))).congr
        (ae_of_all _ fun y => by simp only [Function.comp_apply]; ring)
    have hofR := condExp_ofReal A.le hrem_sq
    rw [hfun] at hofR
    have ha1 := condExp_add
      ((hi0.sub (integrable_finset_sum' Finset.univ fun j _ => hi1 j)).sub
        (integrable_finset_sum' Finset.univ fun j _ => hi2 j))
      (integrable_finset_sum' Finset.univ fun j₁ _ =>
        integrable_finset_sum' Finset.univ fun j₂ _ => hi3 j₁ j₂) A.ms
    have ha2 := condExp_sub
      (hi0.sub (integrable_finset_sum' Finset.univ fun j _ => hi1 j))
      (integrable_finset_sum' Finset.univ fun j _ => hi2 j) A.ms
    have ha3 := condExp_sub hi0 (integrable_finset_sum' Finset.univ fun j _ => hi1 j) A.ms
    have hs1 := condExp_finset_sum_ae A.le Finset.univ (fun j _ => hi1 j)
    have hs2 := condExp_finset_sum_ae A.le Finset.univ (fun j _ => hi2 j)
    have hs3 := condExp_finset_sum_ae A.le Finset.univ
      (fun j₁ _ => integrable_finset_sum' Finset.univ fun j₂ _ => hi3 j₁ j₂)
    have hs4 : ∀ j₁ : Fin d₀,
        ν[∑ j₂ : Fin d₀, (fun y => (conj (W j₁ k y) * W j₂ k y) *
          (v j₁ (S y) * conj (v j₂ (S y)))) | A.ms] =ᵐ[ν]
        ∑ j₂ : Fin d₀, ν[fun y => (conj (W j₁ k y) * W j₂ k y) *
          (v j₁ (S y) * conj (v j₂ (S y))) | A.ms] :=
      fun j₁ => condExp_finset_sum_ae A.le Finset.univ (fun j₂ _ => hi3 j₁ j₂)
    have hkk := horth k k; simp only [↓reduceIte] at hkk
    filter_upwards [hnn, hofR, ha1, ha2, ha3, hs1, hs2, hs3, ae_all_iff.mpr hs4,
      hkk, ae_all_iff.mpr hcross1, ae_all_iff.mpr hcross2,
      ae_all_iff.mpr fun j₁ => ae_all_iff.mpr fun j₂ => hquad j₁ j₂]
      with y hynn hyR hya1 hya2 hya3 hys1 hys2 hys3 hys4 hykk hyc1 hyc2 hyq
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hynn hya1 hya2 hya3 hys1 hys2 hys3
    have hsum3 : ∑ j₁ : Fin d₀, (ν[∑ j₂ : Fin d₀, (fun z => (conj (W j₁ k z) * W j₂ k z) *
        (v j₁ (S z) * conj (v j₂ (S z)))) | A.ms]) y =
        ∑ j : Fin d₀, ((‖W j k y‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      have h4j := hys4 j₁; simp only [Finset.sum_apply] at h4j
      rw [h4j]
      calc ∑ j₂ : Fin d₀, (ν[fun z => (conj (W j₁ k z) * W j₂ k z) *
              (v j₁ (S z) * conj (v j₂ (S z))) | A.ms]) y
          = ∑ j₂ : Fin d₀, if j₁ = j₂ then ((‖W j₁ k y‖ ^ 2 : ℝ) : ℂ) else 0 :=
            Finset.sum_congr rfl fun j₂ _ => hyq j₁ j₂
        _ = ((‖W j₁ k y‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro j₂ _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
    have hcomb : ((ν[fun z => ‖rem z‖ ^ 2 | A.ms]) y : ℂ) =
        ((indP k y - ∑ j : Fin d₀, ‖W j k y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hyR, hya1, hya2, hya3, hys1, hys2, hys3, hsum3, hykk]
      have hc1 : ∑ j : Fin d₀, (ν[fun z => W j k z * (v k z * conj (v j (S z))) | A.ms]) y =
          ∑ j : Fin d₀, ((‖W j k y‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun j _ => hyc1 j
      have hc2 : ∑ j : Fin d₀, (ν[fun z => conj (W j k z) * (v j (S z) * conj (v k z)) | A.ms]) y =
          ∑ j : Fin d₀, ((‖W j k y‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun j _ => hyc2 j
      have hind_eq : (P k).indicator (fun _ => (1 : ℂ)) y = ((indP k y : ℝ) : ℂ) := by
        dsimp only [indP]; by_cases hyP : y ∈ P k <;> simp [hyP]
      rw [hc1, hc2, hind_eq]
      push_cast; ring
    have hre := Complex.ofReal_injective hcomb
    linarith
  -- Deduce `rk (S y) ≤ rk y` a.e., hence `rk (S y) = rk y` a.e., hence `rk` is constant `d` a.e.!
  have hrk_le : ∀ᵐ y ∂ν, rk (S y) ≤ rk y := by
    filter_upwards [ae_all_iff.mpr hrow_W, ae_all_iff.mpr hcol_W] with y hyr hyc
    calc rk (S y) = ∑ j : Fin d₀, indP j (S y) := rfl
      _ = ∑ j : Fin d₀, ∑ k : Fin d₀, ‖W j k y‖ ^ 2 := Finset.sum_congr rfl fun j _ => hyr j
      _ = ∑ k : Fin d₀, ∑ j : Fin d₀, ‖W j k y‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : Fin d₀, indP k y := Finset.sum_le_sum fun k _ => hyc k
      _ = rk y := rfl
  have hrk_int : Integrable rk ν :=
    integrable_finset_sum Finset.univ fun k _ =>
      (integrable_const (1 : ℝ)).indicator (A.le _ (hP k))
  have hrk_inv : (rk ∘ S) =ᵐ[ν] rk := by
    have hrkS_int : Integrable (fun y => rk (S y)) ν := integrable_comp_mp hS.toMeasurePreserving hrk_int
    have hrkS_eq : ∫ y, rk (S y) ∂ν = ∫ y, rk y ∂ν := by
      have := hS.toMeasurePreserving.setIntegral_preimage_emb S.measurableEmbedding rk Set.univ
      simpa [Measure.restrict_univ] using this
    have hdiff0 : ∫ y, (rk y - rk (S y)) ∂ν = 0 := by
      rw [integral_sub hrk_int hrkS_int, hrkS_eq, sub_self]
    have hae0 : ∀ᵐ y ∂ν, rk y - rk (S y) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [hrk_le] with y hy; change (0 : ℝ) ≤ rk y - rk (S y); linarith)
        (hrk_int.sub hrkS_int)).mp hdiff0
    filter_upwards [hae0] with y hy
    change rk (S y) = rk y; linarith
  obtain ⟨c_rk, hc_rk⟩ := ae_eq_const_of_ergodic hS hrk_m hrk_inv
  -- `rk y` is a natural number `((Sy y).card : ℝ)`, so `c_rk = (d : ℝ)` for some `d : ℕ`.
  classical
  let Sy : Y → Finset (Fin d₀) := fun y =>
    Finset.univ.filter fun k : Fin d₀ => y ∈ P k
  have hrk_card : ∀ y, rk y = ((Sy y).card : ℝ) := by
    intro y
    classical
    simp only [rk, indP, Sy, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hy : y ∈ P k <;> simp [hy]
  have hex_y : ∃ y, rk y = c_rk := by
    by_contra hne
    push_neg at hne
    have : ∀ᵐ _y ∂ν, False := by filter_upwards [hc_rk] with y hy; exact hne y hy
    exact absurd (ae_iff.mp this) (by simp)
  obtain ⟨y₀, hy₀⟩ := hex_y
  let d : ℕ := (Sy y₀).card
  have hcard_ae : ∀ᵐ y ∂ν, (Sy y).card = d := by
    filter_upwards [hc_rk] with y hy
    have : ((Sy y).card : ℝ) = (d : ℝ) := by rw [← hrk_card y, hy, ← hy₀, hrk_card y₀]
    exact Nat.cast_injective this
  -- Repackage `{v k | k ∈ Sy y}` into `e : Fin d → Y → ℂ` on the finite partition `A_set I := {y | Sy y = I}`.
  let fam : Finset (Finset (Fin d₀)) := Finset.univ.filter fun I : Finset (Fin d₀) => I.card = d
  let A_set : Finset (Fin d₀) → Set Y := fun I => { y | Sy y = I }
  have hA_set_eq : ∀ I : Finset (Fin d₀),
      A_set I = (⋂ k ∈ I, P k) ∩ (⋂ k ∈ Iᶜ, (P k)ᶜ) := by
    intro I
    classical
    ext y
    simp only [A_set, Sy, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_compl, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun k hk => (h k).mpr hk, fun k hk hy => hk ((h k).mp hy)⟩
    · rintro ⟨h1, h2⟩ k
      constructor
      · intro hy; by_contra hk; exact h2 k hk hy
      · intro hk; exact h1 k hk
  have hA_set_m : ∀ I, MeasurableSet[A.ms] (A_set I) := by
    intro I
    rw [hA_set_eq I]
    exact (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hP k).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hP k).compl)
  let e : Fin d → Y → ℂ := fun r y =>
    ∑ I ∈ fam.attach,
      (A_set I.1).indicator (fun y' => v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) y') y
  have he_mB : ∀ r, Measurable[B.ms] (e r) := fun r =>
    Finset.measurable_sum fam.attach fun I _ =>
      (hv _).1.indicator (hAB _ (hA_set_m I.1))
  have he_on : ∀ (I : Finset (Fin d₀)) (hI : I.card = d) (r : Fin d) (y : Y),
      y ∈ A_set I → e r y = v (I.orderEmbOfFin hI r) y := by
    intro I hI r y hy
    have hImem : I ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩
    dsimp only [e]
    rw [Finset.sum_eq_single ⟨I, hImem⟩]
    · simp [hy]
    · intro J _ hJI
      have hnot : y ∉ A_set J.1 := by
        intro hyJ
        have heq : J.1 = I := hyJ.symm.trans hy
        exact hJI (Subtype.ext heq)
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  have he2 : ∀ r, MemLp (e r) 2 ν := fun r =>
    memLp_finset_sum fam.attach fun I _ => (hv _).2.indicator (A.le _ (hA_set_m I.1)).nullMeasurableSet
  -- Check conditional orthonormality `ν[e r * conj (e s) | A.ms] =ᵐ δ_{r, s}`!
  have he_orth : ∀ r s : Fin d, ν[fun y => e r y * conj (e s y) | A.ms] =ᵐ[ν]
      fun _ => if r = s then (1 : ℂ) else 0 := by
    intro r s
    have hI_ae : ∀ (I : Finset (Fin d₀)) (hI : I.card = d), ∀ᵐ y ∂ν, y ∈ A_set I →
        (ν[fun z => e r z * conj (e s z) | A.ms]) y = if r = s then (1 : ℂ) else 0 := by
      intro I hI
      let kr := I.orderEmbOfFin hI r
      let ks := I.orderEmbOfFin hI s
      have h1 := condExp_mul_bdd_measurable_left A.le
        ((measurable_const : Measurable[A.ms] (fun _ : Y => (1 : ℂ))).indicator (hA_set_m I))
        zero_le_one (fun y => by by_cases hy : y ∈ A_set I <;> simp [hy])
        (integrable_mul_of_memLp_two (he2 r) (memLp_conj (he2 s)))
      have h2 := condExp_mul_bdd_measurable_left A.le
        ((measurable_const : Measurable[A.ms] (fun _ : Y => (1 : ℂ))).indicator (hA_set_m I))
        zero_le_one (fun y => by by_cases hy : y ∈ A_set I <;> simp [hy])
        (integrable_mul_of_memLp_two (hv kr).2 (memLp_conj (hv ks).2))
      have heq_prod : (fun y => (A_set I).indicator (fun _ => (1 : ℂ)) y * (e r y * conj (e s y))) =
          fun y => (A_set I).indicator (fun _ => (1 : ℂ)) y * (v kr y * conj (v ks y)) := by
        funext y
        by_cases hy : y ∈ A_set I
        · simp [hy, he_on I hI r y hy, he_on I hI s y hy, kr, ks]
        · simp [hy]
      rw [heq_prod] at h1
      filter_upwards [h1, h2, horth kr ks] with y hy1 hy2 hyo hyI
      have h3 : (ν[fun z => e r z * conj (e s z) | A.ms]) y =
          (ν[fun z => v kr z * conj (v ks z) | A.ms]) y := by
        have := hy1.symm.trans hy2
        simpa [hyI] using this
      rw [h3, hyo]
      have hinj : (kr = ks) ↔ (r = s) := (I.orderEmbOfFin hI).injective.eq_iff
      simp only [hinj]
      split_ifs with hrs
      · have hkr_mem : kr ∈ I := Finset.orderEmbOfFin_mem I hI r
        have hyP : y ∈ P kr := by
          have : kr ∈ Sy y := by rwa [show Sy y = I from hyI]
          classical
          exact (Finset.mem_filter.mp this).2
        simp [hyP]
      · rfl
    filter_upwards [hcard_ae, ae_all_iff.mpr fun I : { J : Finset (Fin d₀) // J ∈ fam } =>
      hI_ae I.1 (Finset.mem_filter.mp I.2).2] with y hyc hyI
    have hmem : Sy y ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩
    exact hyI ⟨Sy y, hmem⟩ rfl
  -- Any `A.ms`-measurable linear combination of `v` is an `A.ms`-measurable linear combination of `e`.
  have hv_to_e : ∀ (b : Fin d₀ → Y → ℂ), (∀ k, Measurable[A.ms] (b k)) →
      ∃ c : Fin d → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
        (fun y => ∑ k : Fin d₀, b k y * v k y) =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y := by
    intro b hb_m
    let c : Fin d → Y → ℂ := fun r y =>
      ∑ I ∈ fam.attach,
        (A_set I.1).indicator (fun y' => b (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) y') y
    refine ⟨c, fun r => Finset.measurable_sum fam.attach fun I _ =>
      (hb_m _).indicator (hA_set_m I.1), ?_⟩
    filter_upwards [hcard_ae, ae_all_iff.mpr hv_zero_off] with y hyc hyv0
    let I := Sy y
    have hI : I.card = d := hyc
    have hImem : I ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
    have hyI : y ∈ A_set I := rfl
    have hc_on : ∀ r : Fin d, c r y = b (I.orderEmbOfFin hI r) y := by
      intro r
      dsimp only [c]
      rw [Finset.sum_eq_single ⟨I, hImem⟩]
      · simp [hyI]
      · intro J _ hJI
        have hnot : y ∉ A_set J.1 := fun hyJ => hJI (Subtype.ext (hyJ.symm.trans hyI))
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    have hR : ∑ r : Fin d, c r y * e r y =
        ∑ r : Fin d, b (I.orderEmbOfFin hI r) y * v (I.orderEmbOfFin hI r) y :=
      Finset.sum_congr rfl fun r _ => by rw [hc_on r, he_on I hI r y hyI]
    rw [hR]
    have hL : ∑ k : Fin d₀, b k y * v k y = ∑ k ∈ I, b k y * v k y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun k _ hkI => ?_
      have hnotP : y ∉ P k := by
        classical
        intro hyP; exact hkI (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hyP⟩)
      rw [hyv0 k hnotP, mul_zero]
    rw [hL]
    symm
    refine Finset.sum_bij (fun (r : Fin d) _ => I.orderEmbOfFin hI r)
      (fun r _ => Finset.orderEmbOfFin_mem I hI r)
      (fun r₁ _ r₂ _ h => (I.orderEmbOfFin hI).injective h)
      (fun k hk => ?_) (fun _ _ => rfl)
    have hmem_range : k ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin]; exact hk
    obtain ⟨r, hr⟩ := hmem_range
    exact ⟨r, Finset.mem_univ r, hr⟩
  -- Deduce `e r ∘ S =ᵐ ∑ s, ν[(e r ∘ S) * conj (e s) | A.ms] * e s`!
  have he_inv : ∀ r : Fin d, (e r ∘ S) =ᵐ[ν] fun y =>
      ∑ s : Fin d, (ν[fun y' => (e r (S y')) * conj (e s y') | A.ms]) y * e s y := by
    intro r
    have hS_A : @Measurable Y Y A.ms A.ms S := isInvFactor_measurable hAinv
    choose b_v hb_m hb_eq using hvS_span
    let b : Fin d₀ → Y → ℂ := fun k y =>
      ∑ I ∈ fam.attach,
        (A_set I.1).indicator (fun z => b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y) (S y)
    have hb_meas : ∀ k, Measurable[A.ms] (b k) := fun k =>
      Finset.measurable_sum fam.attach fun I _ => by
        have hpre : MeasurableSet[A.ms] (S ⁻¹' A_set I.1) := hS_A (hA_set_m I.1)
        have heq_ind : (fun y => (A_set I.1).indicator
            (fun _ => b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y) (S y)) =
            (S ⁻¹' A_set I.1).indicator
              (fun y => b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y) := by
          funext y; by_cases hy : S y ∈ A_set I.1 <;> simp [hy]
        rw [heq_ind]
        exact (hb_m _ k).indicator hpre
    have heS_v : (e r ∘ S) =ᵐ[ν] fun y => ∑ k : Fin d₀, b k y * v k y := by
      filter_upwards [ae_all_iff.mpr hb_eq] with y hyb
      change e r (S y) = _
      dsimp only [e, b]
      calc ∑ I ∈ fam.attach,
            (A_set I.1).indicator (fun y' => v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) y') (S y)
          = ∑ I ∈ fam.attach,
              (A_set I.1).indicator
                (fun _ => ∑ k : Fin d₀, b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y * v k y)
                (S y) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hyI : S y ∈ A_set I.1
            · simp only [Set.indicator_of_mem hyI]
              exact hyb (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r)
            · simp [hyI]
        _ = ∑ I ∈ fam.attach, ∑ k : Fin d₀,
              (A_set I.1).indicator
                (fun _ => b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y) (S y) * v k y := by
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hyI : S y ∈ A_set I.1
            · simp [hyI]
            · simp [hyI]
        _ = ∑ k : Fin d₀,
              (∑ I ∈ fam.attach,
                (A_set I.1).indicator
                  (fun _ => b_v (I.1.orderEmbOfFin (Finset.mem_filter.mp I.2).2 r) k y) (S y)) * v k y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    obtain ⟨c, hc_m, hc_eq⟩ := hv_to_e b hb_meas
    have hspan_e : (e r ∘ S) =ᵐ[ν] fun y => ∑ s : Fin d, c s y * e s y := heS_v.trans hc_eq
    have hcoeff := condExp_coeff_of_expansion he2 he_orth
      ((he2 r).comp_measurePreserving hS.toMeasurePreserving) hc_m hspan_e
    filter_upwards [hspan_e, ae_all_iff.mpr hcoeff] with y hys hyc
    rw [hys]
    exact Finset.sum_congr rfl fun s _ => by
      have hs := hyc s
      simp only [Function.comp_apply] at hs
      rw [hs]
  -- Deduce `∑ r, ‖e r y‖^2 = d` a.e. using unitary `U` + ergodicity of `S`!
  have he_sum : ∀ᵐ y ∂ν, ∑ r : Fin d, ‖e r y‖ ^ 2 = (d : ℝ) := by
    let Φ : Y → ℝ := fun y => ∑ r : Fin d, ‖e r y‖ ^ 2
    have hΦ_m : Measurable Φ :=
      Finset.measurable_sum Finset.univ fun r _ =>
        (continuous_norm.measurable.comp ((he_mB r).mono B.le le_rfl)).pow_const 2
    have hunit := (fiber_basis_unitary_and_symm hS.toMeasurePreserving hAinv he2 he_orth he_inv).1
    have hΦ_inv : (Φ ∘ S) =ᵐ[ν] Φ := by
      filter_upwards [hunit, ae_all_iff.mpr he_inv] with y hyu hyi
      apply Complex.ofReal_injective
      change ((∑ r : Fin d, ‖e r (S y)‖ ^ 2 : ℝ) : ℂ) = ((∑ s : Fin d, ‖e s y‖ ^ 2 : ℝ) : ℂ)
      let U : Fin d → Fin d → ℂ := fun r s => (ν[fun y' => e r (S y') * conj (e s y') | A.ms]) y
      have h1 : ((∑ r : Fin d, ‖e r (S y)‖ ^ 2 : ℝ) : ℂ) =
          ∑ r : Fin d, (∑ s : Fin d, U r s * e s y) * conj (∑ t : Fin d, U r t * e t y) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_conj_eq_norm_sq, show e r (S y) = ∑ s, U r s * e s y from hyi r]
      rw [h1]
      calc ∑ r : Fin d, (∑ s : Fin d, U r s * e s y) * conj (∑ t : Fin d, U r t * e t y)
          = ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
              (U r s * conj (U r t)) * (e s y * conj (e t y)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by simp [map_mul]; ring
        _ = ∑ s : Fin d, ∑ t : Fin d,
              (∑ r : Fin d, U r s * conj (U r t)) * (e s y * conj (e t y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ s : Fin d, ∑ t : Fin d,
              (if s = t then (1 : ℂ) else 0) * (e s y * conj (e t y)) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
            have hconj := congrArg conj (hyu s t)
            rw [map_sum] at hconj
            have hsw : ∑ r : Fin d, U r s * conj (U r t) =
                ∑ r : Fin d, conj (conj (U r s) * U r t) :=
              Finset.sum_congr rfl fun r _ => by simp [map_mul]
            rw [hsw, hconj]
            split_ifs <;> simp
        _ = ∑ s : Fin d, e s y * conj (e s y) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [Ne.symm hts]
            · intro hnot; exact (hnot (Finset.mem_univ s)).elim
        _ = ((∑ s : Fin d, ‖e s y‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun s _ => mul_conj_eq_norm_sq (e s y)
    obtain ⟨cΦ, hcΦ⟩ := ae_eq_const_of_ergodic hS hΦ_m hΦ_inv
    have hΦ_int : ∫ y, Φ y ∂ν = (d : ℝ) := by
      have hint_r : ∀ r : Fin d, Integrable (fun y => ‖e r y‖ ^ 2) ν := fun r =>
        (memLp_two_iff_integrable_sq_norm (he2 r).aestronglyMeasurable).mp (he2 r)
      dsimp only [Φ]
      rw [integral_finset_sum Finset.univ fun r _ => hint_r r]
      have h1 : ∀ r : Fin d, ∫ y, ‖e r y‖ ^ 2 ∂ν = 1 := by
        intro r
        apply Complex.ofReal_injective
        change Complex.ofRealCLM (∫ y, ‖e r y‖ ^ 2 ∂ν) = (1 : ℂ)
        rw [← Complex.ofRealCLM.integral_comp_comm (hint_r r)]
        change ∫ y, ((‖e r y‖ ^ 2 : ℝ) : ℂ) ∂ν = (1 : ℂ)
        have hsq : (fun y => ((‖e r y‖ ^ 2 : ℝ) : ℂ)) = fun y => e r y * conj (e r y) := by
          funext y; exact (mul_conj_eq_norm_sq _).symm
        rw [hsq, ← integral_condExp_eq A.le (integrable_mul_of_memLp_two (he2 r) (memLp_conj (he2 r)))]
        have hrr := he_orth r r; simp only [↓reduceIte] at hrr
        rw [integral_congr_ae hrr, integral_const]
        simp [Measure.real, measure_univ]
      simp [h1]
    have hcΦ_eq : cΦ = (d : ℝ) := by
      have := integral_congr_ae hcΦ
      rw [hΦ_int, integral_const] at this
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at this
      exact this.symm
    filter_upwards [hcΦ] with y hy
    change Φ y = (d : ℝ)
    rw [hy, hcΦ_eq]
  -- Deduce `MemLp (e r) ⊤ ν` from `‖e r y‖^2 ≤ d` a.e.
  have he_top : ∀ r : Fin d, MemLp (e r) ⊤ ν := by
    intro r
    refine memLp_top_of_bound ((he_mB r).mono B.le le_rfl).aestronglyMeasurable (Real.sqrt (d : ℝ)) ?_
    filter_upwards [he_sum] with y hy
    have hle : ‖e r y‖ ^ 2 ≤ (d : ℝ) := by
      rw [← hy]
      exact Finset.single_le_sum (fun s _ => sq_nonneg ‖e s y‖) (Finset.mem_univ r)
    calc ‖e r y‖ = Real.sqrt (‖e r y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hle
  -- Deduce spanning of every `f ∈ M`!
  have he_span : ∀ f ∈ M, f =ᵐ[ν] fun y =>
      ∑ r : Fin d, (ν[fun y' => f y' * conj (e r y') | A.ms]) y * e r y := by
    intro f hf
    obtain ⟨b, hb_m, hb_eq⟩ := hM_span_v f hf
    obtain ⟨c, hc_m, hc_eq⟩ := hv_to_e b hb_m
    have hspan_e : f =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y := hb_eq.trans hc_eq
    have hcoeff := condExp_coeff_of_expansion he2 he_orth (hM_mem f hf).2 hc_m hspan_e
    filter_upwards [hspan_e, ae_all_iff.mpr hcoeff] with y hys hyc
    rw [hys]
    exact Finset.sum_congr rfl fun r _ => by rw [hyc r]
  exact ⟨d, e, fun r => ⟨(he_mB r).aestronglyMeasurable, (he_mB r).mono B.le le_rfl, he_top r⟩,
    he_orth, he_sum, he_inv, he_span⟩

/-! ### Section 4: Proof of Lemma A.3(2)--(3) (`lem_A_3_part3`) -/

/-- Orthogonal projection onto `L^2(m)` satisfies Pythagoras:
`∫ ‖f‖^2 = ∫ ‖f - ν[f | m]‖^2 + ∫ ‖ν[f | m]‖^2`. -/
theorem condExp_pythagoras {Y : Type*} {m : MeasurableSpace Y} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (hm : m ≤ mY)
    {f : Y → ℂ} (hf : MemLp f 2 ν) :
    MemLp (ν[f | m]) 2 ν ∧
      ∫ y, ‖f y‖ ^ 2 ∂ν =
        ∫ y, ‖f y - (ν[f | m]) y‖ ^ 2 ∂ν + ∫ y, ‖(ν[f | m]) y‖ ^ 2 ∂ν := by
  have hf_int : Integrable f ν := integrable_of_memLp_two hf
  have hcs : ∀ᵐ y ∂ν, ‖(ν[f | m]) y‖ ^ 2 ≤ (ν[fun z => ‖f z‖ ^ 2 | m]) y := by
    have h := condExp_cauchy_schwarz hm hf (memLp_const (1 : ℂ))
    have h1 : ν[fun _ : Y => ‖(1 : ℂ)‖ ^ 2 | m] =ᵐ[ν] fun _ => (1 : ℝ) := by
      have : (fun _ : Y => ‖(1 : ℂ)‖ ^ 2) = fun _ => (1 : ℝ) := by funext _; simp
      rw [this]
      exact (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_const (1 : ℝ))
        (fun _ _ _ => (integrable_const (1 : ℝ)).integrableOn) (fun _ _ _ => rfl)
        aestronglyMeasurable_const).symm
    filter_upwards [h, h1] with y hy hy1
    have hf1 : (fun z => f z * conj (1 : ℂ)) = f := by funext z; simp
    rw [hf1, hy1, mul_one] at hy
    exact hy
  have hce_f_int : Integrable (ν[f | m]) ν := integrable_condExp
  have hc2 : MemLp (ν[f | m]) 2 ν := by
    have hce_sq_int : Integrable (ν[fun z => ‖f z‖ ^ 2 | m]) ν := integrable_condExp
    have hsq_int : Integrable (fun y => ‖(ν[f | m]) y‖ ^ 2) ν := by
      refine hce_sq_int.mono'
        ((continuous_norm.measurable.comp
          (stronglyMeasurable_condExp.measurable.mono hm le_rfl)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hcs] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy
    exact (memLp_two_iff_integrable_sq_norm
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).mpr hsq_int
  refine ⟨hc2, ?_⟩
  -- Orthogonality: `∫ (f - ν[f | m]) * conj (ν[f | m]) = 0`.
  have hcross0 : ∫ y, (f y - (ν[f | m]) y) * conj ((ν[f | m]) y) ∂ν = 0 := by
    have hint1 : Integrable (fun y => conj ((ν[f | m]) y) * (f y - (ν[f | m]) y)) ν :=
      integrable_mul_of_memLp_two (memLp_conj hc2) (hf.sub hc2)
    have hcomm : (fun y => (f y - (ν[f | m]) y) * conj ((ν[f | m]) y)) =
        fun y => conj ((ν[f | m]) y) * (f y - (ν[f | m]) y) := by funext y; ring
    rw [hcomm, ← integral_condExp_eq hm hint1]
    have hpull := condExp_mul_measurable_left hm
      (Complex.continuous_conj.measurable.comp stronglyMeasurable_condExp.measurable)
      hint1 (hf_int.sub hce_f_int)
    have hsub : ν[fun y => f y - (ν[f | m]) y | m] =ᵐ[ν] fun y => (ν[f | m]) y - (ν[ν[f | m] | m]) y :=
      condExp_sub hf_int hce_f_int m
    have hidem : ν[ν[f | m] | m] =ᵐ[ν] ν[f | m] :=
      condExp_of_measurable_ae hm stronglyMeasurable_condExp.measurable hce_f_int
    have hae0 : ν[fun y => conj ((ν[f | m]) y) * (f y - (ν[f | m]) y) | m] =ᵐ[ν] 0 := by
      filter_upwards [hpull, hsub, hidem] with y hyp hys hyi
      simp only [Function.comp_apply] at hyp
      rw [hyp, hys, hyi, sub_self, mul_zero]; rfl
    rw [integral_congr_ae hae0]
    simp
  have hf_sq : Integrable (fun y => ‖f y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hd_sq : Integrable (fun y => ‖f y - (ν[f | m]) y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hc2).aestronglyMeasurable).mp (hf.sub hc2)
  have hc_sq : Integrable (fun y => ‖(ν[f | m]) y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hc2.aestronglyMeasurable).mp hc2
  have hre0 : ∫ y, ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re ∂ν = 0 := by
    have h1 := Complex.reCLM.integral_comp_comm
      (integrable_mul_of_memLp_two (hf.sub hc2) (memLp_conj hc2))
    simp only [Pi.sub_apply] at h1
    rw [hcross0] at h1
    simpa using h1
  have hexp : ∀ y, ‖f y‖ ^ 2 =
      ‖f y - (ν[f | m]) y‖ ^ 2 + ‖(ν[f | m]) y‖ ^ 2 +
        2 * ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re := by
    intro y
    let a := f y - (ν[f | m]) y
    let b := (ν[f | m]) y
    have hfab : f y = a + b := by dsimp only [a, b]; ring
    have hC : ((‖f y‖ ^ 2 : ℝ) : ℂ) = (a + b) * conj (a + b) := by
      rw [hfab, ← mul_conj_eq_norm_sq]
    have hring : (a + b) * conj (a + b) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) + a * conj b + conj (a * conj b) := by
      rw [← mul_conj_eq_norm_sq a, ← mul_conj_eq_norm_sq b]
      simp [map_add, map_mul]; ring
    rw [hring] at hC
    have := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at this
    linarith
  have hre_int : Integrable (fun y => ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re) ν :=
    Complex.reCLM.integrable_comp (integrable_mul_of_memLp_two (hf.sub hc2) (memLp_conj hc2))
  calc ∫ y, ‖f y‖ ^ 2 ∂ν
      = ∫ y, ((‖f y - (ν[f | m]) y‖ ^ 2 + ‖(ν[f | m]) y‖ ^ 2) +
          2 * ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re) ∂ν :=
        integral_congr_ae (ae_of_all _ hexp)
    _ = (∫ y, ‖f y - (ν[f | m]) y‖ ^ 2 ∂ν + ∫ y, ‖(ν[f | m]) y‖ ^ 2 ∂ν) +
          2 * ∫ y, ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re ∂ν := by
        rw [integral_add (f := fun y => ‖f y - (ν[f | m]) y‖ ^ 2 + ‖(ν[f | m]) y‖ ^ 2)
          (g := fun y => 2 * ((f y - (ν[f | m]) y) * conj ((ν[f | m]) y)).re)
          (hd_sq.add hc_sq) (hre_int.const_mul 2),
          integral_add hd_sq hc_sq, integral_const_mul]
    _ = ∫ y, ‖f y - (ν[f | m]) y‖ ^ 2 ∂ν + ∫ y, ‖(ν[f | m]) y‖ ^ 2 ∂ν := by rw [hre0]; ring

/-- **Lemma A.3(2)--(3)** (`L^2`-density of bounded finite-rank invariant submodules preserving
`Z_∞`-orthogonality): for any compact extension `B → A` of an ergodic invertible standard system
with `Z_∞(S) ≤ A`, every `g ∈ L^∞(B, ν)` is `L^2`-approximated by `g̃ ∈ N ∩ L^∞(B, ν)` in a
finite-rank invariant submodule `N`, with `E(g̃ | Z_∞) = 0` whenever `E(g | Z_∞) = 0`. -/
theorem lem_A_3_part3
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (A B : SubSigma Y) (hComp : IsCompactExtension ν S A B)
    (hZ : hostKraInfFactor ν S ≤ A.ms)
    (g : Y → ℂ) (hgB : AEStronglyMeasurable[B.ms] g ν) (hgInf : MemLp g ⊤ ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : Set (Y → ℂ)) (g' : Y → ℂ),
      IsFiniteRankModule ν S A B N ∧ g' ∈ N ∧ MemLp g' ⊤ ν ∧
      (eLpNorm (g - g') 2 ν).toReal < ε ∧
      (ν[g | hostKraInfFactor ν S] =ᵐ[ν] 0 → ν[g' | hostKraInfFactor ν S] =ᵐ[ν] 0) := by
  rcases hComp with ⟨hAinv, hBinv, hAB, hDens⟩
  have hg2 : MemLp g 2 ν := dt_memLp_two_of_top hgInf
  obtain ⟨M, g₀, hM, hg₀_mem, hg₀_dist⟩ := hDens g hgB hg2 ε hε
  obtain ⟨d, e, he_meas, he_orth, he_sum, he_inv, he_span⟩ := lem_A_3_part1 ν S hS A B M hM
  have he2 : ∀ r, MemLp (e r) 2 ν := fun r => dt_memLp_two_of_top (he_meas r).2.2
  have he_symm := (fiber_basis_unitary_and_symm hS.toMeasurePreserving hAinv he2 he_orth he_inv).2
  -- Define `N` as the `L^∞(A)`-span in `L^2(B, ν)` of `e_0, ..., e_{d-1}, 1`.
  let N : Set (Y → ℂ) :=
    { h | AEStronglyMeasurable[B.ms] h ν ∧ MemLp h 2 ν ∧
      ∃ (c : Fin d → Y → ℂ) (c₀ : Y → ℂ),
        (∀ r, Measurable[A.ms] (c r)) ∧ Measurable[A.ms] c₀ ∧
        h =ᵐ[ν] fun y => (∑ r : Fin d, c r y * e r y) + c₀ y }
  have hS_A : @Measurable Y Y A.ms A.ms S := isInvFactor_measurable hAinv
  have hSs_A : @Measurable Y Y A.ms A.ms S.symm := isInvFactor_measurable_symm hAinv
  have hS_B : @Measurable Y Y B.ms B.ms S := isInvFactor_measurable hBinv
  have hSs_B : @Measurable Y Y B.ms B.ms S.symm := isInvFactor_measurable_symm hBinv
  have hN_mod : IsFiniteRankModule ν S A B N := by
    refine ⟨hAinv, hBinv, hAB, fun h hh => ⟨hh.1, hh.2.1⟩, ?_, ?_, ?_, ?_⟩
    · intro h ⟨hhB, hh2, c, c₀, hc_m, hc₀_m, hh_eq⟩
      let U : Fin d → Fin d → Y → ℂ := fun r s => ν[fun y' => e r (S y') * conj (e s y') | A.ms]
      have hU_m : ∀ r s, Measurable[A.ms] (U r s) := fun _ _ => stronglyMeasurable_condExp.measurable
      constructor
      · refine ⟨⟨(hhB.mk h) ∘ S, hhB.stronglyMeasurable_mk.comp_measurable hS_B,
          hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hhB.ae_eq_mk⟩,
          hh2.comp_measurePreserving hS.toMeasurePreserving,
          fun s y => ∑ r : Fin d, c r (S y) * U r s y, fun y => c₀ (S y),
          fun s => Finset.measurable_sum Finset.univ fun r _ => ((hc_m r).comp hS_A).mul (hU_m r s),
          hc₀_m.comp hS_A, ?_⟩
        filter_upwards [hS.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hh_eq,
          ae_all_iff.mpr he_inv] with y hy hyi
        change h (S y) = _
        rw [show h (S y) = (∑ r : Fin d, c r (S y) * e r (S y)) + c₀ (S y) from hy]
        congr 1
        calc ∑ r : Fin d, c r (S y) * e r (S y)
            = ∑ r : Fin d, c r (S y) * ∑ s : Fin d, U r s y * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [show e r (S y) = _ from hyi r]
          _ = ∑ r : Fin d, ∑ s : Fin d, (c r (S y) * U r s y) * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
          _ = ∑ s : Fin d, (∑ r : Fin d, c r (S y) * U r s y) * e s y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      · refine ⟨⟨(hhB.mk h) ∘ S.symm, hhB.stronglyMeasurable_mk.comp_measurable hSs_B,
          (mp_symm hS.toMeasurePreserving).quasiMeasurePreserving.ae_eq_comp hhB.ae_eq_mk⟩,
          hh2.comp_measurePreserving (mp_symm hS.toMeasurePreserving),
          fun s y => ∑ r : Fin d, c r (S.symm y) * conj (U s r (S.symm y)),
          fun y => c₀ (S.symm y),
          fun s => Finset.measurable_sum Finset.univ fun r _ =>
            ((hc_m r).comp hSs_A).mul
              (Complex.continuous_conj.measurable.comp ((hU_m s r).comp hSs_A)),
          hc₀_m.comp hSs_A, ?_⟩
        filter_upwards [(mp_symm hS.toMeasurePreserving).quasiMeasurePreserving.ae_eq_comp hh_eq,
          ae_all_iff.mpr he_symm] with y hy hyi
        change h (S.symm y) = _
        rw [show h (S.symm y) = (∑ r : Fin d, c r (S.symm y) * e r (S.symm y)) + c₀ (S.symm y) from hy]
        congr 1
        calc ∑ r : Fin d, c r (S.symm y) * e r (S.symm y)
            = ∑ r : Fin d, c r (S.symm y) * ∑ s : Fin d, conj (U s r (S.symm y)) * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [show e r (S.symm y) = _ from hyi r]
          _ = ∑ r : Fin d, ∑ s : Fin d, (c r (S.symm y) * conj (U s r (S.symm y))) * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
          _ = ∑ s : Fin d, (∑ r : Fin d, c r (S.symm y) * conj (U s r (S.symm y))) * e s y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    · intro h₁ h₂ ⟨h1B, h12, c₁, c₁₀, hc1, hc10, heq1⟩ ⟨h2B, h22, c₂, c₂₀, hc2, hc20, heq2⟩
      refine ⟨h1B.add h2B, h12.add h22, fun r y => c₁ r y + c₂ r y, fun y => c₁₀ y + c₂₀ y,
        fun r => (hc1 r).add (hc2 r), hc10.add hc20, ?_⟩
      filter_upwards [heq1, heq2] with y hy1 hy2
      rw [hy1, hy2]
      have : ∑ r : Fin d, (c₁ r y + c₂ r y) * e r y =
          (∑ r : Fin d, c₁ r y * e r y) + ∑ r : Fin d, c₂ r y * e r y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => add_mul _ _ _
      rw [this]; ring
    · intro a h ha_m ha_top ⟨hB, h2, c, c₀, hc_m, hc₀_m, hh_eq⟩
      refine ⟨(ha_m.mono hAB le_rfl).aestronglyMeasurable.mul hB, memLp_two_mul_of_top ha_top h2,
        fun r y => a y * c r y, fun y => a y * c₀ y,
        fun r => ha_m.mul (hc_m r), ha_m.mul hc₀_m, ?_⟩
      filter_upwards [hh_eq] with y hy
      rw [hy, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    · refine ⟨d + 1, Fin.snoc e (fun _ => (1 : ℂ)), ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact ⟨aestronglyMeasurable_const, memLp_const (1 : ℂ),
            fun _ _ => 0, fun _ => 1, fun _ => measurable_const, measurable_const,
            ae_of_all _ fun _ => by simp⟩
        · intro r
          simp only [Fin.snoc_castSucc]
          refine ⟨(he_meas r).1, he2 r,
            fun s _ => if s = r then (1 : ℂ) else 0, fun _ => 0,
            fun _ => measurable_const, measurable_const, ae_of_all _ fun y => ?_⟩
          dsimp only
          rw [add_zero, Finset.sum_eq_single r]
          · simp
          · intro s _ hsr; simp [hsr]
          · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · intro h ⟨_, _, c, c₀, hc_m, hc₀_m, hh_eq⟩
        refine ⟨Fin.snoc c c₀, ?_, ?_⟩
        · intro i
          refine Fin.lastCases (by simpa using hc₀_m) (fun r => by simpa using hc_m r) i
        · filter_upwards [hh_eq] with y hy
          rw [hy, Fin.sum_univ_castSucc]
          simp
  -- Construct `p := P_M g = ∑ r, c_r * e_r`.
  let c : Fin d → Y → ℂ := fun r => ν[fun y' => g y' * conj (e r y') | A.ms]
  have hc_m : ∀ r, Measurable[A.ms] (c r) := fun _ => stronglyMeasurable_condExp.measurable
  let p : Y → ℂ := fun y => ∑ r : Fin d, c r y * e r y
  have hc_bdd : ∀ r, ∀ᵐ y ∂ν, ‖c r y‖ ≤ (eLpNorm g ⊤ ν).toReal := by
    intro r
    have hcs := condExp_cauchy_schwarz A.le hg2 (he2 r)
    have hrr := he_orth r r; simp only [↓reduceIte] at hrr
    have hsq : (fun y => e r y * conj (e r y)) = fun y => ((‖e r y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; exact mul_conj_eq_norm_sq _
    rw [hsq] at hrr
    have hofR := condExp_ofReal A.le ((memLp_two_iff_integrable_sq_norm
      (he2 r).aestronglyMeasurable).mp (he2 r))
    have he1 : ν[fun y => ‖e r y‖ ^ 2 | A.ms] =ᵐ[ν] fun _ => (1 : ℝ) := by
      filter_upwards [hofR, hrr] with y hy1 hy2
      exact Complex.ofReal_injective (hy1.trans hy2)
    have hg_le : (fun y => ‖g y‖ ^ 2) ≤ᵐ[ν] fun _ => (eLpNorm g ⊤ ν).toReal ^ 2 := by
      filter_upwards [ae_norm_le_eLpNorm_top hgInf] with y hy
      exact sq_le_sq' (by linarith [norm_nonneg (g y)]) hy
    have hg_cond := condExp_mono_ae (m := A.ms)
      ((memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2)
      (integrable_const _) hg_le
    have hconst : ν[fun _ : Y => (eLpNorm g ⊤ ν).toReal ^ 2 | A.ms] =ᵐ[ν]
        fun _ => (eLpNorm g ⊤ ν).toReal ^ 2 :=
      (ae_eq_condExp_of_forall_setIntegral_eq A.le (integrable_const _)
        (fun _ _ _ => (integrable_const _).integrableOn) (fun _ _ _ => rfl)
        aestronglyMeasurable_const).symm
    filter_upwards [hcs, he1, hg_cond, hconst] with y hyc hye hyg hyco
    rw [hye, mul_one] at hyc
    have hsq_le : ‖c r y‖ ^ 2 ≤ (eLpNorm g ⊤ ν).toReal ^ 2 := le_trans hyc (by rwa [hyco] at hyg)
    nlinarith [norm_nonneg (c r y), ENNReal.toReal_nonneg (a := eLpNorm g ⊤ ν)]
  have hp_top : MemLp p ⊤ ν := by
    have hp_meas : AEStronglyMeasurable p ν :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ =>
        ((hc_m r).mono A.le le_rfl).aestronglyMeasurable.mul (he_meas r).2.1.aestronglyMeasurable
    refine memLp_top_of_bound hp_meas ((d : ℝ) * (eLpNorm g ⊤ ν).toReal * Real.sqrt (d : ℝ)) ?_
    filter_upwards [ae_all_iff.mpr hc_bdd, he_sum] with y hyc hys
    calc ‖∑ r : Fin d, c r y * e r y‖
        ≤ ∑ r : Fin d, ‖c r y * e r y‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin d, (eLpNorm g ⊤ ν).toReal * Real.sqrt (d : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul]
          have her : ‖e r y‖ ≤ Real.sqrt (d : ℝ) := by
            have hle : ‖e r y‖ ^ 2 ≤ (d : ℝ) := by
              rw [← hys]; exact Finset.single_le_sum (fun s _ => sq_nonneg ‖e s y‖) (Finset.mem_univ r)
            calc ‖e r y‖ = Real.sqrt (‖e r y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hle
          exact mul_le_mul (hyc r) her (norm_nonneg _) ENNReal.toReal_nonneg
      _ = (d : ℝ) * (eLpNorm g ⊤ ν).toReal * Real.sqrt (d : ℝ) := by
          simp [Finset.sum_const, mul_assoc]
  have hp2 : MemLp p 2 ν := dt_memLp_two_of_top hp_top
  have hpB : AEStronglyMeasurable[B.ms] p ν :=
    aesm_finset_sum Finset.univ fun r _ =>
      ((hc_m r).mono hAB le_rfl).aestronglyMeasurable.mul (he_meas r).1
  have hp_mem : p ∈ N :=
    ⟨hpB, hp2, c, fun _ => 0, hc_m, measurable_const, ae_of_all _ fun y => by simp [p]⟩
  -- Orthogonality: `‖g - p‖_2 ≤ ‖g - g₀‖_2 < ε`!
  have hp_dist : (eLpNorm (g - p) 2 ν).toReal < ε := by
    have hg₀2 : MemLp g₀ 2 ν := (hM.2.2.2.1 g₀ hg₀_mem).2
    have hg₀_eq := he_span g₀ hg₀_mem
    let a : Fin d → Y → ℂ := fun r => ν[fun y' => g₀ y' * conj (e r y') | A.ms]
    have ha_m : ∀ r, Measurable[A.ms] (a r) := fun _ => stronglyMeasurable_condExp.measurable
    have hgp_orth_e : ∀ r : Fin d, ν[fun y => (g y - p y) * conj (e r y) | A.ms] =ᵐ[ν] 0 := by
      intro r
      have hge := integrable_mul_of_memLp_two hg2 (memLp_conj (he2 r))
      have hpe_term : ∀ s : Fin d, Integrable (fun y => c s y * (e s y * conj (e r y))) ν := fun s =>
        (integrable_mul_of_memLp_two
          (memLp_two_mul_of_top
            (memLp_top_of_bound ((hc_m s).mono A.le le_rfl).aestronglyMeasurable _ (hc_bdd s))
            (he2 s))
          (memLp_conj (he2 r))).congr (ae_of_all _ fun y => by ring)
      have hfun : (fun y => (g y - p y) * conj (e r y)) =
          (fun y => g y * conj (e r y)) -
            ∑ s : Fin d, (fun y => c s y * (e s y * conj (e r y))) := by
        funext y; simp only [p, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul, mul_assoc]
      rw [hfun]
      have hsub := condExp_sub hge (integrable_finset_sum' Finset.univ fun s _ => hpe_term s) A.ms
      have hsum := condExp_finset_sum_ae A.le Finset.univ (fun s _ => hpe_term s)
      have hp_s : ∀ s : Fin d, ν[fun y => c s y * (e s y * conj (e r y)) | A.ms] =ᵐ[ν]
          fun y => c s y * (if s = r then (1 : ℂ) else 0) := by
        intro s
        have hp := condExp_mul_measurable_left A.le (hc_m s) (hpe_term s)
          (integrable_mul_of_memLp_two (he2 s) (memLp_conj (he2 r)))
        filter_upwards [hp, he_orth s r] with y hyp hyo
        rw [hyp, hyo]
      filter_upwards [hsub, hsum, ae_all_iff.mpr hp_s] with y hys hyu hyp
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hys hyu ⊢
      rw [hys, hyu]
      have hval : ∑ s : Fin d, (ν[fun z => c s z * (e s z * conj (e r z)) | A.ms]) y = c r y := by
        calc ∑ s : Fin d, (ν[fun z => c s z * (e s z * conj (e r z)) | A.ms]) y
            = ∑ s : Fin d, c s y * (if s = r then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun s _ => hyp s
          _ = c r y := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro s _ hsr; simp [hsr]
              · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      rw [hval, sub_self]
    have hcross0 : ∫ y, (g y - p y) * conj (p y - g₀ y) ∂ν = 0 := by
      have hint_gp : Integrable (fun y => (g y - p y) * conj (p y - g₀ y)) ν :=
        integrable_mul_of_memLp_two (hg2.sub hp2) (memLp_conj (hp2.sub hg₀2))
      -- Truncate `c r - a r` on `EN N` and use Dominated Convergence.
      let d_coeff : Fin d → Y → ℂ := fun r y => c r y - a r y
      have hd_m : ∀ r, Measurable[A.ms] (d_coeff r) := fun r => (hc_m r).sub (ha_m r)
      let EN : ℕ → Set Y := fun N => ⋂ r : Fin d, { y | ‖d_coeff r y‖ ≤ (N : ℝ) }
      have hEN_m : ∀ N, MeasurableSet[A.ms] (EN N) := fun N =>
        MeasurableSet.iInter fun r => (continuous_norm.measurable.comp (hd_m r)) measurableSet_Iic
      have hN_zero : ∀ N : ℕ, ∫ y in EN N, (g y - p y) * conj (p y - g₀ y) ∂ν = 0 := by
        intro N
        have hpg₀_ae : (fun y => (EN N).indicator (fun _ => (1 : ℂ)) y *
            ((g y - p y) * conj (p y - g₀ y))) =ᵐ[ν]
            fun y => ∑ r : Fin d, (EN N).indicator (fun z => conj (d_coeff r z)) y *
              ((g y - p y) * conj (e r y)) := by
          filter_upwards [hg₀_eq] with y hy
          by_cases hyE : y ∈ EN N
          · simp only [Set.indicator_of_mem hyE, one_mul]
            have hdiff : p y - g₀ y = ∑ r : Fin d, d_coeff r y * e r y := by
              dsimp only [p, d_coeff]; rw [hy, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun r _ => (sub_mul _ _ _).symm
            rw [hdiff, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by simp [map_mul]; ring
          · simp [hyE]
        have hterm_int : ∀ r : Fin d,
            Integrable (fun y => (EN N).indicator (fun z => conj (d_coeff r z)) y *
              ((g y - p y) * conj (e r y))) ν := by
          intro r
          have hbase := integrable_mul_of_memLp_two (hg2.sub hp2) (memLp_conj (he2 r))
          refine (hbase.norm.const_mul (N : ℝ)).mono'
            ((((Complex.continuous_conj.measurable.comp (hd_m r)).indicator (hEN_m N)).mono A.le le_rfl).aestronglyMeasurable.mul
              hbase.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hyE : y ∈ EN N
          · rw [Set.indicator_of_mem hyE, Complex.norm_conj]; exact Set.mem_iInter.mp hyE r
          · rw [Set.indicator_of_notMem hyE, norm_zero]; exact Nat.cast_nonneg N
        rw [← integral_indicator (A.le _ (hEN_m N))]
        have hind_eq : (EN N).indicator (fun y => (g y - p y) * conj (p y - g₀ y)) =
            fun y => (EN N).indicator (fun _ => (1 : ℂ)) y * ((g y - p y) * conj (p y - g₀ y)) := by
          funext y; by_cases hyE : y ∈ EN N <;> simp [hyE]
        rw [hind_eq, integral_congr_ae hpg₀_ae, integral_finset_sum Finset.univ fun r _ => hterm_int r]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← integral_condExp_eq A.le (hterm_int r)]
        have hp := condExp_mul_measurable_left A.le
          ((Complex.continuous_conj.measurable.comp (hd_m r)).indicator (hEN_m N))
          (hterm_int r) (integrable_mul_of_memLp_two (hg2.sub hp2) (memLp_conj (he2 r)))
        have hae0 : ν[fun y => (EN N).indicator (fun z => conj (d_coeff r z)) y *
            ((g y - p y) * conj (e r y)) | A.ms] =ᵐ[ν] 0 := by
          filter_upwards [hp, hgp_orth_e r] with y hyp hyo
          simp only [Function.comp_apply, Function.comp_def, Pi.zero_apply] at hyp hyo
          change (ν[fun y => (EN N).indicator (fun z => conj (d_coeff r z)) y *
              ((g y - p y) * conj (e r y)) | A.ms]) y = 0
          rw [hyp, hyo, mul_zero]
        rw [integral_congr_ae hae0]; simp
      have htend : Tendsto (fun N : ℕ => ∫ y in EN N, (g y - p y) * conj (p y - g₀ y) ∂ν)
          atTop (𝓝 (∫ y, (g y - p y) * conj (p y - g₀ y) ∂ν)) := by
        have hrew : ∀ N, ∫ y in EN N, (g y - p y) * conj (p y - g₀ y) ∂ν =
            ∫ y, (EN N).indicator (fun z => (g z - p z) * conj (p z - g₀ z)) y ∂ν := fun N =>
          (integral_indicator (A.le _ (hEN_m N))).symm
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun y => ‖(g y - p y) * conj (p y - g₀ y)‖)
          (fun N => hint_gp.aestronglyMeasurable.indicator (A.le _ (hEN_m N)))
          hint_gp.norm (fun N => ae_of_all _ fun y => by
            by_cases hy : y ∈ EN N <;> simp [hy]; positivity) (ae_of_all _ fun y => ?_)
        by_cases hd0 : d = 0
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
          have hyE : y ∈ EN N := Set.mem_iInter.mpr fun r => Fin.elim0 (hd0 ▸ r)
          simp [hyE]
        · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Finset.univ.sup'
            ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ (fun r : Fin d => ‖d_coeff r y‖))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have hyE : y ∈ EN N := Set.mem_iInter.mpr fun r =>
            le_trans (le_trans (Finset.le_sup' (fun r : Fin d => ‖d_coeff r y‖) (Finset.mem_univ r)) hN₀)
              (Nat.cast_le.mpr hN)
          simp [hyE]
      have htend0 : Tendsto (fun N : ℕ => ∫ y in EN N, (g y - p y) * conj (p y - g₀ y) ∂ν)
          atTop (𝓝 0) := by
        simpa only [hN_zero] using tendsto_const_nhds
      exact tendsto_nhds_unique htend htend0
    have hre0 : ∫ y, ((g y - p y) * conj (p y - g₀ y)).re ∂ν = 0 := by
      have h1 := Complex.reCLM.integral_comp_comm
        (integrable_mul_of_memLp_two (hg2.sub hp2) (memLp_conj (hp2.sub hg₀2)))
      simp only [Pi.sub_apply] at h1
      rw [hcross0] at h1; simpa using h1
    have hsq_le : ∫ y, ‖g y - p y‖ ^ 2 ∂ν ≤ ∫ y, ‖g y - g₀ y‖ ^ 2 ∂ν := by
      have hexp : ∀ y, ‖g y - g₀ y‖ ^ 2 =
          ‖g y - p y‖ ^ 2 + ‖p y - g₀ y‖ ^ 2 + 2 * ((g y - p y) * conj (p y - g₀ y)).re := by
        intro y
        let u := g y - p y
        let w := p y - g₀ y
        have hdecomp : g y - g₀ y = u + w := by dsimp only [u, w]; ring
        have hC : ((‖g y - g₀ y‖ ^ 2 : ℝ) : ℂ) = (u + w) * conj (u + w) := by
          rw [hdecomp, ← mul_conj_eq_norm_sq]
        have hring : (u + w) * conj (u + w) =
            ((‖u‖ ^ 2 : ℝ) : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) + u * conj w + conj (u * conj w) := by
          rw [← mul_conj_eq_norm_sq u, ← mul_conj_eq_norm_sq w]
          simp [map_add, map_mul]; ring
        rw [hring] at hC
        have := congrArg Complex.re hC
        simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at this
        linarith
      have hi1 := (memLp_two_iff_integrable_sq_norm (hg2.sub hp2).aestronglyMeasurable).mp (hg2.sub hp2)
      have hi2 := (memLp_two_iff_integrable_sq_norm (hp2.sub hg₀2).aestronglyMeasurable).mp (hp2.sub hg₀2)
      have hi3 : Integrable (fun y => ((g y - p y) * conj (p y - g₀ y)).re) ν :=
        Complex.reCLM.integrable_comp
          (integrable_mul_of_memLp_two (hg2.sub hp2) (memLp_conj (hp2.sub hg₀2)))
      have heq_int : ∫ y, ‖g y - g₀ y‖ ^ 2 ∂ν =
          ∫ y, ‖g y - p y‖ ^ 2 ∂ν + ∫ y, ‖p y - g₀ y‖ ^ 2 ∂ν := by
        calc ∫ y, ‖g y - g₀ y‖ ^ 2 ∂ν
            = ∫ y, ((‖g y - p y‖ ^ 2 + ‖p y - g₀ y‖ ^ 2) +
                2 * ((g y - p y) * conj (p y - g₀ y)).re) ∂ν :=
              integral_congr_ae (ae_of_all _ hexp)
          _ = (∫ y, ‖g y - p y‖ ^ 2 ∂ν + ∫ y, ‖p y - g₀ y‖ ^ 2 ∂ν) +
                2 * ∫ y, ((g y - p y) * conj (p y - g₀ y)).re ∂ν := by
              rw [integral_add (f := fun y => ‖g y - p y‖ ^ 2 + ‖p y - g₀ y‖ ^ 2)
                (g := fun y => 2 * ((g y - p y) * conj (p y - g₀ y)).re) (hi1.add hi2) (hi3.const_mul 2),
                integral_add (f := fun y => ‖g y - p y‖ ^ 2) (g := fun y => ‖p y - g₀ y‖ ^ 2) hi1 hi2,
                integral_const_mul]
          _ = ∫ y, ‖g y - p y‖ ^ 2 ∂ν + ∫ y, ‖p y - g₀ y‖ ^ 2 ∂ν := by rw [hre0]; ring
      have hnn : 0 ≤ ∫ y, ‖p y - g₀ y‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hnorm_le : (eLpNorm (g - p) 2 ν).toReal ≤ (eLpNorm (g - g₀) 2 ν).toReal := by
      have hsq : (eLpNorm (g - p) 2 ν).toReal ^ 2 ≤ (eLpNorm (g - g₀) 2 ν).toReal ^ 2 := by
        rw [eLpNorm_two_sq_eq_integral (hg2.sub hp2), eLpNorm_two_sq_eq_integral (hg2.sub hg₀2)]
        exact hsq_le
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (g - p) 2 ν),
        ENNReal.toReal_nonneg (a := eLpNorm (g - g₀) 2 ν)]
    exact lt_of_le_of_lt hnorm_le hg₀_dist
  -- Split on whether `ν[g | Z_∞] =ᵐ 0`!
  by_cases hgZ : ν[g | hostKraInfFactor ν S] =ᵐ[ν] 0
  · let g' : Y → ℂ := fun y => p y - (ν[p | hostKraInfFactor ν S]) y
    have hZle : hostKraInfFactor ν S ≤ (inferInstance : MeasurableSpace Y) := hostKraInfFactor_le ν S
    have hZp_mA : Measurable[A.ms] (ν[p | hostKraInfFactor ν S]) :=
      stronglyMeasurable_condExp.measurable.mono hZ le_rfl
    have hZp_top : MemLp (ν[p | hostKraInfFactor ν S]) ⊤ ν := by
      refine memLp_top_of_bound (stronglyMeasurable_condExp.mono hZle).aestronglyMeasurable
        (eLpNorm p ⊤ ν).toReal ?_
      have hcs := condExp_cauchy_schwarz hZle hp2 (memLp_const (1 : ℂ))
      have h1_ce : ν[fun _ : Y => ‖(1 : ℂ)‖ ^ 2 | hostKraInfFactor ν S] =ᵐ[ν] fun _ => (1 : ℝ) := by
        have h1eq : (fun _ : Y => ‖(1 : ℂ)‖ ^ 2) = fun _ => (1 : ℝ) := by funext _; simp
        rw [h1eq]
        exact (ae_eq_condExp_of_forall_setIntegral_eq hZle (integrable_const (1 : ℝ))
          (fun _ _ _ => (integrable_const (1 : ℝ)).integrableOn) (fun _ _ _ => rfl)
          aestronglyMeasurable_const).symm
      have hp_sq_le : (fun y => ‖p y‖ ^ 2) ≤ᵐ[ν] fun _ => (eLpNorm p ⊤ ν).toReal ^ 2 := by
        filter_upwards [ae_norm_le_eLpNorm_top hp_top] with y hy
        exact sq_le_sq' (by linarith [norm_nonneg (p y)]) hy
      have hmono := condExp_mono_ae (m := hostKraInfFactor ν S)
        ((memLp_two_iff_integrable_sq_norm hp2.aestronglyMeasurable).mp hp2)
        (integrable_const _) hp_sq_le
      have hconst : ν[fun _ : Y => (eLpNorm p ⊤ ν).toReal ^ 2 | hostKraInfFactor ν S] =ᵐ[ν]
          fun _ => (eLpNorm p ⊤ ν).toReal ^ 2 :=
        (ae_eq_condExp_of_forall_setIntegral_eq hZle (integrable_const _)
          (fun _ _ _ => (integrable_const _).integrableOn) (fun _ _ _ => rfl)
          aestronglyMeasurable_const).symm
      filter_upwards [hcs, h1_ce, hmono, hconst] with y hcsy h1y hmy hcy
      have hp1 : (fun z => p z * conj (1 : ℂ)) = p := by funext z; simp
      rw [hp1, h1y, mul_one] at hcsy
      rw [hcy] at hmy
      have hsq : ‖(ν[p | hostKraInfFactor ν S]) y‖ ^ 2 ≤ (eLpNorm p ⊤ ν).toReal ^ 2 := le_trans hcsy hmy
      have hdiff : (‖(ν[p | hostKraInfFactor ν S]) y‖ - (eLpNorm p ⊤ ν).toReal) *
          (‖(ν[p | hostKraInfFactor ν S]) y‖ + (eLpNorm p ⊤ ν).toReal) ≤ 0 := by linarith
      by_contra hgt
      push_neg at hgt
      have : 0 < (‖(ν[p | hostKraInfFactor ν S]) y‖ - (eLpNorm p ⊤ ν).toReal) *
          (‖(ν[p | hostKraInfFactor ν S]) y‖ + (eLpNorm p ⊤ ν).toReal) :=
        mul_pos (by linarith) (by linarith [norm_nonneg ((ν[p | hostKraInfFactor ν S]) y),
          (ENNReal.toReal_nonneg (a := eLpNorm p ⊤ ν))])
      linarith
    have hg'_top : MemLp g' ⊤ ν := hp_top.sub hZp_top
    have hg'_2 : MemLp g' 2 ν := dt_memLp_two_of_top hg'_top
    have hg'_mem : g' ∈ N := by
      refine ⟨hpB.sub (hZp_mA.mono hAB le_rfl).aestronglyMeasurable, hg'_2,
        c, fun y => -(ν[p | hostKraInfFactor ν S]) y, hc_m, hZp_mA.neg,
        ae_of_all _ fun y => by dsimp only [g', p]; ring⟩
    have hg'_Z0 : ν[g' | hostKraInfFactor ν S] =ᵐ[ν] 0 := by
      have hZp_int : Integrable (ν[p | hostKraInfFactor ν S]) ν := integrable_condExp
      have hsub := condExp_sub (integrable_of_memLp_two hp2) hZp_int (hostKraInfFactor ν S)
      have hidem := condExp_of_measurable_ae hZle
        (stronglyMeasurable_condExp (m := hostKraInfFactor ν S) (μ := ν) (f := p)).measurable
        hZp_int
      filter_upwards [hsub, hidem] with y hys hyi
      simp only [Pi.sub_apply, Pi.zero_apply] at hys ⊢
      rw [show (ν[g' | hostKraInfFactor ν S]) y =
          (ν[p | hostKraInfFactor ν S]) y - (ν[ν[p | hostKraInfFactor ν S] | hostKraInfFactor ν S]) y
          from hys, hyi, sub_self]
    have hg'_dist : (eLpNorm (g - g') 2 ν).toReal < ε := by
      -- Since `ν[g | Z_∞] =ᵐ 0`, `g - g' =ᵐ (g - p) - ν[g - p | Z_∞]`, so `‖g - g'‖_2 ≤ ‖g - p‖_2`.
      have hsub_Z : ν[g - p | hostKraInfFactor ν S] =ᵐ[ν] fun y => -(ν[p | hostKraInfFactor ν S]) y := by
        have h1 := condExp_sub (integrable_of_memLp_two hg2) (integrable_of_memLp_two hp2)
          (hostKraInfFactor ν S)
        filter_upwards [h1, hgZ] with y hy1 hy0
        simp only [Pi.sub_apply, Pi.zero_apply] at hy1 hy0
        rw [hy1, hy0, zero_sub]
      have hdiff_ae : (g - g') =ᵐ[ν] fun y => (g y - p y) - (ν[g - p | hostKraInfFactor ν S]) y := by
        filter_upwards [hsub_Z] with y hy
        simp only [Pi.sub_apply, g']
        rw [hy]; ring
      have hpyth := (condExp_pythagoras hZle (hg2.sub hp2)).2
      have hsq_le : ∫ y, ‖(g - g') y‖ ^ 2 ∂ν ≤ ∫ y, ‖(g - p) y‖ ^ 2 ∂ν := by
        rw [integral_congr_ae (by filter_upwards [hdiff_ae] with y hy; rw [hy])]
        have hnn : 0 ≤ ∫ y, ‖(ν[g - p | hostKraInfFactor ν S]) y‖ ^ 2 ∂ν :=
          integral_nonneg fun _ => sq_nonneg _
        simp only [Pi.sub_apply] at hpyth ⊢
        linarith
      have hnorm_le : (eLpNorm (g - g') 2 ν).toReal ≤ (eLpNorm (g - p) 2 ν).toReal := by
        have hsq : (eLpNorm (g - g') 2 ν).toReal ^ 2 ≤ (eLpNorm (g - p) 2 ν).toReal ^ 2 := by
          rw [eLpNorm_two_sq_eq_integral (hg2.sub hg'_2), eLpNorm_two_sq_eq_integral (hg2.sub hp2)]
          exact hsq_le
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (g - g') 2 ν),
          ENNReal.toReal_nonneg (a := eLpNorm (g - p) 2 ν)]
      exact lt_of_le_of_lt hnorm_le hp_dist
    exact ⟨N, g', hN_mod, hg'_mem, hg'_top, hg'_dist, fun _ => hg'_Z0⟩
  · exact ⟨N, p, hN_mod, hp_mem, hp_top, hp_dist, fun h => (hgZ h).elim⟩

/-! ### Section 5: Lifting compact extensions and relativized distal towers (`lem_A_2_rel_tower`) -/

/-- Lift a finite-rank module over `(A, B)` to a finite-rank module over `(A ⊔ Z, B ⊔ Z)`. -/
private theorem finiteRankModule_lift_sup {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A B Z : SubSigma Y} (hZinv : IsInvFactor S Z)
    {M : Set (Y → ℂ)} (hM : IsFiniteRankModule ν S A B M) :
    let A' := A.sup Z
    let B' := B.sup Z
    ∃ M' : Set (Y → ℂ), IsFiniteRankModule ν S A' B' M' ∧
      (∀ g ∈ M, ∀ φ : Y → ℂ, Measurable[Z.ms] φ → MemLp φ ⊤ ν →
        (fun y => φ y * g y) ∈ M') := by
  intro A' B'
  rcases hM with ⟨hAinv, hBinv, hAB, hM_mem, hM_S, hM_add, hM_mul, d, e, he_mem, he_span⟩
  have hA'inv : IsInvFactor S A' := dt_isInvFactor_sup hAinv hZinv
  have hB'inv : IsInvFactor S B' := dt_isInvFactor_sup hBinv hZinv
  have hA'B' : A'.ms ≤ B'.ms := sup_le_sup_right hAB Z.ms
  let M' : Set (Y → ℂ) :=
    { h | AEStronglyMeasurable[B'.ms] h ν ∧ MemLp h 2 ν ∧
      ∃ c : Fin d → Y → ℂ, (∀ r, Measurable[A'.ms] (c r)) ∧
        h =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y }
  have hS_A' : @Measurable Y Y A'.ms A'.ms S := isInvFactor_measurable hA'inv
  have hSs_A' : @Measurable Y Y A'.ms A'.ms S.symm := isInvFactor_measurable_symm hA'inv
  have hS_B' : @Measurable Y Y B'.ms B'.ms S := isInvFactor_measurable hB'inv
  have hSs_B' : @Measurable Y Y B'.ms B'.ms S.symm := isInvFactor_measurable_symm hB'inv
  have hM'_mod : IsFiniteRankModule ν S A' B' M' := by
    refine ⟨hA'inv, hB'inv, hA'B', fun h hh => ⟨hh.1, hh.2.1⟩, ?_, ?_, ?_, ?_⟩
    · intro h ⟨hhB, hh2, c, hc_m, hh_eq⟩
      choose a ha_m ha_eq using fun r => he_span (e r ∘ S) (hM_S (e r) (he_mem r)).1
      choose b hb_m hb_eq using fun r => he_span (e r ∘ S.symm) (hM_S (e r) (he_mem r)).2
      constructor
      · refine ⟨⟨(hhB.mk h) ∘ S, hhB.stronglyMeasurable_mk.comp_measurable hS_B',
          hS.quasiMeasurePreserving.ae_eq_comp hhB.ae_eq_mk⟩,
          hh2.comp_measurePreserving hS,
          fun s y => ∑ r : Fin d, c r (S y) * a r s y,
          fun s => Finset.measurable_sum Finset.univ fun r _ =>
            ((hc_m r).comp hS_A').mul ((ha_m r s).mono le_sup_left le_rfl), ?_⟩
        filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp hh_eq,
          ae_all_iff.mpr ha_eq] with y hy hya
        change h (S y) = _
        rw [show h (S y) = ∑ r : Fin d, c r (S y) * e r (S y) from hy]
        calc ∑ r : Fin d, c r (S y) * e r (S y)
            = ∑ r : Fin d, c r (S y) * ∑ s : Fin d, a r s y * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [show e r (S y) = _ from hya r]
          _ = ∑ r : Fin d, ∑ s : Fin d, (c r (S y) * a r s y) * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
          _ = ∑ s : Fin d, (∑ r : Fin d, c r (S y) * a r s y) * e s y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      · refine ⟨⟨(hhB.mk h) ∘ S.symm, hhB.stronglyMeasurable_mk.comp_measurable hSs_B',
          (mp_symm hS).quasiMeasurePreserving.ae_eq_comp hhB.ae_eq_mk⟩,
          hh2.comp_measurePreserving (mp_symm hS),
          fun s y => ∑ r : Fin d, c r (S.symm y) * b r s y,
          fun s => Finset.measurable_sum Finset.univ fun r _ =>
            ((hc_m r).comp hSs_A').mul ((hb_m r s).mono le_sup_left le_rfl), ?_⟩
        filter_upwards [(mp_symm hS).quasiMeasurePreserving.ae_eq_comp hh_eq,
          ae_all_iff.mpr hb_eq] with y hy hyb
        change h (S.symm y) = _
        rw [show h (S.symm y) = ∑ r : Fin d, c r (S.symm y) * e r (S.symm y) from hy]
        calc ∑ r : Fin d, c r (S.symm y) * e r (S.symm y)
            = ∑ r : Fin d, c r (S.symm y) * ∑ s : Fin d, b r s y * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [show e r (S.symm y) = _ from hyb r]
          _ = ∑ r : Fin d, ∑ s : Fin d, (c r (S.symm y) * b r s y) * e s y :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
          _ = ∑ s : Fin d, (∑ r : Fin d, c r (S.symm y) * b r s y) * e s y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    · intro h₁ h₂ ⟨h1B, h12, c₁, hc1, heq1⟩ ⟨h2B, h22, c₂, hc2, heq2⟩
      refine ⟨h1B.add h2B, h12.add h22, fun r y => c₁ r y + c₂ r y,
        fun r => (hc1 r).add (hc2 r), ?_⟩
      filter_upwards [heq1, heq2] with y hy1 hy2
      rw [hy1, hy2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => (add_mul _ _ _).symm
    · intro a h ha_m ha_top ⟨hB, h2, c, hc_m, hh_eq⟩
      refine ⟨(ha_m.mono hA'B' le_rfl).aestronglyMeasurable.mul hB,
        memLp_two_mul_of_top ha_top h2, fun r y => a y * c r y,
        fun r => ha_m.mul (hc_m r), ?_⟩
      filter_upwards [hh_eq] with y hy
      rw [hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    · refine ⟨d, e, fun r => ?_, fun h hh => hh.2.2⟩
      refine ⟨(hM_mem (e r) (he_mem r)).1.mono le_sup_left, (hM_mem (e r) (he_mem r)).2,
        fun s _ => if s = r then (1 : ℂ) else 0, fun _ => measurable_const,
        ae_of_all _ fun y => ?_⟩
      dsimp only
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [hsr]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  refine ⟨M', hM'_mod, fun g hg φ hφ_m hφ_top => ?_⟩
  obtain ⟨c, hc_m, hg_eq⟩ := he_span g hg
  refine ⟨(hφ_m.mono le_sup_right le_rfl).aestronglyMeasurable.mul ((hM_mem g hg).1.mono le_sup_left),
    memLp_two_mul_of_top hφ_top (hM_mem g hg).2,
    fun r y => φ y * c r y,
    fun r => (hφ_m.mono le_sup_right le_rfl).mul ((hc_m r).mono le_sup_left le_rfl), ?_⟩
  filter_upwards [hg_eq] with y hy
  rw [hy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The zero module `{0}` is a finite-rank `S`-invariant `L^∞(A)`-submodule. -/
private theorem finiteRankModule_zero {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} {A B : SubSigma Y}
    (hAinv : IsInvFactor S A) (hBinv : IsInvFactor S B) (hAB : A.ms ≤ B.ms) :
    IsFiniteRankModule ν S A B {(0 : Y → ℂ)} := by
  refine ⟨hAinv, hBinv, hAB, ?_, ?_, ?_, ?_, 0, Fin.elim0, fun r => r.elim0, ?_⟩
  · rintro _ rfl; exact ⟨aestronglyMeasurable_const, memLp_const (0 : ℂ)⟩
  · rintro _ rfl; exact ⟨rfl, rfl⟩
  · rintro _ _ rfl rfl; change (fun _ : Y => (0 : ℂ) + 0) = 0; funext _; simp
  · rintro c _ _ _ rfl; change (fun y : Y => c y * 0) = 0; funext _; simp
  · rintro _ rfl; exact ⟨Fin.elim0, fun r => r.elim0, ae_of_all _ fun _ => by simp⟩

/-- Binary sum of two finite-rank `S`-invariant `L^∞(A)`-submodules (containing `0`). -/
theorem finiteRankModule_sum {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y}
    {M₁ M₂ : Set (Y → ℂ)}
    (hM₁ : IsFiniteRankModule ν S A B M₁) (hM₂ : IsFiniteRankModule ν S A B M₂)
    (h0₁ : (0 : Y → ℂ) ∈ M₁) (h0₂ : (0 : Y → ℂ) ∈ M₂) :
    let M₁₂ : Set (Y → ℂ) := { h | ∃ h₁ ∈ M₁, ∃ h₂ ∈ M₂, h = fun y => h₁ y + h₂ y }
    IsFiniteRankModule ν S A B M₁₂ ∧ (0 : Y → ℂ) ∈ M₁₂ ∧
      (∀ h₁ ∈ M₁, ∀ h₂ ∈ M₂, (fun y => h₁ y + h₂ y) ∈ M₁₂) := by
  intro M₁₂
  rcases hM₁ with ⟨hAinv, hBinv, hAB, h1_mem, h1_S, h1_add, h1_mul, d₁, e₁, he1_m, he1_sp⟩
  rcases hM₂ with ⟨_, _, _, h2_mem, h2_S, h2_add, h2_mul, d₂, e₂, he2_m, he2_sp⟩
  have h0₁₂ : (0 : Y → ℂ) ∈ M₁₂ := ⟨0, h0₁, 0, h0₂, by funext _; simp⟩
  have hmod : IsFiniteRankModule ν S A B M₁₂ := by
    refine ⟨hAinv, hBinv, hAB, ?_, ?_, ?_, ?_, d₁ + d₂, Fin.append e₁ e₂, ?_, ?_⟩
    · rintro h ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      exact ⟨(h1_mem h₁ hh₁).1.add (h2_mem h₂ hh₂).1, (h1_mem h₁ hh₁).2.add (h2_mem h₂ hh₂).2⟩
    · rintro h ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      exact ⟨⟨h₁ ∘ S, (h1_S h₁ hh₁).1, h₂ ∘ S, (h2_S h₂ hh₂).1, rfl⟩,
        ⟨h₁ ∘ S.symm, (h1_S h₁ hh₁).2, h₂ ∘ S.symm, (h2_S h₂ hh₂).2, rfl⟩⟩
    · rintro f g ⟨f₁, hf₁, f₂, hf₂, rfl⟩ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      refine ⟨fun y => f₁ y + g₁ y, h1_add f₁ g₁ hf₁ hg₁,
        fun y => f₂ y + g₂ y, h2_add f₂ g₂ hf₂ hg₂, ?_⟩
      funext y; ring
    · rintro c f hc_m hc_top ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      refine ⟨fun y => c y * f₁ y, h1_mul c f₁ hc_m hc_top hf₁,
        fun y => c y * f₂ y, h2_mul c f₂ hc_m hc_top hf₂, ?_⟩
      funext y; ring
    · intro r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · rw [Fin.append_left]
        exact ⟨e₁ i, he1_m i, 0, h0₂, by funext y; simp⟩
      · rw [Fin.append_right]
        exact ⟨0, h0₁, e₂ j, he2_m j, by funext y; simp⟩
    · rintro h ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      obtain ⟨c₁, hc1_m, hc1_eq⟩ := he1_sp h₁ hh₁
      obtain ⟨c₂, hc2_m, hc2_eq⟩ := he2_sp h₂ hh₂
      refine ⟨Fin.append c₁ c₂, fun r => Fin.addCases
        (fun i => by rw [Fin.append_left]; exact hc1_m i)
        (fun j => by rw [Fin.append_right]; exact hc2_m j) r, ?_⟩
      filter_upwards [hc1_eq, hc2_eq] with y hy1 hy2
      rw [hy1, hy2, Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left, Fin.append_left]
      · exact Finset.sum_congr rfl fun j _ => by rw [Fin.append_right, Fin.append_right]
  exact ⟨hmod, h0₁₂, fun h₁ hh₁ h₂ hh₂ => ⟨h₁, hh₁, h₂, hh₂, rfl⟩⟩

/-- Every `(B ⊔ Z)`-measurable indicator is `L^2`-approximated by finite linear combinations
of product indicators `1_E * 1_F` (`E ∈ B`, `F ∈ Z`). -/
private theorem indicator_sup_approx_prod {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {B Z : SubSigma Y}
    {S : Set Y} (hS : MeasurableSet[(B.sup Z).ms] S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (E F : Fin k → Set Y),
      (∀ i, MeasurableSet[B.ms] (E i) ∧ MeasurableSet[Z.ms] (F i)) ∧
      (eLpNorm (S.indicator (fun _ => (1 : ℂ)) -
        fun y => ∑ i : Fin k, a i * (E i).indicator (fun _ => (1 : ℂ)) y *
          (F i).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal < ε := by
  let P : Set (Set Y) := { U | ∃ E F, MeasurableSet[B.ms] E ∧ MeasurableSet[Z.ms] F ∧ U = E ∩ F }
  have hP_pi : IsPiSystem P := by
    rintro _ ⟨E₁, F₁, hE₁, hF₁, rfl⟩ _ ⟨E₂, F₂, hE₂, hF₂, rfl⟩ _
    exact ⟨E₁ ∩ E₂, F₁ ∩ F₂, hE₁.inter hE₂, hF₁.inter hF₂, by ext y; simp; tauto⟩
  have hP_gen : (B.sup Z).ms = MeasurableSpace.generateFrom P := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro E hE
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨E, Set.univ, hE, @MeasurableSet.univ Y Z.ms, (Set.inter_univ E).symm⟩
      · intro F hF
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, F, @MeasurableSet.univ Y B.ms, hF, (Set.univ_inter F).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨E, F, hE, hF, rfl⟩
      exact ((le_sup_left : B.ms ≤ B.ms ⊔ Z.ms) _ hE).inter ((le_sup_right : Z.ms ≤ B.ms ⊔ Z.ms) _ hF)
  let C : Set Y → Prop := fun U =>
    ∀ δ : ℝ, 0 < δ →
      ∃ (k : ℕ) (a : Fin k → ℂ) (E F : Fin k → Set Y),
        (∀ i, MeasurableSet[B.ms] (E i) ∧ MeasurableSet[Z.ms] (F i)) ∧
        (eLpNorm (U.indicator (fun _ => (1 : ℂ)) -
          fun y => ∑ i : Fin k, a i * (E i).indicator (fun _ => (1 : ℂ)) y *
            (F i).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal < δ
  have hC : ∀ U, MeasurableSet[(B.sup Z).ms] U → C U := by
    refine @MeasurableSpace.induction_on_inter Y (B.sup Z).ms (fun U _ => C U) P hP_gen hP_pi ?_ ?_ ?_ ?_
    · intro δ hδ
      exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simpa⟩
    · rintro _ ⟨E, F, hE, hF, rfl⟩ δ hδ
      refine ⟨1, fun _ => 1, fun _ => E, fun _ => F, fun _ => ⟨hE, hF⟩, ?_⟩
      have heq : (E ∩ F).indicator (fun _ => (1 : ℂ)) -
          (fun y => ∑ _i : Fin 1, (1 : ℂ) * E.indicator (fun _ => (1 : ℂ)) y *
            F.indicator (fun _ => (1 : ℂ)) y) = 0 := by
        funext y
        simp only [Pi.sub_apply, Pi.zero_apply, Finset.univ_unique, Finset.sum_singleton, one_mul]
        by_cases h1 : y ∈ E <;> by_cases h2 : y ∈ F <;> simp [h1, h2]
      rw [heq]; simpa using hδ
    · intro U hU ih δ hδ
      obtain ⟨k, a, E, F, hEF, hdist⟩ := ih δ hδ
      refine ⟨k + 1, Fin.snoc (fun i => -a i) 1, Fin.snoc E Set.univ, Fin.snoc F Set.univ, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [@MeasurableSet.univ Y B.ms, @MeasurableSet.univ Y Z.ms]
        · intro j; simpa using hEF j
      · have hU2 : MemLp (U.indicator (fun _ => (1 : ℂ))) 2 ν :=
          (memLp_const (1 : ℂ)).indicator ((B.sup Z).le _ hU).nullMeasurableSet
        have hsum2 : MemLp (fun y => ∑ j : Fin k, a j * (E j).indicator (fun _ => (1 : ℂ)) y *
            (F j).indicator (fun _ => (1 : ℂ)) y) 2 ν := by
          refine memLp_finset_sum Finset.univ fun j _ => ?_
          exact dt_memLp_two_of_top (memLp_top_of_bound
            (((aestronglyMeasurable_const.mul
              (aestronglyMeasurable_const.indicator (B.le _ (hEF j).1))).mul
              (aestronglyMeasurable_const.indicator (Z.le _ (hEF j).2)))) ‖a j‖
            (ae_of_all _ fun y => by
              by_cases h1 : y ∈ E j <;> by_cases h2 : y ∈ F j <;> simp [h1, h2]))
        have heq : Uᶜ.indicator (fun _ => (1 : ℂ)) -
            (fun y => ∑ i : Fin (k + 1), Fin.snoc (α := fun _ => ℂ) (fun j => -a j) (1 : ℂ) i *
              (Fin.snoc (α := fun _ => Set Y) E Set.univ i).indicator (fun _ => (1 : ℂ)) y *
              (Fin.snoc (α := fun _ => Set Y) F Set.univ i).indicator (fun _ => (1 : ℂ)) y) =
            -(U.indicator (fun _ => (1 : ℂ)) -
              fun y => ∑ j : Fin k, a j * (E j).indicator (fun _ => (1 : ℂ)) y *
                (F j).indicator (fun _ => (1 : ℂ)) y) := by
          funext y
          simp only [Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last, Set.indicator_univ, mul_one, neg_mul, Finset.sum_neg_distrib]
          by_cases hy : y ∈ U <;> simp [hy] <;> ring
        rw [heq, eLpNorm_two_neg_toReal (hU2.sub hsum2)]
        exact hdist
    · intro f hdisj hf_m ih δ hδ
      -- Tail of pairwise disjoint union vanishes in `L^2`.
      have hU_m : MeasurableSet (⋃ n : ℕ, f n) :=
        MeasurableSet.iUnion fun n => (B.sup Z).le _ (hf_m n)
      have htail := tendsto_measure_tail_disjoint_toReal (ν := ν) hdisj
        (fun n => (B.sup Z).le _ (hf_m n))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) ((δ / 2) ^ 2) (by positivity)
      have hN_tail : (ν (⋃ n ≥ N, f n)).toReal < (δ / 2) ^ 2 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
        exact h1
      -- Approximate each `f n` (`n < N`) within `δ / (2 * (N + 1))`.
      have hstep : ∀ n : Fin N,
          ∃ (k : ℕ) (a : Fin k → ℂ) (E F : Fin k → Set Y),
            (∀ i, MeasurableSet[B.ms] (E i) ∧ MeasurableSet[Z.ms] (F i)) ∧
            (eLpNorm ((f n.1).indicator (fun _ => (1 : ℂ)) -
              fun y => ∑ i : Fin k, a i * (E i).indicator (fun _ => (1 : ℂ)) y *
                (F i).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal < δ / (2 * ((N : ℝ) + 1)) :=
        fun n => ih n.1 (δ / (2 * ((N : ℝ) + 1))) (by positivity)
      choose kn an En Fn hEFn hdistn using hstep
      -- Concatenate the `N` finite sums into one `Fin (∑ n : Fin N, kn n)` sum via `Sigma`.
      let ι := Σ n : Fin N, Fin (kn n)
      let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, fun j => an (eι j).1 (eι j).2,
        fun j => En (eι j).1 (eι j).2, fun j => Fn (eι j).1 (eι j).2,
        fun j => hEFn (eι j).1 (eι j).2, ?_⟩
      let S_N : Y → ℂ := fun y => ∑ n : Fin N, (f n.1).indicator (fun _ => (1 : ℂ)) y
      let G_N : Y → ℂ := fun y =>
        ∑ j : Fin (Fintype.card ι), an (eι j).1 (eι j).2 *
          (En (eι j).1 (eι j).2).indicator (fun _ => (1 : ℂ)) y *
          (Fn (eι j).1 (eι j).2).indicator (fun _ => (1 : ℂ)) y
      have hGN_eq : G_N = fun y => ∑ n : Fin N,
          ∑ i : Fin (kn n), an n i * (En n i).indicator (fun _ => (1 : ℂ)) y *
            (Fn n i).indicator (fun _ => (1 : ℂ)) y := by
        funext y
        dsimp only [G_N]
        rw [Equiv.sum_comp eι (fun p : ι => an p.1 p.2 *
          (En p.1 p.2).indicator (fun _ => (1 : ℂ)) y *
          (Fn p.1 p.2).indicator (fun _ => (1 : ℂ)) y), Fintype.sum_sigma]
      have hU2 : MemLp ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ))) 2 ν :=
        (memLp_const (1 : ℂ)).indicator hU_m.nullMeasurableSet
      have hSN2 : MemLp S_N 2 ν :=
        memLp_finset_sum Finset.univ fun n _ =>
          (memLp_const (1 : ℂ)).indicator ((B.sup Z).le _ (hf_m n.1)).nullMeasurableSet
      have hGN2 : MemLp G_N 2 ν := by
        rw [hGN_eq]
        refine memLp_finset_sum Finset.univ fun n _ => memLp_finset_sum Finset.univ fun i _ => ?_
        refine dt_memLp_two_of_top (memLp_top_of_bound ?_ ‖an n i‖ (ae_of_all _ fun y => ?_))
        · exact (aestronglyMeasurable_const.mul
            (aestronglyMeasurable_const.indicator (B.le _ (hEFn n i).1))).mul
            (aestronglyMeasurable_const.indicator (Z.le _ (hEFn n i).2))
        · by_cases h1 : y ∈ En n i <;> by_cases h2 : y ∈ Fn n i <;> simp [h1, h2]
      -- Bound `‖1_U - S_N‖_2 < δ / 2`.
      have htail_L2 : (eLpNorm ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - S_N) 2 ν).toReal < δ / 2 := by
        have hdiff_eq : (⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - S_N =
            (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) := by
          funext y
          simp only [Pi.sub_apply, S_N]
          by_cases hmem : ∃ m : ℕ, y ∈ f m
          · obtain ⟨m, hm⟩ := hmem
            have hyU : y ∈ ⋃ n : ℕ, f n := Set.mem_iUnion.mpr ⟨m, hm⟩
            rw [Set.indicator_of_mem hyU]
            by_cases hmN : m < N
            · have hnot : y ∉ ⋃ n ≥ N, f n := by
                rintro hy'
                obtain ⟨n, hn, hyn⟩ := Set.mem_iUnion₂.mp hy'
                exact Set.disjoint_left.mp (hdisj (by omega : m ≠ n)) hm hyn
              rw [Set.indicator_of_notMem hnot, Finset.sum_eq_single ⟨m, hmN⟩]
              · simp [hm]
              · intro n _ hnm
                have hne : m ≠ n.1 := fun h => hnm (Fin.ext h.symm)
                simp [Set.disjoint_left.mp (hdisj hne) hm]
              · intro hnot'; exact (hnot' (Finset.mem_univ _)).elim
            · have hyT : y ∈ ⋃ n ≥ N, f n := Set.mem_iUnion₂.mpr ⟨m, by omega, hm⟩
              rw [Set.indicator_of_mem hyT, Finset.sum_eq_zero]
              · simp
              · intro n _
                have hne : m ≠ n.1 := by omega
                simp [Set.disjoint_left.mp (hdisj hne) hm]
          · push_neg at hmem
            have h1 : y ∉ ⋃ n : ℕ, f n := by simp [hmem]
            have h2 : y ∉ ⋃ n ≥ N, f n := by simp [hmem]
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Finset.sum_eq_zero]
            · simp
            · intro n _; simp [hmem n.1]
        have hsq : (eLpNorm ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - S_N) 2 ν).toReal ^ 2 <
            (δ / 2) ^ 2 := by
          rw [eLpNorm_two_sq_eq_integral (hU2.sub hSN2), hdiff_eq]
          have hT_m : MeasurableSet (⋃ n ≥ N, f n) :=
            MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => (B.sup Z).le _ (hf_m n)
          have hnorm_ind : (fun y => ‖(⋃ n ≥ N, f n).indicator (fun _ => (1 : ℂ)) y‖ ^ 2) =
              (⋃ n ≥ N, f n).indicator (fun _ => (1 : ℝ)) := by
            funext y; by_cases hy : y ∈ ⋃ n ≥ N, f n <;> simp [hy]
          rw [hnorm_ind, integral_indicator_one_real hT_m]
          exact hN_tail
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - S_N) 2 ν)]
      -- Bound `‖S_N - G_N‖_2 ≤ δ / 2`.
      have hSG_L2 : (eLpNorm (S_N - G_N) 2 ν).toReal ≤ δ / 2 := by
        let err : Fin N → Y → ℂ := fun n y =>
          (f n.1).indicator (fun _ => (1 : ℂ)) y -
            ∑ i : Fin (kn n), an n i * (En n i).indicator (fun _ => (1 : ℂ)) y *
              (Fn n i).indicator (fun _ => (1 : ℂ)) y
        have herr2 : ∀ n : Fin N, MemLp (err n) 2 ν := fun n =>
          ((memLp_const (1 : ℂ)).indicator ((B.sup Z).le _ (hf_m n.1)).nullMeasurableSet).sub
            (memLp_finset_sum Finset.univ fun i _ =>
              dt_memLp_two_of_top (memLp_top_of_bound
                ((aestronglyMeasurable_const.mul
                  (aestronglyMeasurable_const.indicator (B.le _ (hEFn n i).1))).mul
                  (aestronglyMeasurable_const.indicator (Z.le _ (hEFn n i).2)))
                ‖an n i‖ (ae_of_all _ fun y => by
                  by_cases h1 : y ∈ En n i <;> by_cases h2 : y ∈ Fn n i <;> simp [h1, h2])))
        have hsub_eq : S_N - G_N = ∑ n : Fin N, err n := by
          funext y; rw [hGN_eq]; simp [S_N, err, Finset.sum_sub_distrib]
        have hsum_le : ∀ s : Finset (Fin N),
            (eLpNorm (∑ n ∈ s, err n) 2 ν).toReal ≤ ∑ n ∈ s, (eLpNorm (err n) 2 ν).toReal := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s has ihs =>
            rw [Finset.sum_cons, Finset.sum_cons]
            calc (eLpNorm (err a + ∑ n ∈ s, err n) 2 ν).toReal
                ≤ (eLpNorm (err a) 2 ν).toReal + (eLpNorm (∑ n ∈ s, err n) 2 ν).toReal :=
                  eLpNorm_two_add_le (herr2 a) (memLp_finset_sum' s fun n _ => herr2 n)
              _ ≤ (eLpNorm (err a) 2 ν).toReal + ∑ n ∈ s, (eLpNorm (err n) 2 ν).toReal :=
                  add_le_add le_rfl ihs
        rw [hsub_eq]
        calc (eLpNorm (∑ n : Fin N, err n) 2 ν).toReal
            ≤ ∑ n : Fin N, (eLpNorm (err n) 2 ν).toReal := hsum_le Finset.univ
          _ ≤ ∑ _n : Fin N, (δ / (2 * ((N : ℝ) + 1))) :=
              Finset.sum_le_sum fun n _ => le_of_lt (hdistn n)
          _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by simp
          _ ≤ δ / 2 := by
              have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
              have hle : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hN1).mpr (by linarith)
              calc (N : ℝ) * (δ / (2 * ((N : ℝ) + 1)))
                  = ((N : ℝ) / ((N : ℝ) + 1)) * (δ / 2) := by field_simp
                _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
                _ = δ / 2 := one_mul _
      calc (eLpNorm ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - G_N) 2 ν).toReal
          ≤ (eLpNorm ((⋃ n : ℕ, f n).indicator (fun _ => (1 : ℂ)) - S_N) 2 ν).toReal +
              (eLpNorm (S_N - G_N) 2 ν).toReal :=
            eLpNorm_two_sub_triangle hU2 hSN2 hGN2
        _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le htail_L2 hSG_L2
        _ = δ := add_halves δ
  exact hC S hS ε hε

/-- Relativizing a compact extension `B → A` by joining with any invariant factor `Z`. -/
private theorem isCompactExtension_sup {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A B Z : SubSigma Y} (hZinv : IsInvFactor S Z) (hComp : IsCompactExtension ν S A B) :
    IsCompactExtension ν S (A.sup Z) (B.sup Z) := by
  rcases hComp with ⟨hAinv, hBinv, hAB, hDens⟩
  have hA'inv : IsInvFactor S (A.sup Z) := dt_isInvFactor_sup hAinv hZinv
  have hB'inv : IsInvFactor S (B.sup Z) := dt_isInvFactor_sup hBinv hZinv
  have hA'B' : (A.sup Z).ms ≤ (B.sup Z).ms := sup_le_sup_right hAB Z.ms
  refine ⟨hA'inv, hB'inv, hA'B', fun f hfB hf2 ε hε => ?_⟩
  -- Step 1: approximate `f` by a finite linear combination of `(B ⊔ Z)`-measurable indicators.
  obtain ⟨k, a, U, hU_m, hU_dist⟩ := exists_simple_approx_L2 (B.sup Z).le hfB hf2 (show 0 < ε / 3 by linarith)
  -- Step 2: approximate each `1_{U i}` by a finite sum of `1_E * 1_F`, and combine into one finite sum.
  let δ₁ : ℝ := ε / (3 * ((k : ℝ) + 1) * ((∑ i : Fin k, ‖a i‖) + 1))
  have hδ₁ : 0 < δ₁ := by
    dsimp only [δ₁]
    have hsum : 0 ≤ ∑ i : Fin k, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (a i)
    positivity
  choose m b E F hEF hEF_dist using fun i : Fin k =>
    indicator_sup_approx_prod (ν := ν) (hU_m i) hδ₁
  let ι := Σ i : Fin k, Fin (m i)
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N : ℕ := Fintype.card ι
  let coeff : Fin N → ℂ := fun j => a (eι j).1 * b (eι j).1 (eι j).2
  let E' : Fin N → Set Y := fun j => E (eι j).1 (eι j).2
  let F' : Fin N → Set Y := fun j => F (eι j).1 (eι j).2
  have hE'_m : ∀ j, MeasurableSet[B.ms] (E' j) := fun j => (hEF (eι j).1 (eι j).2).1
  have hF'_m : ∀ j, MeasurableSet[Z.ms] (F' j) := fun j => (hEF (eι j).1 (eι j).2).2
  let h_sim : Y → ℂ := fun y => ∑ i : Fin k, a i * (U i).indicator (fun _ => (1 : ℂ)) y
  let h_prod : Y → ℂ := fun y =>
    ∑ j : Fin N, coeff j * (E' j).indicator (fun _ => (1 : ℂ)) y *
      (F' j).indicator (fun _ => (1 : ℂ)) y
  have hh_sim2 : MemLp h_sim 2 ν :=
    memLp_finset_sum Finset.univ fun i _ =>
      ((memLp_const (a i)).indicator ((B.sup Z).le _ (hU_m i)).nullMeasurableSet).ae_eq
        (ae_of_all _ fun y => by by_cases hy : y ∈ U i <;> simp [hy])
  have hh_prod2 : MemLp h_prod 2 ν :=
    memLp_finset_sum Finset.univ fun j _ =>
      dt_memLp_two_of_top (memLp_top_of_bound
        ((aestronglyMeasurable_const.mul
          (aestronglyMeasurable_const.indicator (B.le _ (hE'_m j)))).mul
          (aestronglyMeasurable_const.indicator (Z.le _ (hF'_m j))))
        ‖coeff j‖ (ae_of_all _ fun y => by
          by_cases h1 : y ∈ E' j <;> by_cases h2 : y ∈ F' j <;> simp [h1, h2]))
  have hprod_dist : (eLpNorm (h_sim - h_prod) 2 ν).toReal ≤ ε / 3 := by
    have hprod_rew : h_prod = fun y => ∑ i : Fin k, a i *
        ∑ r : Fin (m i), b i r * (E i r).indicator (fun _ => (1 : ℂ)) y *
          (F i r).indicator (fun _ => (1 : ℂ)) y := by
      funext y; dsimp only [h_prod]
      rw [Equiv.sum_comp eι (fun p : ι => (a p.1 * b p.1 p.2) *
        (E p.1 p.2).indicator (fun _ => (1 : ℂ)) y *
        (F p.1 p.2).indicator (fun _ => (1 : ℂ)) y), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    let term : Fin k → Y → ℂ := fun i y =>
      a i * ((U i).indicator (fun _ => (1 : ℂ)) y -
        ∑ r : Fin (m i), b i r * (E i r).indicator (fun _ => (1 : ℂ)) y *
          (F i r).indicator (fun _ => (1 : ℂ)) y)
    have hterm2 : ∀ i : Fin k, MemLp (term i) 2 ν := fun i =>
      (((memLp_const (1 : ℂ)).indicator ((B.sup Z).le _ (hU_m i)).nullMeasurableSet).sub
        (memLp_finset_sum Finset.univ fun r _ =>
          dt_memLp_two_of_top (memLp_top_of_bound
            ((aestronglyMeasurable_const.mul
              (aestronglyMeasurable_const.indicator (B.le _ (hEF i r).1))).mul
              (aestronglyMeasurable_const.indicator (Z.le _ (hEF i r).2)))
            ‖b i r‖ (ae_of_all _ fun y => by
              by_cases h1 : y ∈ E i r <;> by_cases h2 : y ∈ F i r <;> simp [h1, h2])))).const_mul (a i)
    have hsub_eq : h_sim - h_prod = ∑ i : Fin k, term i := by
      funext y; rw [hprod_rew]; simp only [Pi.sub_apply, h_sim, Finset.sum_apply, term,
        ← Finset.sum_sub_distrib, ← mul_sub]
    have hsum_le : ∀ s : Finset (Fin k),
        (eLpNorm (∑ i ∈ s, term i) 2 ν).toReal ≤ ∑ i ∈ s, (eLpNorm (term i) 2 ν).toReal := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s his ihs =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact le_trans (eLpNorm_two_add_le (hterm2 i) (memLp_finset_sum' s fun j _ => hterm2 j))
          (add_le_add le_rfl ihs)
    have hterm_bound : ∀ i : Fin k, (eLpNorm (term i) 2 ν).toReal ≤ ε / (3 * ((k : ℝ) + 1)) := by
      intro i
      have hsmul : (eLpNorm (term i) 2 ν).toReal =
          ‖a i‖ * (eLpNorm ((U i).indicator (fun _ => (1 : ℂ)) -
            fun y => ∑ r : Fin (m i), b i r * (E i r).indicator (fun _ => (1 : ℂ)) y *
              (F i r).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal := by
        have hdiff2 : MemLp ((U i).indicator (fun _ => (1 : ℂ)) -
            fun y => ∑ r : Fin (m i), b i r * (E i r).indicator (fun _ => (1 : ℂ)) y *
              (F i r).indicator (fun _ => (1 : ℂ)) y) 2 ν :=
          ((memLp_const (1 : ℂ)).indicator ((B.sup Z).le _ (hU_m i)).nullMeasurableSet).sub
            (memLp_finset_sum Finset.univ fun r _ => dt_memLp_two_of_top (memLp_top_of_bound
              (((aestronglyMeasurable_const.mul
                (aestronglyMeasurable_const.indicator (B.le _ (hEF i r).1))).mul
                (aestronglyMeasurable_const.indicator (Z.le _ (hEF i r).2)))) ‖b i r‖
              (ae_of_all _ fun y => by
                by_cases h1 : y ∈ E i r <;> by_cases h2 : y ∈ F i r <;> simp [h1, h2])))
        exact eLpNorm_two_const_mul_toReal (a i) hdiff2
      rw [hsmul]
      have hsup : ‖a i‖ ≤ (∑ j : Fin k, ‖a j‖) + 1 :=
        le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)) (by linarith)
      calc ‖a i‖ * (eLpNorm _ 2 ν).toReal
          ≤ ((∑ j : Fin k, ‖a j‖) + 1) * δ₁ :=
            mul_le_mul hsup (le_of_lt (hEF_dist i)) ENNReal.toReal_nonneg (by linarith [norm_nonneg (a i)])
        _ = ε / (3 * ((k : ℝ) + 1)) := by
            dsimp only [δ₁]
            have hne : (∑ j : Fin k, ‖a j‖) + 1 ≠ 0 := by
              have : (0 : ℝ) ≤ ∑ j : Fin k, ‖a j‖ :=
                Finset.sum_nonneg fun j _ => norm_nonneg (a j)
              linarith
            field_simp
    rw [hsub_eq]
    calc (eLpNorm (∑ i : Fin k, term i) 2 ν).toReal
        ≤ ∑ i : Fin k, (eLpNorm (term i) 2 ν).toReal := hsum_le Finset.univ
      _ ≤ ∑ _i : Fin k, (ε / (3 * ((k : ℝ) + 1))) := Finset.sum_le_sum fun i _ => hterm_bound i
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * (ε / 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = ε / 3 := one_mul _
  -- Step 3: approximate each `1_{E' j}` by `g j ∈ M j` via `hComp`, lift to `M' j`, multiply by `coeff j * 1_{F' j}`, and sum!
  let δ₂ : ℝ := ε / (3 * ((N : ℝ) + 1) * ((∑ j : Fin N, ‖coeff j‖) + 1))
  have hδ₂ : 0 < δ₂ := by
    dsimp only [δ₂]
    have hsum : 0 ≤ ∑ j : Fin N, ‖coeff j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (coeff j)
    positivity
  choose Mj gj hMj_mod hgj_mem hgj_dist using fun j : Fin N =>
    hDens ((E' j).indicator (fun _ => (1 : ℂ)))
      ((stronglyMeasurable_const.indicator (hE'_m j)).aestronglyMeasurable)
      ((memLp_const (1 : ℂ)).indicator (B.le _ (hE'_m j)).nullMeasurableSet) δ₂ hδ₂
  choose Mj' hMj'_mod hMj'_lift using fun j : Fin N =>
    finiteRankModule_lift_sup hS hZinv (hMj_mod j)
  let piece : Fin N → Y → ℂ := fun j y =>
    (coeff j * (F' j).indicator (fun _ => (1 : ℂ)) y) * gj j y
  have hpiece_mem : ∀ j : Fin N, piece j ∈ Mj' j := fun j =>
    hMj'_lift j (gj j) (hgj_mem j) (fun y => coeff j * (F' j).indicator (fun _ => (1 : ℂ)) y)
      (measurable_const.mul (measurable_const.indicator (hF'_m j)))
      (memLp_top_of_bound
        (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.indicator (Z.le _ (hF'_m j))))
        ‖coeff j‖ (ae_of_all _ fun y => by by_cases hy : y ∈ F' j <;> simp [hy]))
  have h0_Mj' : ∀ j : Fin N, (0 : Y → ℂ) ∈ Mj' j := fun j => by
    have h0 := (hMj'_mod j).2.2.2.2.2.2.1 (fun _ => 0) (piece j) measurable_const
      (memLp_const (0 : ℂ)) (hpiece_mem j)
    convert h0 using 1; funext _; simp
  -- Combine `Mj' 0, ..., Mj' (N-1)` by induction on `n ≤ N`.
  have hcombine : ∀ n : ℕ, (hn : n ≤ N) →
      ∃ Mtot : Set (Y → ℂ), IsFiniteRankModule ν S (A.sup Z) (B.sup Z) Mtot ∧
        (0 : Y → ℂ) ∈ Mtot ∧
        (fun y => ∑ j : Fin n, piece ⟨j.1, lt_of_lt_of_le j.2 hn⟩ y) ∈ Mtot := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{0}, finiteRankModule_zero hA'inv hB'inv hA'B', Set.mem_singleton 0, ?_⟩
      change (fun _ : Y => (0 : ℂ)) ∈ _
      exact Set.mem_singleton 0
    | succ n ihn =>
      intro hn
      obtain ⟨Mprev, hMp_mod, hMp0, hMp_sum⟩ := ihn (Nat.le_of_succ_le hn)
      obtain ⟨hMt_mod, hMt0, hMt_add⟩ :=
        finiteRankModule_sum hMp_mod (hMj'_mod ⟨n, hn⟩) hMp0 (h0_Mj' ⟨n, hn⟩)
      refine ⟨_, hMt_mod, hMt0, ?_⟩
      have heq : (fun y => ∑ j : Fin (n + 1), piece ⟨j.1, lt_of_lt_of_le j.2 hn⟩ y) =
          fun y => (∑ j : Fin n, piece ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hn)⟩ y) +
            piece ⟨n, hn⟩ y := by
        funext y; rw [Fin.sum_univ_castSucc]; rfl
      rw [heq]
      exact hMt_add _ hMp_sum _ (hpiece_mem ⟨n, hn⟩)
  obtain ⟨Mtot, hMtot_mod, _, hsum_mem⟩ := hcombine N le_rfl
  let g_final : Y → ℂ := fun y => ∑ j : Fin N, piece j y
  have hg_final_mem : g_final ∈ Mtot := by simpa [g_final] using hsum_mem
  have hg_final2 : MemLp g_final 2 ν := (hMtot_mod.2.2.2.1 g_final hg_final_mem).2
  have hfinal_dist : (eLpNorm (h_prod - g_final) 2 ν).toReal ≤ ε / 3 := by
    let diff : Fin N → Y → ℂ := fun j y =>
      (coeff j * (F' j).indicator (fun _ => (1 : ℂ)) y) *
        ((E' j).indicator (fun _ => (1 : ℂ)) y - gj j y)
    have hdiff2 : ∀ j : Fin N, MemLp (diff j) 2 ν := fun j =>
      memLp_two_mul_of_top
        (memLp_top_of_bound
          (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.indicator (Z.le _ (hF'_m j))))
          ‖coeff j‖ (ae_of_all _ fun y => by by_cases hy : y ∈ F' j <;> simp [hy]))
        (((memLp_const (1 : ℂ)).indicator (B.le _ (hE'_m j)).nullMeasurableSet).sub ((hMj_mod j).2.2.2.1 (gj j) (hgj_mem j)).2)
    have hsub_eq : h_prod - g_final = ∑ j : Fin N, diff j := by
      funext y
      simp only [Pi.sub_apply, h_prod, g_final, piece, diff, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum_le : ∀ s : Finset (Fin N),
        (eLpNorm (∑ j ∈ s, diff j) 2 ν).toReal ≤ ∑ j ∈ s, (eLpNorm (diff j) 2 ν).toReal := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hjs ihs =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact le_trans (eLpNorm_two_add_le (hdiff2 j) (memLp_finset_sum' s fun r _ => hdiff2 r))
          (add_le_add le_rfl ihs)
    have hdiff_bound : ∀ j : Fin N, (eLpNorm (diff j) 2 ν).toReal ≤ ε / (3 * ((N : ℝ) + 1)) := by
      intro j
      have hle_j : (eLpNorm (diff j) 2 ν).toReal ≤
          ‖coeff j‖ * (eLpNorm ((E' j).indicator (fun _ => (1 : ℂ)) - gj j) 2 ν).toReal := by
        have hsq : (eLpNorm (diff j) 2 ν).toReal ^ 2 ≤
            (‖coeff j‖ * (eLpNorm ((E' j).indicator (fun _ => (1 : ℂ)) - gj j) 2 ν).toReal) ^ 2 := by
          rw [eLpNorm_two_sq_eq_integral (hdiff2 j), mul_pow,
            eLpNorm_two_sq_eq_integral (((memLp_const (1 : ℂ)).indicator (B.le _ (hE'_m j)).nullMeasurableSet).sub
              ((hMj_mod j).2.2.2.1 (gj j) (hgj_mem j)).2), ← integral_const_mul]
          refine integral_mono
            ((memLp_two_iff_integrable_sq_norm (hdiff2 j).aestronglyMeasurable).mp (hdiff2 j))
            (((memLp_two_iff_integrable_sq_norm (((memLp_const (1 : ℂ)).indicator (B.le _ (hE'_m j)).nullMeasurableSet).sub
              ((hMj_mod j).2.2.2.1 (gj j) (hgj_mem j)).2).aestronglyMeasurable).mp
              (((memLp_const (1 : ℂ)).indicator (B.le _ (hE'_m j)).nullMeasurableSet).sub
                ((hMj_mod j).2.2.2.1 (gj j) (hgj_mem j)).2)).const_mul (‖coeff j‖ ^ 2))
            fun y => ?_
          dsimp only [diff]
          by_cases hy : y ∈ F' j
          · simp [hy, norm_mul, mul_pow]
          · simp only [hy, Set.indicator_of_notMem, not_false_eq_true, mul_zero, zero_mul,
              norm_zero, zero_pow two_ne_zero]
            positivity
        have hprod_nn : 0 ≤ ‖coeff j‖ * (eLpNorm ((E' j).indicator (fun _ => (1 : ℂ)) - gj j) 2 ν).toReal :=
          mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (diff j) 2 ν), hprod_nn]
      have hsup : ‖coeff j‖ ≤ (∑ r : Fin N, ‖coeff r‖) + 1 :=
        le_trans (Finset.single_le_sum (fun r _ => norm_nonneg (coeff r)) (Finset.mem_univ j)) (by linarith)
      calc (eLpNorm (diff j) 2 ν).toReal
          ≤ ‖coeff j‖ * (eLpNorm ((E' j).indicator (fun _ => (1 : ℂ)) - gj j) 2 ν).toReal := hle_j
        _ ≤ ((∑ r : Fin N, ‖coeff r‖) + 1) * δ₂ :=
            mul_le_mul hsup (le_of_lt (hgj_dist j)) ENNReal.toReal_nonneg
              (by linarith [norm_nonneg (coeff j)])
        _ = ε / (3 * ((N : ℝ) + 1)) := by
            dsimp only [δ₂]
            have hne : (∑ r : Fin N, ‖coeff r‖) + 1 ≠ 0 := by
              have : (0 : ℝ) ≤ ∑ r : Fin N, ‖coeff r‖ :=
                Finset.sum_nonneg fun r _ => norm_nonneg (coeff r)
              linarith
            field_simp
    rw [hsub_eq]
    calc (eLpNorm (∑ j : Fin N, diff j) 2 ν).toReal
        ≤ ∑ j : Fin N, (eLpNorm (diff j) 2 ν).toReal := hsum_le Finset.univ
      _ ≤ ∑ _j : Fin N, (ε / (3 * ((N : ℝ) + 1))) := Finset.sum_le_sum fun j _ => hdiff_bound j
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = ε / 3 := one_mul _
  refine ⟨Mtot, g_final, hMtot_mod, hg_final_mem, ?_⟩
  calc (eLpNorm (f - g_final) 2 ν).toReal
      ≤ (eLpNorm (f - h_sim) 2 ν).toReal + (eLpNorm (h_sim - g_final) 2 ν).toReal :=
        eLpNorm_two_sub_triangle hf2 hh_sim2 hg_final2
    _ ≤ (eLpNorm (f - h_sim) 2 ν).toReal +
          ((eLpNorm (h_sim - h_prod) 2 ν).toReal + (eLpNorm (h_prod - g_final) 2 ν).toReal) :=
        add_le_add le_rfl (eLpNorm_two_sub_triangle hh_sim2 hh_prod2 hg_final2)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_lt_of_le hU_dist (add_le_add hprod_dist hfinal_dist)
    _ = ε := by ring

/-- Relativizing any distal tower `IsDistalOver ν S (SubSigma.bot Y) C` over any invariant factor `Z`. -/
theorem isDistalOver_sup {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {Z C : SubSigma Y} (hZinv : IsInvFactor S Z)
    (hDistal : IsDistalOver ν S (SubSigma.bot Y) C) :
    IsDistalOver ν S Z (C.sup Z) := by
  induction hDistal with
  | base _ =>
    have heq : (SubSigma.bot Y).sup Z = Z := dt_subSigma_ext (bot_sup_eq Z.ms)
    rw [heq]
    exact IsDistalOver.base hZinv
  | compact _ hComp ih =>
    exact IsDistalOver.compact ih (isCompactExtension_sup hS hZinv hComp)
  | @limit F hMono _ ih =>
    have heq : (SubSigma.iSup F).sup Z = SubSigma.iSup (fun n => (F n).sup Z) := by
      apply dt_subSigma_ext
      apply le_antisymm
      · exact sup_le (iSup_le fun n => le_iSup_of_le n le_sup_left)
          (le_iSup_of_le 0 le_sup_right)
      · exact iSup_le fun n => sup_le (le_sup_of_le_left (le_iSup (fun n => (F n).ms) n)) le_sup_right
    rw [heq]
    exact IsDistalOver.limit (fun n => sup_le_sup_right (hMono n) Z.ms) ih

def WithMS (Y : Type*) (_ : MeasurableSpace Y) := Y

instance instMeasurableSpaceWithMS {Y : Type*} (m : MeasurableSpace Y) :
    MeasurableSpace (WithMS Y m) := m

open ProbabilityTheory in
open scoped ProbabilityTheory in
/-- Invariance of the relative independent square `ν ⊗_A ν` under `S × S`. -/
theorem measurePreserving_relIndepSquare
    {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) :
    MeasurePreserving (S.prodCongr S) (relIndepSquare ν A.ms A.le) (relIndepSquare ν A.ms A.le) := by
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  let μt : Measure (WithMS Y A.ms) := ν.trim A.le
  let κ' : Kernel (WithMS Y A.ms) Y := κ
  have hμt_univ : μt Set.univ = 1 := by
    change (ν.trim A.le) Set.univ = 1
    rw [trim_measurableSet_eq A.le (@MeasurableSet.univ Y A.ms), measure_univ]
  letI : IsProbabilityMeasure μt := ⟨hμt_univ⟩
  haveI : IsMarkovKernel κ' :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν inferInstance
  have htrim_lint : ∀ g : Y → ℝ≥0∞, Measurable[A.ms] g →
      ∫⁻ y, g y ∂(ν.trim A.le) = ∫⁻ y, g y ∂ν := fun g hg => lintegral_trim A.le hg
  have hκ_ae : ∀ s : Set Y, MeasurableSet s → ∀ᵐ y ∂ν, κ y (S ⁻¹' s) = κ (S y) s := by
    intro s hs
    have h1 : (fun y => (κ y).real (S ⁻¹' s)) =ᵐ[ν]
        ν[(S ⁻¹' s).indicator (fun _ => (1 : ℝ)) | A.ms] :=
      condExpKernel_ae_eq_condExp A.le (S.measurable hs)
    have h2 : (fun y => (κ y).real s) =ᵐ[ν]
        ν[s.indicator (fun _ => (1 : ℝ)) | A.ms] :=
      condExpKernel_ae_eq_condExp A.le hs
    have h2S : (fun y => (κ (S y)).real s) =ᵐ[ν]
        fun y => (ν[s.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y) :=
      hS.quasiMeasurePreserving.ae_eq_comp h2
    have h3 : ν[fun y => s.indicator (fun _ => (1 : ℝ)) (S y) | A.ms] =ᵐ[ν]
        fun y => (ν[s.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y) :=
      dt_condExp_comp_invFactor hS hA ((integrable_const (1 : ℝ)).indicator hs)
    have hind : (fun y => s.indicator (fun _ => (1 : ℝ)) (S y)) =
        (S ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
      funext y; by_cases hy : S y ∈ s <;> simp [hy]
    rw [hind] at h3
    filter_upwards [h1, h2S, h3] with y hy1 hy2 hy3
    have hreal : (κ y (S ⁻¹' s)).toReal = (κ (S y) s).toReal := by
      simpa [measureReal_def] using hy1.trans (hy3.trans hy2.symm)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (κ y) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (κ (S y)) _)]
    exact congrArg ENNReal.ofReal hreal
  have hrect : ∀ y (s t : Set Y), MeasurableSet s → MeasurableSet t →
      (κ' ×ₖ κ') y (s ×ˢ t) = κ y s * κ y t := by
    intro y s t hs ht
    rw [Kernel.prod_apply' κ' κ' y (hs.prod ht)]
    have hslice : (fun b => κ' y (Prod.mk b ⁻¹' (s ×ˢ t))) = s.indicator (fun _ => κ y t) := by
      funext b
      by_cases hb : b ∈ s
      · have : Prod.mk b ⁻¹' (s ×ˢ t) = t := by ext x; simp [hb]
        rw [this, Set.indicator_of_mem hb]; rfl
      · have : Prod.mk b ⁻¹' (s ×ˢ t) = ∅ := by ext x; simp [hb]
        rw [this, measure_empty, Set.indicator_of_notMem hb]
    rw [hslice, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rfl
  have hsq_rect : ∀ (s t : Set Y), MeasurableSet s → MeasurableSet t →
      relIndepSquare ν A.ms A.le (s ×ˢ t) = ∫⁻ y, κ y s * κ y t ∂ν := by
    intro s t hs ht
    change (μt.bind (κ' ×ₖ κ')) (s ×ˢ t) = _
    rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
    have hm_prod : Measurable[A.ms] (fun y => (κ' ×ₖ κ') y (s ×ˢ t)) :=
      (κ' ×ₖ κ').measurable_coe (hs.prod ht)
    change ∫⁻ y : Y, (κ' ×ₖ κ') y (s ×ˢ t) ∂(ν.trim A.le) = _
    rw [htrim_lint _ hm_prod]
    exact lintegral_congr fun y => hrect y s t hs ht
  refine ⟨(S.prodCongr S).measurable, ?_⟩
  let μsq := relIndepSquare ν A.ms A.le
  letI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure ν A.ms A.le
  have hμ₁_univ : μsq.map (S.prodCongr S) Set.univ = 1 := by
    rw [Measure.map_apply (S.prodCongr S).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  letI : IsProbabilityMeasure (μsq.map (S.prodCongr S)) := ⟨hμ₁_univ⟩
  let R : Set (Set (Y × Y)) :=
    { W | ∃ s t : Set Y, MeasurableSet s ∧ MeasurableSet t ∧ W = s ×ˢ t }
  have hR_pi : IsPiSystem R := by
    rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂, by ext ⟨x, y⟩; simp; tauto⟩
  have hR_gen : (mY.prod mY) = MeasurableSpace.generateFrom R := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro W hW
        rcases hW with ⟨s, hs, rfl⟩
        have heq : (Prod.fst : Y × Y → Y) ⁻¹' s = s ×ˢ (Set.univ : Set Y) := by ext ⟨x, y⟩; simp
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, MeasurableSet.univ, rfl⟩
      · intro W hW
        rcases hW with ⟨t, ht, rfl⟩
        have heq : (Prod.snd : Y × Y → Y) ⁻¹' t = (Set.univ : Set Y) ×ˢ t := by ext ⟨x, y⟩; simp
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, t, MeasurableSet.univ, ht, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, t, hs, ht, rfl⟩
      exact hs.prod ht
  apply Measure.ext
  refine MeasurableSpace.induction_on_inter hR_gen hR_pi ?_ ?_ ?_ ?_
  · rw [measure_empty, measure_empty]
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    rw [Measure.map_apply (S.prodCongr S).measurable (hs.prod ht)]
    have hpre : (S.prodCongr S) ⁻¹' (s ×ˢ t) = (S ⁻¹' s) ×ˢ (S ⁻¹' t) := rfl
    rw [hpre, show μsq ((S ⁻¹' s) ×ˢ (S ⁻¹' t)) = ∫⁻ y, κ y (S ⁻¹' s) * κ y (S ⁻¹' t) ∂ν from
        hsq_rect (S ⁻¹' s) (S ⁻¹' t) (S.measurable hs) (S.measurable ht),
      show μsq (s ×ˢ t) = ∫⁻ y, κ y s * κ y t ∂ν from hsq_rect s t hs ht]
    have hae : (fun y => κ y (S ⁻¹' s) * κ y (S ⁻¹' t)) =ᵐ[ν] fun y => κ (S y) s * κ (S y) t := by
      filter_upwards [hκ_ae s hs, hκ_ae t ht] with y hys hyt
      rw [hys, hyt]
    rw [lintegral_congr_ae hae]
    have hmul_m : Measurable (fun y => κ y s * κ y t) :=
      ((measurable_condExpKernel (μ := ν) (m := A.ms) hs).mono A.le le_rfl).mul
        ((measurable_condExpKernel (μ := ν) (m := A.ms) ht).mono A.le le_rfl)
    have hcomp := lintegral_map (μ := ν) hmul_m S.measurable
    rw [hS.map_eq] at hcomp
    exact hcomp.symm
  · intro W hW ih
    rw [measure_compl hW (measure_ne_top _ _), measure_compl hW (measure_ne_top _ _),
      ih, measure_univ, measure_univ]
  · intro F hdisj hFm ih
    rw [measure_iUnion hdisj hFm, measure_iUnion hdisj hFm]
    exact tsum_congr ih
private theorem isInvFactor_invariants {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    IsInvFactor T ⟨MeasurableSpace.invariants (T : X → X), invariants_le_ambient _⟩ := by
  unfold IsInvFactor
  ext s
  simp only [MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨t, ⟨ht_m, ht_inv⟩, rfl⟩
    rw [ht_inv]
    exact ⟨ht_m, ht_inv⟩
  · rintro ⟨hs_m, hs_inv⟩
    exact ⟨s, ⟨hs_m, hs_inv⟩, hs_inv⟩

private theorem measurePreserving_cubeMeasure
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    ∀ n : ℕ, MeasurePreserving (cubeShift S n) (cubeMeasure ν S n) (cubeMeasure ν S n)
  | 0 => by
    let f : Y → (Cube 0 → Y) := fun y _ => y
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
    refine ⟨(cubeShift S 0).measurable, ?_⟩
    change Measure.map (cubeShift S 0) (ν.map f) = ν.map f
    rw [Measure.map_map (cubeShift S 0).measurable hf]
    have hcomp : (cubeShift S 0 : (Cube 0 → Y) → (Cube 0 → Y)) ∘ f = f ∘ S := rfl
    rw [hcomp, ← Measure.map_map hf S.measurable, hS.map_eq]
  | n + 1 => by
    have ih := measurePreserving_cubeMeasure ν S hS n
    let prev := cubeMeasurePair ν S n
    letI : IsProbabilityMeasure prev.1 := prev.2
    let I : SubSigma (Cube n → Y) :=
      ⟨MeasurableSpace.invariants (cubeShift S n : (Cube n → Y) → (Cube n → Y)),
        invariants_le_ambient _⟩
    have hsq := measurePreserving_relIndepSquare prev.1 (cubeShift S n) ih I
      (isInvFactor_invariants (cubeShift S n))
    let e := cubeSplitEquiv Y n
    refine ⟨(cubeShift S (n + 1)).measurable, ?_⟩
    change Measure.map (cubeShift S (n + 1)) ((relIndepSquare prev.1 I.ms I.le).map e) =
      (relIndepSquare prev.1 I.ms I.le).map e
    rw [Measure.map_map (cubeShift S (n + 1)).measurable e.measurable]
    have hcomp : (cubeShift S (n + 1) : (Cube (n + 1) → Y) → (Cube (n + 1) → Y)) ∘ e =
        e ∘ ((cubeShift S n).prodCongr (cubeShift S n)) := by
      funext ⟨c₀, c₁⟩ v
      change S (if v 0 then c₁ (v ∘ Fin.succ) else c₀ (v ∘ Fin.succ)) =
        if v 0 then S (c₁ (v ∘ Fin.succ)) else S (c₀ (v ∘ Fin.succ))
      cases v 0 <;> rfl
    rw [hcomp, ← Measure.map_map e.measurable ((cubeShift S n).prodCongr (cubeShift S n)).measurable,
      hsq.map_eq]

private theorem isInvFactor_hostKraInfFactor
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    IsInvFactor S ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩ := by
  have hk : ∀ k : ℕ, IsInvFactor S ⟨hostKraFactor ν S k, hostKraFactor_le ν S k⟩ := by
    intro k
    cases k with
    | zero => exact isInvFactor_invariants S
    | succ k =>
      let n := k + 2
      let μc := cubeMeasure ν S n
      let T := cubeShift S n
      let π₀ : (Cube n → Y) → Y := fun c => c (fun _ => false)
      have hT : MeasurePreserving T μc μc := measurePreserving_cubeMeasure ν S hS n
      have hTs : MeasurePreserving T.symm μc μc := mp_symm hT
      have hface_T : ∀ B : Set (Cube n → Y),
          MeasurableSet[faceSigma Y n] B → MeasurableSet[faceSigma Y n] (T ⁻¹' B) := by
        rintro _ ⟨U, hU, rfl⟩
        let eF : ({u : Cube n // u ≠ fun _ => false} → Y) ≃ᵐ
            ({u : Cube n // u ≠ fun _ => false} → Y) :=
          MeasurableEquiv.piCongrRight fun _ => S
        exact ⟨eF ⁻¹' U, eF.measurable hU, rfl⟩
      have hface_Ts : ∀ B : Set (Cube n → Y),
          MeasurableSet[faceSigma Y n] B → MeasurableSet[faceSigma Y n] (T.symm ⁻¹' B) := by
        rintro _ ⟨U, hU, rfl⟩
        let eF : ({u : Cube n // u ≠ fun _ => false} → Y) ≃ᵐ
            ({u : Cube n // u ≠ fun _ => false} → Y) :=
          MeasurableEquiv.piCongrRight fun _ => S.symm
        exact ⟨eF ⁻¹' U, eF.measurable hU, rfl⟩
      unfold IsInvFactor
      ext A
      simp only [MeasurableSpace.measurableSet_comap]
      constructor
      · rintro ⟨A₀, ⟨hA₀_m, B, hB_f, hB0⟩, rfl⟩
        refine ⟨S.measurable hA₀_m, T ⁻¹' B, hface_T B hB_f, ?_⟩
        have hsd : symmDiff (π₀ ⁻¹' (S ⁻¹' A₀)) (T ⁻¹' B) =
            T ⁻¹' (symmDiff (π₀ ⁻¹' A₀) B) := by
          have h1 : π₀ ⁻¹' (S ⁻¹' A₀) = T ⁻¹' (π₀ ⁻¹' A₀) := rfl
          rw [h1, Set.preimage_symmDiff]
        rw [hsd, hT.measure_preimage_emb T.measurableEmbedding, hB0]
      · rintro ⟨hA_m, B, hB_f, hB0⟩
        refine ⟨S.symm ⁻¹' A, ⟨S.symm.measurable hA_m, T.symm ⁻¹' B, hface_Ts B hB_f, ?_⟩,
          by ext y; simp⟩
        have hsd : symmDiff (π₀ ⁻¹' (S.symm ⁻¹' A)) (T.symm ⁻¹' B) =
            T.symm ⁻¹' (symmDiff (π₀ ⁻¹' A) B) := by
          have h1 : π₀ ⁻¹' (S.symm ⁻¹' A) = T.symm ⁻¹' (π₀ ⁻¹' A) := rfl
          rw [h1, Set.preimage_symmDiff]
        rw [hsd, hTs.measure_preimage_emb T.symm.measurableEmbedding, hB0]
  exact isInvFactor_iSup hk

/-- **Lemma A.2** (Relativized distal tower over `Z_∞(Y, S)`):
if `(Y, ν, S)` is an ergodic invertible distal standard system (`IsDistalFactor ν S (SubSigma.top Y)`),
then `Y` is a distal extension of `Z_∞(Y, S)` (`IsDistalOver ν S ⟨hostKraInfFactor ν S, ...⟩ (SubSigma.top Y)`). -/
theorem lem_A_2_rel_tower
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (hDistal : IsDistalFactor ν S (SubSigma.top Y)) :
    let Zinf : SubSigma Y := ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩
    IsDistalOver ν S Zinf (SubSigma.top Y) := by
  intro Zinf
  have hZinv : IsInvFactor S Zinf := isInvFactor_hostKraInfFactor ν S hS.toMeasurePreserving
  have hrel := isDistalOver_sup hS.toMeasurePreserving hZinv hDistal
  have htop : (SubSigma.top Y).sup Zinf = SubSigma.top Y :=
    dt_subSigma_ext (sup_eq_left.mpr Zinf.le)
  rwa [htop] at hrel

end ReturnTimes
