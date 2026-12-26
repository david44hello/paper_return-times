-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Proofs.TransferAndSimNil
public import ReturnTimesLean.Infra.NaturalExtension
import ReturnTimesLean.Infra.ErgodicDecomposition
import ReturnTimesLean.Proofs.NilManifoldRealization
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sections 5.4–5.5 — Commuting-Action Change of Direction, Closure of (b), and Theorem 5.5

Formalizes:
- `lem_5_4_closure_b` (Lemma 5.4): closure of property (b) (universal ordinary return times)
  under appending a compact metric block, via the commuting-action change of direction
  `R = Φ_D^p Φ_V` and BFKO condition `(⊥)`;
- `thm_5_5_closure` (Theorem 5.5): full closure of `AdmissibleOrbit` on a Borel conull set
  `Y' ⊆ Y` for any compact metric system `(Y, ν, S)` (possibly non-ergodic) and distinct nonzero
  speeds `b : Fin K → ℤ`.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal Manifold

/-! ### Cesàro averages -/

private lemma norm_cesaro_sub_le (u v : ℕ → ℂ) (N : ℕ) :
    ‖cesaro N u - cesaro N v‖ ≤ cesaro N (fun n => ‖u n - v n‖) := by
  unfold cesaro
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private lemma cesaro_mono {p q : ℕ → ℝ} (h : ∀ n, p n ≤ q n) (N : ℕ) :
    cesaro N p ≤ cesaro N q := by
  unfold cesaro
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h n) (by positivity)

private lemma cesaro_const_le {C : ℝ} (hC : 0 ≤ C) (N : ℕ) : cesaro N (fun _ => C) ≤ C := by
  unfold cesaro
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simpa using hC
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

private lemma cesaro_add' {𝕜 : Type*} [DivisionRing 𝕜] (u v : ℕ → 𝕜) (N : ℕ) :
    cesaro N (fun n => u n + v n) = cesaro N u + cesaro N v := by
  unfold cesaro
  rw [Finset.sum_add_distrib, mul_add]

private lemma cesaro_const_mul (c : ℂ) (u : ℕ → ℂ) (N : ℕ) :
    cesaro N (fun n => c * u n) = c * cesaro N u := by
  unfold cesaro
  rw [← Finset.mul_sum]
  ring

private lemma cesaro_const_mul_real (c : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    cesaro N (fun n => c * u n) = c * cesaro N u := by
  unfold cesaro
  rw [← Finset.mul_sum]
  ring

private lemma cesaro_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (N : ℕ) :
    cesaro N (fun n => ∑ i ∈ s, u i n) = ∑ i ∈ s, cesaro N (u i) := by
  unfold cesaro
  rw [Finset.sum_comm, Finset.mul_sum]

/-- A sequence whose averages are approximated by convergent averages has convergent averages. -/
private lemma cesaro_conv_of_approx (u : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℂ,
      (∃ L : ℂ, Tendsto (fun N => cesaro N v) atTop (𝓝 L)) ∧
      ∀ᶠ N : ℕ in atTop, ‖cesaro N u - cesaro N v‖ ≤ ε) :
    ∃ L : ℂ, Tendsto (fun N => cesaro N u) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨v, ⟨L, hL⟩, hv⟩ := h (ε / 5) (by positivity)
  obtain ⟨N₁, h1⟩ := Metric.tendsto_atTop.mp hL (ε / 5) (by positivity)
  obtain ⟨N₂, h2⟩ := eventually_atTop.mp hv
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a1 := h1 n (le_trans (le_max_left _ _) hn)
  have a2 := h1 (max N₁ N₂) (le_max_left _ _)
  have b1 := h2 n (le_trans (le_max_right _ _) hn)
  have b2 := h2 (max N₁ N₂) (le_max_right _ _)
  rw [dist_eq_norm] at a1 a2 ⊢
  generalize max N₁ N₂ = m at a2 b2 ⊢
  have e : cesaro n u - cesaro m u =
      ((cesaro n u - cesaro n v) + (cesaro n v - L)) -
        ((cesaro m u - cesaro m v) + (cesaro m v - L)) := by ring
  rw [e]
  have c1 := norm_sub_le ((cesaro n u - cesaro n v) + (cesaro n v - L))
    ((cesaro m u - cesaro m v) + (cesaro m v - L))
  have c2 := norm_add_le (cesaro n u - cesaro n v) (cesaro n v - L)
  have c3 := norm_add_le (cesaro m u - cesaro m v) (cesaro m v - L)
  linarith

/-! ### Universal weights -/

/-- `a` is a good weight for every probability-preserving target and bounded observable. -/
private def UnivWeight (a : ℕ → ℂ) : Prop :=
  ∀ (Y₂ : Type) [MeasurableSpace Y₂] (ν₂ : Measure Y₂) [IsProbabilityMeasure ν₂]
    (S₂ : Y₂ → Y₂), MeasurePreserving S₂ ν₂ ν₂ → ∀ G : Y₂ → ℂ, MemLp G ⊤ ν₂ →
      ∀ᵐ y₂ ∂ν₂, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ => a n * G (S₂^[n] y₂))) atTop (𝓝 L)

private lemma univ_zero : UnivWeight (fun _ => 0) := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  refine Eventually.of_forall fun y₂ => ⟨0, ?_⟩
  simp [cesaro]

private lemma univ_add {a a' : ℕ → ℂ} (h : UnivWeight a) (h' : UnivWeight a') :
    UnivWeight (fun n => a n + a' n) := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  filter_upwards [h Y₂ ν₂ S₂ hS₂ G hG, h' Y₂ ν₂ S₂ hS₂ G hG] with y₂ h1 h2
  obtain ⟨L, hL⟩ := h1
  obtain ⟨L', hL'⟩ := h2
  refine ⟨L + L', (hL.add hL').congr fun N => ?_⟩
  rw [← cesaro_add']
  congr 1
  funext n
  ring

private lemma univ_const_mul (c : ℂ) {a : ℕ → ℂ} (h : UnivWeight a) :
    UnivWeight (fun n => c * a n) := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  filter_upwards [h Y₂ ν₂ S₂ hS₂ G hG] with y₂ h1
  obtain ⟨L, hL⟩ := h1
  refine ⟨c * L, (hL.const_mul c).congr fun N => ?_⟩
  rw [← cesaro_const_mul]
  congr 1
  funext n
  ring

private lemma univ_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, UnivWeight (a i)) : UnivWeight (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact univ_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma ae_orbit_bound {Y₂ : Type} [MeasurableSpace Y₂] {ν₂ : Measure Y₂}
    {S₂ : Y₂ → Y₂} (hS₂ : MeasurePreserving S₂ ν₂ ν₂) {G : Y₂ → ℂ} (hG : MemLp G ⊤ ν₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y₂ ∂ν₂, ∀ n : ℕ, ‖G (S₂^[n] y₂)‖ ≤ M := by
  refine ⟨(eLpNorm G ⊤ ν₂).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h0 : ∀ᵐ y₂ ∂ν₂, ‖G y₂‖ ≤ (eLpNorm G ⊤ ν₂).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := ν₂)] with y₂ hy
    have h2 := ENNReal.toReal_mono hG.eLpNorm_ne_top (hy.trans eLpNormEssSup_le_eLpNorm_top)
    rwa [toReal_enorm] at h2
  exact ae_all_iff.2 fun n => (hS₂.iterate n).quasiMeasurePreserving.ae h0

private lemma univ_of_approx (a : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ → ℂ, UnivWeight b ∧ ∀ n, ‖a n - b n‖ ≤ ε) :
    UnivWeight a := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  obtain ⟨M, hM0, hM⟩ := ae_orbit_bound hS₂ hG
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose b hb hab using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (hpos k)
  filter_upwards [ae_all_iff.2 fun k => hb k Y₂ ν₂ S₂ hS₂ G hG, hM] with y₂ h1 h2
  refine cesaro_conv_of_approx _ fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / (M + 1) by positivity)
  refine ⟨_, h1 k, Eventually.of_forall fun N => ?_⟩
  refine (norm_cesaro_sub_le _ _ N).trans ?_
  refine (cesaro_mono (q := fun _ => ε) (fun n => ?_) N).trans (cesaro_const_le hε.le N)
  change ‖a n * G (S₂^[n] y₂) - b k n * G (S₂^[n] y₂)‖ ≤ ε
  rw [← sub_mul, norm_mul]
  calc ‖a n - b k n‖ * ‖G (S₂^[n] y₂)‖ ≤ (ε / (M + 1)) * (M + 1) :=
        mul_le_mul ((hab k n).trans hk.le) ((h2 n).trans (by linarith)) (norm_nonneg _)
          (by positivity)
    _ = ε := by field_simp

/-- Multilinear expansion of a product weight. -/
private lemma univ_expand {K : ℕ} (f : ℕ → ℂ) (κ : Fin K → Bool → ℂ) (h : Fin K → Bool → ℕ → ℂ)
    (H : ∀ σ : Fin K → Bool, UnivWeight (fun n => f n * ∏ i : Fin K, h i (σ i) n)) :
    UnivWeight (fun n => f n * ∏ i : Fin K, ∑ b : Bool, κ i b * h i b n) := by
  have e : (fun n => f n * ∏ i : Fin K, ∑ b : Bool, κ i b * h i b n) =
      fun n => ∑ σ : Fin K → Bool, (∏ i : Fin K, κ i (σ i)) * (f n * ∏ i : Fin K, h i (σ i) n) := by
    funext n
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [e]
  exact univ_sum _ _ fun σ _ => univ_const_mul _ (H σ)

/-! ### From elementary products to all continuous functions -/

section Density

variable {W Y : Type} [MetricSpace W] [CompactSpace W] [MetricSpace Y] [CompactSpace Y] {K : ℕ}

/-- The elementary product `(w, ξ) ↦ f w * ∏ i, g i (ξ i)`. -/
private noncomputable def elem (f : C(W, ℂ)) (g : Fin K → C(Y, ℂ)) : C(W × (Fin K → Y), ℂ) :=
  f.comp ⟨fun q => q.1, continuous_fst⟩ *
    ∏ i : Fin K, (g i).comp ⟨fun q => q.2 i, (continuous_apply i).comp continuous_snd⟩

private lemma elem_apply (f : C(W, ℂ)) (g : Fin K → C(Y, ℂ)) (q : W × (Fin K → Y)) :
    elem f g q = f q.1 * ∏ i : Fin K, g i (q.2 i) := by
  simp [elem, ContinuousMap.prod_apply]

private lemma continuous_elem :
    Continuous (fun q : C(W, ℂ) × (Fin K → C(Y, ℂ)) => elem q.1 q.2) := by
  unfold elem
  refine ((ContinuousMap.continuous_precomp _).comp continuous_fst).mul ?_
  exact continuous_finsetProd _ fun i _ =>
    (ContinuousMap.continuous_precomp _).comp ((continuous_apply i).comp continuous_snd)

private def elemSet (W Y : Type) [MetricSpace W] [CompactSpace W] [MetricSpace Y]
    [CompactSpace Y] (K : ℕ) : Set C(W × (Fin K → Y), ℂ) :=
  Set.range fun q : C(W, ℂ) × (Fin K → C(Y, ℂ)) => elem q.1 q.2

private lemma elem_one : elem (1 : C(W, ℂ)) (fun _ : Fin K => (1 : C(Y, ℂ))) = 1 := by
  ext q
  simp [elem_apply]

/-- The star subalgebra spanned by elementary products. -/
private noncomputable def elemAlg (W Y : Type) [MetricSpace W] [CompactSpace W] [MetricSpace Y]
    [CompactSpace Y] (K : ℕ) : StarSubalgebra ℂ C(W × (Fin K → Y), ℂ) where
  carrier := Submodule.span ℂ (elemSet W Y K)
  mul_mem' := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul (SetLike.mem_coe.mp hx) (SetLike.mem_coe.mp hy)
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(p.1 * q.1, fun i => p.2 i * q.2 i), ?_⟩
    ext z
    simp only [elem_apply, ContinuousMap.mul_apply, Finset.prod_mul_distrib]
    ring
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  algebraMap_mem' := by
    intro c
    have h1 : (1 : C(W × (Fin K → Y), ℂ)) ∈ Submodule.span ℂ (elemSet W Y K) :=
      Submodule.subset_span ⟨(1, fun _ => 1), elem_one⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c h1
  star_mem' := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ (elemSet W Y K))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩
      refine Submodule.subset_span ⟨(star q.1, fun i => star (q.2 i)), ?_⟩
      ext z
      simp [elem_apply]
    · simp
    · intro x y _ _ h1 h2
      rw [star_add]
      exact Submodule.add_mem _ h1 h2
    · intro c x _ h1
      rw [star_smul]
      exact Submodule.smul_mem _ _ h1

private lemma mem_elemAlg {f : C(W × (Fin K → Y), ℂ)} :
    f ∈ elemAlg W Y K ↔ f ∈ Submodule.span ℂ (elemSet W Y K) := Iff.rfl

private lemma elem_mem (f : C(W, ℂ)) (g : Fin K → C(Y, ℂ)) : elem f g ∈ elemAlg W Y K :=
  mem_elemAlg.mpr (Submodule.subset_span (Set.mem_range_self (f, g)))

private noncomputable def distFun {X : Type} [MetricSpace X] (x : X) : C(X, ℂ) :=
  ⟨fun z => ((dist z x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩

private lemma distFun_ne {X : Type} [MetricSpace X] {x x' : X} (h : x ≠ x') :
    distFun x' x ≠ distFun x' x' := by
  change ((dist x x' : ℝ) : ℂ) ≠ ((dist x' x' : ℝ) : ℂ)
  rw [dist_self]
  exact_mod_cast (dist_pos.mpr h).ne'

private lemma elemAlg_sep : (elemAlg W Y K).SeparatesPoints := by
  classical
  rintro ⟨w, ξ⟩ ⟨w', ξ'⟩ hne
  by_cases hw : w = w'
  · have hξ : ξ ≠ ξ' := fun h => hne (by rw [hw, h])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
    refine ⟨_, ⟨elem 1 (Function.update (fun _ => 1) i (distFun (ξ' i))),
      elem_mem _ _, rfl⟩, ?_⟩
    have key : ∀ q : W × (Fin K → Y),
        elem (1 : C(W, ℂ)) (Function.update (fun _ => 1) i (distFun (ξ' i))) q =
          distFun (ξ' i) (q.2 i) := by
      intro q
      rw [elem_apply, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    change elem _ _ _ ≠ elem _ _ _
    rw [key, key]
    exact distFun_ne hi
  · refine ⟨_, ⟨elem (distFun w') (fun _ => 1), elem_mem _ _, rfl⟩, ?_⟩
    change elem _ _ _ ≠ elem _ _ _
    rw [elem_apply, elem_apply]
    simpa using distFun_ne hw

private lemma univ_isClosed {X : Type} [TopologicalSpace X] [CompactSpace X] (p : ℕ → X) :
    IsClosed {Φ : C(X, ℂ) | UnivWeight (fun n => Φ (p n))} := by
  refine isClosed_of_closure_subset fun Φ hΦ => ?_
  refine univ_of_approx _ fun ε hε => ?_
  obtain ⟨Ψ, hΨ, hd⟩ := Metric.mem_closure_iff.mp hΦ ε hε
  refine ⟨fun n => Ψ (p n), hΨ, fun n => ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (p n)).trans hd.le

/-- The continuous functions that are universal weights along `p`, as a subspace. -/
private noncomputable def univSub {X : Type} [TopologicalSpace X] (p : ℕ → X) :
    Submodule ℂ C(X, ℂ) where
  carrier := {Φ : C(X, ℂ) | UnivWeight (fun n => Φ (p n))}
  zero_mem' := by
    change UnivWeight (fun n => (0 : C(X, ℂ)) (p n))
    have e : (fun n => (0 : C(X, ℂ)) (p n)) = fun _ => 0 := funext fun n => by simp
    rw [e]
    exact univ_zero
  add_mem' := by
    intro x y hx hy
    change UnivWeight (fun n => (x + y) (p n))
    have e : (fun n => (x + y) (p n)) = fun n => x (p n) + y (p n) := funext fun n => by simp
    rw [e]
    exact univ_add hx hy
  smul_mem' := by
    intro c x hx
    change UnivWeight (fun n => (c • x) (p n))
    have e : (fun n => (c • x) (p n)) = fun n => c * x (p n) := funext fun n => by simp
    rw [e]
    exact univ_const_mul c hx

private lemma mem_univSub {X : Type} [TopologicalSpace X] (p : ℕ → X) (Φ : C(X, ℂ)) :
    Φ ∈ univSub p ↔ UnivWeight (fun n => Φ (p n)) := Iff.rfl

set_option maxHeartbeats 2000000 in
/-- Density in the elementary products. -/
private lemma univ_elem (p : ℕ → W × (Fin K → Y))
    (h : ∀ (k : ℕ) (s : Fin K → ℕ), UnivWeight (fun n =>
      TopologicalSpace.denseSeq C(W, ℂ) k (p n).1 *
        ∏ i : Fin K, TopologicalSpace.denseSeq C(Y, ℂ) (s i) ((p n).2 i)))
    (q : C(W, ℂ) × (Fin K → C(Y, ℂ))) : UnivWeight (fun n => elem q.1 q.2 (p n)) := by
  have hcl := univ_isClosed p
  have hdr : DenseRange (Prod.map (TopologicalSpace.denseSeq C(W, ℂ))
      (fun (s : Fin K → ℕ) (i : Fin K) => TopologicalSpace.denseSeq C(Y, ℂ) (s i))) :=
    (TopologicalSpace.denseRange_denseSeq C(W, ℂ)).prodMap
      (DenseRange.piMap (f := fun _ : Fin K => TopologicalSpace.denseSeq C(Y, ℂ))
        fun _ => TopologicalSpace.denseRange_denseSeq C(Y, ℂ))
  have hel : ∀ q : C(W, ℂ) × (Fin K → C(Y, ℂ)), UnivWeight (fun n => elem q.1 q.2 (p n)) := by
    refine isClosed_property hdr (hcl.preimage continuous_elem) ?_
    rintro ⟨k, s⟩
    have h1 := h k s
    simp only [elem_apply]
    exact h1
  exact hel q

set_option maxHeartbeats 2000000 in
private lemma elemAlg_le_univSub (p : ℕ → W × (Fin K → Y))
    (h : ∀ q : C(W, ℂ) × (Fin K → C(Y, ℂ)), UnivWeight (fun n => elem q.1 q.2 (p n)))
    (Ψ : C(W × (Fin K → Y), ℂ)) (hΨ : Ψ ∈ elemAlg W Y K) : Ψ ∈ univSub p := by
  have h1 : elemSet W Y K ⊆ (univSub p : Set C(W × (Fin K → Y), ℂ)) := by
    rintro _ ⟨q, rfl⟩
    exact (mem_univSub p _).mpr (h q)
  have h2 : Submodule.span ℂ (elemSet W Y K) ≤ univSub p := Submodule.span_le.mpr h1
  exact h2 (mem_elemAlg.mp hΨ)

set_option maxHeartbeats 2000000 in
private lemma mem_closure_elemAlg (Φ : C(W × (Fin K → Y), ℂ)) :
    Φ ∈ closure ((elemAlg W Y K : StarSubalgebra ℂ C(W × (Fin K → Y), ℂ)) :
      Set C(W × (Fin K → Y), ℂ)) := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (elemAlg W Y K) elemAlg_sep
  have hmem : Φ ∈ (elemAlg W Y K).topologicalClosure := by
    rw [htop]
    exact StarSubalgebra.mem_top
  exact hmem

set_option maxHeartbeats 2000000 in
/-- If all products from countable dense families are universal weights along `p`, then so is
every continuous function. -/
private lemma univ_of_dense (p : ℕ → W × (Fin K → Y))
    (h : ∀ (k : ℕ) (s : Fin K → ℕ), UnivWeight (fun n =>
      TopologicalSpace.denseSeq C(W, ℂ) k (p n).1 *
        ∏ i : Fin K, TopologicalSpace.denseSeq C(Y, ℂ) (s i) ((p n).2 i)))
    (Φ : C(W × (Fin K → Y), ℂ)) : UnivWeight (fun n => Φ (p n)) := by
  have hsub : ((elemAlg W Y K : StarSubalgebra ℂ C(W × (Fin K → Y), ℂ)) :
      Set C(W × (Fin K → Y), ℂ)) ⊆ {Ψ : C(W × (Fin K → Y), ℂ) |
        UnivWeight (fun n => Ψ (p n))} := fun Ψ hΨ =>
    (mem_univSub p Ψ).mp (elemAlg_le_univSub p (univ_elem p h) Ψ hΨ)
  exact closure_minimal hsub (univ_isClosed p) (mem_closure_elemAlg Φ)

end Density
/-! ### Transfer to arbitrary targets through the natural extension -/

/-- A real `1`-bounded sequence with the BFKO condition is a universal weight. -/
private lemma univ_of_bfko (hPub : PublishedInputs) (a : ℤ → ℂ) (h1 : ∀ n, ‖a n‖ ≤ 1)
    (hr : ∀ n, (a n).im = 0) (hB : SatisfiesBFKO a) : UnivWeight (fun n : ℕ => a n) := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  obtain ⟨X, i1, i2, i3, i4, i5, μ, i6, T, hT, φ, -, hdesc⟩ :=
    exists_natural_extension_descent ν₂ S₂ hS₂ (fun _ => G) (fun _ => hG)
  obtain ⟨κ, hκ, hdis, herg⟩ := CantorSzemeredi.Proof.exists_ergodic_decomposition μ T hT
  have hφm : Measurable (φ 0) := (φ 0).continuous.measurable
  have hA : MeasurableSet {x : X | ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      a n * φ 0 (intIter T.toMeasurableEquiv n x))) atTop (𝓝 L)} := by
    refine MeasureTheory.measurableSet_exists_tendsto (fun N => ?_)
    unfold cesaro
    have hs : ∀ n : ℕ, Measurable
        (fun x : X => a n * φ 0 (intIter T.toMeasurableEquiv (n : ℤ) x)) := fun n =>
      (hφm.comp (measurable_intIter T.toMeasurableEquiv (n : ℤ))).const_mul (a n)
    have hsum : Measurable (fun x : X => ∑ n ∈ Finset.range N,
        a n * φ 0 (intIter T.toMeasurableEquiv (n : ℤ) x)) :=
      Finset.measurable_fun_sum (Finset.range N) fun n _ => hs n
    exact hsum.const_mul _
  generalize hAdef : {x : X | ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      a n * φ 0 (intIter T.toMeasurableEquiv n x))) atTop (𝓝 L)} = A at hA
  have hA1 : μ A = 1 := by
    have h2 : ∀ᵐ t ∂μ, κ t A = 1 := by
      filter_upwards [herg] with t ht
      haveI : IsProbabilityMeasure (κ t) := hκ.isProbabilityMeasure t
      have hmem : MemLp (φ 0) ⊤ (κ t) :=
        memLp_top_of_bound hφm.aestronglyMeasurable ‖φ 0‖
          (Eventually.of_forall fun x => (φ 0).norm_coe_le_norm x)
      have ht' : Ergodic T.toMeasurableEquiv (κ t) := ht
      have hae := hPub.zk14_bfko a h1 hr hB X (κ t) T.toMeasurableEquiv ht' (φ 0) hmem
      refine (mem_ae_iff_prob_eq_one hA).mp ?_
      filter_upwards [hae] with x hx
      rw [← hAdef]
      exact ⟨0, hx⟩
    rw [hdis A hA, lintegral_congr_ae h2]
    simp
  obtain ⟨X', hX'm, hX'1, hX'⟩ := hdesc A hA hA1
  filter_upwards [(mem_ae_iff_prob_eq_one hX'm).mpr hX'1] with y₂ hy₂
  obtain ⟨x, hxA, hx⟩ := hX' y₂ hy₂
  rw [← hAdef] at hxA
  obtain ⟨L, hL⟩ := hxA
  refine ⟨L, hL.congr fun N => ?_⟩
  congr 1
  funext n
  rw [hx 0 n]

/-- Simultaneous nilsequence convergence for arbitrary targets. -/
private lemma ae_simNil (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (Y₂ : Type) [MeasurableSpace Y₂] (ν₂ : Measure Y₂)
    [IsProbabilityMeasure ν₂] (S₂ : Y₂ → Y₂) (hS₂ : MeasurePreserving S₂ ν₂ ν₂)
    (G : Y₂ → ℂ) (hG : MemLp G ⊤ ν₂) :
    ∀ᵐ y₂ ∂ν₂, ∀ u : ℤ → ℂ, IsNilsequence u → ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * (F (O.point n) * G (S₂^[n] y₂))))
        atTop (𝓝 L) := by
  obtain ⟨X, i1, i2, i3, i4, i5, μ, i6, T, hT, φ, -, hdesc⟩ :=
    exists_natural_extension_descent ν₂ S₂ hS₂ (fun _ => G) (fun _ => hG)
  have hφm : Measurable (φ 0) := (φ 0).continuous.measurable
  have hmem : MemLp (φ 0) ⊤ μ :=
    memLp_top_of_bound hφm.aestronglyMeasurable ‖φ 0‖
      (Eventually.of_forall fun x => (φ 0).norm_coe_le_norm x)
  have hT' : MeasurePreserving T.toMeasurableEquiv μ μ := hT
  obtain ⟨A, hA, hA1, hconv, -⟩ := lem_5_2_sim_nil hPub O hO F X μ T.toMeasurableEquiv hT' 1
    le_rfl (fun _ => 1) (Function.injective_of_subsingleton _) (fun _ => one_ne_zero)
    (fun _ => φ 0) (fun _ => hmem)
  obtain ⟨X', hX'm, hX'1, hX'⟩ := hdesc A hA hA1
  filter_upwards [(mem_ae_iff_prob_eq_one hX'm).mpr hX'1] with y₂ hy₂ u hu
  obtain ⟨x, hxA, hx⟩ := hX' y₂ hy₂
  obtain ⟨L, hL⟩ := hconv x hxA u hu
  refine ⟨L, hL.congr fun N => ?_⟩
  congr 1
  funext n
  simp only [Fin.prod_univ_one, one_mul]
  rw [hx 0 n]

/-- Sequences approximated in mean by nilsequences are universal weights against `F(z_n)`. -/
private lemma univ_of_nil_approx (hPub : PublishedInputs) (O : OrbitSpace)
    (hO : AdmissibleOrbit O) (F : C(O.Space, ℂ)) (a : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ℤ → ℂ, IsNilsequence u ∧
      ∀ᶠ N : ℕ in atTop, cesaro N (fun n : ℕ => ‖a n - u n‖) ≤ ε) :
    UnivWeight (fun n => F (O.point n) * a n) := by
  intro Y₂ _ ν₂ _ S₂ hS₂ G hG
  obtain ⟨M, hM0, hM⟩ := ae_orbit_bound hS₂ hG
  filter_upwards [ae_simNil hPub O hO F Y₂ ν₂ S₂ hS₂ G hG, hM] with y₂ h1 h2
  refine cesaro_conv_of_approx _ fun ε hε => ?_
  have hC : 0 < ‖F‖ * M + 1 := by positivity
  obtain ⟨u, hu, hN⟩ := h (ε / (‖F‖ * M + 1)) (by positivity)
  refine ⟨_, h1 u hu, ?_⟩
  filter_upwards [hN] with N hN
  refine (norm_cesaro_sub_le _ _ N).trans ?_
  have h3 : ∀ n : ℕ, ‖F (O.point n) * a n * G (S₂^[n] y₂) -
      u n * (F (O.point n) * G (S₂^[n] y₂))‖ ≤ (‖F‖ * M + 1) * ‖a n - u n‖ := by
    intro n
    have e : F (O.point n) * a n * G (S₂^[n] y₂) - u n * (F (O.point n) * G (S₂^[n] y₂)) =
        (F (O.point n) * G (S₂^[n] y₂)) * (a n - u n) := by ring
    rw [e, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h4 : ‖F (O.point n)‖ * ‖G (S₂^[n] y₂)‖ ≤ ‖F‖ * M :=
      mul_le_mul (F.norm_coe_le_norm _) (h2 n) (norm_nonneg _) (norm_nonneg _)
    linarith
  refine (cesaro_mono h3 N).trans ?_
  rw [cesaro_const_mul_real]
  calc (‖F‖ * M + 1) * cesaro N (fun n : ℕ => ‖a n - u n‖)
      ≤ (‖F‖ * M + 1) * (ε / (‖F‖ * M + 1)) := mul_le_mul_of_nonneg_left hN hC.le
    _ = ε := by field_simp

/-! ### The structured term -/

private lemma cl_isBasicNilsequence_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v)
    (k : ℤ) : IsBasicNilsequence q (fun n => v (k * n)) := by
  rcases hv with ⟨hq, M, ψ, hψ⟩
  refine ⟨hq, { M with g := M.g ^ k }, ψ, ?_⟩
  intro n
  dsimp only
  rw [hψ (k * n), ← zpow_mul]

private lemma cl_isNilsequenceOfStep_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsNilsequenceOfStep q v)
    (k : ℤ) : IsNilsequenceOfStep q (fun n => v (k * n)) := by
  unfold IsNilsequenceOfStep at hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hv ⊢
    rcases hv with ⟨c, hc⟩
    exact ⟨c, fun n => hc (k * n)⟩
  · rw [if_neg hq] at hv ⊢
    intro ε hε
    obtain ⟨w, hw, hbd⟩ := hv ε hε
    exact ⟨fun n => w (k * n), cl_isBasicNilsequence_dilate hw k, fun n => hbd (k * n)⟩

private lemma cl_isBasicNilsequence_const {q : ℕ} (hq : 1 ≤ q) (c : ℂ) :
    IsBasicNilsequence q (fun _ => c) := by
  have h0 : IsNilsequenceOfStep q (fun n : ℤ => e ((0 : Polynomial ℝ).eval (n : ℝ))) :=
    (poly_phase_isNilsequenceOfStep q 0 (by simp)).1
  unfold IsNilsequenceOfStep at h0
  rw [if_neg (by omega)] at h0
  obtain ⟨_, ⟨_, M, _, _⟩, _⟩ := h0 1 zero_lt_one
  exact ⟨hq, M, ContinuousMap.const _ c, fun _ => rfl⟩

private lemma cl_isNilsequenceOfStep_const (q : ℕ) (c : ℂ) :
    IsNilsequenceOfStep q (fun _ => c) := by
  unfold IsNilsequenceOfStep
  by_cases hq : q = 0
  · rw [if_pos hq]
    exact ⟨c, fun _ => rfl⟩
  · rw [if_neg hq]
    intro ε hε
    exact ⟨fun _ => c, cl_isBasicNilsequence_const (by omega) c, fun _ => by simp [hε]⟩

private lemma cl_lowerCentralSeries_antitone_top {G : Type*} [Group G] {p q : ℕ} (hpq : p ≤ q) :
    (⊤ : Subgroup G).lowerCentralSeries q ≤ (⊤ : Subgroup G).lowerCentralSeries p := by
  induction hpq with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_le_left _ _

private lemma cl_isNilsequenceOfStep_mono {p q : ℕ} (hpq : p ≤ q) {u : ℤ → ℂ}
    (hu : IsNilsequenceOfStep p u) : IsNilsequenceOfStep q u := by
  by_cases hp : p = 0
  · subst hp
    unfold IsNilsequenceOfStep at hu
    rw [if_pos rfl] at hu
    rcases hu with ⟨c, hc⟩
    have hu' : u = fun _ => c := funext hc
    rw [hu']
    exact cl_isNilsequenceOfStep_const q c
  · have hq0 : q ≠ 0 := by omega
    unfold IsNilsequenceOfStep at hu ⊢
    rw [if_neg hp] at hu
    rw [if_neg hq0]
    intro ε hε
    obtain ⟨v, ⟨_, M, ψ, hψ⟩, hbd⟩ := hu ε hε
    let M' : Nilrotation q :=
      { M with
        step_le := le_bot_iff.mp ((cl_lowerCentralSeries_antitone_top hpq).trans M.step_le.le) }
    exact ⟨v, ⟨by omega, M', ψ, hψ⟩, hbd⟩

private lemma cl_prod_lowerCentralSeries_le {G₁ G₂ : Type*} [Group G₁] [Group G₂] (k : ℕ) :
    (⊤ : Subgroup (G₁ × G₂)).lowerCentralSeries k ≤
      ((⊤ : Subgroup G₁).lowerCentralSeries k).prod ((⊤ : Subgroup G₂).lowerCentralSeries k) := by
  induction k with
  | zero =>
    intro p _
    exact ⟨trivial, trivial⟩
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have hx' := ih hx
    exact ⟨Subgroup.commutator_mem_commutator hx'.1 trivial,
      Subgroup.commutator_mem_commutator hx'.2 trivial⟩

private noncomputable def cl_nilrotationProd {q : ℕ} (M₁ M₂ : Nilrotation q) : Nilrotation q := by
  letI : ChartedSpace (M₁.E × M₂.E) (M₁.G × M₂.G) := prodChartedSpace M₁.E M₁.G M₂.E M₂.G
  letI : LieGroup 𝓘(ℝ, M₁.E × M₂.E) ((⊤ : ℕ∞) : WithTop ℕ∞) (M₁.G × M₂.G) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  haveI : ContinuousMul M₁.G := ⟨M₁.lie.contMDiff_mul.continuous⟩
  haveI : ContinuousMul M₂.G := ⟨M₂.lie.contMDiff_mul.continuous⟩
  haveI : ContinuousInv M₁.G := ⟨M₁.lie.contMDiff_inv.continuous⟩
  haveI : ContinuousInv M₂.G := ⟨M₂.lie.contMDiff_inv.continuous⟩
  exact
    { E := M₁.E × M₂.E
      G := M₁.G × M₂.G
      charts := prodChartedSpace M₁.E M₁.G M₂.E M₂.G
      lie := inferInstance
      step_le := by
        refine le_bot_iff.mp ((cl_prod_lowerCentralSeries_le q).trans ?_)
        rw [M₁.step_le, M₂.step_le]
        intro ⟨a, b⟩ ⟨ha, hb⟩
        exact Prod.ext ha hb
      Γ := M₁.Γ.prod M₂.Γ
      discrete := by
        let e : (M₁.Γ.prod M₂.Γ) → (M₁.Γ × M₂.Γ) :=
          fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        have he_inj : Function.Injective e := by
          intro x y hxy
          ext
          · exact congrArg (fun p => p.1.1) hxy
          · exact congrArg (fun p => p.2.1) hxy
        have he_cont : Continuous e :=
          Continuous.prodMk
            (continuous_subtype_val.fst.subtype_mk _)
            (continuous_subtype_val.snd.subtype_mk _)
        exact DiscreteTopology.of_continuous_injective he_cont he_inj
      cocompact := by
        let f : (M₁.G ⧸ M₁.Γ) × (M₂.G ⧸ M₂.Γ) → (M₁.G × M₂.G) ⧸ (M₁.Γ.prod M₂.Γ) :=
          fun p => Quotient.liftOn₂ p.1 p.2
            (fun a b => (QuotientGroup.mk (a, b) : (M₁.G × M₂.G) ⧸ (M₁.Γ.prod M₂.Γ)))
            (fun a₁ b₁ a₂ b₂ ha hb => by
              have ha' : a₁⁻¹ * a₂ ∈ M₁.Γ := QuotientGroup.leftRel_apply.mp ha
              have hb' : b₁⁻¹ * b₂ ∈ M₂.Γ := QuotientGroup.leftRel_apply.mp hb
              exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨ha', hb'⟩))
        have hf_cont : Continuous f := by
          have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : M₁.G → M₁.G ⧸ M₁.Γ)
              (QuotientGroup.mk : M₂.G → M₂.G ⧸ M₂.Γ)) :=
            QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
          exact hq.isQuotientMap.continuous_iff.mpr
            (show Continuous (f ∘ Prod.map QuotientGroup.mk QuotientGroup.mk) from
              QuotientGroup.continuous_mk)
        have hf_surj : Function.Surjective f := by
          intro qx
          refine Quotient.inductionOn' qx fun ⟨a, b⟩ => ⟨(QuotientGroup.mk a, QuotientGroup.mk b), rfl⟩
        exact ⟨by rw [← Set.image_univ_of_surjective hf_surj]; exact isCompact_univ.image hf_cont⟩
      g := (M₁.g, M₂.g) }

private lemma cl_isBasicNilsequence_op {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsBasicNilsequence q u) (hv : IsBasicNilsequence q v)
    (op : ℂ → ℂ → ℂ) (hop : Continuous (fun p : ℂ × ℂ => op p.1 p.2)) :
    IsBasicNilsequence q (fun n => op (u n) (v n)) := by
  rcases hu with ⟨hq, M₁, ψ₁, hψ₁⟩
  rcases hv with ⟨_, M₂, ψ₂, hψ₂⟩
  let M := cl_nilrotationProd M₁ M₂
  let ψfun : M.G ⧸ M.Γ → ℂ :=
    Quotient.lift (fun p : M₁.G × M₂.G => op (ψ₁ (QuotientGroup.mk p.1)) (ψ₂ (QuotientGroup.mk p.2)))
      (fun p₁ p₂ hrel => by
        have hrel' : p₁⁻¹ * p₂ ∈ M₁.Γ.prod M₂.Γ := QuotientGroup.leftRel_apply.mp hrel
        have h1 : (QuotientGroup.mk p₁.1 : M₁.G ⧸ M₁.Γ) = QuotientGroup.mk p₂.1 :=
          Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel'.1)
        have h2 : (QuotientGroup.mk p₁.2 : M₂.G ⧸ M₂.Γ) = QuotientGroup.mk p₂.2 :=
          Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel'.2)
        rw [h1, h2])
  have hψ_cont : Continuous ψfun := by
    refine continuous_quot_lift _ ?_
    exact hop.comp ((ψ₁.continuous.comp (QuotientGroup.continuous_mk.comp continuous_fst)).prodMk
      (ψ₂.continuous.comp (QuotientGroup.continuous_mk.comp continuous_snd)))
  refine ⟨hq, M, ⟨ψfun, hψ_cont⟩, fun n => ?_⟩
  change op (u n) (v n) = ψfun (QuotientGroup.mk ((M₁.g, M₂.g) ^ n))
  have hzpow : ((M₁.g, M₂.g) : M₁.G × M₂.G) ^ n = (M₁.g ^ n, M₂.g ^ n) := rfl
  rw [hzpow]
  change op (u n) (v n) = op (ψ₁ (QuotientGroup.mk (M₁.g ^ n))) (ψ₂ (QuotientGroup.mk (M₂.g ^ n)))
  rw [hψ₁ n, hψ₂ n]

private lemma cl_isBasicNilsequence_bdd {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖v n‖ ≤ U := by
  rcases hv with ⟨_, M, ψ, hψ⟩
  obtain ⟨U, hU⟩ := (isCompact_range ψ.continuous).isBounded.exists_pos_norm_le
  refine ⟨U, le_of_lt hU.1, fun n => ?_⟩
  rw [hψ n]
  exact hU.2 _ ⟨_, rfl⟩

private lemma cl_isNilsequenceOfStep_bdd {q : ℕ} {u : ℤ → ℂ} (hu : IsNilsequenceOfStep q u) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖u n‖ ≤ U := by
  unfold IsNilsequenceOfStep at hu
  split_ifs at hu with hq
  · rcases hu with ⟨c, hc⟩
    exact ⟨‖c‖, norm_nonneg c, fun n => by rw [hc n]⟩
  · obtain ⟨v, hv, huv⟩ := hu 1 zero_lt_one
    obtain ⟨U, hU0, hU⟩ := cl_isBasicNilsequence_bdd hv
    refine ⟨U + 1, by linarith, fun n => ?_⟩
    have h1 : ‖u n‖ ≤ ‖u n - v n‖ + ‖v n‖ := by simpa using norm_add_le (u n - v n) (v n)
    linarith [huv n, hU n]

private lemma cl_isNilsequenceOfStep_mul {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsNilsequenceOfStep q u) (hv : IsNilsequenceOfStep q v) :
    IsNilsequenceOfStep q (fun n => u n * v n) := by
  unfold IsNilsequenceOfStep at hu hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hu hv ⊢
    rcases hu with ⟨c₁, hc₁⟩
    rcases hv with ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, fun n => by dsimp only; rw [hc₁ n, hc₂ n]⟩
  · rw [if_neg hq] at hu hv ⊢
    obtain ⟨U, hU0, hU⟩ := cl_isNilsequenceOfStep_bdd (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hu)
    obtain ⟨V, hV0, hV⟩ := cl_isNilsequenceOfStep_bdd (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hv)
    intro ε hε
    let δ : ℝ := min 1 (ε / (U + V + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    obtain ⟨u', hu', hdu⟩ := hu δ hδ
    obtain ⟨v', hv', hdv⟩ := hv δ hδ
    refine ⟨fun n => u' n * v' n, cl_isBasicNilsequence_op hu' hv' (· * ·) continuous_mul, fun n => ?_⟩
    have hu'bd : ‖u' n‖ ≤ U + 1 := by
      have h1 : ‖u' n‖ ≤ ‖u n‖ + ‖u n - u' n‖ := by
        simpa using (norm_add_le (u n) (u' n - u n)).trans (by rw [norm_sub_rev])
      linarith [hU n, hdu n, min_le_left (1 : ℝ) (ε / (U + V + 2))]
    have hsplit : u n * v n - u' n * v' n = (u n - u' n) * v n + u' n * (v n - v' n) := by ring
    calc ‖u n * v n - u' n * v' n‖
        ≤ ‖(u n - u' n) * v n‖ + ‖u' n * (v n - v' n)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u n - u' n‖ * ‖v n‖ + ‖u' n‖ * ‖v n - v' n‖ := by rw [norm_mul, norm_mul]
      _ ≤ δ * V + (U + 1) * δ := by
          gcongr
          · exact (hdu n).le
          · exact hV n
          · exact (hdv n).le
      _ = δ * (U + V + 1) := by ring
      _ < δ * (U + V + 2) := by nlinarith
      _ ≤ (ε / (U + V + 2)) * (U + V + 2) := by
          gcongr; exact min_le_right _ _
      _ = ε := div_mul_cancel₀ ε (by linarith)

/-- The pointwise product of two nilsequences is a nilsequence. -/
private lemma isNilsequence_mul {u v : ℤ → ℂ} (hu : IsNilsequence u) (hv : IsNilsequence v) :
    IsNilsequence (u * v) := by
  rcases hu with ⟨p, hp⟩
  rcases hv with ⟨q, hq⟩
  exact ⟨max p q, cl_isNilsequenceOfStep_mul
    (cl_isNilsequenceOfStep_mono (le_max_left p q) hp)
    (cl_isNilsequenceOfStep_mono (le_max_right p q) hq)⟩

private lemma isNilsequence_prod {K : ℕ} (hK : 1 ≤ K) (u : Fin K → ℤ → ℂ)
    (hu : ∀ i, IsNilsequence (u i)) : IsNilsequence (fun n => ∏ i : Fin K, u i n) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have h := Finset.prod_induction_nonempty u IsNilsequence
    (fun _ _ ha hb => isNilsequence_mul ha hb) hne (fun i _ => hu i)
  have e : (∏ i : Fin K, u i) = fun n => ∏ i : Fin K, u i n := by
    funext n
    exact Finset.prod_apply n _ _
  rwa [e] at h

private lemma norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - ∏ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖z i - w i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hP : ‖∏ j ∈ s, z j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hz j)
    have e : z i * ∏ j ∈ s, z j - w i * ∏ j ∈ s, w j =
        (z i - w i) * ∏ j ∈ s, z j + w i * (∏ j ∈ s, z j - ∏ j ∈ s, w j) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hP
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans ih

private lemma cesaro_single_le {D ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, cesaro N (fun n : ℕ => if n = 0 then D else 0) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D / ε)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN2 : (N₀ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
  unfold cesaro
  rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => D), if_pos (Finset.mem_range.mpr hN1)]
  have h2 : D < N * ε := (div_lt_iff₀ hε).mp (hN₀.trans_le hN2)
  rw [inv_mul_le_iff₀ hNpos]
  exact h2.le

/-! #### Host–Kra factors and nilsequences: small facts -/

private lemma cl_invariants_symm_eq {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) :
    MeasurableSpace.invariants (e.symm : α → α) = MeasurableSpace.invariants (e : α → α) := by
  ext s
  simp only [MeasurableSpace.measurableSet_invariants]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · calc (e : α → α) ⁻¹' s = (e : α → α) ⁻¹' ((e.symm : α → α) ⁻¹' s) := by rw [h]
      _ = s := by ext x; simp
  · calc (e.symm : α → α) ⁻¹' s = (e.symm : α → α) ⁻¹' ((e : α → α) ⁻¹' s) := by rw [h]
      _ = s := by ext x; simp

private lemma cl_cubeMeasurePair_symm_eq {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    ∀ k : ℕ, cubeMeasurePair ν S.symm k = cubeMeasurePair ν S k
  | 0 => rfl
  | k + 1 => by
    apply Subtype.ext
    simp only [cubeMeasurePair, cl_cubeMeasurePair_symm_eq ν S k]
    letI : IsProbabilityMeasure (cubeMeasurePair ν S k).1 := (cubeMeasurePair ν S k).2
    have hcs : (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)) =
        ((cubeShift S k).symm : (Cube k → Y) → (Cube k → Y)) := by
      funext c v; rfl
    have hinv : MeasurableSpace.invariants (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)) =
        MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)) := by
      rw [hcs, cl_invariants_symm_eq (cubeShift S k)]
    let F₁ : SubSigma (Cube k → Y) :=
      ⟨MeasurableSpace.invariants (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)),
        invariants_le_ambient _⟩
    let F₂ : SubSigma (Cube k → Y) :=
      ⟨MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)),
        invariants_le_ambient _⟩
    have hF_ext : ∀ (A₁ A₂ : SubSigma (Cube k → Y)), A₁.ms = A₂.ms → A₁ = A₂ := by
      rintro ⟨ms₁, le₁⟩ ⟨ms₂, le₂⟩ h; subst h; rfl
    have hF : F₁ = F₂ := hF_ext F₁ F₂ hinv
    have hsq : relIndepSquare (cubeMeasurePair ν S k).1 F₁.ms F₁.le =
        relIndepSquare (cubeMeasurePair ν S k).1 F₂.ms F₂.le := by
      rw [hF]
    exact congrArg (fun μ => μ.map (cubeSplitEquiv Y k)) hsq

private lemma cl_hostKraFactor_symm_eq {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    ∀ k : ℕ, hostKraFactor ν S.symm k = hostKraFactor ν S k
  | 0 => cl_invariants_symm_eq S
  | k + 1 => by
    have hcm : cubeMeasure ν S.symm (k + 2) = cubeMeasure ν S (k + 2) :=
      congrArg Subtype.val (cl_cubeMeasurePair_symm_eq ν S (k + 2))
    simp only [hostKraFactor, hcm]

private lemma cl_relIndepSquare_map_fst {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (m : SubSigma Y) :
    (relIndepSquare ν m.ms m.le).map Prod.fst = ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  unfold relIndepSquare
  rw [Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Y) := by ext p; simp
  simp_rw [hpre, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  rw [← Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact congrArg (fun μ => μ s) (condExpKernel_comp_trim (μ := ν) m.le)

private lemma cl_cubeMeasure_leftFace {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (k : ℕ) :
    (cubeMeasure ν S (k + 1)).map (fun (c : Cube (k + 1) → Y) (v : Cube k) => c (Fin.cons false v)) =
      cubeMeasure ν S k := by
  have hleft_eq : (fun (c : Cube (k + 1) → Y) (v : Cube k) => c (Fin.cons false v)) ∘
      (cubeSplitEquiv Y k) = Prod.fst := by
    funext ⟨c₀, c₁⟩ v; simp [cubeSplitEquiv]
  change ((relIndepSquare (cubeMeasure ν S k) _ _).map (cubeSplitEquiv Y k)).map
      (fun (c : Cube (k + 1) → Y) (v : Cube k) => c (Fin.cons false v)) = _
  rw [Measure.map_map (Measurable.of_eval fun v => measurable_pi_apply _)
      (cubeSplitEquiv Y k).measurable, hleft_eq]
  exact cl_relIndepSquare_map_fst (cubeMeasure ν S k)
    ⟨MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)), invariants_le_ambient _⟩

private lemma cl_relIndepSquare_symmDiff_zero {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (m : SubSigma Y) {A : Set Y} (hA : MeasurableSet[m.ms] A) :
    relIndepSquare ν m.ms m.le (symmDiff (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' A)) = 0 := by
  have hAm : MeasurableSet A := m.le _ hA
  have hA_int : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hAm
  have hκA : ∀ᵐ y ∂(ν.trim m.le), (condExpKernel ν m.ms y A).toReal = A.indicator (fun _ => (1 : ℝ)) y := by
    have h1 := condExpKernel_ae_eq_condExp (μ := ν) (m := m.ms) m.le hAm
    have h2 : ν[A.indicator (fun _ => (1 : ℝ)) | m.ms] =ᵐ[ν] A.indicator (fun _ => (1 : ℝ)) :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable m.le (stronglyMeasurable_const.indicator hA) hA_int)
    have h3 : (fun y => (condExpKernel ν m.ms y A).toReal) =ᵐ[ν] A.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [h1, h2] with y hy1 hy2
      rw [← hy2, ← hy1, Measure.real_def]
    have hm1 : Measurable[m.ms] (fun y => (condExpKernel ν m.ms y A).toReal) :=
      (@Kernel.measurable_coe _ _ m.ms mY (condExpKernel ν m.ms) A hAm).ennreal_toReal
    have hm2 : Measurable[m.ms] (A.indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator hA
    have hset : MeasurableSet[m.ms] {y | (condExpKernel ν m.ms y A).toReal ≠
        A.indicator (fun _ => (1 : ℝ)) y} := (measurableSet_eq_fun hm1 hm2).compl
    rw [ae_iff, trim_measurableSet_eq m.le hset]
    exact ae_iff.mp h3
  have hrect : ∀ (s t : Set Y), MeasurableSet s → MeasurableSet t →
      (∀ᵐ y ∂(ν.trim m.le), (condExpKernel ν m.ms y s) * (condExpKernel ν m.ms y t) = 0) →
      relIndepSquare ν m.ms m.le (s ×ˢ t) = 0 := by
    intro s t hs ht h0
    unfold relIndepSquare
    rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
    simp_rw [Kernel.prod_apply, Measure.prod_prod]
    exact (lintegral_eq_zero_iff
      ((@Kernel.measurable_coe _ _ m.ms mY (condExpKernel ν m.ms) s hs).mul
       (@Kernel.measurable_coe _ _ m.ms mY (condExpKernel ν m.ms) t ht))).mpr h0
  have h1 : relIndepSquare ν m.ms m.le (A ×ˢ Aᶜ) = 0 := by
    refine hrect A Aᶜ hAm hAm.compl ?_
    filter_upwards [hκA] with y hy
    by_cases hmem : y ∈ A
    · rw [Set.indicator_of_mem hmem] at hy
      have hval : condExpKernel ν m.ms y A = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hy, ENNReal.ofReal_one]
      have hcompl : condExpKernel ν m.ms y Aᶜ = 0 := by
        rw [measure_compl hAm (measure_ne_top _ _), hval, measure_univ, tsub_self]
      rw [hcompl, mul_zero]
    · rw [Set.indicator_of_notMem hmem] at hy
      have hval : condExpKernel ν m.ms y A = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hy, ENNReal.ofReal_zero]
      rw [hval, zero_mul]
  have h2 : relIndepSquare ν m.ms m.le (Aᶜ ×ˢ A) = 0 := by
    refine hrect Aᶜ A hAm.compl hAm ?_
    filter_upwards [hκA] with y hy
    by_cases hmem : y ∈ A
    · rw [Set.indicator_of_mem hmem] at hy
      have hval : condExpKernel ν m.ms y A = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hy, ENNReal.ofReal_one]
      have hcompl : condExpKernel ν m.ms y Aᶜ = 0 := by
        rw [measure_compl hAm (measure_ne_top _ _), hval, measure_univ, tsub_self]
      rw [hcompl, zero_mul]
    · rw [Set.indicator_of_notMem hmem] at hy
      have hval : condExpKernel ν m.ms y A = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hy, ENNReal.ofReal_zero]
      rw [hval, mul_zero]
  have hsub : symmDiff (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' A) ⊆ (A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A) := by
    intro ⟨x, y⟩ hp
    simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff] at hp ⊢
    exact hp.imp id fun h => ⟨h.2, h.1⟩
  exact measure_mono_null hsub (measure_union_null h1 h2)

/-- `Z_k ⊆ Z_{k+1}`. -/
private lemma cl_hostKra_succ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (_hS : MeasurePreserving S ν ν) (k : ℕ) :
    hostKraFactor ν S k ≤ hostKraFactor ν S (k + 1) := by
  cases k with
  | zero =>
    intro A hA
    rcases hA with ⟨hAm, hAinv⟩
    refine ⟨hAm, {c : Cube 2 → Y | c (Fin.cons false (fun _ => true)) ∈ A}, ?_, ?_⟩
    · have hvne : (Fin.cons false (fun _ => true) : Cube 2) ≠ (fun _ => false) := by
        intro heq
        have := congrFun heq ⟨1, by decide⟩
        simp at this
      let v : {u : Cube 2 // u ≠ fun _ => false} := ⟨Fin.cons false (fun _ => true), hvne⟩
      have hpre : {c : Cube 2 → Y | c (Fin.cons false (fun _ => true)) ∈ A} =
          (fun c (u : {u : Cube 2 // u ≠ fun _ => false}) => c u.1) ⁻¹' {f | f v ∈ A} := rfl
      rw [hpre]
      exact ⟨{f | f v ∈ A}, (measurable_pi_apply v) hAm, rfl⟩
    · let lf : (Cube 2 → Y) → (Cube 1 → Y) := fun c v => c (Fin.cons false v)
      have hlf_m : Measurable lf := Measurable.of_eval fun v => measurable_pi_apply _
      have hsd : symmDiff ((fun c : Cube 2 → Y => c (fun _ => false)) ⁻¹' A)
            {c : Cube 2 → Y | c (Fin.cons false (fun _ => true)) ∈ A} =
          lf ⁻¹' (symmDiff ((fun d : Cube 1 → Y => d (fun _ => false)) ⁻¹' A)
            ((fun d : Cube 1 → Y => d (fun _ => true)) ⁻¹' A)) := by
        ext c
        have h0 : Fin.cons (α := fun _ => Bool) false (fun _ : Fin 1 => false) = (fun _ : Fin 2 => false) := by
          funext i; fin_cases i <;> rfl
        simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_setOf_eq, lf, h0]
      have hm0 : MeasurableSet ((fun d : Cube 1 → Y => d (fun _ => false)) ⁻¹' A) :=
        (measurable_pi_apply _) hAm
      have hm1 : MeasurableSet ((fun d : Cube 1 → Y => d (fun _ => true)) ⁻¹' A) :=
        (measurable_pi_apply _) hAm
      have hsd1_m : MeasurableSet (symmDiff ((fun d : Cube 1 → Y => d (fun _ => false)) ⁻¹' A)
          ((fun d : Cube 1 → Y => d (fun _ => true)) ⁻¹' A)) :=
        (hm0.diff hm1).union (hm1.diff hm0)
      rw [hsd, ← Measure.map_apply hlf_m hsd1_m, cl_cubeMeasure_leftFace ν S 1]
      change ((relIndepSquare (cubeMeasure ν S 0) _ _).map (cubeSplitEquiv Y 0)) _ = 0
      rw [Measure.map_apply (cubeSplitEquiv Y 0).measurable hsd1_m]
      let A₀ : Set (Cube 0 → Y) := {d | d Fin.elim0 ∈ A}
      have hA₀_inv : MeasurableSet[MeasurableSpace.invariants (cubeShift S 0 : (Cube 0 → Y) → (Cube 0 → Y))] A₀ := by
        refine ⟨(measurable_pi_apply Fin.elim0) hAm, ?_⟩
        ext d
        simp only [Set.mem_preimage, Set.mem_setOf_eq, A₀]
        change (S (d Fin.elim0) ∈ A) ↔ (d Fin.elim0 ∈ A)
        exact Set.ext_iff.mp hAinv (d Fin.elim0)
      have hpre0 : (cubeSplitEquiv Y 0) ⁻¹' (symmDiff ((fun d : Cube 1 → Y => d (fun _ => false)) ⁻¹' A)
          ((fun d : Cube 1 → Y => d (fun _ => true)) ⁻¹' A)) =
          symmDiff (Prod.fst ⁻¹' A₀) (Prod.snd ⁻¹' A₀) := by
        ext ⟨d₀, d₁⟩
        have heq0 : (fun _ : Fin 0 => false) = Fin.elim0 := funext fun i => i.elim0
        have heq1 : (fun _ : Fin 0 => true) = Fin.elim0 := funext fun i => i.elim0
        simp only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_setOf_eq, A₀, cubeSplitEquiv,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
          heq0, heq1]
      rw [hpre0]
      exact cl_relIndepSquare_symmDiff_zero (cubeMeasure ν S 0)
        ⟨MeasurableSpace.invariants (cubeShift S 0 : (Cube 0 → Y) → (Cube 0 → Y)), invariants_le_ambient _⟩ hA₀_inv
  | succ k =>
    intro A hA
    rcases hA with ⟨hAm, B, hB_face, hB_null⟩
    let lf : (Cube (k + 3) → Y) → (Cube (k + 2) → Y) := fun c v => c (Fin.cons false v)
    have hlf_m : Measurable lf := Measurable.of_eval fun v => measurable_pi_apply _
    have hB_m : MeasurableSet B := by
      rcases hB_face with ⟨U, hU, rfl⟩
      exact (Measurable.of_eval fun v : {u : Cube (k + 2) // u ≠ fun _ => false} => measurable_pi_apply v.1) hU
    refine ⟨hAm, lf ⁻¹' B, ?_, ?_⟩
    · rcases hB_face with ⟨U, hU, rfl⟩
      let proj : ({u : Cube (k + 3) // u ≠ fun _ => false} → Y) →
          ({u : Cube (k + 2) // u ≠ fun _ => false} → Y) :=
        fun f v => f ⟨Fin.cons false v.1, fun heq => v.2 (by
          funext i; have := congrFun heq i.succ; simpa using this)⟩
      have hproj_m : Measurable proj := Measurable.of_eval fun v => measurable_pi_apply _
      exact ⟨proj ⁻¹' U, hproj_m hU, rfl⟩
    · have h0 : Fin.cons (α := fun _ => Bool) false (fun _ : Fin (k + 2) => false) =
          (fun _ : Fin (k + 3) => false) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      have hsd : symmDiff ((fun c : Cube (k + 3) → Y => c (fun _ => false)) ⁻¹' A) (lf ⁻¹' B) =
          lf ⁻¹' (symmDiff ((fun d : Cube (k + 2) → Y => d (fun _ => false)) ⁻¹' A) B) := by
        ext c
        simp only [Set.mem_symmDiff, Set.mem_preimage, lf, h0]
      have hm0 : MeasurableSet ((fun d : Cube (k + 2) → Y => d (fun _ => false)) ⁻¹' A) :=
        (measurable_pi_apply _) hAm
      have hsd_m : MeasurableSet (symmDiff ((fun d : Cube (k + 2) → Y => d (fun _ => false)) ⁻¹' A) B) :=
        (hm0.diff hB_m).union (hB_m.diff hm0)
      rw [hsd, ← Measure.map_apply hlf_m hsd_m, cl_cubeMeasure_leftFace ν S (k + 2)]
      exact hB_null

private lemma cl_hostKraInf_le (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    hostKraInfFactor ν S ≤ ⨆ k : ℕ, hostKraFactor ν S k :=
  le_rfl

/-- `Z_k(S) = Z_k(S⁻¹)`, in the form that is used. -/
private lemma cl_hostKra_symm (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (_hS : MeasurePreserving S ν ν) (k : ℕ)
    (f : Y → ℝ) (hf : AEStronglyMeasurable[hostKraFactor ν S k] f ν) :
    AEStronglyMeasurable[hostKraFactor ν S.symm k] f ν := by
  rw [cl_hostKraFactor_symm_eq ν S k]
  exact hf

private lemma cl_nil_of_step {k : ℕ} {v : ℤ → ℂ} (h : IsNilsequenceOfStep k v) :
    IsNilsequence v :=
  ⟨k, h⟩

/-- A nilsequence along the multiples of `m ≥ 1` is a nilsequence. -/
private lemma cl_nil_dilate {v : ℤ → ℂ} (h : IsNilsequence v) (m : ℕ) (_hm : 0 < m) :
    IsNilsequence (fun n : ℤ => v ((m : ℤ) * n)) := by
  rcases h with ⟨q, hq⟩
  exact ⟨q, cl_isNilsequenceOfStep_dilate hq (m : ℤ)⟩

private lemma cl_intIter_symm {Y : Type} [MeasurableSpace Y] (S : Y ≃ᵐ Y) (m : ℤ) (y : Y) :
    intIter S.symm m y = intIter S (-m) y := by
  change ((S.toEquiv : Equiv.Perm Y)⁻¹ ^ m) y = ((S.toEquiv : Equiv.Perm Y) ^ (-m)) y
  rw [inv_zpow']

private lemma cl_iterate {Y : Type} [MeasurableSpace Y] (S : Y ≃ᵐ Y) (c : ℤ) (n : ℕ) (y : Y) :
    (intIter S c)^[n] y = intIter S (c * n) y := by
  induction n with
  | zero => simp [intIter_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← intIter_add]
    congr 1
    push_cast
    ring

/-! #### Bounded functions -/

private lemma cl_int_sub {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {g e : Y → ℝ} (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) (he : Measurable e)
    (he1 : ∀ y, |e y| ≤ 1) : Integrable (fun y => |g y - e y|) ν := by
  have hm : Measurable (fun y => |g y - e y|) := continuous_abs.measurable.comp (hg.sub he)
  refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun y => ?_)
  obtain ⟨h1, h2⟩ := abs_le.mp (hg1 y)
  obtain ⟨h3, h4⟩ := abs_le.mp (he1 y)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A `1`-bounded measurable version of a conditional expectation. -/
private lemma cl_clip {Y : Type} (m : MeasurableSpace Y) [mY : MeasurableSpace Y]
    (hm : m ≤ mY) (ν : Measure Y) [IsProbabilityMeasure ν]
    (g : Y → ℝ) (hg1 : ∀ y, |g y| ≤ 1) :
    ∃ e : Y → ℝ, Measurable e ∧ (∀ y, |e y| ≤ 1) ∧ AEStronglyMeasurable[m] e ν ∧
      e =ᵐ[ν] ν[g | m] := by
  have hsm : StronglyMeasurable[m] (ν[g | m]) := stronglyMeasurable_condExp
  have hcm : Measurable (ν[g | m]) := (hsm.mono hm).measurable
  have hbd : ∀ᵐ y ∂ν, |(ν[g | m]) y| ≤ 1 := by
    have h := ae_bdd_condExp_of_ae_bdd (μ := ν) (m := m) (R := 1) (f := g)
      (Eventually.of_forall fun y => by simpa using hg1 y)
    simpa using h
  have hclip : Continuous (fun x : ℝ => max (-1) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun y => max (-1) (min 1 ((ν[g | m]) y)), hclip.measurable.comp hcm,
    fun y => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    (hclip.comp_stronglyMeasurable hsm).aestronglyMeasurable, ?_⟩
  filter_upwards [hbd] with y hy
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  change max (-1) (min 1 ((ν[g | m]) y)) = (ν[g | m]) y
  rw [min_eq_right h2, max_eq_right h1]

/-- Lévy's upward theorem in `L¹`, with a `1`-bounded approximation. -/
private lemma cl_levy {Y : Type} [mY : MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (Z : ℕ → MeasurableSpace Y) (hmono : ∀ k, Z k ≤ Z (k + 1)) (hle : ∀ k, Z k ≤ mY)
    (g : Y → ℝ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1)
    (hgZ : AEStronglyMeasurable[⨆ k, Z k] g ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (e : Y → ℝ), Measurable e ∧ (∀ y, |e y| ≤ 1) ∧ AEStronglyMeasurable[Z k] e ν ∧
      ∫ y, |g y - e y| ∂ν < ε := by
  obtain ⟨ℱ, hℱ⟩ : ∃ ℱ : Filtration ℕ mY, ∀ k, ℱ k = Z k :=
    ⟨⟨Z, monotone_nat_of_le_succ hmono, hle⟩, fun _ => rfl⟩
  have hsup : (⨆ k, Z k) ≤ ⨆ n, ℱ n := iSup_mono fun k => (hℱ k).ge
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg1 y)
  have hge : ν[g | ⨆ n, ℱ n] =ᵐ[ν] g :=
    condExp_of_aestronglyMeasurable' (iSup_le fun n => ℱ.le n) (hgZ.mono hsup) hgi
  have h1 : Tendsto (fun n => eLpNorm (ν[g | ℱ n] - ν[g | ⨆ n, ℱ n]) 1 ν) atTop (𝓝 0) :=
    MeasureTheory.tendsto_eLpNorm_condExp g
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  obtain ⟨e, hem, he1, heZ, hee⟩ := cl_clip (ℱ k) (ℱ.le k) ν g hg1
  have hd : AEStronglyMeasurable (ν[g | ℱ k] - ν[g | ⨆ n, ℱ n]) ν :=
    (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
  have h3 : ∫ y, |g y - e y| ∂ν = ∫ y, ‖(ν[g | ℱ k] - ν[g | ⨆ n, ℱ n]) y‖ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hee, hge] with y h4 h5
    change |g y - e y| = ‖(ν[g | ℱ k]) y - (ν[g | ⨆ n, ℱ n]) y‖
    rw [h5, ← h4, Real.norm_eq_abs, abs_sub_comm]
  refine ⟨k, e, hem, he1, ?_, ?_⟩
  · rw [← hℱ k]
    exact heZ
  · rw [h3, integral_norm_eq_lintegral_enorm hd, ← eLpNorm_one_eq_lintegral_enorm hd]
    exact ENNReal.toReal_lt_of_lt_ofReal hk

private lemma cl_level (Y : Type) [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (g : Y → ℝ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1)
    (hgZ : AEStronglyMeasurable[hostKraInfFactor ν S] g ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (e : Y → ℝ), Measurable e ∧ (∀ y, |e y| ≤ 1) ∧
      AEStronglyMeasurable[hostKraFactor ν S k] e ν ∧ ∫ y, |g y - e y| ∂ν < ε :=
  cl_levy ν (fun k => hostKraFactor ν S k) (fun k => cl_hostKra_succ Y ν S hS k)
    (fun k => hostKraFactor_le ν S k) g hg hg1 (hgZ.mono (cl_hostKraInf_le Y ν S)) ε hε

/-- `L¹` approximation by `1`-bounded functions with nilsequence orbits at speed `c`, for a
function on one level `Z_k`. -/
private lemma cl_nil_level (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (c : ℤ) (hc : c ≠ 0) (k : ℕ)
    (e : Y → ℝ) (he1 : ∀ y, |e y| ≤ 1) (heZ : AEStronglyMeasurable[hostKraFactor ν S k] e ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : Y → ℝ, Measurable ψ ∧ (∀ y, |ψ y| ≤ 1) ∧ ∫ y, |e y - ψ y| ∂ν < ε ∧
      ∀ᵐ y ∂ν, ∃ v : ℤ → ℂ, IsNilsequence v ∧
        ∀ n : ℕ, 1 ≤ n → ((ψ (intIter S (c * n) y) : ℝ) : ℂ) = v n := by
  have hm : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := hPub.cfh11_nil_approx Y ν S.symm (hS.symm S) k e
      (cl_hostKra_symm Y ν S hS k e heZ) he1 ε hε
    refine ⟨ψ, h1, h2, h3, ?_⟩
    filter_upwards [h4] with y hy
    obtain ⟨v, hv, hvn⟩ := hy
    refine ⟨_, cl_nil_dilate (cl_nil_of_step hv) c.natAbs hm, fun n hn => ?_⟩
    have h5 := hvn (c.natAbs * n) (Nat.mul_pos hm hn)
    have h6 : intIter S (c * n) y = intIter S.symm ((c.natAbs * n : ℕ) : ℤ) y := by
      rw [cl_intIter_symm, Nat.cast_mul, Int.natCast_natAbs, abs_of_neg hneg, neg_mul, neg_neg]
    rw [h6, h5]
    exact congrArg v (Nat.cast_mul _ _)
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := hPub.cfh11_nil_approx Y ν S hS k e heZ he1 ε hε
    refine ⟨ψ, h1, h2, h3, ?_⟩
    filter_upwards [h4] with y hy
    obtain ⟨v, hv, hvn⟩ := hy
    refine ⟨_, cl_nil_dilate (cl_nil_of_step hv) c.natAbs hm, fun n hn => ?_⟩
    have h5 := hvn (c.natAbs * n) (Nat.mul_pos hm hn)
    have h6 : intIter S (c * n) y = intIter S ((c.natAbs * n : ℕ) : ℤ) y := by
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hpos]
    rw [h6, h5]
    exact congrArg v (Nat.cast_mul _ _)

private lemma cl_nil_L1 (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (c : ℤ) (hc : c ≠ 0)
    (g : Y → ℝ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1)
    (hgZ : AEStronglyMeasurable[hostKraInfFactor ν S] g ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : Y → ℝ, Measurable ψ ∧ (∀ y, |ψ y| ≤ 1) ∧ ∫ y, |g y - ψ y| ∂ν < ε ∧
      ∀ᵐ y ∂ν, ∃ v : ℤ → ℂ, IsNilsequence v ∧
        ∀ n : ℕ, 1 ≤ n → ((ψ (intIter S (c * n) y) : ℝ) : ℂ) = v n := by
  obtain ⟨k, e, hem, he1, heZ, heg⟩ := cl_level Y ν S hS g hg hg1 hgZ (ε / 2) (half_pos hε)
  obtain ⟨ψ, h1, h2, h3, h4⟩ :=
    cl_nil_level hPub Y ν S hS c hc k e he1 heZ (ε / 2) (half_pos hε)
  refine ⟨ψ, h1, h2, ?_, h4⟩
  have i1 := cl_int_sub ν hg hg1 h1 h2
  have i2 := cl_int_sub ν hg hg1 hem he1
  have i3 := cl_int_sub ν hem he1 h1 h2
  have h5 : ∫ y, |g y - ψ y| ∂ν ≤ ∫ y, (|g y - e y| + |e y - ψ y|) ∂ν :=
    integral_mono i1 (i2.add i3) fun y => abs_sub_le (g y) (e y) (ψ y)
  have h6 : ∫ y, (|g y - e y| + |e y - ψ y|) ∂ν =
      (∫ y, |g y - e y| ∂ν) + ∫ y, |e y - ψ y| ∂ν := integral_add i2 i3
  linarith

/-- Markov: a property that holds where a function of small integral is `< δ` holds a.e. -/
private lemma cl_ae_of_small {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (P : Y → Prop) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ η : ℝ, 0 < η → ∃ E : Y → ℝ, 0 ≤ᵐ[ν] E ∧ Integrable E ν ∧ ∫ y, E y ∂ν ≤ δ * η ∧
      ∀ᵐ y ∂ν, E y < δ → P y) : ∀ᵐ y ∂ν, P y := by
  rw [ae_iff]
  have key : (ν {y | ¬ P y}).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨E, h0, hi, hint, hP⟩ := h η hη
    have m1 : δ * (ν {y | δ ≤ E y}).toReal ≤ ∫ y, E y ∂ν :=
      mul_meas_ge_le_integral_of_nonneg h0 hi δ
    have m2 : (ν {y | δ ≤ E y}).toReal ≤ η := le_of_mul_le_mul_left (m1.trans hint) hδ
    have m3 : ν {y | ¬ P y} ≤ ν {y | δ ≤ E y} := by
      refine measure_mono_ae ?_
      filter_upwards [hP] with y hy
      change ¬ P y → δ ≤ E y
      exact fun hn => not_lt.mp fun hlt => hn (hy hlt)
    have m4 := ENNReal.toReal_mono (measure_ne_top ν {y | δ ≤ E y}) m3
    linarith
  have h0 : (ν {y | ¬ P y}).toReal = 0 := le_antisymm key ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)

/-- The pointwise estimate: Birkhoff averages of `|g - ψ|` control the distance to `v`. -/
private lemma cl_pointwise {Y : Type} [MeasurableSpace Y] (S : Y ≃ᵐ Y) (c : ℤ) (g ψ : Y → ℝ)
    (y : Y) (v : ℤ → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ((ψ (intIter S (c * n) y) : ℝ) : ℂ) = v n) (E δ : ℝ) (hδ : 0 < δ)
    (hE : E < δ)
    (hB : Tendsto (fun N => birkhoffAverage ℝ (intIter S c) (fun y => |g y - ψ y|) N y) atTop
      (𝓝 E)) :
    ∀ᶠ N : ℕ in atTop,
      cesaro N (fun n : ℕ => ‖((g (intIter S (c * n) y) : ℝ) : ℂ) - v n‖) ≤ δ + δ := by
  filter_upwards [hB.eventually_lt_const hE, cesaro_single_le
    (D := ‖((g (intIter S (c * ((0 : ℕ) : ℤ)) y) : ℝ) : ℂ) - v ((0 : ℕ) : ℤ)‖) hδ] with N h1 h2
  have hpt : ∀ n : ℕ, ‖((g (intIter S (c * n) y) : ℝ) : ℂ) - v n‖ ≤
      |g (intIter S (c * n) y) - ψ (intIter S (c * n) y)| +
        (if n = 0 then ‖((g (intIter S (c * ((0 : ℕ) : ℤ)) y) : ℝ) : ℂ) - v ((0 : ℕ) : ℤ)‖
          else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [if_pos rfl]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [if_neg h.ne', add_zero, ← hv n h, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
  refine (cesaro_mono hpt N).trans ?_
  rw [cesaro_add']
  have h3 : cesaro N (fun n : ℕ => |g (intIter S (c * n) y) - ψ (intIter S (c * n) y)|) =
      birkhoffAverage ℝ (intIter S c) (fun y => |g y - ψ y|) N y := by
    unfold cesaro birkhoffAverage birkhoffSum
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cl_iterate]
  rw [h3]
  exact add_le_add h1.le h2

/-- Orbits of a real `1`-bounded `Z_∞`-measurable function are a.e. approximated in mean by
`1`-bounded nilsequences (`cfh11_nil_approx`, martingale convergence `Z_k ↑ Z_∞`, Birkhoff). -/
private lemma ae_nil_approx_one (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (c : ℤ) (hc : c ≠ 0)
    (g : Y → ℝ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1)
    (hgZ : AEStronglyMeasurable[hostKraInfFactor ν S] g ν) :
    ∀ᵐ y ∂ν, ∀ ε : ℝ, 0 < ε → ∃ u : ℤ → ℂ, IsNilsequence u ∧ (∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop,
        cesaro N (fun n : ℕ => ‖((g (intIter S (c * n) y) : ℝ) : ℂ) - u n‖) ≤ ε := by
  have h : ∀ k : ℕ, ∀ᵐ y ∂ν, ∃ u : ℤ → ℂ, IsNilsequence u ∧ (∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop, cesaro N (fun n : ℕ =>
        ‖((g (intIter S (c * n) y) : ℝ) : ℂ) - u n‖) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 := by positivity
    refine cl_ae_of_small ν _ (1 / ((k : ℝ) + 1) / 2) hδ fun η hη => ?_
    obtain ⟨ψ, hψm, hψ1, hψi, hψn⟩ := cl_nil_L1 hPub Y ν S hS c hc g hg hg1 hgZ
      (1 / ((k : ℝ) + 1) / 2 * η) (mul_pos hδ hη)
    have hi := cl_int_sub ν hg hg1 hψm hψ1
    have hT := measurePreserving_intIter S hS c
    have hB := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hT hT.measurable hi
    refine ⟨ν[fun y => |g y - ψ y| | StatLean.TimeSeries.invariantSigma (intIter S c)],
      condExp_nonneg (Eventually.of_forall fun y => abs_nonneg _), integrable_condExp, ?_, ?_⟩
    · rw [integral_condExp (StatLean.TimeSeries.invariantSigma_le _)]
      exact hψi.le
    · filter_upwards [hB, hψn] with y hy hy' hlt
      obtain ⟨v, hv, hvn⟩ := hy'
      refine ⟨v, hv, fun n hn => ?_, ?_⟩
      · rw [← hvn n hn, Complex.norm_real, Real.norm_eq_abs]
        exact hψ1 _
      · filter_upwards [cl_pointwise S c g ψ y v hvn _ _ hδ hlt hy] with N hN
        exact hN.trans_eq (add_halves _)
  filter_upwards [ae_all_iff.2 h] with y hy ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨u, hu, hu1, huN⟩ := hy k
  exact ⟨u, hu, hu1, huN.mono fun N hN => hN.trans hk.le⟩

private lemma ae_nil_approx_prod (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb0 : ∀ i, b i ≠ 0) (g : Fin K → Y → ℝ) (hg : ∀ i, Measurable (g i))
    (hg1 : ∀ i y, |g i y| ≤ 1)
    (hgZ : ∀ i, AEStronglyMeasurable[hostKraInfFactor ν S] (g i) ν) :
    ∀ᵐ y ∂ν, ∀ ε : ℝ, 0 < ε → ∃ u : ℤ → ℂ, IsNilsequence u ∧
      ∀ᶠ N : ℕ in atTop,
        cesaro N (fun n : ℕ =>
          ‖∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ) - u n‖) ≤ ε := by
  filter_upwards [ae_all_iff.2 fun i =>
    ae_nil_approx_one hPub Y ν S hS (b i) (hb0 i) (g i) (hg i) (hg1 i) (hgZ i)] with y hy ε hε
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  choose u hu hu1 huN using fun i => hy i (ε / (2 * K)) (by positivity)
  refine ⟨fun n => ∏ i : Fin K, u i n, isNilsequence_prod hK u hu, ?_⟩
  filter_upwards [eventually_all.2 huN, cesaro_single_le
    (D := ‖∏ i : Fin K, ((g i (intIter S (b i * ((0 : ℕ) : ℤ)) y) : ℝ) : ℂ) -
      ∏ i : Fin K, u i ((0 : ℕ) : ℤ)‖) (half_pos hε)] with N h1 h2
  have hpt : ∀ n : ℕ, ‖∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ) -
      ∏ i : Fin K, u i n‖ ≤
      (∑ i : Fin K, ‖((g i (intIter S (b i * n) y) : ℝ) : ℂ) - u i n‖) +
        (if n = 0 then ‖∏ i : Fin K, ((g i (intIter S (b i * ((0 : ℕ) : ℤ)) y) : ℝ) : ℂ) -
          ∏ i : Fin K, u i ((0 : ℕ) : ℤ)‖ else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [if_pos rfl]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => norm_nonneg _)
    · rw [if_neg h.ne', add_zero]
      refine norm_prod_sub_prod_le_sum _ _ _ (fun i => ?_) (fun i => hu1 i n h)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hg1 i _
  refine (cesaro_mono hpt N).trans ?_
  rw [cesaro_add', cesaro_sum]
  have h3 : ∑ i : Fin K, cesaro N (fun n : ℕ =>
      ‖((g i (intIter S (b i * n) y) : ℝ) : ℂ) - u i n‖) ≤ ε / 2 := by
    calc _ ≤ ∑ _i : Fin K, ε / (2 * K) := Finset.sum_le_sum fun i _ => h1 i
      _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  exact (add_le_add h3 h2).trans_eq (add_halves ε)

/-! ### The orthogonal term (change of direction `R = Φ_D^p ∘ Φ_V` & BFKO condition `(⊥)`) -/

private lemma cl_factor_intIter_comm {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (S : Y ≃ᵐ Y) (T : Z ≃ᵐ Z) (Φ : Y → Z) (hΦeq : ∀ y, Φ (S y) = T (Φ y)) :
    ∀ (m : ℤ) (y : Y), Φ (intIter S m y) = intIter T m (Φ y) := by
  have hsymm : ∀ y, Φ (S.symm y) = T.symm (Φ y) := fun y => by
    apply T.injective
    rw [T.apply_symm_apply, ← hΦeq, S.apply_symm_apply]
  have hnat : ∀ (n : ℕ) (y : Y), Φ (S^[n] y) = T^[n] (Φ y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; simp only [Function.iterate_succ_apply']; rw [hΦeq, ih]
  have hnat_symm : ∀ (n : ℕ) (y : Y), Φ (S.symm^[n] y) = T.symm^[n] (Φ y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; simp only [Function.iterate_succ_apply']; rw [hsymm, ih]
  intro m y
  cases m with
  | ofNat n =>
    have h1 : intIter S (Int.ofNat n) y = S^[n] y := by
      simp [intIter, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    have h2 : intIter T (Int.ofNat n) (Φ y) = T^[n] (Φ y) := by
      simp [intIter, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    rw [h1, h2, hnat]
  | negSucc n =>
    have h1 : intIter S (Int.negSucc n) y = S.symm^[n + 1] y := by
      rw [Int.negSucc_eq]
      change (S.toEquiv ^ (-((n + 1 : ℕ) : ℤ))) y = _
      rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have h2 : intIter T (Int.negSucc n) (Φ y) = T.symm^[n + 1] (Φ y) := by
      rw [Int.negSucc_eq]
      change (T.toEquiv ^ (-((n + 1 : ℕ) : ℤ))) (Φ y) = _
      rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [h1, h2, hnat_symm]

private lemma cl_condExp_invariants_of_ergodic {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (f : Y → ℂ) (hf : Integrable f ν) :
    ν[f | MeasurableSpace.invariants (S : Y → Y)] =ᵐ[ν] fun _ => ∫ y, f y ∂ν := by
  have hsm : StronglyMeasurable[MeasurableSpace.invariants (S : Y → Y)]
      (ν[f | MeasurableSpace.invariants (S : Y → Y)]) := stronglyMeasurable_condExp
  have hconst : ∃ c : ℂ, ν[f | MeasurableSpace.invariants (S : Y → Y)] =ᵐ[ν] fun _ => c := by
    have hinv_f : (ν[f | MeasurableSpace.invariants (S : Y → Y)]) ∘ S =
        ν[f | MeasurableSpace.invariants (S : Y → Y)] := by
      funext y
      have hmeas : Measurable[MeasurableSpace.invariants (S : Y → Y)]
          (ν[f | MeasurableSpace.invariants (S : Y → Y)]) := hsm.measurable
      have hset := hmeas (measurableSet_singleton ((ν[f | MeasurableSpace.invariants (S : Y → Y)]) (S y)))
      have hpre := hset.2
      have hmem : y ∈ (S : Y → Y) ⁻¹' ((ν[f | MeasurableSpace.invariants (S : Y → Y)]) ⁻¹'
          {(ν[f | MeasurableSpace.invariants (S : Y → Y)]) (S y)}) := rfl
      rw [hpre] at hmem
      exact hmem.symm
    have hre : ∃ c : ℝ, (fun y => ((ν[f | MeasurableSpace.invariants (S : Y → Y)]) y).re) =ᵐ[ν] fun _ => c :=
      hS.toPreErgodic.ae_eq_const_of_ae_eq_comp
        (Complex.continuous_re.measurable.comp (hsm.mono (invariants_le_ambient _)).measurable)
        (funext fun y => congrArg Complex.re (congrFun hinv_f y))
    have him : ∃ c : ℝ, (fun y => ((ν[f | MeasurableSpace.invariants (S : Y → Y)]) y).im) =ᵐ[ν] fun _ => c :=
      hS.toPreErgodic.ae_eq_const_of_ae_eq_comp
        (Complex.continuous_im.measurable.comp (hsm.mono (invariants_le_ambient _)).measurable)
        (funext fun y => congrArg Complex.im (congrFun hinv_f y))
    rcases hre with ⟨cr, hcr⟩; rcases him with ⟨ci, hci⟩
    refine ⟨⟨cr, ci⟩, ?_⟩
    filter_upwards [hcr, hci] with y hyr hyi
    exact Complex.ext hyr hyi
  rcases hconst with ⟨c, hc⟩
  have hceq : c = ∫ y, f y ∂ν := by
    have h1 : ∫ y, (ν[f | MeasurableSpace.invariants (S : Y → Y)]) y ∂ν = ∫ y, f y ∂ν :=
      integral_condExp (invariants_le_ambient _)
    have h2 : ∫ y, (ν[f | MeasurableSpace.invariants (S : Y → Y)]) y ∂ν = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    exact h2.symm.trans h1
  rw [hceq] at hc
  exact hc

private lemma cl_uniformityPower_factor_ergodic {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Y) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    (S : Y ≃ᵐ Y) (T : Z ≃ᵐ Z) (hS : Ergodic S ν) (hT : Ergodic T μ)
    (Φ : Y → Z) (hΦmp : MeasurePreserving Φ ν μ) (hΦeq : ∀ y, Φ (S y) = T (Φ y)) :
    ∀ (l : ℕ) (f : Z → ℂ), MemLp f ⊤ μ →
      uniformityPower ν (intIter S) l (f ∘ Φ) = uniformityPower μ (intIter T) l f
  | 0, _, _ => rfl
  | 1, f, hf => by
    dsimp only [uniformityPower]
    have h1 : intIter S 1 = (S : Y → Y) := by funext y; simp [intIter]
    have h2 : intIter T 1 = (T : Z → Z) := by funext z; simp [intIter]
    rw [h1, h2]
    have hce1 := cl_condExp_invariants_of_ergodic ν S hS (f ∘ Φ)
      ((hf.comp_measurePreserving hΦmp).integrable (by simp))
    have hce2 := cl_condExp_invariants_of_ergodic μ T hT f (hf.integrable (by simp))
    have hint_eq : ∫ y, (f ∘ Φ) y ∂ν = ∫ z, f z ∂μ := by
      have hm : AEStronglyMeasurable f (ν.map Φ) := by rw [hΦmp.map_eq]; exact hf.aestronglyMeasurable
      calc ∫ y, (f ∘ Φ) y ∂ν = ∫ z, f z ∂(ν.map Φ) := (integral_map hΦmp.measurable.aemeasurable hm).symm
        _ = ∫ z, f z ∂μ := by rw [hΦmp.map_eq]
    have hνc : eLpNorm (fun _ : Y => ∫ z, f z ∂μ) 2 ν = ‖∫ z, f z ∂μ‖ₑ := by
      rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero ν), measure_univ]; simp
    have hμc : eLpNorm (fun _ : Z => ∫ z, f z ∂μ) 2 μ = ‖∫ z, f z ∂μ‖ₑ := by
      rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero μ), measure_univ]; simp
    rw [eLpNorm_congr_ae hce1, eLpNorm_congr_ae hce2, hint_eq, hνc, hμc]
  | l + 2, f, hf => by
    dsimp only [uniformityPower]
    congr 1; funext H; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have hcomm : (fun y => (f ∘ Φ) (intIter S h y) * conj ((f ∘ Φ) y)) =
        (fun z => f (intIter T h z) * conj (f z)) ∘ Φ := by
      funext y; simp only [Function.comp_apply, cl_factor_intIter_comm S T Φ hΦeq]
    rw [hcomm]
    have hf_shift : MemLp (fun z => f (intIter T h z) * conj (f z)) ⊤ μ :=
      (hf.comp_measurePreserving (measurePreserving_intIter T hT.toMeasurePreserving h)).mul
        (memLp_top_of_bound (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
          (eLpNorm f ⊤ μ).toReal (by
            have h := enorm_ae_le_eLpNormEssSup f μ
            have hne : eLpNormEssSup f μ ≠ ⊤ := by
              rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_ne_top
            filter_upwards [h] with z hz
            rw [Complex.norm_conj]
            have h1 := ENNReal.toReal_mono hne hz
            rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
            simpa only [toReal_enorm] using h1))
    exact cl_uniformityPower_factor_ergodic ν μ S T hS hT Φ hΦmp hΦeq (l + 1) _ hf_shift

private lemma cl_uniformityPower_factor_eq (hPub : PublishedInputs)
    (Y Z : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Y) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    (S : Y ≃ᵐ Y) (T : Z ≃ᵐ Z) (hS : MeasurePreserving S ν ν) (hT : MeasurePreserving T μ μ)
    (Φ : Y → Z) (hΦmp : MeasurePreserving Φ ν μ) (hΦeq : ∀ y, Φ (S y) = T (Φ y))
    (l : ℕ) (hl : 1 ≤ l) (f : Z → ℂ) (hfm : Measurable f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    uniformityPower ν (intIter S) l (f ∘ Φ) = uniformityPower μ (intIter T) l f := by
  have hf_mem : MemLp f ⊤ μ := memLp_top_of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall hf1)
  obtain ⟨κ, hκM, hκ_dis, hκ_erg⟩ := CantorSzemeredi.Proof.exists_ergodic_decomposition ν S hS
  obtain ⟨Nset, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hκ_erg)
  have hG_ne : (Nsetᶜ : Set Y).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : ν Set.univ = 0 := by
      rw [← Set.compl_empty, ← hemp, compl_compl]; exact hN0
    rw [measure_univ] at this; exact one_ne_zero this
  obtain ⟨y₀, hy₀⟩ := hG_ne
  classical
  let κ' : Y → Measure Y := fun y => if y ∈ Nsetᶜ then κ y else κ y₀
  have hκ'_erg : ∀ y, Ergodic S (κ' y) := fun y => by
    dsimp only [κ']; split_ifs with hy
    · by_contra hnot; exact hy (hNsub hnot)
    · by_contra hnot; exact hy₀ (hNsub hnot)
  have hκ'_prob : ∀ y, IsProbabilityMeasure (κ' y) := fun y => by
    dsimp only [κ']; split_ifs <;> exact hκM.isProbabilityMeasure _
  have hκ'_dis : ∀ s, MeasurableSet s → Measurable (fun y => κ' y s) ∧ ν s = ∫⁻ y, κ' y s ∂ν := by
    intro s hs
    have heq_m : (fun y => κ' y s) = fun y => if y ∈ Nsetᶜ then κ y s else κ y₀ s := by
      funext y; dsimp only [κ']; split_ifs <;> rfl
    refine ⟨by rw [heq_m]; exact Measurable.ite hNm.compl (Kernel.measurable_coe κ hs) measurable_const, ?_⟩
    rw [hκ_dis s hs]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ y ∂ν, y ∈ Nsetᶜ := by
      rw [ae_iff]; simpa using hN0
    filter_upwards [hae] with y hy
    simp only [κ', if_pos hy]
  let κZ : Y → Measure Z := fun y => (κ' y).map Φ
  have hκZ_prob : ∀ y, IsProbabilityMeasure (κZ y) := fun y =>
    haveI := hκ'_prob y; isProb_map hΦmp.measurable
  have hκZ_erg : ∀ y, Ergodic T (κZ y) := fun y => by
    haveI := hκ'_prob y; haveI := hκZ_prob y
    have hmpT : MeasurePreserving T (κZ y) (κZ y) := by
      refine ⟨T.measurable, ?_⟩
      change ((κ' y).map Φ).map T = (κ' y).map Φ
      rw [Measure.map_map T.measurable hΦmp.measurable,
        show (T : Z → Z) ∘ Φ = Φ ∘ S from funext fun u => (hΦeq u).symm,
        ← Measure.map_map hΦmp.measurable S.measurable, (hκ'_erg y).toMeasurePreserving.map_eq]
    refine Ergodic.of_preimage_eq hmpT fun s hs hTs => ?_
    have hpre : (S : Y → Y) ⁻¹' (Φ ⁻¹' s) = Φ ⁻¹' s := by
      ext u; simp only [Set.mem_preimage, hΦeq]; exact Set.ext_iff.mp hTs (Φ u)
    have h01 := (hκ'_erg y).ae_empty_or_univ (hΦmp.measurable hs).nullMeasurableSet
      (EventuallyEq.of_eq hpre)
    refine (Filter.eventuallyEmptyOrUniv_iff').mpr ?_
    rcases h01 with h0 | h1
    · left
      exact ae_eq_empty.mpr (by rw [show κZ y s = (κ' y) (Φ ⁻¹' s) from Measure.map_apply hΦmp.measurable hs]; exact ae_eq_empty.mp h0)
    · right
      exact ae_eq_univ.mpr (by
        rw [show κZ y sᶜ = (κ' y) (Φ ⁻¹' sᶜ) from Measure.map_apply hΦmp.measurable hs.compl, Set.preimage_compl]
        exact ae_eq_univ.mp h1)
  have hκZ_dis : ∀ s, MeasurableSet s → Measurable (fun y => κZ y s) ∧ μ s = ∫⁻ y, κZ y s ∂ν := by
    intro s hs
    have hpre_eq : (fun y => κZ y s) = fun y => κ' y (Φ ⁻¹' s) := funext fun y =>
      Measure.map_apply hΦmp.measurable hs
    rw [hpre_eq, ← hΦmp.measure_preimage hs.nullMeasurableSet]
    exact hκ'_dis (Φ ⁻¹' s) (hΦmp.measurable hs)
  have h1 := hPub.cfh11_ergodic_disint Y Y ν ν κ' S hS
    (fun y => ⟨hκ'_prob y, (hκ'_erg y).toMeasurePreserving⟩) hκ'_dis l hl 1 one_ne_zero
    (f ∘ Φ) (hf_mem.comp_measurePreserving hΦmp)
  have h2 := hPub.cfh11_ergodic_disint Z Y μ ν κZ T hT
    (fun y => ⟨hκZ_prob y, (hκZ_erg y).toMeasurePreserving⟩) hκZ_dis l hl 1 one_ne_zero f hf_mem
  rw [← uniformityPowerMod_one_eq, ← uniformityPowerMod_one_eq, h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  haveI := hκ'_prob y; haveI := hκZ_prob y
  rw [uniformityPowerMod_one_eq, uniformityPowerMod_one_eq]
  exact cl_uniformityPower_factor_ergodic (κ' y) (κZ y) S T (hκ'_erg y) (hκZ_erg y) Φ
    ⟨hΦmp.measurable, rfl⟩ hΦeq l f
    (memLp_top_of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall hf1))

private lemma cl_measure_eq_of_integral_cont {α : Type*} [MetricSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h : ∀ f : C(α, ℝ), ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  haveI : OpensMeasurableSpace α := BorelSpace.opensMeasurable
  let p₁ : ProbabilityMeasure α := ⟨μ₁, inferInstance⟩
  let p₂ : ProbabilityMeasure α := ⟨μ₂, inferInstance⟩
  have ht : Tendsto (fun _ : ℕ => p₁) atTop (𝓝 p₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
      have heq : ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := h ⟨f, f.continuous⟩
      exact tendsto_const_nhds.congr fun _ => heq.symm
  have hp : p₁ = p₂ := tendsto_nhds_unique tendsto_const_nhds ht
  exact congrArg ProbabilityMeasure.toMeasure hp

private lemma cl_prod_subalgebra_dense {α β : Type*} [MetricSpace α] [CompactSpace α]
    [MetricSpace β] [CompactSpace β] :
    (Algebra.adjoin ℝ (({g : C(α × β, ℝ) | ∃ f : C(α, ℝ), g = f.comp ContinuousMap.fst} : Set C(α × β, ℝ)) ∪
      ({g : C(α × β, ℝ) | ∃ f : C(β, ℝ), g = f.comp ContinuousMap.snd} : Set C(α × β, ℝ)))).topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy => ?_
  by_cases h1 : x.1 ≠ y.1
  · let f : C(α, ℝ) := ⟨fun a => dist a x.1, continuous_id.dist continuous_const⟩
    have hmem : f.comp ContinuousMap.fst ∈ Algebra.adjoin ℝ
        (({g : C(α × β, ℝ) | ∃ f : C(α, ℝ), g = f.comp ContinuousMap.fst} : Set C(α × β, ℝ)) ∪
         ({g : C(α × β, ℝ) | ∃ f : C(β, ℝ), g = f.comp ContinuousMap.snd} : Set C(α × β, ℝ))) :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨f, rfl⟩)
    refine ⟨f.comp ContinuousMap.fst, ⟨f.comp ContinuousMap.fst, hmem, rfl⟩, ?_⟩
    change dist x.1 x.1 ≠ dist y.1 x.1
    rw [dist_self]
    exact (dist_pos.mpr h1.symm).ne
  · push_neg at h1
    have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
    let f : C(β, ℝ) := ⟨fun b => dist b x.2, continuous_id.dist continuous_const⟩
    have hmem : f.comp ContinuousMap.snd ∈ Algebra.adjoin ℝ
        (({g : C(α × β, ℝ) | ∃ f : C(α, ℝ), g = f.comp ContinuousMap.fst} : Set C(α × β, ℝ)) ∪
         ({g : C(α × β, ℝ) | ∃ f : C(β, ℝ), g = f.comp ContinuousMap.snd} : Set C(α × β, ℝ))) :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨f, rfl⟩)
    refine ⟨f.comp ContinuousMap.snd, ⟨f.comp ContinuousMap.snd, hmem, rfl⟩, ?_⟩
    change dist x.2 x.2 ≠ dist y.2 x.2
    rw [dist_self]
    exact (dist_pos.mpr h2.symm).ne

private lemma cl_measure_eq_of_integral_prod_cont {α β : Type*} [MetricSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] [MetricSpace β] [CompactSpace β]
    [MeasurableSpace β] [BorelSpace β]
    (μ₁ μ₂ : Measure (α × β)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (f : C(α, ℝ)) (g : C(β, ℝ)),
      ∫ p, f p.1 * g p.2 ∂μ₁ = ∫ p, f p.1 * g p.2 ∂μ₂) :
    μ₁ = μ₂ := by
  refine cl_measure_eq_of_integral_cont μ₁ μ₂ fun F => ?_
  let S : Set C(α × β, ℝ) := {k | ∫ p, k p ∂μ₁ = ∫ p, k p ∂μ₂}
  have hS_closed : IsClosed S := by
    have hc : ∀ (μ : Measure (α × β)) [IsProbabilityMeasure μ],
        Continuous (fun k : C(α × β, ℝ) => ∫ p, k p ∂μ) := fun μ _ => by
      refine Metric.continuous_iff.mpr fun k ε hε => ⟨ε / 2, half_pos hε, fun k' hk' => ?_⟩
      rw [Real.dist_eq, ← integral_sub (k'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      calc |∫ p, (k' p - k p) ∂μ| ≤ ∫ p, |k' p - k p| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _p, (ε / 2) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun p => ?_)
            have h1 : dist (k' p) (k p) ≤ dist k' k := ContinuousMap.dist_apply_le_dist p
            rw [Real.dist_eq] at h1
            exact h1.trans hk'.le
        _ = ε / 2 := by simp
        _ < ε := half_lt_self hε
    exact isClosed_eq (hc μ₁) (hc μ₂)
  let P : Set C(α × β, ℝ) := {k | ∃ (f : C(α, ℝ)) (g : C(β, ℝ)), k = (f.comp ContinuousMap.fst) * (g.comp ContinuousMap.snd)}
  let A : Subalgebra ℝ C(α × β, ℝ) :=
    { carrier := (Submodule.span ℝ P : Set C(α × β, ℝ))
      one_mem' := Submodule.subset_span ⟨1, 1, by ext p; simp⟩
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, by ext p; simp⟩)
      mul_mem' := by
        intro x y hx hy
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨f₁, g₁, rfl⟩
          induction hy using Submodule.span_induction with
          | mem v hv =>
            rcases hv with ⟨f₂, g₂, rfl⟩
            exact Submodule.subset_span ⟨f₁ * f₂, g₁ * g₂, by ext p; simp; ring⟩
          | zero => simp
          | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih }
  have hA_S : ∀ k ∈ A, k ∈ S := by
    intro k hk
    change k ∈ Submodule.span ℝ P at hk
    induction hk using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, g, rfl⟩
      exact h f g
    | zero => simp [S]
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      change ∫ p, (u₁ p + u₂ p) ∂μ₁ = ∫ p, (u₁ p + u₂ p) ∂μ₂
      rw [integral_add (u₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (u₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_add (u₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (u₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          ih₁, ih₂]
    | smul c u _ ih =>
      change ∫ p, c * u p ∂μ₁ = ∫ p, c * u p ∂μ₂
      rw [integral_const_mul, integral_const_mul, ih]
  have hgen_le : Algebra.adjoin ℝ ({g : C(α × β, ℝ) | ∃ f : C(α, ℝ), g = f.comp ContinuousMap.fst} ∪
      {g : C(α × β, ℝ) | ∃ f : C(β, ℝ), g = f.comp ContinuousMap.snd}) ≤ A := by
    rw [Algebra.adjoin_le_iff]
    rintro k (⟨f, rfl⟩ | ⟨g, rfl⟩)
    · exact Submodule.subset_span ⟨f, 1, by ext p; simp⟩
    · exact Submodule.subset_span ⟨1, g, by ext p; simp⟩
  have hdense : A.topologicalClosure = ⊤ :=
    top_unique ((cl_prod_subalgebra_dense (α := α) (β := β)).symm.trans_le
      (Subalgebra.topologicalClosure_mono hgen_le))
  have hF_mem : F ∈ closure (A : Set C(α × β, ℝ)) := by
    have : F ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  exact hS_closed.closure_subset_iff.mpr hA_S hF_mem

private lemma cl_measurable_of_integral_cont {Y E : Type*} [MeasurableSpace Y]
    [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Y → Measure E) (hρprob : ∀ y, IsProbabilityMeasure (ρ y))
    (hcont : ∀ f : C(E, ℝ), Measurable (fun y => ∫ e, f e ∂(ρ y))) :
    Measurable ρ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    (by simp [measurable_const])
    (fun U hU => ?_)
    (fun t ht htm => by
      have heq : (fun y => ρ y tᶜ) = fun y => 1 - ρ y t := funext fun y => by
        haveI := hρprob y
        rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [heq]
      exact measurable_const.sub htm)
    (fun f hd hf hfm => by
      have heq : (fun y => ρ y (⋃ n, f n)) = fun y => ∑' n, ρ y (f n) := funext fun y =>
        measure_iUnion hd hf
      rw [heq]
      exact Measurable.ennreal_tsum hfm)
    s hs
  -- Open set `U`: if `U = Set.univ`, measure is constant `1`; else `U.indicator 1 = ⨆ k, min 1 (k * infDist · Uᶜ)`
  by_cases hUuniv : U = Set.univ
  · subst hUuniv
    have heq : (fun y => ρ y Set.univ) = fun _ => 1 := funext fun y => by
      haveI := hρprob y; exact measure_univ
    rw [heq]; exact measurable_const
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUuniv
    let fk : ℕ → C(E, ℝ) := fun k =>
      ⟨fun e => min 1 ((k : ℝ) * Metric.infDist e Uᶜ),
        continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))⟩
    have hfk_nonneg : ∀ k e, 0 ≤ fk k e := fun k e =>
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)
    have hfk_mono : ∀ e, Monotone (fun k => ENNReal.ofReal (fk k e)) := fun e m n hmn =>
      ENNReal.ofReal_le_ofReal (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Metric.infDist_nonneg))
    have hfk_sup : ∀ e, (⨆ k : ℕ, ENNReal.ofReal (fk k e)) = U.indicator 1 e := by
      intro e
      by_cases he : e ∈ U
      · rw [Set.indicator_of_mem he, Pi.one_apply]
        have hpos : 0 < Metric.infDist e Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h he)
        refine le_antisymm (iSup_le fun k => ?_) ?_
        · exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
        · obtain ⟨k, hk⟩ := exists_nat_gt (Metric.infDist e Uᶜ)⁻¹
          have hmul : 1 ≤ (k : ℝ) * Metric.infDist e Uᶜ := by
            have := (inv_lt_iff_one_lt_mul₀ hpos).mp hk
            linarith
          have hfk1 : fk k e = 1 := min_eq_left hmul
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (fk k e) := by rw [hfk1, ENNReal.ofReal_one]
            _ ≤ ⨆ n : ℕ, ENNReal.ofReal (fk n e) := le_iSup (fun n => ENNReal.ofReal (fk n e)) k
      · rw [Set.indicator_of_notMem he]
        have h0 : Metric.infDist e Uᶜ = 0 := Metric.infDist_zero_of_mem he
        have hfk0 : ∀ k : ℕ, ENNReal.ofReal (fk k e) = 0 := fun k => by
          dsimp only [fk, ContinuousMap.coe_mk]
          rw [h0, mul_zero, min_eq_right zero_le_one, ENNReal.ofReal_zero]
        simp_rw [hfk0]
        exact iSup_const
    have hmeas_eq : (fun y => ρ y U) = fun y => ⨆ k : ℕ, ENNReal.ofReal (∫ e, fk k e ∂(ρ y)) := by
      funext y
      haveI := hρprob y
      have hU_m : MeasurableSet U := hU.measurableSet
      rw [← lintegral_indicator_one hU_m]
      simp_rw [← hfk_sup]
      rw [lintegral_iSup (fun k => (fk k).continuous.measurable.ennreal_ofReal)
        (fun m n hmn e => hfk_mono e hmn)]
      congr 1; funext k
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((fk k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall (hfk_nonneg k))]
    rw [hmeas_eq]
    exact Measurable.iSup fun k => ENNReal.continuous_ofReal.measurable.comp (hcont (fk k))

set_option maxHeartbeats 800000 in
private lemma cl_empirical_kernel (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    let E := O.Space × (Fin K → Y)
    let Sm : Y ≃ᵐ Y := S.toMeasurableEquiv
    let ΦD : (Y × E) ≃ᵐ (Y × E) :=
      Sm.prodCongr ((MeasurableEquiv.refl O.Space).prodCongr (MeasurableEquiv.piCongrRight fun _ => Sm))
    let ΦV : (Y × E) ≃ᵐ (Y × E) :=
      (MeasurableEquiv.refl Y).prodCongr
        (O.homeo.toMeasurableEquiv.prodCongr (MeasurableEquiv.piCongrRight fun i => intIterEquiv Sm (b i)))
    ∃ (Y₀ : Set Y) (κ : Kernel Y E), MeasurableSet Y₀ ∧ ν Y₀ = 1 ∧ IsMarkovKernel κ ∧
      (∀ y ∈ Y₀, ∀ ψ : C(E, ℝ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
          atTop (𝓝 (∫ e, ψ e ∂(κ y)))) ∧
      MeasurePreserving ΦD (ν ⊗ₘ κ) (ν ⊗ₘ κ) ∧
      MeasurePreserving ΦV (ν ⊗ₘ κ) (ν ⊗ₘ κ) := by
  intro E Sm ΦD ΦV
  have hSm_mp : MeasurePreserving Sm ν ν := hS
  haveI : Nonempty C(O.Space, ℝ) := ⟨0⟩
  haveI : Nonempty C(Y, ℝ) := ⟨0⟩
  obtain ⟨D₀, hD₀_dense⟩ := TopologicalSpace.exists_dense_seq C(O.Space, ℝ)
  obtain ⟨D₁, hD₁_dense⟩ := TopologicalSpace.exists_dense_seq C(Y, ℝ)
  let A : E ≃ₜ E := O.homeo.prodCongr (Homeomorph.piCongrRight fun i => homeoZPow S (b i))
  let e₀ : Y → E := fun y => (O.point 0, fun _ => y)
  have hA_iter : ∀ (h : ℕ) (y : Y), (A^[h]) (e₀ y) = (O.point h, fun i => intIter Sm (b i * h) y) := by
    intro h y
    induction h with
    | zero =>
      ext i
      · simp [e₀, OrbitSpace.point]
      · simp [e₀, intIter]
    | succ h ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ ?_
      · funext i
        change (O.U i) (((O.U i).toEquiv ^ (h : ℤ)) (O.z₀ i)) = ((O.U i).toEquiv ^ ((h + 1 : ℕ) : ℤ)) (O.z₀ i)
        change ((O.U i).toEquiv * (O.U i).toEquiv ^ (h : ℤ)) (O.z₀ i) = _
        rw [← zpow_one_add, Nat.cast_succ, add_comm]
      · funext i
        change (Sm.toEquiv ^ (b i) * Sm.toEquiv ^ (b i * (h : ℤ))) y =
          (Sm.toEquiv ^ (b i * ((h + 1 : ℕ) : ℤ))) y
        rw [← zpow_add]
        congr 2; push_cast; ring
  -- Index monomials in `D₀, D₁` by `L : List (ℕ ⊕ Fin K × ℕ)`
  let F_L : List (ℕ ⊕ Fin K × ℕ) → C(O.Space, ℝ) := fun L =>
    (L.map fun s => match s with | Sum.inl n => D₀ n | Sum.inr _ => 1).prod
  let H_L : List (ℕ ⊕ Fin K × ℕ) → Fin K → C(Y, ℝ) := fun L i =>
    (L.map fun s => match s with | Sum.inl _ => 1 | Sum.inr (j, m) => if j = i then D₁ m else 1).prod
  let mon : List (ℕ ⊕ Fin K × ℕ) → C(E, ℝ) := fun L =>
    ((F_L L).comp ContinuousMap.fst) *
      ∏ i : Fin K, ((H_L L i).comp ((ContinuousMap.eval i).comp ContinuousMap.snd))
  have hmon_apply : ∀ L (p : E), mon L p = F_L L p.1 * ∏ i : Fin K, H_L L i (p.2 i) := fun L p => by
    have hprod_eval : ∀ (s : Finset (Fin K)) (φ : Fin K → C(E, ℝ)),
        (∏ i ∈ s, φ i) p = ∏ i ∈ s, φ i p := by
      classical
      intro s φ
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ContinuousMap.mul_apply, ih]
    dsimp only [mon]
    rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply, hprod_eval]
    rfl
  have hmon_nil : mon [] = 1 := by ext p; simp [hmon_apply, F_L, H_L]
  have hmon_append : ∀ L₁ L₂, mon (L₁ ++ L₂) = mon L₁ * mon L₂ := by
    intro L₁ L₂; ext p
    have hF : F_L (L₁ ++ L₂) p.1 = F_L L₁ p.1 * F_L L₂ p.1 := by
      dsimp only [F_L]; rw [List.map_append, List.prod_append, ContinuousMap.mul_apply]
    have hH : ∀ i : Fin K, H_L (L₁ ++ L₂) i (p.2 i) = H_L L₁ i (p.2 i) * H_L L₂ i (p.2 i) := fun i => by
      dsimp only [H_L]; rw [List.map_append, List.prod_append, ContinuousMap.mul_apply]
    simp only [hmon_apply, ContinuousMap.mul_apply, hF, hH]
    rw [Finset.prod_mul_distrib]; ring
  -- Apply `thm_5_1_transfer` to each countable monomial `L`
  have hmon_conv : ∀ L : List (ℕ ⊕ Fin K × ℕ),
      ∀ᵐ y ∂ν, ∃ l : ℝ, Tendsto (fun H : ℕ =>
        cesaro H (fun h : ℕ => mon L (O.point h, fun i => intIter Sm (b i * h) y))) atTop (𝓝 l) := by
    intro L
    let FC : C(O.Space, ℂ) := ⟨fun w => ((F_L L w : ℝ) : ℂ), Complex.continuous_ofReal.comp (F_L L).continuous⟩
    let gC : Fin K → Y → ℂ := fun i y => ((H_L L i y : ℝ) : ℂ)
    have hgC : ∀ i, MemLp (gC i) ⊤ ν := fun i =>
      memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (H_L L i).continuous.measurable).aestronglyMeasurable
        ‖BoundedContinuousFunction.mkOfCompact (H_L L i)‖
        (Eventually.of_forall fun y => by
          dsimp only [gC]; rw [Complex.norm_real]
          exact (BoundedContinuousFunction.mkOfCompact (H_L L i)).norm_coe_le_norm y)
    have htr := (thm_5_1_transfer hPub O hO FC Y ν Sm hSm_mp K hK b hb hb0 gC hgC).1
    filter_upwards [htr] with y ⟨lC, hlC⟩
    refine ⟨lC.re, ?_⟩
    have hre := (Complex.continuous_re.tendsto lC).comp hlC
    refine hre.congr fun H => ?_
    simp_rw [Function.comp_apply, cesaro, hmon_apply]
    dsimp only [FC, gC, ContinuousMap.coe_mk]
    have hprod_ofReal : ∀ h : ℕ,
        (((F_L L (O.point h) : ℝ) : ℂ) * ∏ i : Fin K, ((H_L L i (intIter Sm (b i * h) y) : ℝ) : ℂ)) =
        (((F_L L (O.point h) * ∏ i : Fin K, H_L L i (intIter Sm (b i * h) y) : ℝ)) : ℂ) := fun h => by
      rw [Complex.ofReal_mul, Complex.ofReal_prod]
    simp_rw [hprod_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hall_mon : ∀ᵐ y ∂ν, ∀ L : List (ℕ ⊕ Fin K × ℕ),
      ∃ l : ℝ, Tendsto (fun H : ℕ =>
        cesaro H (fun h : ℕ => mon L (O.point h, fun i => intIter Sm (b i * h) y))) atTop (𝓝 l) :=
    ae_all_iff.mpr hmon_conv
  obtain ⟨Nset, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hall_mon)
  let Y₀ : Set Y := Nsetᶜ
  have hY₀m : MeasurableSet Y₀ := hNm.compl
  have hY₀1 : ν Y₀ = 1 := by
    rw [measure_compl hNm (measure_ne_top ν _), hN0, measure_univ, tsub_zero]
  -- Span of `{mon L}` is a dense subalgebra of `C(E, ℝ)`
  let A_alg : Subalgebra ℝ C(E, ℝ) :=
    { carrier := (Submodule.span ℝ (Set.range mon) : Set C(E, ℝ))
      one_mem' := Submodule.subset_span ⟨[], hmon_nil⟩
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], hmon_nil⟩)
      mul_mem' := by
        intro x y hx hy
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨L₁, rfl⟩
          induction hy using Submodule.span_induction with
          | mem v hv =>
            rcases hv with ⟨L₂, rfl⟩
            exact Submodule.subset_span ⟨L₁ ++ L₂, hmon_append L₁ L₂⟩
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih }
  have hA_dense : A_alg.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun p q hpq => ?_
    by_cases h1 : p.1 ≠ q.1
    · let f : C(O.Space, ℝ) := ⟨fun w => dist w p.1, continuous_id.dist continuous_const⟩
      have hpos : 0 < dist q.1 p.1 := dist_pos.mpr h1.symm
      obtain ⟨g₀, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hD₀_dense f) (dist q.1 p.1 / 3) (by positivity)
      have hmem : mon [Sum.inl n] ∈ A_alg := Submodule.subset_span ⟨[Sum.inl n], rfl⟩
      refine ⟨mon [Sum.inl n], ⟨mon [Sum.inl n], hmem, rfl⟩, ?_⟩
      have hm_eq : ∀ e : E, mon [Sum.inl n] e = D₀ n e.1 := fun e => by simp [hmon_apply, F_L, H_L]
      rw [hm_eq, hm_eq]
      have hdp : |f p.1 - D₀ n p.1| < dist q.1 p.1 / 3 := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist p.1).trans_lt hn
      have hdq : |f q.1 - D₀ n q.1| < dist q.1 p.1 / 3 := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist q.1).trans_lt hn
      have hfp : f p.1 = 0 := dist_self p.1
      have hfq : f q.1 = dist q.1 p.1 := rfl
      rw [hfp] at hdp; rw [hfq] at hdq
      intro heq
      rw [heq, abs_sub_comm 0 (D₀ n q.1), sub_zero] at hdp
      have htri := abs_sub_le (dist q.1 p.1) (D₀ n q.1) 0
      rw [sub_zero, abs_of_pos hpos, sub_zero] at htri
      linarith
    · push_neg at h1
      have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      obtain ⟨i, hi⟩ : ∃ i : Fin K, p.2 i ≠ q.2 i := by
        by_contra hall; push_neg at hall; exact h2 (funext hall)
      let f : C(Y, ℝ) := ⟨fun y => dist y (p.2 i), continuous_id.dist continuous_const⟩
      have hpos : 0 < dist (q.2 i) (p.2 i) := dist_pos.mpr hi.symm
      obtain ⟨g₁, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hD₁_dense f) (dist (q.2 i) (p.2 i) / 3) (by positivity)
      have hmem : mon [Sum.inr (i, n)] ∈ A_alg := Submodule.subset_span ⟨[Sum.inr (i, n)], rfl⟩
      refine ⟨mon [Sum.inr (i, n)], ⟨mon [Sum.inr (i, n)], hmem, rfl⟩, ?_⟩
      have hm_eq : ∀ e : E, mon [Sum.inr (i, n)] e = D₁ n (e.2 i) := fun e => by
        rw [hmon_apply]
        have hF1 : F_L [Sum.inr (i, n)] e.1 = 1 := by simp [F_L]
        have hH1 : ∀ j : Fin K, H_L [Sum.inr (i, n)] j (e.2 j) = if i = j then D₁ n (e.2 j) else 1 := fun j => by
          dsimp only [H_L]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]
        simp_rw [hF1, one_mul, hH1]
        rw [Finset.prod_ite_eq Finset.univ i (fun j => D₁ n (e.2 j)), if_pos (Finset.mem_univ i)]
      rw [hm_eq, hm_eq]
      have hdp : |f (p.2 i) - D₁ n (p.2 i)| < dist (q.2 i) (p.2 i) / 3 := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist (p.2 i)).trans_lt hn
      have hdq : |f (q.2 i) - D₁ n (q.2 i)| < dist (q.2 i) (p.2 i) / 3 := by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist (q.2 i)).trans_lt hn
      have hfp : f (p.2 i) = 0 := dist_self (p.2 i)
      have hfq : f (q.2 i) = dist (q.2 i) (p.2 i) := rfl
      rw [hfp] at hdp; rw [hfq] at hdq
      intro heq
      rw [heq, abs_sub_comm 0 (D₁ n (q.2 i)), sub_zero] at hdp
      have htri := abs_sub_le (dist (q.2 i) (p.2 i)) (D₁ n (q.2 i)) 0
      rw [sub_zero, abs_of_pos hpos, sub_zero] at htri
      linarith
  -- For every `y ∈ Y₀` and every `ψ : C(E, ℝ)`, `cesaro H (fun h => ψ (A^[h] (e₀ y)))` converges
  have hY₀_conv : ∀ y ∈ Y₀, ∀ ψ : C(E, ℝ),
      ∃ l : ℝ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
        atTop (𝓝 l) := by
    intro y hy ψ
    have hmon_y : ∀ L : List (ℕ ⊕ Fin K × ℕ),
        ∃ l : ℝ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => mon L (O.point h, fun i => intIter Sm (b i * h) y)))
          atTop (𝓝 l) := by
      by_contra hnot; exact hy (hNsub hnot)
    have hA_conv : ∀ g ∈ A_alg,
        ∃ l : ℝ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => g (O.point h, fun i => intIter Sm (b i * h) y)))
          atTop (𝓝 l) := by
      intro g hg
      change g ∈ Submodule.span ℝ (Set.range mon) at hg
      induction hg using Submodule.span_induction with
      | mem u hu => rcases hu with ⟨L, rfl⟩; exact hmon_y L
      | zero => exact ⟨0, tendsto_const_nhds.congr fun H => by simp [cesaro]⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨l₁, hl₁⟩; rcases ih₂ with ⟨l₂, hl₂⟩
        exact ⟨l₁ + l₂, (hl₁.add hl₂).congr fun H => (cesaro_add' _ _ H).symm⟩
      | smul c u _ ih =>
        rcases ih with ⟨l, hl⟩
        exact ⟨c * l, (hl.const_mul c).congr fun H => (cesaro_const_mul_real c _ H).symm⟩
    -- Cauchy sequence argument by uniform density of `A_alg`
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hψ_cl : ψ ∈ closure (A_alg : Set C(E, ℝ)) := by
      have : ψ ∈ A_alg.topologicalClosure := by rw [hA_dense]; trivial
      exact this
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hψ_cl (ε / 3) (by positivity)
    obtain ⟨l, hl⟩ := hA_conv g hgA
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hl.cauchySeq) (ε / 3) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hdiff : ∀ N : ℕ, |cesaro N (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)) -
        cesaro N (fun h : ℕ => g (O.point h, fun i => intIter Sm (b i * h) y))| ≤ ε / 3 := fun N => by
      unfold cesaro
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
      by_cases hN : N = 0
      · simp [hN]; linarith
      · calc (N : ℝ)⁻¹ * |∑ h ∈ Finset.range N, (ψ _ - g _)|
            ≤ (N : ℝ)⁻¹ * ∑ h ∈ Finset.range N, |ψ (O.point h, fun i => intIter Sm (b i * h) y) -
                g (O.point h, fun i => intIter Sm (b i * h) y)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _h ∈ Finset.range N, (ε / 3) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
              rw [← Real.dist_eq]
              exact (ContinuousMap.dist_apply_le_dist _).trans hdist.le
          _ = ε / 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
    rw [Real.dist_eq]
    have htri := abs_sub_le
      (cesaro m (fun h => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
      (cesaro m (fun h => g (O.point h, fun i => intIter Sm (b i * h) y)))
      (cesaro n (fun h => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
    have htri2 := abs_sub_le
      (cesaro m (fun h => g (O.point h, fun i => intIter Sm (b i * h) y)))
      (cesaro n (fun h => g (O.point h, fun i => intIter Sm (b i * h) y)))
      (cesaro n (fun h => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
    have hmn := hN₀ m hm n hn
    rw [Real.dist_eq] at hmn
    have hd_n := hdiff n
    rw [abs_sub_comm] at hd_n
    linarith [hdiff m]
  -- Construct `ρ : Y → Measure E` as weak limit of empirical measures on `Y₀`
  let νN : Y → ℕ → ProbabilityMeasure E := fun y N =>
    ⟨(((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ h ∈ Finset.range (N + 1), Measure.dirac ((A^[h]) (e₀ y)),
      ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        have hsum : (∑ h ∈ Finset.range (N + 1), Measure.dirac ((A^[h]) (e₀ y))) Set.univ = ((N + 1 : ℕ) : ℝ≥0∞) := by
          clear * -
          induction (N + 1) with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, Measure.add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ]; simp
        rw [hsum]; exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩⟩
  have hint_νN : ∀ (y : Y) (N : ℕ) (ψ : C(E, ℝ)),
      ∫ e, ψ e ∂(νN y N : Measure E) =
        cesaro (N + 1) (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)) := by
    intro y N ψ
    have hsum_int : ∀ m : ℕ,
        ∫ e, ψ e ∂(∑ h ∈ Finset.range m, Measure.dirac ((A^[h]) (e₀ y))) =
          ∑ h ∈ Finset.range m, ψ ((A^[h]) (e₀ y)) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : Integrable ψ (∑ h ∈ Finset.range m, Measure.dirac ((A^[h]) (e₀ y))) := by
          clear ih; induction m with
          | zero => simp [integrable_zero_measure]
          | succ m ih' => rw [Finset.sum_range_succ]; exact ih'.add_measure (integrable_dirac enorm_lt_top)
        rw [integral_add_measure h1 (integrable_dirac enorm_lt_top), ih, integral_dirac]
    change ∫ e, ψ e ∂((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ h ∈ Finset.range (N + 1), Measure.dirac ((A^[h]) (e₀ y))) = _
    rw [integral_smul_measure, hsum_int (N + 1)]
    unfold cesaro
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => by rw [hA_iter h y]
  have hρ_ex : ∀ y : Y, ∃ ρy : ProbabilityMeasure E,
      y ∈ Y₀ → ∀ ψ : C(E, ℝ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
          atTop (𝓝 (∫ e, ψ e ∂(ρy : Measure E))) := by
    intro y
    by_cases hy : y ∈ Y₀
    · obtain ⟨ρy, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun N => Set.mem_univ (νN y N))
      refine ⟨ρy, fun _ ψ => ?_⟩
      obtain ⟨l, hl⟩ := hY₀_conv y hy ψ
      have hsub := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tend)
        (BoundedContinuousFunction.mkOfCompact ψ)
      have hsub' : Tendsto (fun k => cesaro (φ k + 1)
          (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y))) atTop
          (𝓝 (∫ e, ψ e ∂(ρy : Measure E))) :=
        hsub.congr fun k => hint_νN y (φ k) ψ
      have hcomp := hl.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      have heq : l = ∫ e, ψ e ∂(ρy : Measure E) := tendsto_nhds_unique hcomp hsub'
      rwa [← heq]
    · exact ⟨⟨Measure.dirac (e₀ y), inferInstance⟩, fun h => absurd h hy⟩
  choose ρraw hρraw_gen using hρ_ex
  classical
  let ρ : Y → Measure E := fun y => if y ∈ Y₀ then (ρraw y : Measure E) else Measure.dirac (e₀ y)
  have hρ_prob : ∀ y, IsProbabilityMeasure (ρ y) := fun y => by
    dsimp only [ρ]; split_ifs
    · exact (ρraw y).prop
    · infer_instance
  have hρ_gen : ∀ y ∈ Y₀, ∀ ψ : C(E, ℝ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y)))
        atTop (𝓝 (∫ e, ψ e ∂(ρ y))) := fun y hy ψ => by
    dsimp only [ρ]; rw [if_pos hy]; exact hρraw_gen y hy ψ
  have hρ_meas : Measurable ρ := by
    refine cl_measurable_of_integral_cont ρ hρ_prob fun ψ => ?_
    have hpt : ∀ y : Y, Tendsto (fun H : ℕ =>
        Y₀.indicator (fun u => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) u))) y +
        Y₀ᶜ.indicator (fun u => ψ (e₀ u)) y) atTop
        (𝓝 (∫ e, ψ e ∂(ρ y))) := by
      intro y
      by_cases hy : y ∈ Y₀
      · have hnot : y ∉ Y₀ᶜ := by simpa using hy
        refine (hρ_gen y hy ψ).congr fun H => ?_
        rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hnot, add_zero]
      · have hmem : y ∈ Y₀ᶜ := hy
        have hint_dir : ∫ e, ψ e ∂(ρ y) = ψ (e₀ y) := by
          dsimp only [ρ]; rw [if_neg hy, integral_dirac]
        rw [hint_dir]
        refine tendsto_const_nhds.congr fun H => ?_
        rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hmem, zero_add]
    have hterm_m : ∀ H : ℕ, Measurable (fun u =>
        Y₀.indicator (fun u => cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) u))) u +
        Y₀ᶜ.indicator (fun u => ψ (e₀ u)) u) := fun H => by
      refine Measurable.add ?_ ?_
      · refine (measurable_const.mul (Finset.measurable_sum _ fun h _ => ?_)).indicator hY₀m
        exact ψ.continuous.measurable.comp (measurable_const.prodMk
          (Measurable.of_eval fun i => measurable_intIter Sm _))
      · exact (ψ.continuous.measurable.comp (measurable_const.prodMk
          (Measurable.of_eval fun _ => measurable_id))).indicator hY₀m.compl
    exact measurable_of_tendsto_metrizable hterm_m (tendsto_pi_nhds.mpr hpt)
  let κ : Kernel Y E := ⟨ρ, hρ_meas⟩
  have hκM : IsMarkovKernel κ := ⟨hρ_prob⟩
  haveI : IsMarkovKernel κ := hκM
  haveI : OpensMeasurableSpace (Y × E) := BorelSpace.opensMeasurable
  have haeY₀ : ∀ᵐ y ∂ν, y ∈ Y₀ := by
    rw [ae_iff, show {y | ¬ y ∈ Y₀} = Y₀ᶜ from rfl, measure_compl hY₀m (measure_ne_top ν _),
      hY₀1, measure_univ, tsub_self]
  -- Prove `ΦD`-invariance of `ν ⊗ₘ κ`
  have hΦD_mp : MeasurePreserving ΦD (ν ⊗ₘ κ) (ν ⊗ₘ κ) := by
    refine ⟨ΦD.measurable, ?_⟩
    haveI : IsProbabilityMeasure ((ν ⊗ₘ κ).map ΦD) := isProb_map ΦD.measurable
    refine cl_measure_eq_of_integral_prod_cont ((ν ⊗ₘ κ).map ΦD) (ν ⊗ₘ κ) fun f ψ => ?_
    have hint_fψ : Integrable (fun p : Y × E => f p.1 * ψ p.2) (ν ⊗ₘ κ) :=
      ((f.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmap_int : ∫ p, f p.1 * ψ p.2 ∂((ν ⊗ₘ κ).map ΦD) = ∫ p, f (S p.1) * ψ (p.2.1, fun i => S (p.2.2 i)) ∂(ν ⊗ₘ κ) :=
      integral_map ΦD.measurable.aemeasurable
        ((f.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).aestronglyMeasurable
    rw [hmap_int]
    let ψS : C(E, ℝ) := ⟨fun e => ψ (e.1, fun i => S (e.2 i)),
      ψ.continuous.comp (continuous_fst.prodMk (continuous_pi fun i => S.continuous.comp ((continuous_apply i).comp continuous_snd)))⟩
    have hint_fψS : Integrable (fun p : Y × E => f (S p.1) * ψS p.2) (ν ⊗ₘ κ) :=
      ((f.continuous.comp (S.continuous.comp continuous_fst)).mul (ψS.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ p, f (S p.1) * ψS p.2 ∂(ν ⊗ₘ κ) = _
    rw [Measure.integral_compProd hint_fψS, Measure.integral_compProd hint_fψ]
    simp_rw [integral_const_mul]
    have hκ_S : ∀ᵐ y ∂ν, ∫ e, ψS e ∂(κ y) = ∫ e, ψ e ∂(κ (S y)) := by
      have haeSY₀ : ∀ᵐ y ∂ν, S y ∈ Y₀ := hS.quasiMeasurePreserving.ae haeY₀
      filter_upwards [haeY₀, haeSY₀] with y hy hSy
      have ht1 := hρ_gen y hy ψS
      have ht2 := hρ_gen (S y) hSy ψ
      have heq_seq : ∀ H : ℕ,
          cesaro H (fun h : ℕ => ψS (O.point h, fun i => intIter Sm (b i * h) y)) =
          cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) (S y))) := fun H => by
        unfold cesaro; congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [ψS, ContinuousMap.coe_mk]
        congr 2; funext i
        change Sm (intIter Sm (b i * h) y) = intIter Sm (b i * h) (Sm y)
        change (Sm.toEquiv * Sm.toEquiv ^ (b i * (h : ℤ))) y = (Sm.toEquiv ^ (b i * (h : ℤ)) * Sm.toEquiv) y
        rw [← zpow_one_add, ← zpow_add_one, add_comm]
      exact tendsto_nhds_unique (ht1.congr heq_seq) ht2
    calc ∫ y, f (S y) * ∫ e, ψS e ∂(κ y) ∂ν
        = ∫ y, f (S y) * ∫ e, ψ e ∂(κ (S y)) ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [hκ_S] with y hy; rw [hy]
      _ = ∫ y, f y * ∫ e, ψ e ∂(κ y) ∂ν :=
            hSm_mp.integral_comp' (g := fun y => f y * ∫ e, ψ e ∂(κ y))
  -- Prove `ΦV`-invariance of `ν ⊗ₘ κ`
  have hΦV_mp : MeasurePreserving ΦV (ν ⊗ₘ κ) (ν ⊗ₘ κ) := by
    refine ⟨ΦV.measurable, ?_⟩
    haveI : IsProbabilityMeasure ((ν ⊗ₘ κ).map ΦV) := isProb_map ΦV.measurable
    refine cl_measure_eq_of_integral_prod_cont ((ν ⊗ₘ κ).map ΦV) (ν ⊗ₘ κ) fun f ψ => ?_
    have hint_fψ : Integrable (fun p : Y × E => f p.1 * ψ p.2) (ν ⊗ₘ κ) :=
      ((f.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmap_int : ∫ p, f p.1 * ψ p.2 ∂((ν ⊗ₘ κ).map ΦV) = ∫ p, f p.1 * ψ (A p.2) ∂(ν ⊗ₘ κ) :=
      integral_map ΦV.measurable.aemeasurable
        ((f.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).aestronglyMeasurable
    rw [hmap_int]
    let ψA : C(E, ℝ) := ⟨fun e => ψ (A e), ψ.continuous.comp A.continuous⟩
    have hint_fψA : Integrable (fun p : Y × E => f p.1 * ψA p.2) (ν ⊗ₘ κ) :=
      ((f.continuous.comp continuous_fst).mul (ψA.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ p, f p.1 * ψA p.2 ∂(ν ⊗ₘ κ) = _
    rw [Measure.integral_compProd hint_fψA, Measure.integral_compProd hint_fψ]
    simp_rw [integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [haeY₀] with y hy
    congr 1
    have ht1 := hρ_gen y hy ψA
    have ht2 := hρ_gen y hy ψ
    have hbd_ψ : ∃ M : ℝ, 0 ≤ M ∧ ∀ e : E, |ψ e| ≤ M :=
      ⟨‖BoundedContinuousFunction.mkOfCompact ψ‖, norm_nonneg _, fun e =>
        (BoundedContinuousFunction.mkOfCompact ψ).norm_coe_le_norm e⟩
    rcases hbd_ψ with ⟨M, hM0, hM⟩
    have hdiff0 : Tendsto (fun H : ℕ =>
        cesaro H (fun h : ℕ => ψA (O.point h, fun i => intIter Sm (b i * h) y)) -
        cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y))) atTop (𝓝 0) := by
      have hsub_le : ∀ H : ℕ, 1 ≤ H →
          |cesaro H (fun h : ℕ => ψA (O.point h, fun i => intIter Sm (b i * h) y)) -
            cesaro H (fun h : ℕ => ψ (O.point h, fun i => intIter Sm (b i * h) y))| ≤ 2 * M / (H : ℝ) := by
        intro H hH1
        let seq : ℕ → ℝ := fun h => ψ (O.point h, fun i => intIter Sm (b i * h) y)
        have hstep : ∀ h : ℕ, ψA (O.point h, fun i => intIter Sm (b i * h) y) = seq (h + 1) := fun h => by
          change ψ (A (O.point h, fun i => intIter Sm (b i * h) y)) = _
          rw [← hA_iter h y, ← Function.iterate_succ_apply' A h (e₀ y), hA_iter (h + 1) y]
        unfold cesaro
        simp_rw [hstep]
        change |(H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, seq (h + 1) - (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, seq h| ≤ _
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub seq H,
          abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg H)]
        calc (H : ℝ)⁻¹ * |seq H - seq 0| ≤ (H : ℝ)⁻¹ * (|seq H| + |seq 0|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
          _ ≤ (H : ℝ)⁻¹ * (M + M) := mul_le_mul_of_nonneg_left (add_le_add (hM _) (hM _)) (by positivity)
          _ = 2 * M / (H : ℝ) := by ring
      have h0 : Tendsto (fun H : ℕ => 2 * M / (H : ℝ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using hinv.const_mul (2 * M)
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with H hH1
      simpa only [Real.norm_eq_abs] using hsub_le H hH1
    have heq_sub := tendsto_nhds_unique (ht1.sub ht2) hdiff0
    exact sub_eq_zero.mp heq_sub
  exact ⟨Y₀, κ, hY₀m, hY₀1, hκM, hρ_gen, hΦD_mp, hΦV_mp⟩

private lemma cl_cesaro_mod_split {L : ℕ} (hL : 1 ≤ L) (u : ℕ → ℂ)
    (hmod : ∀ t : Fin L, Tendsto (fun M : ℕ => cesaro M (fun m : ℕ => u (L * m + t.val))) atTop (𝓝 0))
    (hubd : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) :
    Tendsto (fun N : ℕ => cesaro N u) atTop (𝓝 0) := by
  rcases hubd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hC 0)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsum : Tendsto (fun N : ℕ => (L : ℂ)⁻¹ * ∑ t : Fin L, cesaro (N / L) (fun m : ℕ => u (L * m + t.val)))
      atTop (𝓝 0) := by
    have h0 : (L : ℂ)⁻¹ * ∑ _t : Fin L, (0 : ℂ) = 0 := by simp
    rw [← h0]
    refine tendsto_const_nhds.mul (tendsto_finset_sum _ fun t _ => ?_)
    have hdiv : Tendsto (fun N : ℕ => N / L) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * L, fun N hN => (Nat.le_div_iff_mul_le hL).mpr hN⟩
    exact (hmod t).comp hdiv
  -- Compare `cesaro N u` with `(L : ℂ)⁻¹ * ∑ t, cesaro (N / L) (fun m => u (L * m + t))`
  have hdiff : Tendsto (fun N : ℕ =>
      cesaro N u - (L : ℂ)⁻¹ * ∑ t : Fin L, cesaro (N / L) (fun m : ℕ => u (L * m + t.val)))
      atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, L ≤ N →
        ‖cesaro N u - (L : ℂ)⁻¹ * ∑ t : Fin L, cesaro (N / L) (fun m : ℕ => u (L * m + t.val))‖ ≤
          2 * (L : ℝ) * C / (N : ℝ) := by
      intro N hNL
      set Q := N / L
      have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hNL)
      have hQL_le : Q * L ≤ N := Nat.div_mul_le_self N L
      have hN_lt : N < Q * L + L := by
        have h1 := Nat.div_add_mod N L
        have h2 := Nat.mod_lt N hL
        have h3 : Q * L = L * (N / L) := Nat.mul_comm Q L
        omega
      have hblock : ∑ t : Fin L, ∑ m ∈ Finset.range Q, u (L * m + t.val) =
          ∑ n ∈ Finset.range (Q * L), u n := by
        rw [Finset.sum_comm]
        have heq : ∑ m ∈ Finset.range Q, ∑ t : Fin L, u (L * m + t.val) =
            ∑ m ∈ Finset.range Q, ∑ r ∈ Finset.range L, u (m * L + r) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fin.sum_univ_eq_sum_range (fun r => u (L * m + r))]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_comm]
        rw [heq]
        clear heq
        induction Q with
        | zero => simp
        | succ q ih =>
          rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
      have hS2 : (L : ℂ)⁻¹ * ∑ t : Fin L, cesaro Q (fun m : ℕ => u (L * m + t.val)) =
          ((Q * L : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (Q * L), u n := by
        unfold cesaro
        rw [← Finset.mul_sum, hblock, ← mul_assoc]
        congr 1
        rw [Nat.cast_mul, mul_inv, mul_comm]
      rw [hS2]
      unfold cesaro
      have hsplit : ∑ n ∈ Finset.range N, u n =
          ∑ n ∈ Finset.range (Q * L), u n + ∑ n ∈ Finset.Ico (Q * L) N, u n :=
        (Finset.sum_range_add_sum_Ico u hQL_le).symm
      rw [hsplit, mul_add]
      have hrew : (N : ℂ)⁻¹ * ∑ n ∈ Finset.range (Q * L), u n +
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (Q * L) N, u n -
          ((Q * L : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (Q * L), u n =
          ((N : ℂ)⁻¹ - ((Q * L : ℕ) : ℂ)⁻¹) * ∑ n ∈ Finset.range (Q * L), u n +
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (Q * L) N, u n := by ring
      rw [hrew]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL hNL)
      have hQLpos : (0 : ℝ) < ((Q * L : ℕ) : ℝ) := by
        have : 1 ≤ Q * L := Nat.mul_pos hQ1 hL
        exact_mod_cast this
      have hterm1 : ‖((N : ℂ)⁻¹ - ((Q * L : ℕ) : ℂ)⁻¹) * ∑ n ∈ Finset.range (Q * L), u n‖ ≤
          (L : ℝ) * C / (N : ℝ) := by
        rw [norm_mul]
        have hdiff_inv : ‖(N : ℂ)⁻¹ - ((Q * L : ℕ) : ℂ)⁻¹‖ =
            ((N : ℝ) - ((Q * L : ℕ) : ℝ)) / ((N : ℝ) * ((Q * L : ℕ) : ℝ)) := by
          have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
          have hQLC : ((Q * L : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQLpos.ne'
          have h1 : (N : ℂ)⁻¹ - ((Q * L : ℕ) : ℂ)⁻¹ =
              ((((Q * L : ℕ) : ℝ) - (N : ℝ)) / ((N : ℝ) * ((Q * L : ℕ) : ℝ)) : ℝ) := by
            rw [inv_sub_inv hNC hQLC]; push_cast; ring
          rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (mul_pos hNpos hQLpos), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hQL_le))]
        rw [hdiff_inv]
        have hsum_le : ‖∑ n ∈ Finset.range (Q * L), u n‖ ≤ ((Q * L : ℕ) : ℝ) * C :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hC n).trans (by simp))
        have hgap : (N : ℝ) - ((Q * L : ℕ) : ℝ) ≤ (L : ℝ) := by
          have : N ≤ Q * L + L := hN_lt.le
          have hcast : (N : ℝ) ≤ ((Q * L : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast this
          linarith
        calc ((N : ℝ) - ((Q * L : ℕ) : ℝ)) / ((N : ℝ) * ((Q * L : ℕ) : ℝ)) *
              ‖∑ n ∈ Finset.range (Q * L), u n‖
            ≤ ((L : ℝ) / ((N : ℝ) * ((Q * L : ℕ) : ℝ))) * (((Q * L : ℕ) : ℝ) * C) :=
              mul_le_mul (div_le_div_of_nonneg_right hgap (mul_pos hNpos hQLpos).le)
                hsum_le (norm_nonneg _) (by positivity)
          _ = (L : ℝ) * C / (N : ℝ) := by field_simp [hNpos.ne', hQLpos.ne']
      have hterm2 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (Q * L) N, u n‖ ≤ (L : ℝ) * C / (N : ℝ) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ n ∈ Finset.Ico (Q * L) N, u n‖ ≤ (L : ℝ) * C := by
          calc _ ≤ ∑ n ∈ Finset.Ico (Q * L) N, ‖u n‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Ico (Q * L) N, C := Finset.sum_le_sum fun n _ => hC n
            _ = ((N - Q * L : ℕ) : ℝ) * C := by simp [Nat.card_Ico]
            _ ≤ (L : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast (show N - Q * L ≤ L by omega)) hC0
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ico (Q * L) N, u n‖
            ≤ (N : ℝ)⁻¹ * ((L : ℝ) * C) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (L : ℝ) * C / (N : ℝ) := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * C / (N : ℝ) + (L : ℝ) * C / (N : ℝ) := add_le_add hterm1 hterm2
        _ = 2 * (L : ℝ) * C / (N : ℝ) := by ring
    have h0 : Tendsto (fun N : ℕ => 2 * (L : ℝ) * C / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop |>.const_mul (2 * (L : ℝ) * C)
    exact squeeze_zero_norm' (by filter_upwards [Filter.eventually_ge_atTop L] with N hN; exact hbound N hN) h0
  have hadd := hdiff.add hsum
  rw [add_zero] at hadd
  exact hadd.congr fun N => by ring

set_option maxHeartbeats 1200000 in
private lemma ae_bfko_orth_compact (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1) (hFr : ∀ w, (F w).im = 0)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → C(Y, ℝ)) (hg1 : ∀ i y, |g i y| ≤ 1)
    (j : Fin K) (hj : ν[fun y => g j y | hostKraInfFactor ν S.toMeasurableEquiv] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, SatisfiesBFKO (fun n : ℤ =>
      F (O.point n) * ∏ i : Fin K, ((g i (intIter S.toMeasurableEquiv (b i * n) y) : ℝ) : ℂ)) := by
  let Sm : Y ≃ᵐ Y := S.toMeasurableEquiv
  have hSm : MeasurePreserving Sm ν ν := hS
  let E := O.Space × (Fin K → Y)
  let ΦD : (Y × E) ≃ᵐ (Y × E) :=
    Sm.prodCongr ((MeasurableEquiv.refl O.Space).prodCongr (MeasurableEquiv.piCongrRight fun _ => Sm))
  let ΦV : (Y × E) ≃ᵐ (Y × E) :=
    (MeasurableEquiv.refl Y).prodCongr
      (O.homeo.toMeasurableEquiv.prodCongr (MeasurableEquiv.piCongrRight fun i => intIterEquiv Sm (b i)))
  obtain ⟨Y₀, κ, hY₀m, hY₀1, hκM, hρ_gen, hΦD_mp, hΦV_mp⟩ :=
    cl_empirical_kernel hPub O hO Y ν S hS K hK b hb hb0
  haveI : IsMarkovKernel κ := hκM
  let lam : Measure (Y × E) := ν ⊗ₘ κ
  haveI : IsProbabilityMeasure lam := inferInstance
  -- Commuting-action change of direction: choose explicit `p` and `L`
  let B : ℕ := 1 + ∑ i : Fin K, (b i).natAbs
  let p : ℕ := 2 * B ^ 2 + 1
  have hp_pos : 1 ≤ p := by dsimp only [p]; omega
  have hb_lt_B : ∀ i : Fin K, (b i).natAbs < B := fun i => by
    have hle : (b i).natAbs ≤ ∑ r : Fin K, (b r).natAbs :=
      Finset.single_le_sum (f := fun r => (b r).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [B]; omega
  have hpb_pos : ∀ i : Fin K, 0 < (p : ℤ) + b i := fun i => by
    have hlt : (b i).natAbs < B := hb_lt_B i
    have h1 : -(B : ℤ) < b i := by
      have habs : |b i| = ((b i).natAbs : ℤ) := Int.abs_eq_natAbs (b i)
      have hle := neg_abs_le (b i)
      omega
    have h2 : B ≤ p := by dsimp only [p]; nlinarith
    omega
  let L : ℕ := p * ∏ i : Fin K, ((p : ℤ) + b i).toNat
  have hL_pos : 1 ≤ L := by
    refine Nat.mul_pos hp_pos ?_
    refine Finset.prod_pos fun i _ => ?_
    have := hpb_pos i; omega
  have hp_dvd_L : (p : ℤ) ∣ (L : ℤ) := by
    refine ⟨(∏ i : Fin K, ((p : ℤ) + b i).toNat : ℕ), ?_⟩
    dsimp only [L]; push_cast; rfl
  have hpb_dvd_L : ∀ i : Fin K, ((p : ℤ) + b i) ∣ (L : ℤ) := fun i => by
    have h1 : (((p : ℤ) + b i).toNat : ℤ) = (p : ℤ) + b i := Int.toNat_of_nonneg (hpb_pos i).le
    rw [← h1]
    have hdvd_nat : ((p : ℤ) + b i).toNat ∣ L :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) p
    exact Int.ofNat_dvd.mpr hdvd_nat
  -- Define `R := ΦD^p ∘ ΦV`
  let R : (Y × E) ≃ᵐ (Y × E) := ΦV.trans (intIterEquiv ΦD (p : ℤ))
  have hR_mp : MeasurePreserving R lam lam :=
    (measurePreserving_intIterEquiv ΦD hΦD_mp (p : ℤ)).comp hΦV_mp
  have hR_apply : ∀ q : Y × E,
      R q = (intIter Sm (p : ℤ) q.1, (O.homeo q.2.1, fun i => intIter Sm ((p : ℤ) + b i) (q.2.2 i))) := by
    intro ⟨y, w, ξ⟩
    have hpow_ΦD : ∀ (m : ℕ) (q : Y × E),
        (ΦD.toEquiv ^ (m : ℤ)) q = (intIter Sm (m : ℤ) q.1, (q.2.1, fun i => intIter Sm (m : ℤ) (q.2.2 i))) := by
      intro m
      induction m with
      | zero => intro q; simp [intIter]
      | succ m ih =>
        intro q
        rw [Nat.cast_succ, zpow_add_one, Equiv.Perm.mul_apply, ih]
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · change intIter Sm (m : ℤ) (Sm q.1) = intIter Sm ((m : ℤ) + 1) q.1
          change (Sm.toEquiv ^ (m : ℤ) * Sm.toEquiv) q.1 = (Sm.toEquiv ^ ((m : ℤ) + 1)) q.1
          rw [← zpow_add_one]
        · funext i
          change intIter Sm (m : ℤ) (Sm (q.2.2 i)) = intIter Sm ((m : ℤ) + 1) (q.2.2 i)
          change (Sm.toEquiv ^ (m : ℤ) * Sm.toEquiv) (q.2.2 i) = (Sm.toEquiv ^ ((m : ℤ) + 1)) (q.2.2 i)
          rw [← zpow_add_one]
    change (ΦD.toEquiv ^ (p : ℤ)) (ΦV (y, w, ξ)) = _
    rw [hpow_ΦD p]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change intIter Sm (p : ℤ) (intIter Sm (b i) (ξ i)) = intIter Sm ((p : ℤ) + b i) (ξ i)
    rw [← intIter_add]
  have hR_iter : ∀ (m : ℤ) (q : Y × E),
      intIter R m q =
        (intIter Sm ((p : ℤ) * m) q.1,
         ((O.homeo.toEquiv ^ m) q.2.1, fun i => intIter Sm (((p : ℤ) + b i) * m) (q.2.2 i))) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro q; simp [intIter]
    | succ k ih =>
      intro q
      have h1 : intIter R ((k : ℤ) + 1) q = R (intIter R (k : ℤ) q) := by
        change (R.toEquiv ^ ((k : ℤ) + 1)) q = R ((R.toEquiv ^ (k : ℤ)) q)
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]; rfl
      rw [h1, hR_apply, ih]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change intIter Sm (p : ℤ) (intIter Sm ((p : ℤ) * (k : ℤ)) q.1) = intIter Sm ((p : ℤ) * ((k : ℤ) + 1)) q.1
        rw [← intIter_add]; congr 1; ring
      · change (O.homeo.toEquiv * O.homeo.toEquiv ^ (k : ℤ)) q.2.1 = (O.homeo.toEquiv ^ ((k : ℤ) + 1)) q.2.1
        rw [← zpow_one_add, add_comm]
      · funext i
        change intIter Sm ((p : ℤ) + b i) (intIter Sm (((p : ℤ) + b i) * (k : ℤ)) (q.2.2 i)) =
          intIter Sm (((p : ℤ) + b i) * ((k : ℤ) + 1)) (q.2.2 i)
        rw [← intIter_add]; congr 1; ring
    | pred k ih =>
      intro q
      have h1 : R (intIter R (-(k : ℤ) - 1) q) = intIter R (-(k : ℤ)) q := by
        change R ((R.toEquiv ^ (-(k : ℤ) - 1)) q) = (R.toEquiv ^ (-(k : ℤ))) q
        change (R.toEquiv * R.toEquiv ^ (-(k : ℤ) - 1)) q = _
        rw [← zpow_one_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring]
      apply R.injective
      rw [h1, ih, hR_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change intIter Sm ((p : ℤ) * -(k : ℤ)) q.1 = intIter Sm (p : ℤ) (intIter Sm ((p : ℤ) * (-(k : ℤ) - 1)) q.1)
        rw [← intIter_add]; congr 1; ring
      · change (O.homeo.toEquiv ^ (-(k : ℤ))) q.2.1 = (O.homeo.toEquiv * O.homeo.toEquiv ^ (-(k : ℤ) - 1)) q.2.1
        rw [← zpow_one_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring]
      · funext i
        change intIter Sm (((p : ℤ) + b i) * -(k : ℤ)) (q.2.2 i) =
          intIter Sm ((p : ℤ) + b i) (intIter Sm (((p : ℤ) + b i) * (-(k : ℤ) - 1)) (q.2.2 i))
        rw [← intIter_add]; congr 1; ring
  -- Define the `2K + 1` distinct nonzero `R`-speeds `c : Fin (2 * K + 1) → ℤ`
  let c : Fin (2 * K + 1) → ℤ := fun idx =>
    if h0 : idx.val = 0 then (L : ℤ)
    else if h1 : idx.val ≤ K then ((L : ℤ) / (p : ℤ)) * b ⟨idx.val - 1, by omega⟩
    else ((L : ℤ) / ((p : ℤ) + b ⟨idx.val - 1 - K, by omega⟩)) * b ⟨idx.val - 1 - K, by omega⟩
  have hc_mul_p : ∀ i : Fin K, (p : ℤ) * c ⟨1 + i.val, by omega⟩ = (L : ℤ) * b i := fun i => by
    have hne : 1 + i.val ≠ 0 := by omega
    have hle : 1 + i.val ≤ K := by omega
    have hidx : (⟨(1 + i.val) - 1, by omega⟩ : Fin K) = i := by ext; simp
    simp only [c, dif_neg hne, dif_pos hle, hidx]
    rw [← mul_assoc, Int.mul_ediv_cancel' hp_dvd_L]
  have hc_mul_pb : ∀ i : Fin K, ((p : ℤ) + b i) * c ⟨1 + K + i.val, by omega⟩ = (L : ℤ) * b i := fun i => by
    have hne : 1 + K + i.val ≠ 0 := by omega
    have hgt : ¬ (1 + K + i.val ≤ K) := by omega
    have hidx : (⟨(1 + K + i.val) - 1 - K, by omega⟩ : Fin K) = i := by ext; simp; omega
    simp only [c, dif_neg hne, dif_neg hgt, hidx]
    rw [← mul_assoc, Int.mul_ediv_cancel' (hpb_dvd_L i)]
  have hc_ne0 : ∀ idx : Fin (2 * K + 1), c idx ≠ 0 := by
    intro idx
    by_cases h0 : idx.val = 0
    · simp only [c, dif_pos h0]; exact Int.natCast_ne_zero.mpr (by omega)
    · by_cases h1 : idx.val ≤ K
      · let i : Fin K := ⟨idx.val - 1, by omega⟩
        have hEq : idx = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
        rw [hEq]; intro hzero
        have hm := hc_mul_p i; rw [hzero, mul_zero] at hm
        have hLb : (L : ℤ) * b i ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (hb0 i)
        exact hLb hm.symm
      · let i : Fin K := ⟨idx.val - 1 - K, by omega⟩
        have hEq : idx = ⟨1 + K + i.val, by omega⟩ := by ext; dsimp [i]; omega
        rw [hEq]; intro hzero
        have hm := hc_mul_pb i; rw [hzero, mul_zero] at hm
        have hLb : (L : ℤ) * b i ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (hb0 i)
        exact hLb hm.symm
  have hc_inj : Function.Injective c := by
    have hcross : ∀ (i l : Fin K), c ⟨1 + i.val, by omega⟩ ≠ c ⟨1 + K + l.val, by omega⟩ := by
      intro i l heq
      have h1 := hc_mul_p i
      have h2 := hc_mul_pb l
      rw [← heq] at h2
      have h3 : (p : ℤ) * ((L : ℤ) * b l) = ((p : ℤ) + b l) * ((L : ℤ) * b i) := by
        rw [← h1, ← h2]; ring
      have hLne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have h4 : (p : ℤ) * b l = ((p : ℤ) + b l) * b i := by
        have : (L : ℤ) * ((p : ℤ) * b l) = (L : ℤ) * (((p : ℤ) + b l) * b i) := by linarith
        exact mul_left_cancel₀ hLne this
      have h5 : (b l - b i) * (p : ℤ) = b l * b i := by linarith
      by_cases hil : i = l
      · subst hil; rw [sub_self, zero_mul] at h5
        exact mul_ne_zero (hb0 i) (hb0 i) h5.symm
      · have hne : b l - b i ≠ 0 := sub_ne_zero.mpr fun he => hil (hb he).symm
        have habs1 : (1 : ℤ) ≤ |b l - b i| := Int.one_le_abs hne
        have hmul_abs : (p : ℤ) ≤ |b l * b i| := by
          calc (p : ℤ) = 1 * |(p : ℤ)| := by simp
            _ ≤ |b l - b i| * |(p : ℤ)| := mul_le_mul_of_nonneg_right habs1 (abs_nonneg _)
            _ = |(b l - b i) * (p : ℤ)| := (abs_mul _ _).symm
            _ = |b l * b i| := by rw [h5]
        have hbi : |b i| < (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_lt_B i
        have hbl : |b l| < (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_lt_B l
        have hprod : |b l * b i| < (B : ℤ) * (B : ℤ) := by
          rw [abs_mul]; nlinarith [abs_nonneg (b i), abs_nonneg (b l)]
        have hp_gt : (B : ℤ) * (B : ℤ) < (p : ℤ) := by dsimp only [p]; push_cast; nlinarith
        linarith
    have h0_1 : ∀ i : Fin K, c ⟨0, by omega⟩ ≠ c ⟨1 + i.val, by omega⟩ := by
      intro i heq
      have h1 := hc_mul_p i
      rw [← heq] at h1
      have hc0 : c ⟨0, by omega⟩ = (L : ℤ) := by simp [c]
      rw [hc0] at h1
      have hp_eq : (p : ℤ) = b i := by
        have hLne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        have : (L : ℤ) * (p : ℤ) = (L : ℤ) * b i := by linarith
        exact mul_left_cancel₀ hLne this
      have hbi : |b i| < (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_lt_B i
      have : (B : ℤ) < (p : ℤ) := by dsimp only [p]; push_cast; nlinarith
      linarith [le_abs_self (b i)]
    have h0_2 : ∀ i : Fin K, c ⟨0, by omega⟩ ≠ c ⟨1 + K + i.val, by omega⟩ := by
      intro i heq
      have h1 := hc_mul_pb i
      rw [← heq] at h1
      have hc0 : c ⟨0, by omega⟩ = (L : ℤ) := by simp [c]
      rw [hc0] at h1
      have hLne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have : (L : ℤ) * ((p : ℤ) + b i) = (L : ℤ) * b i := by linarith
      have : (p : ℤ) + b i = b i := mul_left_cancel₀ hLne this
      omega
    intro idx₁ idx₂ heq
    have hcases : ∀ idx : Fin (2 * K + 1),
        idx = ⟨0, by omega⟩ ∨ (∃ i : Fin K, idx = ⟨1 + i.val, by omega⟩) ∨
        (∃ i : Fin K, idx = ⟨1 + K + i.val, by omega⟩) := fun idx => by
      by_cases h0 : idx.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : idx.val ≤ K
        · exact Or.inr (Or.inl ⟨⟨idx.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨idx.val - 1 - K, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    rcases hcases idx₁ with h1 | ⟨i₁, h1⟩ | ⟨i₁, h1⟩ <;>
    rcases hcases idx₂ with h2 | ⟨i₂, h2⟩ | ⟨i₂, h2⟩
    · rw [h1, h2]
    · rw [h1, h2] at heq; exact absurd heq (h0_1 i₂)
    · rw [h1, h2] at heq; exact absurd heq (h0_2 i₂)
    · rw [h1, h2] at heq; exact absurd heq.symm (h0_1 i₁)
    · rw [h1, h2] at heq ⊢
      have hm1 := hc_mul_p i₁; have hm2 := hc_mul_p i₂; rw [heq] at hm1
      have hLne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have : i₁ = i₂ := hb (mul_left_cancel₀ hLne (hm1.symm.trans hm2))
      subst this; rfl
    · rw [h1, h2] at heq; exact absurd heq (hcross i₁ i₂)
    · rw [h1, h2] at heq; exact absurd heq.symm (h0_2 i₁)
    · rw [h1, h2] at heq; exact absurd heq.symm (hcross i₂ i₁)
    · rw [h1, h2] at heq ⊢
      have hm1 := hc_mul_pb i₁; have hm2 := hc_mul_pb i₂; rw [heq] at hm1
      have h3 : ((p : ℤ) + b i₁) * ((L : ℤ) * b i₂) = ((p : ℤ) + b i₂) * ((L : ℤ) * b i₁) := by
        rw [← hm1, ← hm2]; ring
      have hLne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have h4 : ((p : ℤ) + b i₁) * b i₂ = ((p : ℤ) + b i₂) * b i₁ := by
        have : (L : ℤ) * (((p : ℤ) + b i₁) * b i₂) = (L : ℤ) * (((p : ℤ) + b i₂) * b i₁) := by linarith
        exact mul_left_cancel₀ hLne this
      have h5 : (p : ℤ) * (b i₂ - b i₁) = 0 := by linarith
      have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have : i₁ = i₂ := hb (sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hp_ne)).symm
      subst this; rfl
  -- Orthogonality of `q ↦ g j (S^{b j * t} q.1)` to `Z_{2K+1}(lam, R)`
  have hgj_orth_R : ∀ t : Fin L,
      lam[fun q : Y × E => ((g j (intIter Sm (b j * t.val) q.1) : ℝ) : ℂ) |
        hostKraFactor lam R (2 * K + 1)] =ᵐ[lam] 0 := by
    intro t
    have hj_C : ν[fun y => ((g j y : ℝ) : ℂ) | hostKraInfFactor ν Sm] =ᵐ[ν] 0 := by
      have hg_int : Integrable (fun y => g j y) ν :=
        (g j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcomm := Complex.ofRealCLM.comp_condExp_comm (m := hostKraInfFactor ν Sm) hg_int
      filter_upwards [hcomm, hj] with y hy1 hy2
      change (ν[⇑Complex.ofRealCLM ∘ fun y => g j y | hostKraInfFactor ν Sm]) y = 0
      rw [← hy1]; dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]; rw [hy2]; simp
    have hj_level : ν[fun y => ((g j y : ℝ) : ℂ) | hostKraFactor ν Sm (2 * K + 2)] =ᵐ[ν] 0 := by
      have hle_inf : hostKraFactor ν Sm (2 * K + 2) ≤ hostKraInfFactor ν Sm :=
        le_iSup (hostKraFactor ν Sm) (2 * K + 2)
      have htower := condExp_condExp_of_le hle_inf (hostKraInfFactor_le ν Sm)
        (f := fun y => ((g j y : ℝ) : ℂ)) (μ := ν)
      have h0 := condExp_congr_ae (m := hostKraFactor ν Sm (2 * K + 2)) hj_C
      filter_upwards [htower, h0] with y hy1 hy2
      rw [← hy1, hy2, condExp_zero]
    have hgj_mem : MemLp (fun y => ((g j y : ℝ) : ℂ)) ⊤ ν :=
      memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (g j).continuous.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 j y)
    have hu_S : uniformityPower ν (intIter Sm) (2 * K + 3) (fun y => ((g j y : ℝ) : ℂ)) = 0 :=
      (hPub.hk05_display42 Y ν Sm hSm (2 * K + 2) _ hgj_mem).mpr hj_level
    have hu_Sp : uniformityPower ν (intIter (intIterEquiv Sm (p : ℤ))) (2 * K + 2)
        (fun y => ((g j y : ℝ) : ℂ)) = 0 :=
      hPub.cfh11_power_vanish Y ν Sm hSm (2 * K + 2) (by omega) (p : ℤ)
        (Int.natCast_ne_zero.mpr (by omega)) _ hgj_mem hu_S
    have hu_Sp_shift : uniformityPower ν (intIter (intIterEquiv Sm (p : ℤ))) (2 * K + 2)
        (fun y => ((g j (intIter Sm (b j * t.val) y) : ℝ) : ℂ)) = 0 := by
      have heq := cl_uniformityPower_factor_eq hPub Y Y ν ν
        (intIterEquiv Sm (p : ℤ)) (intIterEquiv Sm (p : ℤ))
        (measurePreserving_intIterEquiv Sm hSm (p : ℤ))
        (measurePreserving_intIterEquiv Sm hSm (p : ℤ))
        (intIter Sm (b j * t.val)) (measurePreserving_intIter Sm hSm _)
        (fun y => by
          change intIter Sm (b j * t.val) (intIter Sm (p : ℤ) y) = intIter Sm (p : ℤ) (intIter Sm (b j * t.val) y)
          rw [← intIter_add, ← intIter_add, add_comm])
        (2 * K + 2) (by omega) (fun y => ((g j y : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (g j).continuous.measurable)
        (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 j y)
      exact heq.trans hu_Sp
    have hfst_mp : MeasurePreserving (Prod.fst : Y × E → Y) lam ν := by
      refine ⟨measurable_fst, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_fst hs,
        show (Prod.fst : Y × E → Y) ⁻¹' s = s ×ˢ Set.univ by ext q; simp,
        Measure.compProd_apply_prod hs MeasurableSet.univ]
      simp [measure_univ]
    have hu_R : uniformityPower lam (intIter R) (2 * K + 2)
        (fun q : Y × E => ((g j (intIter Sm (b j * t.val) q.1) : ℝ) : ℂ)) = 0 := by
      have heq := cl_uniformityPower_factor_eq hPub (Y × E) Y lam ν R (intIterEquiv Sm (p : ℤ))
        hR_mp (measurePreserving_intIterEquiv Sm hSm (p : ℤ))
        Prod.fst hfst_mp (fun q => by rw [hR_apply q]; rfl)
        (2 * K + 2) (by omega)
        (fun y => ((g j (intIter Sm (b j * t.val) y) : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp ((g j).continuous.measurable.comp (measurable_intIter Sm _)))
        (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 j _)
      exact heq.trans hu_Sp_shift
    exact (hPub.hk05_display42 (Y × E) lam R hR_mp (2 * K + 1) _
      (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
        ((g j).continuous.measurable.comp ((measurable_intIter Sm _).comp measurable_fst))).aestronglyMeasurable 1
        (Eventually.of_forall fun q => by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 j _))).mp hu_R
  -- Apply `thm_5_1_transfer` on `(Y × E, lam, R)` for each residue class `t : Fin L`
  have hmod_zero : ∀ t : Fin L, ∀ᵐ q ∂lam,
      Tendsto (fun M : ℕ => cesaro M (fun m : ℕ =>
        F (O.point ((L : ℤ) * m + t.val)) * F ((O.homeo.toEquiv ^ ((L : ℤ) * m + t.val)) q.2.1) *
        ∏ i : Fin K, (((g i (intIter Sm (b i * ((L : ℤ) * m + t.val)) q.1) : ℝ) : ℂ) *
          ((g i (intIter Sm (b i * ((L : ℤ) * m + t.val)) (q.2.2 i)) : ℝ) : ℂ))))
        atTop (𝓝 0) := by
    intro t
    let Gt : Fin (2 * K + 1) → (Y × E) → ℂ := fun idx q =>
      if h0 : idx.val = 0 then F ((O.homeo.toEquiv ^ (t.val : ℤ)) q.2.1)
      else if h1 : idx.val ≤ K then
        ((g ⟨idx.val - 1, by omega⟩ (intIter Sm (b ⟨idx.val - 1, by omega⟩ * t.val) q.1) : ℝ) : ℂ)
      else
        ((g ⟨idx.val - 1 - K, by omega⟩ (intIter Sm (b ⟨idx.val - 1 - K, by omega⟩ * t.val)
          (q.2.2 ⟨idx.val - 1 - K, by omega⟩)) : ℝ) : ℂ)
    have hGt_mem : ∀ idx, MemLp (Gt idx) ⊤ lam := fun idx => by
      by_cases h0 : idx.val = 0
      · have heq : Gt idx = fun q => F ((O.homeo.toEquiv ^ (t.val : ℤ)) q.2.1) := by
          funext q; simp only [Gt, dif_pos h0]
        rw [heq]
        exact memLp_top_of_bound (F.continuous.measurable.comp
          ((homeoZPow O.homeo (t.val : ℤ)).continuous.measurable.comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
          1 (Eventually.of_forall fun q => hF1 _)
      · by_cases h1 : idx.val ≤ K
        · have heq : Gt idx = fun q =>
              ((g ⟨idx.val - 1, by omega⟩ (intIter Sm (b ⟨idx.val - 1, by omega⟩ * t.val) q.1) : ℝ) : ℂ) := by
            funext q; simp only [Gt, dif_neg h0, dif_pos h1]
          rw [heq]
          exact memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
            ((g _).continuous.measurable.comp ((measurable_intIter Sm _).comp measurable_fst))).aestronglyMeasurable
            1 (Eventually.of_forall fun q => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 _ _)
        · have heq : Gt idx = fun q =>
              ((g ⟨idx.val - 1 - K, by omega⟩ (intIter Sm (b ⟨idx.val - 1 - K, by omega⟩ * t.val)
                (q.2.2 ⟨idx.val - 1 - K, by omega⟩)) : ℝ) : ℂ) := by
            funext q; simp only [Gt, dif_neg h0, dif_neg h1]
          rw [heq]
          exact memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
            ((g _).continuous.measurable.comp ((measurable_intIter Sm _).comp
              ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
            1 (Eventually.of_forall fun q => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 _ _)
    let jidx : Fin (2 * K + 1) := ⟨1 + j.val, by omega⟩
    have hGt_j : Gt jidx = fun q : Y × E => ((g j (intIter Sm (b j * t.val) q.1) : ℝ) : ℂ) := by
      funext q
      have hne : 1 + j.val ≠ 0 := by omega
      have hle : 1 + j.val ≤ K := by omega
      have hfin : (⟨(1 + j.val) - 1, by omega⟩ : Fin K) = j := by ext; simp
      simp only [Gt, jidx, dif_neg hne, dif_pos hle, hfin]
    have htr := (thm_5_1_transfer hPub (O.prog L (t.val : ℤ))
      (admissibleOrbit_prog O hO L hL_pos (t.val : ℤ)) F (Y × E) lam R hR_mp
      (2 * K + 1) (by omega) c hc_inj hc_ne0 Gt hGt_mem).2 ⟨jidx, by rw [hGt_j]; exact hgj_orth_R t⟩
    filter_upwards [htr] with q hq
    refine hq.congr fun M => ?_
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [OrbitSpace.prog_point O L (t.val : ℤ) (m : ℤ)]
    -- Factor `∏ idx : Fin (2 * K + 1), Gt idx (intIter R (c idx * m) q)` into `0`, `1..K`, `1+K..2K`
    have hprod_split : ∏ idx : Fin (2 * K + 1), Gt idx (intIter R (c idx * m) q) =
        F ((O.homeo.toEquiv ^ ((L : ℤ) * m + t.val)) q.2.1) *
        ∏ i : Fin K, (((g i (intIter Sm (b i * ((L : ℤ) * m + t.val)) q.1) : ℝ) : ℂ) *
          ((g i (intIter Sm (b i * ((L : ℤ) * m + t.val)) (q.2.2 i)) : ℝ) : ℂ)) := by
      let e3 : (Unit ⊕ (Fin K ⊕ Fin K)) ≃ Fin (2 * K + 1) :=
        { toFun := fun s => match s with
            | Sum.inl () => ⟨0, by omega⟩
            | Sum.inr (Sum.inl i) => ⟨1 + i.val, by omega⟩
            | Sum.inr (Sum.inr i) => ⟨1 + K + i.val, by omega⟩
          invFun := fun idx =>
            if h0 : idx.val = 0 then Sum.inl ()
            else if h1 : idx.val ≤ K then Sum.inr (Sum.inl ⟨idx.val - 1, by omega⟩)
            else Sum.inr (Sum.inr ⟨idx.val - 1 - K, by omega⟩)
          left_inv := fun s => by
            rcases s with ⟨⟩ | (i | i)
            · simp
            · have hne : 1 + i.val ≠ 0 := by omega
              have hle : 1 + i.val ≤ K := by omega
              simp [hne, hle]
            · have hne : 1 + K + i.val ≠ 0 := by omega
              have hgt : ¬ (1 + K + i.val ≤ K) := by omega
              simp [hne, hgt]; ext; dsimp; omega
          right_inv := fun idx => by
            by_cases h0 : idx.val = 0
            · simp [h0]; exact Fin.ext h0.symm
            · by_cases h1 : idx.val ≤ K
              · simp [h0, h1]; exact Fin.ext (by dsimp; omega)
              · simp [h0, h1]; exact Fin.ext (by dsimp; omega) }
      rw [← Fintype.prod_equiv e3 _ (fun idx => Gt idx (intIter R (c idx * m) q)) (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type, Finset.prod_mul_distrib]
      congr 1
      · simp only [e3, Equiv.coe_fn_mk, Gt, c, ↓reduceDIte, hR_iter]
        congr 1
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hne : 1 + i.val ≠ 0 := by omega
          have hle : 1 + i.val ≤ K := by omega
          have hfin : (⟨(1 + i.val) - 1, by omega⟩ : Fin K) = i := by ext; simp
          simp only [e3, Equiv.coe_fn_mk, Gt, dif_neg hne, dif_pos hle, hfin, hR_iter]
          rw [← intIter_add]
          have hexp : b i * (t.val : ℤ) + (p : ℤ) * (c ⟨1 + i.val, by omega⟩ * (m : ℤ)) =
              b i * ((L : ℤ) * (m : ℤ) + (t.val : ℤ)) := by
            have := hc_mul_p i
            calc b i * (t.val : ℤ) + (p : ℤ) * (c ⟨1 + i.val, by omega⟩ * (m : ℤ))
                = b i * (t.val : ℤ) + ((p : ℤ) * c ⟨1 + i.val, by omega⟩) * (m : ℤ) := by ring
              _ = b i * (t.val : ℤ) + ((L : ℤ) * b i) * (m : ℤ) := by rw [this]
              _ = b i * ((L : ℤ) * (m : ℤ) + (t.val : ℤ)) := by ring
          rw [hexp]
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hne : 1 + K + i.val ≠ 0 := by omega
          have hgt : ¬ (1 + K + i.val ≤ K) := by omega
          have hfin : (⟨(1 + K + i.val) - 1 - K, by omega⟩ : Fin K) = i := by ext; simp; omega
          simp only [e3, Equiv.coe_fn_mk, Gt, dif_neg hne, dif_neg hgt, hfin, hR_iter]
          rw [← intIter_add]
          have hexp : b i * (t.val : ℤ) + ((p : ℤ) + b i) * (c ⟨1 + K + i.val, by omega⟩ * (m : ℤ)) =
              b i * ((L : ℤ) * (m : ℤ) + (t.val : ℤ)) := by
            have := hc_mul_pb i
            calc b i * (t.val : ℤ) + ((p : ℤ) + b i) * (c ⟨1 + K + i.val, by omega⟩ * (m : ℤ))
                = b i * (t.val : ℤ) + (((p : ℤ) + b i) * c ⟨1 + K + i.val, by omega⟩) * (m : ℤ) := by ring
              _ = b i * (t.val : ℤ) + ((L : ℤ) * b i) * (m : ℤ) := by rw [this]
              _ = b i * ((L : ℤ) * (m : ℤ) + (t.val : ℤ)) := by ring
          rw [hexp]
    rw [hprod_split, ← mul_assoc]
    rfl
  -- Combine all `t : Fin L` to get `lam`-a.e. vanishing of full average (5.5)
  let a_seq : Y → ℤ → ℂ := fun y n =>
    F (O.point n) * ∏ i : Fin K, ((g i (intIter Sm (b i * n) y) : ℝ) : ℂ)
  let φ_cont : C(E, ℂ) :=
    ⟨fun e => F e.1 * ∏ i : Fin K, ((g i (e.2 i) : ℝ) : ℂ),
      (F.continuous.comp continuous_fst).mul (continuous_finset_prod _ fun i _ =>
        Complex.continuous_ofReal.comp ((g i).continuous.comp ((continuous_apply i).comp continuous_snd)))⟩
  let A_hom : E ≃ₜ E := O.homeo.prodCongr (Homeomorph.piCongrRight fun i => homeoZPow S (b i))
  have hA_pow : ∀ (n : ℕ) (e : E),
      (A_hom^[n]) e = ((O.homeo.toEquiv ^ (n : ℤ)) e.1, fun i => intIter Sm (b i * n) (e.2 i)) := by
    intro n; induction n with
    | zero => intro e; ext i <;> simp [intIter]
    | succ n ih =>
      intro e
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ ?_
      · change (O.homeo.toEquiv * O.homeo.toEquiv ^ (n : ℤ)) e.1 = (O.homeo.toEquiv ^ ((n + 1 : ℕ) : ℤ)) e.1
        rw [← zpow_one_add, Nat.cast_succ, add_comm]
      · funext i
        change (Sm.toEquiv ^ (b i) * Sm.toEquiv ^ (b i * (n : ℤ))) (e.2 i) =
          (Sm.toEquiv ^ (b i * ((n + 1 : ℕ) : ℤ))) (e.2 i)
        rw [← zpow_add]; congr 2; push_cast; ring
  have hlam_zero : ∀ᵐ q ∂lam,
      Tendsto (fun N : ℕ => cesaro N (fun n : ℕ => a_seq q.1 n * φ_cont ((A_hom^[n]) q.2))) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hmod_zero] with q hq
    refine cl_cesaro_mod_split hL_pos (fun n => a_seq q.1 n * φ_cont ((A_hom^[n]) q.2)) (fun t => ?_) ⟨1, fun n => ?_⟩
    · refine (hq t).congr fun M => ?_
      unfold cesaro; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [a_seq, φ_cont, ContinuousMap.coe_mk]
      rw [hA_pow (L * m + t.val) q.2, Finset.prod_mul_distrib]
      push_cast; ring
    · dsimp only [a_seq, φ_cont, ContinuousMap.coe_mk]
      rw [hA_pow n q.2, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
      have hp1 : ‖F (O.point n)‖ ≤ 1 := hF1 _
      have hp2 : ∏ i : Fin K, ‖((g i (intIter Sm (b i * n) q.1) : ℝ) : ℂ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 i _)
      have hp3 : ‖F ((O.homeo.toEquiv ^ (n : ℤ)) q.2.1)‖ ≤ 1 := hF1 _
      have hp4 : ∏ i : Fin K, ‖((g i (intIter Sm (b i * n) (q.2.2 i)) : ℝ) : ℂ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 i _)
      exact mul_le_one₀ (mul_le_one₀ hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hp2)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (mul_le_one₀ hp3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hp4)
  -- Disintegrate `lam = ν ⊗ₘ κ` over `y` and verify `SatisfiesBFKO (a_seq y)` via continuous cutoff
  have hmeas_zero : MeasurableSet {q : Y × E |
      Tendsto (fun N : ℕ => cesaro N (fun n : ℕ => a_seq q.1 n * φ_cont ((A_hom^[n]) q.2))) atTop (𝓝 0)} := by
    have hrew : {q : Y × E |
        Tendsto (fun N : ℕ => cesaro N (fun n : ℕ => a_seq q.1 n * φ_cont ((A_hom^[n]) q.2))) atTop (𝓝 0)} =
        ⋂ k : ℕ, ⋃ N₀ : ℕ, ⋂ N ≥ N₀,
          {q : Y × E | ‖cesaro N (fun n : ℕ => a_seq q.1 n * φ_cont ((A_hom^[n]) q.2))‖ < ((k + 1 : ℕ) : ℝ)⁻¹} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop, dist_zero_right]
      constructor
      · intro h k; exact h ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N₀, hN₀⟩ := h k
        refine ⟨N₀, fun N hN => (hN₀ N hN).trans (by simpa [one_div] using hk)⟩
    rw [hrew]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N₀ =>
      MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => ?_
    refine measurableSet_lt ?_ measurable_const
    refine Measurable.norm (measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_))
    have ha_m : Measurable (fun q : Y × E => a_seq q.1 n) :=
      measurable_const.mul (Finset.measurable_prod _ fun i _ =>
        Complex.continuous_ofReal.measurable.comp ((g i).continuous.measurable.comp
          ((measurable_intIter Sm _).comp measurable_fst)))
    have hφ_m : Measurable (fun q : Y × E => φ_cont ((A_hom^[n]) q.2)) :=
      φ_cont.continuous.measurable.comp ((A_hom.continuous.iterate n).measurable.comp measurable_snd)
    exact ha_m.mul hφ_m
  have hdis := (Measure.ae_compProd_iff hmeas_zero).mp hlam_zero
  have haeY₀ : ∀ᵐ y ∂ν, y ∈ Y₀ := by
    rw [ae_iff, show {y | ¬ y ∈ Y₀} = Y₀ᶜ from rfl, measure_compl hY₀m (measure_ne_top ν _),
      hY₀1, measure_univ, tsub_self]
  filter_upwards [haeY₀, hdis] with y hy₀ hκy
  -- Verify `SatisfiesBFKO (a_seq y)`!
  intro δ hδ ε hε
  let good : ℕ → Set E := fun L0 =>
    ⋂ N ≥ L0, {e : E | ‖cesaro N (fun n : ℕ => a_seq y n * φ_cont ((A_hom^[n]) e))‖ ≤ δ / 2}
  have hgood_mono : Monotone good := fun m n hmn e he => by
    simp only [good, Set.mem_iInter, Set.mem_setOf_eq] at he ⊢
    exact fun N hN => he N (hmn.trans hN)
  have hgood_union : ∀ᵐ e ∂(κ y), e ∈ ⋃ L0 : ℕ, good L0 := by
    filter_upwards [hκy] with e he
    obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp he) (δ / 2) (half_pos hδ)
    refine Set.mem_iUnion.mpr ⟨L0, ?_⟩
    simp only [good, Set.mem_iInter, Set.mem_setOf_eq]
    intro N hN
    have hlt := hL0 N hN
    rw [dist_zero_right] at hlt
    exact hlt.le
  have hgood_tend : Tendsto (fun L0 : ℕ => κ y (good L0)) atTop (𝓝 (κ y (⋃ L0 : ℕ, good L0))) :=
    tendsto_measure_iUnion_atTop hgood_mono
  have hunion1 : κ y (⋃ L0 : ℕ, good L0) = 1 := by
    haveI := hκM.isProbabilityMeasure y
    have h0 : κ y (⋃ L0 : ℕ, good L0)ᶜ = 0 := ae_iff.mp hgood_union
    have hm_u : MeasurableSet (⋃ L0 : ℕ, good L0) :=
      MeasurableSet.iUnion fun L0 => MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
        measurableSet_le (Measurable.norm (measurable_const.mul (Finset.measurable_sum _ fun n _ =>
          measurable_const.mul (φ_cont.continuous.measurable.comp (A_hom.continuous.iterate n).measurable))))
          measurable_const
    rw [← compl_compl (⋃ L0 : ℕ, good L0), measure_compl hm_u.compl (measure_ne_top _ _), h0, measure_univ, tsub_zero]
  rw [hunion1] at hgood_tend
  have hlt1 : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  obtain ⟨L0, hL0⟩ := (hgood_tend.eventually (lt_mem_nhds hlt1)).exists
  let L1 : ℕ := max 1 L0
  have hL1_ge : 1 ≤ L1 := le_max_left 1 L0
  have hgood_L1 : ENNReal.ofReal (1 - ε) < κ y (good L1) :=
    hL0.trans_le (measure_mono (hgood_mono (le_max_right 1 L0)))
  refine ⟨L1, hL1_ge, fun R hRL => ?_⟩
  have hIcc_ne : (Finset.Icc L1 R).Nonempty := ⟨L1, Finset.mem_Icc.mpr ⟨le_rfl, hRL⟩⟩
  have hMR_cont : Continuous (fun e : E => (Finset.Icc L1 R).sup' hIcc_ne
      (fun N => ‖cesaro N (fun n : ℕ => a_seq y n * φ_cont ((A_hom^[n]) e))‖)) := by
    have hcont_sup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        Continuous (fun e : E => s.sup' hs (fun N => ‖cesaro N (fun n : ℕ => a_seq y n * φ_cont ((A_hom^[n]) e))‖)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton N =>
        simp only [Finset.sup'_singleton]
        exact Continuous.norm (continuous_const.mul (continuous_finset_sum _ fun n _ =>
          continuous_const.mul (φ_cont.continuous.comp (A_hom.continuous.iterate n))))
      | cons N s hN hs ih =>
        simp only [Finset.sup'_cons hs]
        exact (Continuous.norm (continuous_const.mul (continuous_finset_sum _ fun n _ =>
          continuous_const.mul (φ_cont.continuous.comp (A_hom.continuous.iterate n))))).max ih
    exact hcont_sup (Finset.Icc L1 R) hIcc_ne
  let MR : C(E, ℝ) := ⟨_, hMR_cont⟩
  let η : C(E, ℝ) :=
    ⟨fun e => max 0 (min 1 (2 - (2 / δ) * MR e)),
      continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul MR.continuous)))⟩
  have hη0 : ∀ e, 0 ≤ η e := fun e => le_max_left _ _
  have hη1 : ∀ e, η e ≤ 1 := fun e => max_le zero_le_one (min_le_left _ _)
  have hη_good : ∀ e ∈ good L1, η e = 1 := fun e he => by
    have hMR_le : MR e ≤ δ / 2 := by
      dsimp only [MR, ContinuousMap.coe_mk]
      rw [Finset.sup'_le_iff]
      intro N hN
      have hNL : L1 ≤ N := (Finset.mem_Icc.mp hN).1
      simp only [good, Set.mem_iInter, Set.mem_setOf_eq] at he
      exact he N hNL
    have h2 : 1 ≤ 2 - (2 / δ) * MR e := by
      have : (2 / δ) * MR e ≤ (2 / δ) * (δ / 2) := mul_le_mul_of_nonneg_left hMR_le (by positivity)
      rw [show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne']] at this
      linarith
    dsimp only [η, ContinuousMap.coe_mk]
    rw [min_eq_left h2, max_eq_right zero_le_one]
  have hη_le_ind : ∀ h : ℕ,
      η (O.point h, fun i => intIter Sm (b i * h) y) ≤
      if ∀ N : ℕ, L1 ≤ N → N ≤ R →
          ‖cesaro N (fun n : ℕ => a_seq y n * conj (a_seq y (n + h)))‖ < δ
      then (1 : ℝ) else 0 := by
    intro h
    split_ifs with hall
    · exact hη1 _
    · push_neg at hall
      rcases hall with ⟨N, hNL, hNR, hge⟩
      have hMR_ge : δ ≤ MR (O.point h, fun i => intIter Sm (b i * h) y) := by
        have hmem : N ∈ Finset.Icc L1 R := Finset.mem_Icc.mpr ⟨hNL, hNR⟩
        have hle_sup := Finset.le_sup' (f := fun N =>
          ‖cesaro N (fun n : ℕ => a_seq y n * φ_cont ((A_hom^[n]) (O.point h, fun i => intIter Sm (b i * h) y)))‖) hmem
        have hseq_eq : ∀ n : ℕ,
            φ_cont ((A_hom^[n]) (O.point h, fun i => intIter Sm (b i * h) y)) = conj (a_seq y (n + h)) := fun n => by
          dsimp only [φ_cont, a_seq, ContinuousMap.coe_mk]
          rw [hA_pow n]
          have hreal_F : conj (F (O.point ((n : ℤ) + (h : ℤ)))) = F (O.point ((n : ℤ) + (h : ℤ))) :=
            Complex.conj_eq_iff_im.mpr (hFr _)
          rw [map_mul, map_prod, hreal_F]
          congr 1
          · congr 1; funext r
            dsimp only [OrbitSpace.point, OrbitSpace.homeo]
            have hz : ∀ (m : ℤ) (w : O.Space),
                ((Homeomorph.piCongrRight O.U).toEquiv ^ m) w r = ((O.U r).toEquiv ^ m) (w r) := by
              intro m; induction m using Int.induction_on with
              | zero => intro w; rfl
              | succ k ih => intro w; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]; exact ih _
              | pred k ih => intro w; rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]; exact ih _
            rw [hz (n : ℤ) (O.point h)]
            dsimp only [OrbitSpace.point]
            rw [← Equiv.Perm.mul_apply, ← zpow_add]
          · refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only
            rw [Complex.conj_ofReal, ← intIter_add]
            have hexp : b i * (n : ℤ) + b i * (h : ℤ) = b i * ((n : ℤ) + (h : ℤ)) := by ring
            rw [hexp]
        have heq_norm : ‖cesaro N (fun n : ℕ => a_seq y n * conj (a_seq y (n + h)))‖ =
            ‖cesaro N (fun n : ℕ => a_seq y n * φ_cont ((A_hom^[n]) (O.point h, fun i => intIter Sm (b i * h) y)))‖ := by
          congr 1; unfold cesaro; congr 1
          exact Finset.sum_congr rfl fun n _ => by dsimp only; rw [hseq_eq n]
        rw [heq_norm] at hge
        exact hge.trans hle_sup
      have hneg : 2 - (2 / δ) * MR (O.point h, fun i => intIter Sm (b i * h) y) ≤ 0 := by
        have : (2 / δ) * δ ≤ (2 / δ) * MR (O.point h, fun i => intIter Sm (b i * h) y) :=
          mul_le_mul_of_nonneg_left hMR_ge (by positivity)
        rw [div_mul_cancel₀ 2 hδ.ne'] at this
        linarith
      dsimp only [η, ContinuousMap.coe_mk]
      have hmin : min 1 (2 - (2 / δ) * MR (O.point h, fun i => intIter Sm (b i * h) y)) ≤ 0 :=
        (min_le_right _ _).trans hneg
      exact (max_eq_left hmin).le
  have hint_ge : 1 - ε ≤ ∫ e, η e ∂(κ y) := by
    haveI := hκM.isProbabilityMeasure y
    have hgood_m : MeasurableSet (good L1) :=
      MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
        measurableSet_le (Measurable.norm (measurable_const.mul (Finset.measurable_sum _ fun n _ =>
          measurable_const.mul (φ_cont.continuous.measurable.comp (A_hom.continuous.iterate n).measurable))))
          measurable_const
    have h1 : (κ y (good L1)).toReal ≤ ∫ e, η e ∂(κ y) := by
      have hind_eq : (κ y (good L1)).toReal = ∫ e, (good L1).indicator (fun _ => (1 : ℝ)) e ∂(κ y) := by
        rw [integral_indicator_const _ hgood_m, smul_eq_mul, mul_one, Measure.real_def]
      rw [hind_eq]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hgood_m)
        (η.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun e => ?_
      by_cases he : e ∈ good L1
      · rw [Set.indicator_of_mem he, hη_good e he]
      · rw [Set.indicator_of_notMem he]; exact hη0 e
    have h2 : 1 - ε ≤ (κ y (good L1)).toReal := by
      by_cases hpos : 0 ≤ 1 - ε
      · have hle := ENNReal.toReal_mono (measure_ne_top _ _) hgood_L1.le
        rwa [ENNReal.toReal_ofReal hpos] at hle
      · exact (le_of_lt (not_le.mp hpos)).trans ENNReal.toReal_nonneg
    exact h2.trans h1
  have hgen_η := hρ_gen y hy₀ η
  have hliminf_le : ∫ e, η e ∂(κ y) ≤
      liminf (fun H : ℕ => cesaro H (fun h : ℕ =>
        if ∀ N : ℕ, L1 ≤ N → N ≤ R →
            ‖cesaro N (fun n : ℕ => a_seq y n * conj (a_seq y (n + h)))‖ < δ
        then (1 : ℝ) else 0)) atTop := by
    rw [← hgen_η.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun H => cesaro_mono hη_le_ind H)
      (⟨0, eventually_map.mpr (Eventually.of_forall fun H => by
        unfold cesaro; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => hη0 _))⟩)
      (Filter.isCoboundedUnder_ge_of_le atTop fun H => cesaro_const_le zero_le_one H |>.trans'
        (cesaro_mono (fun h => by split_ifs <;> norm_num) H))
  exact hint_ge.trans hliminf_le

/-- Change of direction (`the paper §5.4`): if some `g j ⊥ Z_∞(S)`, then for a.e. `y` the
sequence `F(z_n) ∏ g_i(S^{b_i n} y)` satisfies the BFKO condition `(⊥)`. -/
private lemma ae_bfko_orth (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1) (hFr : ∀ w, (F w).im = 0)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (g : Fin K → Y → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg1 : ∀ i y, |g i y| ≤ 1)
    (hj : ∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, SatisfiesBFKO (fun n : ℤ =>
      F (O.point n) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) := by
  rcases hj with ⟨j, hj⟩
  -- Code `(g i)_{i < K}` into a compact metric two-sided shift `(Yt, νt, St)`
  let h_seq : ℕ → Y → ℂ := fun r => if hr : r < K then (fun y => ((g ⟨r, hr⟩ y : ℝ) : ℂ)) else 0
  have hh_mem : ∀ r, MemLp (h_seq r) ⊤ ν := fun r => by
    dsimp only [h_seq]; split_ifs with hr
    · exact memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hg ⟨r, hr⟩)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 ⟨r, hr⟩ y)
    · exact MemLp.zero
  obtain ⟨Yt, mYt_met, hYt_comp, mYt, hYt_borel, hYt_std, νt, hνt_prob, St, hSt_mp,
    Φ, φ, hΦ_mp, hΦ_comm, hΦ_ae, _⟩ :=
      exists_compact_shift_coding_inv ν S hS h_seq hh_mem
  let Stm : Yt ≃ᵐ Yt := St.toMeasurableEquiv
  let gt : Fin K → C(Yt, ℝ) := fun i =>
    ⟨fun z => max (-1) (min 1 ((φ i.val z).re)),
      continuous_const.max (continuous_const.min (Complex.continuous_re.comp (φ i.val).continuous))⟩
  have hgt1 : ∀ i z, |gt i z| ≤ 1 := fun i z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgt_ae : ∀ i : Fin K, (fun y => g i y) =ᵐ[ν] (fun y => gt i (Φ y)) := fun i => by
    have h1 := hΦ_ae i.val
    filter_upwards [h1] with y hy
    dsimp only [h_seq] at hy
    rw [dif_pos i.isLt] at hy
    have hre : (φ i.val (Φ y)).re = g i y := by
      have := congrArg Complex.re hy
      simpa using this
    dsimp only [gt, ContinuousMap.coe_mk]
    rw [hre]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hg1 i y)
    rw [min_eq_right hhi, max_eq_right hlo]
  -- Show `νt[gt j | hostKraInfFactor νt Stm] =ᵐ 0` via `cl_uniformityPower_factor_eq`
  have hgtj_orth : νt[fun z => gt j z | hostKraInfFactor νt Stm] =ᵐ[νt] 0 := by
    have hzk_zero : ∀ k : ℕ, νt[fun z => ((gt j z : ℝ) : ℂ) | hostKraFactor νt Stm k] =ᵐ[νt] 0 := by
      intro k
      have hjC : ν[fun y => ((g j y : ℝ) : ℂ) | hostKraInfFactor ν S] =ᵐ[ν] 0 := by
        have hgi : Integrable (g j) ν := Integrable.of_bound (hg j).aestronglyMeasurable 1
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg1 j y)
        filter_upwards [Complex.ofRealCLM.comp_condExp_comm (m := hostKraInfFactor ν S) hgi, hj] with y h1 h2
        change (ν[⇑Complex.ofRealCLM ∘ fun y => g j y | hostKraInfFactor ν S]) y = 0
        rw [← h1]; dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]; rw [h2]; simp
      have hjk : ν[fun y => ((g j y : ℝ) : ℂ) | hostKraFactor ν S k] =ᵐ[ν] 0 := by
        have hle_inf : hostKraFactor ν S k ≤ hostKraInfFactor ν S := le_iSup (hostKraFactor ν S) k
        have htower := condExp_condExp_of_le hle_inf (hostKraInfFactor_le ν S)
          (f := fun y => ((g j y : ℝ) : ℂ)) (μ := ν)
        have h0 := condExp_congr_ae (m := hostKraFactor ν S k) hjC
        filter_upwards [htower, h0] with y h1 h2; rw [← h1, h2, condExp_zero]
      have hjk_comp : ν[fun y => ((gt j (Φ y) : ℝ) : ℂ) | hostKraFactor ν S k] =ᵐ[ν] 0 := by
        have haeC : (fun y => ((g j y : ℝ) : ℂ)) =ᵐ[ν] fun y => ((gt j (Φ y) : ℝ) : ℂ) := by
          filter_upwards [hgt_ae j] with y hy; rw [hy]
        exact (condExp_congr_ae haeC.symm).trans hjk
      have hu_S : uniformityPower ν (intIter S) (k + 1) (fun y => ((gt j (Φ y) : ℝ) : ℂ)) = 0 :=
        (hPub.hk05_display42 Y ν S hS k _
          (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
            ((gt j).continuous.measurable.comp hΦ_mp.measurable)).aestronglyMeasurable 1
            (Eventually.of_forall fun y => by
              dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hgt1 j _))).mpr hjk_comp
      have hu_St : uniformityPower νt (intIter Stm) (k + 1) (fun z => ((gt j z : ℝ) : ℂ)) = 0 := by
        have heq := cl_uniformityPower_factor_eq hPub Y Yt ν νt S Stm hS hSt_mp Φ hΦ_mp hΦ_comm
          (k + 1) (by omega) (fun z => ((gt j z : ℝ) : ℂ))
          (Complex.continuous_ofReal.measurable.comp (gt j).continuous.measurable)
          (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hgt1 j z)
        exact heq.symm.trans hu_S
      exact (hPub.hk05_display42 Yt νt Stm hSt_mp k _
        (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (gt j).continuous.measurable).aestronglyMeasurable 1
          (Eventually.of_forall fun z => by
            dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hgt1 j z))).mp hu_St
    -- By Lévy's upward theorem (`tendsto_eLpNorm_condExp`), `νt[gt j | Z_∞] = lim_{k} νt[gt j | Z_k] = 0`!
    let ℱ : Filtration ℕ mYt :=
      ⟨fun k => hostKraFactor νt Stm k,
        monotone_nat_of_le_succ fun k => cl_hostKra_succ Yt νt Stm hSt_mp k,
        fun k => hostKraFactor_le νt Stm k⟩
    have hlevy : Tendsto (fun k => eLpNorm (νt[fun z => gt j z | ℱ k] - νt[fun z => gt j z | ⨆ n, ℱ n]) 1 νt)
        atTop (𝓝 0) := MeasureTheory.tendsto_eLpNorm_condExp (fun z => gt j z)
    have hzk_real : ∀ k : ℕ, νt[fun z => gt j z | ℱ k] =ᵐ[νt] 0 := by
      intro k
      have hintC : Integrable (fun z => ((gt j z : ℝ) : ℂ)) νt :=
        (Complex.continuous_ofReal.comp (gt j).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hre := Complex.reCLM.comp_condExp_comm (m := ℱ k) hintC
      filter_upwards [hre, hzk_zero k] with z hz1 hz2
      change (νt[⇑Complex.reCLM ∘ fun z => ((gt j z : ℝ) : ℂ) | ℱ k]) z = 0
      rw [← hz1]; dsimp only [Function.comp_apply, Complex.reCLM_apply]; rw [hz2]; simp
    have hnorm0 : eLpNorm (νt[fun z => gt j z | ⨆ n, ℱ n]) 1 νt = 0 := by
      have hconst : Tendsto (fun _ : ℕ => eLpNorm (νt[fun z => gt j z | ⨆ n, ℱ n]) 1 νt) atTop (𝓝 0) := by
        refine hlevy.congr fun k => ?_
        have heq : (νt[fun z => gt j z | ℱ k] - νt[fun z => gt j z | ⨆ n, ℱ n]) =ᵐ[νt]
            -(νt[fun z => gt j z | ⨆ n, ℱ n]) := by
          filter_upwards [hzk_real k] with z hz; simp [hz]
        rw [eLpNorm_congr_ae heq, eLpNorm_neg]
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    exact (eLpNorm_eq_zero_iff (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)).mp hnorm0
  have hcomp := ae_bfko_orth_compact hPub O hO F hF1 hFr Yt νt St hSt_mp K hK b hb hb0 gt hgt1 j hgtj_orth
  have hpull : ∀ᵐ y ∂ν, SatisfiesBFKO (fun n : ℤ =>
      F (O.point n) * ∏ i : Fin K, ((gt i (intIter Stm (b i * n) (Φ y)) : ℝ) : ℂ)) :=
    hΦ_mp.quasiMeasurePreserving.ae hcomp
  have horb : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℤ),
      g i (intIter S (b i * n) y) = gt i (intIter Stm (b i * n) (Φ y)) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro n
    have h1 := (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae_eq_comp (hgt_ae i)
    filter_upwards [h1] with y hy
    change g i (intIter S (b i * n) y) = gt i (Φ (intIter S (b i * n) y)) at hy
    rw [hy, cl_factor_intIter_comm S Stm Φ hΦ_comm]
  filter_upwards [hpull, horb] with y hy hyeq
  have hseq_eq : (fun n : ℤ => F (O.point n) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) =
      (fun n : ℤ => F (O.point n) * ∏ i : Fin K, ((gt i (intIter Stm (b i * n) (Φ y)) : ℝ) : ℂ)) := by
    funext n; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hyeq i n]
  rwa [hseq_eq]

private lemma real_prod_bound {K : ℕ} (z : ℂ) (hz : ‖z‖ ≤ 1) (hzr : z.im = 0) (x : Fin K → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    ‖z * ∏ i : Fin K, ((x i : ℝ) : ℂ)‖ ≤ 1 ∧ (z * ∏ i : Fin K, ((x i : ℝ) : ℂ)).im = 0 := by
  constructor
  · have h2 : ‖∏ i : Fin K, ((x i : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx i
    rw [norm_mul]
    exact mul_le_one₀ hz (norm_nonneg _) h2
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzr])
    have h3 : ∏ i : Fin K, ((x i : ℝ) : ℂ) = ((∏ i : Fin K, x i : ℝ) : ℂ) :=
      (Complex.ofReal_prod _ _).symm
    rw [h3, h2, ← Complex.ofReal_mul, Complex.ofReal_im]

set_option maxHeartbeats 1000000 in
private lemma ae_univ_orth (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1) (hFr : ∀ w, (F w).im = 0)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (g : Fin K → Y → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg1 : ∀ i y, |g i y| ≤ 1)
    (hj : ∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) := by
  filter_upwards [ae_bfko_orth hPub O hO F hF1 hFr Y ν S hS K hK b hb hb0 g hg hg1 hj] with y hy
  have hbd := fun n : ℤ => real_prod_bound (F (O.point n)) (hF1 _) (hFr _)
    (fun i : Fin K => g i (intIter S (b i * n) y)) (fun i => hg1 i _)
  have h := univ_of_bfko hPub (fun n : ℤ =>
    F (O.point n) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ))
    (fun n => (hbd n).1) (fun n => (hbd n).2) hy
  exact h

/-! ### Real and complex elementary products -/

/-- Splitting a real `1`-bounded function into a `Z_∞`-part and an orthogonal part. -/
private lemma exists_split {Y : Type} (m : MeasurableSpace Y) [mY : MeasurableSpace Y]
    (hm : m ≤ mY) (ν : Measure Y) [IsProbabilityMeasure ν]
    (g : Y → ℝ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) :
    ∃ e q : Y → ℝ, Measurable e ∧ (∀ y, |e y| ≤ 1) ∧ AEStronglyMeasurable[m] e ν ∧
      Measurable q ∧ (∀ y, |q y| ≤ 1) ∧ ν[q | m] =ᵐ[ν] 0 ∧ ∀ y, g y = e y + 2 * q y := by
  have hsm : StronglyMeasurable[m] (ν[g | m]) := stronglyMeasurable_condExp
  have hcm : Measurable (ν[g | m]) := (hsm.mono hm).measurable
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg1 y)
  have hbd : ∀ᵐ y ∂ν, |(ν[g | m]) y| ≤ 1 := by
    have h := ae_bdd_condExp_of_ae_bdd (μ := ν) (m := m) (R := 1) (f := g)
      (Eventually.of_forall fun y => by simpa using hg1 y)
    simpa using h
  have hclip : Continuous (fun x : ℝ => max (-1) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have he1 : ∀ y, |max (-1) (min 1 ((ν[g | m]) y))| ≤ 1 := fun y =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hem : Measurable (fun y => max (-1) (min 1 ((ν[g | m]) y))) := hclip.measurable.comp hcm
  have heq : (fun y => max (-1) (min 1 ((ν[g | m]) y))) =ᵐ[ν] ν[g | m] := by
    filter_upwards [hbd] with y hy
    obtain ⟨h1, h2⟩ := abs_le.mp hy
    change max (-1) (min 1 ((ν[g | m]) y)) = (ν[g | m]) y
    rw [min_eq_right h2, max_eq_right h1]
  refine ⟨fun y => max (-1) (min 1 ((ν[g | m]) y)),
    fun y => (g y - max (-1) (min 1 ((ν[g | m]) y))) / 2, hem, he1,
    (hclip.comp_stronglyMeasurable hsm).aestronglyMeasurable, (hg.sub hem).div_const 2,
    fun y => ?_, ?_, fun y => by ring⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp (hg1 y)
    obtain ⟨h3, h4⟩ := abs_le.mp (he1 y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hq : (fun y => (g y - max (-1) (min 1 ((ν[g | m]) y))) / 2) =ᵐ[ν]
        (2⁻¹ : ℝ) • (g - ν[g | m]) := by
      filter_upwards [heq] with y hy
      have hy' : max (-1) (min 1 ((ν[g | m]) y)) = (ν[g | m]) y := hy
      change (g y - max (-1) (min 1 ((ν[g | m]) y))) / 2 = (2⁻¹ : ℝ) * (g y - (ν[g | m]) y)
      rw [hy']
      ring
    have h1 := condExp_congr_ae (m := m) hq
    have h2 := condExp_smul (μ := ν) (2⁻¹ : ℝ) (g - ν[g | m]) m
    have h3 := condExp_sub (μ := ν) hgi (integrable_condExp (μ := ν) (m := m) (f := g)) m
    have h4 : ν[ν[g | m] | m] = ν[g | m] :=
      condExp_of_stronglyMeasurable hm hsm integrable_condExp
    filter_upwards [h1, h2, h3] with y h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, Pi.sub_apply, h4]
    simp

private lemma ae_univ_real (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1) (hFr : ∀ w, (F w).im = 0)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (g : Fin K → Y → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg1 : ∀ i y, |g i y| ≤ 1) :
    ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) := by
  choose e q hem he1 heZ hqm hq1 hqZ hsum using fun i =>
    exists_split (hostKraInfFactor ν S) (hostKraInfFactor_le ν S) ν (g i) (hg i) (hg1 i)
  -- `h i true = e i` is structured, `h i false = q i` is orthogonal
  have key : ∀ σ : Fin K → Bool, ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K,
        (((bif σ i then e i else q i) (intIter S (b i * n) y) : ℝ) : ℂ)) := by
    intro σ
    by_cases hσ : ∃ j, σ j = false
    · obtain ⟨j, hj⟩ := hσ
      refine ae_univ_orth hPub O hO F hF1 hFr Y ν S hS K hK b hb hb0
        (fun i => bif σ i then e i else q i) (fun i => ?_) (fun i y => ?_) ⟨j, ?_⟩
      · change Measurable (bif σ i then e i else q i)
        cases σ i
        · exact hqm i
        · exact hem i
      · change |(bif σ i then e i else q i) y| ≤ 1
        cases σ i
        · exact hq1 i y
        · exact he1 i y
      · change ν[(bif σ j then e j else q j) | hostKraInfFactor ν S] =ᵐ[ν] 0
        rw [hj]
        exact hqZ j
    · have hσ' : ∀ i, σ i = true := by
        intro i
        cases h : σ i
        · exact absurd ⟨i, h⟩ hσ
        · rfl
      simp only [hσ', cond_true]
      filter_upwards [ae_nil_approx_prod hPub Y ν S hS K hK b hb0 e hem he1 heZ] with y hy
      exact univ_of_nil_approx hPub O hO F _ hy
  filter_upwards [ae_all_iff.2 key] with y hy
  have h := univ_expand (fun n : ℕ => F (O.point n)) (fun _ β => bif β then (1 : ℂ) else 2)
    (fun i β n => (((bif β then e i else q i) (intIter S (b i * n) y) : ℝ) : ℂ)) hy
  have e2 : (fun n : ℕ => F (O.point n) *
      ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) =
      fun n : ℕ => F (O.point n) * ∏ i : Fin K, ∑ β : Bool, (bif β then (1 : ℂ) else 2) *
        (((bif β then e i else q i) (intIter S (b i * n) y) : ℝ) : ℂ) := by
    funext n
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, hsum i]
    simp only [cond_true, cond_false]
    push_cast
    ring
  rw [e2]
  exact h

private lemma re_im_split (C : ℝ) (hC : 0 < C) (z : ℂ) :
    z = (C : ℂ) * ((z.re / C : ℝ) : ℂ) + ((C : ℂ) * Complex.I) * ((z.im / C : ℝ) : ℂ) := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  field_simp

private lemma ae_univ_complex (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (g : Fin K → Y → ℂ)
    (hg : ∀ i, Measurable (g i)) (C : ℝ) (hC : 0 < C) (hgC : ∀ i y, ‖g i y‖ ≤ C) :
    ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) := by
  have hB : 0 < ‖F‖ + 1 := by positivity
  have hFB : ∀ w, ‖F w‖ ≤ ‖F‖ + 1 := fun w => (F.norm_coe_le_norm w).trans (by linarith)
  have hdiv : ∀ {x D : ℝ}, 0 < D → |x| ≤ D → |x / D| ≤ 1 := by
    intro x D hD hx
    rw [abs_div, abs_of_pos hD]
    exact (div_le_one hD).mpr hx
  -- real and imaginary parts of `F`
  let F' : Bool → C(O.Space, ℂ) := fun τ =>
    ⟨fun w => (((bif τ then (F w).re else (F w).im) / (‖F‖ + 1) : ℝ) : ℂ), by
      refine Complex.continuous_ofReal.comp (Continuous.div_const ?_ _)
      cases τ
      · exact Complex.continuous_im.comp F.continuous
      · exact Complex.continuous_re.comp F.continuous⟩
  have hF'1 : ∀ τ w, ‖F' τ w‖ ≤ 1 := by
    intro τ w
    change ‖(((bif τ then (F w).re else (F w).im) / (‖F‖ + 1) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine hdiv hB ?_
    cases τ
    · exact (Complex.abs_im_le_norm _).trans (hFB w)
    · exact (Complex.abs_re_le_norm _).trans (hFB w)
  have hF'r : ∀ τ w, (F' τ w).im = 0 := fun τ w => Complex.ofReal_im _
  -- real and imaginary parts of `g`
  have hr1 : ∀ (β : Bool) i y, |(bif β then (g i y).re else (g i y).im) / C| ≤ 1 := by
    intro β i y
    refine hdiv hC ?_
    cases β
    · exact (Complex.abs_im_le_norm _).trans (hgC i y)
    · exact (Complex.abs_re_le_norm _).trans (hgC i y)
  have hrm : ∀ (β : Bool) i,
      Measurable (fun y => (bif β then (g i y).re else (g i y).im) / C) := by
    intro β i
    refine Measurable.div_const ?_ _
    cases β
    · exact Complex.measurable_im.comp (hg i)
    · exact Complex.measurable_re.comp (hg i)
  have key : ∀ (τ : Bool) (σ : Fin K → Bool), ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ =>
      F' τ (O.point n) * ∏ i : Fin K,
        (((bif σ i then (g i (intIter S (b i * n) y)).re
          else (g i (intIter S (b i * n) y)).im) / C : ℝ) : ℂ)) := fun τ σ =>
    ae_univ_real hPub O hO (F' τ) (hF'1 τ) (hF'r τ) Y ν S hS K hK b hb hb0
      (fun i y => (bif σ i then (g i y).re else (g i y).im) / C)
      (fun i => hrm (σ i) i) (fun i y => hr1 (σ i) i y)
  filter_upwards [ae_all_iff.2 fun τ => ae_all_iff.2 (key τ)] with y hy
  have hτ : ∀ τ : Bool, UnivWeight (fun n : ℕ =>
      F' τ (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) := by
    intro τ
    have h := univ_expand (fun n : ℕ => F' τ (O.point n))
      (fun _ β => bif β then (C : ℂ) else (C : ℂ) * Complex.I)
      (fun i β n => (((bif β then (g i (intIter S (b i * n) y)).re
        else (g i (intIter S (b i * n) y)).im) / C : ℝ) : ℂ)) (hy τ)
    have e2 : (fun n : ℕ => F' τ (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) =
        fun n : ℕ => F' τ (O.point n) * ∏ i : Fin K, ∑ β : Bool,
          (bif β then (C : ℂ) else (C : ℂ) * Complex.I) *
          (((bif β then (g i (intIter S (b i * n) y)).re
            else (g i (intIter S (b i * n) y)).im) / C : ℝ) : ℂ) := by
      funext n
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      exact re_im_split C hC _
    rw [e2]
    exact h
  have h2 := univ_add (univ_const_mul ((‖F‖ + 1 : ℝ) : ℂ) (hτ true))
    (univ_const_mul (((‖F‖ + 1 : ℝ) : ℂ) * Complex.I) (hτ false))
  have e3 : (fun n : ℕ => F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) =
      fun n : ℕ => ((‖F‖ + 1 : ℝ) : ℂ) *
          (F' true (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) +
        (((‖F‖ + 1 : ℝ) : ℂ) * Complex.I) *
          (F' false (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) := by
    funext n
    have h3 : F (O.point n) = ((‖F‖ + 1 : ℝ) : ℂ) * F' true (O.point n) +
        (((‖F‖ + 1 : ℝ) : ℂ) * Complex.I) * F' false (O.point n) :=
      re_im_split (‖F‖ + 1) hB _
    rw [h3]
    ring
  rw [e3]
  exact h2
/-! ### The appended orbit in product coordinates -/

private lemma intIter_apply_add {Y : Type} [MeasurableSpace Y] (S : Y ≃ᵐ Y) (k l : ℤ) (y : Y) :
    intIter S (k + l) y = intIter S k (intIter S l y) := by
  change (S.toEquiv ^ (k + l)) y = (S.toEquiv ^ k) ((S.toEquiv ^ l) y)
  rw [zpow_add, Equiv.Perm.mul_apply]

/-- The orbit of an `OrbitCoord` is a continuous image of the sequence `p`. -/
private def CoordFactors {P : Type} [TopologicalSpace P] (p : ℤ → P) (C : OrbitCoord) : Prop :=
  letI := C.metric
  ∃ ψ : P → C.K, Continuous ψ ∧ ∀ m : ℤ, (C.U.toEquiv ^ m) C.z₀ = ψ (p m)

private lemma exists_append_map (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) :
    ∃ Ψ : C(O.Space × (Fin K → Y), (appendOrbit O Y S b y).Space), ∀ m : ℤ,
      (appendOrbit O Y S b y).point m =
        Ψ (O.point m, fun i => intIter S.toMeasurableEquiv (b i * m) y) := by
  have h : ∀ i : Fin (appendOrbit O Y S b y).r,
      ∃ ψ : O.Space × (Fin K → Y) → (appendOrbit O Y S b y).K i,
      Continuous ψ ∧ ∀ m : ℤ, (appendOrbit O Y S b y).point m i =
        ψ (O.point m, fun i => intIter S.toMeasurableEquiv (b i * m) y) := by
    intro i
    have hlt : i.val < O.r + K := i.isLt
    by_cases hi : i.val < O.r
    · have h1 : CoordFactors
          (fun m : ℤ => (O.point m, fun i => intIter S.toMeasurableEquiv (b i * m) y))
          (if h : i.val < O.r then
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
              z₀ := y } : OrbitCoord) := by
        rw [dif_pos hi]
        exact ⟨fun q => q.1 ⟨i.val, hi⟩, (continuous_apply _).comp continuous_fst, fun m => rfl⟩
      exact h1
    · have h1 : CoordFactors
          (fun m : ℤ => (O.point m, fun i => intIter S.toMeasurableEquiv (b i * m) y))
          (if h : i.val < O.r then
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
              z₀ := y } : OrbitCoord) := by
        rw [dif_neg hi]
        refine ⟨fun q => q.2 ⟨i.val - O.r, by omega⟩,
          (continuous_apply _).comp continuous_snd, fun m => ?_⟩
        change ((S.toEquiv ^ (b ⟨i.val - O.r, by omega⟩)) ^ m) y =
          (S.toEquiv ^ (b ⟨i.val - O.r, by omega⟩ * m)) y
        rw [zpow_mul]
      exact h1
  choose ψ hψc hψ using h
  exact ⟨⟨fun q i => ψ i q, continuous_pi hψc⟩, fun m => funext fun i => hψ i m⟩

/-- Property (b) for one progression and one pair of elementary product tests. -/
private lemma ae_univ_prog (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (d : ℕ) (hd : 0 < d) (t : ℤ) (F : C(O.Space, ℂ)) (g : Fin K → C(Y, ℂ)) :
    ∀ᵐ y ∂ν, UnivWeight (fun n : ℕ => F (O.point (d * (n : ℤ) + t)) *
      ∏ i : Fin K, g i (intIter S.toMeasurableEquiv (b i * (d * (n : ℤ) + t)) y)) := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hS' : MeasurePreserving S.toMeasurableEquiv ν ν := hS
  have hC : 0 < (∑ i : Fin K, ‖g i‖) + 1 := by positivity
  have h := ae_univ_complex hPub (O.prog d t) (admissibleOrbit_prog O hO d hd t) F Y ν
    S.toMeasurableEquiv hS' K hK (fun i => d * b i)
    (fun i j hij => hb (mul_left_cancel₀ hd0 hij)) (fun i => mul_ne_zero hd0 (hb0 i))
    (fun i y => g i (intIter S.toMeasurableEquiv (b i * t) y))
    (fun i => (g i).continuous.measurable.comp (measurable_intIter _ _))
    ((∑ i : Fin K, ‖g i‖) + 1) hC
    (fun i y => ((g i).norm_coe_le_norm _).trans
      ((Finset.single_le_sum (f := fun i => ‖g i‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (by linarith)))
  filter_upwards [h] with y hy
  have e : (fun n : ℕ => F (O.point (d * (n : ℤ) + t)) *
      ∏ i : Fin K, g i (intIter S.toMeasurableEquiv (b i * (d * (n : ℤ) + t)) y)) =
      fun n : ℕ => F ((O.prog d t).point n) * ∏ i : Fin K,
        g i (intIter S.toMeasurableEquiv (b i * t)
          (intIter S.toMeasurableEquiv (d * b i * (n : ℤ)) y)) := by
    funext n
    rw [OrbitSpace.prog_point]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← intIter_apply_add]
    congr 2
    ring
  rw [e]
  exact hy

/-! ### Lemma 5.4 -/

/-- **Lemma 5.4** (Closure of property (b) via commuting-action change of direction):
for any admissible orbit `O`, compact metric homeomorphism `(Y, ν, S)` (possibly non-ergodic), and
distinct nonzero speeds `b : Fin K → ℤ` (`K ≥ 1`), there exists a Borel conull set `Y' ⊆ Y` such
that for every `y ∈ Y'`, `appendOrbit O Y S b y` satisfies property (b) of `AdmissibleOrbit` along
every progression `d n + t` (`d ≥ 1`, `t ∈ ℤ`). -/
theorem lem_5_4_closure_b
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
      ∀ y ∈ Y',
        let O' := appendOrbit O Y S b y
        ∀ (d : ℕ), 0 < d → ∀ (t : ℤ),
          let z : ℤ → O'.Space := fun n => O'.point (d * n + t)
          ∀ (F : C(O'.Space, ℂ)) (Y₂ : Type) [MeasurableSpace Y₂] (ν₂ : Measure Y₂)
            [IsProbabilityMeasure ν₂] (S₂ : Y₂ → Y₂), MeasurePreserving S₂ ν₂ ν₂ →
            ∀ G : Y₂ → ℂ, MemLp G ⊤ ν₂ →
              ∀ᵐ y₂ ∂ν₂, ∃ L : ℂ,
                Tendsto (fun N => cesaro N (fun n : ℕ => F (z n) * G (S₂^[n] y₂)))
                  atTop (𝓝 L) := by
  have h : ∀ᵐ y ∂ν, ∀ (d' : ℕ) (t : ℤ) (k : ℕ) (s : Fin K → ℕ), UnivWeight (fun n : ℕ =>
      TopologicalSpace.denseSeq C(O.Space, ℂ) k (O.point (((d' + 1 : ℕ) : ℤ) * (n : ℤ) + t)) *
        ∏ i : Fin K, TopologicalSpace.denseSeq C(Y, ℂ) (s i)
          (intIter S.toMeasurableEquiv (b i * (((d' + 1 : ℕ) : ℤ) * (n : ℤ) + t)) y)) :=
    ae_all_iff.2 fun d' => ae_all_iff.2 fun t => ae_all_iff.2 fun k => ae_all_iff.2 fun s =>
      ae_univ_prog hPub O hO Y ν S hS K hK b hb hb0 (d' + 1) d'.succ_pos t _ _
  obtain ⟨Y', hY'ae, hY'm, hY'⟩ := h.exists_measurable_mem
  refine ⟨Y', hY'm, (mem_ae_iff_prob_eq_one hY'm).mp hY'ae, fun y hy => ?_⟩
  intro O' d hd t z F Y₂ _ ν₂ _ S₂ hS₂ G hG
  obtain ⟨Ψ, hΨ⟩ := exists_append_map O Y S b y
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h1 := univ_of_dense (fun n : ℕ => (O.point (((d' + 1 : ℕ) : ℤ) * (n : ℤ) + t),
    fun i : Fin K => intIter S.toMeasurableEquiv
      (b i * (((d' + 1 : ℕ) : ℤ) * (n : ℤ) + t)) y)) (hY' y hy d' t) (F.comp Ψ)
  have h2 := h1 Y₂ ν₂ S₂ hS₂ G hG
  filter_upwards [h2] with y₂ hy₂
  obtain ⟨L, hL⟩ := hy₂
  refine ⟨L, hL.congr fun N => ?_⟩
  congr 1
  funext n
  change F (Ψ _) * _ = F ((appendOrbit O Y S b y).point _) * _
  rw [hΨ]

/-- **Theorem 5.5** (Closure of `AdmissibleOrbit` on a Borel conull set):
combines Lemmas 5.3 and 5.4 immediately. -/
theorem thm_5_5_closure
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
      ∀ y ∈ Y', AdmissibleOrbit (appendOrbit O Y S b y) := by
  obtain ⟨Y₁, hY₁m, hY₁1, hY₁⟩ := lem_5_3_closure_ac hPub O hO Y ν S hS K hK b hb hb0
  obtain ⟨Y₂, hY₂m, hY₂1, hY₂⟩ := lem_5_4_closure_b hPub O hO Y ν S hS K hK b hb hb0
  refine ⟨Y₁ ∩ Y₂, hY₁m.inter hY₂m, ?_, fun y ⟨hy₁, hy₂⟩ d hd t => ?_⟩
  · have hc1 : ν Y₁ᶜ = 0 := (prob_compl_eq_zero_iff hY₁m).mpr hY₁1
    have hc2 : ν Y₂ᶜ = 0 := (prob_compl_eq_zero_iff hY₂m).mpr hY₂1
    refine (prob_compl_eq_zero_iff (hY₁m.inter hY₂m)).mp ?_
    rw [Set.compl_inter]
    exact measure_union_null hc1 hc2
  · obtain ⟨hA, mW, hmWprob, hmWmp, hmWemp, D, hD1, hD2⟩ := hY₁ y hy₁ d hd t
    exact ⟨hA, mW, hmWprob, hmWmp, hmWemp, hY₂ y hy₂ d hd t, D, hD1, hD2⟩

end ReturnTimes
