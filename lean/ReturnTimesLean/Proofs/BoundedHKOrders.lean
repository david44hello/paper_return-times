-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Proofs.ClosureAndIteration
public import ReturnTimesLean.Proofs.Prop41
import ReturnTimesLean.Proofs.NilManifoldRealization
import ReturnTimesLean.Infra.Birkhoff
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Section 6.1 — Optimal Host--Kra Orders for Bounded Observables (`Theorem 6.2(1)`)

Formalizes the bounded half of Theorem 6.2 (`thm:hk-bounded`) and the non-standard ergodic target
extension at `M = 2, q = 0`:
1. `thm_6_2_one_block`: given an admissible past orbit `O` with continuous test `F` (or `w ≡ 1` at
   stage `1`, `isFirst = true`), a standard invertible system `(X, μ, T)`, distinct nonzero speeds
   `a : Fin J → ℤ`, bounded `f_i`, and target nilsequence step `s` (`1 ≤ s` if `isFirst`), if
   `μ[f_j | Z_{J + s - 1_{isFirst}}(T)] =ᵐ 0` for some `j`, then on a measurable conull set `X'`,
   the product annihilates every `s`-step nilsequence simultaneously.
2. `thm_6_2_propagate`: if `F(O.point n)` annihilates every `(J + s)`-step nilsequence, then on a
   measurable conull set `X'`, `F(O.point n) * ∏_i f_i(T^{a_i n} x)` annihilates every `s`-step
   nilsequence simultaneously.
3. `thm_6_2_nonstandard_target_bounded`: at `M = 2, q = 0`, for any bounded weight `w` and any
   (possibly non-standard) invertible ergodic target `(Y, ν, S)` with `ν[g_{i₀} | Z_K(S)] =ᵐ 0`,
   whenever `cesaro N (w_n ∏ g_i(S^{b_i n} y))` converges a.e., its limit is `0` a.e.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal Manifold

/-! ### Helper lemmas for `thm_6_2_nonstandard_target_bounded` -/

private lemma factor_intIter_comm_local {Y K : Type*} [MeasurableSpace Y] [MeasurableSpace K]
    (S : Y ≃ᵐ Y) (T : K ≃ᵐ K) (Φ : Y → K) (hΦeq : ∀ y, Φ (S y) = T (Φ y)) :
    ∀ (m : ℤ) (y : Y), Φ (intIter S m y) = intIter T m (Φ y) := by
  have hsymm : ∀ y, Φ (S.symm y) = T.symm (Φ y) := by
    intro y
    apply T.injective
    rw [T.apply_symm_apply, ← hΦeq, S.apply_symm_apply]
  have hnat : ∀ (n : ℕ) (y : Y), Φ (S^[n] y) = T^[n] (Φ y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      simp only [Function.iterate_succ_apply']
      rw [hΦeq, ih]
  have hnat_symm : ∀ (n : ℕ) (y : Y), Φ (S.symm^[n] y) = T.symm^[n] (Φ y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      simp only [Function.iterate_succ_apply']
      rw [hsymm, ih]
  intro m y
  cases m with
  | ofNat n =>
    have h1 : intIter S (Int.ofNat n) y = S^[n] y := by
      change (S.toEquiv ^ (n : ℤ)) y = S^[n] y
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      rfl
    have h2 : intIter T (Int.ofNat n) (Φ y) = T^[n] (Φ y) := by
      change (T.toEquiv ^ (n : ℤ)) (Φ y) = T^[n] (Φ y)
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      rfl
    rw [h1, h2, hnat]
  | negSucc n =>
    have h1 : intIter S (Int.negSucc n) y = S.symm^[n + 1] y := by
      change ((S.toEquiv ^ (n + 1))⁻¹ : Equiv.Perm Y) y = S.symm^[n + 1] y
      rw [← inv_pow, Equiv.Perm.coe_pow]
      rfl
    have h2 : intIter T (Int.negSucc n) (Φ y) = T.symm^[n + 1] (Φ y) := by
      change ((T.toEquiv ^ (n + 1))⁻¹ : Equiv.Perm K) (Φ y) = T.symm^[n + 1] (Φ y)
      rw [← inv_pow, Equiv.Perm.coe_pow]
      rfl
    rw [h1, h2, hnat_symm]

private lemma condExp_zero_of_comap_zero {Y K : Type*} [mY : MeasurableSpace Y]
    [mK : MeasurableSpace K] {ν : Measure Y} {μ : Measure K}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (Φ : Y → K) (hΦ : MeasurePreserving Φ ν μ)
    (m : SubSigma K)
    (φ : K → ℂ) (hφ : Integrable φ μ)
    (hzero : ν[φ ∘ Φ | MeasurableSpace.comap Φ m.ms] =ᵐ[ν] 0) :
    μ[φ | m.ms] =ᵐ[μ] 0 := by
  have hmY : MeasurableSpace.comap Φ m.ms ≤ mY :=
    (MeasurableSpace.comap_mono m.le).trans hΦ.measurable.comap_le
  let ψ : K → ℂ := μ[φ | m.ms]
  have hψ_sm : StronglyMeasurable[m.ms] ψ := stronglyMeasurable_condExp
  have hψ_smK : StronglyMeasurable ψ := hψ_sm.mono m.le
  have hΦ_m : Measurable[MeasurableSpace.comap Φ m.ms, m.ms] Φ := fun _ hs => ⟨_, hs, rfl⟩
  have hψΦ_sm : StronglyMeasurable[MeasurableSpace.comap Φ m.ms] (ψ ∘ Φ) :=
    hψ_sm.comp_measurable hΦ_m
  have hψ_int : Integrable ψ μ := integrable_condExp
  have hmap : ν.map Φ = μ := hΦ.map_eq
  have hψΦ_int : Integrable (ψ ∘ Φ) ν := by
    have hψ_int' : Integrable ψ (ν.map Φ) := hmap.symm ▸ hψ_int
    exact (integrable_map_measure hψ_smK.aestronglyMeasurable hΦ.measurable.aemeasurable).mp hψ_int'
  have hφΦ_int : Integrable (φ ∘ Φ) ν := by
    have hφ' : Integrable φ (ν.map Φ) := hmap.symm ▸ hφ
    exact (integrable_map_measure (hmap.symm ▸ hφ.aestronglyMeasurable)
      hΦ.measurable.aemeasurable).mp hφ'
  have hcond_eq : ψ ∘ Φ =ᵐ[ν] ν[φ ∘ Φ | MeasurableSpace.comap Φ m.ms] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmY hφΦ_int
      (fun s _ _ => hψΦ_int.integrableOn) ?_ hψΦ_sm.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨t, ht, rfl⟩
    have htK : MeasurableSet t := m.le t ht
    have h1 : ∫ y in Φ ⁻¹' t, (ψ ∘ Φ) y ∂ν = ∫ z in t, ψ z ∂μ := by
      rw [← hmap, setIntegral_map htK hψ_smK.aestronglyMeasurable hΦ.measurable.aemeasurable]
      rfl
    have h2 : ∫ y in Φ ⁻¹' t, (φ ∘ Φ) y ∂ν = ∫ z in t, φ z ∂μ := by
      rw [← hmap, setIntegral_map htK (hmap.symm ▸ hφ.aestronglyMeasurable)
        hΦ.measurable.aemeasurable]
      rfl
    rw [h1, h2]
    exact setIntegral_condExp m.le hφ ht
  have hψΦ_zero : ψ ∘ Φ =ᵐ[ν] 0 := hcond_eq.trans hzero
  have hnorm_zero : ∫ z, ‖ψ z‖ ∂μ = 0 := by
    have h1 : ∫ z, ‖ψ z‖ ∂μ = ∫ y, ‖ψ (Φ y)‖ ∂ν := by
      rw [← hmap, integral_map hΦ.measurable.aemeasurable hψ_smK.norm.aestronglyMeasurable]
    rw [h1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψΦ_zero] with y hy
    change ‖(ψ ∘ Φ) y‖ = 0
    rw [hy]
    simp
  have hae_norm : (fun z => ‖ψ z‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hψ_int.norm).mp hnorm_zero
  filter_upwards [hae_norm] with z hz
  exact norm_eq_zero.mp hz

/-! ### Helper lemmas for `T.symm` and Host--Kra factors -/

private lemma invariants_symm_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    MeasurableSpace.invariants (intIter T.symm 1) = MeasurableSpace.invariants (intIter T 1) := by
  have hT1 : intIter T 1 = (T : X → X) := by
    funext x; change (T.toEquiv ^ (1 : ℤ)) x = T x; simp
  have hTs1 : intIter T.symm 1 = (T.symm : X → X) := by
    funext x; change (T.symm.toEquiv ^ (1 : ℤ)) x = T.symm x; simp
  rw [hT1, hTs1]
  ext s
  change (MeasurableSet s ∧ T.symm ⁻¹' s = s) ↔ (MeasurableSet s ∧ T ⁻¹' s = s)
  refine and_congr_right fun _ => ?_
  constructor
  · intro hs
    ext x
    change T x ∈ s ↔ x ∈ s
    constructor
    · intro hx
      have h1 : T x ∈ T.symm ⁻¹' s := by rwa [hs]
      change T.symm (T x) ∈ s at h1
      rwa [T.symm_apply_apply] at h1
    · intro hx
      have h1 : T.symm (T x) ∈ s := by rwa [T.symm_apply_apply]
      have h2 : T x ∈ T.symm ⁻¹' s := h1
      rwa [hs] at h2
  · intro hs
    ext x
    change T.symm x ∈ s ↔ x ∈ s
    constructor
    · intro hx
      have h1 : T.symm x ∈ T ⁻¹' s := by rwa [hs]
      change T (T.symm x) ∈ s at h1
      rwa [T.apply_symm_apply] at h1
    · intro hx
      have h1 : T (T.symm x) ∈ s := by rwa [T.apply_symm_apply]
      have h2 : T.symm x ∈ T ⁻¹' s := h1
      rwa [hs] at h2

private lemma intIter_symm_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (h : ℤ) :
    intIter T.symm h = intIter T (-h) := by
  funext x
  change (T.symm.toEquiv ^ h) x = (T.toEquiv ^ (-h)) x
  have h1 : T.symm.toEquiv = T.toEquiv⁻¹ := rfl
  rw [h1, inv_zpow, zpow_neg]

private lemma uniformityPower_symm_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) :
    ∀ (l : ℕ) (f : X → ℂ),
      uniformityPower μ (intIter T.symm) l f = uniformityPower μ (intIter T) l f
  | 0, _ => rfl
  | 1, f => by simp only [uniformityPower, invariants_symm_eq]
  | l + 2, f => by
      simp only [uniformityPower]
      congr 1; funext H; congr 1
      refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ _ h₂ _ heq; linarith
      · intro h hh; refine ⟨-h, ?_, neg_neg h⟩; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro h _; rw [uniformityPower_symm_eq μ T (l + 1)]; simp only [intIter_symm_eq]

private lemma condExp_symm_zero_iff (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (hPub : PublishedInputs) (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℂ) (hf : MemLp f ⊤ μ) :
    μ[f | hostKraFactor μ T d] =ᵐ[μ] 0 ↔ μ[f | hostKraFactor μ T.symm d] =ᵐ[μ] 0 := by
  have hTs : MeasurePreserving T.symm μ μ := hT.symm T
  have h1 := hPub.hk05_display42 X μ T hT d f hf
  have h2 := hPub.hk05_display42 X μ T.symm hTs d f hf
  rw [← h1, ← h2, uniformityPower_symm_eq]

private lemma integral_mul_condExp_eq_complex {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {mS : SubSigma X}
    {f g : X → ℂ} (hf_sm : StronglyMeasurable[mS.ms] f) (hf_bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (hg_int : Integrable g μ) (hg_bd : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
    ∫ x, f x * g x ∂μ = ∫ x, f x * (μ[g | mS.ms]) x ∂μ := by
  have hreal : ∀ (u v : X → ℝ), StronglyMeasurable[mS.ms] u → (∀ᵐ x ∂μ, |u x| ≤ 1) →
      Integrable v μ → (∀ᵐ x ∂μ, |v x| ≤ 1) →
      ∫ x, u x * v x ∂μ = ∫ x, u x * (μ[v | mS.ms]) x ∂μ := by
    intro u v hu_sm hu_bd hv_int hv_bd
    have huv_int : Integrable (u * v) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((hu_sm.mono mS.le).aestronglyMeasurable.mul hv_int.aestronglyMeasurable)
        (by
          filter_upwards [hu_bd, hv_bd] with x hxu hxv
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          nlinarith [abs_nonneg (u x), abs_nonneg (v x)])
    have hce := condExp_mul_of_stronglyMeasurable_left hu_sm huv_int hv_int
    change ∫ x, (u * v) x ∂μ = ∫ x, (u * μ[v | mS.ms]) x ∂μ
    rw [← integral_condExp mS.le (f := u * v), integral_congr_ae hce]
  have hf_re_sm : StronglyMeasurable[mS.ms] (fun x => (f x).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hf_sm
  have hf_im_sm : StronglyMeasurable[mS.ms] (fun x => (f x).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hf_sm
  have hf_re_bd : ∀ᵐ x ∂μ, |(f x).re| ≤ 1 :=
    hf_bd.mono fun x hx => (Complex.abs_re_le_norm (f x)).trans hx
  have hf_im_bd : ∀ᵐ x ∂μ, |(f x).im| ≤ 1 :=
    hf_bd.mono fun x hx => (Complex.abs_im_le_norm (f x)).trans hx
  have hg_re_int : Integrable (fun x => (g x).re) μ := Complex.reCLM.integrable_comp hg_int
  have hg_im_int : Integrable (fun x => (g x).im) μ := Complex.imCLM.integrable_comp hg_int
  have hg_re_bd : ∀ᵐ x ∂μ, |(g x).re| ≤ 1 :=
    hg_bd.mono fun x hx => (Complex.abs_re_le_norm (g x)).trans hx
  have hg_im_bd : ∀ᵐ x ∂μ, |(g x).im| ≤ 1 :=
    hg_bd.mono fun x hx => (Complex.abs_im_le_norm (g x)).trans hx
  have hce_re : μ[fun x => (g x).re | mS.ms] =ᵐ[μ] fun x => ((μ[g | mS.ms]) x).re :=
    (Complex.reCLM.comp_condExp_comm hg_int).symm
  have hce_im : μ[fun x => (g x).im | mS.ms] =ᵐ[μ] fun x => ((μ[g | mS.ms]) x).im :=
    (Complex.imCLM.comp_condExp_comm hg_int).symm
  have hfg_int : Integrable (fun x => f x * g x) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((hf_sm.mono mS.le).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (by
        filter_upwards [hf_bd, hg_bd] with x hxf hxg
        rw [norm_mul]; nlinarith [norm_nonneg (f x), norm_nonneg (g x)])
  have hce_bd : ∀ᵐ x ∂μ, ‖(μ[g | mS.ms]) x‖ ≤ 1 := by
    have h1 := norm_condExp_le (m := mS.ms) (μ := μ) g
    have h2 : μ[fun y => ‖g y‖ | mS.ms] ≤ᵐ[μ] μ[fun _ : X => (1 : ℝ) | mS.ms] :=
      condExp_mono hg_int.norm (integrable_const 1) hg_bd
    have hc : μ[fun _ : X => (1 : ℝ) | mS.ms] = fun _ => (1 : ℝ) := condExp_const mS.le (1 : ℝ)
    filter_upwards [h1, h2] with x hx1 hx2
    exact (hx1.trans hx2).trans (by rw [hc])
  have hfce_int : Integrable (fun x => f x * (μ[g | mS.ms]) x) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((hf_sm.mono mS.le).aestronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono mS.le).aestronglyMeasurable)
      (by
        filter_upwards [hf_bd, hce_bd] with x hxf hxg
        rw [norm_mul]; nlinarith [norm_nonneg (f x), norm_nonneg ((μ[g | mS.ms]) x)])
  have hre_prod_int : ∀ (u v : X → ℝ), AEStronglyMeasurable u μ → (∀ᵐ x ∂μ, |u x| ≤ 1) →
      AEStronglyMeasurable v μ → (∀ᵐ x ∂μ, |v x| ≤ 1) → Integrable (fun x => u x * v x) μ := by
    intro u v hu hbu hv hbv
    refine (integrable_const (1 : ℝ)).mono' (hu.mul hv) ?_
    filter_upwards [hbu, hbv] with x hxu hxv
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (u x), abs_nonneg (v x)]
  have hce_re_bd : ∀ᵐ x ∂μ, |((μ[g | mS.ms]) x).re| ≤ 1 :=
    hce_bd.mono fun x hx => (Complex.abs_re_le_norm _).trans hx
  have hce_im_bd : ∀ᵐ x ∂μ, |((μ[g | mS.ms]) x).im| ≤ 1 :=
    hce_bd.mono fun x hx => (Complex.abs_im_le_norm _).trans hx
  apply Complex.ext
  · change Complex.reCLM (∫ x, f x * g x ∂μ) = Complex.reCLM (∫ x, f x * (μ[g | mS.ms]) x ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hfg_int, ← Complex.reCLM.integral_comp_comm hfce_int]
    change ∫ x, (f x * g x).re ∂μ = ∫ x, (f x * (μ[g | mS.ms]) x).re ∂μ
    simp_rw [Complex.mul_re]
    rw [integral_sub
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd hg_re_int.aestronglyMeasurable hg_re_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd hg_im_int.aestronglyMeasurable hg_im_bd),
      integral_sub
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd
          (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_re_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd
          (Complex.continuous_im.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_im_bd)]
    rw [hreal _ _ hf_re_sm hf_re_bd hg_re_int hg_re_bd, hreal _ _ hf_im_sm hf_im_bd hg_im_int hg_im_bd]
    congr 1
    · exact integral_congr_ae (hce_re.mono fun x hx => by simp [hx])
    · exact integral_congr_ae (hce_im.mono fun x hx => by simp [hx])
  · change Complex.imCLM (∫ x, f x * g x ∂μ) = Complex.imCLM (∫ x, f x * (μ[g | mS.ms]) x ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hfg_int, ← Complex.imCLM.integral_comp_comm hfce_int]
    change ∫ x, (f x * g x).im ∂μ = ∫ x, (f x * (μ[g | mS.ms]) x).im ∂μ
    simp_rw [Complex.mul_im]
    rw [integral_add
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd hg_im_int.aestronglyMeasurable hg_im_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd hg_re_int.aestronglyMeasurable hg_re_bd),
      integral_add
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd
          (Complex.continuous_im.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_im_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd
          (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_re_bd)]
    rw [hreal _ _ hf_re_sm hf_re_bd hg_im_int hg_im_bd, hreal _ _ hf_im_sm hf_im_bd hg_re_int hg_re_bd]
    congr 1
    · exact integral_congr_ae (hce_im.mono fun x hx => by simp [hx])
    · exact integral_congr_ae (hce_re.mono fun x hx => by simp [hx])

private lemma toReal_eLpNorm_two_sq_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have e2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf, e2]
  have h : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have e3 : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h, e3, Real.rpow_one]
  exact integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two ‖f x‖)

private lemma aestronglyMeasurable_symm_of_zk (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (hPub : PublishedInputs) (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℝ)
    (hf_meas : AEStronglyMeasurable[hostKraFactor μ T d] f μ) (hf_bdd : ∀ x, |f x| ≤ 1) :
    AEStronglyMeasurable[hostKraFactor μ T.symm d] f μ := by
  let fC : X → ℂ := fun x => (f x : ℂ)
  have hfC_meas : AEStronglyMeasurable[hostKraFactor μ T d] fC μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas
  have hfC_top : MemLp fC ⊤ μ :=
    memLp_top_of_bound (hfC_meas.mono (hostKraFactor_le μ T d)) 1
      (Eventually.of_forall fun x => by simpa [fC] using hf_bdd x)
  let gC : X → ℂ := μ[fC | hostKraFactor μ T.symm d]
  have hgC_meas : StronglyMeasurable[hostKraFactor μ T.symm d] gC := stronglyMeasurable_condExp
  have hgC_top : MemLp gC ⊤ μ := by
    refine memLp_top_of_bound (hgC_meas.mono (hostKraFactor_le μ T.symm d)).aestronglyMeasurable 1 ?_
    have hnorm : ∀ᵐ x ∂μ, ‖gC x‖ ≤ (μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d]) x :=
      norm_condExp_le (m := hostKraFactor μ T.symm d) (μ := μ) fC
    have hle1 : μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d] ≤ᵐ[μ]
        μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] :=
      condExp_mono (hfC_top.integrable le_top).norm (integrable_const 1)
        (Eventually.of_forall fun x => by simpa [fC] using hf_bdd x)
    have hconst : μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] = fun _ => (1 : ℝ) :=
      condExp_const (hostKraFactor_le μ T.symm d) (1 : ℝ)
    filter_upwards [hnorm, hle1] with x hx1 hx2
    exact (hx1.trans hx2).trans (by rw [hconst])
  have hdiff_symm : μ[fC - gC | hostKraFactor μ T.symm d] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (hfC_top.integrable le_top) (hgC_top.integrable le_top)
      (hostKraFactor μ T.symm d)
    have h2 : μ[gC | hostKraFactor μ T.symm d] = gC :=
      condExp_of_stronglyMeasurable (hostKraFactor_le μ T.symm d) hgC_meas
        (hgC_top.integrable le_top)
    filter_upwards [h1] with x hx1
    simp [hx1, h2, gC]
  have hdiff_T : μ[fC - gC | hostKraFactor μ T d] =ᵐ[μ] 0 :=
    (condExp_symm_zero_iff X hPub μ T hT d (fC - gC) (hfC_top.sub hgC_top)).mpr hdiff_symm
  have hsub_T : fC =ᵐ[μ] μ[fC | hostKraFactor μ T d] :=
    (condExp_of_aestronglyMeasurable' (hostKraFactor_le μ T d) hfC_meas
      (hfC_top.integrable le_top)).symm
  have hfC_eq_gC_cond : μ[gC | hostKraFactor μ T d] =ᵐ[μ] fC := by
    have h1 := condExp_sub (hfC_top.integrable le_top) (hgC_top.integrable le_top)
      (hostKraFactor μ T d)
    filter_upwards [h1, hdiff_T, hsub_T] with x hx1 hx2 hx3
    have hsub0 : μ[fC | hostKraFactor μ T d] x - μ[gC | hostKraFactor μ T d] x = 0 := by
      have hx1' : μ[fC - gC | hostKraFactor μ T d] x =
          μ[fC | hostKraFactor μ T d] x - μ[gC | hostKraFactor μ T d] x := hx1
      rw [← hx1']; exact hx2
    have h4 : μ[gC | hostKraFactor μ T d] x = μ[fC | hostKraFactor μ T d] x :=
      (sub_eq_zero.mp hsub0).symm
    rw [h4, ← hx3]
  have hnorm_sq : ∫ x, ‖fC x - gC x‖ ^ 2 ∂μ = 0 := by
    have hsq_exp : ∀ x, ‖fC x - gC x‖ ^ 2 =
        ‖fC x‖ ^ 2 + ‖gC x‖ ^ 2 - 2 * (conj (fC x) * gC x).re := by
      intro x
      have h := norm_sub_sq_real (fC x) (gC x)
      have hre : inner ℝ (fC x) (gC x) = (conj (fC x) * gC x).re := by
        rw [Complex.inner, mul_comm]
      rw [hre] at h
      linarith
    have hgC_ae_le1 : ∀ᵐ x ∂μ, ‖gC x‖ ≤ 1 := by
      have hnorm : ∀ᵐ x ∂μ, ‖gC x‖ ≤ (μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d]) x :=
        norm_condExp_le (m := hostKraFactor μ T.symm d) (μ := μ) fC
      have hle1 : μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d] ≤ᵐ[μ]
          μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] :=
        condExp_mono (hfC_top.integrable le_top).norm (integrable_const 1)
          (Eventually.of_forall fun x => by simpa [fC] using hf_bdd x)
      have hconst : μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] = fun _ => (1 : ℝ) :=
        condExp_const (hostKraFactor_le μ T.symm d) (1 : ℝ)
      filter_upwards [hnorm, hle1] with x hx1 hx2
      exact (hx1.trans hx2).trans (by rw [hconst])
    have hfg_int : Integrable (fun x => conj (fC x) * gC x) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((Complex.continuous_conj.comp_aestronglyMeasurable hfC_top.aestronglyMeasurable).mul
          hgC_top.aestronglyMeasurable)
        (hgC_ae_le1.mono fun x hx => by
          rw [norm_mul, Complex.norm_conj]
          have h1 : ‖fC x‖ ≤ 1 := by simpa [fC] using hf_bdd x
          nlinarith [norm_nonneg (fC x), norm_nonneg (gC x)])
    have hint1 : Integrable (fun x => ‖fC x‖ ^ 2) μ :=
      (hfC_top.norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq
    have hint2 : Integrable (fun x => ‖gC x‖ ^ 2) μ :=
      (hgC_top.norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq
    have hcross : ∫ x, conj (fC x) * gC x ∂μ = ∫ x, (‖fC x‖ ^ 2 : ℂ) ∂μ := by
      let f0 := hfC_meas.mk fC
      have hf0_sm : StronglyMeasurable[hostKraFactor μ T d] f0 := hfC_meas.stronglyMeasurable_mk
      have hf0_ae : fC =ᵐ[μ] f0 := hfC_meas.ae_eq_mk
      have hf0_bd : ∀ᵐ x ∂μ, ‖conj (f0 x)‖ ≤ 1 := by
        filter_upwards [hf0_ae] with x hx
        rw [Complex.norm_conj, ← hx]; simpa [fC] using hf_bdd x
      have h1 : ∫ x, conj (fC x) * gC x ∂μ = ∫ x, conj (f0 x) * gC x ∂μ :=
        integral_congr_ae (hf0_ae.mono fun x hx => by simp [hx])
      rw [h1, integral_mul_condExp_eq_complex (mS := ⟨hostKraFactor μ T d, hostKraFactor_le μ T d⟩)
        (Complex.continuous_conj.comp_stronglyMeasurable hf0_sm) hf0_bd
        (hgC_top.integrable le_top) hgC_ae_le1]
      refine integral_congr_ae ?_
      filter_upwards [hf0_ae, hfC_eq_gC_cond] with x hx1 hx2
      rw [← hx1, hx2, Complex.conj_mul']
    have hg_le_f : ∫ x, ‖gC x‖ ^ 2 ∂μ ≤ ∫ x, ‖fC x‖ ^ 2 ∂μ := by
      have hle : eLpNorm gC 2 μ ≤ eLpNorm fC 2 μ :=
        eLpNorm_condExp_le_eLpNorm fC (by norm_num)
      have h1 : (eLpNorm gC 2 μ).toReal ≤ (eLpNorm fC 2 μ).toReal :=
        ENNReal.toReal_mono (hfC_top.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).eLpNorm_lt_top.ne hle
      rw [← toReal_eLpNorm_two_sq_local hgC_top.aestronglyMeasurable,
        ← toReal_eLpNorm_two_sq_local hfC_top.aestronglyMeasurable]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    have hre_cross : ∫ x, (conj (fC x) * gC x).re ∂μ = ∫ x, ‖fC x‖ ^ 2 ∂μ := by
      have h1 : ∫ x, (conj (fC x) * gC x).re ∂μ = (∫ x, conj (fC x) * gC x ∂μ).re :=
        Complex.reCLM.integral_comp_comm hfg_int
      rw [h1, hcross]
      have h2 : ∫ x, ((‖fC x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖fC x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
        integral_ofReal
      have h3 : (fun x => (‖fC x‖ : ℂ) ^ 2) = (fun x => ((‖fC x‖ ^ 2 : ℝ) : ℂ)) := by
        funext x; push_cast; rfl
      rw [h3, h2, Complex.ofReal_re]
    have hle0 : ∫ x, ‖fC x - gC x‖ ^ 2 ∂μ ≤ 0 := by
      simp_rw [hsq_exp]
      have hsum_int : Integrable (fun x => ‖fC x‖ ^ 2 + ‖gC x‖ ^ 2) μ := hint1.add hint2
      have hre_int : Integrable (fun x => 2 * (conj (fC x) * gC x).re) μ :=
        (Complex.reCLM.integrable_comp hfg_int).const_mul 2
      rw [integral_sub hsum_int hre_int,
        integral_add hint1 hint2, integral_const_mul, hre_cross]
      linarith
    exact le_antisymm hle0 (integral_nonneg fun _ => sq_nonneg _)
  have hae_eq : fC =ᵐ[μ] gC := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((hfC_top.sub hgC_top).norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq).mp hnorm_sq
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have hae_re : f =ᵐ[μ] fun x => (gC x).re := by
    filter_upwards [hae_eq] with x hx
    have := congrArg Complex.re hx
    simpa [fC] using this
  exact (Complex.continuous_re.comp_stronglyMeasurable hgC_meas).aestronglyMeasurable.congr hae_re.symm

/-! ### Nilsequence closure lemmas -/

private lemma isBasicNilsequence_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v)
    (k : ℤ) : IsBasicNilsequence q (fun n => v (k * n)) := by
  rcases hv with ⟨hq, M, ψ, hψ⟩
  refine ⟨hq, { M with g := M.g ^ k }, ψ, ?_⟩
  intro n
  dsimp only
  rw [hψ (k * n), ← zpow_mul]

private lemma isNilsequenceOfStep_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsNilsequenceOfStep q v)
    (k : ℤ) : IsNilsequenceOfStep q (fun n => v (k * n)) := by
  unfold IsNilsequenceOfStep at hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hv ⊢
    rcases hv with ⟨c, hc⟩
    exact ⟨c, fun n => hc (k * n)⟩
  · rw [if_neg hq] at hv ⊢
    intro ε hε
    obtain ⟨w, hw, hbd⟩ := hv ε hε
    exact ⟨fun n => w (k * n), isBasicNilsequence_dilate hw k, fun n => hbd (k * n)⟩

private lemma isBasicNilsequence_const {q : ℕ} (hq : 1 ≤ q) (c : ℂ) :
    IsBasicNilsequence q (fun _ => c) := by
  have h0 : IsNilsequenceOfStep q (fun n : ℤ => e ((0 : Polynomial ℝ).eval (n : ℝ))) :=
    (poly_phase_isNilsequenceOfStep q 0 (by simp)).1
  unfold IsNilsequenceOfStep at h0
  rw [if_neg (by omega)] at h0
  obtain ⟨_, ⟨_, M, _, _⟩, _⟩ := h0 1 zero_lt_one
  exact ⟨hq, M, ContinuousMap.const _ c, fun _ => rfl⟩

private lemma isNilsequenceOfStep_const (q : ℕ) (c : ℂ) :
    IsNilsequenceOfStep q (fun _ => c) := by
  unfold IsNilsequenceOfStep
  by_cases hq : q = 0
  · rw [if_pos hq]
    exact ⟨c, fun _ => rfl⟩
  · rw [if_neg hq]
    intro ε hε
    exact ⟨fun _ => c, isBasicNilsequence_const (by omega) c, fun _ => by simp [hε]⟩

private lemma lowerCentralSeries_antitone_top {G : Type*} [Group G] {p q : ℕ} (hpq : p ≤ q) :
    (⊤ : Subgroup G).lowerCentralSeries q ≤ (⊤ : Subgroup G).lowerCentralSeries p := by
  induction hpq with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_le_left _ _

private lemma isNilsequenceOfStep_mono {p q : ℕ} (hpq : p ≤ q) {u : ℤ → ℂ}
    (hu : IsNilsequenceOfStep p u) : IsNilsequenceOfStep q u := by
  by_cases hp : p = 0
  · subst hp
    unfold IsNilsequenceOfStep at hu
    rw [if_pos rfl] at hu
    rcases hu with ⟨c, hc⟩
    have hu' : u = fun _ => c := funext hc
    rw [hu']
    exact isNilsequenceOfStep_const q c
  · have hq0 : q ≠ 0 := by omega
    unfold IsNilsequenceOfStep at hu ⊢
    rw [if_neg hp] at hu
    rw [if_neg hq0]
    intro ε hε
    obtain ⟨v, ⟨_, M, ψ, hψ⟩, hbd⟩ := hu ε hε
    let M' : Nilrotation q :=
      { M with
        step_le := le_bot_iff.mp ((lowerCentralSeries_antitone_top hpq).trans M.step_le.le) }
    exact ⟨v, ⟨by omega, M', ψ, hψ⟩, hbd⟩

private lemma prod_lowerCentralSeries_le {G₁ G₂ : Type*} [Group G₁] [Group G₂] (k : ℕ) :
    (⊤ : Subgroup (G₁ × G₂)).lowerCentralSeries k ≤
      ((⊤ : Subgroup G₁).lowerCentralSeries k).prod ((⊤ : Subgroup G₂).lowerCentralSeries k) := by
  induction k with
  | zero =>
    intro p _
    exact ⟨trivial, trivial⟩
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ]
    rw [Subgroup.commutator_le]
    intro x hx y hy
    have hx' := ih hx
    refine ⟨?_, ?_⟩
    · exact Subgroup.commutator_mem_commutator hx'.1 (trivial : y.1 ∈ (⊤ : Subgroup G₁))
    · exact Subgroup.commutator_mem_commutator hx'.2 (trivial : y.2 ∈ (⊤ : Subgroup G₂))

private noncomputable def nilrotationProd {q : ℕ} (M₁ M₂ : Nilrotation q) : Nilrotation q := by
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
        refine le_bot_iff.mp ((prod_lowerCentralSeries_le q).trans ?_)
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

private lemma isBasicNilsequence_op {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsBasicNilsequence q u) (hv : IsBasicNilsequence q v)
    (op : ℂ → ℂ → ℂ) (hop : Continuous (fun p : ℂ × ℂ => op p.1 p.2)) :
    IsBasicNilsequence q (fun n => op (u n) (v n)) := by
  rcases hu with ⟨hq, M₁, ψ₁, hψ₁⟩
  rcases hv with ⟨_, M₂, ψ₂, hψ₂⟩
  let M := nilrotationProd M₁ M₂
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

private lemma isBasicNilsequence_bdd_local {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖v n‖ ≤ U := by
  rcases hv with ⟨_, M, ψ, hψ⟩
  obtain ⟨U, hU⟩ := (isCompact_range ψ.continuous).isBounded.exists_pos_norm_le
  refine ⟨U, le_of_lt hU.1, fun n => ?_⟩
  rw [hψ n]
  exact hU.2 _ ⟨_, rfl⟩

private lemma isNilsequenceOfStep_bdd_local {q : ℕ} {u : ℤ → ℂ} (hu : IsNilsequenceOfStep q u) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖u n‖ ≤ U := by
  unfold IsNilsequenceOfStep at hu
  split_ifs at hu with hq
  · rcases hu with ⟨c, hc⟩
    exact ⟨‖c‖, norm_nonneg c, fun n => by rw [hc n]⟩
  · obtain ⟨v, hv, huv⟩ := hu 1 zero_lt_one
    obtain ⟨U, hU0, hU⟩ := isBasicNilsequence_bdd_local hv
    refine ⟨U + 1, by linarith, fun n => ?_⟩
    have h1 : ‖u n‖ ≤ ‖u n - v n‖ + ‖v n‖ := by simpa using norm_add_le (u n - v n) (v n)
    linarith [huv n, hU n]

private lemma isNilsequenceOfStep_mul {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsNilsequenceOfStep q u) (hv : IsNilsequenceOfStep q v) :
    IsNilsequenceOfStep q (fun n => u n * v n) := by
  unfold IsNilsequenceOfStep at hu hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hu hv ⊢
    rcases hu with ⟨c₁, hc₁⟩
    rcases hv with ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, fun n => by dsimp only; rw [hc₁ n, hc₂ n]⟩
  · rw [if_neg hq] at hu hv ⊢
    obtain ⟨U, hU0, hU⟩ := isNilsequenceOfStep_bdd_local (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hu)
    obtain ⟨V, hV0, hV⟩ := isNilsequenceOfStep_bdd_local (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hv)
    intro ε hε
    let δ : ℝ := min 1 (ε / (U + V + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    obtain ⟨u', hu', hdu⟩ := hu δ hδ
    obtain ⟨v', hv', hdv⟩ := hv δ hδ
    refine ⟨fun n => u' n * v' n, isBasicNilsequence_op hu' hv' (· * ·) continuous_mul, fun n => ?_⟩
    have hu'bd : ‖u' n‖ ≤ U + 1 := by
      have h1 : ‖u' n‖ ≤ ‖u n‖ + ‖u n - u' n‖ := by
        have := norm_sub_le (u n) (u n - u' n)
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

private lemma isNilsequenceOfStep_add {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsNilsequenceOfStep q u) (hv : IsNilsequenceOfStep q v) :
    IsNilsequenceOfStep q (fun n => u n + v n) := by
  unfold IsNilsequenceOfStep at hu hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hu hv ⊢
    rcases hu with ⟨c₁, hc₁⟩
    rcases hv with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun n => by dsimp only; rw [hc₁ n, hc₂ n]⟩
  · rw [if_neg hq] at hu hv ⊢
    intro ε hε
    obtain ⟨u', hu', hdu⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨v', hv', hdv⟩ := hv (ε / 2) (half_pos hε)
    refine ⟨fun n => u' n + v' n, isBasicNilsequence_op hu' hv' (· + ·) continuous_add, fun n => ?_⟩
    have hsplit : u n + v n - (u' n + v' n) = (u n - u' n) + (v n - v' n) := by ring
    calc ‖u n + v n - (u' n + v' n)‖
        ≤ ‖u n - u' n‖ + ‖v n - v' n‖ := by rw [hsplit]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdu n) (hdv n)
      _ = ε := add_halves ε

private lemma isNilsequenceOfStep_finset_prod {ι : Type*} {q : ℕ} (s : Finset ι)
    (u : ι → ℤ → ℂ) (hu : ∀ i ∈ s, IsNilsequenceOfStep q (u i)) :
    IsNilsequenceOfStep q (fun n => ∏ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isNilsequenceOfStep_const q 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact isNilsequenceOfStep_mul (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

/-! ### Empirical shift and iterated Cesàro cube limits -/

private lemma conjPow_mul (n : ℕ) (z w : ℂ) :
    conjPow n (z * w) = conjPow n z * conjPow n w := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_conj (n : ℕ) (z : ℂ) :
    conjPow n (conj z) = conj (conjPow n z) := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_succ (n : ℕ) (z : ℂ) :
    conjPow (n + 1) z = conj (conjPow n z) := by
  unfold conjPow
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma norm_conjPow (n : ℕ) (z : ℂ) : ‖conjPow n z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_finset_prod {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow n (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow n (f i) := by
  unfold conjPow; split_ifs <;> simp

private lemma boolWeight_cons_false {k : ℕ} (v : Cube k) :
    boolWeight (Fin.cons false v) = boolWeight v := by
  unfold boolWeight
  refine Finset.card_bij (fun i _ => i.pred (by
    intro h0; subst h0; simp at *)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j => simpa using hi
  · intro i₁ hi₁ i₂ hi₂ heq
    cases i₁ using Fin.cases with
    | zero => simp at hi₁
    | succ j₁ =>
      cases i₂ using Fin.cases with
      | zero => simp at hi₂
      | succ j₂ => simpa using congrArg Fin.succ heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.succ, by simpa using hj, rfl⟩

private lemma boolWeight_cons_true {k : ℕ} (v : Cube k) :
    boolWeight (Fin.cons true v) = boolWeight v + 1 := by
  unfold boolWeight
  have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun r => Fin.cons (α := fun _ => Bool) true v r = true) := by simp
  rw [← Finset.card_erase_add_one h0]
  congr 1
  refine Finset.card_bij (fun i hi => i.pred (by
    intro h0'; exact (Finset.mem_erase.mp hi).1 h0')) ?_ ?_ ?_
  · intro i hi
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    cases i using Fin.cases with
    | zero => exact absurd rfl hne
    | succ j => simpa using hmem
  · intro i₁ hi₁ i₂ hi₂ heq
    cases i₁ using Fin.cases with
    | zero => exact absurd rfl (Finset.mem_erase.mp hi₁).1
    | succ j₁ =>
      cases i₂ using Fin.cases with
      | zero => exact absurd rfl (Finset.mem_erase.mp hi₂).1
      | succ j₂ => simpa using congrArg Fin.succ heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, ?_⟩, rfl⟩
    simpa using hj

private lemma relIndepSquare_measurePreserving_prod {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (R : Y ≃ᵐ Y) (hR : MeasurePreserving R ν ν) :
    MeasurePreserving (R.prodCongr R)
      (relIndepSquare ν (MeasurableSpace.invariants (R : Y → Y)) (invariants_le_ambient _))
      (relIndepSquare ν (MeasurableSpace.invariants (R : Y → Y)) (invariants_le_ambient _)) := by
  let mS : SubSigma Y := ⟨MeasurableSpace.invariants (R : Y → Y), invariants_le_ambient _⟩
  let μsq := relIndepSquare ν mS.ms mS.le
  haveI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure ν mS.ms mS.le
  refine ⟨(R.prodCongr R).measurable, ?_⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (R.prodCongr R).measurable (hs.prod ht)]
  have hpre : (R.prodCongr R) ⁻¹' (s ×ˢ t) = (R ⁻¹' s) ×ˢ (R ⁻¹' t) := rfl
  rw [hpre]
  let κ : @Kernel Y Y mS.ms mY := @condExpKernel Y mY _ ν _ mS.ms
  have hκ_prob : ∀ y, IsProbabilityMeasure (κ y) :=
    (@ProbabilityTheory.instIsMarkovKernelCondExpKernel Y mS.ms mY _ ν _).isProbabilityMeasure
  have hrect : ∀ (A B : Set Y), MeasurableSet A → MeasurableSet B →
      μsq (A ×ˢ B) = ∫⁻ y, κ y A * κ y B ∂(ν.trim mS.le) := by
    intro A B hA hB
    change ((κ ×ₖ κ) ∘ₘ (ν.trim mS.le)) (A ×ˢ B) = _
    rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _)]
    refine lintegral_congr fun y => ?_
    haveI := hκ_prob y
    rw [Kernel.prod_apply, Measure.prod_prod]
  rw [hrect (R ⁻¹' s) (R ⁻¹' t) (R.measurable hs) (R.measurable ht), hrect s t hs ht]
  have hκ_inv : ∀ (A : Set Y), MeasurableSet A →
      (fun y => κ y (R ⁻¹' A)) =ᵐ[ν.trim mS.le] (fun y => κ y A) := by
    intro A hA
    have h1 : ∀ᵐ y ∂ν, (κ y (R ⁻¹' A)).toReal = (ν[(R ⁻¹' A).indicator (fun _ => (1 : ℝ)) | mS.ms]) y := by
      have hce := condExp_ae_eq_integral_condExpKernel (μ := ν) mS.le
        (integrable_const (1 : ℝ) |>.indicator (R.measurable hA))
      filter_upwards [hce] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) (R.measurable hA)]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have h2 : ∀ᵐ y ∂ν, (κ y A).toReal = (ν[A.indicator (fun _ => (1 : ℝ)) | mS.ms]) y := by
      have hce := condExp_ae_eq_integral_condExpKernel (μ := ν) mS.le
        (integrable_const (1 : ℝ) |>.indicator hA)
      filter_upwards [hce] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) hA]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have hce_eq : ν[(R ⁻¹' A).indicator (fun _ => (1 : ℝ)) | mS.ms] =ᵐ[ν]
        ν[A.indicator (fun _ => (1 : ℝ)) | mS.ms] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq mS.le
        ((integrable_const (1 : ℝ)).indicator hA)
        (fun _ _ _ => integrable_condExp.integrableOn) ?_
        stronglyMeasurable_condExp.aestronglyMeasurable
      intro S hS _
      rw [setIntegral_condExp mS.le ((integrable_const (1 : ℝ)).indicator (R.measurable hA)) hS]
      have hSm : MeasurableSet S := mS.le S hS
      have hSinv : R ⁻¹' S = S := hS.2
      rw [setIntegral_indicator (R.measurable hA), setIntegral_indicator hA,
        setIntegral_const, setIntegral_const]
      congr 1
      have : S ∩ R ⁻¹' A = R ⁻¹' (S ∩ A) := by rw [Set.preimage_inter, hSinv]
      simp only [Measure.real, this, hR.measure_preimage (hSm.inter hA).nullMeasurableSet]
    have hae_ν : (fun y => κ y (R ⁻¹' A)) =ᵐ[ν] (fun y => κ y A) := by
      filter_upwards [h1, h2, hce_eq] with y hy1 hy2 hy3
      haveI := hκ_prob y
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (by rw [hy1, hy2, hy3])
    have hmeas1 : Measurable[mS.ms] (fun y => κ y (R ⁻¹' A)) := Kernel.measurable_coe κ (R.measurable hA)
    have hmeas2 : Measurable[mS.ms] (fun y => κ y A) := Kernel.measurable_coe κ hA
    rw [Filter.EventuallyEq, ae_iff] at hae_ν ⊢
    have hset : MeasurableSet[mS.ms] {y | ¬κ y (R ⁻¹' A) = κ y A} :=
      (measurableSet_eq_fun hmeas1 hmeas2).compl
    rw [trim_measurableSet_eq mS.le hset]
    exact hae_ν
  refine lintegral_congr_ae ?_
  filter_upwards [hκ_inv s hs, hκ_inv t ht] with y hys hyt
  rw [hys, hyt]

private lemma cubeMeasure_measurePreserving {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    ∀ k : ℕ, MeasurePreserving (cubeShift T k) (cubeMeasure μ T k) (cubeMeasure μ T k)
  | 0 => by
    change MeasurePreserving (cubeShift T 0) (μ.map fun x _ => x) (μ.map fun x _ => x)
    have hf : Measurable (fun (x : X) (_ : Cube 0) => x) := Measurable.of_eval fun _ => measurable_id
    refine ⟨(cubeShift T 0).measurable, ?_⟩
    rw [Measure.map_map (cubeShift T 0).measurable hf]
    have hcomp : (cubeShift T 0 : (Cube 0 → X) → (Cube 0 → X)) ∘ (fun x _ => x) =
        (fun x _ => x) ∘ T := by funext x v; rfl
    rw [hcomp, ← Measure.map_map hf hT.measurable, hT.map_eq]
  | k + 1 => by
    have ih := cubeMeasure_measurePreserving μ T hT k
    have hsq := relIndepSquare_measurePreserving_prod (cubeShift T k) ih
    let e := cubeSplitEquiv X k
    have hcomm : (cubeShift T (k + 1) : (Cube (k + 1) → X) → (Cube (k + 1) → X)) ∘ e =
        e ∘ ((cubeShift T k).prodCongr (cubeShift T k)) := by
      funext ⟨c₀, c₁⟩ v
      change T (if v 0 then c₁ (v ∘ Fin.succ) else c₀ (v ∘ Fin.succ)) =
        if v 0 then T (c₁ (v ∘ Fin.succ)) else T (c₀ (v ∘ Fin.succ))
      cases v 0 <;> rfl
    refine ⟨(cubeShift T (k + 1)).measurable, ?_⟩
    change ((relIndepSquare (cubeMeasure μ T k) _ _).map e).map (cubeShift T (k + 1)) =
      (relIndepSquare (cubeMeasure μ T k) _ _).map e
    rw [Measure.map_map (cubeShift T (k + 1)).measurable e.measurable, hcomm,
      ← Measure.map_map e.measurable ((cubeShift T k).prodCongr (cubeShift T k)).measurable,
      hsq.map_eq]

private lemma integral_comp_kernel_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : β → ℂ) (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, (∫ y, f y ∂(κ x)) ∂μ := by
  have hcomp : κ ∘ₘ μ = (μ ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd μ κ).symm
  have hf' : Integrable (fun q : α × β => f q.2) (μ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hf.1).mpr hf
  rw [hcomp, integral_map measurable_snd.aemeasurable (by rw [← hcomp]; exact hf.1),
    Measure.integral_compProd hf']

private lemma integral_relIndepSquare_mul_conj {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (mS : SubSigma Y)
    (Φ : Y → ℂ) (hΦm : Measurable Φ) (hΦ1 : ∀ y, ‖Φ y‖ ≤ 1) :
    ∫ p, Φ p.1 * conj (Φ p.2) ∂(relIndepSquare ν mS.ms mS.le) =
      ∫ y, ((‖(ν[Φ | mS.ms]) y‖ ^ 2 : ℝ) : ℂ) ∂ν := by
  let κ : @Kernel Y Y mS.ms mY := @condExpKernel Y mY _ ν _ mS.ms
  have hκ_markov : @IsMarkovKernel Y Y mS.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y mS.ms mY _ ν _
  have hκ_prob : ∀ y, IsProbabilityMeasure (κ y) := hκ_markov.isProbabilityMeasure
  have hΦint : Integrable Φ ν :=
    (integrable_const (1 : ℝ)).mono' hΦm.aestronglyMeasurable (Eventually.of_forall hΦ1)
  have hprod_meas : Measurable (fun p : Y × Y => Φ p.1 * conj (Φ p.2)) :=
    (hΦm.comp measurable_fst).mul ((Complex.continuous_conj.measurable.comp hΦm).comp measurable_snd)
  have hprod_bd : ∀ p : Y × Y, ‖Φ p.1 * conj (Φ p.2)‖ ≤ 1 := fun p => by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [hΦ1 p.1, hΦ1 p.2, norm_nonneg (Φ p.1), norm_nonneg (Φ p.2)]
  haveI : IsProbabilityMeasure (relIndepSquare ν mS.ms mS.le) :=
    relIndepSquare_isProbabilityMeasure ν mS.ms mS.le
  have hprod_int : Integrable (fun p : Y × Y => Φ p.1 * conj (Φ p.2)) (relIndepSquare ν mS.ms mS.le) :=
    (integrable_const (1 : ℝ)).mono' hprod_meas.aestronglyMeasurable (Eventually.of_forall hprod_bd)
  have htrim_fin : @IsFiniteMeasure Y mS.ms (ν.trim mS.le) := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq mS.le (@MeasurableSet.univ Y mS.ms), measure_univ]
    exact ENNReal.one_lt_top
  change ∫ p, Φ p.1 * conj (Φ p.2) ∂((κ ×ₖ κ) ∘ₘ (ν.trim mS.le)) = _
  rw [@integral_comp_kernel_measure Y (Y × Y) mS.ms (mY.prod mY) (ν.trim mS.le) htrim_fin
    (κ ×ₖ κ) _ (fun p => Φ p.1 * conj (Φ p.2)) hprod_int]
  have hinner : ∀ y : Y,
      ∫ p, Φ p.1 * conj (Φ p.2) ∂((κ ×ₖ κ) y) =
        (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) := by
    intro y
    haveI := hκ_prob y
    rw [Kernel.prod_apply, integral_prod_mul (f := Φ) (g := fun y₂ => conj (Φ y₂)),
      integral_conj]
  simp_rw [hinner]
  have hκ_sm : StronglyMeasurable[mS.ms] (fun y => ∫ y₁, Φ y₁ ∂(κ y)) :=
    hΦm.stronglyMeasurable.integral_kernel
  have htrim_eq : ∫ y, (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) ∂(ν.trim mS.le) =
      ∫ y, (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) ∂ν :=
    (integral_trim mS.le (f := fun y => (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)))
      (hκ_sm.mul (Complex.continuous_conj.comp_stronglyMeasurable hκ_sm))).symm
  rw [htrim_eq]
  have hce := condExp_ae_eq_integral_condExpKernel mS.le hΦint
  refine integral_congr_ae ?_
  filter_upwards [hce] with y hy
  rw [← hy, Complex.mul_conj']
  push_cast; rfl

private lemma tendsto_cesaro_corr_condExp {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y) (hR : MeasurePreserving R ν ν)
    (Φ : Y → ℂ) (hΦm : Measurable Φ) (hΦ1 : ∀ y, ‖Φ y‖ ≤ 1) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ∫ y, Φ y * conj (Φ (R^[h] y)) ∂ν))
      atTop (𝓝 (∫ y, ((‖(ν[Φ | MeasurableSpace.invariants (R : Y → Y)]) y‖ ^ 2 : ℝ) : ℂ) ∂ν)) := by
  let mS : SubSigma Y := ⟨MeasurableSpace.invariants (R : Y → Y), invariants_le_ambient _⟩
  have hinv_eq : StatLean.TimeSeries.invariantSigma (R : Y → Y) = mS.ms := rfl
  have hre_int : Integrable (fun y => (Φ y).re) ν :=
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_re.measurable.comp hΦm).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using (Complex.abs_re_le_norm (Φ y)).trans (hΦ1 y))
  have him_int : Integrable (fun y => (Φ y).im) ν :=
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_im.measurable.comp hΦm).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using (Complex.abs_im_le_norm (Φ y)).trans (hΦ1 y))
  have hΦint : Integrable Φ ν :=
    (integrable_const (1 : ℝ)).mono' hΦm.aestronglyMeasurable (Eventually.of_forall hΦ1)
  have hbre := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hR R.measurable hre_int
  have hbim := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hR R.measurable him_int
  have hre_ce : ν[fun y => (Φ y).re | mS.ms] =ᵐ[ν] fun y => ((ν[Φ | mS.ms]) y).re :=
    (Complex.reCLM.comp_condExp_comm hΦint).symm
  have him_ce : ν[fun y => (Φ y).im | mS.ms] =ᵐ[ν] fun y => ((ν[Φ | mS.ms]) y).im :=
    (Complex.imCLM.comp_condExp_comm hΦint).symm
  have hae_avg : ∀ᵐ y ∂ν,
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => Φ (R^[h] y))) atTop (𝓝 ((ν[Φ | mS.ms]) y)) := by
    filter_upwards [hbre, hbim, hre_ce, him_ce] with y hre him hce_r hce_i
    rw [hinv_eq, hce_r] at hre
    rw [hinv_eq, hce_i] at him
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hlim : (((ν[Φ | mS.ms]) y).re : ℂ) + (((ν[Φ | mS.ms]) y).im : ℂ) * Complex.I = (ν[Φ | mS.ms]) y :=
      Complex.re_add_im _
    rw [hlim] at hcomb
    refine hcomb.congr fun H => ?_
    simp only [Function.comp_apply, cesaro, birkhoffAverage, birkhoffSum, smul_eq_mul]
    push_cast
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Complex.re_add_im _
  have hswap : ∀ H : ℕ,
      cesaro H (fun h : ℕ => ∫ y, Φ y * conj (Φ (R^[h] y)) ∂ν) =
        ∫ y, Φ y * conj (cesaro H (fun h : ℕ => Φ (R^[h] y))) ∂ν := by
    intro H
    unfold cesaro
    have hint_k : ∀ k ∈ Finset.range H, Integrable (fun y => Φ y * conj (Φ (R^[k] y))) ν := fun k _ =>
      (integrable_const (1 : ℝ)).mono'
        (hΦm.mul ((Complex.continuous_conj.measurable.comp hΦm).comp (R.measurable.iterate k))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (hΦ1 y) (norm_nonneg _) (hΦ1 _))
    rw [← integral_finset_sum (Finset.range H) hint_k, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdom : Tendsto (fun H : ℕ => ∫ y, Φ y * conj (cesaro H (fun h : ℕ => Φ (R^[h] y))) ∂ν)
      atTop (𝓝 (∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro H
      refine (hΦm.mul (Complex.continuous_conj.measurable.comp ?_)).aestronglyMeasurable
      unfold cesaro
      exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hΦm.comp (R.measurable.iterate k))
    · intro H
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_one₀ (hΦ1 y) (norm_nonneg _) ?_
      unfold cesaro
      by_cases hH : H = 0
      · simp [hH]
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (H : ℝ)⁻¹ * ‖∑ k ∈ Finset.range H, Φ (R^[k] y)‖
            ≤ (H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, ‖Φ (R^[k] y)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (H : ℝ)⁻¹ * ∑ _k ∈ Finset.range H, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hΦ1 _) (by positivity)
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              exact inv_mul_cancel₀ (show (H : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hH)
    · filter_upwards [hae_avg] with y hy
      exact tendsto_const_nhds.mul (Complex.continuous_conj.tendsto _ |>.comp hy)
  have heq_lim : ∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν =
      ∫ y, ((‖(ν[Φ | mS.ms]) y‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    have hce_sm : StronglyMeasurable[mS.ms] (ν[Φ | mS.ms]) := stronglyMeasurable_condExp
    have hce_bd : ∀ᵐ y ∂ν, ‖(ν[Φ | mS.ms]) y‖ ≤ 1 := by
      have h1 := norm_condExp_le (m := mS.ms) (μ := ν) Φ
      have h2 : ν[fun y => ‖Φ y‖ | mS.ms] ≤ᵐ[ν] ν[fun _ : Y => (1 : ℝ) | mS.ms] :=
        condExp_mono hΦint.norm (integrable_const 1) (Eventually.of_forall hΦ1)
      have hc : ν[fun _ : Y => (1 : ℝ) | mS.ms] = fun _ => (1 : ℝ) :=
        condExp_const mS.le (1 : ℝ)
      filter_upwards [h1, h2] with y hy1 hy2
      exact (hy1.trans hy2).trans (by rw [hc])
    have hce_conj_bd : ∀ᵐ y ∂ν, ‖conj ((ν[Φ | mS.ms]) y)‖ ≤ 1 :=
      hce_bd.mono fun y hy => by simpa [Complex.norm_conj] using hy
    have h1 : ∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν = ∫ y, conj ((ν[Φ | mS.ms]) y) * Φ y ∂ν :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    rw [h1, integral_mul_condExp_eq_complex (mS := mS)
      (Complex.continuous_conj.comp_stronglyMeasurable hce_sm) hce_conj_bd hΦint
      (Eventually.of_forall hΦ1)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Complex.conj_mul']
    push_cast; rfl
  rw [← heq_lim]
  exact hdom.congr fun H => (hswap H).symm

private abbrev DiskVal : Type := Metric.closedBall (0 : ℂ) 1
private abbrev DiskShift : Type := ℤ → DiskVal

private def diskShiftHomeo : DiskShift ≃ₜ DiskShift where
  toFun ω k := ω (k + 1)
  invFun ω k := ω (k - 1)
  left_inv ω := by funext k; simp
  right_inv ω := by funext k; simp
  continuous_toFun := continuous_pi fun k => continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k => continuous_apply (k - 1)

private lemma exists_empirical_disk_measure (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (l : ℕ) (c : (Fin l → ℤ) → ℂ)
    (hc : ∀ h : Fin l → ℤ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Cube l, conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) :
    ∃ (θ : Measure DiskShift) (_ : IsProbabilityMeasure θ),
      MeasurePreserving diskShiftHomeo.toMeasurableEquiv θ θ ∧
      ∀ h : Fin l → ℤ,
        c h = ∫ ω, (∏ v : Cube l, conjPow (boolWeight v)
          ((ω (∑ r : Fin l, if v r then h r else 0) : DiskVal) : ℂ)) ∂θ := by
  letI : MetricSpace DiskShift := TopologicalSpace.metrizableSpaceMetric DiskShift
  haveI : CompactSpace DiskShift := inferInstance
  let x₀ : DiskShift := fun k => ⟨a k, by simpa using ha k⟩
  let νN : ℕ → ProbabilityMeasure DiskShift := fun N =>
    ⟨(((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1),
        Measure.dirac ((diskShiftHomeo^[n]) x₀),
      ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        have hsum : (∑ n ∈ Finset.range (N + 1),
            Measure.dirac ((diskShiftHomeo^[n]) x₀)) Set.univ = ((N + 1 : ℕ) : ℝ≥0∞) := by
          clear * -
          induction (N + 1) with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Measure.add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ]
            simp
        rw [hsum]
        exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩⟩
  obtain ⟨θp, _, φ, hφ_mono, hφ_tendsto⟩ := isCompact_univ.tendsto_subseq (fun N => Set.mem_univ (νN N))
  let θ : Measure DiskShift := (θp : Measure DiskShift)
  haveI : IsProbabilityMeasure θ := θp.prop
  have hint_νN : ∀ (N : ℕ) (f : C(DiskShift, ℂ)),
      ∫ ω, f ω ∂(νN N : Measure DiskShift) =
        cesaro (N + 1) (fun n : ℕ => f ((diskShiftHomeo^[n]) x₀)) := by
    intro N f
    have hsum_int : ∀ (m : ℕ),
        ∫ ω, f ω ∂(∑ n ∈ Finset.range m, Measure.dirac ((diskShiftHomeo^[n]) x₀)) =
          ∑ n ∈ Finset.range m, f ((diskShiftHomeo^[n]) x₀) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hd : Integrable f (Measure.dirac ((diskShiftHomeo^[m]) x₀)) :=
          integrable_dirac enorm_lt_top
        have h1 : Integrable f (∑ n ∈ Finset.range m, Measure.dirac ((diskShiftHomeo^[n]) x₀)) := by
          clear ih hd
          induction m with
          | zero => simp [integrable_zero_measure]
          | succ m ih' =>
            rw [Finset.sum_range_succ]
            exact ih'.add_measure (integrable_dirac enorm_lt_top)
        rw [integral_add_measure h1 hd, ih, integral_dirac]
    change ∫ ω, f ω ∂((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) •
      ∑ n ∈ Finset.range (N + 1), Measure.dirac ((diskShiftHomeo^[n]) x₀)) = _
    rw [integral_smul_measure, hsum_int (N + 1)]
    unfold cesaro
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
    push_cast; rfl
  have htendsto_C : ∀ f : C(DiskShift, ℂ),
      Tendsto (fun k => ∫ ω, f ω ∂(νN (φ k) : Measure DiskShift)) atTop (𝓝 (∫ ω, f ω ∂θ)) := by
    intro f
    let fre : BoundedContinuousFunction DiskShift ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => (f ω).re, Complex.continuous_re.comp f.continuous⟩
    let fim : BoundedContinuousFunction DiskShift ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => (f ω).im, Complex.continuous_im.comp f.continuous⟩
    have hre := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fre
    have him := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fim
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hIntC : ∀ (μ : Measure DiskShift) [IsProbabilityMeasure μ],
        ((∫ ω, fre ω ∂μ : ℝ) : ℂ) + ((∫ ω, fim ω ∂μ : ℝ) : ℂ) * Complex.I = ∫ ω, f ω ∂μ := by
      intro μ _
      have hint : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hr : ∫ ω, fre ω ∂μ = (∫ ω, f ω ∂μ).re := Complex.reCLM.integral_comp_comm hint
      have hi : ∫ ω, fim ω ∂μ = (∫ ω, f ω ∂μ).im := Complex.imCLM.integral_comp_comm hint
      rw [hr, hi]
      exact Complex.re_add_im _
    rw [hIntC θ] at hcomb
    exact hcomb.congr fun k => hIntC (νN (φ k) : Measure DiskShift)
  have hiter_eval : ∀ (n : ℕ) (k : ℤ), ((diskShiftHomeo^[n]) x₀ k : ℂ) = a ((n : ℤ) + k) := by
    intro n
    induction n with
    | zero => intro k; simp [x₀]
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply']
      change ((diskShiftHomeo^[n]) x₀ (k + 1) : ℂ) = a (((n + 1 : ℕ) : ℤ) + k)
      rw [ih (k + 1)]
      congr 1; push_cast; ring
  have hmp : MeasurePreserving diskShiftHomeo.toMeasurableEquiv θ θ := by
    refine ⟨diskShiftHomeo.continuous.measurable, ?_⟩
    haveI : IsProbabilityMeasure (θ.map diskShiftHomeo) := isProb_map diskShiftHomeo.continuous.measurable
    let θS : ProbabilityMeasure DiskShift := ⟨θ.map diskShiftHomeo, inferInstance⟩
    have heq : θS = θp := by
      have ht : Tendsto (fun _ : ℕ => θS) atTop (𝓝 θp) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
          have hf_eq : ∫ ω, f ω ∂(θS : Measure DiskShift) = ∫ ω, f ω ∂θ := by
            change ∫ ω, f ω ∂(θ.map diskShiftHomeo) = ∫ ω, f ω ∂θ
            rw [integral_map diskShiftHomeo.continuous.measurable.aemeasurable
              f.continuous.aestronglyMeasurable]
            let fC : C(DiskShift, ℂ) := ⟨fun ω => (f ω : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
            let fSC : C(DiskShift, ℂ) := ⟨fun ω => (f (diskShiftHomeo ω) : ℂ),
              Complex.continuous_ofReal.comp (f.continuous.comp diskShiftHomeo.continuous)⟩
            have hdiff0 : Tendsto (fun k => ∫ ω, fSC ω ∂(νN (φ k) : Measure DiskShift) -
                ∫ ω, fC ω ∂(νN (φ k) : Measure DiskShift)) atTop (𝓝 0) := by
              have htel : ∀ N : ℕ,
                  ∫ ω, fSC ω ∂(νN N : Measure DiskShift) - ∫ ω, fC ω ∂(νN N : Measure DiskShift) =
                    (((N + 1 : ℕ) : ℂ)⁻¹) * (fC ((diskShiftHomeo^[N + 1]) x₀) - fC x₀) := by
                intro N
                rw [hint_νN N fSC, hint_νN N fC]
                unfold cesaro
                rw [← mul_sub, ← Finset.sum_sub_distrib]
                congr 1
                have hsh : ∀ n : ℕ, fSC ((diskShiftHomeo^[n]) x₀) = fC ((diskShiftHomeo^[n + 1]) x₀) := by
                  intro n; simp [fSC, fC, Function.iterate_succ_apply']
                simp_rw [hsh]
                exact Finset.sum_range_sub (fun n => fC ((diskShiftHomeo^[n]) x₀)) (N + 1)
              have hbd : ∀ N : ℕ, ‖∫ ω, fSC ω ∂(νN N : Measure DiskShift) -
                  ∫ ω, fC ω ∂(νN N : Measure DiskShift)‖ ≤ 2 * ‖f‖ / ((N : ℝ) + 1) := by
                intro N
                rw [htel N, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul,
                  show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc ‖fC ((diskShiftHomeo^[N + 1]) x₀) - fC x₀‖
                    ≤ ‖fC ((diskShiftHomeo^[N + 1]) x₀)‖ + ‖fC x₀‖ := norm_sub_le _ _
                  _ ≤ ‖f‖ + ‖f‖ := by
                      gcongr <;> simpa [fC] using f.norm_coe_le_norm _
                  _ = 2 * ‖f‖ := by ring
              have h0 : Tendsto (fun N : ℕ => 2 * ‖f‖ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              exact squeeze_zero_norm (fun k => hbd (φ k)) (h0.comp hφ_mono.tendsto_atTop)
            have hdiff_lim := (htendsto_C fSC).sub (htendsto_C fC)
            have hCeq : ∫ ω, fSC ω ∂θ = ∫ ω, fC ω ∂θ := sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0)
            have h1 : ∫ ω, fSC ω ∂θ = ((∫ ω, f (diskShiftHomeo ω) ∂θ : ℝ) : ℂ) := integral_ofReal
            have h2 : ∫ ω, fC ω ∂θ = ((∫ ω, f ω ∂θ : ℝ) : ℂ) := integral_ofReal
            exact Complex.ofReal_injective (by rw [← h1, ← h2, hCeq])
          rw [hf_eq]
          exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds ht
    exact congrArg Subtype.val heq
  refine ⟨θ, inferInstance, hmp, fun h => ?_⟩
  let Fh : C(DiskShift, ℂ) :=
    ⟨fun ω => ∏ v : Cube l, conjPow (boolWeight v)
        ((ω (∑ r : Fin l, if v r then h r else 0) : DiskVal) : ℂ),
      continuous_finsetProd _ fun v _ => by
        unfold conjPow
        split_ifs
        · exact continuous_subtype_val.comp (continuous_apply _)
        · exact Complex.continuous_conj.comp (continuous_subtype_val.comp (continuous_apply _))⟩
  have h1 := htendsto_C Fh
  have h2 : Tendsto (fun k => ∫ ω, Fh ω ∂(νN (φ k) : Measure DiskShift)) atTop (𝓝 (c h)) := by
    have hshift : Tendsto (fun N => cesaro (N + 1) (fun n : ℕ =>
        ∏ v : Cube l, conjPow (boolWeight v) (a ((n : ℤ) + ∑ r : Fin l, if v r then h r else 0))))
        atTop (𝓝 (c h)) := (hc h).comp (tendsto_add_atTop_nat 1)
    refine (hshift.comp hφ_mono.tendsto_atTop).congr fun k => ?_
    rw [hint_νN (φ k) Fh]
    unfold cesaro
    refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun v _ => ?_)
    simp only [Fh, ContinuousMap.coe_mk, hiter_eval]
  exact tendsto_nhds_unique h2 h1

/-- **Iterated Cesàro cube limits**: for any `1`-bounded sequence `a : ℤ → ℂ` and `l ≥ 2` whose
`l`-cube correlations `c : (Fin l → ℤ) → ℂ` all exist, the `l`-fold iterated Cesàro averages of
`c` exist sequentially, stay `1`-bounded, and terminate at a real nonnegative number `L ≥ 0`; if
`L = 0`, then `IteratedCesaroZero l c`. -/
private lemma exists_iterated_cesaro_cube_limits (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (l : ℕ) (hl : 2 ≤ l) (c : (Fin l → ℤ) → ℂ)
    (hc : ∀ h : Fin l → ℤ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Cube l, conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) :
    ∃ (val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ),
      (∀ h : Fin l → ℤ, val 0 (Nat.zero_le l) h = c h) ∧
      (∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ), ‖val k hk tail‖ ≤ 1) ∧
      (∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          val k (Nat.le_of_lt hk)
            (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
          atTop (𝓝 (val (k + 1) hk tail))) ∧
      0 ≤ (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∧
      (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).im = 0 := by
  obtain ⟨θ, _, hθ_mp, hθ_c⟩ := exists_empirical_disk_measure a ha l c hc
  let σ : DiskShift ≃ᵐ DiskShift := diskShiftHomeo.toMeasurableEquiv
  let ψ : ∀ m : ℕ, (Fin m → ℤ) → DiskShift → ℂ := fun m tail ω =>
    ∏ u : Cube m, conjPow (boolWeight u)
      ((ω (∑ r : Fin m, if u r then tail r else 0) : DiskVal) : ℂ)
  have hψ_meas : ∀ m tail, Measurable (ψ m tail) := fun m tail =>
    Finset.measurable_prod _ fun u _ => by
      unfold conjPow; split_ifs
      · exact continuous_subtype_val.measurable.comp (measurable_pi_apply _)
      · exact Complex.continuous_conj.measurable.comp
          (continuous_subtype_val.measurable.comp (measurable_pi_apply _))
  have hprod_le_one : ∀ {ι : Type} (s : Finset ι) (u : ι → ℝ),
      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, u i ≤ 1) → ∏ i ∈ s, u i ≤ 1 := by
    intro ι s u h0 h1
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0a := h0 a (Finset.mem_insert_self a s)
      have h1a := h1 a (Finset.mem_insert_self a s)
      have h0s : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1s : ∏ i ∈ s, u i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith
  have hψ_bd : ∀ m tail ω, ‖ψ m tail ω‖ ≤ 1 := fun m tail ω => by
    rw [norm_prod]
    exact hprod_le_one (Finset.univ : Finset (Cube m))
      (fun u => ‖conjPow (boolWeight u) ((ω (∑ r : Fin m, if u r then tail r else 0) : DiskVal) : ℂ)‖)
      (fun _ _ => norm_nonneg _) fun u _ => by
        rw [norm_conjPow]; exact mem_closedBall_zero_iff.mp (ω _).2
  let cubeEval : ∀ k m : ℕ, (Fin m → ℤ) → (Cube k → DiskShift) → ℂ := fun k m tail w =>
    ∏ v : Cube k, conjPow (boolWeight v) (ψ m tail (w v))
  have hcubeEval_meas : ∀ k m tail, Measurable (cubeEval k m tail) := fun k m tail =>
    Finset.measurable_prod _ fun v _ => by
      unfold conjPow; split_ifs
      · exact (hψ_meas m tail).comp (measurable_pi_apply v)
      · exact Complex.continuous_conj.measurable.comp ((hψ_meas m tail).comp (measurable_pi_apply v))
  have hcubeEval_bd : ∀ k m tail w, ‖cubeEval k m tail w‖ ≤ 1 := fun k m tail w => by
    rw [norm_prod]
    exact hprod_le_one (Finset.univ : Finset (Cube k))
      (fun v => ‖conjPow (boolWeight v) (ψ m tail (w v))‖)
      (fun _ _ => norm_nonneg _) fun v _ => by
        rw [norm_conjPow]; exact hψ_bd m tail (w v)
  let val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ := fun k _ tail =>
    ∫ w, cubeEval k (l - k) tail w ∂(cubeMeasure θ σ k)
  refine ⟨val, ?_, ?_, ?_, ?_, ?_⟩
  · -- `val 0 = c`
    intro h
    have hconst_meas : Measurable (fun (x : DiskShift) (_ : Cube 0) => x) :=
      Measurable.of_eval fun _ => measurable_id
    change ∫ w, cubeEval 0 l h w ∂(θ.map (fun (x : DiskShift) (_ : Cube 0) => x)) = c h
    rw [integral_map hconst_meas.aemeasurable (hcubeEval_meas 0 l h).aestronglyMeasurable, hθ_c h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [cubeEval, boolWeight, conjPow, ψ]
  · -- `‖val k hk tail‖ ≤ 1`
    intro k hk tail
    calc ‖val k hk tail‖
        ≤ ∫ w, ‖cubeEval k (l - k) tail w‖ ∂(cubeMeasure θ σ k) := norm_integral_le_integral_norm _
      _ ≤ ∫ _w, (1 : ℝ) ∂(cubeMeasure θ σ k) :=
          integral_mono
            ((integrable_const (1 : ℝ)).mono' (hcubeEval_meas k (l - k) tail).norm.aestronglyMeasurable
              (Eventually.of_forall fun w => by simp [hcubeEval_bd k (l - k) tail w]))
            (integrable_const 1)
            (fun w => hcubeEval_bd k (l - k) tail w)
      _ = 1 := by simp
  · -- `val k → val (k + 1)` via `tendsto_cesaro_corr_condExp` and `integral_relIndepSquare_mul_conj`
    intro k hk tail
    let m' : ℕ := l - (k + 1)
    have hmk : l - k = m' + 1 := by omega
    let Φ : (Cube k → DiskShift) → ℂ := cubeEval k m' tail
    have hΦm : Measurable Φ := hcubeEval_meas k m' tail
    have hΦ1 : ∀ w, ‖Φ w‖ ≤ 1 := hcubeEval_bd k m' tail
    have hmpk := cubeMeasure_measurePreserving θ σ hθ_mp k
    have ht := tendsto_cesaro_corr_condExp (cubeMeasure θ σ k) (cubeShift σ k) hmpk Φ hΦm hΦ1
    have hlim_eq :
        ∫ y, ((‖((cubeMeasure θ σ k)[Φ | MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2 : ℝ) : ℂ) ∂(cubeMeasure θ σ k) =
          val (k + 1) hk tail := by
      rw [← integral_relIndepSquare_mul_conj (cubeMeasure θ σ k) ⟨_, invariants_le_ambient _⟩ Φ hΦm hΦ1]
      change ∫ p, Φ p.1 * conj (Φ p.2) ∂(relIndepSquare (cubeMeasure θ σ k) _ _) =
        ∫ w, cubeEval (k + 1) m' tail w ∂((relIndepSquare (cubeMeasure θ σ k) _ _).map (cubeSplitEquiv DiskShift k))
      rw [integral_map (cubeSplitEquiv DiskShift k).measurable.aemeasurable
        (hcubeEval_meas (k + 1) m' tail).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ⟨w₀, w₁⟩ => ?_)
      -- Split `Cube (k + 1)` into `v 0 = false` (`w₀`) and `v 0 = true` (`w₁`)
      dsimp only [Φ, cubeEval]
      have hsplit : (∏ v : Cube (k + 1), conjPow (boolWeight v) (ψ m' tail (cubeSplitEquiv DiskShift k (w₀, w₁) v))) =
          (∏ v : Cube k, conjPow (boolWeight (Fin.cons false v)) (ψ m' tail (w₀ v))) *
          (∏ v : Cube k, conjPow (boolWeight (Fin.cons true v)) (ψ m' tail (w₁ v))) := by
        let e : Bool × Cube k ≃ Cube (k + 1) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun v => (v 0, v ∘ Fin.succ)
            left_inv := fun ⟨b, v⟩ => by ext <;> simp
            right_inv := fun v => by
              funext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.prod_equiv e (fun p => conjPow (boolWeight (e p)) (ψ m' tail (cubeSplitEquiv DiskShift k (w₀, w₁) (e p))))
          (fun v => conjPow (boolWeight v) (ψ m' tail (cubeSplitEquiv DiskShift k (w₀, w₁) v))) (fun _ => rfl)]
        rw [Fintype.prod_prod_type, Fintype.prod_bool]
        simp [e, cubeSplitEquiv, mul_comm]
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [boolWeight_cons_false]
      · rw [map_prod]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [boolWeight_cons_true, conjPow_succ]
    rw [hlim_eq] at ht
    refine ht.congr fun H => ?_
    unfold cesaro
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    -- Show `Φ w * conj (Φ ((cubeShift σ k)^[h] w)) = cubeEval k (l - k) (cons h tail) w`
    dsimp only [Φ, cubeEval]
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← conjPow_conj, ← conjPow_mul]
    congr 1
    -- Show `ψ m' tail (w v) * conj (ψ m' tail ((cubeShift σ k)^[h] w v)) = ψ (l - k) (cons h tail) (w v)`
    have hshift_w : ((cubeShift σ k)^[h] w) v = (diskShiftHomeo^[h]) (w v) := by
      clear * -
      induction h with
      | zero => rfl
      | succ h ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change diskShiftHomeo (((cubeShift σ k)^[h] w) v) = _
        rw [ih]
    have hshift_eval : ∀ (ω : DiskShift) (n : ℕ) (z : ℤ),
        ((diskShiftHomeo^[n]) ω z : ℂ) = (ω ((n : ℤ) + z) : ℂ) := by
      intro ω n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply']
        change ((diskShiftHomeo^[n]) ω (z + 1) : ℂ) = (ω (((n + 1 : ℕ) : ℤ) + z) : ℂ)
        rw [ih (z + 1)]
        congr 2; push_cast; ring
    rw [hshift_w]
    dsimp only [ψ]
    let e : Bool × Cube m' ≃ Cube (l - k) :=
      { toFun := fun p i => Fin.cons (α := fun _ => Bool) p.1 p.2 (i.cast hmk)
        invFun := fun u => (u (Fin.cast hmk.symm 0), fun j => u (Fin.cast hmk.symm j.succ))
        left_inv := fun ⟨b, u⟩ => by
          refine Prod.ext ?_ ?_
          · simp
          · funext j; simp
        right_inv := fun u => by
          funext i
          have hcast : ∀ j : Fin (m' + 1),
              Fin.cons (α := fun _ => Bool) (u (Fin.cast hmk.symm 0))
                (fun r => u (Fin.cast hmk.symm r.succ)) j = u (Fin.cast hmk.symm j) := by
            intro j
            refine Fin.cases ?_ ?_ j <;> simp
          dsimp only
          rw [hcast (i.cast hmk)]
          simp }
    rw [← Fintype.prod_equiv e
      (fun p => conjPow (boolWeight (e p)) ((w v (∑ r : Fin (l - k), if e p r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) : DiskVal) : ℂ))
      (fun u => conjPow (boolWeight u) ((w v (∑ r : Fin (l - k), if u r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) : DiskVal) : ℂ))
      (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, map_prod]
    conv_rhs => rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun u _ => ?_
      have hbw : boolWeight (e (false, u)) = boolWeight u := by
        have h1 : boolWeight (e (false, u)) = boolWeight (Fin.cons (α := fun _ => Bool) false u) := by
          unfold boolWeight
          refine Finset.card_bij (fun r _ => r.cast hmk) ?_ ?_ ?_
          · intro r hr; simpa [e] using hr
          · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
          · intro j hj; exact ⟨j.cast hmk.symm, by simpa [e] using hj, by ext; simp⟩
        rw [h1, boolWeight_cons_false]
      have hsum : (∑ r : Fin (l - k), if e (false, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) =
          ∑ r : Fin m', if u r then tail r else 0 := by
        rw [Fintype.sum_equiv (finCongr hmk)
          (fun r => if e (false, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0)
          (fun j => if Fin.cons (α := fun _ => Bool) false u j then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail j else 0)
          (fun r => by simp [e])]
        rw [Fin.sum_univ_succ]; simp
      rw [hbw, hsum]
    · refine Finset.prod_congr rfl fun u _ => ?_
      have hbw : boolWeight (e (true, u)) = boolWeight u + 1 := by
        have h1 : boolWeight (e (true, u)) = boolWeight (Fin.cons (α := fun _ => Bool) true u) := by
          unfold boolWeight
          refine Finset.card_bij (fun r _ => r.cast hmk) ?_ ?_ ?_
          · intro r hr; simpa [e] using hr
          · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
          · intro j hj; exact ⟨j.cast hmk.symm, by simpa [e] using hj, by ext; simp⟩
        rw [h1, boolWeight_cons_true]
      have hsum : (∑ r : Fin (l - k), if e (true, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) =
          (h : ℤ) + ∑ r : Fin m', if u r then tail r else 0 := by
        rw [Fintype.sum_equiv (finCongr hmk)
          (fun r => if e (true, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0)
          (fun j => if Fin.cons (α := fun _ => Bool) true u j then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail j else 0)
          (fun r => by simp [e])]
        rw [Fin.sum_univ_succ]; simp
      rw [hbw, conjPow_succ, hsum, hshift_eval]
  · -- `0 ≤ (val l le_rfl ...).re`
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    subst hk
    have hval_eq0 : val (k + 1) le_rfl (fun i => (i.cast (Nat.sub_self (k + 1))).elim0) =
        ∫ w, cubeEval (k + 1) 0 Fin.elim0 w ∂(cubeMeasure θ σ (k + 1)) := by
      have haux : ∀ (m : ℕ) (_ : m = 0) (f : Fin m → ℤ),
          cubeEval (k + 1) m f = cubeEval (k + 1) 0 Fin.elim0 := by
        rintro _ rfl f; congr 1; funext i; exact i.elim0
      dsimp only [val]
      rw [haux _ (Nat.sub_self (k + 1)) _]
    have hval : val (k + 1) le_rfl (fun i => (i.cast (Nat.sub_self (k + 1))).elim0) =
        ∫ y, ((‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
          MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2 : ℝ) : ℂ)
          ∂(cubeMeasure θ σ k) := by
      rw [hval_eq0, ← integral_relIndepSquare_mul_conj (cubeMeasure θ σ k) ⟨_, invariants_le_ambient _⟩
        (cubeEval k 0 Fin.elim0) (hcubeEval_meas k 0 Fin.elim0) (hcubeEval_bd k 0 Fin.elim0)]
      change ∫ w, cubeEval (k + 1) 0 Fin.elim0 w
          ∂((relIndepSquare (cubeMeasure θ σ k) _ _).map (cubeSplitEquiv DiskShift k)) = _
      rw [integral_map (cubeSplitEquiv DiskShift k).measurable.aemeasurable
        (hcubeEval_meas (k + 1) 0 Fin.elim0).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ⟨w₀, w₁⟩ => ?_)
      dsimp only [cubeEval]
      let e : Bool × Cube k ≃ Cube (k + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun v => (v 0, v ∘ Fin.succ)
          left_inv := fun ⟨b, v⟩ => by ext <;> simp
          right_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.prod_equiv e
        (fun p => conjPow (boolWeight (e p)) (ψ 0 Fin.elim0 (cubeSplitEquiv DiskShift k (w₀, w₁) (e p))))
        (fun v => conjPow (boolWeight v) (ψ 0 Fin.elim0 (cubeSplitEquiv DiskShift k (w₀, w₁) v))) (fun _ => rfl)]
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, boolWeight_cons_false]
      · refine Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, boolWeight_cons_true, conjPow_succ]
    have hof : ∫ y, ((‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2 : ℝ) : ℂ)
        ∂(cubeMeasure θ σ k) =
      ((∫ y, ‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2
        ∂(cubeMeasure θ σ k) : ℝ) : ℂ) := integral_ofReal
    rw [hval, hof, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _
  · -- `(val l le_rfl ...).im = 0`
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    subst hk
    have hval_eq0 : val (k + 1) le_rfl (fun i => (i.cast (Nat.sub_self (k + 1))).elim0) =
        ∫ w, cubeEval (k + 1) 0 Fin.elim0 w ∂(cubeMeasure θ σ (k + 1)) := by
      have haux : ∀ (m : ℕ) (_ : m = 0) (f : Fin m → ℤ),
          cubeEval (k + 1) m f = cubeEval (k + 1) 0 Fin.elim0 := by
        rintro _ rfl f; congr 1; funext i; exact i.elim0
      dsimp only [val]
      rw [haux _ (Nat.sub_self (k + 1)) _]
    have hval : val (k + 1) le_rfl (fun i => (i.cast (Nat.sub_self (k + 1))).elim0) =
        ∫ y, ((‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
          MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2 : ℝ) : ℂ)
          ∂(cubeMeasure θ σ k) := by
      rw [hval_eq0, ← integral_relIndepSquare_mul_conj (cubeMeasure θ σ k) ⟨_, invariants_le_ambient _⟩
        (cubeEval k 0 Fin.elim0) (hcubeEval_meas k 0 Fin.elim0) (hcubeEval_bd k 0 Fin.elim0)]
      change ∫ w, cubeEval (k + 1) 0 Fin.elim0 w
          ∂((relIndepSquare (cubeMeasure θ σ k) _ _).map (cubeSplitEquiv DiskShift k)) = _
      rw [integral_map (cubeSplitEquiv DiskShift k).measurable.aemeasurable
        (hcubeEval_meas (k + 1) 0 Fin.elim0).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ⟨w₀, w₁⟩ => ?_)
      dsimp only [cubeEval]
      let e : Bool × Cube k ≃ Cube (k + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun v => (v 0, v ∘ Fin.succ)
          left_inv := fun ⟨b, v⟩ => by ext <;> simp
          right_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.prod_equiv e
        (fun p => conjPow (boolWeight (e p)) (ψ 0 Fin.elim0 (cubeSplitEquiv DiskShift k (w₀, w₁) (e p))))
        (fun v => conjPow (boolWeight v) (ψ 0 Fin.elim0 (cubeSplitEquiv DiskShift k (w₀, w₁) v))) (fun _ => rfl)]
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, boolWeight_cons_false]
      · refine Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, boolWeight_cons_true, conjPow_succ]
    have hof : ∫ y, ((‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2 : ℝ) : ℂ)
        ∂(cubeMeasure θ σ k) =
      ((∫ y, ‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → DiskShift) → (Cube k → DiskShift))]) y‖ ^ 2
        ∂(cubeMeasure θ σ k) : ℝ) : ℂ) := integral_ofReal
    rw [hval, hof, Complex.ofReal_im]

/-! ### Section 3: `thm_6_2_one_block` and `thm_6_2_propagate` -/

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) : ∏ i ∈ s, u i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have h1a := h1 a (Finset.mem_insert_self a s)
    have h0s : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∏ i ∈ s, u i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma exists_ae_bound_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h := enorm_ae_le_eLpNormEssSup f μ
  have hne : eLpNormEssSup f μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_ne_top
  filter_upwards [h] with x hx
  have h1 := ENNReal.toReal_mono hne hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
  simpa only [toReal_enorm] using h1

private lemma norm_cesaro_le_one {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ) :
    ‖cesaro N u‖ ≤ 1 := by
  unfold cesaro
  by_cases hN : N = 0
  · simp [hN]
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, u n‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖u n‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hu _) (by positivity)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)

private lemma norm_cesaro_le_real_avg (u : ℕ → ℂ) (N : ℕ) :
    ‖cesaro N u‖ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖u n‖ := by
  unfold cesaro
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private lemma uniformityPowerMod_nonneg_and_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ) (l : ℕ)
    (v : X → ℂ) (hvm : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1) :
    0 ≤ uniformityPowerMod μ T c l v ∧ uniformityPowerMod μ T c l v ≤ 1 := by
  induction l generalizing v with
  | zero => simp [uniformityPowerMod]
  | succ l ih =>
    cases l with
    | zero =>
      dsimp only [uniformityPowerMod]
      refine ⟨sq_nonneg _, ?_⟩
      have hv_mem : MemLp v 2 μ :=
        memLp_top_of_bound hvm.aestronglyMeasurable 1 (Eventually.of_forall hv1) |>.mono_exponent le_top
      have hce_le : eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ ≤ eLpNorm v 2 μ :=
        eLpNorm_condExp_le_eLpNorm v one_le_two
      have hv_le1 : eLpNorm v 2 μ ≤ 1 := by
        calc eLpNorm v 2 μ ≤ eLpNorm v ⊤ μ := eLpNorm_le_eLpNorm_of_exponent_le le_top
          _ ≤ 1 := by
              rw [eLpNorm_exponent_top hvm.aestronglyMeasurable]
              simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (Eventually.of_forall hv1)
      have hto : (eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal ≤ 1 := by
        have hle := hce_le.trans hv_le1
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ)]
    | succ l' =>
      dsimp only [uniformityPowerMod]
      have hterm : ∀ h : ℤ,
          0 ≤ uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x)) ∧
          uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x)) ≤ 1 := by
        intro h
        exact ih (fun x => v (intIter T h x) * conj (v x))
          ((hvm.comp (measurable_intIter T h)).mul (Complex.continuous_conj.measurable.comp hvm))
          (fun x => by
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_one₀ (hv1 _) (norm_nonneg _) (hv1 _))
      have havg_bounds : ∀ H : ℕ,
          0 ≤ (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1) ∧
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1) ≤ 1 := by
        intro H
        have hden : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
        refine ⟨div_nonneg (Finset.sum_nonneg fun h _ => (hterm h).1) hden.le, ?_⟩
        rw [div_le_one hden]
        have hcard : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = 2 * (H : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
          rw [this]; push_cast; ring
        calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))
            ≤ ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (1 : ℝ) :=
              Finset.sum_le_sum fun h _ => (hterm h).2
          _ = 2 * (H : ℝ) + 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun H : ℕ =>
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1)) :=
        ⟨1, eventually_map.mpr (Eventually.of_forall fun H => (havg_bounds H).2)⟩
      have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun H : ℕ =>
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1)) :=
        Filter.isCoboundedUnder_le_of_le atTop (fun H => (havg_bounds H).1)
      refine ⟨?_, ?_⟩
      · exact Filter.le_limsup_of_le hbdd_above (fun b hb => by
          obtain ⟨H, hH⟩ := (Filter.eventually_atTop.mp hb)
          exact (havg_bounds H).1.trans (hH H le_rfl))
      · exact Filter.limsup_le_of_le hbdd_below (Eventually.of_forall fun H => (havg_bounds H).2)

private lemma avg_rpow_le_rpow_avg {u : ℕ → ℝ} (hu : ∀ h, 0 ≤ u h)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {H : ℕ} (hH : 1 ≤ H) :
    (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α ≤
      ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h) ^ α := by
  have hconc := Real.concaveOn_rpow hα0 hα1
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hw0 : ∀ h ∈ Finset.range H, (0 : ℝ) ≤ (H : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hHpos.le
  have hw1 : ∑ _h ∈ Finset.range H, (H : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hHpos.ne']
  have hmem : ∀ h ∈ Finset.range H, u h ∈ Set.Ici (0 : ℝ) := fun h _ => hu h
  have hle := hconc.le_map_sum hw0 hw1 hmem
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hle

private lemma uniformityPowerMod_cesaro_step {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ)
    (r : ℕ) (hr : 1 ≤ r) (step : ℤ) (hstep : step ≠ 0)
    (v : X → ℂ) (hvm : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (w : ℕ → ℂ) (L : ℂ) (hwL : Tendsto (fun H => cesaro H w) atTop (𝓝 L))
    (hw_bd : ∀ h : ℕ, ‖w h‖ ≤
      C * (uniformityPowerMod μ T c r (fun x => v (intIter T (step * (h : ℤ)) x) * conj (v x))) ^ α) :
    ‖L‖ ≤ C * (3 * (step.natAbs : ℝ) * uniformityPowerMod μ T c (r + 1) v) ^ α := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set U := uniformityPowerMod μ T c (r' + 2) v
  have hU0 : 0 ≤ U := (uniformityPowerMod_nonneg_and_le_one μ T c (r' + 2) v hvm hv1).1
  have hstep_pos : 1 ≤ step.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hstep)
  have hstep_real : (1 : ℝ) ≤ (step.natAbs : ℝ) := by exact_mod_cast hstep_pos
  have hS_bd : ∀ M : ℕ,
      0 ≤ (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1) ∧
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1) ≤ 1 := by
    intro M
    have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    have hterm : ∀ m : ℤ,
        0 ≤ uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) ∧
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) ≤ 1 := fun m =>
      uniformityPowerMod_nonneg_and_le_one μ T c (r' + 1) _
        ((hvm.comp (measurable_intIter T m)).mul (Complex.continuous_conj.measurable.comp hvm))
        (fun x => by rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hv1 _) (norm_nonneg _) (hv1 _))
    refine ⟨div_nonneg (Finset.sum_nonneg fun m _ => (hterm m).1) hden.le, ?_⟩
    rw [div_le_one hden]
    have hcard : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = 2 * (M : ℝ) + 1 := by
      rw [Int.card_Icc]
      have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [this]; push_cast; ring
    calc ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))
        ≤ ∑ _m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => (hterm m).2
      _ = 2 * (M : ℝ) + 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun M : ℕ =>
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1)) :=
    Filter.isCoboundedUnder_le_of_le atTop (fun M => (hS_bd M).1)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun M : ℕ =>
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun M => (hS_bd M).2)⟩
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖L‖ ≤ C * (3 * (step.natAbs : ℝ) * (U + ε)) ^ α := by
    intro ε hε
    have hevM : ∀ᶠ M : ℕ in atTop,
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
          (2 * (M : ℝ) + 1) < U + ε :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right U hε) hbdd
    have hmul_tendsto : Tendsto (fun H : ℕ => step.natAbs * H) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun H hH => by nlinarith⟩
    have hevH : ∀ᶠ H : ℕ in atTop, ‖cesaro H w‖ ≤ C * (3 * (step.natAbs : ℝ) * (U + ε)) ^ α := by
      filter_upwards [hmul_tendsto.eventually hevM, Filter.eventually_ge_atTop (1 : ℕ)] with H hM hH1
      let M := step.natAbs * H
      let u : ℕ → ℝ := fun h =>
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T (step * (h : ℤ)) x) * conj (v x))
      have hu0 : ∀ h, 0 ≤ u h := fun h =>
        (uniformityPowerMod_nonneg_and_le_one μ T c (r' + 1) _
          ((hvm.comp (measurable_intIter T _)).mul (Complex.continuous_conj.measurable.comp hvm))
          (fun x => by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hv1 _) (norm_nonneg _) (hv1 _))).1
      have h1 : ‖cesaro H w‖ ≤ C * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α) := by
        calc ‖cesaro H w‖ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ‖w h‖ := norm_cesaro_le_real_avg w H
          _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, C * (u h) ^ α :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hw_bd h) (by positivity)
          _ = C * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α) := by
              rw [← Finset.mul_sum]; ring
      have h2 : (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α ≤
          ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h) ^ α :=
        avg_rpow_le_rpow_avg hu0 hα0.le hα1 hH1
      have hsum_le : ∑ h ∈ Finset.range H, u h ≤
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
        have hinj : Set.InjOn (fun h : ℕ => step * (h : ℤ)) (Finset.range H : Set ℕ) := by
          intro h₁ _ h₂ _ heq
          have : (h₁ : ℤ) = (h₂ : ℤ) := mul_left_cancel₀ hstep heq
          exact Int.ofNat.inj this
        have hmaps : (Finset.range H).image (fun h : ℕ => step * (h : ℤ)) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨h, hh, rfl⟩
          have hhlt : h < H := Finset.mem_range.mp hh
          rw [Finset.mem_Icc]
          have habs : |step * (h : ℤ)| ≤ (M : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
            have hnat : |step| = (step.natAbs : ℤ) := Int.abs_eq_natAbs step
            rw [hnat]
            exact_mod_cast Nat.mul_le_mul_left step.natAbs hhlt.le
          exact abs_le.mp habs
        calc ∑ h ∈ Finset.range H, u h
            = ∑ m ∈ (Finset.range H).image (fun h : ℕ => step * (h : ℤ)),
                uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
              rw [Finset.sum_image (fun h₁ hh₁ h₂ hh₂ heq => hinj hh₁ hh₂ heq)]
          _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun m _ _ => ?_
              exact (uniformityPowerMod_nonneg_and_le_one μ T c (r' + 1) _
                ((hvm.comp (measurable_intIter T m)).mul (Complex.continuous_conj.measurable.comp hvm))
                (fun x => by
                  dsimp only [Pi.mul_apply, Function.comp_apply]
                  rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hv1 _) (norm_nonneg _) (hv1 _))).1
      have havg_le : (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h ≤ 3 * (step.natAbs : ℝ) * (U + ε) := by
        have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
        have hMden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
        have hM_mul : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) ≤
            (2 * (M : ℝ) + 1) * (U + ε) := by
          rw [mul_comm]
          exact (div_le_iff₀ hMden).mp hM.le
        have hratio : (H : ℝ)⁻¹ * (2 * (M : ℝ) + 1) ≤ 3 * (step.natAbs : ℝ) := by
          rw [inv_mul_le_iff₀ hHpos]
          have hMcast : (M : ℝ) = (step.natAbs : ℝ) * (H : ℝ) := by push_cast [M]; rfl
          have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
          rw [hMcast]
          nlinarith
        calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h
            ≤ (H : ℝ)⁻¹ * ((2 * (M : ℝ) + 1) * (U + ε)) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans hM_mul) (by positivity)
          _ = ((H : ℝ)⁻¹ * (2 * (M : ℝ) + 1)) * (U + ε) := by ring
          _ ≤ (3 * (step.natAbs : ℝ)) * (U + ε) :=
              mul_le_mul_of_nonneg_right hratio (by linarith)
          _ = 3 * (step.natAbs : ℝ) * (U + ε) := by ring
      have hrpow_le : ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h) ^ α ≤
          (3 * (step.natAbs : ℝ) * (U + ε)) ^ α :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => hu0 h))
          havg_le hα0.le
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hrpow_le) hC)
    exact le_of_tendsto (hwL.norm) hevH
  have hcont : Continuous (fun t : ℝ => C * (3 * (step.natAbs : ℝ) * (U + t)) ^ α) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add continuous_id)).rpow_const
      fun _ => Or.inr hα0.le)
  have htend : Tendsto (fun n : ℕ => C * (3 * (step.natAbs : ℝ) * (U + ((n + 1 : ℕ) : ℝ)⁻¹)) ^ α)
      atTop (𝓝 (C * (3 * (step.natAbs : ℝ) * (U + 0)) ^ α)) := by
    refine (hcont.tendsto 0).comp ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall fun n => hle_eps _ (by positivity))

private def cubeProd {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (m : ℕ) (tail : Fin m → ℤ) (x : X) : ℂ :=
  ((∏ ω : Cube m, f (intIter T (step * ∑ r : Fin m, if ω r then tail r else 0) x) : ℝ) : ℂ)

private lemma cubeProd_meas {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (hfm : Measurable f) (m : ℕ) (tail : Fin m → ℤ) :
    Measurable (cubeProd T step f m tail) := by
  unfold cubeProd
  exact Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod _ fun ω _ => hfm.comp (measurable_intIter T _))

private lemma cubeProd_norm_le_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ)
    (f : X → ℝ) (hf1 : ∀ x, |f x| ≤ 1) (m : ℕ) (tail : Fin m → ℤ) (x : X) :
    ‖cubeProd T step f m tail x‖ ≤ 1 := by
  unfold cubeProd
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun _ _ => hf1 _)

private lemma cubeProd_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (tail : Fin 0 → ℤ) (x : X) :
    cubeProd T step f 0 tail x = (f x : ℂ) := by
  unfold cubeProd
  have h1 : (∏ ω : Cube 0, f (intIter T (step * ∑ r : Fin 0, if ω r then tail r else 0) x)) =
      f x := by
    have huniv : (Finset.univ : Finset (Cube 0)) = {Fin.elim0} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [huniv, Finset.prod_singleton]
    simp [intIter]
  rw [h1]

private lemma cubeProd_cons {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (m : ℕ) (h : ℤ) (tail : Fin m → ℤ) (x : X) :
    cubeProd T step f (m + 1) (Fin.cons h tail) x =
      cubeProd T step f m tail (intIter T (step * h) x) * conj (cubeProd T step f m tail x) := by
  unfold cubeProd
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  let e : Bool × Cube m ≃ Cube (m + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ω => (ω 0, ω ∘ Fin.succ)
      left_inv := fun ⟨b, ω⟩ => by ext <;> simp
      right_inv := fun ω => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.prod_equiv e
    (fun p => f (intIter T (step * ∑ r : Fin (m + 1), if e p r then Fin.cons h tail r else 0) x))
    (fun ω => f (intIter T (step * ∑ r : Fin (m + 1), if ω r then Fin.cons h tail r else 0) x))
    (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ r : Fin (m + 1), if e (true, ω) r then Fin.cons h tail r else 0) =
        h + ∑ r : Fin m, if ω r then tail r else 0 := by
      rw [Fin.sum_univ_succ]; simp [e]
    rw [hsum, mul_add, add_comm (step * h), intIter_add]
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ r : Fin (m + 1), if e (false, ω) r then Fin.cons h tail r else 0) =
        ∑ r : Fin m, if ω r then tail r else 0 := by
      rw [Fin.sum_univ_succ]; simp [e]
    rw [hsum]

private lemma uniformityPowerMod_iterated_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ)
    (step : ℤ) (hstep : step ≠ 0) (f : X → ℝ) (hfm : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (l : ℕ) (V : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ)
    (hV_step : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (V (k + 1) hk tail))) :
    ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ l) (r : ℕ) (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C),
      (∀ tail : Fin (l - k₀) → ℤ,
        ‖V k₀ hk₀ tail‖ ≤ C * (uniformityPowerMod μ T c r (cubeProd T step f (l - k₀) tail)) ^ α) →
      ∃ C' : ℝ, 0 ≤ C' ∧
        ‖V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)‖ ≤
          C' * (uniformityPowerMod μ T c (r + (l - k₀)) (fun x => (f x : ℂ))) ^ α := by
  intro k₀ hk₀
  -- Induct on `d = l - k₀`
  obtain ⟨d, hd⟩ : ∃ d, l - k₀ = d := ⟨l - k₀, rfl⟩
  induction d generalizing k₀ with
  | zero =>
    intro r hr C hC hbd
    have hkl : k₀ = l := by omega
    subst hkl
    refine ⟨C, hC, ?_⟩
    have h0 := hbd (fun i => (i.cast (Nat.sub_self k₀)).elim0)
    have hcp : cubeProd T step f (k₀ - k₀) (fun i => (i.cast (Nat.sub_self k₀)).elim0) =
        (fun x => (f x : ℂ)) := by
      have haux : ∀ (m : ℕ) (_ : m = 0) (t : Fin m → ℤ),
          cubeProd T step f m t = fun x => (f x : ℂ) := by
        rintro _ rfl t; funext x; exact cubeProd_zero T step f t x
      exact haux _ (Nat.sub_self k₀) _
    rw [hcp] at h0
    simpa [Nat.sub_self] using h0
  | succ d ih =>
    intro r hr C hC hbd
    have hk₀_lt : k₀ < l := by omega
    have hstep_bd : ∀ tail : Fin (l - (k₀ + 1)) → ℤ,
        ‖V (k₀ + 1) hk₀_lt tail‖ ≤
          (C * (3 * (step.natAbs : ℝ)) ^ α) *
            (uniformityPowerMod μ T c (r + 1) (cubeProd T step f (l - (k₀ + 1)) tail)) ^ α := by
      intro tail
      have hU := uniformityPowerMod_cesaro_step μ T c r hr step hstep
        (cubeProd T step f (l - (k₀ + 1)) tail)
        (cubeProd_meas T step f hfm _ _)
        (cubeProd_norm_le_one T step f hf1 _ _)
        hα0 hα1 hC
        (fun h : ℕ => V k₀ hk₀
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail
            (i.cast (show l - k₀ = (l - (k₀ + 1)) + 1 by omega))))
        (V (k₀ + 1) hk₀_lt tail)
        (hV_step k₀ hk₀_lt tail)
        (fun h => by
          have h1 := hbd (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail
            (i.cast (show l - k₀ = (l - (k₀ + 1)) + 1 by omega)))
          have hcp_eq : cubeProd T step f (l - k₀)
              (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail
                (i.cast (show l - k₀ = (l - (k₀ + 1)) + 1 by omega))) =
              fun x => cubeProd T step f (l - (k₀ + 1)) tail (intIter T (step * (h : ℤ)) x) *
                conj (cubeProd T step f (l - (k₀ + 1)) tail x) := by
            have haux : ∀ (m : ℕ) (hm : m = (l - (k₀ + 1)) + 1),
                cubeProd T step f m (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast hm)) =
                cubeProd T step f ((l - (k₀ + 1)) + 1) (Fin.cons (h : ℤ) tail) := by
              rintro _ rfl; rfl
            rw [haux _ (by omega)]
            funext x
            exact cubeProd_cons T step f (l - (k₀ + 1)) (h : ℤ) tail x
          rw [hcp_eq] at h1
          exact h1)
      have hU0 := (uniformityPowerMod_nonneg_and_le_one μ T c (r + 1)
        (cubeProd T step f (l - (k₀ + 1)) tail)
        (cubeProd_meas T step f hfm _ _) (cubeProd_norm_le_one T step f hf1 _ _)).1
      rw [Real.mul_rpow (by positivity) hU0, ← mul_assoc] at hU
      exact hU
    obtain ⟨C', hC', hres⟩ := ih (k₀ + 1) hk₀_lt (by omega) (r + 1) (by omega)
      (C * (3 * (step.natAbs : ℝ)) ^ α) (mul_nonneg hC (by positivity)) hstep_bd
    refine ⟨C', hC', ?_⟩
    have hr_eq : r + 1 + (l - (k₀ + 1)) = r + (l - k₀) := by omega
    rw [hr_eq] at hres
    exact hres

private lemma iteratedCesaroZero_of_val {l : ℕ}
    (val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ)
    (hstep : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        val k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (val (k + 1) hk tail)))
    (h0 : val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0) :
    ∀ (k : ℕ) (hk : k ≤ l), IteratedCesaroZero (l - k) (val k hk) := by
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d, l - k = d := ⟨l - k, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkl : k = l := by omega
    subst hkl
    have haux : ∀ (m : ℕ) (hm : m = 0) (g : (Fin m → ℤ) → ℂ),
        g (fun i => (i.cast hm).elim0) = 0 → IteratedCesaroZero m g := by
      rintro _ rfl g hg; exact hg
    exact haux _ (Nat.sub_self k) (val k hk) h0
  | succ d ih =>
    have hkl : k < l := by omega
    have hsub : l - (k + 1) = d := by omega
    have haux : ∀ (m : ℕ) (hm : m = d + 1) (g : (Fin m → ℤ) → ℂ)
        (inner : (Fin d → ℤ) → ℂ),
        (∀ tail : Fin d → ℤ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          g (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast hm)))) atTop (𝓝 (inner tail))) →
        IteratedCesaroZero d inner → IteratedCesaroZero m g := by
      rintro _ rfl g inner h1 h2
      exact ⟨inner, h1, h2⟩
    have hih : IteratedCesaroZero (l - (k + 1)) (val (k + 1) hkl) := ih (k + 1) hkl hsub
    have hcast_iter : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (g : (Fin m₁ → ℤ) → ℂ),
        IteratedCesaroZero m₁ g → IteratedCesaroZero m₂ (fun tail => g (fun i => tail (i.cast h))) := by
      rintro _ _ rfl g h; exact h
    have hinner : IteratedCesaroZero d (fun tail => val (k + 1) hkl (fun i => tail (i.cast hsub))) :=
      hcast_iter (l - (k + 1)) d hsub (val (k + 1) hkl) hih
    refine haux (l - k) hd (val k hk) (fun tail => val (k + 1) hkl (fun i => tail (i.cast hsub)))
      ?_ hinner
    intro tail
    have ht := hstep k hkl (fun i => tail (i.cast hsub))
    refine ht.congr fun H => ?_
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only
    congr 1; funext i
    have hcast_eq : ∀ (a b : ℕ) (hab : a = b) (t : Fin b → ℤ) (x : Fin (a + 1)),
        Fin.cons (α := fun _ => ℤ) (h : ℤ) (fun j => t (j.cast hab)) x =
        Fin.cons (α := fun _ => ℤ) (h : ℤ) t (x.cast (congrArg (· + 1) hab)) := by
      rintro _ _ rfl t x; rfl
    rw [hcast_eq (l - (k + 1)) d hsub tail]
    rfl

private lemma thm_6_2_one_block_real_bdd
    (hPub : PublishedInputs)
    (isFirst : Bool)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1) (hFirstF : isFirst = true → ∀ w, F w = 1)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : Fin J → X → ℝ) (hf_m : ∀ i, Measurable (f i)) (hf1 : ∀ i x, |f i x| ≤ 1)
    (s : ℕ) (hs1 : 1 ≤ s)
    (j : Fin J)
    (hj : μ[fun x => (f j x : ℂ) | hostKraFactor μ T (J + s - if isFirst then 1 else 0)] =ᵐ[μ] 0) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, ((f i (intIter T (a i * n) x) : ℝ) : ℂ)))) atTop (𝓝 0) := by
  let l : ℕ := s + 1
  have hl2 : 2 ≤ l := by omega
  let A : X → ℤ → ℂ := fun x n =>
    F (O.point n) * ∏ i : Fin J, ((f i (intIter T (a i * n) x) : ℝ) : ℂ)
  have hA1 : ∀ x n, ‖A x n‖ ≤ 1 := fun x n => by
    dsimp only [A]
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (hF1 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
    exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 i _)
  let shift : Cube l → (Fin l → ℤ) → ℤ := fun ω h => ∑ r : Fin l, if ω r then h r else 0
  let Fh : (Fin l → ℤ) → C(O.Space, ℂ) := fun h =>
    ⟨fun w => ∏ ω : Cube l, conjPow (boolWeight ω) (F ((O.homeo.toEquiv ^ shift ω h) w)),
      continuous_finset_prod _ fun ω _ => by
        have hcont_pow : Continuous (fun w : O.Space => (O.homeo.toEquiv ^ shift ω h) w) :=
          (homeoZPow O.homeo (shift ω h)).continuous
        unfold conjPow; split_ifs
        · exact F.continuous.comp hcont_pow
        · exact Complex.continuous_conj.comp (F.continuous.comp hcont_pow)⟩
  have hFh1 : ∀ h w, ‖Fh h w‖ ≤ 1 := fun h w => by
    dsimp only [Fh, ContinuousMap.coe_mk]
    rw [norm_prod]
    exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun ω _ => by
      rw [norm_conjPow]; exact hF1 _)
  have hFh_first : isFirst = true → ∀ h w, Fh h w = 1 := fun hf h w => by
    dsimp only [Fh, ContinuousMap.coe_mk]
    refine Finset.prod_eq_one fun ω _ => ?_
    rw [hFirstF hf]
    unfold conjPow; split_ifs <;> simp
  let Gh_real : (Fin l → ℤ) → Fin J → X → ℝ := fun h i x =>
    ∏ ω : Cube l, f i (intIter T (a i * shift ω h) x)
  have hGh_meas : ∀ h i, Measurable (Gh_real h i) := fun h i =>
    Finset.measurable_prod _ fun ω _ => (hf_m i).comp (measurable_intIter T _)
  have hGh1 : ∀ h i x, |Gh_real h i x| ≤ 1 := fun h i x => by
    dsimp only [Gh_real]
    rw [Finset.abs_prod]
    exact real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun ω _ => hf1 i _)
  have hGh_eq_cp : ∀ h i x, ((Gh_real h i x : ℝ) : ℂ) = cubeProd T (a i) (f i) l h x := fun _ _ _ => rfl
  let Ph : (Fin l → ℤ) → X → ℕ → ℂ := fun h x n =>
    ∏ ω : Cube l, conjPow (boolWeight ω) (A x ((n : ℤ) + shift ω h))
  have hPh_factor : ∀ h x n,
      Ph h x n = Fh h (O.point n) * ∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ) := by
    intro h x n
    dsimp only [Ph, A, Fh, ContinuousMap.coe_mk, Gh_real]
    have h1 : ∀ ω : Cube l,
        conjPow (boolWeight ω) (F (O.point ((n : ℤ) + shift ω h)) *
          ∏ i : Fin J, ((f i (intIter T (a i * ((n : ℤ) + shift ω h)) x) : ℝ) : ℂ)) =
        conjPow (boolWeight ω) (F ((O.homeo.toEquiv ^ shift ω h) (O.point n))) *
          ∏ i : Fin J, ((f i (intIter T (a i * shift ω h) (intIter T (a i * n) x)) : ℝ) : ℂ) := by
      intro ω
      rw [conjPow_mul, conjPow_finset_prod]
      congr 1
      · congr 2
        funext r
        dsimp only [OrbitSpace.point, OrbitSpace.homeo]
        have hpow : ((Homeomorph.piCongrRight O.U).toEquiv ^ shift ω h) (O.point n) r =
            ((O.U r).toEquiv ^ shift ω h) (((O.U r).toEquiv ^ (n : ℤ)) (O.z₀ r)) := by
          have hz : ∀ (m : ℤ) (w : O.Space),
              ((Homeomorph.piCongrRight O.U).toEquiv ^ m) w r = ((O.U r).toEquiv ^ m) (w r) := by
            intro m
            induction m using Int.induction_on with
            | zero => intro w; rfl
            | succ k ih =>
              intro w
              rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
              exact ih ((Homeomorph.piCongrRight O.U) w)
            | pred k ih =>
              intro w
              rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
              exact ih ((Homeomorph.piCongrRight O.U).symm w)
          exact hz (shift ω h) (O.point n)
        rw [hpow, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hre : conjPow (boolWeight ω) ((f i (intIter T (a i * ((n : ℤ) + shift ω h)) x) : ℝ) : ℂ) =
            ((f i (intIter T (a i * ((n : ℤ) + shift ω h)) x) : ℝ) : ℂ) := by
          unfold conjPow; split_ifs <;> simp
        rw [hre, mul_add, add_comm (a i * (n : ℤ)), intIter_add]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_prod]
  -- Apply Theorem 5.1 for each `h : Fin l → ℤ`
  have hconv_h : ∀ h : Fin l → ℤ, ∃ Eh : Set X, MeasurableSet Eh ∧ μ Eh = 1 ∧
      ∀ x ∈ Eh, ∃ L : ℂ, Tendsto (fun N => cesaro N (Ph h x)) atTop (𝓝 L) := by
    intro h
    have htr := (thm_5_1_transfer hPub O hO (Fh h) X μ T hT J hJ a ha ha0
      (fun i x => (Gh_real h i x : ℂ))
      (fun i => memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hGh_meas h i)).aestronglyMeasurable
        1 (Eventually.of_forall fun x => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i x))).1
    have hnull : μ {x | ¬ ∃ L : ℂ, Tendsto (fun N => cesaro N (Ph h x)) atTop (𝓝 L)} = 0 := by
      rw [← ae_iff]
      filter_upwards [htr] with x hx
      refine hx.imp fun L hL => hL.congr fun N => ?_
      unfold cesaro; congr 1
      exact Finset.sum_congr rfl fun n _ => (hPh_factor h x n).symm
    obtain ⟨Nset, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
    refine ⟨Nsetᶜ, hNm.compl, by rw [measure_compl hNm (measure_ne_top μ _), hN0, measure_univ, tsub_zero], ?_⟩
    intro x hx
    by_contra hnot
    exact hx (hsub hnot)
  choose Eh hEhm hEh1 hEh_conv using hconv_h
  let X₀ : Set X := ⋂ h : Fin l → ℤ, Eh h
  have hX₀m : MeasurableSet X₀ := MeasurableSet.iInter hEhm
  have hX₀1 : μ X₀ = 1 := by
    have hcompl : μ X₀ᶜ = 0 := by
      rw [show X₀ᶜ = ⋃ h : Fin l → ℤ, (Eh h)ᶜ by simp [X₀]]
      refine measure_iUnion_null fun h => ?_
      rw [measure_compl (hEhm h) (measure_ne_top μ _), hEh1 h, measure_univ, tsub_self]
    rw [← compl_compl X₀, measure_compl hX₀m.compl (measure_ne_top μ _), hcompl, measure_univ, tsub_zero]
  let c : X → (Fin l → ℤ) → ℂ := fun x h =>
    limUnder atTop (fun N => X₀.indicator (fun y => cesaro N (Ph h y)) x)
  have hc_tendsto : ∀ x ∈ X₀, ∀ h : Fin l → ℤ, Tendsto (fun N => cesaro N (Ph h x)) atTop (𝓝 (c x h)) := by
    intro x hx h
    obtain ⟨L, hL⟩ := hEh_conv h x (Set.mem_iInter.mp hx h)
    have hL' : Tendsto (fun N => X₀.indicator (fun y => cesaro N (Ph h y)) x) atTop (𝓝 L) :=
      hL.congr fun N => (Set.indicator_of_mem hx _).symm
    have heq : c x h = L := hL'.limUnder_eq
    rw [heq]; exact hL
  have hc_tendsto_all : ∀ x h,
      Tendsto (fun N => X₀.indicator (fun y => cesaro N (Ph h y)) x) atTop (𝓝 (c x h)) := by
    intro x h
    by_cases hx : x ∈ X₀
    · exact (hc_tendsto x hx h).congr fun N => (Set.indicator_of_mem hx _).symm
    · have h0 : Tendsto (fun N => X₀.indicator (fun y => cesaro N (Ph h y)) x) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem hx _).symm
      rw [show c x h = 0 from h0.limUnder_eq]; exact h0
  have hPh_meas : ∀ h n, Measurable (fun x => Ph h x n) := fun h n => by
    have heq : (fun x => Ph h x n) =
        fun x => Fh h (O.point n) * ∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ) :=
      funext fun x => hPh_factor h x n
    rw [heq]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      Complex.continuous_ofReal.measurable.comp ((hGh_meas h i).comp (measurable_intIter T _)))
  have hPh1 : ∀ h x n, ‖Ph h x n‖ ≤ 1 := fun h x n => by
    dsimp only [Ph]
    rw [norm_prod]
    exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun ω _ => by
      rw [norm_conjPow]; exact hA1 x _)
  have hc_meas : ∀ h, Measurable (fun x => c x h) := fun h =>
    measurable_of_tendsto_metrizable
      (fun N => (measurable_const.mul (Finset.measurable_sum _ fun n _ => hPh_meas h n)).indicator hX₀m)
      (tendsto_pi_nhds.mpr fun x => hc_tendsto_all x h)
  have hc1 : ∀ x h, ‖c x h‖ ≤ 1 := fun x h =>
    le_of_tendsto (hc_tendsto_all x h).norm (Eventually.of_forall fun N => by
      by_cases hx : x ∈ X₀
      · rw [Set.indicator_of_mem hx]; exact norm_cesaro_le_one (hPh1 h x) N
      · rw [Set.indicator_of_notMem hx, norm_zero]; norm_num)
  -- Apply `exists_iterated_cesaro_cube_limits` pointwise on `X₀`
  have hval_ex : ∀ x : X, ∃ val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ,
      (∀ h : Fin l → ℤ, val 0 (Nat.zero_le l) h = c x h) ∧
      (∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ), ‖val k hk tail‖ ≤ 1) ∧
      (∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          val k (Nat.le_of_lt hk)
            (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
          atTop (𝓝 (val (k + 1) hk tail))) ∧
      0 ≤ (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∧
      (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).im = 0 := by
    intro x
    by_cases hx : x ∈ X₀
    · exact exists_iterated_cesaro_cube_limits (A x) (hA1 x) l hl2 (c x) (hc_tendsto x hx)
    · refine ⟨fun _ _ _ => 0, fun h => ?_, fun _ _ _ => by simp, fun _ _ _ => by
        simpa [cesaro] using tendsto_const_nhds (x := (0 : ℂ)), by simp, by simp⟩
      have h0 : Tendsto (fun N => X₀.indicator (fun y => cesaro N (Ph h y)) x) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem hx _).symm
      exact h0.limUnder_eq.symm
  choose val hval0 hval1 hval_step hval_re hval_im using hval_ex
  have hval_meas : ∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ),
      Measurable (fun x => val x k hk tail) := by
    intro k
    induction k with
    | zero =>
      intro hk tail
      have heq : (fun x => val x 0 hk tail) = fun x => c x tail := funext fun x => hval0 x tail
      rw [heq]; exact hc_meas tail
    | succ k ih =>
      intro hk tail
      refine measurable_of_tendsto_metrizable
        (fun H => measurable_const.mul (Finset.measurable_sum _ fun h _ => ih (Nat.le_of_lt hk) _))
        (tendsto_pi_nhds.mpr fun x => hval_step x k hk tail)
  let V : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ := fun k hk tail => ∫ x, val x k hk tail ∂μ
  have hV_step : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (V (k + 1) hk tail)) := by
    intro k hk tail
    have hswap : ∀ H : ℕ,
        cesaro H (fun h : ℕ => V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))) =
        ∫ x, cesaro H (fun h : ℕ => val x k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))) ∂μ := by
      intro H
      dsimp only [V, cesaro]
      rw [← integral_finset_sum _ (fun h _ =>
        (integrable_const (1 : ℝ)).mono' (hval_meas k (Nat.le_of_lt hk) _).aestronglyMeasurable
          (Eventually.of_forall fun x => hval1 x k (Nat.le_of_lt hk) _)),
        ← integral_const_mul]
    simp_rw [hswap]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro H
      exact (measurable_const.mul (Finset.measurable_sum _ fun h _ => hval_meas k (Nat.le_of_lt hk) _)).aestronglyMeasurable
    · intro H
      exact Eventually.of_forall fun x => norm_cesaro_le_one (fun h => hval1 x k (Nat.le_of_lt hk) _) H
    · exact Eventually.of_forall fun x => hval_step x k hk tail
  have hV0_tendsto : ∀ h : Fin l → ℤ,
      Tendsto (fun N : ℕ => ∫ x, cesaro N (Ph h x) ∂μ) atTop (𝓝 (V 0 (Nat.zero_le l) h)) := by
    intro h
    have hV0_eq : V 0 (Nat.zero_le l) h = ∫ x, c x h ∂μ := by
      dsimp only [V]; congr 1; funext x; exact hval0 x h
    rw [hV0_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      exact (measurable_const.mul (Finset.measurable_sum _ fun n _ => hPh_meas h n)).aestronglyMeasurable
    · intro N
      exact Eventually.of_forall fun x => norm_cesaro_le_one (hPh1 h x) N
    · have haeX₀ : ∀ᵐ x ∂μ, x ∈ X₀ := by
        rw [ae_iff, show {x | ¬ x ∈ X₀} = X₀ᶜ from rfl, measure_compl hX₀m (measure_ne_top μ _),
          hX₀1, measure_univ, tsub_self]
      filter_upwards [haeX₀] with x hx
      exact hc_tendsto x hx h
  -- Prove `V l = 0` in all 3 subcases
  have hVl_zero : V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0 := by
    have hU_zero : uniformityPower μ (intIter T) ((J + s - if isFirst then 1 else 0) + 1)
        (fun x => (f j x : ℂ)) = 0 :=
      (hPub.hk05_display42 X μ T hT (J + s - if isFirst then 1 else 0) (fun x => (f j x : ℂ))
        (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hf_m j)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 j x))).mpr hj
    have hmod_zero : ∀ (cmod : ℤ), cmod ≠ 0 →
        uniformityPowerMod μ T cmod ((J + s - if isFirst then 1 else 0) + 1)
          (fun x => (f j x : ℂ)) = 0 := by
      intro cmod hcmod
      have hm2 : 2 ≤ (J + s - if isFirst then 1 else 0) + 1 := by
        cases isFirst <;> simp <;> omega
      have hle := lem_6_1_mod_seminorm hPub X μ T hT _ hm2 cmod hcmod (fun x => (f j x : ℂ))
        (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hf_m j)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 j x))
      rw [hU_zero, mul_zero] at hle
      exact le_antisymm hle (uniformityPowerMod_nonneg_and_le_one μ T cmod _ _
        (Complex.continuous_ofReal.measurable.comp (hf_m j))
        (fun x => by dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 j x)).1
    cases hfirst : isFirst with
    | false =>
      -- Subcase A: `isFirst = false`, use `prop_4_1_part1`
      obtain ⟨C₁, hC₁pos, hP41⟩ := prop_4_1_part1 hPub J hJ a ha ha0
      let α : ℝ := (2 : ℝ) ^ (-(J : ℤ))
      have hα0 : 0 < α := by positivity
      have hα1 : α ≤ 1 := by
        dsimp only [α]
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
      have hV0_bd : ∀ h : Fin l → ℤ,
          ‖V 0 (Nat.zero_le l) h‖ ≤
            Real.sqrt C₁ * (uniformityPowerMod μ T 1 J (cubeProd T (a j) (f j) l h)) ^ α := by
        intro h
        have hI_sq : ∀ N : ℕ, 1 ≤ N →
            ‖∫ x, cesaro N (Ph h x) ∂μ‖ ^ 2 ≤
              cesaro N (fun n : ℕ => ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ‖ ^ 2) := by
          intro N hN1
          have hswapN : ∫ x, cesaro N (Ph h x) ∂μ =
              cesaro N (fun n : ℕ => Fh h (O.point n) *
                ∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ) := by
            dsimp only [cesaro]
            rw [integral_const_mul, integral_finset_sum _ (fun n _ =>
              (integrable_const (1 : ℝ)).mono' (hPh_meas h n).aestronglyMeasurable
                (Eventually.of_forall fun x => hPh1 h x n))]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            simp_rw [hPh_factor h _ n]
            exact integral_const_mul _ _
          rw [hswapN]
          let bseq : ℕ → ℝ := fun n =>
            ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ‖
          have htri : ‖cesaro N (fun n : ℕ => Fh h (O.point n) *
              ∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ)‖ ≤
              (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n := by
            calc _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
                    ‖Fh h (O.point n) * ∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ‖ :=
                  norm_cesaro_le_real_avg _ N
              _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
                  rw [norm_mul]
                  exact mul_le_of_le_one_left (norm_nonneg _) (hFh1 h _)
          have hcs : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n) ^ 2 ≤
              (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (bseq n) ^ 2 := by
            have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 2) := convexOn_pow 2
            have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
            have hle := hconv.map_sum_le (t := Finset.range N) (w := fun _ => (N : ℝ)⁻¹)
              (p := bseq) (fun _ _ => inv_nonneg.mpr hNpos.le)
              (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne'])
              (fun _ _ => norm_nonneg _)
            simpa only [smul_eq_mul, ← Finset.mul_sum] using hle
          have hsq1 : ‖cesaro N (fun n : ℕ => Fh h (O.point n) *
              ∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ)‖ ^ 2 ≤
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          exact hsq1.trans (by simpa only [cesaro, smul_eq_mul] using hcs)
        have hP41_h := hP41 X μ T hT (fun i x => (Gh_real h i x : ℂ))
          (fun i => ⟨Complex.continuous_ofReal.measurable.comp (hGh_meas h i),
            fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i x⟩) j
        have hsq_le : ‖V 0 (Nat.zero_le l) h‖ ^ 2 ≤
            C₁ * ((uniformityPower μ (intIter T) J (fun x => (Gh_real h j x : ℂ))) ^ α) ^ 2 := by
          have hbdd_P : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
              cesaro N (fun n : ℕ => ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ‖ ^ 2)) := by
            refine ⟨1, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
            unfold cesaro; simp only [smul_eq_mul]
            by_cases hN : N = 0
            · simp [hN]
            · have hterm1 : ∀ n, ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * (n : ℤ)) x) : ℝ) : ℂ)) ∂μ‖ ^ 2 ≤ 1 := fun n => by
                have h1 : ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * (n : ℤ)) x) : ℝ) : ℂ)) ∂μ‖ ≤ 1 := by
                  calc ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * (n : ℤ)) x) : ℝ) : ℂ)) ∂μ‖
                      ≤ ∫ x, ‖∏ i : Fin J, ((Gh_real h i (intIter T (a i * (n : ℤ)) x) : ℝ) : ℂ)‖ ∂μ :=
                        norm_integral_le_integral_norm _
                    _ ≤ ∫ _x, (1 : ℝ) ∂μ := by
                        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                          (integrable_const 1) (Eventually.of_forall fun x => ?_)
                        dsimp only
                        rw [norm_prod]
                        exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _)
                          (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i _)
                    _ = 1 := by simp
                nlinarith [norm_nonneg (∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * (n : ℤ)) x) : ℝ) : ℂ)) ∂μ)]
              calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm1 n) (by positivity)
                _ = 1 := by
                    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
                      inv_mul_cancel₀ hNR]
          have hlim_le : ‖V 0 (Nat.zero_le l) h‖ ^ 2 ≤
              limsup (fun N : ℕ => cesaro N (fun n : ℕ =>
                ‖∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ‖ ^ 2)) atTop := by
            rw [← ((hV0_tendsto h).norm.pow 2).limsup_eq]
            exact Filter.limsup_le_limsup (by
              filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
              exact hI_sq N hN1)
              (Filter.isCoboundedUnder_le_of_le atTop fun _ => sq_nonneg _) hbdd_P
          exact hlim_le.trans hP41_h
        have hrhs : C₁ * ((uniformityPower μ (intIter T) J (fun x => (Gh_real h j x : ℂ))) ^ α) ^ 2 =
            (Real.sqrt C₁ * (uniformityPower μ (intIter T) J (fun x => (Gh_real h j x : ℂ))) ^ α) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC₁pos.le]
        rw [hrhs] at hsq_le
        have hsqrt := Real.le_sqrt_of_sq_le hsq_le
        rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg
          (by rw [← uniformityPowerMod_one_eq]; exact (uniformityPowerMod_nonneg_and_le_one μ T 1 J _
            (Complex.continuous_ofReal.measurable.comp (hGh_meas h j))
            (fun x => by dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h j x)).1) _))] at hsqrt
        simpa only [uniformityPowerMod_one_eq, hGh_eq_cp] using hsqrt
      obtain ⟨C', _, hres⟩ := uniformityPowerMod_iterated_bound μ T 1 (a j) (ha0 j) (f j) (hf_m j) (hf1 j)
        hα0 hα1 l V hV_step 0 (Nat.zero_le l) J hJ (Real.sqrt C₁) (Real.sqrt_nonneg _) hV0_bd
      have hm_eq : J + (l - 0) = (J + s - if false then 1 else 0) + 1 := by simp [l]; omega
      rw [hfirst] at hmod_zero
      rw [hm_eq, hmod_zero 1 one_ne_zero, Real.zero_rpow hα0.ne', mul_zero] at hres
      exact norm_le_zero_iff.mp hres
    | true =>
      -- `isFirst = true`, split into `J = 1` vs `2 ≤ J`
      by_cases hJ2 : 2 ≤ J
      · -- Subcase B: `isFirst = true` and `2 ≤ J`, shift by `T^{-a_{i₀} n}` and apply `zk18_lem_2_4`
        obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin J, i₀ ≠ j := by
          by_cases hj0 : j = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, fun h => by rw [hj0] at h; have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
        -- Build equivalence `Fin (J - 1) ≃ {i : Fin J // i ≠ i₀}`
        have hcard_sub : Fintype.card {i : Fin J // i ≠ i₀} = J - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        let e : Fin (J - 1) ≃ {i : Fin J // i ≠ i₀} := (Fintype.equivFinOfCardEq hcard_sub).symm
        let b' : Fin (J - 1) → ℤ := fun k => a (e k).1 - a i₀
        have hb'_inj : Function.Injective b' := by
          intro k₁ k₂ heq
          have h1 : a (e k₁).1 = a (e k₂).1 := sub_left_inj.mp heq
          exact e.injective (Subtype.ext (ha h1))
        have hb'_ne0 : ∀ k, b' k ≠ 0 := fun k h =>
          (e k).2 (ha (sub_eq_zero.mp h))
        obtain ⟨C, hCpos, hZK⟩ := hPub.zk18_lem_2_4 (J - 1) (by omega) b' hb'_inj hb'_ne0
        let j' : Fin (J - 1) := e.symm ⟨j, Ne.symm hi₀_ne⟩
        have hej' : (e j').1 = j := by simp [j']
        obtain ⟨cmod, hcmod_ne0, hcmod_spec⟩ : ∃ cmod : ℤ, cmod ≠ 0 ∧
            (((J - 1) = 1 ∧ cmod = |b' j'|) ∨
              (2 ≤ J - 1 ∧ ∃ i₁ : Fin (J - 1), i₁ ≠ j' ∧ cmod = |b' j' - b' i₁|)) := by
          by_cases hJ1 : J - 1 = 1
          · exact ⟨|b' j'|, abs_ne_zero.mpr (hb'_ne0 j'), Or.inl ⟨hJ1, rfl⟩⟩
          · have hJ3 : 2 ≤ J - 1 := by omega
            obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (J - 1), i₁ ≠ j' := by
              by_cases hj'0 : j' = ⟨0, by omega⟩
              · exact ⟨⟨1, by omega⟩, fun h => by rw [hj'0] at h; have := congrArg Fin.val h; dsimp at this; omega⟩
              · exact ⟨⟨0, by omega⟩, Ne.symm hj'0⟩
            refine ⟨|b' j' - b' i₁|, abs_ne_zero.mpr (sub_ne_zero.mpr fun h => hi₁ (hb'_inj h).symm),
              Or.inr ⟨hJ3, i₁, hi₁, rfl⟩⟩
        let α : ℝ := (2 : ℝ) ^ (-((J - 1 : ℕ) : ℤ))
        have hα0 : 0 < α := by positivity
        have hα1 : α ≤ 1 := by
          dsimp only [α]; rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
        have hV0_bd : ∀ h : Fin l → ℤ,
            ‖V 0 (Nat.zero_le l) h‖ ≤
              C * (uniformityPowerMod μ T cmod (J - 1) (cubeProd T (a j) (f j) l h)) ^ α := by
          intro h
          have hnormN : ∀ N : ℕ,
              ‖∫ x, cesaro N (Ph h x) ∂μ‖ ≤
                (eLpNorm (fun x => cesaro N (fun n : ℕ =>
                  ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))) 2 μ).toReal := by
            intro N
            have hshiftN : ∫ x, cesaro N (Ph h x) ∂μ =
                ∫ x, ((Gh_real h i₀ x : ℝ) : ℂ) *
                  cesaro N (fun n : ℕ => ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ)) ∂μ := by
              have hleft : ∫ x, cesaro N (Ph h x) ∂μ =
                  cesaro N (fun n : ℕ => ∫ x, (∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ)) ∂μ) := by
                dsimp only [cesaro]
                rw [integral_const_mul, integral_finset_sum _ (fun n _ =>
                  (integrable_const (1 : ℝ)).mono' (hPh_meas h n).aestronglyMeasurable
                    (Eventually.of_forall fun x => hPh1 h x n))]
                congr 1
                refine Finset.sum_congr rfl fun n _ => ?_
                simp_rw [hPh_factor h _ n, hFh_first hfirst, one_mul]
              have hright : ∫ x, ((Gh_real h i₀ x : ℝ) : ℂ) *
                  cesaro N (fun n : ℕ => ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ)) ∂μ =
                  cesaro N (fun n : ℕ => ∫ x, ((Gh_real h i₀ x : ℝ) : ℂ) *
                    (∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ)) ∂μ) := by
                dsimp only [cesaro]
                have hpull : (fun x => ((Gh_real h i₀ x : ℝ) : ℂ) *
                    ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
                      ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))) =
                    fun x => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
                      ((Gh_real h i₀ x : ℝ) : ℂ) *
                        ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ) := by
                  funext x; rw [mul_left_comm, Finset.mul_sum]
                have hint_term : ∀ n ∈ Finset.range N, Integrable (fun x =>
                    ((Gh_real h i₀ x : ℝ) : ℂ) *
                      ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ)) μ := fun n _ =>
                  (integrable_const (1 : ℝ)).mono'
                    ((Complex.continuous_ofReal.measurable.comp (hGh_meas h i₀)).mul
                      (Finset.measurable_prod _ fun k _ =>
                        Complex.continuous_ofReal.measurable.comp ((hGh_meas h (e k).1).comp (measurable_intIter T _)))).aestronglyMeasurable
                    (Eventually.of_forall fun x => by
                      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
                      exact mul_le_one₀ (hGh1 h i₀ x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                        (real_prod_le_one _ _ (fun _ _ => norm_nonneg _)
                          (fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h _ _)))
                rw [hpull, integral_const_mul, integral_finset_sum (Finset.range N) hint_term]
              rw [hleft, hright]
              congr 1; funext n
              -- Shift by `intIterEquiv T (-(a i₀ * n))`
              have hmp := measurePreserving_intIterEquiv T hT (-(a i₀ * (n : ℤ)))
              rw [← hmp.integral_comp' (g := fun x => ∏ i : Fin J, ((Gh_real h i (intIter T (a i * n) x) : ℝ) : ℂ))]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1
              · change ((Gh_real h i₀ (intIter T (a i₀ * n) (intIter T (-(a i₀ * n)) x)) : ℝ) : ℂ) = _
                rw [← intIter_add, add_neg_cancel, intIter_zero]
              · rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (fun i => by simp)]
                exact (Fintype.prod_equiv e
                  (fun k => ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))
                  (fun i : {i : Fin J // i ≠ i₀} =>
                    ((Gh_real h i.1 (intIter T (a i.1 * n) ((intIterEquiv T (-(a i₀ * n))) x)) : ℝ) : ℂ))
                  (fun k => by
                    change ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ) =
                      ((Gh_real h (e k).1 (intIter T (a (e k).1 * n) (intIter T (-(a i₀ * n)) x)) : ℝ) : ℂ)
                    rw [← intIter_add]
                    have hexp : b' k * (n : ℤ) = a (e k).1 * (n : ℤ) + -(a i₀ * (n : ℤ)) := by
                      dsimp only [b']; ring
                    rw [hexp])).symm
            rw [hshiftN]
            set avg : X → ℂ := fun x => cesaro N (fun n : ℕ =>
              ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))
            have havg_meas : Measurable avg :=
              measurable_const.mul (Finset.measurable_sum _ fun n _ =>
                Finset.measurable_prod _ fun k _ =>
                  Complex.continuous_ofReal.measurable.comp ((hGh_meas h (e k).1).comp (measurable_intIter T _)))
            have havg1 : ∀ x, ‖avg x‖ ≤ 1 := fun x =>
              norm_cesaro_le_one (fun n => by
                rw [norm_prod]
                exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _)
                  (fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h _ _)) N
            have hL1_le : ‖∫ x, ((Gh_real h i₀ x : ℝ) : ℂ) * avg x ∂μ‖ ≤ ∫ x, ‖avg x‖ ∂μ := by
              calc _ ≤ ∫ x, ‖((Gh_real h i₀ x : ℝ) : ℂ) * avg x‖ ∂μ := norm_integral_le_integral_norm _
                _ ≤ ∫ x, ‖avg x‖ ∂μ := by
                    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                      ((integrable_const (1 : ℝ)).mono' havg_meas.norm.aestronglyMeasurable
                        (Eventually.of_forall fun x => by simpa using havg1 x))
                      (Eventually.of_forall fun x => by
                        dsimp only
                        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        exact mul_le_of_le_one_left (norm_nonneg _) (hGh1 h i₀ x))
            have hL1_L2 : ∫ x, ‖avg x‖ ∂μ ≤ (eLpNorm avg 2 μ).toReal := by
              rw [integral_norm_eq_lintegral_enorm havg_meas.aestronglyMeasurable,
                ← eLpNorm_one_eq_lintegral_enorm havg_meas.aestronglyMeasurable]
              have hle2 : eLpNorm avg 1 μ ≤ eLpNorm avg 2 μ :=
                eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
              have h2fin : eLpNorm avg 2 μ ≠ ⊤ :=
                (memLp_top_of_bound havg_meas.aestronglyMeasurable 1 (Eventually.of_forall havg1)
                  |>.mono_exponent le_top).eLpNorm_lt_top.ne
              exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top h2fin hle2) h2fin).mpr hle2
            exact hL1_le.trans hL1_L2
          have hZK_h := hZK X μ T hT (fun k => Gh_real h (e k).1)
            (fun k => ⟨hGh_meas h (e k).1, hGh1 h (e k).1⟩) j' cmod hcmod_spec
          have hbdd_ZK : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
              (eLpNorm (fun x => cesaro N (fun n : ℕ =>
                ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))) 2 μ).toReal) := by
            refine ⟨1, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
            set gN : X → ℂ := fun x => cesaro N (fun n : ℕ =>
              ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))
            have hgN_m : Measurable gN :=
              measurable_const.mul (Finset.measurable_sum _ fun n _ =>
                Finset.measurable_prod _ fun k _ =>
                  Complex.continuous_ofReal.measurable.comp ((hGh_meas h (e k).1).comp (measurable_intIter T _)))
            have hle1 : eLpNorm gN 2 μ ≤ 1 := by
              calc eLpNorm gN 2 μ ≤ eLpNorm gN ⊤ μ := eLpNorm_le_eLpNorm_of_exponent_le le_top
                _ ≤ 1 := by
                    rw [eLpNorm_exponent_top hgN_m.aestronglyMeasurable]
                    simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (Eventually.of_forall fun x =>
                      norm_cesaro_le_one (fun n => by
                        rw [norm_prod]
                        exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _)
                          (fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h _ _)) N)
            exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) ENNReal.one_ne_top).mpr hle1
          have hlim_le : ‖V 0 (Nat.zero_le l) h‖ ≤
              limsup (fun N : ℕ => (eLpNorm (fun x => cesaro N (fun n : ℕ =>
                ∏ k : Fin (J - 1), ((Gh_real h (e k).1 (intIter T (b' k * n) x) : ℝ) : ℂ))) 2 μ).toReal) atTop := by
            rw [← (hV0_tendsto h).norm.limsup_eq]
            exact Filter.limsup_le_limsup (Eventually.of_forall hnormN)
              (Filter.isCoboundedUnder_le_of_le atTop fun _ => norm_nonneg _) hbdd_ZK
          have hres := hlim_le.trans hZK_h
          simpa only [hej', hGh_eq_cp] using hres
        obtain ⟨C', _, hres⟩ := uniformityPowerMod_iterated_bound μ T cmod (a j) (ha0 j) (f j) (hf_m j) (hf1 j)
          hα0 hα1 l V hV_step 0 (Nat.zero_le l) (J - 1) (by omega) C hCpos.le hV0_bd
        have hm_eq : J - 1 + (l - 0) = (J + s - 1) + 1 := by
          clear * - hJ2
          change J - 1 + (s + 1 - 0) = (J + s - 1) + 1
          omega
        rw [hfirst] at hmod_zero
        simp only [↓reduceIte] at hmod_zero
        rw [hm_eq, hmod_zero cmod hcmod_ne0, Real.zero_rpow hα0.ne', mul_zero] at hres
        exact norm_le_zero_iff.mp hres
      · -- Subcase C: `isFirst = true` and `J = 1`
        have hJ1 : J = 1 := by omega
        subst hJ1
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        have hV0_eq : ∀ h : Fin l → ℤ, V 0 (Nat.zero_le l) h = ∫ x, cubeProd T (a 0) (f 0) l h x ∂μ := by
          intro h
          have hconst : ∀ N : ℕ, 1 ≤ N → ∫ x, cesaro N (Ph h x) ∂μ = ∫ x, cubeProd T (a 0) (f 0) l h x ∂μ := by
            intro N hN1
            dsimp only [cesaro]
            rw [integral_const_mul, integral_finset_sum _ (fun n _ =>
              (integrable_const (1 : ℝ)).mono' (hPh_meas h n).aestronglyMeasurable
                (Eventually.of_forall fun x => hPh1 h x n))]
            have hterm : ∀ n : ℕ, ∫ x, Ph h x n ∂μ = ∫ x, cubeProd T (a 0) (f 0) l h x ∂μ := by
              intro n
              simp_rw [hPh_factor h _ n, hFh_first hfirst, one_mul, Fin.prod_univ_one]
              exact (measurePreserving_intIterEquiv T hT (a 0 * (n : ℤ))).integral_comp'
                (g := cubeProd T (a 0) (f 0) l h)
            simp_rw [hterm]
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (by omega)), one_mul]
          exact tendsto_nhds_unique (hV0_tendsto h)
            (tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (hconst N hN).symm))
        have hV1_bd : ∀ tail : Fin (l - 1) → ℤ,
            ‖V 1 (by omega) tail‖ ≤
              1 * (uniformityPowerMod μ T (a 0) 1 (cubeProd T (a 0) (f 0) (l - 1) tail)) ^ (1 : ℝ) := by
          intro tail
          let Φ : X → ℂ := cubeProd T (a 0) (f 0) (l - 1) tail
          have hΦm : Measurable Φ := cubeProd_meas T (a 0) (f 0) (hf_m 0) _ _
          have hΦ1 : ∀ x, ‖Φ x‖ ≤ 1 := cubeProd_norm_le_one T (a 0) (f 0) (hf1 0) _ _
          have ht1 := hV_step 0 (by omega) tail
          have ht2 := tendsto_cesaro_corr_condExp μ (intIterEquiv T (a 0))
            (measurePreserving_intIterEquiv T hT (a 0)) Φ hΦm hΦ1
          have hseq_eq : ∀ H : ℕ,
              cesaro H (fun h : ℕ => V 0 (Nat.zero_le l)
                (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - 0 = (l - 1) + 1 by omega)))) =
              cesaro H (fun h : ℕ => ∫ x, Φ x * conj (Φ ((intIterEquiv T (a 0))^[h] x)) ∂μ) := by
            intro H
            unfold cesaro; congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            dsimp only
            rw [hV0_eq]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            have haux : ∀ (m : ℕ) (hm : m = (l - 1) + 1),
                cubeProd T (a 0) (f 0) m (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast hm)) x =
                cubeProd T (a 0) (f 0) ((l - 1) + 1) (Fin.cons (h : ℤ) tail) x := by
              rintro _ rfl; rfl
            have hcp_l : cubeProd T (a 0) (f 0) l
                (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - 0 = (l - 1) + 1 by omega))) x =
                cubeProd T (a 0) (f 0) ((l - 1) + 1) (Fin.cons (h : ℤ) tail) x :=
              haux l (by omega)
            refine (hcp_l.trans (cubeProd_cons T (a 0) (f 0) (l - 1) (h : ℤ) tail x)).trans ?_
            have hiter : (intIterEquiv T (a 0))^[h] x = intIter T (a 0 * (h : ℤ)) x := by
              change ((T.toEquiv ^ a 0) ^ h) x = (T.toEquiv ^ (a 0 * (h : ℤ))) x
              rw [← zpow_natCast (T.toEquiv ^ a 0) h, ← zpow_mul]
            have hΦ_real : ∀ y, conj (Φ y) = Φ y := fun y => Complex.conj_ofReal _
            change Φ (intIter T (a 0 * (h : ℤ)) x) * conj (Φ x) = Φ x * conj (Φ ((intIterEquiv T (a 0))^[h] x))
            rw [hiter, hΦ_real, hΦ_real, mul_comm]
          have hV1_eq : V 1 (by omega) tail =
              ∫ x, ((‖(μ[Φ | MeasurableSpace.invariants (intIter T (a 0))]) x‖ ^ 2 : ℝ) : ℂ) ∂μ :=
            tendsto_nhds_unique ht1 (ht2.congr fun H => (hseq_eq H).symm)
          have hce_mem : MemLp (μ[Φ | MeasurableSpace.invariants (intIter T (a 0))]) 2 μ :=
            (memLp_top_of_bound hΦm.aestronglyMeasurable 1 (Eventually.of_forall hΦ1)
              |>.mono_exponent le_top).condExp (by norm_num)
          have hof : ∫ x, ((‖(μ[Φ | MeasurableSpace.invariants (intIter T (a 0))]) x‖ ^ 2 : ℝ) : ℂ) ∂μ =
              ((∫ x, ‖(μ[Φ | MeasurableSpace.invariants (intIter T (a 0))]) x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
            integral_ofReal
          rw [hV1_eq, hof, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
            ← toReal_eLpNorm_two_sq_local hce_mem.aestronglyMeasurable, one_mul, Real.rpow_one]
          rfl
        obtain ⟨C', _, hres⟩ := uniformityPowerMod_iterated_bound μ T (a 0) (a 0) (ha0 0) (f 0) (hf_m 0) (hf1 0)
          zero_lt_one le_rfl l V hV_step 1 (by omega) 1 le_rfl 1 zero_le_one hV1_bd
        have hm_eq : 1 + (l - 1) = (1 + s - 1) + 1 := by dsimp only [l]; omega
        rw [hfirst] at hmod_zero
        simp only [↓reduceIte] at hmod_zero
        rw [hm_eq, hmod_zero (a 0) (ha0 0), Real.zero_rpow one_ne_zero, mul_zero] at hres
        exact norm_le_zero_iff.mp hres
  -- From `V l = 0` and `(val x l).re ≥ 0, (val x l).im = 0`, conclude `val x l = 0` a.e.
  have hre_int0 : ∫ x, (val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∂μ = 0 := by
    have hre_eq : (V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re =
        ∫ x, (val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∂μ := by
      dsimp only [V]
      have hint : Integrable (fun x => val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)) μ :=
        (integrable_const (1 : ℝ)).mono' (hval_meas l le_rfl _).aestronglyMeasurable
          (Eventually.of_forall fun x => hval1 x l le_rfl _)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [← hre_eq, hVl_zero, Complex.zero_re]
  have hae_val0 : ∀ᵐ x ∂μ, val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0 := by
    have hre_int : Integrable (fun x => (val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re) μ :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_re.measurable.comp (hval_meas l le_rfl _)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa using (Complex.abs_re_le_norm _).trans (hval1 x l le_rfl _))
    have hre0 := (integral_eq_zero_iff_of_nonneg (fun x => hval_re x) hre_int).mp hre_int0
    filter_upwards [hre0] with x hx
    exact Complex.ext hx (hval_im x)
  let X₁ : Set X := X₀ ∩ {x | val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0}
  have hX₁m : MeasurableSet X₁ :=
    hX₀m.inter ((hval_meas l le_rfl _) (measurableSet_singleton 0))
  have hX₁1 : μ X₁ = 1 := by
    have hcompl : μ X₁ᶜ = 0 := by
      rw [Set.compl_inter]
      refine measure_mono_null (Set.Subset.refl _) (measure_union_null ?_ ?_)
      · rw [measure_compl hX₀m (measure_ne_top μ _), hX₀1, measure_univ, tsub_self]
      · exact ae_iff.mp hae_val0
    rw [← compl_compl X₁, measure_compl hX₁m.compl (measure_ne_top μ _), hcompl, measure_univ, tsub_zero]
  refine ⟨X₁, hX₁m, hX₁1, fun x hx u hu => ?_⟩
  have hx₀ : x ∈ X₀ := hx.1
  have hxv : val x l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0 := hx.2
  have hiter0 : IteratedCesaroZero l (c x) := by
    have h0 := iteratedCesaroZero_of_val (val x) (hval_step x) hxv 0 (Nat.zero_le l)
    have heq : val x 0 (Nat.zero_le l) = c x := funext (hval0 x)
    rw [heq] at h0
    simpa only [Nat.sub_zero] using h0
  have hjoint0 := (display_5_3_joint_eq_iterated hPub (A x) (hA1 x) l hl2 (c x) (hc_tendsto x hx₀)).mp hiter0
  have hkill := hPub.hk09_local_seminorm_kill (A x) (hA1 x) s hs1 (c x) (hc_tendsto x hx₀) hjoint0 u hu
  refine hkill.congr fun N => ?_
  unfold cesaro; congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [A]; ring

private lemma condExp_re_im_zero {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ mX)
    {g : X → ℂ} (hg : Integrable g μ) (h0 : μ[g | m] =ᵐ[μ] 0) :
    μ[fun x => ((g x).re : ℂ) | m] =ᵐ[μ] 0 ∧ μ[fun x => ((g x).im : ℂ) | m] =ᵐ[μ] 0 := by
  have hre : μ[fun x => ((g x).re : ℂ) | m] =ᵐ[μ] fun x => (((μ[g | m]) x).re : ℂ) :=
    ((Complex.ofRealCLM.comp Complex.reCLM).comp_condExp_comm hg).symm
  have him : μ[fun x => ((g x).im : ℂ) | m] =ᵐ[μ] fun x => (((μ[g | m]) x).im : ℂ) :=
    ((Complex.ofRealCLM.comp Complex.imCLM).comp_condExp_comm hg).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hre, h0] with x hx1 hx2; rw [hx1, hx2]; simp
  · filter_upwards [him, h0] with x hx1 hx2; rw [hx1, hx2]; simp

/-- **Theorem 6.2(1), One-block killing**:
- If `isFirst = false` (a later stage `m ≥ 2`, `s ≥ 0`), `w_n = F (O.point n)` for an admissible
  orbit `O` and `F ∈ C(O.Space, ℂ)`, and `μ[f_j | Z_{J + s}(T)] =ᵐ 0`, then on a measurable conull
  set `X' ⊆ X`, `w_n * ∏_i f_i(T^{a_i n} x)` annihilates every `s`-step nilsequence.
- If `isFirst = true` (stage `m = 1`, `s ≥ 1`), `w_n ≡ 1`, and `μ[f_j | Z_{J + s - 1}(T)] =ᵐ 0`,
  then on a measurable conull set `X' ⊆ X`, `∏_i f_i(T^{a_i n} x)` annihilates every `s`-step
  nilsequence. -/
theorem thm_6_2_one_block
    (hPub : PublishedInputs)
    (isFirst : Bool)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hFirstF : isFirst = true → ∀ w, F w = 1)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : Fin J → X → ℂ) (hf : ∀ i, MemLp (f i) ⊤ μ)
    (s : ℕ) (hs : isFirst = true → 1 ≤ s)
    (j : Fin J) (hj : μ[f j | hostKraFactor μ T (J + s - if isFirst then 1 else 0)] =ᵐ[μ] 0) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, f i (intIter T (a i * n) x)))) atTop (𝓝 0) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hfirst_false : isFirst = false := by
      cases h : isFirst with
      | false => rfl
      | true => exact absurd (hs h) (by omega)
    rw [hfirst_false] at hj
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hj
    have htr := (thm_5_1_transfer hPub O hO F X μ T hT J hJ a ha ha0 f hf).2 ⟨j, hj⟩
    obtain ⟨Nset, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp htr)
    refine ⟨Nsetᶜ, hNm.compl, by rw [measure_compl hNm (measure_ne_top μ _), hN0, measure_univ, tsub_zero], ?_⟩
    intro x hx u hu
    rcases (by simpa [IsNilsequenceOfStep] using hu : ∃ c : ℂ, ∀ n : ℤ, u n = c) with ⟨c, hc⟩
    have hbase : Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin J, f i (intIter T (a i * n) x))) atTop (𝓝 0) := by
      by_contra hnot; exact hx (hsub hnot)
    have hmul := hbase.const_mul c
    rw [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    unfold cesaro
    rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; rw [hc n]
  · have hs1 : 1 ≤ s := by omega
    -- Scale `F` to `1`-bounded `F'` (preserving `F' ≡ 1` when `isFirst = true`)
    let bcfF : BoundedContinuousFunction O.Space ℂ := BoundedContinuousFunction.mkOfCompact F
    let MF : ℝ := if isFirst then 1 else max 1 ‖bcfF‖
    have hMF_pos : 0 < MF := by dsimp only [MF]; split_ifs <;> positivity
    let F' : C(O.Space, ℂ) := ⟨fun w => ((MF : ℂ)⁻¹) * F w, continuous_const.mul F.continuous⟩
    have hF'1 : ∀ w, ‖F' w‖ ≤ 1 := fun w => by
      dsimp only [F', ContinuousMap.coe_mk, MF]
      split_ifs with hf_t
      · rw [hFirstF hf_t w]; simp
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hw : ‖F w‖ ≤ ‖bcfF‖ := bcfF.norm_coe_le_norm w
        have hle : ‖F w‖ ≤ max 1 ‖bcfF‖ := hw.trans (le_max_right _ _)
        exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < max 1 ‖bcfF‖)).mpr (by linarith)
    have hF'_first : isFirst = true → ∀ w, F' w = 1 := fun hf_t w => by
      dsimp only [F', ContinuousMap.coe_mk, MF]
      rw [hf_t, hFirstF hf_t w]; simp
    -- Replace each `f i` by a measurable `1`-bounded scaled representative `g i`
    have hrep : ∀ i : Fin J, ∃ (Mi : ℝ) (gi : X → ℂ), 0 < Mi ∧ Measurable gi ∧ (∀ x, ‖gi x‖ ≤ 1) ∧
        (∀ᵐ x ∂μ, f i x = (Mi : ℂ) * gi x) := by
      intro i
      obtain ⟨M₀, hM₀pos, hM₀⟩ := exists_ae_bound_local (hf i)
      let M := max 1 M₀
      have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let raw : X → ℂ := (hf i).aestronglyMeasurable.mk (f i)
      have hraw_m : Measurable raw := (hf i).aestronglyMeasurable.measurable_mk
      have hraw_ae : f i =ᵐ[μ] raw := (hf i).aestronglyMeasurable.ae_eq_mk
      let gi : X → ℂ := fun x => if ‖raw x‖ ≤ M then ((M : ℂ)⁻¹) * raw x else 0
      refine ⟨M, gi, hMpos,
        Measurable.ite (measurableSet_le hraw_m.norm measurable_const) (measurable_const.mul hraw_m) measurable_const,
        fun x => ?_, ?_⟩
      · dsimp only [gi]; split_ifs with hle
        · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
          exact (inv_mul_le_iff₀ hMpos).mpr (by linarith)
        · simp
      · filter_upwards [hraw_ae, hM₀] with x hxeq hxbd
        have hle : ‖raw x‖ ≤ M := by rw [← hxeq]; exact hxbd.trans (le_max_right _ _)
        dsimp only [gi]; rw [if_pos hle, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne'),
          one_mul, hxeq]
    choose M g hMpos hgm hg1 hfg_ae using hrep
    -- Show `g j` is orthogonal to `Z_d`, hence so are `(g j ·).re` and `(g j ·).im`
    have hgj_orth : μ[g j | hostKraFactor μ T (J + s - if isFirst then 1 else 0)] =ᵐ[μ] 0 := by
      have hgj_eq : g j =ᵐ[μ] fun x => ((M j : ℂ)⁻¹) * f j x := by
        filter_upwards [hfg_ae j] with x hx
        rw [hx, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hMpos j).ne'), one_mul]
      have hce1 := condExp_congr_ae (m := hostKraFactor μ T (J + s - if isFirst then 1 else 0)) hgj_eq
      have hce2 := condExp_smul ((M j : ℂ)⁻¹) (f j) (hostKraFactor μ T (J + s - if isFirst then 1 else 0)) (μ := μ)
      filter_upwards [hce1, hce2, hj] with x hx1 hx2 hx3
      rw [hx1]
      change (μ[((M j : ℂ)⁻¹) • f j | _]) x = 0
      rw [hx2, Pi.smul_apply, hx3, Pi.zero_apply, smul_zero]
    have hgj_int : Integrable (g j) μ :=
      (integrable_const (1 : ℝ)).mono' (hgm j).aestronglyMeasurable (Eventually.of_forall (hg1 j))
    have hgj_re_im := condExp_re_im_zero (hostKraFactor_le μ T _) hgj_int hgj_orth
    -- For each `ε : Fin J → Bool`, define real 1-bounded functions `g_ε i` and apply `thm_6_2_one_block_real_bdd`
    let gpart : Bool → Fin J → X → ℝ := fun b i x => if b then (g i x).im else (g i x).re
    have hpart_sets : ∀ ε : Fin J → Bool, ∃ Xε : Set X, MeasurableSet Xε ∧ μ Xε = 1 ∧
        ∀ x ∈ Xε, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
          Tendsto (fun N => cesaro N (fun n : ℕ =>
            u n * (F' (O.point n) * ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))))
            atTop (𝓝 0) := by
      intro ε
      refine thm_6_2_one_block_real_bdd hPub isFirst O hO F' hF'1 hF'_first X μ T hT J hJ a ha ha0
        (fun i => gpart (ε i) i)
        (fun i => by dsimp only [gpart]; split_ifs <;> exact (by
          first | exact Complex.continuous_im.measurable.comp (hgm i)
                | exact Complex.continuous_re.measurable.comp (hgm i)))
        (fun i x => by
          dsimp only [gpart]; split_ifs
          · exact (Complex.abs_im_le_norm _).trans (hg1 i x)
          · exact (Complex.abs_re_le_norm _).trans (hg1 i x))
        s hs1 j ?_
      dsimp only [gpart]
      cases ε j
      · exact hgj_re_im.1
      · exact hgj_re_im.2
    choose Xε hXεm hXε1 hXε_kill using hpart_sets
    -- Countable conull set where `f i (T^{a_i n} x) = M i * g i (T^{a_i n} x)` for all `i, n`
    have horbit_eq : ∀ᵐ x ∂μ, ∀ (i : Fin J) (n : ℕ),
        f i (intIter T (a i * n) x) = (M i : ℂ) * g i (intIter T (a i * n) x) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro n
      exact (measurePreserving_intIter T hT (a i * n)).quasiMeasurePreserving.ae_eq_comp (hfg_ae i)
    obtain ⟨Nset, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp horbit_eq)
    let X' : Set X := Nsetᶜ ∩ ⋂ ε : Fin J → Bool, Xε ε
    have hX'm : MeasurableSet X' := hNm.compl.inter (MeasurableSet.iInter hXεm)
    have hX'1 : μ X' = 1 := by
      have hcompl : μ X'ᶜ = 0 := by
        rw [Set.compl_inter, compl_compl]
        refine measure_union_null hN0 ?_
        rw [show (⋂ ε : Fin J → Bool, Xε ε)ᶜ = ⋃ ε : Fin J → Bool, (Xε ε)ᶜ by simp]
        refine measure_iUnion_null fun ε => ?_
        rw [measure_compl (hXεm ε) (measure_ne_top μ _), hXε1 ε, measure_univ, tsub_self]
      rw [← compl_compl X', measure_compl hX'm.compl (measure_ne_top μ _), hcompl, measure_univ, tsub_zero]
    refine ⟨X', hX'm, hX'1, fun x hx u hu => ?_⟩
    have horb : ∀ (i : Fin J) (n : ℕ),
        f i (intIter T (a i * n) x) = (M i : ℂ) * g i (intIter T (a i * n) x) := by
      by_contra hnot; exact hx.1 (hNsub hnot)
    let Cscale : ℂ := (MF : ℂ) * ∏ i : Fin J, (M i : ℂ)
    have hsum_tend : Tendsto (fun N : ℕ =>
        Cscale * ∑ ε : Fin J → Bool, (Complex.I ^ boolWeight ε) *
          cesaro N (fun n : ℕ =>
            u n * (F' (O.point n) * ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))))
        atTop (𝓝 0) := by
      have h0 : Cscale * ∑ _ε : Fin J → Bool, (Complex.I ^ boolWeight _ε) * (0 : ℂ) = 0 := by simp
      rw [← h0]
      refine tendsto_const_nhds.mul (tendsto_finset_sum _ fun ε _ => ?_)
      exact tendsto_const_nhds.mul (hXε_kill ε x (Set.mem_iInter.mp hx.2 ε) u hu)
    refine hsum_tend.congr fun N => ?_
    unfold cesaro
    rw [Finset.mul_sum]
    have hrew : ∀ ε : Fin J → Bool,
        Cscale * ((Complex.I ^ boolWeight ε) * ((N : ℂ)⁻¹ *
          ∑ n ∈ Finset.range N, u n * (F' (O.point n) *
            ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ)))) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          Cscale * (Complex.I ^ boolWeight ε) * (u n * (F' (O.point n) *
            ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))) := by
      intro ε
      rw [← mul_assoc, mul_left_comm _ ((N : ℂ)⁻¹), Finset.mul_sum]
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hF_eq : F (O.point n) = (MF : ℂ) * F' (O.point n) := by
      dsimp only [F', ContinuousMap.coe_mk]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMF_pos.ne'), one_mul]
    have hprod_eq : ∏ i : Fin J, f i (intIter T (a i * n) x) =
        (∏ i : Fin J, (M i : ℂ)) * ∏ i : Fin J, g i (intIter T (a i * n) x) := by
      simp_rw [horb]; exact Finset.prod_mul_distrib
    have hsplit_g : ∏ i : Fin J, g i (intIter T (a i * n) x) =
        ∑ ε : Fin J → Bool, (Complex.I ^ boolWeight ε) *
          ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ) := by
      have hpt : ∀ i : Fin J, g i (intIter T (a i * n) x) =
          Complex.I * ((gpart true i (intIter T (a i * n) x) : ℝ) : ℂ) +
          ((gpart false i (intIter T (a i * n) x) : ℝ) : ℂ) := fun i => by
        dsimp only [gpart]; simp only [↓reduceIte, Bool.false_eq_true, mul_comm Complex.I, add_comm]
        exact (Complex.re_add_im _).symm
      simp_rw [hpt]
      rw [Fintype.prod_add]
      refine Fintype.sum_equiv
        { toFun := fun S i => decide (i ∈ S)
          invFun := fun ε => Finset.univ.filter fun i => ε i = true
          left_inv := fun S => by ext i; simp
          right_inv := fun ε => by funext i; cases h : ε i <;> simp [h] } _ _ fun S => ?_
      dsimp only [Equiv.coe_fn_mk]
      have hbw : boolWeight (fun i => decide (i ∈ S)) = S.card := by
        unfold boolWeight
        congr 1; ext i; simp
      rw [hbw]
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_prod_compl S (fun i => ((gpart (decide (i ∈ S)) i (intIter T (a i * n) x) : ℝ) : ℂ))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [hni]
    rw [hF_eq, hprod_eq, hsplit_g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by dsimp only [Cscale]; ring

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have ha1 : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hbx1 : ‖b x‖ ≤ 1 := hb x (Finset.mem_insert_self x s)
    calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := add_le_add
            (mul_le_mul_of_nonneg_left ha1 (norm_nonneg _))
            (mul_le_mul hbx1 (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
              (fun i hi => hb i (Finset.mem_insert_of_mem hi))) (norm_nonneg _) zero_le_one)
      _ = ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

set_option maxHeartbeats 800000 in
private lemma thm_6_2_propagate_real_zk
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha0 : ∀ i, a i ≠ 0)
    (g : Fin J → X → ℝ)
    (s : ℕ)
    (hg_zk : ∀ i, AEStronglyMeasurable[hostKraFactor μ T (J + s)] (g i) μ)
    (hg1 : ∀ i x, |g i x| ≤ 1)
    (hPrev : ∀ u : ℤ → ℂ, IsNilsequenceOfStep (J + s) u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (O.point n))) atTop (𝓝 0)) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ))))
          atTop (𝓝 0) := by
  let bcfF : BoundedContinuousFunction O.Space ℂ := BoundedContinuousFunction.mkOfCompact F
  let MF : ℝ := max 1 ‖bcfF‖
  have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_bd : ∀ w, ‖F w‖ ≤ MF := fun w => (bcfF.norm_coe_le_norm w).trans (le_max_right _ _)
  -- For each `m : ℕ` and `i : Fin J`, approximate `g i` in `L^1` with error `4^{-(m+1)}`
  have happrox : ∀ (m : ℕ) (i : Fin J),
      ∃ ψ : X → ℝ, Measurable ψ ∧ (∀ x, |ψ x| ≤ 1) ∧
        (∫ x, |g i x - ψ x| ∂μ) < ((4 : ℝ) ^ (m + 1))⁻¹ ∧
        ∀ᵐ x ∂μ, ∃ v : ℤ → ℂ, IsNilsequenceOfStep (J + s) v ∧
          ∀ n : ℕ, 1 ≤ n → ((ψ (intIter T (a i * n) x) : ℝ) : ℂ) = v n := by
    intro m i
    have hε : (0 : ℝ) < ((4 : ℝ) ^ (m + 1))⁻¹ := by positivity
    by_cases hpos : 0 < a i
    · obtain ⟨ψ, hψm, hψ1, hL1, hnil⟩ :=
        hPub.cfh11_nil_approx X μ T hT (J + s) (g i) (hg_zk i) (hg1 i) _ hε
      refine ⟨ψ, hψm, hψ1, hL1, ?_⟩
      filter_upwards [hnil] with x ⟨v, hv, hveq⟩
      refine ⟨fun n => v (a i * n), isNilsequenceOfStep_dilate hv (a i), fun n hn => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, a i = (k : ℤ) ∧ 1 ≤ k :=
        ⟨(a i).toNat, by omega, by omega⟩
      have hkn : a i * (n : ℤ) = ((k * n : ℕ) : ℤ) := by rw [hk.1]; push_cast; rfl
      rw [hkn, hveq (k * n) (by nlinarith [hk.2]), ← hkn]
    · have hneg : 0 < -a i := by have := ha0 i; omega
      have hgzk_symm : AEStronglyMeasurable[hostKraFactor μ T.symm (J + s)] (g i) μ :=
        aestronglyMeasurable_symm_of_zk X hPub μ T hT (J + s) (g i) (hg_zk i) (hg1 i)
      obtain ⟨ψ, hψm, hψ1, hL1, hnil⟩ :=
        hPub.cfh11_nil_approx X μ T.symm hT.symm (J + s) (g i) hgzk_symm (hg1 i) _ hε
      refine ⟨ψ, hψm, hψ1, hL1, ?_⟩
      filter_upwards [hnil] with x ⟨v, hv, hveq⟩
      refine ⟨fun n => v ((-a i) * n), isNilsequenceOfStep_dilate hv (-a i), fun n hn => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, -a i = (k : ℤ) ∧ 1 ≤ k :=
        ⟨(-a i).toNat, by omega, by omega⟩
      have hkn : (-a i) * (n : ℤ) = ((k * n : ℕ) : ℤ) := by rw [hk.1]; push_cast; rfl
      have hiter : intIter T (a i * (n : ℤ)) x = intIter T.symm ((k * n : ℕ) : ℤ) x := by
        rw [← hkn, intIter_symm_eq, neg_mul, neg_neg]
      rw [hiter, hveq (k * n) (by nlinarith [hk.2]), ← hkn]
  choose ψ hψm hψ1 hψL1 hψ_nil using happrox
  -- Apply Birkhoff ergodic theorem + Borel-Cantelli to `e_{m, i} x = |g i x - ψ m i x|`
  let err : ℕ → Fin J → X → ℝ := fun m i x => |g i x - ψ m i x|
  have herr_int : ∀ m i, Integrable (err m i) μ := fun m i =>
    (integrable_const (2 : ℝ)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (((hg_zk i).mono (hostKraFactor_le μ T _)).sub (hψm m i).aestronglyMeasurable))
      (Eventually.of_forall fun x => by
        dsimp only [err]
        rw [Real.norm_eq_abs, abs_abs]
        calc |g i x - ψ m i x| ≤ |g i x| + |ψ m i x| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hg1 i x) (hψ1 m i x)
          _ = 2 := by norm_num)
  let Lerr : ℕ → Fin J → X → ℝ := fun m i =>
    μ[err m i | MeasurableSpace.invariants (intIter T (a i) : X → X)]
  have hbirk : ∀ m i, ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x))
        atTop (𝓝 (Lerr m i x)) := by
    intro m i
    have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
      (measurePreserving_intIterEquiv T hT (a i)) (intIterEquiv T (a i)).measurable (herr_int m i)
    filter_upwards [hb] with x hx
    refine hx.congr fun N => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiter : (intIterEquiv T (a i))^[n] x = intIter T (a i * (n : ℤ)) x := by
      change ((T.toEquiv ^ a i) ^ n) x = (T.toEquiv ^ (a i * (n : ℤ))) x
      rw [← zpow_natCast (T.toEquiv ^ a i) n, ← zpow_mul]
    rw [hiter]
  -- Borel-Cantelli: `∑_m μ {x | 2^{-(m+1)} ≤ Lerr m i x} < ∞`
  have hbc : ∀ i : Fin J, ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, Lerr m i x ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
    intro i
    have hsum_ne_top : (∑' m : ℕ, μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i x}) ≠ ⊤ := by
      have hle_m : ∀ m : ℕ,
          μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i x} ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹) := by
        intro m
        have h0 : 0 ≤ᵐ[μ] Lerr m i :=
          condExp_nonneg (Eventually.of_forall fun x => abs_nonneg _)
        have hintL : Integrable (Lerr m i) μ := integrable_condExp
        have hmarkov := mul_meas_ge_le_integral_of_nonneg h0 hintL (((2 : ℝ) ^ (m + 1))⁻¹)
        have hint_eq : ∫ x, Lerr m i x ∂μ = ∫ x, err m i x ∂μ :=
          integral_condExp (invariants_le_ambient _)
        rw [hint_eq] at hmarkov
        have hsub : {x | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i x} ⊆ {x | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i x} :=
          fun _ h => le_of_lt (show ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i _ from h)
        have hreal : (μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i x}).toReal ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
          have h1 : ((2 : ℝ) ^ (m + 1))⁻¹ * (μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i x}).toReal ≤
              ((4 : ℝ) ^ (m + 1))⁻¹ := hmarkov.trans (hψL1 m i).le
          have h4 : ((4 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ := by
            rw [← mul_inv, ← mul_pow]; norm_num
          rw [h4] at h1
          exact le_of_mul_le_mul_left h1 (by positivity)
        calc μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i x}
            ≤ μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i x} := measure_mono hsub
          _ = ENNReal.ofReal (μ {x | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i x}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
          _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹) := ENNReal.ofReal_le_ofReal hreal
      have hgeom : (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹)) ≠ ⊤ := by
        have hsumm : Summable (fun m : ℕ => ((2 : ℝ) ^ (m + 1))⁻¹) := by
          have h1 : Summable (fun m : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
          refine h1.congr fun m => ?_
          rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum hle_m)
    have hae := ae_eventually_notMem hsum_ne_top
    filter_upwards [hae] with x hx
    filter_upwards [hx] with m hm
    exact not_lt.mp hm
  -- Combine all countable a.e. conditions into one measurable conull set `X'`
  have hall : ∀ᵐ x ∂μ,
      (∀ m i, ∃ v : ℤ → ℂ, IsNilsequenceOfStep (J + s) v ∧
        ∀ n : ℕ, 1 ≤ n → ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ) = v n) ∧
      (∀ m i, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x))
        atTop (𝓝 (Lerr m i x))) ∧
      (∀ i, ∀ᶠ m : ℕ in atTop, Lerr m i x ≤ ((2 : ℝ) ^ (m + 1))⁻¹) := by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro i; exact hψ_nil m i
    · rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro i; exact hbirk m i
    · rw [ae_all_iff]; exact hbc
  obtain ⟨Nset, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nsetᶜ, hNm.compl, by rw [measure_compl hNm (measure_ne_top μ _), hN0, measure_univ, tsub_zero], ?_⟩
  intro x hx u hu
  have hx_good : (∀ m i, ∃ v : ℤ → ℂ, IsNilsequenceOfStep (J + s) v ∧
        ∀ n : ℕ, 1 ≤ n → ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ) = v n) ∧
      (∀ m i, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x))
        atTop (𝓝 (Lerr m i x))) ∧
      (∀ i, ∀ᶠ m : ℕ in atTop, Lerr m i x ≤ ((2 : ℝ) ^ (m + 1))⁻¹) := by
    by_contra hnot; exact hx (hNsub hnot)
  obtain ⟨Mu, hMu_pos, hMu⟩ := isNilsequenceOfStep_bdd_local hu
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hbc_all : ∀ᶠ m : ℕ in atTop, ∀ i : Fin J, Lerr m i x ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
    Filter.eventually_all.mpr hx_good.2.2
  have hpow_small : ∀ᶠ m : ℕ in atTop, Mu * MF * (J : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ < δ / 3 := by
    have ht : Tendsto (fun m : ℕ => Mu * MF * (J : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹) atTop (𝓝 0) := by
      have h0 : Mu * MF * (J : ℝ) * 0 = 0 := by ring
      rw [← h0]
      refine tendsto_const_nhds.mul ?_
      have h2 : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m) * (1 / 2)) atTop (𝓝 (0 * (1 / 2))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      rw [zero_mul] at h2
      refine h2.congr fun m => ?_
      rw [pow_succ, one_div, inv_pow, mul_inv]
    exact (ht.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨m, hm_bc, hm_small⟩ := (hbc_all.and hpow_small).exists
  choose v hv_nil hv_eq using fun i => hx_good.1 m i
  -- Product nilsequence `w n = u n * ∏ i, v i n` has step `J + s`
  have hw_nil : IsNilsequenceOfStep (J + s) (fun n => u n * ∏ i : Fin J, v i n) :=
    isNilsequenceOfStep_mul
      (isNilsequenceOfStep_mono (by omega) hu)
      (isNilsequenceOfStep_finset_prod Finset.univ v (fun i _ => hv_nil i))
  have hprev_w : Tendsto (fun N => cesaro N (fun n : ℕ => (u n * ∏ i : Fin J, v i n) * F (O.point n)))
      atTop (𝓝 0) := hPrev _ hw_nil
  -- The approximant with `ψ m i` agrees with `w` for all `n ≥ 1`, hence also tends to `0`
  have hψ_tend0 : Tendsto (fun N => cesaro N (fun n : ℕ =>
      u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ))))
      atTop (𝓝 0) := by
    let c₀ : ℂ := u 0 * (F (O.point 0) * ∏ i : Fin J, ((ψ m i (intIter T (a i * (0 : ℕ)) x) : ℝ) : ℂ)) -
      (u 0 * ∏ i : Fin J, v i 0) * F (O.point 0)
    have hc₀_tend : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * c₀) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      simpa using h'.mul_const c₀
    have hsum := hprev_w.add hc₀_tend
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
    unfold cesaro
    rw [← mul_add]
    congr 1
    have hsplit_sum : ∀ f_s : ℕ → ℂ, ∑ n ∈ Finset.range N, f_s n =
        f_s 0 + ∑ n ∈ (Finset.range N).erase 0, f_s n := fun f_s =>
      (Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega))).symm
    rw [hsplit_sum, hsplit_sum]
    have htail : ∑ n ∈ (Finset.range N).erase 0, (u n * ∏ i : Fin J, v i n) * F (O.point n) =
        ∑ n ∈ (Finset.range N).erase 0,
          u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1
      have hprod : ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ) = ∏ i : Fin J, v i n :=
        Finset.prod_congr rfl fun i _ => hv_eq i n hn1
      rw [hprod]; ring
    rw [htail]; dsimp only [c₀]; simp only [Nat.cast_zero]; ring
  -- Error term is eventually `< δ / 3 + δ / 3`
  have herr_sum_tend : Tendsto (fun N : ℕ =>
      Mu * MF * ∑ i : Fin J, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x))
      atTop (𝓝 (Mu * MF * ∑ i : Fin J, Lerr m i x)) :=
    tendsto_const_nhds.mul (tendsto_finset_sum _ fun i _ => hx_good.2.1 m i)
  have herr_lim_lt : Mu * MF * ∑ i : Fin J, Lerr m i x < δ / 3 := by
    calc Mu * MF * ∑ i : Fin J, Lerr m i x
        ≤ Mu * MF * ∑ _i : Fin J, ((2 : ℝ) ^ (m + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hm_bc i) (by positivity)
      _ = Mu * MF * (J : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < δ / 3 := hm_small
  have hev1 := herr_sum_tend.eventually (gt_mem_nhds herr_lim_lt)
  have hev2 := (Metric.tendsto_atTop.mp hψ_tend0) (δ / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := (hev1.and (Filter.eventually_atTop.mpr hev2)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨h1, h2⟩
  rw [dist_zero_right] at h2 ⊢
  have hdiff : ‖cesaro N (fun n : ℕ =>
        u n * (F (O.point n) * ∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ))) -
      cesaro N (fun n : ℕ =>
        u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ)))‖ ≤
      Mu * MF * ∑ i : Fin J, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x) := by
    have hsub_eq : cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ))) -
        cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ))) =
        cesaro N (fun n : ℕ =>
          u n * F (O.point n) *
            (∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ) -
             ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ))) := by
      unfold cesaro
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsub_eq]
    calc ‖cesaro N _‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            ‖u n * F (O.point n) *
              (∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ) -
               ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ))‖ :=
          norm_cesaro_le_real_avg _ N
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            Mu * MF * ∑ i : Fin J, err m i (intIter T (a i * n) x) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
          rw [norm_mul, norm_mul]
          refine mul_le_mul (mul_le_mul (hMu n) (hF_bd _) (norm_nonneg _) hMu_pos)
            ?_ (norm_nonneg _) (by positivity)
          have htp := norm_prod_sub_prod_le Finset.univ
            (fun i => ((g i (intIter T (a i * n) x) : ℝ) : ℂ))
            (fun i => ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ))
            (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 i _)
            (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hψ1 m i _)
          refine htp.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = Mu * MF * ∑ i : Fin J, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter T (a i * n) x) := by
          rw [← Finset.mul_sum, mul_left_comm ((N : ℝ)⁻¹), Finset.sum_comm, Finset.mul_sum]
  calc ‖cesaro N (fun n : ℕ => u n * (F (O.point n) * ∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ)))‖
      ≤ ‖cesaro N (fun n : ℕ => u n * (F (O.point n) * ∏ i : Fin J, ((g i (intIter T (a i * n) x) : ℝ) : ℂ))) -
          cesaro N (fun n : ℕ => u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ)))‖ +
        ‖cesaro N (fun n : ℕ => u n * (F (O.point n) * ∏ i : Fin J, ((ψ m i (intIter T (a i * n) x) : ℝ) : ℂ)))‖ :=
        (norm_le_insert' _ _).trans_eq (add_comm _ _)
    _ < δ / 3 + δ / 3 := add_lt_add (hdiff.trans_lt h1) h2
    _ < δ := by linarith

/-- **Theorem 6.2(1), Propagation to later stages**:
if `F(O.point n)` annihilates every `(J + s)`-step nilsequence, then on a measurable conull set
`X' ⊆ X`, `F(O.point n) * ∏_i f_i(T^{a_i n} x)` annihilates every `s`-step nilsequence. -/
theorem thm_6_2_propagate
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 1 ≤ J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : Fin J → X → ℂ) (hf : ∀ i, MemLp (f i) ⊤ μ)
    (s : ℕ)
    (hPrev : ∀ u : ℤ → ℂ, IsNilsequenceOfStep (J + s) u →
      Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (O.point n))) atTop (𝓝 0)) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X', ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, f i (intIter T (a i * n) x)))) atTop (𝓝 0) := by
  let Z : SubSigma X := ⟨hostKraFactor μ T (J + s), hostKraFactor_le μ T (J + s)⟩
  let g : Fin J → X → ℂ := fun i => μ[f i | Z.ms]
  let h : Fin J → X → ℂ := fun i x => f i x - g i x
  have hg_mem : ∀ i, MemLp (g i) ⊤ μ := fun i => (hf i).condExp (by simp)
  have hh_mem : ∀ i, MemLp (h i) ⊤ μ := fun i => (hf i).sub (hg_mem i)
  have hh_orth : ∀ i, μ[h i | Z.ms] =ᵐ[μ] 0 := by
    intro i
    have hsub := condExp_sub ((hf i).integrable (by simp)) ((hg_mem i).integrable (by simp)) Z.ms
    have hidem := condExp_condExp_of_le (le_refl Z.ms) Z.le (f := f i) (μ := μ)
    filter_upwards [hsub, hidem] with x hx1 hx2
    change (μ[f i - g i | Z.ms]) x = 0
    rw [hx1, Pi.sub_apply]
    dsimp only [g] at hx2 ⊢
    rw [hx2, sub_self]
  -- Nonempty subset `S ⊆ Fin J` terms vanish by `thm_6_2_one_block` (`isFirst := false`)
  have hS_kill : ∀ S : Finset (Fin J), S.Nonempty →
      ∃ XS : Set X, MeasurableSet XS ∧ μ XS = 1 ∧
        ∀ x ∈ XS, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
          Tendsto (fun N => cesaro N (fun n : ℕ =>
            u n * (F (O.point n) * ∏ i : Fin J, (if i ∈ S then h i else g i) (intIter T (a i * n) x))))
            atTop (𝓝 0) := by
    intro S ⟨j, hjS⟩
    refine thm_6_2_one_block hPub false O hO F (by simp) X μ T hT J hJ a ha ha0
      (fun i => if i ∈ S then h i else g i)
      (fun i => by split_ifs; exact hh_mem i; exact hg_mem i)
      s (by simp) j ?_
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, hjS]
    exact hh_orth j
  choose XS hXSm hXS1 hXS_kill using fun S : {S : Finset (Fin J) // S.Nonempty} => hS_kill S.1 S.2
  -- Empty subset (`∏ i, g i`): rescale & split into real/imag `1`-bounded `Z_{J+s}`-measurable parts
  have hg_rep : ∀ i : Fin J, ∃ (Mi : ℝ) (gi : X → ℂ), 0 < Mi ∧
      AEStronglyMeasurable[Z.ms] gi μ ∧ (∀ x, ‖gi x‖ ≤ 1) ∧
      (∀ᵐ x ∂μ, g i x = (Mi : ℂ) * gi x) := by
    intro i
    obtain ⟨M₀, hM₀pos, hM₀⟩ := exists_ae_bound_local (hg_mem i)
    let M := max 1 M₀
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let gi : X → ℂ := fun x => if ‖g i x‖ ≤ M then ((M : ℂ)⁻¹) * g i x else 0
    have hgi_ae : g i =ᵐ[μ] fun x => (M : ℂ) * gi x := by
      filter_upwards [hM₀] with x hx
      have hle : ‖g i x‖ ≤ M := hx.trans (le_max_right _ _)
      dsimp only [gi]; rw [if_pos hle, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne'), one_mul]
    have hgi_eq : gi =ᵐ[μ] fun x => ((M : ℂ)⁻¹) * g i x := by
      filter_upwards [hM₀] with x hx
      dsimp only [gi]; rw [if_pos (hx.trans (le_max_right _ _))]
    have hgi_zk : AEStronglyMeasurable[Z.ms] gi μ :=
      ((aestronglyMeasurable_const.mul stronglyMeasurable_condExp.aestronglyMeasurable)).congr hgi_eq.symm
    refine ⟨M, gi, hMpos, hgi_zk, fun x => ?_, hgi_ae⟩
    dsimp only [gi]; split_ifs with hle
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
      exact (inv_mul_le_iff₀ hMpos).mpr (by linarith)
    · simp
  choose M g1 hMpos hg1_zk hg1_bd hgg1_ae using hg_rep
  let gpart : Bool → Fin J → X → ℝ := fun b i x => if b then (g1 i x).im else (g1 i x).re
  have hpart_kill : ∀ ε : Fin J → Bool, ∃ Xε : Set X, MeasurableSet Xε ∧ μ Xε = 1 ∧
      ∀ x ∈ Xε, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))))
          atTop (𝓝 0) := by
    intro ε
    refine thm_6_2_propagate_real_zk hPub O hO F X μ T hT J hJ a ha0
      (fun i => gpart (ε i) i) s
      (fun i => by
        dsimp only [gpart]; split_ifs
        · exact Complex.continuous_im.comp_aestronglyMeasurable (hg1_zk i)
        · exact Complex.continuous_re.comp_aestronglyMeasurable (hg1_zk i))
      (fun i x => by
        dsimp only [gpart]; split_ifs
        · exact (Complex.abs_im_le_norm _).trans (hg1_bd i x)
        · exact (Complex.abs_re_le_norm _).trans (hg1_bd i x))
      hPrev
  choose Xε hXεm hXε1 hXε_kill using hpart_kill
  have horbit_eq : ∀ᵐ x ∂μ, ∀ (i : Fin J) (n : ℕ),
      g i (intIter T (a i * n) x) = (M i : ℂ) * g1 i (intIter T (a i * n) x) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter T hT (a i * n)).quasiMeasurePreserving.ae_eq_comp (hgg1_ae i)
  obtain ⟨Nset, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp horbit_eq)
  let X' : Set X := Nsetᶜ ∩ (⋂ S : {S : Finset (Fin J) // S.Nonempty}, XS S) ∩ (⋂ ε : Fin J → Bool, Xε ε)
  have hX'm : MeasurableSet X' :=
    (hNm.compl.inter (MeasurableSet.iInter hXSm)).inter (MeasurableSet.iInter hXεm)
  have hX'1 : μ X' = 1 := by
    have hcompl : μ X'ᶜ = 0 := by
      rw [Set.compl_inter, Set.compl_inter, compl_compl]
      refine measure_union_null (measure_union_null hN0 ?_) ?_
      · rw [show (⋂ S : {S : Finset (Fin J) // S.Nonempty}, XS S)ᶜ =
            ⋃ S : {S : Finset (Fin J) // S.Nonempty}, (XS S)ᶜ by simp]
        refine measure_iUnion_null fun S => ?_
        rw [measure_compl (hXSm S) (measure_ne_top μ _), hXS1 S, measure_univ, tsub_self]
      · rw [show (⋂ ε : Fin J → Bool, Xε ε)ᶜ = ⋃ ε : Fin J → Bool, (Xε ε)ᶜ by simp]
        refine measure_iUnion_null fun ε => ?_
        rw [measure_compl (hXεm ε) (measure_ne_top μ _), hXε1 ε, measure_univ, tsub_self]
    rw [← compl_compl X', measure_compl hX'm.compl (measure_ne_top μ _), hcompl, measure_univ, tsub_zero]
  refine ⟨X', hX'm, hX'1, fun x hx u hu => ?_⟩
  have horb : ∀ (i : Fin J) (n : ℕ),
      g i (intIter T (a i * n) x) = (M i : ℂ) * g1 i (intIter T (a i * n) x) := by
    by_contra hnot; exact hx.1.1 (hNsub hnot)
  -- Empty-set term `∏ i, g i` tends to `0`
  have h0_tend : Tendsto (fun N : ℕ => cesaro N (fun n : ℕ =>
      u n * (F (O.point n) * ∏ i : Fin J, g i (intIter T (a i * n) x)))) atTop (𝓝 0) := by
    let Cscale : ℂ := ∏ i : Fin J, (M i : ℂ)
    have hsum : Tendsto (fun N : ℕ =>
        Cscale * ∑ ε : Fin J → Bool, (Complex.I ^ boolWeight ε) *
          cesaro N (fun n : ℕ =>
            u n * (F (O.point n) * ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))))
        atTop (𝓝 0) := by
      have h0 : Cscale * ∑ _ε : Fin J → Bool, (Complex.I ^ boolWeight _ε) * (0 : ℂ) = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun ε _ =>
        tendsto_const_nhds.mul (hXε_kill ε x (Set.mem_iInter.mp hx.2 ε) u hu))
    refine hsum.congr fun N => ?_
    unfold cesaro
    rw [Finset.mul_sum]
    have hrew : ∀ ε : Fin J → Bool,
        Cscale * ((Complex.I ^ boolWeight ε) * ((N : ℂ)⁻¹ *
          ∑ n ∈ Finset.range N, u n * (F (O.point n) *
            ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ)))) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          Cscale * (Complex.I ^ boolWeight ε) * (u n * (F (O.point n) *
            ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ))) := fun ε => by
      rw [← mul_assoc, mul_left_comm _ ((N : ℂ)⁻¹), Finset.mul_sum]
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hprod_eq : ∏ i : Fin J, g i (intIter T (a i * n) x) =
        Cscale * ∏ i : Fin J, g1 i (intIter T (a i * n) x) := by
      simp_rw [horb]; exact Finset.prod_mul_distrib
    have hsplit : ∏ i : Fin J, g1 i (intIter T (a i * n) x) =
        ∑ ε : Fin J → Bool, (Complex.I ^ boolWeight ε) *
          ∏ i : Fin J, ((gpart (ε i) i (intIter T (a i * n) x) : ℝ) : ℂ) := by
      have hpt : ∀ i : Fin J, g1 i (intIter T (a i * n) x) =
          Complex.I * ((gpart true i (intIter T (a i * n) x) : ℝ) : ℂ) +
          ((gpart false i (intIter T (a i * n) x) : ℝ) : ℂ) := fun i => by
        dsimp only [gpart]; simp only [↓reduceIte, Bool.false_eq_true, mul_comm Complex.I, add_comm]
        exact (Complex.re_add_im _).symm
      simp_rw [hpt]; rw [Fintype.prod_add]
      refine Fintype.sum_equiv
        { toFun := fun S i => decide (i ∈ S)
          invFun := fun ε => Finset.univ.filter fun i => ε i = true
          left_inv := fun S => by ext i; simp
          right_inv := fun ε => by funext i; cases h : ε i <;> simp [h] } _ _ fun S => ?_
      dsimp only [Equiv.coe_fn_mk]
      have hbw : boolWeight (fun i => decide (i ∈ S)) = S.card := by
        unfold boolWeight; congr 1; ext i; simp
      rw [hbw, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
      congr 1
      rw [← Finset.prod_mul_prod_compl S (fun i => ((gpart (decide (i ∈ S)) i (intIter T (a i * n) x) : ℝ) : ℂ))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ S := Finset.mem_compl.mp hi; simp [hni]
    rw [hprod_eq, hsplit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring
  -- Sum over all `S : Finset (Fin J)` of the expanded product `∏ i, (g i + h i)`
  have hall_S : Tendsto (fun N : ℕ =>
      ∑ S : Finset (Fin J), cesaro N (fun n : ℕ =>
        u n * (F (O.point n) * ∏ i : Fin J, (if i ∈ S then h i else g i) (intIter T (a i * n) x))))
      atTop (𝓝 0) := by
    have h0 : ∑ _S : Finset (Fin J), (0 : ℂ) = 0 := by simp
    rw [← h0]
    refine tendsto_finset_sum _ fun S _ => ?_
    by_cases hS : S.Nonempty
    · exact hXS_kill ⟨S, hS⟩ x (Set.mem_iInter.mp hx.1.2 ⟨S, hS⟩) u hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using h0_tend
  refine hall_S.congr fun N => ?_
  unfold cesaro
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpt : ∀ i : Fin J, f i (intIter T (a i * n) x) =
      h i (intIter T (a i * n) x) + g i (intIter T (a i * n) x) := fun i => by
    dsimp only [h]; ring
  simp_rw [hpt, Fintype.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1; congr 1
  rw [← Finset.prod_mul_prod_compl S (fun i => (if i ∈ S then h i else g i) (intIter T (a i * n) x))]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => by simp [hi]
  · refine Finset.prod_congr rfl fun i hi => by
      have hni : i ∉ S := Finset.mem_compl.mp hi; simp [hni]

/-- **Non-standard ergodic target `Z_K(S)` vanishing (bounded case, `M = 2, q = 0`)**:
on any (possibly non-standard) invertible ergodic target `(Y, ν, S)` with distinct nonzero speeds
`b : Fin K → ℤ` (`K ≥ 1`), bounded `g_i`, and `ν[g_{i₀} | hostKraFactorGeneral ν S K] =ᵐ 0`,
if `E_{n < N} w_n ∏_i g_i(S^{b_i n} y)` converges a.e. for a bounded weight `w`, its limit is `0`
a.e. (the paper §6.1, end of proof of Theorem 6.2(1)). -/
theorem thm_6_2_nonstandard_target_bounded
    (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (w : ℕ → ℂ) (hw : ∃ M : ℝ, ∀ n, ‖w n‖ ≤ M)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν)
    (hconv : ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 L))
    (i₀ : Fin K) (hi₀ : ν[g i₀ | hostKraFactorGeneral ν S K] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 0) := by
  let h : ℕ → Y → ℂ := fun r => if hr : r < K then g ⟨r, hr⟩ else 0
  have hh : ∀ r, MemLp (h r) ⊤ ν := by
    intro r
    dsimp only [h]
    split_ifs with hr
    · exact hg ⟨r, hr⟩
    · exact MemLp.zero
  obtain ⟨Ks, mKs_met, hKs_comp, mKs, hKs_borel, hKs_std, μs, hμs_prob, Ss, hSs_mp,
    Φ, φ, hΦ_mp, hΦ_comm, hΦ_ae, hφ_bdd⟩ :=
      exists_compact_shift_coding_inv ν S hS.toMeasurePreserving h hh
  let Ssm : Ks ≃ᵐ Ks := Ss.toMeasurableEquiv
  have hSsm_mp : MeasurePreserving Ssm μs μs := hSs_mp
  have hΦ_comm' : ∀ y, Φ (S y) = Ssm (Φ y) := hΦ_comm
  have hmap : ν.map Φ = μs := hΦ_mp.map_eq
  let φK : Fin K → Ks → ℂ := fun i => φ i.val
  have hφK_memLp : ∀ i : Fin K, MemLp (φK i) ⊤ μs := by
    intro i
    refine memLp_top_of_bound (φ i.val).continuous.aestronglyMeasurable
      ((eLpNorm (h i.val) ⊤ ν).toReal) (Eventually.of_forall fun z => hφ_bdd i.val z)
  have hφK_ae : ∀ i : Fin K, ∀ᵐ y ∂ν, φK i (Φ y) = g i y := by
    intro i
    filter_upwards [hΦ_ae i.val] with y hy
    simpa [φK, h, i.isLt] using hy
  have hle_gen : MeasurableSpace.comap Φ (hostKraFactor μs Ssm K) ≤
      hostKraFactorGeneral ν S K := by
    have h1 : MeasurableSpace.comap Φ (hostKraFactor (ν.map Φ) Ssm K) ≤
        hostKraFactorGeneral ν S K := by
      unfold hostKraFactorGeneral
      exact le_iSup_of_le Ks <| le_iSup_of_le mKs <| le_iSup_of_le hKs_std <|
        le_iSup_of_le Ssm <| le_iSup_of_le Φ <| le_iSup_of_le hΦ_mp.measurable <|
        le_iSup_of_le hΦ_comm' le_rfl
    simpa [hmap] using h1
  have hcomap_le : MeasurableSpace.comap Φ (hostKraFactor μs Ssm K) ≤ ‹MeasurableSpace Y› :=
    hle_gen.trans (hostKraFactorGeneral_le ν S K)
  have hgi0_comap : ν[g i₀ | MeasurableSpace.comap Φ (hostKraFactor μs Ssm K)] =ᵐ[ν] 0 := by
    have htower := condExp_condExp_of_le hle_gen (hostKraFactorGeneral_le ν S K)
      (f := g i₀) (μ := ν)
    have hce0 : ν[ν[g i₀ | hostKraFactorGeneral ν S K] |
        MeasurableSpace.comap Φ (hostKraFactor μs Ssm K)] =ᵐ[ν] 0 := by
      refine (condExp_congr_ae hi₀).trans ?_
      simp
    exact htower.symm.trans hce0
  have hφi0_comap : ν[(φK i₀) ∘ Φ | MeasurableSpace.comap Φ (hostKraFactor μs Ssm K)] =ᵐ[ν] 0 :=
    (condExp_congr_ae (hφK_ae i₀)).trans hgi0_comap
  have hφi0_zk : μs[φK i₀ | hostKraFactor μs Ssm K] =ᵐ[μs] 0 :=
    condExp_zero_of_comap_zero Φ hΦ_mp ⟨hostKraFactor μs Ssm K, hostKraFactor_le μs Ssm K⟩
      (φK i₀) ((hφK_memLp i₀).integrable le_top) hφi0_comap
  have hae_orbit : ∀ᵐ y ∂ν, ∀ n : ℕ, ∀ i : Fin K,
      φK i (intIter Ssm (b i * n) (Φ y)) = g i (intIter S (b i * n) y) := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro i
    have hmp_iter : MeasurePreserving (intIter S (b i * n)) ν ν :=
      measurePreserving_intIter S hS.toMeasurePreserving (b i * n)
    have hae_shift : ∀ᵐ y ∂ν, φK i (Φ (intIter S (b i * n) y)) = g i (intIter S (b i * n) y) :=
      hmp_iter.quasiMeasurePreserving.ae (hφK_ae i)
    filter_upwards [hae_shift] with y hy
    rw [← factor_intIter_comm_local S Ssm Φ hΦ_comm' (b i * n) y]
    exact hy
  let convSet : Set Ks := {z : Ks | ∃ L : ℂ,
    Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) z)))
      atTop (𝓝 L)}
  have hconv_Φ : ∀ᵐ y ∂ν, Φ y ∈ convSet := by
    filter_upwards [hconv, hae_orbit] with y ⟨L, hL⟩ horb
    refine ⟨L, ?_⟩
    have heq : (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) (Φ y)))) =
      (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) := by
      funext N
      unfold cesaro
      refine congrArg ((N : ℂ)⁻¹ * ·) ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      refine congrArg (w n * ·) ?_
      exact Finset.prod_congr rfl fun i _ => horb n i
    rw [heq]
    exact hL
  have hconvSet_meas : MeasurableSet convSet := by
    let A : ℕ → Ks → ℂ := fun N z =>
      cesaro N (fun n : ℕ => w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) z))
    have hA_meas : ∀ N, Measurable (A N) := by
      intro N
      unfold A cesaro
      refine measurable_const.mul ?_
      refine Finset.measurable_sum _ fun n _ => measurable_const.mul ?_
      refine Finset.measurable_prod _ fun i _ => ?_
      exact (φ i.val).continuous.measurable.comp (measurable_intIter Ssm (b i * n))
    have hcauchy : convSet = {z : Ks | CauchySeq (fun N => A N z)} := by
      ext z
      exact ⟨fun ⟨L, hL⟩ => hL.cauchySeq, fun hc => cauchySeq_tendsto_of_complete hc⟩
    rw [hcauchy]
    simp only [Metric.cauchySeq_iff, Filter.atTop_basis.mem_iff]
    have hrat : {z : Ks | ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (A m z) (A n z) < ε} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
          {z : Ks | dist (A m z) (A n z) < ((k : ℝ) + 1)⁻¹} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hz k
        exact hz (((k : ℝ) + 1)⁻¹) (by positivity)
      · intro hz ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        have hkpos : ((k : ℝ) + 1)⁻¹ < ε := by
          have h1 : ε⁻¹ < (k : ℝ) + 1 := lt_trans hk (by linarith)
          exact inv_lt_of_inv_lt₀ hε h1
        obtain ⟨N, hN⟩ := hz k
        exact ⟨N, fun m hm n hn => lt_trans (hN m hm n hn) hkpos⟩
    rw [hrat]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt ((hA_meas m).dist (hA_meas n)) measurable_const
  have hconv_μs : ∀ᵐ z ∂μs, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) z)))
        atTop (𝓝 L) := by
    have h0 : μs convSetᶜ = 0 := by
      rw [← hmap, Measure.map_apply hΦ_mp.measurable hconvSet_meas.compl]
      exact ae_iff.mp hconv_Φ
    exact ae_iff.mpr h0
  have hzero_μs : ∀ᵐ z ∂μs,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) z)))
        atTop (𝓝 0) :=
    cor_4_6_target_zk hPub Ks μs Ssm hSsm_mp K hK b hb hb0 w hw φK hφK_memLp
      hconv_μs i₀ hφi0_zk
  have hzero_Φ : ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) (Φ y)))) atTop (𝓝 0) :=
    hΦ_mp.quasiMeasurePreserving.ae hzero_μs
  filter_upwards [hzero_Φ, hae_orbit] with y hy horb
  have heq : (fun N => cesaro N (fun n : ℕ =>
      w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) =
    (fun N => cesaro N (fun n : ℕ =>
      w n * ∏ i : Fin K, φK i (intIter Ssm (b i * n) (Φ y)))) := by
    funext N
    unfold cesaro
    refine congrArg ((N : ℂ)⁻¹ * ·) ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    refine congrArg (w n * ·) ?_
    exact Finset.prod_congr rfl fun i _ => (horb n i).symm
  rw [heq]
  exact hy

end ReturnTimes
