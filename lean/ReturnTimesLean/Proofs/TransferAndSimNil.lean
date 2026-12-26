-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Proofs.TransferAndSimNilBase
import ReturnTimesLean.Proofs.NilManifoldRealization
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal Manifold

/-! ### Global non-ergodic maximal distal factor via cutoff, Gram--Schmidt, and exhaustion -/

private lemma c5a_lintegral_mul_condExp {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (φ : Y → ℝ≥0∞) (hφ : Measurable[A.ms] φ)
    (g : Y → ℝ) (hg_int : Integrable g ν) (hg_nn : ∀ y, 0 ≤ g y) :
    ∫⁻ y, φ y * ENNReal.ofReal (g y) ∂ν =
    ∫⁻ y, φ y * ENNReal.ofReal ((ν[g | A.ms]) y) ∂ν := by
  have hce_nn : ∀ᵐ y ∂ν, 0 ≤ (ν[g | A.ms]) y := condExp_nonneg (Eventually.of_forall hg_nn)
  have hstep : ∀ n : ℕ,
      ∫⁻ y, min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal (g y) ∂ν =
      ∫⁻ y, min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal ((ν[g | A.ms]) y) ∂ν := by
    intro n
    let ψ : Y → ℝ := fun y => (min (φ y) (n : ℝ≥0∞)).toReal
    have hψ_sm : StronglyMeasurable[A.ms] ψ :=
      ((hφ.min measurable_const).ennreal_toReal).stronglyMeasurable
    have hψ_nn : ∀ y, 0 ≤ ψ y := fun _ => ENNReal.toReal_nonneg
    have hψ_le : ∀ y, ψ y ≤ (n : ℝ) := fun y => by
      have h1 : min (φ y) (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) := min_le_right _ _
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) h1
    have hψ_of : ∀ y, ENNReal.ofReal (ψ y) = min (φ y) (n : ℝ≥0∞) := fun y =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
    have hprod_int : Integrable (fun y => ψ y * g y) ν :=
      (hg_int.norm.const_mul (n : ℝ)).mono'
        ((hψ_sm.mono A.le).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn y)]
          exact mul_le_mul_of_nonneg_right (hψ_le y) (norm_nonneg _))
    have hce_mul := condExp_mul_of_stronglyMeasurable_left hψ_sm hprod_int hg_int
    have hint_eq : ∫ y, ψ y * g y ∂ν = ∫ y, ψ y * (ν[g | A.ms]) y ∂ν := by
      rw [← integral_condExp A.le (f := fun y => ψ y * g y)]
      exact integral_congr_ae hce_mul
    have hce_prod_int : Integrable (fun y => ψ y * (ν[g | A.ms]) y) ν :=
      (integrable_condExp.norm.const_mul (n : ℝ)).mono'
        ((hψ_sm.mono A.le).aestronglyMeasurable.mul
          (stronglyMeasurable_condExp.mono A.le).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn y)]
          exact mul_le_mul_of_nonneg_right (hψ_le y) (norm_nonneg _))
    have hL : ∫⁻ y, min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal (g y) ∂ν =
        ENNReal.ofReal (∫ y, ψ y * g y ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun y => mul_nonneg (hψ_nn y) (hg_nn y))]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (hψ_nn y), hψ_of y]
    have hR : ∫⁻ y, min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal ((ν[g | A.ms]) y) ∂ν =
        ENNReal.ofReal (∫ y, ψ y * (ν[g | A.ms]) y ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hce_prod_int
        (hce_nn.mono fun y hy => mul_nonneg (hψ_nn y) hy)]
      refine lintegral_congr_ae (hce_nn.mono fun y _ => ?_)
      dsimp only; rw [ENNReal.ofReal_mul (hψ_nn y), hψ_of y]
    rw [hL, hR, hint_eq]
  have hsup_eq : ∀ (w : Y → ℝ≥0∞),
      (fun y => φ y * w y) = fun y => ⨆ n : ℕ, min (φ y) (n : ℝ≥0∞) * w y := by
    intro w; funext y
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun _ => min_le_left _ _)
    by_cases htop : φ y = ⊤
    · rw [htop]; simp [ENNReal.iSup_natCast]
    · obtain ⟨n, hn⟩ := exists_nat_ge (φ y).toReal
      refine le_iSup_of_le n ?_
      rw [min_eq_left]
      calc φ y = ENNReal.ofReal (φ y).toReal := (ENNReal.ofReal_toReal htop).symm
        _ ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal hn
        _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hmL : ∀ n : ℕ, AEMeasurable (fun y => min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal (g y)) ν := fun n =>
    (((hφ.mono A.le le_rfl).min measurable_const).aemeasurable).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable hg_int.aestronglyMeasurable.aemeasurable)
  have hmR : ∀ n : ℕ, AEMeasurable (fun y => min (φ y) (n : ℝ≥0∞) * ENNReal.ofReal ((ν[g | A.ms]) y)) ν := fun n =>
    (((hφ.mono A.le le_rfl).min measurable_const).aemeasurable).mul
      (ENNReal.measurable_ofReal.comp ((stronglyMeasurable_condExp.mono A.le).measurable)).aemeasurable
  have hmono : ∀ (w : Y → ℝ≥0∞), ∀ᵐ y ∂ν, Monotone fun n : ℕ => min (φ y) (n : ℝ≥0∞) * w y :=
    fun w => Eventually.of_forall fun y m n hmn =>
      mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hmn)) zero_le
  rw [hsup_eq (fun y => ENNReal.ofReal (g y)), hsup_eq (fun y => ENNReal.ofReal ((ν[g | A.ms]) y)),
    lintegral_iSup' hmL (hmono _), lintegral_iSup' hmR (hmono _)]
  exact iSup_congr hstep

private lemma c5a_cs_sq {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f g : Y → ℂ) (hf2 : Integrable (fun y => ‖f y‖ ^ 2) μ)
    (hg2 : Integrable (fun y => ‖g y‖ ^ 2) μ)
    (hfg : Integrable (fun y => f y * conj (g y)) μ) :
    ‖∫ y, f y * conj (g y) ∂μ‖ ^ 2 ≤ (∫ y, ‖f y‖ ^ 2 ∂μ) * (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  let A : ℝ := ∫ y, ‖f y‖ ^ 2 ∂μ
  let B : ℝ := ∫ y, ‖g y‖ ^ 2 ∂μ
  let C : ℝ := ∫ y, ‖f y‖ * ‖g y‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfg_norm : Integrable (fun y => ‖f y‖ * ‖g y‖) μ :=
    hfg.norm.congr (Eventually.of_forall fun y => by simp [norm_mul])
  have hleC : ‖∫ y, f y * conj (g y) ∂μ‖ ≤ C := by
    calc ‖∫ y, f y * conj (g y) ∂μ‖
        ≤ ∫ y, ‖f y * conj (g y)‖ ∂μ := norm_integral_le_integral_norm _
      _ = C := integral_congr_ae (Eventually.of_forall fun y => by simp [norm_mul])
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := by
    intro t
    have hnn : 0 ≤ ∫ y, (t * ‖f y‖ - ‖g y‖) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun y => (t * ‖f y‖ - ‖g y‖) ^ 2) =
        fun y => (t ^ 2 * ‖f y‖ ^ 2 - (2 * t) * (‖f y‖ * ‖g y‖)) + ‖g y‖ ^ 2 := by
      funext y; ring
    have h1 : Integrable (fun y => t ^ 2 * ‖f y‖ ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun y => (2 * t) * (‖f y‖ * ‖g y‖)) μ := hfg_norm.const_mul (2 * t)
    have h12 : Integrable (fun y => t ^ 2 * ‖f y‖ ^ 2 - (2 * t) * (‖f y‖ * ‖g y‖)) μ := h1.sub h2
    rw [hexp, integral_add h12 hg2, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnn
    dsimp only [A, B, C]; linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA0, zero_mul, zero_sub] at hq
        have hcancel : 2 * C * ((B + 1) / (2 * C)) = B + 1 := mul_div_cancel₀ _ (by positivity)
        linarith
      rw [hC0, hA0]; simp
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (C / A)
      have h1 : A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A := by
        field_simp [hAp.ne']; ring
      rw [h1] at hq
      have h2 : C ^ 2 / A ≤ B := by linarith
      exact (div_le_iff₀ hAp).mp h2 |>.trans_eq (mul_comm B A)
  exact (pow_le_pow_left₀ (norm_nonneg _) hleC 2).trans hC2

private lemma c5a_Mcl_mul_unbdd {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M)
      (hcb : ∀ y, ‖c y‖ ≤ M) (w : Lp ℂ 2 ν), w ∈ M_cl →
      c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl)
    {w : Lp ℂ 2 ν} (hw : w ∈ M_cl) {α : Y → ℂ} (hα : Measurable[A.ms] α)
    (hmem : MemLp (fun y => α y * (w : Y → ℂ) y) 2 ν) :
    hmem.toLp (fun y => α y * (w : Y → ℂ) y) ∈ M_cl := by
  let αn : ℕ → Y → ℂ := fun n y => if ‖α y‖ ≤ (n : ℝ) then α y else 0
  have hαn_m : ∀ n, Measurable[A.ms] (αn n) := fun n => by
    letI : MeasurableSpace Y := A.ms
    exact Measurable.ite (measurableSet_le hα.norm measurable_const) hα measurable_const
  have hαn_b : ∀ n y, ‖αn n y‖ ≤ (n : ℝ) := fun n y => by
    dsimp only [αn]; split_ifs with h; exact h; simp
  let vn : ℕ → Lp ℂ 2 ν := fun n =>
    c5aMulOp ν (αn n) ((hαn_m n).mono A.le le_rfl) (n : ℝ) (Nat.cast_nonneg n) (hαn_b n) w
  have hvn_mem : ∀ n, vn n ∈ M_cl := fun n => hM_mul (αn n) (hαn_m n) (n : ℝ) (Nat.cast_nonneg n) (hαn_b n) w hw
  have htend : Tendsto vn atTop (𝓝 (hmem.toLp (fun y => α y * (w : Y → ℂ) y))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hint_dom : Integrable (fun y => ‖α y * (w : Y → ℂ) y‖ ^ 2) ν := hmem.norm.integrable_sq
    have hdiff_lim : Tendsto (fun n : ℕ => ∫ y, ‖(αn n y - α y) * (w : Y → ℂ) y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
      have h0 : ∫ _y : Y, (0 : ℝ) ∂ν = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun y => ‖α y * (w : Y → ℂ) y‖ ^ 2)
        (fun n => ((((hαn_m n).mono A.le le_rfl).sub (hα.mono A.le le_rfl)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable w)).norm.pow 2) hint_dom (fun n => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [αn]; split_ifs
        · simp [sq_nonneg]
        · simp [norm_mul]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖α y‖
        filter_upwards [eventually_ge_atTop N] with n hn
        dsimp only [αn]
        have hle : ‖α y‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
        simp [hle]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_lim.eventually (eventually_lt_nhds (sq_pos_of_pos hε)))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have heq_sq : (eLpNorm (⇑(vn n - hmem.toLp (fun y => α y * (w : Y → ℂ) y))) 2 ν).toReal ^ 2 =
        ∫ y, ‖(αn n y - α y) * (w : Y → ℂ) y‖ ^ 2 ∂ν := by
      rw [c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (vn n) (hmem.toLp _),
        c5aMulOp_coeFn ν (αn n) ((hαn_m n).mono A.le le_rfl) (n : ℝ) (Nat.cast_nonneg n) (hαn_b n) w,
        hmem.coeFn_toLp] with y h1 h2 h3
      dsimp only [vn] at h1 ⊢
      simp only [h1, Pi.sub_apply, h2, h3, sub_mul]
    have hlt : (eLpNorm (⇑(vn n - hmem.toLp (fun y => α y * (w : Y → ℂ) y))) 2 ν).toReal ^ 2 < ε ^ 2 := by
      rw [heq_sq]; exact hN n hn
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (⇑(vn n - hmem.toLp (fun y => α y * (w : Y → ℂ) y))) 2 ν)]
  exact hM_cl.mem_of_tendsto htend (Eventually.of_forall hvn_mem)

private lemma c5a_memLp_conj {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℝ≥0∞}
    {f : Y → ℂ} (hf : MemLp f p ν) : MemLp (fun y => conj (f y)) p ν :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => by simp)

private lemma c5a_integrable_mul_conj {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f g : Y → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun y => f y * conj (g y)) ν :=
  hf.integrable_mul (c5a_memLp_conj hg)

private lemma c5a_condExp_mul_left {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    {g f : Y → ℂ} (hg : StronglyMeasurable[A.ms] g)
    (hfg : Integrable (fun y => g y * f y) ν) (hf : Integrable f ν) :
    ν[fun y => g y * f y | A.ms] =ᵐ[ν] fun y => g y * (ν[f | A.ms]) y := by
  have hg_re : StronglyMeasurable[A.ms] (fun y => (g y).re) := Complex.reCLM.continuous.comp_stronglyMeasurable hg
  have hg_im : StronglyMeasurable[A.ms] (fun y => (g y).im) := Complex.imCLM.continuous.comp_stronglyMeasurable hg
  have hf_re : Integrable (fun y => (f y).re) ν := Complex.reCLM.integrable_comp hf
  have hf_im : Integrable (fun y => (f y).im) ν := Complex.imCLM.integrable_comp hf
  have hrr : Integrable ((fun y => (g y).re) * (fun y => (f y).re)) ν :=
    hfg.norm.mono' ((hg_re.mono A.le).aestronglyMeasurable.mul hf_re.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _))
  have hii : Integrable ((fun y => (g y).im) * (fun y => (f y).im)) ν :=
    hfg.norm.mono' ((hg_im.mono A.le).aestronglyMeasurable.mul hf_im.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
  have hri : Integrable ((fun y => (g y).re) * (fun y => (f y).im)) ν :=
    hfg.norm.mono' ((hg_re.mono A.le).aestronglyMeasurable.mul hf_im.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
  have hir : Integrable ((fun y => (g y).im) * (fun y => (f y).re)) ν :=
    hfg.norm.mono' ((hg_im.mono A.le).aestronglyMeasurable.mul hf_re.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _))
  have c_rr := condExp_mul_of_stronglyMeasurable_left (μ := ν) hg_re hrr hf_re
  have c_ii := condExp_mul_of_stronglyMeasurable_left (μ := ν) hg_im hii hf_im
  have c_ri := condExp_mul_of_stronglyMeasurable_left (μ := ν) hg_re hri hf_im
  have c_ir := condExp_mul_of_stronglyMeasurable_left (μ := ν) hg_im hir hf_re
  have hre_f := Complex.reCLM.comp_condExp_comm (m := A.ms) (μ := ν) hf
  have him_f := Complex.imCLM.comp_condExp_comm (m := A.ms) (μ := ν) hf
  have hre_fg := Complex.reCLM.comp_condExp_comm (m := A.ms) (μ := ν) hfg
  have him_fg := Complex.imCLM.comp_condExp_comm (m := A.ms) (μ := ν) hfg
  have hre_split : ν[fun y => (g y * f y).re | A.ms] =ᵐ[ν]
      ν[(fun y => (g y).re) * (fun y => (f y).re) | A.ms] - ν[(fun y => (g y).im) * (fun y => (f y).im) | A.ms] :=
    (condExp_congr_ae (Eventually.of_forall fun y => Complex.mul_re (g y) (f y))).trans (condExp_sub hrr hii A.ms)
  have him_split : ν[fun y => (g y * f y).im | A.ms] =ᵐ[ν]
      ν[(fun y => (g y).re) * (fun y => (f y).im) | A.ms] + ν[(fun y => (g y).im) * (fun y => (f y).re) | A.ms] :=
    (condExp_congr_ae (Eventually.of_forall fun y => Complex.mul_im (g y) (f y))).trans (condExp_add hri hir A.ms)
  filter_upwards [c_rr, c_ii, c_ri, c_ir, hre_f, him_f, hre_fg, him_fg, hre_split, him_split] with
    y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Pi.mul_apply, Pi.sub_apply,
    Pi.add_apply] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  apply Complex.ext
  · rw [h7]; change (ν[fun y => (g y * f y).re | A.ms]) y = _; rw [h9, h1, h2]
    change (g y).re * (ν[⇑Complex.reCLM ∘ f | A.ms]) y - (g y).im * (ν[⇑Complex.imCLM ∘ f | A.ms]) y = _
    rw [← h5, ← h6]; exact (Complex.mul_re _ _).symm
  · rw [h8]; change (ν[fun y => (g y * f y).im | A.ms]) y = _; rw [h10, h3, h4]
    change (g y).re * (ν[⇑Complex.imCLM ∘ f | A.ms]) y + (g y).im * (ν[⇑Complex.reCLM ∘ f | A.ms]) y = _
    rw [← h5, ← h6]; exact (Complex.mul_im _ _).symm

private lemma c5a_condExp_indicator_mul {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    {S : Set Y} (hS : MeasurableSet[A.ms] S) {f : Y → ℂ} (hf : Integrable f ν) :
    ν[fun y => S.indicator (fun _ => (1 : ℂ)) y * f y | A.ms] =ᵐ[ν]
      fun y => S.indicator (fun _ => (1 : ℂ)) y * (ν[f | A.ms]) y :=
  c5a_condExp_mul_left ν A (stronglyMeasurable_const.indicator hS)
    ((hf.indicator (A.le S hS)).congr (Eventually.of_forall fun y => by by_cases hy : y ∈ S <;> simp [hy])) hf

private lemma c5a_coeFn_finset_sum {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (s : Finset ι) (f : ι → Lp ℂ 2 ν) :
    (⇑(∑ i ∈ s, f i) : Y → ℂ) =ᵐ[ν] fun y => ∑ i ∈ s, (f i : Y → ℂ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with y hy
    simpa using hy
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with y h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, Pi.add_apply, h2]

private lemma c5a_ip_sq_le {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y) (u v : Lp ℂ 2 ν) :
    ∀ᵐ y ∂ν, ‖(ν[fun z => (u : Y → ℂ) z * conj ((v : Y → ℂ) z) | A.ms]) y‖ ^ 2 ≤
      (ν[fun z => ‖(u : Y → ℂ) z‖ ^ 2 | A.ms]) y * (ν[fun z => ‖(v : Y → ℂ) z‖ ^ 2 | A.ms]) y := by
  let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
  haveI : IsMarkovKernel κ' := inferInstance
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hsnd : (ν ⊗ₘ κ').map Prod.snd = ν := by
    change (ν ⊗ₘ κ').snd = ν; rw [Measure.snd_compProd]
    refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    have h1 : ∫⁻ y, κ' y s ∂ν = ∫⁻ y, κ y s ∂(ν.trim A.le) :=
      (lintegral_trim A.le (Kernel.measurable_coe κ hs)).symm
    rw [h1, ← @Measure.bind_apply Y Y A.ms mY (ν.trim A.le) κ s hs (Kernel.aemeasurable _),
      @condExpKernel_comp_trim Y A.ms mY _ ν _ A.le]
  have hmp_snd : MeasurePreserving Prod.snd (ν ⊗ₘ κ') ν := ⟨measurable_snd, hsnd⟩
  have hu2 : Integrable (fun z => ‖(u : Y → ℂ) z‖ ^ 2) ν := (Lp.memLp u).norm.integrable_sq
  have hv2 : Integrable (fun z => ‖(v : Y → ℂ) z‖ ^ 2) ν := (Lp.memLp v).norm.integrable_sq
  have huv : Integrable (fun z => (u : Y → ℂ) z * conj ((v : Y → ℂ) z)) ν :=
    c5a_integrable_mul_conj (Lp.memLp u) (Lp.memLp v)
  have hu2_cp := hmp_snd.integrable_comp_of_integrable hu2
  have hv2_cp := hmp_snd.integrable_comp_of_integrable hv2
  have huv_cp := hmp_snd.integrable_comp_of_integrable huv
  have hfib_u2 := ((Measure.integrable_compProd_iff hu2_cp.aestronglyMeasurable).mp hu2_cp).1
  have hfib_v2 := ((Measure.integrable_compProd_iff hv2_cp.aestronglyMeasurable).mp hv2_cp).1
  have hfib_uv := ((Measure.integrable_compProd_iff huv_cp.aestronglyMeasurable).mp huv_cp).1
  filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) A.le hu2,
    condExp_ae_eq_integral_condExpKernel (μ := ν) A.le hv2,
    condExp_ae_eq_integral_condExpKernel (μ := ν) A.le huv,
    hfib_u2, hfib_v2, hfib_uv] with y h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3]
  exact c5a_cs_sq (κ' y) (u : Y → ℂ) (v : Y → ℂ) h4 h5 h6

private lemma c5a_condExp_nsq_of_ip {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y) (e : Lp ℂ 2 ν)
    {E : Set Y} (hEm : MeasurableSet[A.ms] E)
    (he : ν[fun y => (e : Y → ℂ) y * conj ((e : Y → ℂ) y) | A.ms] =ᵐ[ν]
      E.indicator (fun _ => (1 : ℂ))) :
    ν[fun y => ‖(e : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] E.indicator (fun _ => (1 : ℝ)) := by
  have hint : Integrable (fun y => ‖(e : Y → ℂ) y‖ ^ 2) ν := (Lp.memLp e).norm.integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq A.le hint
    (fun _ _ _ => ((integrable_const (1 : ℝ)).indicator (A.le E hEm)).integrableOn) ?_
    (stronglyMeasurable_const.indicator hEm).aestronglyMeasurable).symm
  intro s hs _
  have hmul : (fun y => (e : Y → ℂ) y * conj ((e : Y → ℂ) y)) = fun y => ((‖(e : Y → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
    funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := setIntegral_condExp A.le (c5a_integrable_mul_conj (Lp.memLp e) (Lp.memLp e)) hs
  have h2 : ∫ y in s, (ν[fun y => (e : Y → ℂ) y * conj ((e : Y → ℂ) y) | A.ms]) y ∂ν =
      ∫ y in s, E.indicator (fun _ => (1 : ℂ)) y ∂ν :=
    setIntegral_congr_ae (A.le s hs) (he.mono fun y hy _ => hy)
  rw [h2, hmul] at h1
  have h3 : ∫ y in s, ((‖(e : Y → ℂ) y‖ ^ 2 : ℝ) : ℂ) ∂ν =
      ((∫ y in s, ‖(e : Y → ℂ) y‖ ^ 2 ∂ν : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint.integrableOn
  have h4 : ∫ y in s, E.indicator (fun _ => (1 : ℂ)) y ∂ν =
      ((∫ y in s, E.indicator (fun _ => (1 : ℝ)) y ∂ν : ℝ) : ℂ) := by
    have e1 : (fun y => E.indicator (fun _ => (1 : ℂ)) y) = fun y => ((E.indicator (fun _ => (1 : ℝ)) y : ℝ) : ℂ) := by
      funext y; by_cases hy : y ∈ E <;> simp [hy]
    rw [e1]
    exact Complex.ofRealCLM.integral_comp_comm ((integrable_const (1 : ℝ)).indicator (A.le E hEm)).integrableOn
  rw [h3, h4] at h1
  exact_mod_cast h1

private lemma c5a_gs_step {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M)
      (hcb : ∀ y, ‖c y‖ ≤ M) (w : Lp ℂ 2 ν), w ∈ M_cl →
      c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl)
    (n : ℕ) (e : Fin n → Lp ℂ 2 ν) (E : Fin n → Set Y)
    (he_mem : ∀ k, e k ∈ M_cl) (hEm : ∀ k, MeasurableSet[A.ms] (E k))
    (he_orth : ∀ k j, ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
      if k = j then (E k).indicator (fun _ => (1 : ℂ)) else 0)
    (u : Lp ℂ 2 ν) (hu : u ∈ M_cl) :
    ∃ (e_new : Lp ℂ 2 ν) (E_new : Set Y),
      e_new ∈ M_cl ∧ MeasurableSet[A.ms] E_new ∧
      (∀ k, ν[fun y => (e_new : Y → ℂ) y * conj ((e k : Y → ℂ) y) | A.ms] =ᵐ[ν] 0) ∧
      (∀ k, ν[fun y => (e k : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν] 0) ∧
      ν[fun y => (e_new : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν]
        E_new.indicator (fun _ => (1 : ℂ)) ∧
      ∃ (c : Fin n → Y → ℂ) (c_new : Y → ℂ),
        (∀ k, Measurable[A.ms] (c k)) ∧ Measurable[A.ms] c_new ∧
        (u : Y → ℂ) =ᵐ[ν] fun y =>
          (∑ k : Fin n, c k y * (e k : Y → ℂ) y) + c_new y * (e_new : Y → ℂ) y := by
  have he_nsq : ∀ k, ν[fun y => ‖(e k : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] (E k).indicator (fun _ => (1 : ℝ)) :=
    fun k => c5a_condExp_nsq_of_ip ν A (e k) (hEm k) (by simpa using he_orth k k)
  let c : Fin n → Y → ℂ := fun k => ν[fun y => (u : Y → ℂ) y * conj ((e k : Y → ℂ) y) | A.ms]
  have hc_m : ∀ k, Measurable[A.ms] (c k) := fun k => stronglyMeasurable_condExp.measurable
  have hc_le : ∀ k, ∀ᵐ y ∂ν, ‖c k y‖ ^ 2 ≤
      (ν[fun z => ‖(u : Y → ℂ) z‖ ^ 2 | A.ms]) y * (E k).indicator (fun _ => (1 : ℝ)) y := fun k => by
    filter_upwards [c5a_ip_sq_le ν A u (e k), he_nsq k] with y h1 h2
    rwa [h2] at h1
  have hce_mem : ∀ k, MemLp (fun y => c k y * (e k : Y → ℂ) y) 2 ν := fun k => by
    have hasm : AEStronglyMeasurable (fun y => c k y * (e k : Y → ℂ) y) ν :=
      ((hc_m k).mono A.le le_rfl).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (e k))
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
    refine ⟨(hasm.norm.pow 2), ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ y, ‖‖c k y * (e k : Y → ℂ) y‖ ^ 2‖ₑ ∂ν =
        ∫⁻ y, ENNReal.ofReal (‖c k y‖ ^ 2) * ENNReal.ofReal (‖(e k : Y → ℂ) y‖ ^ 2) ∂ν := by
      refine lintegral_congr fun y => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _), norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [h1, c5a_lintegral_mul_condExp ν A (fun y => ENNReal.ofReal (‖c k y‖ ^ 2))
      (by letI : MeasurableSpace Y := A.ms; exact ENNReal.measurable_ofReal.comp ((hc_m k).norm.pow_const 2))
      (fun y => ‖(e k : Y → ℂ) y‖ ^ 2) (Lp.memLp (e k)).norm.integrable_sq (fun _ => sq_nonneg _)]
    have hle : ∫⁻ y, ENNReal.ofReal (‖c k y‖ ^ 2) *
          ENNReal.ofReal ((ν[fun y => ‖(e k : Y → ℂ) y‖ ^ 2 | A.ms]) y) ∂ν ≤
        ∫⁻ y, ENNReal.ofReal ((ν[fun z => ‖(u : Y → ℂ) z‖ ^ 2 | A.ms]) y) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [hc_le k, he_nsq k,
        condExp_nonneg (m := A.ms) (μ := ν) (Eventually.of_forall fun z => sq_nonneg ‖(u : Y → ℂ) z‖)]
        with y hck hnsq hunn
      rw [hnsq]
      by_cases hyE : y ∈ E k
      · simp only [Set.indicator_of_mem hyE, mul_one] at hck ⊢
        rw [ENNReal.ofReal_one, mul_one]; exact ENNReal.ofReal_le_ofReal hck
      · simp [Set.indicator_of_notMem hyE]
    have hfin : ∫⁻ y, ENNReal.ofReal ((ν[fun z => ‖(u : Y → ℂ) z‖ ^ 2 | A.ms]) y) ∂ν < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
        (condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle hfin
  let pk : Fin n → Lp ℂ 2 ν := fun k => (hce_mem k).toLp (fun y => c k y * (e k : Y → ℂ) y)
  have hpk_mem : ∀ k, pk k ∈ M_cl := fun k => c5a_Mcl_mul_unbdd ν A M_cl hM_cl hM_mul (he_mem k) (hc_m k) (hce_mem k)
  let r : Lp ℂ 2 ν := u - ∑ k : Fin n, pk k
  have hr_mem : r ∈ M_cl := M_cl.sub_mem hu (M_cl.sum_mem fun k _ => hpk_mem k)
  have hr_coe : (r : Y → ℂ) =ᵐ[ν] fun y => (u : Y → ℂ) y - ∑ k : Fin n, c k y * (e k : Y → ℂ) y := by
    have hsum_coe : (⇑(∑ k : Fin n, pk k) : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin n, c k y * (e k : Y → ℂ) y := by
      have h1 := c5a_coeFn_finset_sum (Finset.univ : Finset (Fin n)) pk
      have h2 := ae_all_iff.2 fun k => (hce_mem k).coeFn_toLp
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hy1]; exact Finset.sum_congr rfl fun k _ => hy2 k
    filter_upwards [Lp.coeFn_sub u (∑ k : Fin n, pk k), hsum_coe] with y h1 h2
    simp only [r, h1, Pi.sub_apply, h2]
  have hr_orth : ∀ j : Fin n, ν[fun y => (r : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν] 0 := by
    intro j
    have hce_pk : ∀ k : Fin n,
        ν[fun y => (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
          fun y => if k = j then c j y else 0 := by
      intro k
      have hmul_int : Integrable (fun y => c k y * ((e k : Y → ℂ) y * conj ((e j : Y → ℂ) y))) ν :=
        (c5a_integrable_mul_conj (hce_mem k) (Lp.memLp (e j))).congr (Eventually.of_forall fun y => mul_assoc _ _ _)
      have hce1 := c5a_condExp_mul_left ν A (hc_m k).stronglyMeasurable hmul_int
        (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp (e j)))
      have hce2 : ν[fun y => (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
          fun y => c k y * (ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms]) y := by
        refine (condExp_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)).trans hce1
      filter_upwards [hce2, he_orth k j, hc_le j] with y h1 h2 h3
      rw [h1, h2]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        by_cases hyE : y ∈ E k
        · simp [hyE]
        · simp only [Set.indicator_of_notMem hyE, mul_zero] at h3 ⊢
          have h0 : ‖c k y‖ = 0 := by nlinarith [norm_nonneg (c k y)]
          exact (norm_eq_zero.mp h0).symm
      · simp [hkj]
    have hce_sum : ν[fun y => (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        c j := by
      have h1 : (fun y => (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y)) =
          ∑ k : Fin n, fun y => (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) := by
        funext y; simp [Finset.sum_mul]
      rw [h1]
      have h2 := condExp_finsetSum (μ := ν) (m := A.ms) (s := Finset.univ)
        (f := fun k y => (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y))
        (fun k _ => c5a_integrable_mul_conj (hce_mem k) (Lp.memLp (e j)))
      filter_upwards [h2, ae_all_iff.2 hce_pk] with y hy1 hy2
      rw [hy1, Finset.sum_apply]
      calc ∑ k : Fin n, (ν[fun y => (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms]) y
          = ∑ k : Fin n, (if k = j then c j y else 0) := Finset.sum_congr rfl fun k _ => hy2 k
        _ = c j y := by simp
    have hce_r1 : ν[fun y => (r : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        ν[fun y => (u : Y → ℂ) y * conj ((e j : Y → ℂ) y) -
          (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] :=
      condExp_congr_ae (hr_coe.mono fun y hy => by dsimp only; rw [hy, sub_mul])
    have hsum_int : Integrable (fun y => (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y)) ν := by
      have h1 : (fun y => (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y)) =
          fun y => ∑ k : Fin n, (c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) := by
        funext y; simp [Finset.sum_mul]
      rw [h1]; exact integrable_finsetSum _ fun k _ => c5a_integrable_mul_conj (hce_mem k) (Lp.memLp (e j))
    have hce_sub : ν[fun y => (u : Y → ℂ) y * conj ((e j : Y → ℂ) y) -
          (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        ν[fun y => (u : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] -
          ν[fun y => (∑ k : Fin n, c k y * (e k : Y → ℂ) y) * conj ((e j : Y → ℂ) y) | A.ms] :=
      condExp_sub (μ := ν) (m := A.ms) (c5a_integrable_mul_conj (Lp.memLp u) (Lp.memLp (e j))) hsum_int
    filter_upwards [hce_r1, hce_sub, hce_sum] with y h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]; change c j y - c j y = 0; exact sub_self _
  let Nr : Y → ℝ := ν[fun y => ‖(r : Y → ℂ) y‖ ^ 2 | A.ms]
  have hNr_m : Measurable[A.ms] Nr := stronglyMeasurable_condExp.measurable
  have hNr_nn : ∀ᵐ y ∂ν, 0 ≤ Nr y := condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  let E_new : Set Y := {y | 0 < Nr y}
  have hEnew_m : MeasurableSet[A.ms] E_new := measurableSet_lt measurable_const hNr_m
  let α : Y → ℂ := fun y => if 0 < Nr y then ((Real.sqrt (Nr y) : ℝ) : ℂ)⁻¹ else 0
  have hα_m : Measurable[A.ms] α := by
    letI : MeasurableSpace Y := A.ms
    exact Measurable.ite hEnew_m ((Complex.continuous_ofReal.measurable.comp hNr_m.sqrt).inv) measurable_const
  have hαr_mem : MemLp (fun y => α y * (r : Y → ℂ) y) 2 ν := by
    have hasm : AEStronglyMeasurable (fun y => α y * (r : Y → ℂ) y) ν :=
      (hα_m.mono A.le le_rfl).aestronglyMeasurable.mul (Lp.aestronglyMeasurable r)
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ⟨hasm.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ y, ‖‖α y * (r : Y → ℂ) y‖ ^ 2‖ₑ ∂ν =
        ∫⁻ y, ENNReal.ofReal (‖α y‖ ^ 2) * ENNReal.ofReal (‖(r : Y → ℂ) y‖ ^ 2) ∂ν := by
      refine lintegral_congr fun y => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _), norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [h1, c5a_lintegral_mul_condExp ν A (fun y => ENNReal.ofReal (‖α y‖ ^ 2))
      (by letI : MeasurableSpace Y := A.ms; exact ENNReal.measurable_ofReal.comp (hα_m.norm.pow_const 2))
      (fun y => ‖(r : Y → ℂ) y‖ ^ 2) (Lp.memLp r).norm.integrable_sq (fun _ => sq_nonneg _)]
    have hle : ∫⁻ y, ENNReal.ofReal (‖α y‖ ^ 2) * ENNReal.ofReal (Nr y) ∂ν ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_mono fun y => ?_
      dsimp only [α]
      by_cases hpos : 0 < Nr y
      · simp only [hpos, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [inv_pow, Real.sq_sqrt hpos.le, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
      · simp [hpos]
    exact lt_of_le_of_lt hle (by simp)
  let e_new : Lp ℂ 2 ν := hαr_mem.toLp (fun y => α y * (r : Y → ℂ) y)
  have henew_mem : e_new ∈ M_cl := c5a_Mcl_mul_unbdd ν A M_cl hM_cl hM_mul hr_mem hα_m hαr_mem
  have henew_coe : (e_new : Y → ℂ) =ᵐ[ν] fun y => α y * (r : Y → ℂ) y := hαr_mem.coeFn_toLp
  have horth_left : ∀ k, ν[fun y => (e_new : Y → ℂ) y * conj ((e k : Y → ℂ) y) | A.ms] =ᵐ[ν] 0 := by
    intro k
    have h1 : ν[fun y => (e_new : Y → ℂ) y * conj ((e k : Y → ℂ) y) | A.ms] =ᵐ[ν]
        ν[fun y => α y * ((r : Y → ℂ) y * conj ((e k : Y → ℂ) y)) | A.ms] :=
      condExp_congr_ae (henew_coe.mono fun y hy => by dsimp only; rw [hy, mul_assoc])
    have hint_ar : Integrable (fun y => α y * ((r : Y → ℂ) y * conj ((e k : Y → ℂ) y))) ν :=
      (c5a_integrable_mul_conj hαr_mem (Lp.memLp (e k))).congr (Eventually.of_forall fun y => mul_assoc _ _ _)
    have h2 := c5a_condExp_mul_left ν A hα_m.stronglyMeasurable hint_ar
      (c5a_integrable_mul_conj (Lp.memLp r) (Lp.memLp (e k)))
    filter_upwards [h1, h2, hr_orth k] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3, Pi.zero_apply, mul_zero]
  have horth_right : ∀ k, ν[fun y => (e k : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν] 0 := by
    intro k
    have h1 : ν[fun y => (e k : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν]
        ν[fun y => conj (α y) * ((e k : Y → ℂ) y * conj ((r : Y → ℂ) y)) | A.ms] :=
      condExp_congr_ae (henew_coe.mono fun y hy => by dsimp only; rw [hy, map_mul]; ring)
    have hconj_m : Measurable[A.ms] (fun y => conj (α y)) := Complex.continuous_conj.measurable.comp hα_m
    have hint_ek : Integrable (fun y => conj (α y) * ((e k : Y → ℂ) y * conj ((r : Y → ℂ) y))) ν :=
      (c5a_integrable_mul_conj (Lp.memLp (e k)) hαr_mem).congr (Eventually.of_forall fun y => by simp [map_mul]; ring)
    have h2 := c5a_condExp_mul_left ν A hconj_m.stronglyMeasurable hint_ek
      (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp r))
    have hr_orth_symm : ν[fun y => (e k : Y → ℂ) y * conj ((r : Y → ℂ) y) | A.ms] =ᵐ[ν] 0 := by
      have hconj_ce := (condExp_congr_ae (Eventually.of_forall fun y => by
        show (e k : Y → ℂ) y * conj ((r : Y → ℂ) y) = conj ((r : Y → ℂ) y * conj ((e k : Y → ℂ) y))
        simp [map_mul, mul_comm])).trans
        (Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm (m := A.ms) (μ := ν)
          (c5a_integrable_mul_conj (Lp.memLp r) (Lp.memLp (e k)))).symm
      filter_upwards [hconj_ce, hr_orth k] with y hy1 hy2
      change (ν[fun y => (e k : Y → ℂ) y * conj ((r : Y → ℂ) y) | A.ms]) y = 0
      rw [hy1]; simp [hy2]
    filter_upwards [h1, h2, hr_orth_symm] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3, Pi.zero_apply, mul_zero]
  have henew_norm : ν[fun y => (e_new : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν]
      E_new.indicator (fun _ => (1 : ℂ)) := by
    have h1 : ν[fun y => (e_new : Y → ℂ) y * conj ((e_new : Y → ℂ) y) | A.ms] =ᵐ[ν]
        ν[fun y => (α y * conj (α y)) * ((r : Y → ℂ) y * conj ((r : Y → ℂ) y)) | A.ms] :=
      condExp_congr_ae (henew_coe.mono fun y hy => by dsimp only; rw [hy, map_mul]; ring)
    have hα2_m : Measurable[A.ms] (fun y => α y * conj (α y)) :=
      hα_m.mul (Complex.continuous_conj.measurable.comp hα_m)
    have hint_α2 : Integrable (fun y => (α y * conj (α y)) * ((r : Y → ℂ) y * conj ((r : Y → ℂ) y))) ν :=
      (c5a_integrable_mul_conj hαr_mem hαr_mem).congr
        (Eventually.of_forall fun y => by simp [map_mul]; ring)
    have h2 := c5a_condExp_mul_left ν A hα2_m.stronglyMeasurable hint_α2
      (c5a_integrable_mul_conj (Lp.memLp r) (Lp.memLp r))
    have hr_ce_real : ν[fun y => (r : Y → ℂ) y * conj ((r : Y → ℂ) y) | A.ms] =ᵐ[ν] fun y => (Nr y : ℂ) := by
      have hmul : (fun y => (r : Y → ℂ) y * conj ((r : Y → ℂ) y)) = fun y => ((‖(r : Y → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
        funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul]
      exact (Complex.ofRealCLM.comp_condExp_comm (m := A.ms) (μ := ν) (Lp.memLp r).norm.integrable_sq).symm
    filter_upwards [h1, h2, hr_ce_real] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]
    dsimp only [α, E_new]
    by_cases hpos : 0 < Nr y
    · simp only [hpos, ↓reduceIte, Set.indicator_of_mem, Set.mem_setOf_eq]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
      exact_mod_cast inv_mul_cancel₀ hpos.ne'
    · simp [hpos]
  have hr_off : ∀ᵐ y ∂ν, y ∉ E_new → (r : Y → ℂ) y = 0 := by
    have hint0 : ∫ y in E_newᶜ, ‖(r : Y → ℂ) y‖ ^ 2 ∂ν = 0 := by
      rw [← setIntegral_condExp A.le (Lp.memLp r).norm.integrable_sq hEnew_m.compl]
      refine le_antisymm ?_ (setIntegral_nonneg_ae (A.le _ hEnew_m.compl) (hNr_nn.mono fun y hy _ => hy))
      refine setIntegral_nonpos_ae (A.le _ hEnew_m.compl) (Eventually.of_forall fun y hy => ?_)
      exact not_lt.mp hy
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (Lp.memLp r).norm.integrable_sq.integrableOn).mp hint0
    have hae0' : ∀ᵐ y ∂(ν.restrict E_newᶜ), ‖(r : Y → ℂ) y‖ ^ 2 = 0 := hae0
    rw [ae_restrict_iff' (A.le _ hEnew_m.compl)] at hae0'
    filter_upwards [hae0'] with y hy hnot
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hnot))
  refine ⟨e_new, E_new, henew_mem, hEnew_m, horth_left, horth_right, henew_norm,
    c, fun y => ((Real.sqrt (Nr y) : ℝ) : ℂ), hc_m,
    Complex.continuous_ofReal.measurable.comp hNr_m.sqrt, ?_⟩
  filter_upwards [hr_coe, henew_coe, hr_off] with y h1 h2 h3
  rw [h2]
  have hrc : ((Real.sqrt (Nr y) : ℝ) : ℂ) * (α y * (r : Y → ℂ) y) = (r : Y → ℂ) y := by
    by_cases hpos : 0 < Nr y
    · dsimp only [α]; rw [ite_eq_left_iff.mpr fun h => absurd hpos h, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    · dsimp only [α]; rw [ite_eq_right_iff.mpr fun h => absurd h hpos, zero_mul, mul_zero, h3 hpos]
  rw [hrc, h1]; ring

private lemma c5a_bessel_fiber {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (v : Y → ℂ) (hv2 : Integrable (fun y => ‖v y‖ ^ 2) μ)
    (L : ℕ) (e : Fin L → Y → ℂ) (E : Fin L → Prop) [DecidablePred E]
    (he2 : ∀ i, Integrable (fun y => ‖e i y‖ ^ 2) μ)
    (hve : ∀ i, Integrable (fun y => conj (v y) * e i y) μ)
    (hee : ∀ i j, Integrable (fun y => e i y * conj (e j y)) μ)
    (horth : ∀ i j, ∫ y, e i y * conj (e j y) ∂μ = if i = j then (if E i then (1 : ℂ) else 0) else 0) :
    ∑ i : Fin L, ‖∫ y, conj (v y) * e i y ∂μ‖ ^ 2 ≤ ∫ y, ‖v y‖ ^ 2 ∂μ := by
  let a : Fin L → ℂ := fun i => ∫ y, conj (v y) * e i y ∂μ
  have he_nsq : ∀ i, ∫ y, ‖e i y‖ ^ 2 ∂μ = if E i then 1 else 0 := fun i => by
    have h1 := horth i i
    simp only [↓reduceIte] at h1
    have h2 : (fun y => e i y * conj (e i y)) = fun y => ((‖e i y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h3 : ∫ y, ((‖e i y‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ y, ‖e i y‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (he2 i)
    rw [h2, h3] at h1
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  have ha_zero : ∀ i, ¬ E i → a i = 0 := fun i hni => by
    have hcs := c5a_cs_sq μ (e i) v (he2 i) hv2
      ((hve i).congr (Eventually.of_forall fun y => mul_comm _ _))
    rw [he_nsq i, ite_eq_right_iff.mpr fun h => absurd h hni, zero_mul] at hcs
    have h0 : ‖∫ y, e i y * conj (v y) ∂μ‖ = 0 := by nlinarith [norm_nonneg (∫ y, e i y * conj (v y) ∂μ)]
    have h1 : a i = ∫ y, e i y * conj (v y) ∂μ := integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    rw [h1]; exact norm_eq_zero.mp h0
  have ha_mul : ∀ i, a i * (if E i then (1 : ℂ) else 0) = a i := fun i => by
    by_cases hE : E i <;> simp [hE, ha_zero i]
  have hve_conj_int : ∀ i, Integrable (fun y => v y * conj (e i y)) μ := fun i =>
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hve i)).congr
      (Eventually.of_forall fun y => by simp [map_mul])
  have hve_conj : ∀ i, ∫ y, v y * conj (e i y) ∂μ = conj (a i) := fun i => by
    have h1 : (fun y => v y * conj (e i y)) = fun y => conj (conj (v y) * e i y) := by
      funext y; simp [map_mul]
    rw [h1]; exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hve i)
  let g : Y → ℂ := fun y => v y - ∑ i : Fin L, conj (a i) * e i y
  have hg2_nn : 0 ≤ ∫ y, ‖g y‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1_int : Integrable (fun y => v y * conj (v y)) μ := by
    have h : (fun y => v y * conj (v y)) = fun y => ((‖v y‖ ^ 2 : ℝ) : ℂ) := by
      funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h]; exact hv2.ofReal
  have h2_int : Integrable (fun y => ∑ i : Fin L, a i * (v y * conj (e i y))) μ :=
    integrable_finsetSum _ fun i _ => (hve_conj_int i).const_mul (a i)
  have h3_int : Integrable (fun y => ∑ i : Fin L, conj (a i) * (conj (v y) * e i y)) μ :=
    integrable_finsetSum _ fun i _ => (hve i).const_mul (conj (a i))
  have h4_int : Integrable (fun y => ∑ i : Fin L, ∑ j : Fin L, (conj (a i) * a j) * (e i y * conj (e j y))) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hee i j).const_mul _
  have hexp : (fun y => ((‖g y‖ ^ 2 : ℝ) : ℂ)) =
      fun y => (v y * conj (v y) - ∑ i : Fin L, a i * (v y * conj (e i y))) -
        ∑ i : Fin L, conj (a i) * (conj (v y) * e i y) +
        ∑ i : Fin L, ∑ j : Fin L, (conj (a i) * a j) * (e i y * conj (e j y)) := by
    funext y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    dsimp only [g]
    simp only [map_sub, map_sum, map_mul, starRingEnd_self_apply]
    simp only [sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    have hA : ∑ i : Fin L, v y * (a i * conj (e i y)) = ∑ i : Fin L, a i * (v y * conj (e i y)) :=
      Finset.sum_congr rfl fun i _ => by ring
    have hB : ∑ i : Fin L, conj (a i) * e i y * conj (v y) = ∑ i : Fin L, conj (a i) * (conj (v y) * e i y) :=
      Finset.sum_congr rfl fun i _ => by ring
    have hC : ∑ j : Fin L, ∑ i : Fin L, conj (a i) * e i y * (a j * conj (e j y)) =
        ∑ i : Fin L, ∑ j : Fin L, (conj (a i) * a j) * (e i y * conj (e j y)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB, hC]; ring
  have hC_int : ∫ y, ((‖g y‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ y, ‖v y‖ ^ 2 ∂μ : ℝ) : ℂ) - ∑ i : Fin L, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
    have h12 : Integrable (fun y => v y * conj (v y) - ∑ i : Fin L, a i * (v y * conj (e i y))) μ :=
      h1_int.sub h2_int
    have h123 : Integrable (fun y => (v y * conj (v y) - ∑ i : Fin L, a i * (v y * conj (e i y))) -
        ∑ i : Fin L, conj (a i) * (conj (v y) * e i y)) μ := h12.sub h3_int
    rw [hexp, integral_add h123 h4_int, integral_sub h12 h3_int, integral_sub h1_int h2_int]
    have hI1 : ∫ y, v y * conj (v y) ∂μ = ((∫ y, ‖v y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      have h : (fun y => v y * conj (v y)) = fun y => ((‖v y‖ ^ 2 : ℝ) : ℂ) := by
        funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h]; exact Complex.ofRealCLM.integral_comp_comm hv2
    have hI2 : ∫ y, ∑ i : Fin L, a i * (v y * conj (e i y)) ∂μ = ∑ i : Fin L, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun i _ => (hve_conj_int i).const_mul (a i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hve_conj i, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hI3 : ∫ y, ∑ i : Fin L, conj (a i) * (conj (v y) * e i y) ∂μ = ∑ i : Fin L, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun i _ => (hve i).const_mul (conj (a i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]; change conj (a i) * a i = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hI4 : ∫ y, ∑ i : Fin L, ∑ j : Fin L, (conj (a i) * a j) * (e i y * conj (e j y)) ∂μ =
        ∑ i : Fin L, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hee i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hee i j).const_mul _]
      calc ∑ j : Fin L, ∫ y, (conj (a i) * a j) * (e i y * conj (e j y)) ∂μ
          = ∑ j : Fin L, (conj (a i) * a j) * (if i = j then (if E i then (1 : ℂ) else 0) else 0) :=
            Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, horth i j]
        _ = (conj (a i) * a i) * (if E i then (1 : ℂ) else 0) := by simp
        _ = conj (a i) * a i := by rw [mul_assoc, ha_mul i]
        _ = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hI1, hI2, hI3, hI4]; ring
  have hg2_int : Integrable (fun y => ‖g y‖ ^ 2) μ := by
    have hC_i : Integrable (fun y => ((‖g y‖ ^ 2 : ℝ) : ℂ)) μ := by
      rw [hexp]; exact ((h1_int.sub h2_int).sub h3_int).add h4_int
    exact (Complex.reCLM.integrable_comp hC_i).congr (Eventually.of_forall fun y => by simp [← Complex.ofReal_pow])
  have hg2_ofReal : ∫ y, ((‖g y‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ y, ‖g y‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hg2_int
  rw [hg2_ofReal] at hC_int
  have hre := congrArg Complex.re hC_int
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_sum] at hre
  linarith

private lemma c5a_condExp_comp_S {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) (f : Y → ℂ) (hf : Integrable f ν) :
    ν[f ∘ S | A.ms] =ᵐ[ν] (ν[f | A.ms]) ∘ S := by
  have hsm : StronglyMeasurable[A.ms] ((ν[f | A.ms]) ∘ S) :=
    stronglyMeasurable_condExp.comp_measurable (c5a_inv_meas hA)
  refine (ae_eq_condExp_of_forall_setIntegral_eq A.le (hS.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hS.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_
    hsm.aestronglyMeasurable).symm
  intro s hs _
  have hsm_s : MeasurableSet s := A.le s hs
  have hSs : MeasurableSet[A.ms] (S.symm ⁻¹' s) := c5a_inv_meas_symm hA hs
  have hSsm : MeasurableSet (S.symm ⁻¹' s) := A.le _ hSs
  have hch : ∀ g : Y → ℂ, ∫ y in s, g (S y) ∂ν = ∫ z in S.symm ⁻¹' s, g z ∂ν := fun g => by
    rw [← integral_indicator hsm_s, ← integral_indicator hSsm]
    have hcomp : s.indicator (fun y => g (S y)) =
        fun y => ((S.symm ⁻¹' s).indicator g) (S y) := by
      funext y; by_cases hy : y ∈ s <;> simp [hy]
    rw [hcomp]; exact hS.integral_comp S.measurableEmbedding ((S.symm ⁻¹' s).indicator g)
  change ∫ y in s, (ν[f | A.ms]) (S y) ∂ν = ∫ y in s, f (S y) ∂ν
  rw [hch (ν[f | A.ms]), hch f]
  exact setIntegral_condExp A.le hf hSs

private lemma c5a_gs_seq {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M)
      (w : Lp ℂ 2 ν), w ∈ M_cl → c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl) :
    ∃ (gseq : ℕ → M_cl) (e : ℕ → Lp ℂ 2 ν) (E : ℕ → Set Y),
      DenseRange gseq ∧ (∀ k, e k ∈ M_cl) ∧ (∀ k, MeasurableSet[A.ms] (E k)) ∧
      (∀ k j, ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        if k = j then (E k).indicator (fun _ => (1 : ℂ)) else 0) ∧
      (∀ n : ℕ, ∃ c : Fin (n + 1) → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
        ((gseq n).1 : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin (n + 1), c k y * (e k.val : Y → ℂ) y) := by
  classical
  haveI : TopologicalSpace.SeparableSpace (Lp ℂ 2 ν) := c5a_lp2_separable ν
  haveI : Nonempty M_cl := ⟨⟨0, M_cl.zero_mem⟩⟩
  haveI : TopologicalSpace.SeparableSpace M_cl := inferInstance
  let gseq : ℕ → M_cl := TopologicalSpace.denseSeq M_cl
  have hgdense : DenseRange gseq := TopologicalSpace.denseRange_denseSeq M_cl
  let State (n : ℕ) :=
    { p : (Fin n → Lp ℂ 2 ν) × (Fin n → Set Y) //
      (∀ k, p.1 k ∈ M_cl) ∧ (∀ k, MeasurableSet[A.ms] (p.2 k)) ∧
      (∀ k j, ν[fun y => (p.1 k : Y → ℂ) y * conj ((p.1 j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        if k = j then (p.2 k).indicator (fun _ => (1 : ℂ)) else 0) ∧
      (∀ m : Fin n, ∃ c : Fin n → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
        ((gseq m.val).1 : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin n, c k y * (p.1 k : Y → ℂ) y) }
  let step : ∀ n, State n → State (n + 1) := fun n s =>
    let e := s.1.1
    let E := s.1.2
    have hstep := c5a_gs_step ν A M_cl hM_cl hM_mul n e E s.2.1 s.2.2.1 s.2.2.2.1 (gseq n).1 (gseq n).2
    let e_new := hstep.choose
    let E_new := hstep.choose_spec.choose
    have hspec := hstep.choose_spec.choose_spec
    ⟨(Fin.snoc e e_new, Fin.snoc E E_new),
      fun k => Fin.lastCases (by simp [Fin.snoc_last]; exact hspec.1)
        (fun i => by simp [Fin.snoc_castSucc]; exact s.2.1 i) k,
      fun k => Fin.lastCases (by simp [Fin.snoc_last]; exact hspec.2.1)
        (fun i => by simp [Fin.snoc_castSucc]; exact s.2.2.1 i) k,
      fun k j => Fin.lastCases
        (Fin.lastCases (by simp [Fin.snoc_last]; exact hspec.2.2.2.2.1)
          (fun j' => by simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne']; exact hspec.2.2.1 j') j)
        (fun i => Fin.lastCases
          (by simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i).ne]; exact hspec.2.2.2.1 i)
          (fun j' => by simp [Fin.snoc_castSucc, Fin.castSucc_inj]; exact s.2.2.2.1 i j') j) k,
      fun m => Fin.lastCases
        (by
          obtain ⟨c, c_new, hc_m, hcnew_m, hsp_ae⟩ := hspec.2.2.2.2.2
          refine ⟨Fin.snoc c c_new, fun k => Fin.lastCases (by simp [hcnew_m]) (fun i => by simp [hc_m i]) k, ?_⟩
          filter_upwards [hsp_ae] with y hy
          rw [Fin.sum_univ_castSucc]; dsimp only [e_new]; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hy)
        (fun m' => by
          obtain ⟨c, hc_m, hsp_ae⟩ := s.2.2.2.2 m'
          refine ⟨Fin.snoc c (fun _ => 0), fun k => Fin.lastCases (by simp [measurable_const]) (fun i => by simp [hc_m i]) k, ?_⟩
          filter_upwards [hsp_ae] with y hy
          rw [Fin.sum_univ_castSucc]; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hy) m⟩
  let st : ∀ n, State n := Nat.rec
    ⟨(Fin.elim0, Fin.elim0), fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun m => m.elim0⟩
    step
  have hst_agree : ∀ (n : ℕ) (k : Fin n),
      (st (n + 1)).1.1 k.castSucc = (st n).1.1 k ∧ (st (n + 1)).1.2 k.castSucc = (st n).1.2 k := by
    intro n k
    dsimp only [st, step]
    exact ⟨Fin.snoc_castSucc _ _ k, Fin.snoc_castSucc _ _ k⟩
  have hst_agree_le : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin m),
      (st n).1.1 ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ = (st m).1.1 k ∧
      (st n).1.2 ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ = (st m).1.2 k := by
    intro m n hmn
    induction hmn with
    | refl => intro k; exact ⟨rfl, rfl⟩
    | @step n' hmn' ih =>
      intro k
      have h1 := hst_agree n' ⟨k.val, lt_of_lt_of_le k.isLt hmn'⟩
      exact ⟨h1.1.trans (ih k).1, h1.2.trans (ih k).2⟩
  let e : ℕ → Lp ℂ 2 ν := fun k => (st (k + 1)).1.1 (Fin.last k)
  let E : ℕ → Set Y := fun k => (st (k + 1)).1.2 (Fin.last k)
  have he_eq : ∀ (n : ℕ) (k : Fin n), (st n).1.1 k = e k.val ∧ (st n).1.2 k = E k.val := fun n k => by
    have h := hst_agree_le (Nat.succ_le_of_lt k.isLt) (Fin.last k.val)
    exact ⟨h.1, h.2⟩
  have he_mem : ∀ k, e k ∈ M_cl := fun k => (st (k + 1)).2.1 (Fin.last k)
  have hEm : ∀ k, MeasurableSet[A.ms] (E k) := fun k => (st (k + 1)).2.2.1 (Fin.last k)
  have he_orth : ∀ k j, ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
      if k = j then (E k).indicator (fun _ => (1 : ℂ)) else 0 := fun k j => by
    let N := max k j + 1
    have hk : k < N := Nat.lt_succ_of_le (le_max_left k j)
    have hj : j < N := Nat.lt_succ_of_le (le_max_right k j)
    have h := (st N).2.2.2.1 ⟨k, hk⟩ ⟨j, hj⟩
    rw [(he_eq N ⟨k, hk⟩).1, (he_eq N ⟨j, hj⟩).1, (he_eq N ⟨k, hk⟩).2] at h
    simpa [Fin.ext_iff] using h
  have hg_span : ∀ n : ℕ, ∃ c : Fin (n + 1) → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
      ((gseq n).1 : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin (n + 1), c k y * (e k.val : Y → ℂ) y := fun n => by
    obtain ⟨c, hcm, hae⟩ := (st (n + 1)).2.2.2.2 (Fin.last n)
    refine ⟨c, hcm, ?_⟩
    filter_upwards [hae] with y hy
    simpa [fun k => (he_eq (n + 1) k).1] using hy
  exact ⟨gseq, e, E, hgdense, he_mem, hEm, he_orth, hg_span⟩

open Classical in
private lemma c5a_gs_seq_and_bound {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (H : Y × Y → ℂ) (hHm : Measurable H) (hHb : ∀ p, ‖H p‖ ≤ 2)
    (K_op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hK_coe : let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
              ∀ f : Lp ℂ 2 ν, (K_op f : Y → ℂ) =ᵐ[ν] fun y => ∫ y', H (y, y') * (f : Y → ℂ) y' ∂(κ' y))
    (hK_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M),
        c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb * K_op =
          K_op * c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M)
      (w : Lp ℂ 2 ν), w ∈ M_cl → c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl)
    (δ : ℝ) (hδ : 0 < δ) (hM_lb : ∀ w ∈ M_cl, δ * ‖w‖ ^ 2 ≤ ‖K_op w‖ ^ 2) :
    ∃ (gseq : ℕ → M_cl) (e : ℕ → Lp ℂ 2 ν) (E : ℕ → Set Y) (D : ℕ),
      DenseRange gseq ∧ (∀ k, e k ∈ M_cl) ∧ (∀ k, MeasurableSet[A.ms] (E k)) ∧
      (∀ k j, ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
        if k = j then (E k).indicator (fun _ => (1 : ℂ)) else 0) ∧
      (∀ n : ℕ, ∃ c : Fin (n + 1) → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
        ((gseq n).1 : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin (n + 1), c k y * (e k.val : Y → ℂ) y) ∧
      ∀ᵐ y ∂ν, ∀ L : ℕ, ((Finset.range L).filter (fun k => y ∈ E k)).card < D := by
  obtain ⟨gseq, e, E, hgdense, he_mem, hEm, he_orth, hg_span⟩ :=
    c5a_gs_seq ν A M_cl hM_cl hM_mul
  have he_nsq : ∀ k, ν[fun y => ‖(e k : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] (E k).indicator (fun _ => (1 : ℝ)) :=
    fun k => c5a_condExp_nsq_of_ip ν A (e k) (hEm k) (by simpa using he_orth k k)
  -- Step 2: Bessel bound -> uniform fiber rank bound `D`
  let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
  haveI : IsMarkovKernel κ' := inferInstance
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hsnd : (ν ⊗ₘ κ').map Prod.snd = ν := by
    change (ν ⊗ₘ κ').snd = ν; rw [Measure.snd_compProd]
    refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    have h1 : ∫⁻ y, κ' y s ∂ν = ∫⁻ y, κ y s ∂(ν.trim A.le) :=
      (lintegral_trim A.le (Kernel.measurable_coe κ hs)).symm
    rw [h1, ← @Measure.bind_apply Y Y A.ms mY (ν.trim A.le) κ s hs (Kernel.aemeasurable _),
      @condExpKernel_comp_trim Y A.ms mY _ ν _ A.le]
  have hmp_snd : MeasurePreserving Prod.snd (ν ⊗ₘ κ') ν := ⟨measurable_snd, hsnd⟩
  have hrank_L : ∀ L : ℕ, ∀ᵐ y ∂ν,
      (∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y) ≤ 4 / δ := by
    intro L
    have hK_bessel : ∀ᵐ y ∂ν, ∑ k : Fin L, ‖(K_op (e k.val) : Y → ℂ) y‖ ^ 2 ≤ 4 := by
      have he2_fib : ∀ k : Fin L, ∀ᵐ y ∂ν, Integrable (fun y' => ‖(e k.val : Y → ℂ) y'‖ ^ 2) (κ' y) := fun k => by
        have hcp := hmp_snd.integrable_comp_of_integrable (Lp.memLp (e k.val)).norm.integrable_sq
        exact ((Measure.integrable_compProd_iff hcp.aestronglyMeasurable).mp hcp).1
      have hve_fib : ∀ k : Fin L, ∀ᵐ y ∂ν, Integrable (fun y' => H (y, y') * (e k.val : Y → ℂ) y') (κ' y) := fun k => by
        have hf1 := hmp_snd.integrable_comp_of_integrable ((Lp.memLp (e k.val)).integrable one_le_two)
        have hcp : Integrable (fun p : Y × Y => H p * (e k.val : Y → ℂ) p.2) (ν ⊗ₘ κ') :=
          (hf1.norm.const_mul 2).mono' (hHm.aestronglyMeasurable.mul hf1.aestronglyMeasurable)
            (Eventually.of_forall fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hHb p) (norm_nonneg _))
        exact ((Measure.integrable_compProd_iff hcp.aestronglyMeasurable).mp hcp).1
      have hee_fib : ∀ k j : Fin L, ∀ᵐ y ∂ν,
          Integrable (fun y' => (e k.val : Y → ℂ) y' * conj ((e j.val : Y → ℂ) y')) (κ' y) := fun k j => by
        have hcp := hmp_snd.integrable_comp_of_integrable
          (c5a_integrable_mul_conj (Lp.memLp (e k.val)) (Lp.memLp (e j.val)))
        exact ((Measure.integrable_compProd_iff hcp.aestronglyMeasurable).mp hcp).1
      have horth_fib : ∀ k j : Fin L, ∀ᵐ y ∂ν,
          ∫ y', (e k.val : Y → ℂ) y' * conj ((e j.val : Y → ℂ) y') ∂(κ' y) =
            if k = j then (if y ∈ E k.val then (1 : ℂ) else 0) else 0 := fun k j => by
        filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) A.le
          (c5a_integrable_mul_conj (Lp.memLp (e k.val)) (Lp.memLp (e j.val))),
          he_orth k.val j.val] with y h1 h2
        change ∫ y', (e k.val : Y → ℂ) y' * conj ((e j.val : Y → ℂ) y') ∂(κ y) = _
        rw [← h1, h2]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]; by_cases hy : y ∈ E k.val <;> simp [hy]
        · simp [hkj, Fin.val_injective.ne hkj]
      filter_upwards [ae_all_iff.2 fun k : Fin L => hK_coe (e k.val), ae_all_iff.2 he2_fib,
        ae_all_iff.2 hve_fib, ae_all_iff.2 fun k => ae_all_iff.2 (hee_fib k),
        ae_all_iff.2 fun k => ae_all_iff.2 (horth_fib k)] with y hK h2 hve hee horth
      haveI : IsProbabilityMeasure (κ' y) := inferInstance
      let v : Y → ℂ := fun y' => conj (H (y, y'))
      have hv2 : Integrable (fun y' => ‖v y'‖ ^ 2) (κ' y) :=
        (integrable_const (4 : ℝ)).mono'
          ((Complex.continuous_conj.measurable.comp (hHm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable.norm.pow 2)
          (Eventually.of_forall fun y' => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [v]; rw [Complex.norm_conj]
            calc ‖H (y, y')‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hHb (y, y')) 2
              _ = 4 := by norm_num)
      have hbess := c5a_bessel_fiber (κ' y) v hv2 L (fun k => (e k.val : Y → ℂ)) (fun k => y ∈ E k.val)
        h2 (fun k => by simpa [v] using hve k) hee horth
      have hv_le : ∫ y', ‖v y'‖ ^ 2 ∂(κ' y) ≤ 4 := by
        calc ∫ y', ‖v y'‖ ^ 2 ∂(κ' y) ≤ ∫ _y', (4 : ℝ) ∂(κ' y) :=
              integral_mono hv2 (integrable_const 4) fun y' => by
                dsimp only [v]; rw [Complex.norm_conj]
                calc ‖H (y, y')‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hHb (y, y')) 2
                  _ = 4 := by norm_num
          _ = 4 := by simp
      calc ∑ k : Fin L, ‖(K_op (e k.val) : Y → ℂ) y‖ ^ 2
          = ∑ k : Fin L, ‖∫ y', conj (v y') * (e k.val : Y → ℂ) y' ∂(κ' y)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ => by rw [hK k]; simp only [v, starRingEnd_self_apply]; rfl
        _ ≤ ∫ y', ‖v y'‖ ^ 2 ∂(κ' y) := hbess
        _ ≤ 4 := hv_le
    let F : Set Y := {y | 4 / δ < ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y}
    have hFm : MeasurableSet[A.ms] F := by
      letI : MeasurableSpace Y := A.ms
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ => measurable_const.indicator (hEm k.val))
    have hFm' : MeasurableSet F := A.le F hFm
    let indF : Y → ℂ := F.indicator (fun _ => (1 : ℂ))
    have hindF_m : Measurable[A.ms] indF := measurable_const.indicator hFm
    have hindF_b : ∀ y, ‖indF y‖ ≤ 1 := fun y => by dsimp only [indF]; by_cases hy : y ∈ F <;> simp [hy]
    have hmul_lb : ∀ k : Fin L, δ * ∫ y in F, ‖(e k.val : Y → ℂ) y‖ ^ 2 ∂ν ≤
        ∫ y in F, ‖(K_op (e k.val) : Y → ℂ) y‖ ^ 2 ∂ν := fun k => by
      let MF := c5aMulOp ν indF (hindF_m.mono A.le le_rfl) 1 zero_le_one hindF_b
      have h1 := hM_lb (MF (e k.val)) (hM_mul indF hindF_m 1 zero_le_one hindF_b (e k.val) (he_mem k.val))
      have hcomm : K_op (MF (e k.val)) = MF (K_op (e k.val)) := by
        have := congrArg (fun T => T (e k.val)) (hK_mul indF hindF_m 1 zero_le_one hindF_b)
        exact this.symm
      rw [hcomm] at h1
      have hnorm_eq : ∀ w : Lp ℂ 2 ν, ‖MF w‖ ^ 2 = ∫ y in F, ‖(w : Y → ℂ) y‖ ^ 2 ∂ν := fun w => by
        rw [Lp.norm_def, c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _), ← integral_indicator hFm']
        refine integral_congr_ae ?_
        filter_upwards [c5aMulOp_coeFn ν indF (hindF_m.mono A.le le_rfl) 1 zero_le_one hindF_b w] with y hy
        rw [hy]; dsimp only [indF]; by_cases hyF : y ∈ F <;> simp [hyF]
      rwa [hnorm_eq (e k.val), hnorm_eq (K_op (e k.val))] at h1
    have hsum_lb : δ * ∫ y in F, (∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y) ∂ν ≤ 4 * ν.real F := by
      have hL_eq : ∫ y in F, (∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y) ∂ν =
          ∑ k : Fin L, ∫ y in F, ‖(e k.val : Y → ℂ) y‖ ^ 2 ∂ν := by
        rw [integral_finsetSum Finset.univ (f := fun (k : Fin L) y => (E k.val).indicator (1 : Y → ℝ) y)
          fun (k : Fin L) _ => ((integrable_const (1 : ℝ)).indicator (A.le _ (hEm k.val))).integrableOn]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← setIntegral_condExp A.le (Lp.memLp (e k.val)).norm.integrable_sq hFm]
        exact (setIntegral_congr_ae hFm' ((he_nsq k.val).mono fun y hy _ => hy)).symm
      rw [hL_eq, Finset.mul_sum]
      calc ∑ k : Fin L, δ * ∫ y in F, ‖(e k.val : Y → ℂ) y‖ ^ 2 ∂ν
          ≤ ∑ k : Fin L, ∫ y in F, ‖(K_op (e k.val) : Y → ℂ) y‖ ^ 2 ∂ν := Finset.sum_le_sum fun k _ => hmul_lb k
        _ = ∫ y in F, (∑ k : Fin L, ‖(K_op (e k.val) : Y → ℂ) y‖ ^ 2) ∂ν :=
            (integral_finsetSum _ fun (k : Fin L) _ => (Lp.memLp (K_op (e k.val))).norm.integrable_sq.integrableOn).symm
        _ ≤ ∫ _y in F, (4 : ℝ) ∂ν :=
            setIntegral_mono_ae_restrict (integrable_finsetSum _ fun (k : Fin L) _ => (Lp.memLp (K_op (e k.val))).norm.integrable_sq.integrableOn)
              (integrable_const 4) (ae_restrict_of_ae hK_bessel)
        _ = 4 * ν.real F := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hF0 : ν F = 0 := by
      by_contra hne
      have hpos : 0 < ν.real F := ENNReal.toReal_pos hne (measure_ne_top ν F)
      let c₀ : ℝ := ((Nat.floor (4 / δ) + 1 : ℕ) : ℝ) - 4 / δ
      have hc₀ : 0 < c₀ := by
        dsimp only [c₀]; push_cast
        have := Nat.lt_floor_add_one (4 / δ); linarith
      have hge_F : ∀ y ∈ F, 4 / δ + c₀ ≤ ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y := by
        intro y hy
        have hy' : 4 / δ < ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y := hy
        have hnat : ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y =
            (((Finset.univ.filter fun k : Fin L => y ∈ E k.val).card : ℕ) : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : y ∈ E k.val <;> simp [hk]
        rw [hnat] at hy' ⊢
        have hlt_nat : Nat.floor (4 / δ) < (Finset.univ.filter fun k : Fin L => y ∈ E k.val).card :=
          (Nat.floor_lt (by positivity)).mpr hy'
        have hle_nat : Nat.floor (4 / δ) + 1 ≤ (Finset.univ.filter fun k : Fin L => y ∈ E k.val).card := hlt_nat
        have hle_real : ((Nat.floor (4 / δ) + 1 : ℕ) : ℝ) ≤
            (((Finset.univ.filter fun k : Fin L => y ∈ E k.val).card : ℕ) : ℝ) := by exact_mod_cast hle_nat
        dsimp only [c₀]; linarith
      have hgt : (4 / δ + c₀) * ν.real F ≤ ∫ y in F, (∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y) ∂ν := by
        have hconst : (4 / δ + c₀) * ν.real F = ∫ _y in F, (4 / δ + c₀ : ℝ) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact setIntegral_mono_on (integrable_const _)
          (integrable_finsetSum _ fun (k : Fin L) _ => ((integrable_const (1 : ℝ)).indicator (A.le _ (hEm k.val))).integrableOn)
          hFm' hge_F
      have h4 : δ * ((4 / δ) * ν.real F) = 4 * ν.real F := by field_simp [hδ.ne']
      have hmul := mul_le_mul_of_nonneg_left hgt hδ.le
      nlinarith [mul_pos (mul_pos hδ hc₀) hpos]
    rw [ae_iff]
    have hset : {a : Y | ¬ ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) a ≤ 4 / δ} = F := by
      ext y; simp [F]
    rw [hset]; exact hF0
  -- Step 3: Compress `{e k}` into `D` fiberwise orthonormal functions `f : Fin D → M_cl`
  let D : ℕ := Nat.floor (4 / δ) + 1
  have hcard_lt : ∀ᵐ y ∂ν, ∀ L : ℕ, ((Finset.range L).filter (fun k => y ∈ E k)).card < D := by
    filter_upwards [ae_all_iff.2 hrank_L] with y hy L
    have h1 := hy L
    have hnat : ∑ k : Fin L, (E k.val).indicator (1 : Y → ℝ) y =
        (((Finset.range L).filter (fun k => y ∈ E k)).card : ℝ) := by
      have hbij : (Finset.univ.filter fun k : Fin L => y ∈ E k.val).card =
          ((Finset.range L).filter (fun k => y ∈ E k)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
          exact ⟨k.isLt, hk⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
          exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
      rw [← hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : y ∈ E k.val <;> simp [hk]
    rw [hnat] at h1
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr h1)
  exact ⟨gseq, e, E, D, hgdense, he_mem, hEm, he_orth, hg_span, hcard_lt⟩

open Classical in
private lemma c5a_gs_compress_and_proj {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M)
      (w : Lp ℂ 2 ν), w ∈ M_cl → c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl)
    (gseq : ℕ → M_cl) (hgdense : DenseRange gseq)
    (e : ℕ → Lp ℂ 2 ν) (E : ℕ → Set Y) (D : ℕ)
    (he_mem : ∀ k, e k ∈ M_cl) (hEm : ∀ k, MeasurableSet[A.ms] (E k))
    (he_orth : ∀ k j, ν[fun y => (e k : Y → ℂ) y * conj ((e j : Y → ℂ) y) | A.ms] =ᵐ[ν]
      if k = j then (E k).indicator (fun _ => (1 : ℂ)) else 0)
    (hg_span : ∀ n : ℕ, ∃ c : Fin (n + 1) → Y → ℂ, (∀ k, Measurable[A.ms] (c k)) ∧
      ((gseq n).1 : Y → ℂ) =ᵐ[ν] fun y => ∑ k : Fin (n + 1), c k y * (e k.val : Y → ℂ) y)
    (hcard_lt : ∀ᵐ y ∂ν, ∀ L : ℕ, ((Finset.range L).filter (fun k => y ∈ E k)).card < D) :
    ∃ (f : Fin D → Lp ℂ 2 ν) (G : Fin D → Set Y),
      (∀ r, f r ∈ M_cl) ∧ (∀ r, MeasurableSet[A.ms] (G r)) ∧
      (∀ r s, ν[fun y => (f r : Y → ℂ) y * conj ((f s : Y → ℂ) y) | A.ms] =ᵐ[ν]
        if r = s then (G r).indicator (fun _ => (1 : ℂ)) else 0) ∧
      (∀ r, ∀ᵐ y ∂ν, y ∉ G r → (f r : Y → ℂ) y = 0) ∧
      ∀ w ∈ M_cl, (w : Y → ℂ) =ᵐ[ν] fun y =>
        ∑ r : Fin D, (ν[fun z => (w : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y * (f r : Y → ℂ) y := by
  classical
  have he_nsq : ∀ k, ν[fun y => ‖(e k : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] (E k).indicator (fun _ => (1 : ℝ)) :=
    fun k => c5a_condExp_nsq_of_ip ν A (e k) (hEm k) (by simpa using he_orth k k)
  let F : Fin D → ℕ → Set Y := fun r k =>
    {y | y ∈ E k ∧ ((Finset.range k).filter (fun j => y ∈ E j)).card = r.val}
  have hFm : ∀ r k, MeasurableSet[A.ms] (F r k) := fun r k => by
    letI : MeasurableSpace Y := A.ms
    have hcard_m : Measurable (fun y : Y => ((Finset.range k).filter (fun j => y ∈ E j)).card) := by
      have hsum : (fun y : Y => ((Finset.range k).filter (fun j => y ∈ E j)).card) =
          fun y => ∑ j ∈ Finset.range k, (E j).indicator (fun _ => (1 : ℕ)) y := by
        funext y; rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_; by_cases hj : y ∈ E j <;> simp [hj]
      rw [hsum]
      exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (hEm j)
    exact (hEm k).inter (hcard_m (measurableSet_singleton r.val))
  have hF_disj_k : ∀ r {k₁ k₂}, k₁ ≠ k₂ → Disjoint (F r k₁) (F r k₂) := by
    intro r k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : insert k₁ ((Finset.range k₁).filter (fun j => y ∈ E j)) ⊆
          (Finset.range k₂).filter (fun j => y ∈ E j) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | ⟨hjk, hjE⟩
        · exact ⟨hlt, hy₁.1⟩
        · exact ⟨lt_trans hjk hlt, hjE⟩
      have hnot : k₁ ∉ (Finset.range k₁).filter (fun j => y ∈ E j) := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hy₁.2, hy₂.2] at hcard; omega
    · have hsub : insert k₂ ((Finset.range k₂).filter (fun j => y ∈ E j)) ⊆
          (Finset.range k₁).filter (fun j => y ∈ E j) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | ⟨hjk, hjE⟩
        · exact ⟨hgt, hy₂.1⟩
        · exact ⟨lt_trans hjk hgt, hjE⟩
      have hnot : k₂ ∉ (Finset.range k₂).filter (fun j => y ∈ E j) := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hy₁.2, hy₂.2] at hcard; omega
  have hF_disj_r : ∀ {r₁ r₂} k, r₁ ≠ r₂ → Disjoint (F r₁ k) (F r₂ k) := by
    intro r₁ r₂ k hne
    rw [Set.disjoint_left]; intro y hy₁ hy₂
    exact hne (Fin.ext (hy₁.2.symm.trans hy₂.2))
  let G : Fin D → Set Y := fun r => ⋃ k : ℕ, F r k
  have hGm : ∀ r, MeasurableSet[A.ms] (G r) := fun r => MeasurableSet.iUnion (hFm r)
  let f_raw : Fin D → Y → ℂ := fun r y => ∑' k : ℕ, (F r k).indicator (fun z => (e k : Y → ℂ) z) y
  have hf_raw_on : ∀ r k y, y ∈ F r k → f_raw r y = (e k : Y → ℂ) y := fun r k y hy => by
    dsimp only [f_raw]
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem hy _
    · intro j hj
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hj.symm) hy) _
  have hf_raw_off : ∀ r y, y ∉ G r → f_raw r y = 0 := fun r y hy => by
    dsimp only [f_raw]
    exact (tsum_congr fun k => Set.indicator_of_notMem (fun hk => hy (Set.mem_iUnion.mpr ⟨k, hk⟩)) _).trans tsum_zero
  have hf_mem : ∀ r, MemLp (f_raw r) 2 ν := fun r => by
    have hasm : AEStronglyMeasurable (f_raw r) ν := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N y => ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          (Lp.aestronglyMeasurable (e k)).indicator (A.le _ (hFm r k))) (Eventually.of_forall fun y => ?_)
      by_cases hyG : y ∈ G r
      · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hyG
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [hf_raw_on r k₀ y hk₀, Finset.sum_eq_single k₀]
        · exact (Set.indicator_of_mem hk₀ _).symm
        · intro j _ hj; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hj.symm) hk₀) (fun z => (e j : Y → ℂ) z)
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [hf_raw_off r y hyG]
        refine tendsto_const_nhds.congr fun N => (Finset.sum_eq_zero fun k _ => ?_).symm
        exact Set.indicator_of_notMem (fun hk => hyG (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ⟨hasm.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun y => ‖‖f_raw r y‖ ^ 2‖ₑ) =
        fun y => ∑' k : ℕ, (F r k).indicator (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2)) y := by
      funext y
      by_cases hyG : y ∈ G r
      · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hyG
        rw [hf_raw_on r k₀ y hk₀, Real.enorm_eq_ofReal (sq_nonneg _), tsum_eq_single k₀]
        · exact (Set.indicator_of_mem hk₀ (fun z => ENNReal.ofReal (‖(e k₀ : Y → ℂ) z‖ ^ 2))).symm
        · intro j hj; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hj.symm) hk₀) _
      · rw [hf_raw_off r y hyG]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, enorm_zero]
        have htsum : (∑' k : ℕ, (F r k).indicator (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2)) y) = 0 :=
          (tsum_congr fun k => Set.indicator_of_notMem (fun hk => hyG (Set.mem_iUnion.mpr ⟨k, hk⟩))
            (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2))).trans tsum_zero
        exact htsum.symm
    have hterm_am : ∀ k : ℕ, AEMeasurable (fun y => (F r k).indicator (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2)) y) ν :=
      fun k => (ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable (e k)).norm.pow 2).aemeasurable).indicator (A.le _ (hFm r k))
    rw [hnorm_eq, lintegral_tsum hterm_am]
    have hterm : ∀ k : ℕ, ∫⁻ y, (F r k).indicator (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2)) y ∂ν =
        ν (F r k) := fun k => by
      have h1 : (fun y => (F r k).indicator (fun z => ENNReal.ofReal (‖(e k : Y → ℂ) z‖ ^ 2)) y) =
          fun y => (F r k).indicator (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (‖(e k : Y → ℂ) y‖ ^ 2) := by
        funext y; by_cases hy : y ∈ F r k <;> simp [hy]
      rw [h1, c5a_lintegral_mul_condExp ν A ((F r k).indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator (hFm r k)) (fun z => ‖(e k : Y → ℂ) z‖ ^ 2)
        (Lp.memLp (e k)).norm.integrable_sq (fun _ => sq_nonneg _)]
      have h2 : ∫⁻ y, (F r k).indicator (fun _ => (1 : ℝ≥0∞)) y *
            ENNReal.ofReal ((ν[fun z => ‖(e k : Y → ℂ) z‖ ^ 2 | A.ms]) y) ∂ν =
          ∫⁻ y, (F r k).indicator (fun _ => (1 : ℝ≥0∞)) y ∂ν := by
        refine lintegral_congr_ae ((he_nsq k).mono fun y hy => ?_)
        dsimp only; rw [hy]
        by_cases hyF : y ∈ F r k
        · simp [hyF, hyF.1]
        · simp [hyF]
      have h1' : (fun y => (F r k).indicator (fun _ => (1 : ℝ≥0∞)) y) = (F r k).indicator 1 := rfl
      rw [h2, h1', lintegral_indicator_one (A.le _ (hFm r k))]
    simp_rw [hterm]
    rw [← measure_iUnion (fun k₁ k₂ h => hF_disj_k r h) (fun k => A.le _ (hFm r k))]
    exact measure_lt_top ν _
  let f : Fin D → Lp ℂ 2 ν := fun r => (hf_mem r).toLp (f_raw r)
  have hf_coe : ∀ r, (f r : Y → ℂ) =ᵐ[ν] f_raw r := fun r => (hf_mem r).coeFn_toLp
  have hf_mem_cl : ∀ r, f r ∈ M_cl := fun r => by
    let term : ℕ → Lp ℂ 2 ν := fun k =>
      c5aMulOp ν ((F r k).indicator (fun _ => (1 : ℂ)))
        ((measurable_const.indicator (hFm r k)).mono A.le le_rfl) 1 zero_le_one
        (fun y => by by_cases hy : y ∈ F r k <;> simp [hy]) (e k)
    have hterm_cl : ∀ k, term k ∈ M_cl := fun k =>
      hM_mul _ (measurable_const.indicator (hFm r k)) 1 zero_le_one
        (fun y => by by_cases hy : y ∈ F r k <;> simp [hy]) (e k) (he_mem k)
    let SN : ℕ → Lp ℂ 2 ν := fun N => ∑ k ∈ Finset.range N, term k
    have hSN_cl : ∀ N, SN N ∈ M_cl := fun N => M_cl.sum_mem fun k _ => hterm_cl k
    have hSN_coe : ∀ N, (SN N : Y → ℂ) =ᵐ[ν] fun y =>
        ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y := fun N => by
      have h1 := c5a_coeFn_finset_sum (Finset.range N) term
      have h2 := ae_all_iff.2 fun k => c5aMulOp_coeFn ν ((F r k).indicator (fun _ => (1 : ℂ)))
        ((measurable_const.indicator (hFm r k)).mono A.le le_rfl) 1 zero_le_one
        (fun y => by by_cases hy : y ∈ F r k <;> simp [hy]) (e k)
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hy1]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy2 k]; by_cases hyF : y ∈ F r k <;> simp [hyF]
    have htend : Tendsto SN atTop (𝓝 (f r)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hdiff_lim : Tendsto (fun N : ℕ =>
          ∫ y, ‖(∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y) - f_raw r y‖ ^ 2 ∂ν)
          atTop (𝓝 0) := by
        have h0 : ∫ _y : Y, (0 : ℝ) ∂ν = 0 := by simp
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun y => ‖f_raw r y‖ ^ 2)
          (fun N => ((Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
            (Lp.aestronglyMeasurable (e k)).indicator (A.le _ (hFm r k))).sub (hf_mem r).aestronglyMeasurable).norm.pow 2)
          (hf_mem r).norm.integrable_sq (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hyG : y ∈ G r
          · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hyG
            rw [hf_raw_on r k₀ y hk₀]
            by_cases hkN : k₀ < N
            · have hsum : ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y = (e k₀ : Y → ℂ) y := by
                rw [Finset.sum_eq_single k₀]
                · exact Set.indicator_of_mem hk₀ _
                · intro j _ hj; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hj.symm) hk₀) _
                · intro hnot; exact absurd (Finset.mem_range.mpr hkN) hnot
              rw [hsum, sub_self, norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
            · have hsum : ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hne : j ≠ k₀ := fun h => hkN (h ▸ Finset.mem_range.mp hj)
                exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hne.symm) hk₀) _
              rw [hsum, zero_sub, norm_neg]
          · rw [hf_raw_off r y hyG]
            have hsum : ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y = 0 :=
              Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hk => hyG (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
            rw [hsum]; simp
        · by_cases hyG : y ∈ G r
          · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hyG
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
            rw [hf_raw_on r k₀ y hk₀, Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro j _ hj; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hj.symm) hk₀) _
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [hf_raw_off r y hyG]
            refine tendsto_const_nhds.congr fun N => ?_
            have hsum : ∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y = 0 :=
              Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hk => hyG (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
            rw [hsum]; simp
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdiff_lim.eventually (eventually_lt_nhds (sq_pos_of_pos hε)))
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have heq_sq : (eLpNorm (⇑(SN N - f r)) 2 ν).toReal ^ 2 =
          ∫ y, ‖(∑ k ∈ Finset.range N, (F r k).indicator (fun z => (e k : Y → ℂ) z) y) - f_raw r y‖ ^ 2 ∂ν := by
        rw [c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (SN N) (f r), hSN_coe N, hf_coe r] with y h1 h2 h3
        simp only [h1, Pi.sub_apply, h2, h3]
      have hlt : (eLpNorm (⇑(SN N - f r)) 2 ν).toReal ^ 2 < ε ^ 2 := by rw [heq_sq]; exact hN₀ N hN
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (⇑(SN N - f r)) 2 ν)]
    exact hM_cl.mem_of_tendsto htend (Eventually.of_forall hSN_cl)
  -- Orthonormality of `f : Fin D → M_cl`
  have hf_orth : ∀ r s : Fin D,
      ν[fun y => (f r : Y → ℂ) y * conj ((f s : Y → ℂ) y) | A.ms] =ᵐ[ν]
        if r = s then (G r).indicator (fun _ => (1 : ℂ)) else 0 := fun r s => by
    have hon : ∀ k j : ℕ,
        ∀ᵐ y ∂ν, y ∈ F r k → y ∈ F s j →
          (ν[fun z => (f r : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]) y =
            if r = s then 1 else 0 := fun k j => by
      let Sset : Set Y := F r k ∩ F s j
      have hSm : MeasurableSet[A.ms] Sset := (hFm r k).inter (hFm s j)
      have hmul1 := c5a_condExp_indicator_mul ν A hSm
        (c5a_integrable_mul_conj (Lp.memLp (f r)) (Lp.memLp (f s)))
      have hmul2 := c5a_condExp_indicator_mul ν A hSm
        (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp (e j)))
      have hcongr : ν[fun z => Sset.indicator (fun _ => (1 : ℂ)) z * ((f r : Y → ℂ) z * conj ((f s : Y → ℂ) z)) | A.ms] =ᵐ[ν]
          ν[fun z => Sset.indicator (fun _ => (1 : ℂ)) z * ((e k : Y → ℂ) z * conj ((e j : Y → ℂ) z)) | A.ms] := by
        refine condExp_congr_ae ?_
        filter_upwards [hf_coe r, hf_coe s] with y hyr hys
        by_cases hyS : y ∈ Sset
        · simp only [Set.indicator_of_mem hyS, one_mul, hyr, hys, hf_raw_on r k y hyS.1, hf_raw_on s j y hyS.2]
        · simp [hyS]
      filter_upwards [hmul1, hmul2, hcongr, he_orth k j] with y h1 h2 h3 h4 hyr hys
      have hyS : y ∈ Sset := ⟨hyr, hys⟩
      have hL : (ν[fun z => (f r : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]) y =
          (ν[fun z => (e k : Y → ℂ) z * conj ((e j : Y → ℂ) z) | A.ms]) y := by
        have h1' := h1; have h2' := h2
        simp only [Set.indicator_of_mem hyS, one_mul] at h1' h2'
        rw [← h1', h3, h2']
      rw [hL, h4]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte]
        have hkj : k = j := by
          by_contra hne; exact Set.disjoint_left.mp (hF_disj_k r hne) hyr hys
        subst hkj; simp [hyr.1]
      · simp only [hrs, ↓reduceIte]
        have hkj : k ≠ j := by
          rintro rfl; exact Set.disjoint_left.mp (hF_disj_r k hrs) hyr hys
        simp [hkj]
    have hoff_r : ∀ᵐ y ∂ν, y ∉ G r →
        (ν[fun z => (f r : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]) y = 0 := by
      have hmul := c5a_condExp_indicator_mul ν A (hGm r).compl
        (c5a_integrable_mul_conj (Lp.memLp (f r)) (Lp.memLp (f s)))
      have h0 : ν[fun z => (G r)ᶜ.indicator (fun _ => (1 : ℂ)) z * ((f r : Y → ℂ) z * conj ((f s : Y → ℂ) z)) | A.ms] =ᵐ[ν] 0 := by
        refine (condExp_congr_ae ?_).trans (by rw [condExp_zero])
        filter_upwards [hf_coe r] with y hy
        by_cases hyG : y ∈ G r
        · simp [hyG]
        · simp [hyG, hy, hf_raw_off r y hyG]
      filter_upwards [hmul, h0] with y h1 h2 hyG
      have hyc : y ∈ (G r)ᶜ := hyG
      simp only [Set.indicator_of_mem hyc, one_mul] at h1
      rw [← h1]; exact h2
    have hoff_s : ∀ᵐ y ∂ν, y ∉ G s →
        (ν[fun z => (f r : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]) y = 0 := by
      have hmul := c5a_condExp_indicator_mul ν A (hGm s).compl
        (c5a_integrable_mul_conj (Lp.memLp (f r)) (Lp.memLp (f s)))
      have h0 : ν[fun z => (G s)ᶜ.indicator (fun _ => (1 : ℂ)) z * ((f r : Y → ℂ) z * conj ((f s : Y → ℂ) z)) | A.ms] =ᵐ[ν] 0 := by
        refine (condExp_congr_ae ?_).trans (by rw [condExp_zero])
        filter_upwards [hf_coe s] with y hy
        by_cases hyG : y ∈ G s
        · simp [hyG]
        · simp [hyG, hy, hf_raw_off s y hyG]
      filter_upwards [hmul, h0] with y h1 h2 hyG
      have hyc : y ∈ (G s)ᶜ := hyG
      simp only [Set.indicator_of_mem hyc, one_mul] at h1
      rw [← h1]; exact h2
    filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (hon k), hoff_r, hoff_s] with y hon_y hr_y hs_y
    by_cases hyr : y ∈ G r
    · by_cases hys : y ∈ G s
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyr
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hys
        rw [hon_y k j hk hj]
        by_cases hrs : r = s
        · subst hrs; simp [hyr]
        · simp [hrs]
      · rw [hs_y hys]
        by_cases hrs : r = s
        · subst hrs; simp [hys]
        · simp [hrs]
    · rw [hr_y hyr]
      by_cases hrs : r = s
      · subst hrs; simp [hyr]
      · simp [hrs]
  have hf_nsq : ∀ r : Fin D, ν[fun y => ‖(f r : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] (G r).indicator (fun _ => (1 : ℝ)) :=
    fun r => c5a_condExp_nsq_of_ip ν A (f r) (hGm r) (by simpa using hf_orth r r)
  -- Step 4: Fiberwise projection `P_f` onto `span_A(f_0, ..., f_{D-1})` equals `id` on `M_cl`
  have hproj_mem : ∀ (w : Lp ℂ 2 ν) (r : Fin D),
      MemLp (fun y => (ν[fun z => (w : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y * (f r : Y → ℂ) y) 2 ν ∧
      (eLpNorm (fun y => (ν[fun z => (w : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y * (f r : Y → ℂ) y) 2 ν).toReal ≤
        ‖w‖ := fun w r => by
    let cw := ν[fun z => (w : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]
    have hcw_m : Measurable[A.ms] cw := stronglyMeasurable_condExp.measurable
    have hasm : AEStronglyMeasurable (fun y => cw y * (f r : Y → ℂ) y) ν :=
      (hcw_m.mono A.le le_rfl).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f r))
    have hle_lint : ∫⁻ y, ENNReal.ofReal (‖cw y * (f r : Y → ℂ) y‖ ^ 2) ∂ν ≤
        ∫⁻ y, ENNReal.ofReal (‖(w : Y → ℂ) y‖ ^ 2) ∂ν := by
      have h1 : ∫⁻ y, ENNReal.ofReal (‖cw y * (f r : Y → ℂ) y‖ ^ 2) ∂ν =
          ∫⁻ y, ENNReal.ofReal (‖cw y‖ ^ 2) * ENNReal.ofReal (‖(f r : Y → ℂ) y‖ ^ 2) ∂ν := by
        refine lintegral_congr fun y => ?_
        rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [h1, c5a_lintegral_mul_condExp ν A (fun y => ENNReal.ofReal (‖cw y‖ ^ 2))
        (by letI : MeasurableSpace Y := A.ms; exact ENNReal.measurable_ofReal.comp (hcw_m.norm.pow_const 2))
        (fun y => ‖(f r : Y → ℂ) y‖ ^ 2) (Lp.memLp (f r)).norm.integrable_sq (fun _ => sq_nonneg _)]
      have h2 : ∫⁻ y, ENNReal.ofReal (‖cw y‖ ^ 2) * ENNReal.ofReal ((ν[fun y => ‖(f r : Y → ℂ) y‖ ^ 2 | A.ms]) y) ∂ν ≤
          ∫⁻ y, ENNReal.ofReal ((ν[fun z => ‖(w : Y → ℂ) z‖ ^ 2 | A.ms]) y) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [c5a_ip_sq_le ν A w (f r), hf_nsq r] with y hcs hnsq
        rw [hnsq] at hcs ⊢
        by_cases hyG : y ∈ G r
        · simp only [Set.indicator_of_mem hyG, mul_one, ENNReal.ofReal_one] at hcs ⊢
          exact ENNReal.ofReal_le_ofReal hcs
        · simp [hyG]
      refine h2.trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
          (condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)),
        integral_condExp A.le,
        ofReal_integral_eq_lintegral_ofReal (Lp.memLp w).norm.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
    have hmem : MemLp (fun y => cw y * (f r : Y → ℂ) y) 2 ν := by
      refine (memLp_two_iff_integrable_sq_norm hasm).mpr ⟨hasm.norm.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun y => ‖‖cw y * (f r : Y → ℂ) y‖ ^ 2‖ₑ) = fun y => ENNReal.ofReal (‖cw y * (f r : Y → ℂ) y‖ ^ 2) :=
        funext fun y => Real.enorm_eq_ofReal (sq_nonneg _)
      rw [heq]
      refine lt_of_le_of_lt hle_lint ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp w).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    refine ⟨hmem, ?_⟩
    have hsq : (eLpNorm (fun y => cw y * (f r : Y → ℂ) y) 2 ν).toReal ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq hasm, Lp.norm_def, c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable w)]
      have hL : ENNReal.ofReal (∫ y, ‖cw y * (f r : Y → ℂ) y‖ ^ 2 ∂ν) ≤
          ENNReal.ofReal (∫ y, ‖(w : Y → ℂ) y‖ ^ 2 ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal (Lp.memLp w).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
        exact hle_lint
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hL
    have hrt := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (norm_nonneg w)] at hrt
  let Pf : Lp ℂ 2 ν → Lp ℂ 2 ν := fun w => ∑ r : Fin D, (hproj_mem w r).1.toLp _
  have hPf_sub : ∀ w₁ w₂, Pf (w₁ - w₂) = Pf w₁ - Pf w₂ := fun w₁ w₂ => by
    ext1
    have h1 := c5a_coeFn_finset_sum Finset.univ (fun r => (hproj_mem (w₁ - w₂) r).1.toLp _)
    have h2 := c5a_coeFn_finset_sum Finset.univ (fun r => (hproj_mem w₁ r).1.toLp _)
    have h3 := c5a_coeFn_finset_sum Finset.univ (fun r => (hproj_mem w₂ r).1.toLp _)
    have hce_sub : ∀ r : Fin D,
        ν[fun z => (⇑(w₁ - w₂) : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms] =ᵐ[ν]
          fun z => (ν[fun z => (w₁ : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) z -
            (ν[fun z => (w₂ : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) z := fun r => by
      have ha := condExp_congr_ae (m := A.ms) ((Lp.coeFn_sub w₁ w₂).mono fun z hz => by
        change (⇑(w₁ - w₂) : Y → ℂ) z * conj ((f r : Y → ℂ) z) =
          (w₁ : Y → ℂ) z * conj ((f r : Y → ℂ) z) - (w₂ : Y → ℂ) z * conj ((f r : Y → ℂ) z)
        rw [hz, Pi.sub_apply, sub_mul])
      have hb := condExp_sub (μ := ν) (m := A.ms)
        (c5a_integrable_mul_conj (Lp.memLp w₁) (Lp.memLp (f r)))
        (c5a_integrable_mul_conj (Lp.memLp w₂) (Lp.memLp (f r)))
      exact ha.trans hb
    filter_upwards [h1, Lp.coeFn_sub (Pf w₁) (Pf w₂), h2, h3,
      ae_all_iff.2 fun r => (hproj_mem (w₁ - w₂) r).1.coeFn_toLp,
      ae_all_iff.2 fun r => (hproj_mem w₁ r).1.coeFn_toLp,
      ae_all_iff.2 fun r => (hproj_mem w₂ r).1.coeFn_toLp,
      ae_all_iff.2 hce_sub] with y hy1 hysub hy2 hy3 ht0 ht1 ht2 hce
    rw [hy1, hysub, Pi.sub_apply, hy2, hy3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ht0 r, ht1 r, ht2 r, hce r]; ring
  have hPf_norm : ∀ w, ‖Pf w‖ ≤ (D : ℝ) * ‖w‖ := fun w => by
    calc ‖Pf w‖ ≤ ∑ r : Fin D, ‖(hproj_mem w r).1.toLp _‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin D, ‖w‖ := Finset.sum_le_sum fun r _ => by
          rw [Lp.norm_def, eLpNorm_congr_ae (hproj_mem w r).1.coeFn_toLp]
          exact (hproj_mem w r).2
      _ = (D : ℝ) * ‖w‖ := by simp
  have hPf_cont : Continuous Pf := by
    rw [Metric.continuous_iff]
    intro w ε hε
    refine ⟨ε / ((D : ℝ) + 1), by positivity, fun w' hw' => ?_⟩
    rw [dist_eq_norm] at hw' ⊢
    rw [← hPf_sub]
    calc ‖Pf (w' - w)‖ ≤ (D : ℝ) * ‖w' - w‖ := hPf_norm _
      _ ≤ ((D : ℝ) + 1) * ‖w' - w‖ := by nlinarith [norm_nonneg (w' - w)]
      _ < ((D : ℝ) + 1) * (ε / ((D : ℝ) + 1)) := mul_lt_mul_of_pos_left hw' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hce_ek : ∀ (k : ℕ) (r : Fin D),
      ν[fun z => (e k : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms] =ᵐ[ν]
        (F r k).indicator (fun _ => (1 : ℂ)) := fun k r => by
    have hon : ∀ j : ℕ, ∀ᵐ y ∂ν, y ∈ F r j →
        (ν[fun z => (e k : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y =
          if j = k then 1 else 0 := fun j => by
      have hmul1 := c5a_condExp_indicator_mul ν A (hFm r j)
        (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp (f r)))
      have hmul2 := c5a_condExp_indicator_mul ν A (hFm r j)
        (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp (e j)))
      have hcongr : ν[fun z => (F r j).indicator (fun _ => (1 : ℂ)) z * ((e k : Y → ℂ) z * conj ((f r : Y → ℂ) z)) | A.ms] =ᵐ[ν]
          ν[fun z => (F r j).indicator (fun _ => (1 : ℂ)) z * ((e k : Y → ℂ) z * conj ((e j : Y → ℂ) z)) | A.ms] := by
        refine condExp_congr_ae (hf_coe r |>.mono fun y hy => ?_)
        by_cases hyF : y ∈ F r j
        · simp only [Set.indicator_of_mem hyF, one_mul, hy, hf_raw_on r j y hyF]
        · simp [hyF]
      filter_upwards [hmul1, hmul2, hcongr, he_orth k j] with y h1 h2 h3 h4 hyF
      simp only [Set.indicator_of_mem hyF, one_mul] at h1 h2
      rw [← h1, h3, h2, h4]
      by_cases hjk : j = k
      · subst hjk; simp [hyF.1]
      · simp [Ne.symm hjk, hjk]
    have hoff : ∀ᵐ y ∂ν, y ∉ G r →
        (ν[fun z => (e k : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y = 0 := by
      have hmul := c5a_condExp_indicator_mul ν A (hGm r).compl
        (c5a_integrable_mul_conj (Lp.memLp (e k)) (Lp.memLp (f r)))
      have h0 : ν[fun z => (G r)ᶜ.indicator (fun _ => (1 : ℂ)) z * ((e k : Y → ℂ) z * conj ((f r : Y → ℂ) z)) | A.ms] =ᵐ[ν] 0 := by
        refine (condExp_congr_ae (hf_coe r |>.mono fun y hy => ?_)).trans (by rw [condExp_zero])
        by_cases hyG : y ∈ G r
        · simp [hyG]
        · simp [hyG, hy, hf_raw_off r y hyG]
      filter_upwards [hmul, h0] with y h1 h2 hyG
      have hyc : y ∈ (G r)ᶜ := hyG
      simp only [Set.indicator_of_mem hyc, one_mul] at h1
      rw [← h1]; exact h2
    filter_upwards [ae_all_iff.2 hon, hoff] with y hon_y hoff_y
    by_cases hyG : y ∈ G r
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyG
      rw [hon_y j hj]
      by_cases hjk : j = k
      · subst hjk; simp [hj]
      · simp only [hjk, ↓reduceIte]
        exact (Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_k r hjk) hj) _).symm
    · rw [hoff_y hyG]
      exact (Set.indicator_of_notMem (fun hk => hyG (Set.mem_iUnion.mpr ⟨k, hk⟩)) _).symm
  have hPf_eq : ∀ w ∈ M_cl, Pf w = w := by
    have hPf_g : ∀ n : ℕ, Pf (gseq n).1 = (gseq n).1 := fun n => by
      obtain ⟨c, hcm, hsp⟩ := hg_span n
      have hce_g : ∀ r : Fin D,
          ν[fun z => ((gseq n).1 : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms] =ᵐ[ν]
            fun z => ∑ k : Fin (n + 1), c k z * (F r k.val).indicator (fun _ => (1 : ℂ)) z := fun r => by
        let MN : ℕ → Set Y := fun N => {y | ∀ k : Fin (n + 1), ‖c k y‖ ≤ (N : ℝ)}
        have hMNm : ∀ N, MeasurableSet[A.ms] (MN N) := fun N => by
          have hMN_eq : MN N = ⋂ k : Fin (n + 1), {y | ‖c k y‖ ≤ (N : ℝ)} := by ext y; simp [MN]
          rw [hMN_eq]
          letI : MeasurableSpace Y := A.ms
          exact MeasurableSet.iInter fun k => measurableSet_le (hcm k).norm measurable_const
        have honN : ∀ N : ℕ, ∀ᵐ y ∂ν, y ∈ MN N →
            (ν[fun z => ((gseq n).1 : Y → ℂ) z * conj ((f r : Y → ℂ) z) | A.ms]) y =
              ∑ k : Fin (n + 1), c k y * (F r k.val).indicator (fun _ => (1 : ℂ)) y := fun N => by
          have hmulL := c5a_condExp_indicator_mul ν A (hMNm N)
            (c5a_integrable_mul_conj (Lp.memLp (gseq n).1) (Lp.memLp (f r)))
          have hck_int : ∀ k : Fin (n + 1),
              Integrable (fun z => ((MN N).indicator (c k) z) * ((e k.val : Y → ℂ) z * conj ((f r : Y → ℂ) z))) ν := fun k =>
            ((c5a_integrable_mul_conj (Lp.memLp (e k.val)) (Lp.memLp (f r))).norm.const_mul (N : ℝ)).mono'
              ((((hcm k).mono A.le le_rfl).indicator (A.le _ (hMNm N))).aestronglyMeasurable.mul
                ((Lp.aestronglyMeasurable (e k.val)).mul (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (f r)))))
              (Eventually.of_forall fun z => by
                rw [norm_mul]
                by_cases hz : z ∈ MN N
                · simp only [Set.indicator_of_mem hz]
                  exact mul_le_mul_of_nonneg_right (hz k) (norm_nonneg _)
                · simp only [Set.indicator_of_notMem hz, norm_zero, zero_mul]
                  positivity)
          have hcongr : ν[fun z => (MN N).indicator (fun _ => (1 : ℂ)) z *
                (((gseq n).1 : Y → ℂ) z * conj ((f r : Y → ℂ) z)) | A.ms] =ᵐ[ν]
              ν[∑ k : Fin (n + 1), fun z => ((MN N).indicator (c k) z) *
                ((e k.val : Y → ℂ) z * conj ((f r : Y → ℂ) z)) | A.ms] := by
            refine condExp_congr_ae (hsp.mono fun z hz => ?_)
            dsimp only; rw [hz, Finset.sum_apply]
            by_cases hzM : z ∈ MN N
            · simp only [Set.indicator_of_mem hzM, one_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
            · simp [hzM]
          have hsum_ce := condExp_finsetSum (μ := ν) (m := A.ms) (s := Finset.univ)
            (f := fun (k : Fin (n + 1)) z => ((MN N).indicator (c k) z) * ((e k.val : Y → ℂ) z * conj ((f r : Y → ℂ) z)))
            (fun k _ => hck_int k)
          have hterm_ce : ∀ k : Fin (n + 1),
              ν[fun z => ((MN N).indicator (c k) z) * ((e k.val : Y → ℂ) z * conj ((f r : Y → ℂ) z)) | A.ms] =ᵐ[ν]
                fun z => (MN N).indicator (c k) z * (F r k.val).indicator (fun _ => (1 : ℂ)) z := fun k => by
            have hm1 := c5a_condExp_mul_left ν A ((hcm k).indicator (hMNm N)).stronglyMeasurable
              (hck_int k) (c5a_integrable_mul_conj (Lp.memLp (e k.val)) (Lp.memLp (f r)))
            filter_upwards [hm1, hce_ek k.val r] with y hy1 hy2
            rw [hy1, hy2]
          filter_upwards [hmulL, hcongr, hsum_ce, ae_all_iff.2 hterm_ce] with y h1 h2 h3 h4 hyM
          simp only [Set.indicator_of_mem hyM, one_mul] at h1
          rw [← h1, h2, h3, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [h4 k, Set.indicator_of_mem hyM]
        filter_upwards [ae_all_iff.2 honN] with y hy
        obtain ⟨N, hN⟩ := exists_nat_ge (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩ fun k : Fin (n + 1) => ‖c k y‖)
        exact hy N fun k => (Finset.le_sup' (fun k : Fin (n + 1) => ‖c k y‖) (Finset.mem_univ k)).trans hN
      ext1
      filter_upwards [c5a_coeFn_finset_sum Finset.univ (fun r => (hproj_mem (gseq n).1 r).1.toLp _),
        ae_all_iff.2 fun r => (hproj_mem (gseq n).1 r).1.coeFn_toLp,
        ae_all_iff.2 hce_g, ae_all_iff.2 hf_coe, hsp, hcard_lt,
        ae_all_iff.2 fun k : Fin (n + 1) => by
          have hint0 : ∫ y in (E k.val)ᶜ, ‖(e k.val : Y → ℂ) y‖ ^ 2 ∂ν = 0 := by
            rw [← setIntegral_condExp A.le (Lp.memLp (e k.val)).norm.integrable_sq (hEm k.val).compl]
            refine (setIntegral_congr_ae (A.le _ (hEm k.val).compl) ((he_nsq k.val).mono fun y hy hyc => ?_)).trans
              (integral_zero Y ℝ)
            rw [hy]; exact Set.indicator_of_notMem hyc _
          have hae0 : ∀ᵐ y ∂(ν.restrict (E k.val)ᶜ), ‖(e k.val : Y → ℂ) y‖ ^ 2 = 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
              (Lp.memLp (e k.val)).norm.integrable_sq.integrableOn).mp hint0
          rw [ae_restrict_iff' (A.le _ (hEm k.val).compl)] at hae0
          exact hae0.mono fun y hy hnot => norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hnot))]
        with y hsum hto hce hf_y hg_y hlt hoff
      rw [hsum, hg_y]
      have hterm : ∀ r : Fin D, ((hproj_mem (gseq n).1 r).1.toLp _ : Y → ℂ) y =
          ∑ k : Fin (n + 1), c k y * (F r k.val).indicator (fun z => (e k.val : Y → ℂ) z) y := fun r => by
        rw [hto r, hce r, hf_y r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hyF : y ∈ F r k.val
        · simp [hyF, hf_raw_on r k.val y hyF]
        · simp [hyF]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      by_cases hyE : y ∈ E k.val
      · let r₀ : Fin D := ⟨_, hlt k.val⟩
        have hyF₀ : y ∈ F r₀ k.val := ⟨hyE, rfl⟩
        rw [Finset.sum_eq_single r₀]
        · exact Set.indicator_of_mem hyF₀ _
        · intro r _ hne; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj_r k.val hne.symm) hyF₀) _
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · rw [hoff k hyE]
        exact Finset.sum_eq_zero fun r _ => Set.indicator_of_notMem (fun h => hyE h.1) _
    intro w hw
    have hcl_eq : IsClosed {x : M_cl | Pf x.1 = x.1} :=
      isClosed_eq (hPf_cont.comp continuous_subtype_val) continuous_subtype_val
    exact isClosed_property hgdense hcl_eq hPf_g ⟨w, hw⟩
  refine ⟨f, G, hf_mem_cl, hGm, hf_orth,
    fun r => (hf_coe r).mono fun y hy hnot => by rw [hy, hf_raw_off r y hnot], fun w hw => ?_⟩
  have h1 : (Pf w : Y → ℂ) =ᵐ[ν] (w : Y → ℂ) := by rw [hPf_eq w hw]
  filter_upwards [h1, c5a_coeFn_finset_sum Finset.univ (fun r => (hproj_mem w r).1.toLp _),
    ae_all_iff.2 fun r => (hproj_mem w r).1.coeFn_toLp] with y hP hsum hto
  rw [← hP, hsum]; exact Finset.sum_congr rfl fun r _ => hto r

private lemma c5a_gram_schmidt_frame {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A)
    (hA_invs : ∀ f : Y → ℂ, MemLp f 2 ν → (f ∘ S) =ᵐ[ν] f → AEStronglyMeasurable[A.ms] f ν)
    (H : Y × Y → ℂ) (hHm : Measurable H) (hHb : ∀ p, ‖H p‖ ≤ 2)
    (K_op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hK_coe : let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
              ∀ f : Lp ℂ 2 ν, (K_op f : Y → ℂ) =ᵐ[ν] fun y => ∫ y', H (y, y') * (f : Y → ℂ) y' ∂(κ' y))
    (hK_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M),
        c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb * K_op =
          K_op * c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb)
    (M_cl : Submodule ℂ (Lp ℂ 2 ν)) (hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)))
    (hM_ne : ∃ w : Lp ℂ 2 ν, w ∈ M_cl ∧ w ≠ 0)
    (hM_S : ∀ w ∈ M_cl, c5aKoopman ν S hS w ∈ M_cl)
    (hM_Ssymm : ∀ w ∈ M_cl, c5aKoopman ν S.symm (hS.symm S) w ∈ M_cl)
    (hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M)
      (w : Lp ℂ 2 ν), w ∈ M_cl → c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl)
    (hM_orth : ∀ w ∈ M_cl, ν[(w : Y → ℂ) | A.ms] =ᵐ[ν] 0)
    (δ : ℝ) (hδ : 0 < δ) (hM_lb : ∀ w ∈ M_cl, δ * ‖w‖ ^ 2 ≤ ‖K_op w‖ ^ 2) :
    ∃ (D : ℕ) (e : Fin D → Y → ℂ) (R : ℝ), 1 ≤ R ∧
      (∀ r, Measurable (e r) ∧ ∀ y, ‖e r y‖ ≤ R) ∧
      c5aStable ν A S e ∧ c5aStable ν A S.symm e ∧
      (∀ r, ν[e r | A.ms] =ᵐ[ν] 0) ∧
      ∃ r₀ : Fin D, ¬ (e r₀ =ᵐ[ν] 0) := by
  classical
  obtain ⟨gseq, e, E, D, hgdense, he_mem, hEm, he_orth, hg_span, hcard_lt⟩ :=
    c5a_gs_seq_and_bound ν A H hHm hHb K_op hK_coe hK_mul M_cl hM_cl hM_mul δ hδ hM_lb
  obtain ⟨f, G, hf_mem_cl, hGm, hf_orth, hf_off, hf_proj⟩ :=
    c5a_gs_compress_and_proj ν A M_cl hM_cl hM_mul gseq hgdense e E D he_mem hEm he_orth hg_span hcard_lt
  have hf_nsq : ∀ r : Fin D, ν[fun y => ‖(f r : Y → ℂ) y‖ ^ 2 | A.ms] =ᵐ[ν] (G r).indicator (fun _ => (1 : ℝ)) :=
    fun r => c5a_condExp_nsq_of_ip ν A (f r) (hGm r) (by simpa using hf_orth r r)
  let u : Fin D → Fin D → Y → ℂ := fun r s =>
    ν[fun z => (c5aKoopman ν S hS (f r) : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]
  let v : Fin D → Fin D → Y → ℂ := fun r s =>
    ν[fun z => (c5aKoopman ν S.symm (hS.symm S) (f r) : Y → ℂ) z * conj ((f s : Y → ℂ) z) | A.ms]
  have hu_m : ∀ r s, Measurable[A.ms] (u r s) := fun _ _ => stronglyMeasurable_condExp.measurable
  have hv_m : ∀ r s, Measurable[A.ms] (v r s) := fun _ _ => stronglyMeasurable_condExp.measurable
  have hSf_exp : ∀ r : Fin D, (fun y => (f r : Y → ℂ) (S y)) =ᵐ[ν]
      fun y => ∑ s : Fin D, u r s y * (f s : Y → ℂ) y := fun r =>
    (c5aKoopman_coeFn ν S hS (f r)).symm.trans (hf_proj _ (hM_S (f r) (hf_mem_cl r)))
  have hSsymmf_exp : ∀ r : Fin D, (fun y => (f r : Y → ℂ) (S.symm y)) =ᵐ[ν]
      fun y => ∑ s : Fin D, v r s y * (f s : Y → ℂ) y := fun r =>
    (c5aKoopman_coeFn ν S.symm (hS.symm S) (f r)).symm.trans (hf_proj _ (hM_Ssymm (f r) (hf_mem_cl r)))
  have hSf_nsq : ∀ r : Fin D,
      ν[fun z => ‖(c5aKoopman ν S hS (f r) : Y → ℂ) z‖ ^ 2 | A.ms] =ᵐ[ν]
        (S ⁻¹' G r).indicator (fun _ => (1 : ℝ)) := fun r => by
    have h1 := condExp_congr_ae (m := A.ms) ((c5aKoopman_coeFn ν S hS (f r)).mono fun z hz =>
      congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)
    have h2 : ν[fun z => ‖(f r : Y → ℂ) (S z)‖ ^ 2 | A.ms] =ᵐ[ν]
        fun z => (ν[fun z' => ‖(f r : Y → ℂ) z'‖ ^ 2 | A.ms]) (S z) := by
      have hreal := c5a_condExp_comp_S ν S hS A hA (fun z => ((‖(f r : Y → ℂ) z‖ ^ 2 : ℝ) : ℂ))
        (Lp.memLp (f r)).norm.integrable_sq.ofReal
      have hL := (Complex.ofRealCLM.comp_condExp_comm (m := A.ms) (μ := ν)
        (hS.integrable_comp_of_integrable (Lp.memLp (f r)).norm.integrable_sq)).symm
      have hR := hS.quasiMeasurePreserving.ae_eq_comp
        (Complex.ofRealCLM.comp_condExp_comm (m := A.ms) (μ := ν) (Lp.memLp (f r)).norm.integrable_sq).symm
      filter_upwards [hreal, hL, hR] with z hre hL' hR'
      simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hre hL' hR'
      have heq : ((ν[(fun x => ‖(f r : Y → ℂ) x‖ ^ 2) ∘ S | A.ms] z : ℝ) : ℂ) =
          (((ν[fun z => ‖(f r : Y → ℂ) z‖ ^ 2 | A.ms] (S z) : ℝ) : ℂ)) := by
        rw [← hL']
        change (ν[(fun z => ((‖(f r : Y → ℂ) z‖ ^ 2 : ℝ) : ℂ)) ∘ S | A.ms] z) = _
        rw [hre]
        exact hR'
      exact_mod_cast heq
    filter_upwards [h1, h2, hS.quasiMeasurePreserving.ae_eq_comp (hf_nsq r)] with y hy1 hy2 hy3
    simp only [Function.comp_apply] at hy3
    rw [hy1, hy2, hy3]
    by_cases hy : S y ∈ G r <;> simp [hy]
  have hu_bdd : ∀ r s : Fin D, ∀ᵐ y ∂ν, ‖u r s y‖ ≤ 1 ∧ (S y ∉ G r → u r s y = 0) := fun r s => by
    filter_upwards [c5a_ip_sq_le ν A (c5aKoopman ν S hS (f r)) (f s), hSf_nsq r, hf_nsq s] with y h1 h2 h3
    rw [h2, h3] at h1
    refine ⟨?_, fun hnot => ?_⟩
    · have hle1 : ‖u r s y‖ ^ 2 ≤ 1 := by
        refine h1.trans ?_
        by_cases hA' : y ∈ S ⁻¹' G r <;> by_cases hB' : y ∈ G s <;> simp [hA', hB']
      nlinarith [norm_nonneg (u r s y)]
    · have hnot' : y ∉ S ⁻¹' G r := hnot
      simp only [Set.indicator_of_notMem hnot', zero_mul] at h1
      have h0 : ‖u r s y‖ = 0 := by nlinarith [norm_nonneg (u r s y)]
      exact norm_eq_zero.mp h0
  have hv_conj_u : ∀ r s : Fin D, (fun y => v s r (S y)) =ᵐ[ν] fun y => conj (u r s y) := fun r s => by
    have hcomp := c5a_condExp_comp_S ν S hS A hA
      (fun z => (c5aKoopman ν S.symm (hS.symm S) (f s) : Y → ℂ) z * conj ((f r : Y → ℂ) z))
      (c5a_integrable_mul_conj (Lp.memLp (c5aKoopman ν S.symm (hS.symm S) (f s))) (Lp.memLp (f r)))
    have hsimpl : ν[(fun z => (c5aKoopman ν S.symm (hS.symm S) (f s) : Y → ℂ) z * conj ((f r : Y → ℂ) z)) ∘ S | A.ms] =ᵐ[ν]
        ν[fun z => conj ((c5aKoopman ν S hS (f r) : Y → ℂ) z * conj ((f s : Y → ℂ) z)) | A.ms] := by
      refine condExp_congr_ae ?_
      filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp (c5aKoopman_coeFn ν S.symm (hS.symm S) (f s)),
        c5aKoopman_coeFn ν S hS (f r)] with z h1 h2
      simp only [Function.comp_apply] at h1 ⊢
      rw [h1, h2, S.symm_apply_apply]; simp [map_mul, mul_comm]
    have hconj_ce := (Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm (m := A.ms) (μ := ν)
      (c5a_integrable_mul_conj (Lp.memLp (c5aKoopman ν S hS (f r))) (Lp.memLp (f s)))).symm
    filter_upwards [hcomp, hsimpl, hconj_ce] with y h1 h2 h3
    simp only [Function.comp_apply] at h1 h3
    change v s r (S y) = conj (u r s y)
    dsimp only [v, u]
    rw [← h1, h2]
    exact h3
  have hf_back : ∀ s : Fin D, (f s : Y → ℂ) =ᵐ[ν]
      fun y => ∑ r : Fin D, conj (u r s y) * (f r : Y → ℂ) (S y) := fun s => by
    filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp (hSsymmf_exp s),
      ae_all_iff.2 fun r => hv_conj_u r s] with y h1 h2
    simp only [Function.comp_apply, S.symm_apply_apply] at h1
    rw [h1]; exact Finset.sum_congr rfl fun r _ => by rw [h2 r]
  have hunitary : ∀ s₁ s₂ : Fin D,
      (fun y => ∑ r : Fin D, u r s₁ y * conj (u r s₂ y)) =ᵐ[ν]
        if s₁ = s₂ then (G s₁).indicator (fun _ => (1 : ℂ)) else 0 := fun s₁ s₂ => by
    let u₁ : Fin D → Fin D → Y → ℂ := fun r s y => if ‖u r s y‖ ≤ 1 then u r s y else 0
    have hu₁_m : ∀ r s, Measurable[A.ms] (u₁ r s) := fun r s => by
      letI : MeasurableSpace Y := A.ms
      exact Measurable.ite (measurableSet_le (hu_m r s).norm measurable_const) (hu_m r s) measurable_const
    have hu₁_b : ∀ r s y, ‖u₁ r s y‖ ≤ 1 := fun r s y => by dsimp only [u₁]; split_ifs with h; exact h; simp
    have hu₁_ae : ∀ r s, u₁ r s =ᵐ[ν] u r s := fun r s =>
      (hu_bdd r s).mono fun y hy => by dsimp only [u₁]; rw [ite_eq_left_iff.mpr fun h => absurd hy.1 h]
    have hce_S : ∀ r₁ r₂ : Fin D,
        ν[fun z => (f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z)) | A.ms] =ᵐ[ν]
          if r₁ = r₂ then (S ⁻¹' G r₁).indicator (fun _ => (1 : ℂ)) else 0 := fun r₁ r₂ => by
      have h1 := c5a_condExp_comp_S ν S hS A hA (fun z => (f r₁ : Y → ℂ) z * conj ((f r₂ : Y → ℂ) z))
        (c5a_integrable_mul_conj (Lp.memLp (f r₁)) (Lp.memLp (f r₂)))
      filter_upwards [h1, hS.quasiMeasurePreserving.ae_eq_comp (hf_orth r₁ r₂)] with y hy1 hy2
      simp only [Function.comp_apply] at hy1 hy2
      change (ν[(fun z => (f r₁ : Y → ℂ) z * conj ((f r₂ : Y → ℂ) z)) ∘ S | A.ms]) y = _
      rw [hy1, hy2]
      by_cases hrr : r₁ = r₂
      · subst hrr; simp only [↓reduceIte]; by_cases hy : S y ∈ G r₁ <;> simp [hy]
      · simp [hrr]
    have hprod_ce : ν[fun z => (f s₁ : Y → ℂ) z * conj ((f s₂ : Y → ℂ) z) | A.ms] =ᵐ[ν]
        ν[∑ r₁ : Fin D, ∑ r₂ : Fin D, fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
          ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))) | A.ms] := by
      refine condExp_congr_ae ?_
      filter_upwards [hf_back s₁, hf_back s₂, ae_all_iff.2 fun r => hu₁_ae r s₁,
        ae_all_iff.2 fun r => hu₁_ae r s₂] with z h1 h2 hu1 hu2
      rw [h1, h2, map_sum, Finset.sum_mul]
      simp only [Finset.sum_apply, Finset.mul_sum, map_mul, starRingEnd_self_apply]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [hu1 r₁, hu2 r₂]; ring
    have hS_int : ∀ r₁ r₂ : Fin D, Integrable (fun z => (f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))) ν :=
      fun r₁ r₂ => hS.integrable_comp_of_integrable (c5a_integrable_mul_conj (Lp.memLp (f r₁)) (Lp.memLp (f r₂)))
    have hint_term : ∀ r₁ r₂ : Fin D, Integrable (fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
        ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z)))) ν := fun r₁ r₂ =>
      (hS_int r₁ r₂).norm.mono'
        ((((Complex.continuous_conj.measurable.comp (hu₁_m r₁ s₁)).mul (hu₁_m r₂ s₂)).mono A.le le_rfl).aestronglyMeasurable.mul
          (hS_int r₁ r₂).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          calc ‖u₁ r₁ s₁ z‖ * ‖u₁ r₂ s₂ z‖ * ‖(f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))‖
              ≤ 1 * 1 * ‖(f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hu₁_b r₁ s₁ z) (hu₁_b r₂ s₂ z) (norm_nonneg _) zero_le_one) (norm_nonneg _)
            _ = _ := by rw [one_mul, one_mul])
    have hsum_ce := condExp_finsetSum (μ := ν) (m := A.ms) (s := Finset.univ)
      (f := fun r₁ => ∑ r₂ : Fin D, fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
        ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))))
      (fun r₁ _ => (integrable_finsetSum Finset.univ fun r₂ _ => hint_term r₁ r₂).congr
        (Eventually.of_forall fun z => (Finset.sum_apply z Finset.univ
          (fun r₂ z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) * ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))))).symm))
    have hinner_ce : ∀ r₁ : Fin D,
        ν[∑ r₂ : Fin D, fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
          ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))) | A.ms] =ᵐ[ν]
        fun z => conj (u r₁ s₁ z) * u r₁ s₂ z := fun r₁ => by
      have h1 := condExp_finsetSum (μ := ν) (m := A.ms) (s := Finset.univ)
        (f := fun r₂ z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
          ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))))
        (fun r₂ _ => hint_term r₁ r₂)
      have h2 : ∀ r₂ : Fin D,
          ν[fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
            ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))) | A.ms] =ᵐ[ν]
          fun z => if r₁ = r₂ then conj (u r₁ s₁ z) * u r₁ s₂ z else 0 := fun r₂ => by
        have hsm_u : StronglyMeasurable[A.ms] (fun z => conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) :=
          ((Complex.continuous_conj.measurable.comp (hu₁_m r₁ s₁)).mul (hu₁_m r₂ s₂)).stronglyMeasurable
        have hm := c5a_condExp_mul_left ν A hsm_u (hint_term r₁ r₂) (hS_int r₁ r₂)
        filter_upwards [hm, hce_S r₁ r₂, hu₁_ae r₁ s₁, hu₁_ae r₂ s₂, hu_bdd r₁ s₁] with z hA' hB' hC' hD' hE'
        rw [hA', hB', hC', hD']
        by_cases hrr : r₁ = r₂
        · subst hrr; simp only [↓reduceIte]
          by_cases hzG : S z ∈ G r₁
          · simp [hzG]
          · simp [hzG, hE'.2 hzG]
        · simp [hrr]
      filter_upwards [h1, ae_all_iff.2 h2] with z hz1 hz2
      rw [hz1, Finset.sum_apply]
      calc ∑ r₂ : Fin D, (ν[fun z => (conj (u₁ r₁ s₁ z) * u₁ r₂ s₂ z) *
              ((f r₁ : Y → ℂ) (S z) * conj ((f r₂ : Y → ℂ) (S z))) | A.ms]) z
          = ∑ r₂ : Fin D, (if r₁ = r₂ then conj (u r₁ s₁ z) * u r₁ s₂ z else 0) :=
            Finset.sum_congr rfl fun r₂ _ => hz2 r₂
        _ = conj (u r₁ s₁ z) * u r₁ s₂ z := by simp
    filter_upwards [hf_orth s₁ s₂, hprod_ce, hsum_ce, ae_all_iff.2 hinner_ce] with y h1 h2 h3 h4
    have hconj : ∑ r : Fin D, conj (u r s₁ y) * u r s₂ y =
        (if s₁ = s₂ then (G s₁).indicator (fun _ => (1 : ℂ)) else 0) y := by
      rw [← h1, h2, h3, Finset.sum_apply]
      exact (Finset.sum_congr rfl fun r _ => h4 r).symm
    have := congrArg (starRingEnd ℂ) hconj
    simp only [map_sum, map_mul, starRingEnd_self_apply] at this
    rw [this]
    by_cases hs : s₁ = s₂
    · subst hs; simp only [↓reduceIte]; by_cases hyG : y ∈ G s₁ <;> simp [hyG]
    · simp [hs]
  -- Now show `Φ y := ∑ r, ‖(f r : Y → ℂ) y‖ ^ 2` is `S`-invariant
  let Φ : Y → ℝ := fun y => ∑ r : Fin D, ‖(f r : Y → ℂ) y‖ ^ 2
  have hΦ_inv : (Φ ∘ S) =ᵐ[ν] Φ := by
    filter_upwards [ae_all_iff.2 hSf_exp, ae_all_iff.2 fun s₁ => ae_all_iff.2 (hunitary s₁),
      ae_all_iff.2 hf_off] with y hSf hU hoff
    have hC : ((Φ (S y) : ℝ) : ℂ) = ((Φ y : ℝ) : ℂ) := by
      simp only [Φ, Complex.ofReal_sum]
      have hL : ∑ r : Fin D, ((‖(f r : Y → ℂ) (S y)‖ ^ 2 : ℝ) : ℂ) =
          ∑ r : Fin D, (∑ s₁ : Fin D, u r s₁ y * (f s₁ : Y → ℂ) y) *
            conj (∑ s₂ : Fin D, u r s₂ y * (f s₂ : Y → ℂ) y) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hSf r]
      rw [hL]
      simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ r : Fin D, ∑ s₁ : Fin D, ∑ s₂ : Fin D,
              u r s₁ y * (f s₁ : Y → ℂ) y * (conj (u r s₂ y) * conj ((f s₂ : Y → ℂ) y))
          = ∑ s₁ : Fin D, ∑ s₂ : Fin D, (∑ r : Fin D, u r s₁ y * conj (u r s₂ y)) *
              ((f s₁ : Y → ℂ) y * conj ((f s₂ : Y → ℂ) y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₂ _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ s₁ : Fin D, ∑ s₂ : Fin D,
              (if s₁ = s₂ then (G s₁).indicator (fun _ => (1 : ℂ)) y else 0) *
              ((f s₁ : Y → ℂ) y * conj ((f s₂ : Y → ℂ) y)) :=
            Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by
              rw [hU s₁ s₂]; by_cases hs : s₁ = s₂ <;> simp [hs]
        _ = ∑ s₁ : Fin D, (G s₁).indicator (fun _ => (1 : ℂ)) y *
              ((f s₁ : Y → ℂ) y * conj ((f s₁ : Y → ℂ) y)) := by
            refine Finset.sum_congr rfl fun s₁ _ => ?_; simp
        _ = ∑ s₁ : Fin D, ((‖(f s₁ : Y → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            by_cases hyG : y ∈ G s₁
            · simp [hyG]
            · simp [hyG, hoff s₁ hyG]
    exact_mod_cast hC
  have hΦ_A : AEStronglyMeasurable[A.ms] Φ ν := by
    have hΦ_asm : AEStronglyMeasurable Φ ν :=
      Finset.aestronglyMeasurable_fun_sum _ fun r _ => (Lp.aestronglyMeasurable (f r)).norm.pow 2
    have htrunc : ∀ m : ℕ, AEStronglyMeasurable[A.ms] (fun y => min (Φ y) (m : ℝ)) ν := fun m => by
      let φm : Y → ℂ := fun y => ((min (Φ y) (m : ℝ) : ℝ) : ℂ)
      have hmin_asm : AEStronglyMeasurable (fun y => min (Φ y) (m : ℝ)) ν :=
        continuous_min.comp_aestronglyMeasurable (hΦ_asm.prodMk aestronglyMeasurable_const)
      have hφm_mem : MemLp φm 2 ν :=
        (memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hmin_asm)
          (m : ℝ) (Eventually.of_forall fun y => by
            change ‖((min (Φ y) (m : ℝ) : ℝ) : ℂ)‖ ≤ (m : ℝ)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            · exact min_le_right _ _
            · exact le_min (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg m))).mono_exponent le_top
      have hφm_inv : (φm ∘ S) =ᵐ[ν] φm := hΦ_inv.mono fun y hy => by
        simp only [Function.comp_apply, φm] at hy ⊢; rw [hy]
      have hA_m := hA_invs φm hφm_mem hφm_inv
      exact (Complex.reCLM.continuous.comp_aestronglyMeasurable hA_m).congr (Eventually.of_forall fun y => by simp [φm])
    let gm : ℕ → Y → ℝ := fun m => (htrunc m).mk _
    have hgm_sm : ∀ m : ℕ, StronglyMeasurable[A.ms] (gm m) := fun m => (htrunc m).stronglyMeasurable_mk
    have hgm_ae : ∀ m : ℕ, (fun y => min (Φ y) (m : ℝ)) =ᵐ[ν] gm m := fun m => (htrunc m).ae_eq_mk
    letI : MeasurableSpace Y := A.ms
    let Sconv : Set Y := {y | ∃ L : ℝ, Tendsto (fun m => gm m y) atTop (𝓝 L)}
    have hSconv_m : MeasurableSet Sconv :=
      StronglyMeasurable.measurableSet_exists_tendsto hgm_sm
    have hlim_m : Measurable (Sconv.indicator fun y => limUnder atTop fun m => gm m y) := by
      refine measurable_of_tendsto_metrizable (fun m => (hgm_sm m).measurable.indicator hSconv_m)
        (tendsto_pi_nhds.mpr fun y => ?_)
      by_cases hy : y ∈ Sconv
      · obtain ⟨L, hL⟩ := hy; have hmem : y ∈ Sconv := ⟨L, hL⟩
        rw [Set.indicator_of_mem hmem, hL.limUnder_eq]
        exact hL.congr fun m => (Set.indicator_of_mem hmem _).symm
      · rw [Set.indicator_of_notMem hy]
        exact tendsto_const_nhds.congr fun m => (Set.indicator_of_notMem hy _).symm
    refine ⟨Sconv.indicator fun y => limUnder atTop fun m => gm m y, hlim_m.stronglyMeasurable, ?_⟩
    filter_upwards [ae_all_iff.2 hgm_ae] with y hy
    have hlim : Tendsto (fun m => gm m y) atTop (𝓝 (Φ y)) := by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (Φ y)
      filter_upwards [eventually_ge_atTop M] with m hm
      rw [← hy m]; exact (min_eq_left (hM.trans (by exact_mod_cast hm))).symm
    have hmem : y ∈ Sconv := ⟨Φ y, hlim⟩
    rw [Set.indicator_of_mem hmem, hlim.limUnder_eq]
  have hΦ_int : Integrable Φ ν := integrable_finsetSum _ fun r _ => (Lp.memLp (f r)).norm.integrable_sq
  have hΦ_le_D : ∀ᵐ y ∂ν, Φ y ≤ (D : ℝ) := by
    have h1 : ν[Φ | A.ms] =ᵐ[ν] Φ := condExp_of_aestronglyMeasurable' A.le hΦ_A hΦ_int
    have h2 : ν[Φ | A.ms] =ᵐ[ν] fun y => ∑ r : Fin D, (G r).indicator (fun _ => (1 : ℝ)) y := by
      have hsum := condExp_finsetSum (μ := ν) (m := A.ms) (s := Finset.univ)
        (f := fun (r : Fin D) y => ‖(f r : Y → ℂ) y‖ ^ 2) (fun r _ => (Lp.memLp (f r)).norm.integrable_sq)
      have hΦ_eq : Φ = ∑ r : Fin D, fun y => ‖(f r : Y → ℂ) y‖ ^ 2 := by funext y; simp [Φ]
      rw [hΦ_eq]
      filter_upwards [hsum, ae_all_iff.2 hf_nsq] with y hy1 hy2
      rw [hy1, Finset.sum_apply]; exact Finset.sum_congr rfl fun r _ => hy2 r
    filter_upwards [h1, h2] with y hy1 hy2
    rw [← hy1, hy2]
    calc ∑ r : Fin D, (G r).indicator (fun _ => (1 : ℝ)) y
        ≤ ∑ _r : Fin D, (1 : ℝ) := Finset.sum_le_sum fun r _ => by by_cases hy : y ∈ G r <;> simp [hy]
      _ = (D : ℝ) := by simp
  -- Step 6: Bounded measurable representatives `e_fin : Fin D → Y → ℂ`
  let R : ℝ := max 1 (Real.sqrt (D : ℝ))
  have hR : 1 ≤ R := le_max_left _ _
  let fm : Fin D → Y → ℂ := fun r => (Lp.aestronglyMeasurable (f r)).mk (f r)
  let e_fin : Fin D → Y → ℂ := fun r y => if ‖fm r y‖ ≤ R then fm r y else 0
  have he_fin_m : ∀ r, Measurable (e_fin r) := fun r =>
    Measurable.ite (measurableSet_le (Lp.aestronglyMeasurable (f r)).measurable_mk.norm measurable_const)
      (Lp.aestronglyMeasurable (f r)).measurable_mk measurable_const
  have he_fin_b : ∀ r y, ‖e_fin r y‖ ≤ R := fun r y => by
    dsimp only [e_fin]; split_ifs with h; exact h; simp [le_trans zero_le_one hR]
  have he_fin_ae : ∀ r, e_fin r =ᵐ[ν] (f r : Y → ℂ) := fun r => by
    filter_upwards [(Lp.aestronglyMeasurable (f r)).ae_eq_mk, hΦ_le_D] with y hy hleD
    have hnorm : ‖(f r : Y → ℂ) y‖ ≤ R := by
      have hsq : ‖(f r : Y → ℂ) y‖ ^ 2 ≤ (D : ℝ) :=
        (Finset.single_le_sum (f := fun s : Fin D => ‖(f s : Y → ℂ) y‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hleD
      exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
    dsimp only [e_fin, fm]
    split_ifs with h
    · exact hy.symm
    · exact absurd (by rw [← hy]; exact hnorm) h
  refine ⟨D, e_fin, R, hR, fun r => ⟨he_fin_m r, he_fin_b r⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨u, hu_m, fun r => ?_⟩
    filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp (he_fin_ae r), hSf_exp r,
      ae_all_iff.2 he_fin_ae] with y h1 h2 h3
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1, h2]; exact Finset.sum_congr rfl fun s _ => by rw [h3 s]
  · refine ⟨v, hv_m, fun r => ?_⟩
    filter_upwards [(hS.symm S).quasiMeasurePreserving.ae_eq_comp (he_fin_ae r), hSsymmf_exp r,
      ae_all_iff.2 he_fin_ae] with y h1 h2 h3
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1, h2]; exact Finset.sum_congr rfl fun s _ => by rw [h3 s]
  · intro r
    exact (condExp_congr_ae (he_fin_ae r)).trans (hM_orth (f r) (hf_mem_cl r))
  · obtain ⟨w, hw_mem, hw_ne0⟩ := hM_ne
    by_contra hall
    push Not at hall
    apply hw_ne0
    ext1
    filter_upwards [hf_proj w hw_mem, ae_all_iff.2 he_fin_ae, ae_all_iff.2 hall,
      Lp.coeFn_zero ℂ 2 ν] with y h1 h3 h4 h5
    rw [h1, h5]
    exact Finset.sum_eq_zero fun r _ => by rw [← h3 r, h4 r, Pi.zero_apply, mul_zero]

private def c5aGoodBdd {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (S : Y ≃ᵐ Y) (A B : SubSigma Y) (f : Y → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Y → ℂ),
    (∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ MemLp (e r) ⊤ ν) ∧
      c5aStable ν A S e ∧ c5aStable ν A S.symm e ∧ f ∈ c5aSpan ν A B e

private lemma c5aGoodBdd_to_good {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f : Y → ℂ}
    (hf : c5aGoodBdd ν S A B f) : c5aGood ν S A B f := by
  obtain ⟨ι, _, e, he, h1, h2, hsp⟩ := hf
  exact ⟨ι, inferInstance, e, fun r => ⟨(he r).1, (he r).2.mono_exponent le_top⟩, h1, h2, hsp⟩

private lemma c5aGoodBdd_one {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (A B : SubSigma Y) :
    c5aGoodBdd ν S A B (fun _ => (1 : ℂ)) := by
  refine ⟨Unit, inferInstance, fun _ _ => (1 : ℂ),
    fun _ => ⟨aestronglyMeasurable_const, memLp_const 1⟩,
    ⟨fun _ _ _ => 1, fun _ _ => measurable_const, fun _ => Eventually.of_forall fun _ => by simp⟩,
    ⟨fun _ _ _ => 1, fun _ _ => measurable_const, fun _ => Eventually.of_forall fun _ => by simp⟩,
    aestronglyMeasurable_const, memLp_const 1, fun _ _ => 1, fun _ => measurable_const,
    Eventually.of_forall fun _ => by simp⟩

private lemma c5aGoodBdd_add {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f g : Y → ℂ}
    (hf : c5aGoodBdd ν S A B f) (hg : c5aGoodBdd ν S A B g) :
    c5aGoodBdd ν S A B (fun y => f y + g y) := by
  obtain ⟨ι, _, e, he, h1, h2, hf1, hf2, c, hc, hfc⟩ := hf
  obtain ⟨κ, _, e', he', h1', h2', hg1, hg2, d, hd, hgd⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim e e',
    fun x => Sum.casesOn x he he', c5aStable_sum h1 h1', c5aStable_sum h2 h2',
    hf1.add hg1, hf2.add hg2, Sum.elim c d, fun x => Sum.casesOn x hc hd, ?_⟩
  filter_upwards [hfc, hgd] with y hy1 hy2
  simp [hy1, hy2]

private lemma c5aGoodBdd_smul {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} (a : ℂ) {f : Y → ℂ}
    (hf : c5aGoodBdd ν S A B f) :
    c5aGoodBdd ν S A B (fun y => a * f y) := by
  obtain ⟨ι, _, e, he, h1, h2, hf1, hf2, c, hc, hfc⟩ := hf
  refine ⟨ι, inferInstance, e, he, h1, h2, hf1.const_mul a, hf2.const_mul a,
    fun r y => a * c r y, fun r => measurable_const.mul (hc r), ?_⟩
  filter_upwards [hfc] with y hy
  simp only [hy, Finset.mul_sum, mul_assoc]

private lemma c5aGoodBdd_mul {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f g : Y → ℂ}
    (hf : c5aGoodBdd ν S A B f) (hg : c5aGoodBdd ν S A B g)
    (hf_top : MemLp f ⊤ ν) (hg_top : MemLp g ⊤ ν) :
    c5aGoodBdd ν S A B (fun y => f y * g y) := by
  obtain ⟨ι, _, e, he, ⟨a₁, ha₁m, ha₁⟩, ⟨a₂, ha₂m, ha₂⟩, hf1, _, c, hc, hfc⟩ := hf
  obtain ⟨κ, _, e', he', ⟨b₁, hb₁m, hb₁⟩, ⟨b₂, hb₂m, hb₂⟩, hg1, _, d, hd, hgd⟩ := hg
  refine ⟨ι × κ, inferInstance, fun p y => e p.1 y * e' p.2 y,
    fun p => ⟨(he p.1).1.mul (he' p.2).1, (he p.1).2.fun_mul (he' p.2).2⟩, ?_, ?_,
    hf1.mul hg1, (hf_top.fun_mul hg_top).mono_exponent le_top,
    fun p y => c p.1 y * d p.2 y, fun p => (hc p.1).mul (hd p.2), ?_⟩
  · refine ⟨fun p q y => a₁ p.1 q.1 y * b₁ p.2 q.2 y, fun p q => (ha₁m p.1 q.1).mul (hb₁m p.2 q.2), fun p => ?_⟩
    filter_upwards [ha₁ p.1, hb₁ p.2] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 hy2 ⊢
    rw [hy1, hy2, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  · refine ⟨fun p q y => a₂ p.1 q.1 y * b₂ p.2 q.2 y, fun p q => (ha₂m p.1 q.1).mul (hb₂m p.2 q.2), fun p => ?_⟩
    filter_upwards [ha₂ p.1, hb₂ p.2] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 hy2 ⊢
    rw [hy1, hy2, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  · filter_upwards [hfc, hgd] with y hy1 hy2
    rw [hy1, hy2, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring

private lemma c5aGoodBdd_conj {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f : Y → ℂ}
    (hf : c5aGoodBdd ν S A B f) :
    c5aGoodBdd ν S A B (fun y => conj (f y)) := by
  obtain ⟨ι, _, e, he, ⟨a₁, ha₁m, ha₁⟩, ⟨a₂, ha₂m, ha₂⟩, hf1, hf2, c, hc, hfc⟩ := hf
  refine ⟨ι, inferInstance, fun r y => conj (e r y),
    fun r => ⟨Complex.continuous_conj.comp_aestronglyMeasurable (he r).1, c5a_memLp_conj (he r).2⟩,
    ⟨fun r s y => conj (a₁ r s y), fun r s => Complex.continuous_conj.measurable.comp (ha₁m r s), fun r => ?_⟩,
    ⟨fun r s y => conj (a₂ r s y), fun r s => Complex.continuous_conj.measurable.comp (ha₂m r s), fun r => ?_⟩,
    Complex.continuous_conj.comp_aestronglyMeasurable hf1, c5a_memLp_conj hf2,
    fun r y => conj (c r y), fun r => Complex.continuous_conj.measurable.comp (hc r), ?_⟩
  · filter_upwards [ha₁ r] with y hy
    simp only [Function.comp_apply] at hy ⊢; rw [hy, map_sum]
    exact Finset.sum_congr rfl fun s _ => map_mul _ _ _
  · filter_upwards [ha₂ r] with y hy
    simp only [Function.comp_apply] at hy ⊢; rw [hy, map_sum]
    exact Finset.sum_congr rfl fun s _ => map_mul _ _ _
  · filter_upwards [hfc] with y hy
    rw [hy, map_sum]; exact Finset.sum_congr rfl fun s _ => map_mul _ _ _

private lemma c5a_compact_from_frame {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) (hAcg : c5aIsCG A)
    (D : ℕ) (e : Fin D → Y → ℂ) (R : ℝ) (hR : 1 ≤ R)
    (he_mb : ∀ r, Measurable (e r) ∧ ∀ y, ‖e r y‖ ≤ R)
    (he_S : c5aStable ν A S e) (he_Ssymm : c5aStable ν A S.symm e) :
    ∃ B : SubSigma Y, IsCompactExtension ν S A B ∧ c5aIsCG B ∧ ∀ r : Fin D, Measurable[B.ms] (e r) := by
  classical
  let B : SubSigma Y :=
    A.sup (SubSigma.iSup fun p : ℤ × Fin D =>
      ⟨MeasurableSpace.comap (fun y => e p.2 (intIter S p.1 y)) inferInstance,
        ((he_mb p.2).1.comp (measurable_intIter S p.1)).comap_le⟩)
  have hAB : A.ms ≤ B.ms := le_sup_left
  have hB_inv : IsInvFactor S B := by
    change MeasurableSpace.comap S (A.ms ⊔ ⨆ p : ℤ × Fin D, _) = A.ms ⊔ ⨆ p : ℤ × Fin D, _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, hA]
    congr 1
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun p => ?_)
    · rw [MeasurableSpace.comap_comp]
      have hcomp : (fun y => e p.2 (intIter S p.1 y)) ∘ S = fun y => e p.2 (intIter S (p.1 + 1) y) := by
        funext y; simp only [Function.comp_apply]; rw [intIter_add, intIter_one]
      rw [hcomp]
      exact le_iSup (fun q : ℤ × Fin D => MeasurableSpace.comap (fun y => e q.2 (intIter S q.1 y)) inferInstance) (p.1 + 1, p.2)
    · refine le_iSup_of_le (p.1 - 1, p.2) ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : (fun y => e p.2 (intIter S (p.1 - 1) y)) ∘ S = fun y => e p.2 (intIter S p.1 y) := by
        funext y; simp only [Function.comp_apply]; rw [← intIter_one S, ← intIter_add, sub_add_cancel]
      rw [hcomp]
  have hB_cg : c5aIsCG B := by
    refine c5aIsCG_sup hAcg ?_
    letI : Countable (ℤ × Fin D) := inferInstance
    obtain ⟨f_surj, hf_surj⟩ : ∃ f : ℕ → Option (ℤ × Fin D), Function.Surjective f :=
      exists_surjective_nat (Option (ℤ × Fin D))
    let F_nat : ℕ → SubSigma Y := fun n => match f_surj n with
      | none => SubSigma.bot Y
      | some p => ⟨MeasurableSpace.comap (fun y => e p.2 (intIter S p.1 y)) inferInstance,
          ((he_mb p.2).1.comp (measurable_intIter S p.1)).comap_le⟩
    have hcg_nat : c5aIsCG (SubSigma.iSup F_nat) := c5aIsCG_iSup fun n => by
      dsimp only [F_nat]; cases f_surj n with
      | none => exact c5aIsCG_bot Y
      | some p => exact c5aIsCG_comap_complex _ ((he_mb p.2).1.comp (measurable_intIter S p.1))
    obtain ⟨G, hGm, hG⟩ := hcg_nat
    refine ⟨G, hGm, ?_⟩
    rw [← hG]
    change (⨆ p : ℤ × Fin D, _) = (⨆ n : ℕ, (F_nat n).ms)
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun n => ?_)
    · obtain ⟨n, hn⟩ := hf_surj (some p)
      refine le_iSup_of_le n ?_; dsimp only [F_nat]; rw [hn]
    · dsimp only [F_nat]; cases f_surj n with
      | none => exact bot_le
      | some p => exact le_iSup (fun q : ℤ × Fin D => MeasurableSpace.comap (fun y => e q.2 (intIter S q.1 y)) inferInstance) p
  have he_B : ∀ (n : ℤ) (r : Fin D), Measurable[B.ms] (fun y => e r (intIter S n y)) := fun n r =>
    (comap_measurable _).mono ((le_iSup (fun q : ℤ × Fin D =>
      MeasurableSpace.comap (fun y => e q.2 (intIter S q.1 y)) inferInstance) (n, r)).trans le_sup_right) le_rfl
  have he0_B : ∀ r : Fin D, Measurable[B.ms] (e r) := fun r => by
    simpa [intIter_zero] using he_B 0 r
  -- Every `e r ∘ S^n` is in `c5aGoodBdd ν S A B`
  have he_top : ∀ r : Fin D, MemLp (e r) ⊤ ν := fun r =>
    memLp_top_of_bound (he_mb r).1.aestronglyMeasurable R (Eventually.of_forall (he_mb r).2)
  have he_span_iter : ∀ (n : ℤ) (r : Fin D), (fun y => e r (intIter S n y)) ∈ c5aSpan ν A B e := fun n r => by
    have h0 : e r ∈ c5aSpan ν A B e :=
      ⟨(he0_B r).stronglyMeasurable.aestronglyMeasurable, (he_top r).mono_exponent le_top,
        fun s _ => if s = r then 1 else 0, fun _ => measurable_const, Eventually.of_forall fun y => by simp⟩
    induction n using Int.induction_on with
    | zero => simpa [intIter_zero] using h0
    | succ k ih =>
      have h1 := c5aSpan_comp hS (c5a_inv_meas hA) (c5a_inv_meas hB_inv) he_S ih
      have heq : ((fun y => e r (intIter S k y)) ∘ S) = fun y => e r (intIter S (k + 1) y) := by
        funext y; simp only [Function.comp_apply]; rw [intIter_add, intIter_one]
      rwa [heq] at h1
    | pred k ih =>
      have h1 := c5aSpan_comp (hS.symm S) (c5a_inv_meas_symm hA) (c5a_inv_meas_symm hB_inv) he_Ssymm ih
      have heq : ((fun y => e r (intIter S (-k) y)) ∘ S.symm) = fun y => e r (intIter S (-k - 1) y) := by
        funext y; simp only [Function.comp_apply]; rw [sub_eq_add_neg, intIter_add]
        have hm1 : intIter S (-1) y = S.symm y := by
          change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
        rw [hm1]
      rwa [heq] at h1
  have he_goodBdd : ∀ (n : ℤ) (r : Fin D), c5aGoodBdd ν S A B (fun y => e r (intIter S n y)) := fun n r =>
    ⟨Fin D, inferInstance, e, fun s => ⟨(he0_B s).stronglyMeasurable.aestronglyMeasurable, he_top s⟩,
      he_S, he_Ssymm, he_span_iter n r⟩
  -- Define `L^2`-closure `Cl` of `c5aGood ν S A B` in `Lp ℂ 2 ν`
  let GoodSet : Set (Lp ℂ 2 ν) := {x | c5aGood ν S A B (x : Y → ℂ)}
  have hGood_add : ∀ {x y : Lp ℂ 2 ν}, x ∈ GoodSet → y ∈ GoodSet → x + y ∈ GoodSet := fun hx hy =>
    (hx.add hy).congr (Lp.coeFn_add _ _).symm
  have hGood_cl_add : ∀ {x y : Lp ℂ 2 ν}, x ∈ closure GoodSet → y ∈ closure GoodSet → x + y ∈ closure GoodSet := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢; intro ε hε
    obtain ⟨x', hx', hdx⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨y', hy', hdy⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨x' + y', hGood_add hx' hy', ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have e1 : x + y - (x' + y') = (x - x') + (y - y') := by abel
    rw [e1]; linarith [norm_add_le (x - x') (y - y')]
  have hGood_cl_smul : ∀ (a : ℂ) {x : Lp ℂ 2 ν}, x ∈ closure GoodSet → a • x ∈ closure GoodSet := by
    intro a x hx
    have hsm : ∀ y ∈ GoodSet, a • y ∈ GoodSet := fun y ⟨ι, _, e', he', h1, h2, hy1, hy2, c, hc, hyc⟩ =>
      ⟨ι, inferInstance, e', he', h1, h2, (hy1.const_mul a).congr (Lp.coeFn_smul a y).symm,
        (hy2.const_mul a).ae_eq (Lp.coeFn_smul a y).symm, fun r z => a * c r z, fun r => measurable_const.mul (hc r),
        (Lp.coeFn_smul a y).trans (hyc.mono fun z hz => by simp [hz, Finset.mul_sum, mul_assoc])⟩
    have himg : (fun y : Lp ℂ 2 ν => a • y) '' GoodSet ⊆ GoodSet := by
      rintro _ ⟨y, hy, rfl⟩; exact hsm y hy
    exact (closure_mono himg) (image_closure_subset_closure_image (continuous_const_smul a) ⟨x, hx, rfl⟩)
  -- Stone--Weierstrass on `K_N := Fin N → Metric.closedBall (0 : ℂ) R`
  have hSW : ∀ (N : ℕ) (p : Fin N → ℤ × Fin D) (EA : Set Y) (hEA : MeasurableSet[A.ms] EA)
      (Ψ : C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ)),
      let Φ : Y → Fin N → Metric.closedBall (0 : ℂ) R :=
        fun y k => ⟨e (p k).2 (intIter S (p k).1 y), by simpa using (he_mb (p k).2).2 _⟩
      ∃ hm : MemLp (EA.indicator (fun y => Ψ (Φ y))) 2 ν, hm.toLp _ ∈ closure GoodSet := by
    intro N p EA hEA Ψ Φ
    have hΦ_m : Measurable Φ := measurable_pi_iff.mpr fun k =>
      ((he_mb (p k).2).1.comp (measurable_intIter S (p k).1)).subtype_mk
    have hΨΦ_mem : ∀ (F : C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ)),
        MemLp (fun y => F (Φ y)) ⊤ ν := fun F =>
      memLp_top_of_bound (F.continuous.measurable.comp hΦ_m).aestronglyMeasurable ‖F‖
        (Eventually.of_forall fun y => F.norm_coe_le_norm (Φ y))
    have hEA_mem : MemLp (EA.indicator (fun y => Ψ (Φ y))) 2 ν :=
      ((hΨΦ_mem Ψ).mono_exponent le_top).indicator (A.le EA hEA).nullMeasurableSet
    refine ⟨hEA_mem, ?_⟩
    let alg : StarSubalgebra ℂ C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ) :=
      { carrier := {F | c5aGoodBdd ν S A B (fun y => F (Φ y))}
        mul_mem' := fun {F₁ F₂} h1 h2 => c5aGoodBdd_mul h1 h2 (hΨΦ_mem F₁) (hΨΦ_mem F₂)
        add_mem' := fun {F₁ F₂} h1 h2 => c5aGoodBdd_add h1 h2
        algebraMap_mem' := fun a => by
          change c5aGoodBdd ν S A B (fun _ => a)
          have h1 := c5aGoodBdd_smul a (c5aGoodBdd_one ν S A B)
          simpa only [mul_one] using h1
        star_mem' := fun {F} hF => c5aGoodBdd_conj hF }
    have hsep : alg.SeparatesPoints := by
      intro z₁ z₂ hne
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      let pr : C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ) :=
        ⟨fun z => (z k : ℂ), continuous_subtype_val.comp (continuous_apply k)⟩
      have hpr_mem : pr ∈ alg := he_goodBdd (p k).1 (p k).2
      exact ⟨pr, ⟨pr, hpr_mem, rfl⟩, Subtype.coe_ne_coe.mpr hk⟩
    have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints alg hsep
    have hmem_cl : Ψ ∈ closure (alg : Set C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ)) := by
      change Ψ ∈ alg.topologicalClosure; rw [htop]; exact StarSubalgebra.mem_top
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨F, hF, hd⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 2) (half_pos hε)
    have hF_mem : MemLp (EA.indicator (fun y => F (Φ y))) 2 ν :=
      ((hΨΦ_mem F).mono_exponent le_top).indicator (A.le EA hEA).nullMeasurableSet
    refine ⟨hF_mem.toLp _, ?_, ?_⟩
    · exact ((c5aGoodBdd_to_good hF).indicator hAB hEA).congr hF_mem.coeFn_toLp.symm
    · rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hle : eLpNorm (EA.indicator (fun y => Ψ (Φ y)) - EA.indicator (fun y => F (Φ y))) 2 ν ≤
          ENNReal.ofReal (ε / 2) := by
        have hsub_le : ∀ y, ‖(EA.indicator (fun y => Ψ (Φ y)) - EA.indicator (fun y => F (Φ y))) y‖ ≤ ε / 2 := fun y => by
          simp only [Pi.sub_apply]
          by_cases hy : y ∈ EA
          · simp only [Set.indicator_of_mem hy, ← dist_eq_norm]
            exact (ContinuousMap.dist_apply_le_dist (Φ y)).trans hd.le
          · simp [hy, (half_pos hε).le]
        exact (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
          (by rw [eLpNorm_exponent_top (hEA_mem.sub hF_mem).aestronglyMeasurable]
              exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hsub_le))
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle).trans_lt (half_lt_self hε)
  -- Pi-system `P_B` generating `B.ms`
  let P_B : Set (Set Y) :=
    {V | ∃ (EA : Set Y) (_ : MeasurableSet[A.ms] EA) (N : ℕ) (p : Fin N → ℤ × Fin D)
      (U : Fin N → Set ℂ), (∀ k, IsOpen (U k)) ∧
      V = EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k)}
  have hPB_univ : Set.univ ∈ P_B :=
    ⟨Set.univ, MeasurableSet.univ, 0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  have hPB_pi : IsPiSystem P_B := by
    rintro _ ⟨EA₁, hEA₁, N₁, p₁, U₁, hU₁, rfl⟩ _ ⟨EA₂, hEA₂, N₂, p₂, U₂, hU₂, rfl⟩ _
    refine ⟨EA₁ ∩ EA₂, hEA₁.inter hEA₂, N₁ + N₂, Fin.append p₁ p₂, Fin.append U₁ U₂,
      fun k => Fin.addCases (fun i => by simpa using hU₁ i) (fun j => by simpa using hU₂ j) k, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h3⟩, fun k => Fin.addCases (fun i => by simpa using h2 i) (fun j => by simpa using h4 j) k⟩
    · rintro ⟨⟨h1, h3⟩, h24⟩
      exact ⟨⟨h1, fun i => by simpa using h24 (Fin.castAdd N₂ i)⟩,
        ⟨h3, fun j => by simpa using h24 (Fin.natAdd N₁ j)⟩⟩
  have hPB_meas : ∀ V ∈ P_B, MeasurableSet[B.ms] V := by
    rintro _ ⟨EA, hEA, N, p, U, hU, rfl⟩
    exact (hAB EA hEA).inter (MeasurableSet.iInter fun k => he_B (p k).1 (p k).2 (hU k).measurableSet)
  have hPB_gen : B.ms = MeasurableSpace.generateFrom P_B := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hPB_meas)
    refine sup_le (fun s hs => MeasurableSpace.measurableSet_generateFrom
      ⟨s, hs, 0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩) (iSup_le fun q => ?_)
    have hborel : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom {U : Set ℂ | IsOpen U} :=
      BorelSpace.measurable_eq
    change MeasurableSpace.comap (fun y => e q.2 (intIter S q.1 y)) inferInstance ≤ _
    rw [hborel, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, MeasurableSet.univ, 1, fun _ => q, fun _ => U, fun _ => hU, by ext y; simp⟩
  have hPB_cl : ∀ (V : Set Y) (hV : V ∈ P_B),
      (memLp_indicator_const 2 (B.le V (hPB_meas V hV)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν V))).toLp _ ∈
        closure GoodSet := by
    rintro V hV
    obtain ⟨EA, hEA, N, p, U, hU, rfl⟩ := hV
    let Φ : Y → Fin N → Metric.closedBall (0 : ℂ) R :=
      fun y k => ⟨e (p k).2 (intIter S (p k).1 y), by simpa using (he_mb (p k).2).2 _⟩
    let ψk : ℕ → Fin N → C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ) := fun m k =>
      if hne : (U k)ᶜ.Nonempty then
        ⟨fun z => ((min 1 (((m + 1 : ℕ) : ℝ) * Metric.infDist (z k : ℂ) (U k)ᶜ) : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.mul
            ((Metric.continuous_infDist_pt (U k)ᶜ).comp (continuous_subtype_val.comp (continuous_apply k)))))⟩
      else (1 : C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ))
    let ψ : ℕ → C(Fin N → Metric.closedBall (0 : ℂ) R, ℂ) := fun m => ∏ k : Fin N, ψk m k
    have hψ_bdd : ∀ m z, ‖ψ m z‖ ≤ 1 := fun m z => by
      dsimp only [ψ]; rw [ContinuousMap.prod_apply, norm_prod]
      have hfac : ∀ k : Fin N, ‖ψk m k z‖ ≤ 1 := fun k => by
        dsimp only [ψk]
        split_ifs with hne
        · change ‖((min 1 (((m + 1 : ℕ) : ℝ) * Metric.infDist (z k : ℂ) (U k)ᶜ) : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          · exact min_le_left _ _
          · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
        · simp
      have hprod_le : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ), (∀ k ∈ s, 0 ≤ g k ∧ g k ≤ 1) → ∏ k ∈ s, g k ≤ 1 := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (hg a (Finset.mem_insert_self _ _)).2 (Finset.prod_nonneg fun k hk => (hg k (Finset.mem_insert_of_mem hk)).1)
            (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))
      exact hprod_le Finset.univ (fun k => ‖ψk m k z‖) fun k _ => ⟨norm_nonneg _, hfac k⟩
    have hψ_lim : ∀ y, Tendsto (fun m => EA.indicator (fun y => ψ m (Φ y)) y) atTop
        (𝓝 ((EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k)).indicator (fun _ => (1 : ℂ)) y)) := by
      intro y
      by_cases hyA : y ∈ EA
      · simp_rw [Set.indicator_of_mem hyA]
        have hfactor : ∀ k : Fin N, Tendsto (fun m : ℕ =>
            (if hne : (U k)ᶜ.Nonempty then
              ((min 1 (((m + 1 : ℕ) : ℝ) * Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ) : ℝ) : ℂ)
            else 1)) atTop (𝓝 (if e (p k).2 (intIter S (p k).1 y) ∈ U k then (1 : ℂ) else 0)) := fun k => by
          by_cases hne : (U k)ᶜ.Nonempty
          · simp only [hne, ↓reduceDIte]
            by_cases hyU : e (p k).2 (intIter S (p k).1 y) ∈ U k
            · rw [ite_eq_left_iff.mpr fun h => absurd hyU h]
              have hpos : 0 < Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ :=
                ((hU k).isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hyU)
              refine tendsto_const_nhds.congr' ?_
              obtain ⟨M, hM⟩ := exists_nat_ge (Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ)⁻¹
              filter_upwards [eventually_ge_atTop M] with m hm
              have hge1 : 1 ≤ ((m + 1 : ℕ) : ℝ) * Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ := by
                have hm1 : (Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ) :=
                  hM.trans (by exact_mod_cast Nat.le_succ_of_le hm)
                exact ((inv_le_iff_one_le_mul₀' hpos).mp hm1).trans_eq (mul_comm _ _)
              rw [min_eq_left hge1]; simp
            · rw [ite_eq_right_iff.mpr fun h => absurd h hyU]
              have h0 : Metric.infDist (e (p k).2 (intIter S (p k).1 y)) (U k)ᶜ = 0 :=
                Metric.infDist_zero_of_mem (by simpa using hyU)
              simp [h0]
          · simp only [hne, ↓reduceDIte]
            have hyU : e (p k).2 (intIter S (p k).1 y) ∈ U k := by
              by_contra hnot; exact hne ⟨_, hnot⟩
            simp [hyU]
        have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin N)) fun k _ => hfactor k
        have hlim_eq : ∏ k : Fin N, (if e (p k).2 (intIter S (p k).1 y) ∈ U k then (1 : ℂ) else 0) =
            (EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k)).indicator (fun _ => (1 : ℂ)) y := by
          by_cases hall : ∀ k : Fin N, e (p k).2 (intIter S (p k).1 y) ∈ U k
          · have hmem : y ∈ EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k) :=
              ⟨hyA, Set.mem_iInter.mpr hall⟩
            rw [Set.indicator_of_mem hmem]
            exact Finset.prod_eq_one fun k _ => by simp [hall k]
          · have hnot : y ∉ EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k) :=
              fun h => hall (Set.mem_iInter.mp h.2)
            rw [Set.indicator_of_notMem hnot]
            push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
        rw [← hlim_eq]
        refine hprod.congr fun m => ?_
        dsimp only [ψ, ψk, Φ]; rw [ContinuousMap.prod_apply]
        refine Finset.prod_congr rfl fun k _ => ?_; split_ifs <;> rfl
      · have hnot : y ∉ EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k) := fun h => hyA h.1
        simp [hyA, hnot]
    let Vset := EA ∩ ⋂ k : Fin N, (fun y => e (p k).2 (intIter S (p k).1 y)) ⁻¹' (U k)
    have hVm : MeasurableSet Vset := B.le Vset (hPB_meas Vset ⟨EA, hEA, N, p, U, hU, rfl⟩)
    let target : Lp ℂ 2 ν :=
      (memLp_indicator_const 2 hVm.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν Vset))).toLp _
    have hseq : ∀ m : ℕ, ∃ x : Lp ℂ 2 ν, x ∈ closure GoodSet ∧
        (x : Y → ℂ) =ᵐ[ν] EA.indicator (fun y => ψ m (Φ y)) := fun m => by
      obtain ⟨hm, hx⟩ := hSW N p EA hEA (ψ m)
      exact ⟨hm.toLp _, hx, hm.coeFn_toLp⟩
    choose xm hxm_cl hxm_ae using hseq
    have htend_lp : Tendsto xm atTop (𝓝 target) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hdiff_lim : Tendsto (fun m : ℕ =>
          ∫ y, ‖EA.indicator (fun y => ψ m (Φ y)) y - Vset.indicator (fun _ => (1 : ℂ)) y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
        have h0 : ∫ _y : Y, (0 : ℝ) ∂ν = 0 := by simp
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
          (fun m => by
            have hm1 : Measurable (EA.indicator (fun y => ψ m (Φ y))) :=
              ((ψ m).continuous.measurable.comp (measurable_pi_iff.mpr fun k =>
                ((he_mb (p k).2).1.comp (measurable_intIter S (p k).1)).subtype_mk)).indicator (A.le EA hEA)
            exact ((hm1.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hVm)).norm).pow 2)
          (integrable_const 4) (fun m => Eventually.of_forall fun y => ?_)
          (Eventually.of_forall fun y => by
            have h1 := ((hψ_lim y).sub_const (Vset.indicator (fun _ => (1 : ℂ)) y)).norm.pow 2
            simpa [Vset] using h1)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle2 : ‖EA.indicator (fun y => ψ m (Φ y)) y - Vset.indicator (fun _ => (1 : ℂ)) y‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          have h1 : ‖EA.indicator (fun y => ψ m (Φ y)) y‖ ≤ 1 := by
            by_cases hy : y ∈ EA
            · rw [Set.indicator_of_mem hy]; exact hψ_bdd m (Φ y)
            · simp [hy]
          have h2 : ‖Vset.indicator (fun _ => (1 : ℂ)) y‖ ≤ 1 := by
            by_cases hy : y ∈ Vset <;> simp [hy]
          linarith
        calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle2 2
          _ = 4 := by norm_num
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hdiff_lim.eventually (eventually_lt_nhds (sq_pos_of_pos hε)))
      refine ⟨M, fun m hm => ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have heq_sq : (eLpNorm (⇑(xm m - target)) 2 ν).toReal ^ 2 =
          ∫ y, ‖EA.indicator (fun y => ψ m (Φ y)) y - Vset.indicator (fun _ => (1 : ℂ)) y‖ ^ 2 ∂ν := by
        rw [c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (xm m) target, hxm_ae m,
          (memLp_indicator_const 2 hVm.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν Vset))).coeFn_toLp]
          with y h1 h2 h3
        dsimp only [target] at h1 ⊢
        simp only [h1, Pi.sub_apply, h2, h3]
      have hlt : (eLpNorm (⇑(xm m - target)) 2 ν).toReal ^ 2 < ε ^ 2 := by rw [heq_sq]; exact hM m hm
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (⇑(xm m - target)) 2 ν)]
    exact isClosed_closure.mem_of_tendsto htend_lp (Eventually.of_forall hxm_cl)
  -- Induction on `B.ms = generateFrom P_B` for all `B`-measurable indicators
  have hB_ind : ∀ (s : Set Y) (hs : MeasurableSet[B.ms] s) (c : ℂ),
      (memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c (Or.inr (measure_ne_top ν s))).toLp _ ∈
        closure GoodSet := by
    intro s hs
    refine @MeasurableSpace.induction_on_inter Y B.ms
      (fun s hs => ∀ c : ℂ, (memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c
        (Or.inr (measure_ne_top ν s))).toLp _ ∈ closure GoodSet)
      P_B hPB_gen hPB_pi ?_ ?_ ?_ ?_ s hs
    · intro c
      have h0m := memLp_indicator_const 2 (B.le ∅ (@MeasurableSet.empty Y B.ms)).nullMeasurableSet c (Or.inr (measure_ne_top ν ∅))
      have h0 : h0m.toLp _ = (0 : Lp ℂ 2 ν) := by
        ext1; filter_upwards [h0m.coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with y h1 h2; rw [h1, h2]; simp
      rw [h0]; exact subset_closure (by
        have h1 : (0 : Lp ℂ 2 ν) = (0 : ℂ) • (memLp_const (1 : ℂ) : MemLp (fun _ : Y => (1 : ℂ)) 2 ν).toLp _ := by simp
        exact (c5aGoodBdd_to_good (c5aGoodBdd_smul 0 (c5aGoodBdd_one ν S A B))).congr
          ((Lp.coeFn_zero ℂ 2 ν).symm.mono fun y hy => by simp [hy]))
    · intro V hV c
      have h1m := memLp_indicator_const 2 (B.le V (hPB_meas V hV)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν V))
      have hcm := memLp_indicator_const 2 (B.le V (hPB_meas V hV)).nullMeasurableSet c (Or.inr (measure_ne_top ν V))
      have heq : hcm.toLp _ = c • h1m.toLp _ := by
        ext1; filter_upwards [hcm.coeFn_toLp, Lp.coeFn_smul c (h1m.toLp _), h1m.coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; by_cases hy : y ∈ V <;> simp [hy]
      rw [heq]; exact hGood_cl_smul c (hPB_cl V hV)
    · intro t ht iht c
      have h1m := memLp_indicator_const 2 (B.le tᶜ ht.compl).nullMeasurableSet c (Or.inr (measure_ne_top ν tᶜ))
      have h2m := memLp_indicator_const 2 (B.le Set.univ MeasurableSet.univ).nullMeasurableSet c (Or.inr (measure_ne_top ν Set.univ))
      have h3m := memLp_indicator_const 2 (B.le t ht).nullMeasurableSet (-c) (Or.inr (measure_ne_top ν t))
      have heq : h1m.toLp _ = h2m.toLp _ + h3m.toLp _ := by
        ext1; filter_upwards [h1m.coeFn_toLp, Lp.coeFn_add (h2m.toLp _) (h3m.toLp _),
          h2m.coeFn_toLp, h3m.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; by_cases hy : y ∈ t <;> simp [hy]
      rw [heq]
      have huniv_c : h2m.toLp _ ∈ closure GoodSet := by
        have h1u := memLp_indicator_const 2 (B.le Set.univ MeasurableSet.univ).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν Set.univ))
        have heq2 : h2m.toLp _ = c • h1u.toLp _ := by
          ext1; filter_upwards [h2m.coeFn_toLp, Lp.coeFn_smul c (h1u.toLp _), h1u.coeFn_toLp] with y h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; simp
        rw [heq2]; exact hGood_cl_smul c (hPB_cl Set.univ hPB_univ)
      exact hGood_cl_add huniv_c (iht (-c))
    · intro fs hd hfm ihf c
      have hfin : ∀ n : ℕ, (memLp_indicator_const 2
          (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k)).nullMeasurableSet c
          (Or.inr (measure_ne_top ν _))).toLp _ ∈ closure GoodSet := by
        intro n; induction n with
        | zero =>
          have h0m := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < 0) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have h0 : h0m.toLp _ = (0 : Lp ℂ 2 ν) := by
            ext1; filter_upwards [h0m.coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with y h1 h2; rw [h1, h2]; simp
          rw [h0]; exact subset_closure ((c5aGoodBdd_to_good (c5aGoodBdd_smul 0 (c5aGoodBdd_one ν S A B))).congr
            ((Lp.coeFn_zero ℂ 2 ν).symm.mono fun y hy => by simp [hy]))
        | succ n ih =>
          have hdj : Disjoint (⋃ k < n, fs k) (fs n) :=
            Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
          have hm1 := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n + 1) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have hm2 := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have hm3 := memLp_indicator_const 2 (B.le _ (hfm n)).nullMeasurableSet c (Or.inr (measure_ne_top ν _))
          have heq : hm1.toLp _ = hm2.toLp _ + hm3.toLp _ := by
            ext1; filter_upwards [hm1.coeFn_toLp, Lp.coeFn_add (hm2.toLp _) (hm3.toLp _),
              hm2.coeFn_toLp, hm3.coeFn_toLp] with y h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, h3, h4]
            have hbi := congrFun (Set.indicator_union_of_disjoint hdj (fun _ => c)) y
            rw [← Set.biUnion_lt_succ] at hbi; exact hbi
          rw [heq]; exact hGood_cl_add ih (ihf n c)
      rw [← closure_closure (s := GoodSet), Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := ν) (p := 2) ENNReal.ofNat_ne_top c
        (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
      have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, fs i) \ ⋃ k < n, fs k) := fun n =>
        (B.le _ (MeasurableSet.iUnion hfm)).diff
          (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k))
      have hanti : Antitone fun n : ℕ => (⋃ i, fs i) \ ⋃ k < n, fs k := fun m n hmn =>
        Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
          Set.subset_iUnion₂ (s := fun k (_ : k < n) => fs k) k (lt_of_lt_of_le hk hmn))
      have hinter : ⋂ n : ℕ, ((⋃ i, fs i) \ ⋃ k < n, fs k) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => by
          have h1 := Set.mem_iInter.1 hy
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
          exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
      have hlim : Tendsto (fun n : ℕ => ν ((⋃ i, fs i) \ ⋃ k < n, fs k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hRm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top ν _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
      refine ⟨_, hfin n, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsub : ((⋃ i, fs i).indicator fun _ => c) - ((⋃ k < n, fs k).indicator fun _ => c) =
          ((⋃ i, fs i) \ ⋃ k < n, fs k).indicator fun _ => c := by
        funext y
        by_cases h2 : y ∈ ⋃ k < n, fs k
        · have h3 : y ∈ ⋃ i, fs i := by obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
          simp [h2, h3]
        · by_cases h3 : y ∈ ⋃ i, fs i
          · have h4 : y ∈ (⋃ i, fs i) \ ⋃ k < n, fs k := ⟨h3, h2⟩
            simp [h2, h3, h4]
          · simp [h2, h3, show y ∉ (⋃ i, fs i) \ ⋃ k < n, fs k from fun h => h3 h.1]
      rw [hsub]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_lt
        (half_lt_self hε)
  -- Conclude `IsCompactExtension ν S A B`
  refine ⟨B, ⟨hA, hB_inv, hAB, fun f hfB hf2 ε hε => ?_⟩, hB_cg, he0_B⟩
  obtain ⟨f', hf'B, hff'⟩ := hfB
  have hf'2 : MemLp f' 2 (ν.trim B.le) := by
    rw [memLp_iff, eLpNorm_trim B.le hf'B]
    exact hf2.ae_eq hff'
  have key := @MemLp.induction_dense Y ℂ B.ms _ 2 (ν.trim B.le) ENNReal.ofNat_ne_top
    (fun g => ∃ hg : MemLp g 2 ν, hg.toLp g ∈ closure GoodSet ∧ StronglyMeasurable[B.ms] g)
    (by
      intro c s hs _ δ _
      refine ⟨s.indicator fun _ => c, by simp,
        memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c (Or.inr (measure_ne_top ν s)),
        hB_ind s hs c, stronglyMeasurable_const.indicator hs⟩)
    (fun u v ⟨hu, huC, huB⟩ ⟨hv, hvC, hvB⟩ => ⟨hu.add hv, by
      have heq : (hu.add hv).toLp (u + v) = hu.toLp u + hv.toLp v := by
        ext1; filter_upwards [(hu.add hv).coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
          hu.coeFn_toLp, hv.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      rw [heq]; exact hGood_cl_add huC hvC, huB.add hvB⟩)
    f' hf'2 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨g₀, hg₀ε, hg₀2, hg₀C, hg₀B⟩ := key
  obtain ⟨x, hxGood, hdx⟩ := Metric.mem_closure_iff.mp hg₀C (ε / 2) (half_pos hε)
  obtain ⟨ι, _, e', he', h1, h2, hxSpan⟩ := hxGood
  refine ⟨c5aSpan ν A B e', (x : Y → ℂ), c5aSpan_module hS hA hB_inv hAB he' h1 h2, hxSpan, ?_⟩
  have h1 : (eLpNorm (f - g₀) 2 ν).toReal ≤ ε / 2 := by
    have hfg : eLpNorm (f - g₀) 2 ν = eLpNorm (f' - g₀) 2 ν :=
      eLpNorm_congr_ae (hff'.mono fun y hy => by simp [hy])
    rw [hfg, ← eLpNorm_trim B.le (hf'B.sub hg₀B)]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg₀ε
  have h2 : (eLpNorm (g₀ - (x : Y → ℂ)) 2 ν).toReal < ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def] at hdx
    have hgx : eLpNorm (g₀ - (x : Y → ℂ)) 2 ν = eLpNorm (⇑(hg₀2.toLp g₀ - x)) 2 ν :=
      eLpNorm_congr_ae (by filter_upwards [Lp.coeFn_sub (hg₀2.toLp g₀) x, hg₀2.coeFn_toLp] with y hy1 hy2
                           simp only [hy1, Pi.sub_apply, hy2])
    rwa [hgx]
  have htri : (eLpNorm (f - (x : Y → ℂ)) 2 ν).toReal ≤
      (eLpNorm (f - g₀) 2 ν).toReal + (eLpNorm (g₀ - (x : Y → ℂ)) 2 ν).toReal := by
    have hsub : f - (x : Y → ℂ) = (f - g₀) + (g₀ - (x : Y → ℂ)) := by funext y; simp
    rw [hsub]
    have hle := eLpNorm_add_le (f := f - g₀) (g := g₀ - (x : Y → ℂ)) (p := 2) (μ := ν) one_le_two
    have hf1 : eLpNorm (f - g₀) 2 ν ≠ ⊤ := (hf2.sub hg₀2).eLpNorm_lt_top.ne
    have hf2' : eLpNorm (g₀ - (x : Y → ℂ)) 2 ν ≠ ⊤ := (hg₀2.sub (Lp.memLp x)).eLpNorm_lt_top.ne
    exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf1, hf2'⟩) hle)
      (ENNReal.add_ne_top.mpr ⟨hf1, hf2'⟩)).mpr hle).trans_eq (ENNReal.toReal_add hf1 hf2')
  linarith

private lemma c5a_compact_step {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) (hAcg : c5aIsCG A)
    (hA_invs : ∀ f : Y → ℂ, MemLp f 2 ν → (f ∘ S) =ᵐ[ν] f → AEStronglyMeasurable[A.ms] f ν)
    (hnot : ¬ IsRelativelyWeaklyMixing ν S A) :
    ∃ B : SubSigma Y, IsCompactExtension ν S A B ∧ c5aIsCG B ∧
      ∃ f : Y → ℂ, Measurable[B.ms] f ∧ MemLp f 2 ν ∧ ν[f | A.ms] =ᵐ[ν] 0 ∧ ¬ (f =ᵐ[ν] 0) := by
  obtain ⟨H, hHm, hHb, hHinv, hHmean, E₀, hE₀m, hE₀ne⟩ :=
    c5a_nonrwm_kernel ν S hS A hA hA_invs hnot
  obtain ⟨K_op, hK_coe, hK_ne0, hK_S, hK_Ssymm, hK_mul, hK_kill⟩ :=
    c5a_K_op_exists ν S hS A hA H hHm hHb hHinv hHmean E₀ hE₀m hE₀ne
  let T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := K_op.adjoint * K_op
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    change (K_op.adjoint.comp K_op).adjoint = K_op.adjoint.comp K_op
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hT_nn : 0 ≤ T := star_mul_self_nonneg K_op
  have hT_ne0 : T ≠ 0 := by
    intro h0
    have h1 : ‖K_op‖ * ‖K_op‖ = ‖T‖ := (CStarRing.norm_star_mul_self (x := K_op)).symm
    rw [h0, norm_zero] at h1
    exact hK_ne0 (norm_eq_zero.mp (mul_self_eq_zero.mp h1))
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne0
  have hT_comm : ∀ U U' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      U.adjoint = U' → U * K_op = K_op * U → U' * K_op = K_op * U' → U * T = T * U := by
    intro U U' hUadj hUK hU'K
    have hUKa : U * K_op.adjoint = K_op.adjoint * U := by
      have h1 : (K_op * U').adjoint = (U' * K_op).adjoint := congrArg ContinuousLinearMap.adjoint hU'K.symm
      change (K_op.comp U').adjoint = (U'.comp K_op).adjoint at h1
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ← hUadj,
        ContinuousLinearMap.adjoint_adjoint] at h1
      exact h1
    calc U * T = (U * K_op.adjoint) * K_op := by simp only [T, mul_assoc]
      _ = K_op.adjoint * (U * K_op) := by rw [hUKa, mul_assoc]
      _ = K_op.adjoint * (K_op * U) := by rw [hUK]
      _ = T * U := by simp only [T, mul_assoc]
  have hT_S : c5aKoopman ν S hS * T = T * c5aKoopman ν S hS :=
    hT_comm _ _ (c5aKoopman_adjoint ν S hS) hK_S hK_Ssymm
  have hT_Ssymm : c5aKoopman ν S.symm (hS.symm S) * T = T * c5aKoopman ν S.symm (hS.symm S) :=
    hT_comm _ _ (by rw [← c5aKoopman_adjoint ν S hS, ContinuousLinearMap.adjoint_adjoint]) hK_Ssymm hK_S
  have hT_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M),
      c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb * T =
        T * c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb := fun c hc M hM hcb =>
    hT_comm _ _ (c5aMulOp_adjoint ν c (hc.mono A.le le_rfl) M hM hcb) (hK_mul c hc M hM hcb)
      (hK_mul (fun y => conj (c y)) (Complex.continuous_conj.measurable.comp hc) M hM
        (fun y => by simpa [Complex.norm_conj] using hcb y))
  let δ : ℝ := ‖T‖ / 2
  have hδ : 0 < δ := half_pos hT_pos
  obtain ⟨P_cut, ⟨R_op, hP_TR⟩, hP_comm, hP_lb, hP_ne0⟩ := c5a_cfc_cutoff T hT_sa hT_nn δ hδ
  have hP_ne : P_cut ≠ 0 := hP_ne0 (half_lt_self hT_pos)
  let M_cl : Submodule ℂ (Lp ℂ 2 ν) := (LinearMap.range P_cut.toLinearMap).topologicalClosure
  have hM_cl : IsClosed (M_cl : Set (Lp ℂ 2 ν)) := Submodule.isClosed_topologicalClosure _
  have hM_ne : ∃ w : Lp ℂ 2 ν, w ∈ M_cl ∧ w ≠ 0 := by
    have hex : ∃ u : Lp ℂ 2 ν, P_cut u ≠ 0 := by
      by_contra hall; push Not at hall; exact hP_ne (ContinuousLinearMap.ext hall)
    obtain ⟨u, hu⟩ := hex
    exact ⟨P_cut u, subset_closure ⟨u, rfl⟩, hu⟩
  have hM_inv_op : ∀ U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, U * P_cut = P_cut * U → ∀ w ∈ M_cl, U w ∈ M_cl := by
    intro U hUP w hw
    have himg : U '' (LinearMap.range P_cut.toLinearMap : Set (Lp ℂ 2 ν)) ⊆
        (LinearMap.range P_cut.toLinearMap : Set (Lp ℂ 2 ν)) := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨U u, ?_⟩
      exact (congrArg (fun op => op u) hUP).symm
    exact (closure_mono himg) (image_closure_subset_closure_image U.continuous ⟨w, hw, rfl⟩)
  have hM_S : ∀ w ∈ M_cl, c5aKoopman ν S hS w ∈ M_cl := hM_inv_op _ (hP_comm _ hT_S)
  have hM_Ssymm : ∀ w ∈ M_cl, c5aKoopman ν S.symm (hS.symm S) w ∈ M_cl := hM_inv_op _ (hP_comm _ hT_Ssymm)
  have hM_mul : ∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M)
      (w : Lp ℂ 2 ν), w ∈ M_cl → c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb w ∈ M_cl :=
    fun c hc M hM hcb => hM_inv_op _ (hP_comm _ (hT_mul c hc M hM hcb))
  have hM_orth : ∀ w ∈ M_cl, ν[(w : Y → ℂ) | A.ms] =ᵐ[ν] 0 := by
    have hinner0 : ∀ (w : Lp ℂ 2 ν) (hw : w ∈ M_cl) (s : Set Y) (hs : MeasurableSet[A.ms] s),
        ∫ y in s, (w : Y → ℂ) y ∂ν = 0 := by
      intro w hw s hs
      have hs2 : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 ν :=
        (memLp_top_of_bound ((measurable_const.indicator hs).mono A.le le_rfl).aestronglyMeasurable 1
          (Eventually.of_forall fun y => by by_cases hy : y ∈ s <;> simp [hy])).mono_exponent le_top
      let cLp : Lp ℂ 2 ν := hs2.toLp (s.indicator (fun _ => (1 : ℂ)))
      have hK0 : K_op cLp = 0 := hK_kill (s.indicator (fun _ => (1 : ℂ))) (measurable_const.indicator hs) 1
        zero_le_one (fun y => by by_cases hy : y ∈ s <;> simp [hy])
      have hcl : IsClosed {x : Lp ℂ 2 ν | inner ℂ cLp x = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      have hrange : ∀ x ∈ (LinearMap.range P_cut.toLinearMap : Set (Lp ℂ 2 ν)), inner ℂ cLp x = 0 := by
        rintro _ ⟨u, rfl⟩
        change inner ℂ cLp (P_cut u) = 0
        rw [show P_cut u = T (R_op u) from congrArg (fun op => op u) hP_TR]
        change inner ℂ cLp (K_op.adjoint (K_op (R_op u))) = 0
        rw [ContinuousLinearMap.adjoint_inner_right, hK0, inner_zero_left]
      have hinner_w : inner ℂ cLp w = 0 := hcl.closure_subset (closure_mono hrange hw)
      rw [L2.inner_def] at hinner_w
      have heq : ∫ y, inner ℂ ((cLp : Y → ℂ) y) ((w : Y → ℂ) y) ∂ν = ∫ y in s, (w : Y → ℂ) y ∂ν := by
        rw [← integral_indicator (A.le s hs)]
        refine integral_congr_ae (hs2.coeFn_toLp.mono fun y hy => ?_)
        dsimp only [cLp]; rw [hy, RCLike.inner_apply]
        by_cases hy' : y ∈ s <;> simp [hy']
      rw [← heq]; exact hinner_w
    intro w hw
    exact (ae_eq_condExp_of_forall_setIntegral_eq A.le ((Lp.memLp w).integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => by simp [hinner0 w hw s hs])
      aestronglyMeasurable_zero).symm
  have hM_lb : ∀ w ∈ M_cl, δ * ‖w‖ ^ 2 ≤ ‖K_op w‖ ^ 2 := by
    have hcl : IsClosed {w : Lp ℂ 2 ν | δ * ‖w‖ ^ 2 ≤ ‖K_op w‖ ^ 2} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2)) ((K_op.continuous.norm).pow 2)
    have hrange : ∀ w ∈ (LinearMap.range P_cut.toLinearMap : Set (Lp ℂ 2 ν)), δ * ‖w‖ ^ 2 ≤ ‖K_op w‖ ^ 2 := by
      rintro _ ⟨u, rfl⟩
      have h1 := hP_lb u
      have h2 : (inner ℂ (P_cut u) (T (P_cut u))).re = ‖K_op (P_cut u)‖ ^ 2 := by
        change (inner ℂ (P_cut u) (K_op.adjoint (K_op (P_cut u)))).re = ‖K_op (P_cut u)‖ ^ 2
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        change (((‖K_op (P_cut u)‖ : ℂ) ^ 2)).re = ‖K_op (P_cut u)‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact h1.trans_eq h2
    exact fun w hw => hcl.closure_subset (closure_mono hrange hw)
  obtain ⟨D, e, R, hR, he_mb, he_S, he_Ssymm, he_orth, r₀, hr₀_ne⟩ :=
    c5a_gram_schmidt_frame ν S hS A hA hA_invs H hHm hHb K_op hK_coe hK_mul M_cl hM_cl hM_ne
      hM_S hM_Ssymm hM_mul hM_orth δ hδ hM_lb
  obtain ⟨B, hB_comp, hB_cg, he_B⟩ :=
    c5a_compact_from_frame ν S hS A hA hAcg D e R hR he_mb he_S he_Ssymm
  exact ⟨B, hB_comp, hB_cg, e r₀, he_B r₀,
    (memLp_top_of_bound (he_mb r₀).1.aestronglyMeasurable R (Eventually.of_forall (he_mb r₀).2)).mono_exponent le_top,
    he_orth r₀, hr₀_ne⟩

private lemma c5a_global_max_distal {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    ∃ (A₀ D : SubSigma Y),
      A₀.ms ≤ MeasurableSpace.invariants (S : Y → Y) ∧
      c5aCGDistalOver ν S A₀ D ∧ IsRelativelyWeaklyMixing ν S D := by
  classical
  let I_S : SubSigma Y := ⟨MeasurableSpace.invariants (S : Y → Y), invariants_le_ambient (S : Y → Y)⟩
  obtain ⟨A₀, hA₀_le, hA₀_cg, hA₀_cap, hA₀_inv_fn⟩ := c5a_cg_subsigma ν I_S
  have hA₀_inv : IsInvFactor S A₀ := hA₀_inv_fn S rfl
  have hA₀_invs : ∀ (A : SubSigma Y), A₀.ms ≤ A.ms →
      ∀ f : Y → ℂ, MemLp f 2 ν → (f ∘ S) =ᵐ[ν] f → AEStronglyMeasurable[A.ms] f ν := by
    intro A hAA f hf2 hfinv
    have hfI : AEStronglyMeasurable[I_S.ms] f ν := by
      let fm := hf2.aestronglyMeasurable.mk f
      have hfm_m : Measurable fm := hf2.aestronglyMeasurable.measurable_mk
      have hfm_ae : f =ᵐ[ν] fm := hf2.aestronglyMeasurable.ae_eq_mk
      have hfm_inv : (fm ∘ S) =ᵐ[ν] fm := by
        filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp hfm_ae, hfinv, hfm_ae] with y h1 h2 h3
        simp only [Function.comp_apply] at h1 h2 ⊢; rw [← h1, h2, h3]
      -- Construct a strictly `S`-invariant measurable representative on the full-orbit conull set
      have hiter_inv : ∀ n : ℤ, (fun y => fm (intIter S n y)) =ᵐ[ν] fm := fun n => by
        induction n using Int.induction_on with
        | zero => simp [intIter_zero]
        | succ k ih =>
          filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp ih, hfm_inv] with y h1 h2
          simp only [Function.comp_apply] at h1 h2 ⊢
          rw [intIter_add, intIter_one, h1, h2]
        | pred k ih =>
          filter_upwards [(hS.symm S).quasiMeasurePreserving.ae_eq_comp ih,
            (hS.symm S).quasiMeasurePreserving.ae_eq_comp hfm_inv] with y h1 h2
          simp only [Function.comp_apply, S.apply_symm_apply] at h1 h2 ⊢
          have hm1 : intIter S (-1) y = S.symm y := by change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
          rw [sub_eq_add_neg, intIter_add, hm1, h1, ← h2]
      let InvSet : Set Y := {y | ∀ n : ℤ, fm (intIter S n y) = fm y}
      have hInv_m : MeasurableSet InvSet := by
        have hEq : InvSet = ⋂ n : ℤ, {y | (fm ∘ intIter S n) y = fm y} := by ext y; simp [InvSet]
        rw [hEq]
        exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hfm_m.comp (measurable_intIter S n)) hfm_m
      have hInv_S : S ⁻¹' InvSet = InvSet := by
        ext y; simp only [Set.mem_preimage, InvSet, Set.mem_ofPred_eq]
        constructor
        · intro h n
          have h1 := h (n - 1)
          have h2 := h (-1)
          rw [← intIter_one S, ← intIter_add, sub_add_cancel] at h1
          have hm1 : intIter S (-1) (S y) = y := by
            change (S.toEquiv ^ (-1 : ℤ)) (S y) = y; simp
          rw [hm1] at h2
          exact h1.trans h2.symm
        · intro h n
          have h1 := h (n + 1)
          have h2 := h 1
          rw [intIter_add, intIter_one] at h1
          rw [intIter_one] at h2
          exact h1.trans h2.symm
      let g : Y → ℂ := InvSet.indicator fm
      have hg_m : Measurable[I_S.ms] g := by
        intro s hs
        refine ⟨(hfm_m.indicator hInv_m) hs, ?_⟩
        ext y; simp only [Set.mem_preimage, g]
        have hmem : S y ∈ InvSet ↔ y ∈ InvSet := by
          change y ∈ S ⁻¹' InvSet ↔ y ∈ InvSet; rw [hInv_S]
        by_cases hy : y ∈ InvSet
        · have hyS : S y ∈ InvSet := hmem.mpr hy
          have heq : fm (S y) = fm y := by simpa [intIter_one] using hy 1
          simp [hy, hyS, heq]
        · have hyS : S y ∉ InvSet := mt hmem.mp hy
          simp [hy, hyS]
      refine ⟨g, hg_m.stronglyMeasurable, ?_⟩
      filter_upwards [hfm_ae, ae_all_iff.2 hiter_inv] with y hy1 hy2
      have hyInv : y ∈ InvSet := hy2
      dsimp only [g]; rw [hy1, Set.indicator_of_mem hyInv]
    exact (hA₀_cap f hfI hf2).mono hAA
  -- Exhaustion via `Φ(A) := ∑' k, 2^{-(k+1)} (1 + ‖xseq k‖^2)⁻¹ ‖ν[xseq k | A]‖_2^2`
  haveI : TopologicalSpace.SeparableSpace (Lp ℂ 2 ν) := c5a_lp2_separable ν
  let xseq : ℕ → Lp ℂ 2 ν := TopologicalSpace.denseSeq (Lp ℂ 2 ν)
  have hxdense : DenseRange xseq := TopologicalSpace.denseRange_denseSeq (Lp ℂ 2 ν)
  let cE2 : SubSigma Y → Lp ℂ 2 ν → ℝ := fun A x =>
    ∫ y, ‖(ν[(x : Y → ℂ) | A.ms]) y‖ ^ 2 ∂ν
  have hcE2_memLp : ∀ (A : SubSigma Y) (x : Lp ℂ 2 ν), MemLp (ν[(x : Y → ℂ) | A.ms]) 2 ν := fun A x =>
    (eLpNorm_condExp_le_eLpNorm (m := A.ms) (μ := ν) (p := 2) (x : Y → ℂ) one_le_two).trans_lt
      (Lp.memLp x).eLpNorm_lt_top
  have hcE2_le : ∀ (A : SubSigma Y) (x : Lp ℂ 2 ν), 0 ≤ cE2 A x ∧ cE2 A x ≤ ‖x‖ ^ 2 := fun A x => by
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    have h1 : (eLpNorm (ν[(x : Y → ℂ) | A.ms]) 2 ν).toReal ≤ (eLpNorm (x : Y → ℂ) 2 ν).toReal :=
      ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne
        (eLpNorm_condExp_le_eLpNorm (m := A.ms) (μ := ν) (p := 2) (x : Y → ℂ) one_le_two)
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    rw [c5a_toReal_eLpNorm_two_sq (hcE2_memLp A x).aestronglyMeasurable,
      ← Lp.norm_def] at hsq
    exact hsq
  have hcE2_mono : ∀ {A B : SubSigma Y}, A.ms ≤ B.ms → ∀ x : Lp ℂ 2 ν, cE2 A x ≤ cE2 B x := by
    intro A B hAB x
    have htower : ν[ν[(x : Y → ℂ) | B.ms] | A.ms] =ᵐ[ν] ν[(x : Y → ℂ) | A.ms] :=
      condExp_condExp_of_le hAB B.le
    have h1 : eLpNorm (ν[ν[(x : Y → ℂ) | B.ms] | A.ms]) 2 ν ≤ eLpNorm (ν[(x : Y → ℂ) | B.ms]) 2 ν :=
      eLpNorm_condExp_le_eLpNorm (m := A.ms) (μ := ν) (p := 2) (ν[(x : Y → ℂ) | B.ms]) one_le_two
    have h2 : eLpNorm (ν[(x : Y → ℂ) | A.ms]) 2 ν ≤ eLpNorm (ν[(x : Y → ℂ) | B.ms]) 2 ν :=
      (eLpNorm_congr_ae htower.symm).trans_le h1
    have h3 : (eLpNorm (ν[(x : Y → ℂ) | A.ms]) 2 ν).toReal ≤ (eLpNorm (ν[(x : Y → ℂ) | B.ms]) 2 ν).toReal :=
      ENNReal.toReal_mono (hcE2_memLp B x).eLpNorm_lt_top.ne h2
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
    rwa [c5a_toReal_eLpNorm_two_sq (hcE2_memLp A x).aestronglyMeasurable,
      c5a_toReal_eLpNorm_two_sq (hcE2_memLp B x).aestronglyMeasurable] at hsq
  let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ (k + 1))⁻¹ * (1 + ‖xseq k‖ ^ 2)⁻¹
  have hw_pos : ∀ k, 0 < w k := fun k => by dsimp only [w]; positivity
  have hterm_le : ∀ (A : SubSigma Y) (k : ℕ), w k * cE2 A (xseq k) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := fun A k => by
    dsimp only [w]
    have h1 := (hcE2_le A (xseq k)).2
    have h2 : (1 + ‖xseq k‖ ^ 2)⁻¹ * cE2 A (xseq k) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    calc ((2 : ℝ) ^ (k + 1))⁻¹ * (1 + ‖xseq k‖ ^ 2)⁻¹ * cE2 A (xseq k)
        = ((2 : ℝ) ^ (k + 1))⁻¹ * ((1 + ‖xseq k‖ ^ 2)⁻¹ * cE2 A (xseq k)) := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((2 : ℝ) ^ (k + 1))⁻¹ := mul_one _
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)).congr fun k => ?_
    rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]
  have hsumm : ∀ A : SubSigma Y, Summable (fun k : ℕ => w k * cE2 A (xseq k)) := fun A =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hw_pos k).le (hcE2_le A (xseq k)).1) (hterm_le A) hgeom
  let Φ : SubSigma Y → ℝ := fun A => ∑' k : ℕ, w k * cE2 A (xseq k)
  have hΦ_bdd : ∀ A : SubSigma Y, Φ A ≤ 1 := fun A => by
    have hsum1 : ∑' k : ℕ, ((2 : ℝ) ^ (k + 1))⁻¹ = 1 := by
      have h1 : (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        funext k; rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [← hsum1]
    exact (hsumm A).tsum_le_tsum (hterm_le A) hgeom
  have hΦ_mono : ∀ {A B : SubSigma Y}, A.ms ≤ B.ms → Φ A ≤ Φ B := fun hAB =>
    (hsumm _).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hcE2_mono hAB (xseq k)) (hw_pos k).le) (hsumm _)
  have hΦ_strict : ∀ {A B : SubSigma Y}, A.ms ≤ B.ms →
      (∃ f : Y → ℂ, Measurable[B.ms] f ∧ MemLp f 2 ν ∧ ν[f | A.ms] =ᵐ[ν] 0 ∧ ¬ (f =ᵐ[ν] 0)) →
      Φ A < Φ B := by
    intro A B hAB ⟨f, hfB, hf2, hfA0, hfne0⟩
    let xf : Lp ℂ 2 ν := hf2.toLp f
    have hxf_pos : 0 < ‖xf‖ := by
      rw [norm_pos_iff]; intro h0; apply hfne0
      have hxf0 : (xf : Y → ℂ) =ᵐ[ν] 0 := by rw [h0]; exact Lp.coeFn_zero ℂ 2 ν
      exact hf2.coeFn_toLp.symm.trans hxf0
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := Metric.mem_closure_iff.mp (hxdense xf) (‖xf‖ / 4) (by positivity)
    rw [dist_eq_norm] at hk₀
    have hA_small : Real.sqrt (cE2 A (xseq k₀)) < ‖xf‖ / 4 := by
      have hce_f0 : ν[(xf : Y → ℂ) | A.ms] =ᵐ[ν] 0 := (condExp_congr_ae hf2.coeFn_toLp).trans hfA0
      have hce_eq : ν[(xseq k₀ : Y → ℂ) | A.ms] =ᵐ[ν] ν[(⇑(xseq k₀ - xf) : Y → ℂ) | A.ms] := by
        have h1 : ν[(⇑(xseq k₀ - xf) : Y → ℂ) | A.ms] =ᵐ[ν]
            ν[(xseq k₀ : Y → ℂ) | A.ms] - ν[(xf : Y → ℂ) | A.ms] :=
          (condExp_congr_ae (Lp.coeFn_sub (xseq k₀) xf)).trans
            (condExp_sub ((Lp.memLp (xseq k₀)).integrable one_le_two) ((Lp.memLp xf).integrable one_le_two) A.ms)
        filter_upwards [h1, hce_f0] with y hy1 hy2
        rw [hy1, Pi.sub_apply, hy2, Pi.zero_apply, sub_zero]
      have hle : cE2 A (xseq k₀) ≤ ‖xseq k₀ - xf‖ ^ 2 := by
        have heq : cE2 A (xseq k₀) = cE2 A (xseq k₀ - xf) :=
          integral_congr_ae (hce_eq.mono fun y hy => by dsimp only; rw [hy])
        rw [heq]; exact (hcE2_le A (xseq k₀ - xf)).2
      calc Real.sqrt (cE2 A (xseq k₀)) ≤ Real.sqrt (‖xseq k₀ - xf‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = ‖xseq k₀ - xf‖ := Real.sqrt_sq (norm_nonneg _)
        _ = ‖xf - xseq k₀‖ := norm_sub_rev _ _
        _ < ‖xf‖ / 4 := hk₀
    have hB_big : 3 * ‖xf‖ / 4 < Real.sqrt (cE2 B (xseq k₀)) := by
      have hce_fB : ν[(xf : Y → ℂ) | B.ms] =ᵐ[ν] (xf : Y → ℂ) :=
        (condExp_congr_ae hf2.coeFn_toLp).trans
          ((condExp_of_aestronglyMeasurable' B.le hfB.stronglyMeasurable.aestronglyMeasurable
            (hf2.integrable one_le_two)).trans hf2.coeFn_toLp.symm)
      have hce_diff : ν[(xseq k₀ : Y → ℂ) | B.ms] - (xf : Y → ℂ) =ᵐ[ν]
          ν[(⇑(xseq k₀ - xf) : Y → ℂ) | B.ms] := by
        have h1 : ν[(⇑(xseq k₀ - xf) : Y → ℂ) | B.ms] =ᵐ[ν]
            ν[(xseq k₀ : Y → ℂ) | B.ms] - ν[(xf : Y → ℂ) | B.ms] :=
          (condExp_congr_ae (Lp.coeFn_sub (xseq k₀) xf)).trans
            (condExp_sub ((Lp.memLp (xseq k₀)).integrable one_le_two) ((Lp.memLp xf).integrable one_le_two) B.ms)
        filter_upwards [h1, hce_fB] with y hy1 hy2
        rw [hy1, Pi.sub_apply, Pi.sub_apply, hy2]
      let pB : Lp ℂ 2 ν := (hcE2_memLp B (xseq k₀)).toLp _
      have hpB_norm : ‖pB‖ = Real.sqrt (cE2 B (xseq k₀)) := by
        have hsq : ‖pB‖ ^ 2 = cE2 B (xseq k₀) := by
          rw [Lp.norm_def, c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable pB)]
          exact integral_congr_ae ((hcE2_memLp B (xseq k₀)).coeFn_toLp.mono fun y hy => by dsimp only; rw [hy])
        rw [← hsq, Real.sqrt_sq (norm_nonneg pB)]
      have hdist_pB : ‖pB - xf‖ < ‖xf‖ / 4 := by
        have hsq : ‖pB - xf‖ ^ 2 ≤ ‖xseq k₀ - xf‖ ^ 2 := by
          rw [Lp.norm_def, c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
          have heq : ∫ y, ‖(⇑(pB - xf) : Y → ℂ) y‖ ^ 2 ∂ν = cE2 B (xseq k₀ - xf) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub pB xf, (hcE2_memLp B (xseq k₀)).coeFn_toLp, hce_diff] with y h1 h2 h3
            dsimp only [pB] at h1 ⊢
            rw [h1, Pi.sub_apply, h2]; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) h3
          rw [heq]; exact (hcE2_le B (xseq k₀ - xf)).2
        have hle : ‖pB - xf‖ ≤ ‖xseq k₀ - xf‖ := by nlinarith [norm_nonneg (pB - xf), norm_nonneg (xseq k₀ - xf)]
        exact hle.trans_lt (by rwa [norm_sub_rev])
      have htri : ‖xf‖ ≤ ‖pB‖ + ‖pB - xf‖ := by
        have e1 : xf = pB - (pB - xf) := by abel
        calc ‖xf‖ = ‖pB - (pB - xf)‖ := congrArg norm e1
          _ ≤ ‖pB‖ + ‖pB - xf‖ := norm_sub_le _ _
      rw [← hpB_norm]; linarith
    have hlt_k0 : cE2 A (xseq k₀) < cE2 B (xseq k₀) := by
      have h1 : Real.sqrt (cE2 A (xseq k₀)) < Real.sqrt (cE2 B (xseq k₀)) := by linarith
      exact (Real.sqrt_lt_sqrt_iff (hcE2_le A (xseq k₀)).1).mp h1
    exact (hsumm A).tsum_lt_tsum (i := k₀)
      (fun k => mul_le_mul_of_nonneg_left (hcE2_mono hAB (xseq k)) (hw_pos k).le)
      (mul_lt_mul_of_pos_left hlt_k0 (hw_pos k₀)) (hsumm B)
  -- Recursive monotone chain `F : ℕ → SubSigma Y` maximizing `Φ`
  let CSub := {A : SubSigma Y // c5aCGDistalOver ν S A₀ A}
  have hstep_ex : ∀ (n : ℕ) (s : CSub),
      ∃ B : SubSigma Y, c5aCGDistalOver ν S A₀ B ∧ s.1.ms ≤ B.ms ∧
        sSup {r | ∃ B' : SubSigma Y, c5aCGDistalOver ν S A₀ B' ∧ s.1.ms ≤ B'.ms ∧ Φ B' = r} -
          ((n + 1 : ℕ) : ℝ)⁻¹ < Φ B := by
    intro n s
    let Sset : Set ℝ := {r | ∃ B' : SubSigma Y, c5aCGDistalOver ν S A₀ B' ∧ s.1.ms ≤ B'.ms ∧ Φ B' = r}
    have hne : Sset.Nonempty := ⟨Φ s.1, s.1, s.2, le_rfl, rfl⟩
    have hpos_inv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    obtain ⟨r, ⟨B, hB, hAB, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup Sset) hpos_inv)
    exact ⟨B, hB, hAB, hr⟩
  let step : ℕ → CSub → CSub := fun n s => ⟨(hstep_ex n s).choose, (hstep_ex n s).choose_spec.1⟩
  let chain : ℕ → CSub := Nat.rec ⟨A₀, c5aCGDistalOver.base hA₀_inv hA₀_cg⟩ step
  have hmono : ∀ n, (chain n).1.ms ≤ (chain (n + 1)).1.ms := fun n =>
    (hstep_ex n (chain n)).choose_spec.2.1
  have hnear : ∀ (n : ℕ) (B : SubSigma Y), c5aCGDistalOver ν S A₀ B → (chain n).1.ms ≤ B.ms →
      Φ B - ((n + 1 : ℕ) : ℝ)⁻¹ < Φ (chain (n + 1)).1 := fun n B hB hle => by
    have hspec := (hstep_ex n (chain n)).choose_spec.2.2
    have hle_sup : Φ B ≤ sSup {r | ∃ B' : SubSigma Y, c5aCGDistalOver ν S A₀ B' ∧ (chain n).1.ms ≤ B'.ms ∧ Φ B' = r} :=
      le_csSup ⟨1, by rintro _ ⟨B', _, _, rfl⟩; exact hΦ_bdd B'⟩ ⟨B, hB, hle, rfl⟩
    change Φ B - ((n + 1 : ℕ) : ℝ)⁻¹ < Φ (hstep_ex n (chain n)).choose
    linarith
  let D : SubSigma Y := SubSigma.iSup fun n => (chain n).1
  have hD_dist : c5aCGDistalOver ν S A₀ D := c5aCGDistalOver.limit hmono fun n => (chain n).2
  have hD_props := c5aCGDistalOver_props hD_dist
  have hD_rwm : IsRelativelyWeaklyMixing ν S D := by
    by_contra hnot
    obtain ⟨B, hB_comp, hB_cg, f, hfB, hf2, hfD0, hfne0⟩ :=
      c5a_compact_step ν S hS D hD_props.1 hD_props.2.1 (hA₀_invs D hD_props.2.2) hnot
    have hB_dist : c5aCGDistalOver ν S A₀ B := c5aCGDistalOver.compact hD_dist hB_comp hB_cg
    have hlt : Φ D < Φ B := hΦ_strict hB_comp.2.2.1 ⟨f, hfB, hf2, hfD0, hfne0⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (Φ B - Φ D)⁻¹
    have hinv_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < Φ B - Φ D := by
      have hpos : 0 < Φ B - Φ D := sub_pos.mpr hlt
      rw [inv_lt_comm₀ (by positivity) hpos]
      exact hn.trans (by push_cast; linarith)
    have h1 := hnear n B hB_dist ((le_iSup (fun m => (chain m).1.ms) n).trans hB_comp.2.2.1)
    have h2 : Φ (chain (n + 1)).1 ≤ Φ D := hΦ_mono (le_iSup (fun m => (chain m).1.ms) (n + 1))
    linarith
  exact ⟨A₀, D, hA₀_le, hD_dist, hD_rwm⟩

/-! ### Disintegration of the global distal tower and RWM onto ergodic components of `S^c` -/

private lemma c5a_cg_piSystem {Y : Type*} [MeasurableSpace Y] (A : SubSigma Y) (hAcg : c5aIsCG A) :
    ∃ P : Set (Set Y), P.Countable ∧ IsPiSystem P ∧ Set.univ ∈ P ∧
      (∀ s ∈ P, MeasurableSet[A.ms] s) ∧ A.ms = MeasurableSpace.generateFrom P := by
  obtain ⟨G, _, hG⟩ := hAcg
  let P : Set (Set Y) := Set.range fun S : Finset ℕ => ⋂ n ∈ S, G n
  refine ⟨P, Set.countable_range _, ?_, ⟨∅, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ _
    refine ⟨S₁ ∪ S₂, ?_⟩
    ext y; simp [or_imp, forall_and]
  · rintro _ ⟨S, rfl⟩
    refine MeasurableSet.biInter S.countable_toSet fun n _ => ?_
    rw [hG]; exact MeasurableSpace.measurableSet_generateFrom ⟨n, rfl⟩
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [hG]; refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{n}, by simp⟩
    · rintro _ ⟨S, rfl⟩
      refine MeasurableSet.biInter S.countable_toSet fun n _ => ?_
      rw [hG]; exact MeasurableSpace.measurableSet_generateFrom ⟨n, rfl⟩

private lemma c5a_inv_factor_intIter {Y : Type*} [MeasurableSpace Y]
    {S : Y ≃ᵐ Y} {A : SubSigma Y} (hA : IsInvFactor S A) (c : ℤ) :
    IsInvFactor (intIterEquiv S c) A := by
  have hS_inv : MeasurableSpace.comap S A.ms = A.ms := hA
  have hSsymm_inv : MeasurableSpace.comap S.symm A.ms = A.ms := by
    calc MeasurableSpace.comap S.symm A.ms
        = MeasurableSpace.comap S.symm (MeasurableSpace.comap S A.ms) := by rw [hS_inv]
      _ = MeasurableSpace.comap (S ∘ S.symm) A.ms := MeasurableSpace.comap_comp
      _ = A.ms := by have h : (S : Y → Y) ∘ S.symm = id := funext S.apply_symm_apply; rw [h, MeasurableSpace.comap_id]
  induction c using Int.induction_on with
  | zero =>
    change MeasurableSpace.comap (intIter S 0) A.ms = A.ms
    have h : intIter S 0 = id := funext (intIter_zero S)
    rw [h, MeasurableSpace.comap_id]
  | succ k ih =>
    change MeasurableSpace.comap (intIter S (k + 1)) A.ms = A.ms
    have h : intIter S (k + 1) = (intIter S k) ∘ S := funext fun y => by
      simp only [Function.comp_apply]; rw [intIter_add, intIter_one]
    rw [h, ← MeasurableSpace.comap_comp]
    change MeasurableSpace.comap S (MeasurableSpace.comap (intIterEquiv S k) A.ms) = A.ms
    rw [ih, hS_inv]
  | pred k ih =>
    change MeasurableSpace.comap (intIter S (-k - 1)) A.ms = A.ms
    have h : intIter S (-k - 1) = (intIter S (-k)) ∘ S.symm := funext fun y => by
      simp only [Function.comp_apply]; rw [sub_eq_add_neg, intIter_add]
      have hm1 : intIter S (-1) y = S.symm y := by change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
      rw [hm1]
    rw [h, ← MeasurableSpace.comap_comp]
    change MeasurableSpace.comap S.symm (MeasurableSpace.comap (intIterEquiv S (-k)) A.ms) = A.ms
    rw [ih, hSsymm_inv]

private lemma c5a_stable_intIter {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A : SubSigma Y} (hA : IsInvFactor S A) {ι : Type} [Fintype ι] {e : ι → Y → ℂ}
    (h1 : c5aStable ν A S e) (h2 : c5aStable ν A S.symm e) (c : ℤ) :
    c5aStable ν A (intIterEquiv S c) e := by
  have hstep : ∀ {T₁ T₂ : Y ≃ᵐ Y}, MeasurePreserving T₂ ν ν → IsInvFactor T₂ A →
      c5aStable ν A T₁ e → c5aStable ν A T₂ e → c5aStable ν A (T₂.trans T₁) e := by
    intro T₁ T₂ hT₂ hT₂A ⟨a₁, ha₁m, ha₁⟩ ⟨a₂, ha₂m, ha₂⟩
    refine ⟨fun r s y => ∑ k, a₁ r k (T₂ y) * a₂ k s y,
      fun r s => Finset.measurable_fun_sum _ fun k _ => ((ha₁m r k).comp (c5a_inv_meas hT₂A)).mul (ha₂m k s),
      fun r => ?_⟩
    filter_upwards [hT₂.quasiMeasurePreserving.ae_eq_comp (ha₁ r), ae_all_iff.2 ha₂] with y hy1 hy2
    simp only [Function.comp_apply, MeasurableEquiv.trans_apply] at hy1 hy2 ⊢
    rw [hy1]
    simp_rw [hy2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
  induction c using Int.induction_on with
  | zero =>
    classical
    refine ⟨fun r s _ => if r = s then 1 else 0, fun _ _ => measurable_const, fun r => Eventually.of_forall fun y => ?_⟩
    change e r (intIter S 0 y) = _; rw [intIter_zero]; simp
  | succ k ih =>
    have hcomp := hstep hS hA ih h1
    obtain ⟨a, ham, ha⟩ := hcomp
    refine ⟨a, ham, fun r => (ha r).mono fun y hy => ?_⟩
    change e r (intIter S (k + 1) y) = _
    rw [intIter_add, intIter_one]
    exact hy
  | pred k ih =>
    have hSsymm_A : IsInvFactor S.symm A := by
      have := c5a_inv_factor_intIter hA (-1)
      have heq : (intIterEquiv S (-1) : Y → Y) = S.symm := funext fun y => by
        change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
      change MeasurableSpace.comap (intIterEquiv S (-1)) A.ms = A.ms at this
      rwa [heq] at this
    have hcomp := hstep (hS.symm S) hSsymm_A ih h2
    obtain ⟨a, ham, ha⟩ := hcomp
    refine ⟨a, ham, fun r => (ha r).mono fun y hy => ?_⟩
    change e r (intIter S (-k - 1) y) = _
    rw [sub_eq_add_neg, intIter_add]
    have hm1 : intIter S (-1) y = S.symm y := by change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
    rw [hm1]; exact hy

private lemma c5a_fibre_props {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y) (hT : MeasurePreserving T ν ν) :
    let κ := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (T : Y → Y)
    (∀ᵐ y ∂ν, Ergodic T (κ y)) ∧
    (∀ {f g : Y → ℂ}, f =ᵐ[ν] g → ∀ᵐ y ∂ν, f =ᵐ[κ y] g) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Y → E}, Integrable f ν →
      (∀ᵐ y ∂ν, Integrable f (κ y)) ∧
      (∀ᵐ y ∂ν, ∫ z, f z ∂(κ y) = (ν[f | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)]) y) ∧
      ∫ y, (∫ z, f z ∂(κ y)) ∂ν = ∫ y, f y ∂ν) ∧
    (∀ g : Y → ℂ, MemLp g ⊤ ν →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ => g (T^[n] y))) atTop (𝓝 (∫ z, g z ∂(κ y)))) := by
  intro κ
  haveI : IsMarkovKernel κ := inferInstance
  have hErg : ∀ᵐ y ∂ν, Ergodic T (κ y) := by
    obtain ⟨P, hPc, hPpi, hPm, hPgen⟩ :=
      CantorSzemeredi.Proof.ErgodicDecomp.exists_countable_piSystem Y
    have hall : ∀ᵐ y ∂ν, ∀ G ∈ P, ∀ s, MeasurableSet s → T ⁻¹' s = s →
        κ y (s ∩ G) = κ y s * κ y G := by
      rw [ae_ball_iff hPc]
      exact fun G hG => CantorSzemeredi.Proof.ErgodicDecomp.ae_fibre_inter_mul hT (hPm G hG)
    filter_upwards [hall, CantorSzemeredi.Proof.ErgodicDecomp.ae_map_fibre hT] with y hy hinv
    haveI : IsProbabilityMeasure (κ y) := inferInstance
    refine Ergodic.of_preimage_eq ⟨hT.measurable, hinv⟩ fun s hs hsT => ?_
    have hext : (κ y).restrict s = (κ y s) • κ y := by
      refine ext_of_generate_finite P hPgen hPpi ?_ (by simp)
      intro G hG
      rw [Measure.restrict_apply (hPm G hG), Measure.smul_apply, smul_eq_mul, Set.inter_comm,
        hy G hG s hs hsT, mul_comm]
    have h2 : κ y s = κ y s * κ y s := by
      have := congrArg (fun m => m s) hext
      simpa [Measure.restrict_apply hs] using this
    have h3 : κ y s = 0 ∨ κ y sᶜ = 0 := by
      by_cases h0 : κ y s = 0
      · exact Or.inl h0
      · right
        have h1 : κ y s = 1 := by
          have hr : (κ y s).toReal = (κ y s).toReal * (κ y s).toReal := by
            rw [← ENNReal.toReal_mul, ← h2]
          have hne : (κ y s).toReal ≠ 0 := by simp [ENNReal.toReal_eq_zero_iff, h0, measure_ne_top]
          have : (κ y s).toReal = 1 := by field_simp at hr; linarith
          exact (ENNReal.toReal_eq_one_iff _).1 this
        rw [measure_compl hs (measure_ne_top _ _), h1, measure_univ]; simp
    exact (Filter.eventuallyEmptyOrUniv_iff').mpr (h3.imp ae_eq_empty.mpr ae_eq_univ.mpr)
  have hsnd : (ν ⊗ₘ κ).map Prod.snd = ν := by
    change (ν ⊗ₘ κ).snd = ν; rw [Measure.snd_compProd]
    refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    exact (CantorSzemeredi.Proof.ErgodicDecomp.lintegral_fibre ν T hs).symm
  have hmp_snd : MeasurePreserving Prod.snd (ν ⊗ₘ κ) ν := ⟨measurable_snd, hsnd⟩
  have hae : ∀ {f g : Y → ℂ}, f =ᵐ[ν] g → ∀ᵐ y ∂ν, f =ᵐ[κ y] g := fun hfg =>
    Measure.ae_ae_of_ae_compProd (hmp_snd.quasiMeasurePreserving.ae_eq_comp hfg)
  have hint_all : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Y → E}, Integrable f ν →
      (∀ᵐ y ∂ν, Integrable f (κ y)) ∧
      (∀ᵐ y ∂ν, ∫ z, f z ∂(κ y) = (ν[f | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)]) y) ∧
      ∫ y, (∫ z, f z ∂(κ y)) ∂ν = ∫ y, f y ∂ν := by
    intro E _ _ _ f hf
    have hcp : Integrable (fun p : Y × Y => f p.2) (ν ⊗ₘ κ) := hmp_snd.integrable_comp_of_integrable hf
    have hfib : ∀ᵐ y ∂ν, Integrable f (κ y) := ((Measure.integrable_compProd_iff hcp.aestronglyMeasurable).mp hcp).1
    have hce : ∀ᵐ y ∂ν, ∫ z, f z ∂(κ y) = (ν[f | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)]) y := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν)
        (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν (T : Y → Y)) hf] with y hy
      rw [hy, CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply]
    refine ⟨hfib, hce, (integral_congr_ae hce).trans (integral_condExp (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T))⟩
  have hbirk : ∀ g : Y → ℂ, MemLp g ⊤ ν →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ => g (T^[n] y))) atTop (𝓝 (∫ z, g z ∂(κ y))) := by
    intro g hg
    have hint : Integrable g ν := hg.integrable le_top
    have hreal_ce : ∀ h : Y → ℝ, Integrable h ν →
        ν[h | StatLean.TimeSeries.invariantSigma (T : Y → Y)] =ᵐ[ν]
          ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)] := by
      intro h hh
      have hle_sig : StatLean.TimeSeries.invariantSigma (T : Y → Y) ≤
          CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y) := fun s ⟨hsm, hsT⟩ =>
        ⟨hsm, by rw [hsT]⟩
      have hce_inv : (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)]) ∘ T =ᵐ[ν]
          ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)] :=
        CantorSzemeredi.Proof.ErgodicDecomp.ae_comp_eq_of_measurable_aeInv
          (stronglyMeasurable_condExp (μ := ν) (m := CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T) (f := h)).measurable
      -- Strictly `T`-invariant representative
      let fm := (stronglyMeasurable_condExp (μ := ν) (m := CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T) (f := h))
      have hfm_m : Measurable (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) :=
        (fm.mono (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T)).measurable
      have hiter_inv : ∀ n : ℤ, (fun y => (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) (intIter T n y)) =ᵐ[ν]
          ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T] := fun n => by
        induction n using Int.induction_on with
        | zero => simp [intIter_zero]
        | succ k ih =>
          filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp ih, hce_inv] with y h1 h2
          simp only [Function.comp_apply] at h1 h2 ⊢; rw [intIter_add, intIter_one, h1, h2]
        | pred k ih =>
          filter_upwards [(hT.symm T).quasiMeasurePreserving.ae_eq_comp ih,
            (hT.symm T).quasiMeasurePreserving.ae_eq_comp hce_inv] with y h1 h2
          simp only [Function.comp_apply, T.apply_symm_apply] at h1 h2 ⊢
          have hm1 : intIter T (-1) y = T.symm y := by change (T.toEquiv ^ (-1 : ℤ)) y = T.symm y; simp
          rw [sub_eq_add_neg, intIter_add, hm1, h1, ← h2]
      let InvSet : Set Y := {y | ∀ n : ℤ, (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) (intIter T n y) =
        (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) y}
      have hInv_m : MeasurableSet InvSet := by
        have hEq : InvSet = ⋂ n : ℤ, {y | ((ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) ∘ intIter T n) y =
            (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) y} := by ext y; simp [InvSet]
        rw [hEq]
        exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hfm_m.comp (measurable_intIter T n)) hfm_m
      have hInv_T : T ⁻¹' InvSet = InvSet := by
        ext y; simp only [Set.mem_preimage, InvSet, Set.mem_ofPred_eq]
        constructor
        · intro h' n
          have h1 := h' (n - 1); have h2 := h' (-1)
          rw [← intIter_one T, ← intIter_add, sub_add_cancel] at h1
          have hm1 : intIter T (-1) (T y) = y := by change (T.toEquiv ^ (-1 : ℤ)) (T y) = y; simp
          rw [hm1] at h2; exact h1.trans h2.symm
        · intro h' n
          have h1 := h' (n + 1); have h2 := h' 1
          rw [intIter_add, intIter_one] at h1; rw [intIter_one] at h2
          exact h1.trans h2.symm
      have hInv_asm : AEStronglyMeasurable[StatLean.TimeSeries.invariantSigma (T : Y → Y)]
          (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) ν := by
        let g' : Y → ℝ := InvSet.indicator (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T])
        have hg'_m : Measurable[StatLean.TimeSeries.invariantSigma (T : Y → Y)] g' := by
          intro s hs
          refine ⟨(hfm_m.indicator hInv_m) hs, ?_⟩
          ext y; simp only [Set.mem_preimage, g']
          have hmem : T y ∈ InvSet ↔ y ∈ InvSet := by change y ∈ T ⁻¹' InvSet ↔ y ∈ InvSet; rw [hInv_T]
          by_cases hy : y ∈ InvSet
          · have hyT : T y ∈ InvSet := hmem.mpr hy
            have heq : (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) (T y) =
                (ν[h | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν T]) y := by simpa [intIter_one] using hy 1
            simp [hy, hyT, heq]
          · have hyT : T y ∉ InvSet := mt hmem.mp hy; simp [hy, hyT]
        refine ⟨g', hg'_m.stronglyMeasurable, ?_⟩
        filter_upwards [ae_all_iff.2 hiter_inv] with y hy
        dsimp only [g']; rw [Set.indicator_of_mem (show y ∈ InvSet from hy)]
      exact (ae_eq_condExp_of_forall_setIntegral_eq (le_trans hle_sig (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T))
        hh (fun _ _ _ => integrable_condExp.integrableOn)
        (fun s hs _ => setIntegral_condExp (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T) hh (hle_sig s hs))
        hInv_asm).symm
    have h1 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hT hT.measurable hint.re
    have h2 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hT hT.measurable hint.im
    have hre_k := condExp_ae_eq_integral_condExpKernel (μ := ν)
      (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T) hint.re
    have him_k := condExp_ae_eq_integral_condExpKernel (μ := ν)
      (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T) hint.im
    filter_upwards [h1, h2, hreal_ce _ hint.re, hreal_ce _ hint.im, hre_k, him_k, (hint_all hint).1]
      with y hy1 hy2 hce1 hce2 hk1 hk2 hfib_int
    rw [hce1, hk1, ← CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply] at hy1
    rw [hce2, hk2, ← CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply] at hy2
    have hcomb := ((Complex.continuous_ofReal.tendsto _).comp hy1).add
      (((Complex.continuous_ofReal.tendsto _).comp hy2).mul_const Complex.I)
    have hInt : ((∫ z, (g z).re ∂(κ y) : ℝ) : ℂ) + ((∫ z, (g z).im ∂(κ y) : ℝ) : ℂ) * Complex.I =
        ∫ z, g z ∂(κ y) := by
      have hr : ∫ z, (g z).re ∂(κ y) = (∫ z, g z ∂(κ y)).re := Complex.reCLM.integral_comp_comm hfib_int
      have hi : ∫ z, (g z).im ∂(κ y) = (∫ z, g z ∂(κ y)).im := Complex.imCLM.integral_comp_comm hfib_int
      rw [hr, hi]; exact Complex.re_add_im _
    change Tendsto _ atTop (𝓝 (((∫ z, (g z).re ∂(κ y) : ℝ) : ℂ) + ((∫ z, (g z).im ∂(κ y) : ℝ) : ℂ) * Complex.I)) at hcomb
    rw [hInt] at hcomb
    exact hcomb.congr fun N => c5a_cesaro_birkhoff T g N y
  exact ⟨hErg, hae, hint_all, hbirk⟩

private lemma c5a_sq_snd {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (m : SubSigma Y) {A : Set Y}
    (hA : MeasurableSet A) : relIndepSquare ν m.ms m.le (Prod.snd ⁻¹' A) = ν A := by
  let κ : @Kernel Y Y m.ms mY := @condExpKernel Y mY _ ν _ m.ms
  have hκ_markov : @IsMarkovKernel Y Y m.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y m.ms mY _ ν _
  have h1 : (κ ∘ₘ ν.trim m.le) A = ν A := by
    rw [@condExpKernel_comp_trim Y m.ms mY _ ν _ m.le]
  rw [← h1]
  change ((κ ×ₖ κ) ∘ₘ (ν.trim m.le)) (Prod.snd ⁻¹' A) = _
  rw [@Measure.bind_apply Y (Y × Y) m.ms (mY.prod mY) _ _ _ (measurable_snd hA) (Kernel.aemeasurable _),
    @Measure.bind_apply Y Y m.ms mY _ _ _ hA (Kernel.aemeasurable _)]
  refine lintegral_congr fun y => ?_
  haveI : IsProbabilityMeasure (κ y) := hκ_markov.isProbabilityMeasure y
  rw [← Set.univ_prod, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]

private lemma c5a_inv_le_of_rwm {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y)
    (D : SubSigma Y) (hD_rwm : IsRelativelyWeaklyMixing ν T D)
    (F : Set Y) (hF : MeasurableSet[CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)] F) :
    ∃ g : Y → ℂ, Measurable[D.ms] g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ F.indicator (fun _ => (1 : ℂ)) =ᵐ[ν] g := by
  obtain ⟨hFm, hFT⟩ := hF
  haveI : IsProbabilityMeasure (relIndepSquare ν D.ms D.le) := relIndepSquare_isProbabilityMeasure ν D.ms D.le
  have hmp_snd : MeasurePreserving Prod.snd (relIndepSquare ν D.ms D.le) ν :=
    ⟨measurable_snd, Measure.ext fun s hs => by
      rw [Measure.map_apply measurable_snd hs]; exact c5a_sq_snd ν D hs⟩
  let H : Y × Y → ℂ := fun p => F.indicator (fun _ => (1 : ℂ)) p.2
  have hH2 : MemLp H 2 (relIndepSquare ν D.ms D.le) :=
    (memLp_top_of_bound ((measurable_const.indicator hFm).comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by change ‖F.indicator (fun _ => (1 : ℂ)) p.2‖ ≤ 1; by_cases hp : p.2 ∈ F <;> simp [hp])).mono_exponent le_top
  have hHinv : (fun p => H (T p.1, T p.2)) =ᵐ[relIndepSquare ν D.ms D.le] H := by
    have hF_ae : (fun y => F.indicator (fun _ => (1 : ℂ)) (T y)) =ᵐ[ν] F.indicator (fun _ => (1 : ℂ)) := by
      have h1 : ∀ᵐ y ∂ν, (T y ∈ F ↔ y ∈ F) := by
        have hFT' : ∀ᵐ y ∂ν, (y ∈ T ⁻¹' F) = (y ∈ F) := hFT
        exact hFT'.mono fun y hy => by simpa [Set.mem_preimage] using hy
      filter_upwards [h1] with y hy
      by_cases hyF : y ∈ F
      · simp [hyF, hy.mpr hyF]
      · simp [hyF, mt hy.mp hyF]
    have hcomp := hmp_snd.quasiMeasurePreserving.ae_eq_comp hF_ae
    exact hcomp.mono fun p hp => hp
  obtain ⟨g₀, hg₀m, hg₀_ae⟩ := hD_rwm.2 H hH2 hHinv
  have hg₀_fib : (fun p : Y × Y => g₀ p.1) =ᵐ[relIndepSquare ν D.ms D.le] fun p => g₀ p.2 := by
    rw [Filter.EventuallyEq, ae_iff, c5a_relIndepSquare_eq_compProd ν D]
    have hsetm : MeasurableSet {p : Y × Y | g₀ p.1 ≠ g₀ p.2} :=
      (measurableSet_eq_fun ((hg₀m.mono D.le le_rfl).comp measurable_fst)
        ((hg₀m.mono D.le le_rfl).comp measurable_snd)).compl
    rw [Measure.compProd_apply hsetm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [c5a_condExpKernel_fiber_const ν D g₀ hg₀m] with y hy
    exact ae_iff.mp (hy.mono fun y' hy' => hy'.symm)
  have hFg₀ : F.indicator (fun _ => (1 : ℂ)) =ᵐ[ν] g₀ := by
    have h1 : (fun p : Y × Y => F.indicator (fun _ => (1 : ℂ)) p.2) =ᵐ[relIndepSquare ν D.ms D.le] fun p => g₀ p.2 :=
      hg₀_ae.trans hg₀_fib
    rw [Filter.EventuallyEq, ae_iff] at h1 ⊢
    have hsetm : MeasurableSet {y : Y | ¬ F.indicator (fun _ => (1 : ℂ)) y = g₀ y} :=
      (measurableSet_eq_fun (measurable_const.indicator hFm) (hg₀m.mono D.le le_rfl)).compl
    have hpre := hmp_snd.measure_preimage hsetm.nullMeasurableSet
    rw [← hpre]; exact h1
  let g : Y → ℂ := fun y => if ‖g₀ y‖ ≤ 1 then g₀ y else 0
  have hgm : Measurable[D.ms] g := by
    letI : MeasurableSpace Y := D.ms
    exact Measurable.ite (measurableSet_le hg₀m.norm measurable_const) hg₀m measurable_const
  refine ⟨g, hgm, fun y => by dsimp only [g]; split_ifs with h; exact h; simp, ?_⟩
  filter_upwards [hFg₀] with y hy
  have hnorm : ‖g₀ y‖ ≤ 1 := by rw [← hy]; by_cases hyF : y ∈ F <;> simp [hyF]
  by_cases h : ‖g₀ y‖ ≤ 1
  · simp [g, h, hy]
  · exact absurd hnorm h

private lemma c5a_condExp_ergodic_comp {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y) (hT : MeasurePreserving T ν ν)
    (D : SubSigma Y) (hD_cg : c5aIsCG D) (hD_rwm : IsRelativelyWeaklyMixing ν T D)
    (f : Y → ℂ) (hf : MemLp f ⊤ ν) :
    let κ := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (T : Y → Y)
    ∀ᵐ y ∂ν, (κ y)[f | D.ms] =ᵐ[κ y] ν[f | D.ms] := by
  intro κ
  haveI : IsMarkovKernel κ := inferInstance
  have haeInv_D := c5a_inv_le_of_rwm ν T D hD_rwm
  -- Step 2: Test against countable pi-system `P_D` generating `D.ms`
  obtain ⟨PD, hPDc, hPDpi, hPDuniv, hPDm, hPDgen⟩ := c5a_cg_piSystem D hD_cg
  obtain ⟨_, _, hfib_int, _⟩ := c5a_fibre_props ν T hT
  have hf_int : Integrable f ν := hf.integrable le_top
  have hfD_int : Integrable (ν[f | D.ms]) ν := integrable_condExp
  have hdiff_int : Integrable (fun z => f z - (ν[f | D.ms]) z) ν := hf_int.sub hfD_int
  have hE_zero : ∀ E ∈ PD, ∀ᵐ y ∂ν, ∫ z in E, (f z - (ν[f | D.ms]) z) ∂(κ y) = 0 := by
    intro E hEP
    have hEm : MeasurableSet[D.ms] E := hPDm E hEP
    have hEm' : MeasurableSet E := D.le E hEm
    have hind_int : Integrable (E.indicator (fun z => f z - (ν[f | D.ms]) z)) ν := hdiff_int.indicator hEm'
    have hce0 : ν[E.indicator (fun z => f z - (ν[f | D.ms]) z) |
        CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (T : Y → Y)] =ᵐ[ν] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T)
        hind_int (fun _ _ _ => integrableOn_zero) (fun F hF _ => ?_) aestronglyMeasurable_zero).symm
      rw [integral_zero Y ℂ]
      obtain ⟨g, hgm, hgb, hFg⟩ := haeInv_D F hF
      have hFm : MeasurableSet F := CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν T F hF
      have heq1 : ∫ z in F, E.indicator (fun z => f z - (ν[f | D.ms]) z) z ∂ν =
          ∫ z, (g z * E.indicator (fun _ => (1 : ℂ)) z) * (f z - (ν[f | D.ms]) z) ∂ν := by
        rw [← integral_indicator hFm]
        refine integral_congr_ae (hFg.mono fun z hz => ?_)
        by_cases hzF : z ∈ F <;> by_cases hzE : z ∈ E <;> simp [hzF, hzE, ← hz]
      rw [heq1]
      let ψ : Y → ℂ := fun z => g z * E.indicator (fun _ => (1 : ℂ)) z
      have hψm : Measurable[D.ms] ψ := hgm.mul (measurable_const.indicator hEm)
      have hψb : ∀ z, ‖ψ z‖ ≤ 1 := fun z => by
        dsimp only [ψ]; by_cases hzE : z ∈ E
        · simp [hzE, hgb z]
        · simp [hzE]
      have hψf_int : Integrable (fun z => ψ z * f z) ν :=
        hf_int.norm.mono' ((hψm.mono D.le le_rfl).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
          (Eventually.of_forall fun z => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hψb z) (norm_nonneg _)).trans_eq (one_mul _))
      have hψfD_int : Integrable (fun z => ψ z * (ν[f | D.ms]) z) ν :=
        hfD_int.norm.mono' ((hψm.mono D.le le_rfl).aestronglyMeasurable.mul (stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable)
          (Eventually.of_forall fun z => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hψb z) (norm_nonneg _)).trans_eq (one_mul _))
      have hsub_eq : (fun z => ψ z * (f z - (ν[f | D.ms]) z)) = fun z => ψ z * f z - ψ z * (ν[f | D.ms]) z :=
        funext fun z => mul_sub _ _ _
      rw [hsub_eq, integral_sub hψf_int hψfD_int]
      have hce_mul := c5a_condExp_mul_left ν D hψm.stronglyMeasurable hψf_int hf_int
      have hI : ∫ z, ψ z * f z ∂ν = ∫ z, ψ z * (ν[f | D.ms]) z ∂ν := by
        rw [← integral_condExp D.le (f := fun z => ψ z * f z)]
        exact integral_congr_ae hce_mul
      rw [hI, sub_self]
    filter_upwards [(hfib_int hind_int).2.1, hce0] with y h1 h2
    rw [← integral_indicator hEm', h1, h2]; rfl
  filter_upwards [(hfib_int hf_int).1, (hfib_int hfD_int).1, (ae_ball_iff hPDc).mpr hE_zero]
    with y hyf hyfD hyPD
  haveI : IsProbabilityMeasure (κ y) := inferInstance
  have hdiff_y : Integrable (fun z => f z - (ν[f | D.ms]) z) (κ y) := hyf.sub hyfD
  have hall_D : ∀ E, MeasurableSet[D.ms] E → ∫ z in E, (f z - (ν[f | D.ms]) z) ∂(κ y) = 0 := by
    intro E hE
    refine @MeasurableSpace.induction_on_inter Y D.ms
      (fun E _ => ∫ z in E, (f z - (ν[f | D.ms]) z) ∂(κ y) = 0)
      PD hPDgen hPDpi (by simp) hyPD ?_ ?_ E hE
    · intro t ht iht
      have hadd := integral_add_compl (D.le t ht) hdiff_y
      rw [iht, zero_add] at hadd
      rw [hadd, ← setIntegral_univ, hyPD Set.univ hPDuniv]
    · intro fs hd hfm ihf
      rw [integral_iUnion (fun i => D.le _ (hfm i)) hd hdiff_y.integrableOn]
      simp [ihf]
  refine (ae_eq_condExp_of_forall_setIntegral_eq D.le hyf (fun _ _ _ => hyfD.integrableOn) (fun E hE _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have h0 := hall_D E hE
  rw [integral_sub hyf.integrableOn hyfD.integrableOn] at h0
  exact (sub_eq_zero.mp h0).symm

private lemma c5a_compact_of_piSystem_dense {Y : Type*} [mY : MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (T : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (A B : SubSigma Y) (hA : IsInvFactor T A) (hB : IsInvFactor T B) (hAB : A.ms ≤ B.ms)
    (P : Set (Set Y)) (hPgen : B.ms = MeasurableSpace.generateFrom P) (hPpi : IsPiSystem P)
    (hPuniv : Set.univ ∈ P) (hPm : ∀ s ∈ P, MeasurableSet[B.ms] s)
    (hdense : ∀ s (hs : s ∈ P),
      (memLp_indicator_const 2 (B.le s (hPm s hs)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ s))).toLp _ ∈
        closure ({x : Lp ℂ 2 μ | c5aGood μ T A B (x : Y → ℂ)})) :
    IsCompactExtension μ T A B := by
  let GoodSet : Set (Lp ℂ 2 μ) := {x | c5aGood μ T A B (x : Y → ℂ)}
  have hGood_add : ∀ {x y : Lp ℂ 2 μ}, x ∈ GoodSet → y ∈ GoodSet → x + y ∈ GoodSet := fun hx hy =>
    (hx.add hy).congr (Lp.coeFn_add _ _).symm
  have hGood_cl_add : ∀ {x y : Lp ℂ 2 μ}, x ∈ closure GoodSet → y ∈ closure GoodSet → x + y ∈ closure GoodSet := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢; intro ε hε
    obtain ⟨x', hx', hdx⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨y', hy', hdy⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨x' + y', hGood_add hx' hy', ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have e1 : x + y - (x' + y') = (x - x') + (y - y') := by abel
    rw [e1]; linarith [norm_add_le (x - x') (y - y')]
  have hGood_cl_smul : ∀ (a : ℂ) {x : Lp ℂ 2 μ}, x ∈ closure GoodSet → a • x ∈ closure GoodSet := by
    intro a x hx
    have hsm : ∀ y ∈ GoodSet, a • y ∈ GoodSet := fun y ⟨ι, _, e', he', h1, h2, hy1, hy2, c, hc, hyc⟩ =>
      ⟨ι, inferInstance, e', he', h1, h2, (hy1.const_mul a).congr (Lp.coeFn_smul a y).symm,
        (hy2.const_mul a).ae_eq (Lp.coeFn_smul a y).symm, fun r z => a * c r z, fun r => measurable_const.mul (hc r),
        (Lp.coeFn_smul a y).trans (hyc.mono fun z hz => by simp [hz, Finset.mul_sum, mul_assoc])⟩
    have himg : (fun y : Lp ℂ 2 μ => a • y) '' GoodSet ⊆ GoodSet := by rintro _ ⟨y, hy, rfl⟩; exact hsm y hy
    exact (closure_mono himg) (image_closure_subset_closure_image (continuous_const_smul a) ⟨x, hx, rfl⟩)
  have hB_ind : ∀ (s : Set Y) (hs : MeasurableSet[B.ms] s) (c : ℂ),
      (memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c (Or.inr (measure_ne_top μ s))).toLp _ ∈
        closure GoodSet := by
    intro s hs
    refine @MeasurableSpace.induction_on_inter Y B.ms
      (fun s hs => ∀ c : ℂ, (memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c
        (Or.inr (measure_ne_top μ s))).toLp _ ∈ closure GoodSet)
      P hPgen hPpi ?_ ?_ ?_ ?_ s hs
    · intro c
      have h0m := memLp_indicator_const 2 (B.le ∅ (@MeasurableSet.empty Y B.ms)).nullMeasurableSet c (Or.inr (measure_ne_top μ ∅))
      have h0 : h0m.toLp _ = (0 : Lp ℂ 2 μ) := by
        ext1; filter_upwards [h0m.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with y h1 h2; rw [h1, h2]; simp
      rw [h0]; exact subset_closure ((c5aGoodBdd_to_good (c5aGoodBdd_smul 0 (c5aGoodBdd_one μ T A B))).congr
        ((Lp.coeFn_zero ℂ 2 μ).symm.mono fun y hy => by simp))
    · intro V hV c
      have h1m := memLp_indicator_const 2 (B.le V (hPm V hV)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ V))
      have hcm := memLp_indicator_const 2 (B.le V (hPm V hV)).nullMeasurableSet c (Or.inr (measure_ne_top μ V))
      have heq : hcm.toLp _ = c • h1m.toLp _ := by
        ext1; filter_upwards [hcm.coeFn_toLp, Lp.coeFn_smul c (h1m.toLp _), h1m.coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; by_cases hy : y ∈ V <;> simp [hy]
      rw [heq]; exact hGood_cl_smul c (hdense V hV)
    · intro t ht iht c
      have h1m := memLp_indicator_const 2 (B.le tᶜ ht.compl).nullMeasurableSet c (Or.inr (measure_ne_top μ tᶜ))
      have h2m := memLp_indicator_const 2 (B.le Set.univ (@MeasurableSet.univ Y B.ms)).nullMeasurableSet c (Or.inr (measure_ne_top μ Set.univ))
      have h3m := memLp_indicator_const 2 (B.le t ht).nullMeasurableSet (-c) (Or.inr (measure_ne_top μ t))
      have heq : h1m.toLp _ = h2m.toLp _ + h3m.toLp _ := by
        ext1; filter_upwards [h1m.coeFn_toLp, Lp.coeFn_add (h2m.toLp _) (h3m.toLp _),
          h2m.coeFn_toLp, h3m.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; by_cases hy : y ∈ t <;> simp [hy]
      rw [heq]
      have huniv_c : h2m.toLp _ ∈ closure GoodSet := by
        have h1u := memLp_indicator_const 2 (B.le Set.univ (hPm Set.univ hPuniv)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ Set.univ))
        have heq2 : h2m.toLp _ = c • h1u.toLp _ := by
          ext1; filter_upwards [h2m.coeFn_toLp, Lp.coeFn_smul c (h1u.toLp _), h1u.coeFn_toLp] with y h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; simp
        rw [heq2]; exact hGood_cl_smul c (hdense Set.univ hPuniv)
      exact hGood_cl_add huniv_c (iht (-c))
    · intro fs hd hfm ihf c
      have hfin : ∀ n : ℕ, (memLp_indicator_const 2
          (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k)).nullMeasurableSet c
          (Or.inr (measure_ne_top μ _))).toLp _ ∈ closure GoodSet := by
        intro n; induction n with
        | zero =>
          have h0m := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < 0) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))
          have h0 : h0m.toLp _ = (0 : Lp ℂ 2 μ) := by
            ext1; filter_upwards [h0m.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with y h1 h2; rw [h1, h2]; simp
          rw [h0]; exact subset_closure ((c5aGoodBdd_to_good (c5aGoodBdd_smul 0 (c5aGoodBdd_one μ T A B))).congr
            ((Lp.coeFn_zero ℂ 2 μ).symm.mono fun y hy => by simp))
        | succ n ih =>
          have hdj : Disjoint (⋃ k < n, fs k) (fs n) :=
            Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
          have hm1 := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n + 1) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))
          have hm2 := memLp_indicator_const 2
            (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k)).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))
          have hm3 := memLp_indicator_const 2 (B.le _ (hfm n)).nullMeasurableSet c (Or.inr (measure_ne_top μ _))
          have heq : hm1.toLp _ = hm2.toLp _ + hm3.toLp _ := by
            ext1; filter_upwards [hm1.coeFn_toLp, Lp.coeFn_add (hm2.toLp _) (hm3.toLp _),
              hm2.coeFn_toLp, hm3.coeFn_toLp] with y h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, h3, h4]
            have hbi := congrFun (Set.indicator_union_of_disjoint hdj (fun _ => c)) y
            rw [← Set.biUnion_lt_succ] at hbi; exact hbi
          rw [heq]; exact hGood_cl_add ih (ihf n c)
      rw [← closure_closure (s := GoodSet), Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2) ENNReal.ofNat_ne_top c
        (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
      have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, fs i) \ ⋃ k < n, fs k) := fun n =>
        (B.le _ (MeasurableSet.iUnion hfm)).diff
          (B.le _ (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k))
      have hanti : Antitone fun n : ℕ => (⋃ i, fs i) \ ⋃ k < n, fs k := fun m n hmn =>
        Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
          Set.subset_iUnion₂ (s := fun k (_ : k < n) => fs k) k (lt_of_lt_of_le hk hmn))
      have hinter : ⋂ n : ℕ, ((⋃ i, fs i) \ ⋃ k < n, fs k) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => by
          have h1 := Set.mem_iInter.1 hy
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
          exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
      have hlim : Tendsto (fun n : ℕ => μ ((⋃ i, fs i) \ ⋃ k < n, fs k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hRm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
      refine ⟨_, hfin n, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsub : ((⋃ i, fs i).indicator fun _ => c) - ((⋃ k < n, fs k).indicator fun _ => c) =
          ((⋃ i, fs i) \ ⋃ k < n, fs k).indicator fun _ => c := by
        funext y
        by_cases h2 : y ∈ ⋃ k < n, fs k
        · have h3 : y ∈ ⋃ i, fs i := by obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
          simp [h2, h3]
        · by_cases h3 : y ∈ ⋃ i, fs i
          · have h4 : y ∈ (⋃ i, fs i) \ ⋃ k < n, fs k := ⟨h3, h2⟩
            simp [h2, h3, h4]
          · simp [h2, h3, show y ∉ (⋃ i, fs i) \ ⋃ k < n, fs k from fun h => h3 h.1]
      rw [hsub]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_lt
        (half_lt_self hε)
  refine ⟨hA, hB, hAB, fun f hfB hf2 ε hε => ?_⟩
  obtain ⟨f', hf'B, hff'⟩ := hfB
  have hf'2 : MemLp f' 2 (μ.trim B.le) := by
    rw [memLp_iff, eLpNorm_trim B.le hf'B]
    exact hf2.ae_eq hff'
  have key := @MemLp.induction_dense Y ℂ B.ms _ 2 (μ.trim B.le) ENNReal.ofNat_ne_top
    (fun g => ∃ hg : MemLp g 2 μ, hg.toLp g ∈ closure GoodSet ∧ StronglyMeasurable[B.ms] g)
    (by
      intro c s hs _ δ _
      refine ⟨s.indicator fun _ => c, by simp,
        memLp_indicator_const 2 (B.le s hs).nullMeasurableSet c (Or.inr (measure_ne_top μ s)),
        hB_ind s hs c, stronglyMeasurable_const.indicator hs⟩)
    (fun u v ⟨hu, huC, huB⟩ ⟨hv, hvC, hvB⟩ => ⟨hu.add hv, by
      have heq : (hu.add hv).toLp (u + v) = hu.toLp u + hv.toLp v := by
        ext1; filter_upwards [(hu.add hv).coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
          hu.coeFn_toLp, hv.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      rw [heq]; exact hGood_cl_add huC hvC, huB.add hvB⟩)
    f' hf'2 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨g₀, hg₀ε, hg₀2, hg₀C, hg₀B⟩ := key
  obtain ⟨x, hxGood, hdx⟩ := Metric.mem_closure_iff.mp hg₀C (ε / 2) (half_pos hε)
  obtain ⟨ι, _, e', he', h1, h2, hxSpan⟩ := hxGood
  refine ⟨c5aSpan μ A B e', (x : Y → ℂ), c5aSpan_module hT hA hB hAB he' h1 h2, hxSpan, ?_⟩
  have h1 : (eLpNorm (f - g₀) 2 μ).toReal ≤ ε / 2 := by
    have hfg : eLpNorm (f - g₀) 2 μ = eLpNorm (f' - g₀) 2 μ :=
      eLpNorm_congr_ae (hff'.mono fun y hy => by simp [hy])
    rw [hfg, ← eLpNorm_trim B.le (hf'B.sub hg₀B)]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg₀ε
  have h2 : (eLpNorm (g₀ - (x : Y → ℂ)) 2 μ).toReal < ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def] at hdx
    have hgx : eLpNorm (g₀ - (x : Y → ℂ)) 2 μ = eLpNorm (⇑(hg₀2.toLp g₀ - x)) 2 μ :=
      eLpNorm_congr_ae (by filter_upwards [Lp.coeFn_sub (hg₀2.toLp g₀) x, hg₀2.coeFn_toLp] with y hy1 hy2
                           simp only [hy1, Pi.sub_apply, hy2])
    rwa [hgx]
  have htri : (eLpNorm (f - (x : Y → ℂ)) 2 μ).toReal ≤
      (eLpNorm (f - g₀) 2 μ).toReal + (eLpNorm (g₀ - (x : Y → ℂ)) 2 μ).toReal := by
    have hsub : f - (x : Y → ℂ) = (f - g₀) + (g₀ - (x : Y → ℂ)) := by funext y; simp
    rw [hsub]
    have hle := eLpNorm_add_le (f := f - g₀) (g := g₀ - (x : Y → ℂ)) (p := 2) (μ := μ) one_le_two
    have hf1 : eLpNorm (f - g₀) 2 μ ≠ ⊤ := (hf2.sub hg₀2).eLpNorm_lt_top.ne
    have hf2' : eLpNorm (g₀ - (x : Y → ℂ)) 2 μ ≠ ⊤ := (hg₀2.sub (Lp.memLp x)).eLpNorm_lt_top.ne
    exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf1, hf2'⟩) hle)
      (ENNReal.add_ne_top.mpr ⟨hf1, hf2'⟩)).mpr hle).trans_eq (ENNReal.toReal_add hf1 hf2')
  linarith

private lemma c5a_distal_ergodic_comp {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A₀ B : SubSigma Y) (hA₀_le : A₀.ms ≤ MeasurableSpace.invariants (S : Y → Y))
    (hDist : c5aCGDistalOver ν S A₀ B) (c : ℤ) :
    let Sc : Y ≃ᵐ Y := intIterEquiv S c
    let κc := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (Sc : Y → Y)
    ∀ᵐ y ∂ν, IsDistalFactor (κc y) Sc B := by
  intro Sc κc
  haveI : IsMarkovKernel κc := inferInstance
  have hSc : MeasurePreserving Sc ν ν := measurePreserving_intIterEquiv S hS c
  obtain ⟨hErg, hae, hfib_int, _⟩ := c5a_fibre_props ν Sc hSc
  induction hDist with
  | base hA₀_inv _ =>
    have hA₀_Sc : IsInvFactor Sc A₀ := c5a_inv_factor_intIter hA₀_inv c
    have hA₀_le_Sc : A₀.ms ≤ MeasurableSpace.invariants (Sc : Y → Y) := fun s hs => by
      have ⟨hsm, hsS⟩ := hA₀_le s hs
      refine ⟨hsm, ?_⟩
      have hSsymm : S.symm ⁻¹' s = s := by
        ext y; change S.symm y ∈ s ↔ y ∈ s
        conv_rhs => rw [← S.apply_symm_apply y]
        exact (Set.ext_iff.mp hsS (S.symm y)).symm
      have hiter_s : ∀ k : ℤ, intIter S k ⁻¹' s = s := fun k => by
        induction k using Int.induction_on with
        | zero => ext y; simp [intIter_zero]
        | succ m ih =>
          ext y; simp only [Set.mem_preimage, intIter_add, intIter_one]
          have h1 : intIter S m (S y) ∈ s ↔ S y ∈ s := Set.ext_iff.mp ih (S y)
          exact h1.trans (Set.ext_iff.mp hsS y)
        | pred m ih =>
          ext y; simp only [Set.mem_preimage, sub_eq_add_neg, intIter_add]
          have hm1 : intIter S (-1) y = S.symm y := by change (S.toEquiv ^ (-1 : ℤ)) y = S.symm y; simp
          rw [hm1]
          have h1 : intIter S (-m) (S.symm y) ∈ s ↔ S.symm y ∈ s := Set.ext_iff.mp ih (S.symm y)
          exact h1.trans (Set.ext_iff.mp hSsymm y)
      exact hiter_s c
    filter_upwards [hErg] with y hyErg
    haveI : IsProbabilityMeasure (κc y) := inferInstance
    have hbot_inv : IsInvFactor Sc (SubSigma.bot Y) := by
      change MeasurableSpace.comap Sc ⊥ = ⊥; exact MeasurableSpace.comap_bot
    refine IsDistalOver.compact (IsDistalOver.base hbot_inv) ⟨hbot_inv, hA₀_Sc, bot_le, ?_⟩
    intro f hfA₀ hf2 ε hε
    obtain ⟨f', hf'A₀, hff'⟩ := hfA₀
    have hf'_inv : f' ∘ Sc = f' := funext fun z => by
      have hset : MeasurableSet[A₀.ms] (f' ⁻¹' {f' z}) := hf'A₀.measurable (measurableSet_singleton _)
      have hpre := (hA₀_le_Sc _ hset).2
      have hmem : Sc z ∈ f' ⁻¹' {f' z} ↔ z ∈ f' ⁻¹' {f' z} := by
        change z ∈ Sc ⁻¹' (f' ⁻¹' {f' z}) ↔ z ∈ f' ⁻¹' {f' z}; rw [hpre]
      exact hmem.mpr rfl
    have hconst_real : ∀ g : Y → ℝ, Measurable g → g ∘ Sc = g → ∃ r : ℝ, g =ᵐ[κc y] fun _ => r := by
      intro g hgm hgSc
      have h01 : ∀ q : ℚ, (κc y) {z | g z ≤ (q : ℝ)} = 0 ∨ (κc y) {z | g z ≤ (q : ℝ)}ᶜ = 0 := by
        intro q
        have hsm : MeasurableSet {z | g z ≤ (q : ℝ)} := measurableSet_le hgm measurable_const
        have hpre : Sc ⁻¹' {z | g z ≤ (q : ℝ)} = {z | g z ≤ (q : ℝ)} := by
          ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact iff_of_eq (congrArg (· ≤ (q : ℝ)) (congrFun hgSc z))
        rcases hyErg.ae_empty_or_univ hsm.nullMeasurableSet hpre.eventuallyEq with h0 | h1
        · exact Or.inl (ae_eq_empty.mp h0)
        · exact Or.inr (ae_eq_univ.mp h1)
      let S_rat : Set ℝ := {r | ∃ q : ℚ, (q : ℝ) = r ∧ (κc y) {z | g z ≤ (q : ℝ)}ᶜ = 0}
      have hS_ne : S_rat.Nonempty := by
        by_contra hempty
        have hall0 : ∀ q : ℚ, (κc y) {z | g z ≤ (q : ℝ)} = 0 := fun q =>
          (h01 q).resolve_right fun h => hempty ⟨(q : ℝ), q, rfl, h⟩
        have huniv : Set.univ = ⋃ q : ℚ, {z | g z ≤ (q : ℝ)} := by
          ext z; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
          obtain ⟨q, hq⟩ := exists_rat_gt (g z); exact ⟨q, hq.le⟩
        have h1 : (κc y) Set.univ = 0 := by
          rw [huniv]; exact measure_iUnion_null hall0
        simp at h1
      have hS_bdd : BddBelow S_rat := by
        by_contra hnb
        have hall1 : ∀ q : ℚ, (κc y) {z | g z ≤ (q : ℝ)}ᶜ = 0 := fun q => by
          have hex : ∃ r ∈ S_rat, r < (q : ℝ) := by
            by_contra h; push Not at h; exact hnb ⟨(q : ℝ), h⟩
          obtain ⟨_, ⟨q', rfl, hq'⟩, hlt⟩ := hex
          exact measure_mono_null (fun z (hz : ¬ g z ≤ (q : ℝ)) (hle : g z ≤ (q' : ℝ)) => hz (hle.trans hlt.le)) hq'
        have huniv : Set.univ = ⋃ q : ℚ, {z | g z ≤ (q : ℝ)}ᶜ := by
          ext z; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, true_iff]
          exact exists_rat_lt (g z)
        have h1 : (κc y) Set.univ = 0 := by
          rw [huniv]; exact measure_iUnion_null hall1
        simp at h1
      let r₀ : ℝ := sInf S_rat
      refine ⟨r₀, ?_⟩
      have hle_ae : ∀ᵐ z ∂(κc y), g z ≤ r₀ := by
        have hq : ∀ q : ℚ, r₀ < (q : ℝ) → ∀ᵐ z ∂(κc y), g z ≤ (q : ℝ) := fun q hq => by
          obtain ⟨_, ⟨q', rfl, hq'⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne hq
          rw [ae_iff]
          exact measure_mono_null (fun z hz => by
            simp only [Set.mem_ofPred_eq, not_le] at hz
            change ¬ g z ≤ (q' : ℝ); linarith) hq'
        have hall : ∀ᵐ z ∂(κc y), ∀ q : ℚ, r₀ < (q : ℝ) → g z ≤ (q : ℝ) :=
          ae_all_iff.2 fun q => by
            by_cases h : r₀ < (q : ℝ)
            · exact (hq q h).mono fun z hz _ => hz
            · exact Eventually.of_forall fun z h' => absurd h' h
        filter_upwards [hall] with z hz
        by_contra hgt; push Not at hgt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
        linarith [hz q hq1]
      have hge_ae : ∀ᵐ z ∂(κc y), r₀ ≤ g z := by
        have hq : ∀ q : ℚ, (q : ℝ) < r₀ → ∀ᵐ z ∂(κc y), (q : ℝ) < g z := fun q hq => by
          have hnot : (κc y) {z | g z ≤ (q : ℝ)}ᶜ ≠ 0 := fun h0 => by
            have hle : r₀ ≤ (q : ℝ) := csInf_le hS_bdd ⟨q, rfl, h0⟩
            linarith
          have h0 : (κc y) {z | g z ≤ (q : ℝ)} = 0 := (h01 q).resolve_right hnot
          rw [ae_iff]; exact measure_mono_null (fun z hz => by simpa using hz) h0
        have hall : ∀ᵐ z ∂(κc y), ∀ q : ℚ, (q : ℝ) < r₀ → (q : ℝ) < g z :=
          ae_all_iff.2 fun q => by
            by_cases h : (q : ℝ) < r₀
            · exact (hq q h).mono fun z hz _ => hz
            · exact Eventually.of_forall fun z h' => absurd h' h
        filter_upwards [hall] with z hz
        by_contra hlt; push Not at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        linarith [hz q hq2]
      filter_upwards [hle_ae, hge_ae] with z h1 h2; exact le_antisymm h1 h2
    obtain ⟨r_re, hre⟩ := hconst_real (fun z => (f' z).re) (Complex.continuous_re.measurable.comp (hf'A₀.mono A₀.le).measurable)
      (funext fun z => congrArg Complex.re (congrFun hf'_inv z))
    obtain ⟨r_im, him⟩ := hconst_real (fun z => (f' z).im) (Complex.continuous_im.measurable.comp (hf'A₀.mono A₀.le).measurable)
      (funext fun z => congrArg Complex.im (congrFun hf'_inv z))
    let c₀ : ℂ := ((r_re : ℝ) : ℂ) + ((r_im : ℝ) : ℂ) * Complex.I
    have hf_const : f =ᵐ[κc y] fun _ => c₀ := by
      filter_upwards [hff', hre, him] with z h1 h2 h3
      rw [h1]; apply Complex.ext <;> simp [c₀, h2, h3]
    refine ⟨c5aSpan (κc y) (SubSigma.bot Y) A₀ (fun _ : Unit => fun _ => (1 : ℂ)), f,
      c5aSpan_module hyErg.toMeasurePreserving hbot_inv hA₀_Sc bot_le
        (fun _ => ⟨aestronglyMeasurable_const, memLp_const 1⟩)
        ⟨fun _ _ _ => 1, fun _ _ => measurable_const, fun _ => Eventually.of_forall fun _ => by simp⟩
        ⟨fun _ _ _ => 1, fun _ _ => measurable_const, fun _ => Eventually.of_forall fun _ => by simp⟩,
      ⟨⟨f', hf'A₀, hff'⟩, hf2, fun _ _ => c₀, fun _ => measurable_const, hf_const.mono fun z hz => by simpa using hz⟩,
      by simp [hε]⟩
  | @compact A B _ hcomp hBcg ih =>
    have hA_Sc : IsInvFactor Sc A := c5a_inv_factor_intIter hcomp.1 c
    have hB_Sc : IsInvFactor Sc B := c5a_inv_factor_intIter hcomp.2.1 c
    have hAB : A.ms ≤ B.ms := hcomp.2.2.1
    obtain ⟨PB, hPBc, hPBpi, hPBuniv, hPBm, hPBgen⟩ := c5a_cg_piSystem B hBcg
    have hex_approx : ∀ (s : Set Y) (hs : s ∈ PB) (m : ℕ),
        ∃ (d : ℕ) (e : Fin d → Y → ℂ) (g : Y → ℂ),
          (∀ r, StronglyMeasurable[B.ms] (e r) ∧ MemLp (e r) 2 ν) ∧
          c5aStable ν A Sc e ∧ c5aStable ν A Sc.symm e ∧
          StronglyMeasurable[B.ms] g ∧ MemLp g 2 ν ∧
          (∃ u : Fin d → Y → ℂ, (∀ r, Measurable[A.ms] (u r)) ∧ g =ᵐ[ν] fun z => ∑ r, u r z * e r z) ∧
          ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g z‖ ^ 2 ∂ν ≤ (((4 : ℝ) ^ (m + 1))⁻¹) ^ 2 := by
      intro s hs m
      have hsm : MeasurableSet[B.ms] s := hPBm s hs
      have h1m : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 ν :=
        memLp_indicator_const 2 (B.le s hsm).nullMeasurableSet 1 (Or.inr (measure_ne_top ν s))
      obtain ⟨M, g₀, hM, hg₀M, hg₀ε⟩ := hcomp.2.2.2 (s.indicator (fun _ => (1 : ℂ)))
        (stronglyMeasurable_const.indicator hsm).aestronglyMeasurable h1m (((4 : ℝ) ^ (m + 1))⁻¹) (by positivity)
      obtain ⟨_, _, _, hM_in, hM_S, _, _, d, e₀, he₀M, hM_span⟩ := hM
      let e : Fin d → Y → ℂ := fun r => (hM_in (e₀ r) (he₀M r)).1.mk (e₀ r)
      have he_sm : ∀ r, StronglyMeasurable[B.ms] (e r) := fun r => (hM_in (e₀ r) (he₀M r)).1.stronglyMeasurable_mk
      have he_ae : ∀ r, e₀ r =ᵐ[ν] e r := fun r => (hM_in (e₀ r) (he₀M r)).1.ae_eq_mk
      have he_mem2 : ∀ r, MemLp (e r) 2 ν := fun r => (hM_in (e₀ r) (he₀M r)).2.ae_eq (he_ae r)
      have he_S : c5aStable ν A S e := by
        have hstep : ∀ r, ∃ a : Fin d → Y → ℂ, (∀ t, Measurable[A.ms] (a t)) ∧
            (e r ∘ S) =ᵐ[ν] fun z => ∑ t, a t z * e t z := fun r => by
          obtain ⟨a, ham, ha⟩ := hM_span (e₀ r ∘ S) (hM_S (e₀ r) (he₀M r)).1
          refine ⟨a, ham, ?_⟩
          filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp (he_ae r), ha, ae_all_iff.2 he_ae] with z h1 h2 h3
          simp only [Function.comp_apply] at h1 h2 ⊢
          rw [← h1, h2]; exact Finset.sum_congr rfl fun t _ => by rw [h3 t]
        choose a ham ha using hstep; exact ⟨a, ham, ha⟩
      have he_Ssymm : c5aStable ν A S.symm e := by
        have hstep : ∀ r, ∃ a : Fin d → Y → ℂ, (∀ t, Measurable[A.ms] (a t)) ∧
            (e r ∘ S.symm) =ᵐ[ν] fun z => ∑ t, a t z * e t z := fun r => by
          obtain ⟨a, ham, ha⟩ := hM_span (e₀ r ∘ S.symm) (hM_S (e₀ r) (he₀M r)).2
          refine ⟨a, ham, ?_⟩
          filter_upwards [(hS.symm S).quasiMeasurePreserving.ae_eq_comp (he_ae r), ha, ae_all_iff.2 he_ae] with z h1 h2 h3
          simp only [Function.comp_apply] at h1 h2 ⊢
          rw [← h1, h2]; exact Finset.sum_congr rfl fun t _ => by rw [h3 t]
        choose a ham ha using hstep; exact ⟨a, ham, ha⟩
      have he_Sc : c5aStable ν A Sc e := c5a_stable_intIter hS hcomp.1 he_S he_Ssymm c
      have he_Sc_symm : c5aStable ν A Sc.symm e := by
        have h := c5a_stable_intIter hS hcomp.1 he_S he_Ssymm (-c)
        obtain ⟨a, ham, ha⟩ := h
        refine ⟨a, ham, fun r => (ha r).mono fun z hz => ?_⟩
        have hinv : Sc.symm z = intIter S (-c) z := by
          change ((S.toEquiv ^ c)⁻¹) z = (S.toEquiv ^ (-c)) z; rw [zpow_neg]
        simpa [Function.comp_apply, intIterEquiv_apply, hinv] using hz
      let g : Y → ℂ := (hM_in g₀ hg₀M).1.mk g₀
      have hg_sm : StronglyMeasurable[B.ms] g := (hM_in g₀ hg₀M).1.stronglyMeasurable_mk
      have hg_ae : g₀ =ᵐ[ν] g := (hM_in g₀ hg₀M).1.ae_eq_mk
      have hg_mem2 : MemLp g 2 ν := (hM_in g₀ hg₀M).2.ae_eq hg_ae
      obtain ⟨u, hum, hu⟩ := hM_span g₀ hg₀M
      refine ⟨d, e, g, fun r => ⟨he_sm r, he_mem2 r⟩, he_Sc, he_Sc_symm, hg_sm, hg_mem2,
        ⟨u, hum, by filter_upwards [hg_ae, hu, ae_all_iff.2 he_ae] with z h1 h2 h3
                    rw [← h1, h2]; exact Finset.sum_congr rfl fun r _ => by rw [h3 r]⟩, ?_⟩
      have heq_eLp : eLpNorm (s.indicator (fun _ => (1 : ℂ)) - g) 2 ν = eLpNorm (s.indicator (fun _ => (1 : ℂ)) - g₀) 2 ν :=
        eLpNorm_congr_ae (hg_ae.mono fun z hz => by simp [hz])
      have hsub_eq : (fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g z‖ ^ 2) =
          fun z => ‖((s.indicator (fun _ => (1 : ℂ))) - g) z‖ ^ 2 := rfl
      rw [hsub_eq, ← c5a_toReal_eLpNorm_two_sq (h1m.sub hg_mem2).aestronglyMeasurable, heq_eLp]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hg₀ε.le 2
    have hs_good : ∀ (s : Set Y) (hs : s ∈ PB), ∀ᵐ y ∂ν,
        (memLp_indicator_const 2 (B.le s (hPBm s hs)).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top (κc y) s))).toLp _ ∈
          closure ({x : Lp ℂ 2 (κc y) | c5aGood (κc y) Sc A B (x : Y → ℂ)}) := by
      intro s hs
      have hsm : MeasurableSet[B.ms] s := hPBm s hs
      choose d e g he_mb he_Sc he_Sc_symm hg_sm hg_mem2 hg_span hg_err using fun m => hex_approx s hs m
      have hmem_fib : ∀ m : ℕ, ∀ᵐ y ∂ν,
          (∀ r : Fin (d m), MemLp (e m r) 2 (κc y)) ∧
          c5aStable (κc y) A Sc (e m) ∧ c5aStable (κc y) A Sc.symm (e m) ∧
          MemLp (g m) 2 (κc y) ∧
          (∃ u : Fin (d m) → Y → ℂ, (∀ r, Measurable[A.ms] (u r)) ∧ (g m) =ᵐ[κc y] fun z => ∑ r, u r z * e m r z) := fun m => by
        obtain ⟨a₁, ha₁m, ha₁⟩ := he_Sc m
        obtain ⟨a₂, ha₂m, ha₂⟩ := he_Sc_symm m
        obtain ⟨u, hum, hu⟩ := hg_span m
        have he2_y : ∀ r, ∀ᵐ y ∂ν, Integrable (fun z => ‖e m r z‖ ^ 2) (κc y) := fun r =>
          (hfib_int (he_mb m r).2.norm.integrable_sq).1
        have hg2_y : ∀ᵐ y ∂ν, Integrable (fun z => ‖g m z‖ ^ 2) (κc y) :=
          (hfib_int (hg_mem2 m).norm.integrable_sq).1
        filter_upwards [ae_all_iff.2 he2_y, ae_all_iff.2 fun r => hae (ha₁ r),
          ae_all_iff.2 fun r => hae (ha₂ r), hg2_y, hae hu] with y hy_e2 hya1 hya2 hy_g2 hy_u
        refine ⟨fun r => (memLp_two_iff_integrable_sq_norm ((he_mb m r).1.mono B.le).aestronglyMeasurable).mpr (hy_e2 r),
          ⟨a₁, ha₁m, hya1⟩, ⟨a₂, ha₂m, hya2⟩,
          (memLp_two_iff_integrable_sq_norm ((hg_sm m).mono B.le).aestronglyMeasurable).mpr hy_g2,
          ⟨u, hum, hy_u⟩⟩
      -- Summable `L^2` error on a.e. fibre
      have herr_tend : ∀ᵐ y ∂ν, Tendsto (fun m : ℕ =>
          ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y)) atTop (𝓝 0) := by
        have hdiff_int : ∀ m : ℕ, Integrable (fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2) ν := fun m =>
          ((memLp_indicator_const 2 (B.le s hsm).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν s))).sub (hg_mem2 m)).norm.integrable_sq
        have htsum_lt : ∫⁻ y, ∑' m : ℕ, ENNReal.ofReal (∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y)) ∂ν < ⊤ := by
          have hm_each : ∀ m : ℕ, AEMeasurable (fun y => ENNReal.ofReal (∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y))) ν := fun m => by
            have hce : ν[fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 |
                CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc : Y → Y)] =ᵐ[ν]
                fun y => ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y) :=
              (hfib_int (hdiff_int m)).2.1.mono fun y hy => hy.symm
            have h1 : AEStronglyMeasurable (ν[fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 |
                CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc : Y → Y)]) ν :=
              ((stronglyMeasurable_condExp (μ := ν) (m := CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν Sc)
                (f := fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2)).mono
                (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc)).aestronglyMeasurable
            exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.congr hce).aemeasurable
          rw [lintegral_tsum hm_each]
          have hterm : ∀ m : ℕ, ∫⁻ y, ENNReal.ofReal (∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y)) ∂ν ≤
              ENNReal.ofReal ((((4 : ℝ) ^ (m + 1))⁻¹) ^ 2) := fun m => by
            have hce : ν[fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 |
                CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc : Y → Y)] =ᵐ[ν]
                fun y => ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y) :=
              (hfib_int (hdiff_int m)).2.1.mono fun y hy => hy.symm
            have hint_y : Integrable (fun y => ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y)) ν :=
              integrable_condExp.congr hce
            rw [← ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _),
              (hfib_int (hdiff_int m)).2.2]
            exact ENNReal.ofReal_le_ofReal (hg_err m)
          have hsumm : Summable (fun m : ℕ => (((4 : ℝ) ^ (m + 1))⁻¹) ^ 2) := by
            refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
              (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (1 / 16 : ℝ)).congr fun m => ?_
            have : (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ m = ((1 / 4 : ℝ) ^ (m + 1)) ^ 2 := by
              rw [← pow_succ', ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
            simpa [one_div, inv_pow] using this
          refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm]
          exact ENNReal.ofReal_lt_top
        have hae_fin := ae_lt_top' (AEMeasurable.tsum fun m => by
          have hce : ν[fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 |
              CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc : Y → Y)] =ᵐ[ν]
              fun y => ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y) :=
            (hfib_int (hdiff_int m)).2.1.mono fun y hy => hy.symm
          have h1 : AEStronglyMeasurable (ν[fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 |
              CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc : Y → Y)]) ν :=
            ((stronglyMeasurable_condExp (μ := ν) (m := CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν Sc)
              (f := fun z => ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2)).mono
              (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc)).aestronglyMeasurable
          exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.congr hce).aemeasurable) htsum_lt.ne
        filter_upwards [hae_fin] with y hy
        have hsumm_y : Summable (fun m : ℕ => ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y)) :=
          (ENNReal.summable_toReal hy.ne).congr fun m =>
            ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)
        exact hsumm_y.tendsto_atTop_zero
      filter_upwards [ae_all_iff.2 hmem_fib, herr_tend] with y hym hyerr
      haveI : IsProbabilityMeasure (κc y) := inferInstance
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨m, hm⟩ := (hyerr.eventually (eventually_lt_nhds (sq_pos_of_pos hε))).exists
      obtain ⟨he2, heSc, heScs, hg2, u, hum, hu⟩ := hym m
      let target : Lp ℂ 2 (κc y) := (memLp_indicator_const 2 (B.le s hsm).nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top (κc y) s))).toLp _
      refine ⟨hg2.toLp (g m), ?_, ?_⟩
      · exact ⟨Fin (d m), inferInstance, e m, fun r => ⟨(he_mb m r).1.aestronglyMeasurable, he2 r⟩,
          heSc, heScs, (hg_sm m).aestronglyMeasurable.congr hg2.coeFn_toLp.symm, Lp.memLp _, u, hum,
          hg2.coeFn_toLp.trans hu⟩
      · rw [dist_eq_norm, Lp.norm_def]
        have heq : (eLpNorm (⇑(target - hg2.toLp (g m))) 2 (κc y)).toReal ^ 2 =
            ∫ z, ‖s.indicator (fun _ => (1 : ℂ)) z - g m z‖ ^ 2 ∂(κc y) := by
          rw [c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub target (hg2.toLp (g m)),
            (memLp_indicator_const 2 (B.le s hsm).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top (κc y) s))).coeFn_toLp,
            hg2.coeFn_toLp] with z h1 h2 h3
          dsimp only [target] at h1 ⊢
          simp only [h1, Pi.sub_apply, h2, h3]
        have hlt : (eLpNorm (⇑(target - hg2.toLp (g m))) 2 (κc y)).toReal ^ 2 < ε ^ 2 := by
          rw [heq]; exact hm
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (⇑(target - hg2.toLp (g m))) 2 (κc y))]
    filter_upwards [ih, hErg, (ae_ball_iff hPBc).mpr hs_good] with y hyA hyErg hyPB
    haveI : IsProbabilityMeasure (κc y) := inferInstance
    exact IsDistalOver.compact hyA (c5a_compact_of_piSystem_dense (κc y) Sc hyErg.toMeasurePreserving
      A B hA_Sc hB_Sc hAB PB hPBgen hPBpi hPBuniv hPBm hyPB)
  | limit hmono _ ih =>
    filter_upwards [ae_all_iff.2 ih] with y hy
    exact IsDistalOver.limit hmono hy

private lemma c5a_von_neumann_met {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E →L[ℂ] E) (hU : ∀ x : E, ‖U x‖ = ‖x‖) (x : E) :
    ∃ L : E, Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) x) atTop (𝓝 L) := by
  let R : Submodule ℂ E := (LinearMap.range (1 - U).toLinearMap).topologicalClosure
  haveI : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  let z : E := (R.orthogonalProjectionOnto x : E)
  let y : E := x - z
  have hxy : x = z + y := by dsimp only [y]; abel
  have hy_fix : U y = y := by
    have hy_in : y - U y ∈ R := subset_closure ⟨y, rfl⟩
    have h0 : inner ℂ y (y - U y) = 0 := by
      have h1 : inner ℂ (y - U y) y = 0 := by
        have heq : inner ℂ (y - U y) (x - z) = inner ℂ (y - U y) x - inner ℂ (y - U y) z := inner_sub_right _ _ _
        change inner ℂ (y - U y) (x - z) = 0
        rw [heq]
        exact sub_eq_zero.mpr (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨y - U y, hy_in⟩ x).symm
      rwa [inner_eq_zero_symm]
    have hsq : ‖y - U y‖ ^ 2 = 0 := by
      have h1 : ‖y - U y‖ ^ 2 = ‖y‖ ^ 2 - 2 * (inner ℂ y (U y)).re + ‖U y‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) y (U y)
      have h2 : (inner ℂ y (y - U y)).re = ‖y‖ ^ 2 - (inner ℂ y (U y)).re := by
        rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
        change ((‖y‖ : ℂ) ^ 2).re - _ = _; rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h0, Complex.zero_re] at h2
      rw [hU y] at h1; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  have hUn_norm : ∀ (n : ℕ) (w : E), ‖(U ^ n) w‖ = ‖w‖ := fun n => by
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ', ContinuousLinearMap.mul_apply, hU, ih]
  have havg_le : ∀ (N : ℕ) (w : E), ‖((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) w‖ ≤ ‖w‖ := fun N w => by
    by_cases hN : N = 0
    · simp [hN]
    · rw [norm_smul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (U ^ n) w‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(U ^ n) w‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, ‖w‖ := by simp_rw [hUn_norm]
        _ = ‖w‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN)]
  have hz_zero : Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) z) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨w, rfl⟩, hdw⟩ := Metric.mem_closure_iff.mp (R.orthogonalProjectionOnto x).2 (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hdw
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ‖w‖ / ε)
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [dist_zero_right]
    have hsplit : ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) z =
        (((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) (z - (1 - U) w)) +
        (((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) ((1 - U) w)) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_; rw [← map_add, sub_add_cancel]
    rw [hsplit]
    have htele : ∑ n ∈ Finset.range N, (U ^ n) ((1 - U) w) = w - (U ^ N) w := by
      have hterm : ∀ n : ℕ, (U ^ n) ((1 - U) w) = (U ^ n) w - (U ^ (n + 1)) w := fun n => by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, pow_succ]
        rfl
      simp_rw [hterm]
      clear hN hN1 hNpos hsplit
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; abel
    have h1 : ‖((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) (z - (1 - U) w)‖ < ε / 2 :=
      (havg_le N _).trans_lt hdw
    have h2 : ‖((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) ((1 - U) w)‖ < ε / 2 := by
      rw [htele, norm_smul, norm_inv, Complex.norm_natCast]
      have hle2 : ‖w - (U ^ N) w‖ ≤ 2 * ‖w‖ := by
        calc ‖w - (U ^ N) w‖ ≤ ‖w‖ + ‖(U ^ N) w‖ := norm_sub_le _ _
          _ = 2 * ‖w‖ := by rw [hUn_norm]; ring
      have hlt2 : 4 * ‖w‖ / ε < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_trans (le_max_right 1 N₀) hN)
      calc (N : ℝ)⁻¹ * ‖w - (U ^ N) w‖ ≤ (N : ℝ)⁻¹ * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ < ε / 2 := by
          rw [inv_mul_lt_iff₀ hNpos]
          have := (div_lt_iff₀ hε).mp hlt2; linarith
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hy_const : Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (U ^ n) y) atTop (𝓝 y) := by
    have hUn_y : ∀ n : ℕ, (U ^ n) y = y := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hy_fix]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp_rw [hUn_y]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    rw [inv_mul_cancel₀ hN0, one_smul]
  refine ⟨y, ?_⟩
  have hcomb := hz_zero.add hy_const
  rw [zero_add] at hcomb
  refine hcomb.congr fun N => ?_
  rw [hxy, ← smul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun n _ => (map_add (U ^ n) z y).symm

private lemma c5a_norm_condExp_le {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (D : SubSigma Y) (φ : Y → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hφm : Measurable φ) (hφb : ∀ y, ‖φ y‖ ≤ M) :
    ∀ᵐ y ∂ν, ‖(ν[φ | D.ms]) y‖ ≤ M := by
  let κD : @Kernel Y Y D.ms mY := @condExpKernel Y mY _ ν _ D.ms
  have hκD_markov : @IsMarkovKernel Y Y D.ms mY κD :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y D.ms mY _ ν _
  have hφ_int : Integrable φ ν := (integrable_const M).mono' hφm.aestronglyMeasurable (Eventually.of_forall hφb)
  filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) D.le hφ_int] with y hy
  haveI := hκD_markov.isProbabilityMeasure y
  rw [hy]
  calc ‖∫ y', φ y' ∂(κD y)‖ ≤ ∫ y', ‖φ y'‖ ∂(κD y) := norm_integral_le_integral_norm _
    _ ≤ ∫ _y', M ∂(κD y) := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const M)
        (Eventually.of_forall hφb)
    _ = M := by simp

private lemma c5a_relIndepSquare_integral_sq {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (D : SubSigma Y) (φ : Y → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hφm : Measurable φ) (hφb : ∀ y, ‖φ y‖ ≤ M) :
    ∫ p, φ p.1 * conj (φ p.2) ∂(relIndepSquare μ D.ms D.le) =
      ∫ y, ((‖(μ[φ | D.ms]) y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  let κD' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ μ _ D.ms) id (measurable_id'' D.le)
  haveI : IsMarkovKernel κD' := inferInstance
  haveI : IsProbabilityMeasure (relIndepSquare μ D.ms D.le) := relIndepSquare_isProbabilityMeasure μ D.ms D.le
  rw [c5a_relIndepSquare_eq_compProd μ D]
  have hprod_int : Integrable (fun p : Y × Y => φ p.1 * conj (φ p.2)) (μ ⊗ₘ κD') :=
    (integrable_const (M * M)).mono'
      ((hφm.comp measurable_fst).mul ((Complex.continuous_conj.measurable.comp hφm).comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hφb p.1) (hφb p.2) (norm_nonneg _) hM)
  rw [Measure.integral_compProd hprod_int]
  have hφ_int : Integrable φ μ := (integrable_const M).mono' hφm.aestronglyMeasurable (Eventually.of_forall hφb)
  have hfib : ∀ y, ∫ y', φ y * conj (φ y') ∂(κD' y) = φ y * conj (∫ y', φ y' ∂(κD' y)) := fun y => by
    haveI : IsProbabilityMeasure (κD' y) := inferInstance
    rw [integral_const_mul]
    congr 1
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      ((integrable_const M).mono' hφm.aestronglyMeasurable (Eventually.of_forall hφb))
  simp_rw [hfib]
  have hstep1 : ∫ y, φ y * conj (∫ y', φ y' ∂(κD' y)) ∂μ = ∫ y, conj ((μ[φ | D.ms]) y) * φ y ∂μ := by
    refine integral_congr_ae ((condExp_ae_eq_integral_condExpKernel (μ := μ) D.le hφ_int).mono fun y hy => ?_)
    change (μ[φ | D.ms]) y = ∫ y', φ y' ∂(κD' y) at hy
    dsimp only; rw [hy, mul_comm]
  rw [hstep1]
  have hce_b := c5a_norm_condExp_le μ D φ M hM hφm hφb
  have hmul_int : Integrable (fun y => conj ((μ[φ | D.ms]) y) * φ y) μ :=
    (integrable_const (M * M)).mono'
      ((Complex.continuous_conj.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono D.le)).aestronglyMeasurable.mul
        hφm.aestronglyMeasurable)
      (hce_b.mono fun y hy => by rw [norm_mul, Complex.norm_conj]; exact mul_le_mul hy (hφb y) (norm_nonneg _) hM)
  have hce_mul := c5a_condExp_mul_left μ D
    (Complex.continuous_conj.comp_stronglyMeasurable stronglyMeasurable_condExp) hmul_int hφ_int
  rw [← integral_condExp D.le (f := fun y => conj ((μ[φ | D.ms]) y) * φ y)]
  refine integral_congr_ae (hce_mul.mono fun y hy => ?_)
  dsimp only; rw [hy]; dsimp only; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma c5a_rwm_ergodic_comp {Y : Type} [MetricSpace Y] [CompactSpace Y]
    [mY : MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (hPub : PublishedInputs) (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (D : SubSigma Y) (hD_cg : c5aIsCG D) (hD_rwm : IsRelativelyWeaklyMixing ν S D)
    (c : ℤ) (hc : c ≠ 0) :
    let Sc : Y ≃ᵐ Y := intIterEquiv S c
    let κc := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (Sc : Y → Y)
    ∀ᵐ y ∂ν, IsRelativelyWeaklyMixing (κc y) Sc D := by
  intro Sc κc
  haveI : IsMarkovKernel κc := inferInstance
  have hSc : MeasurePreserving Sc ν ν := measurePreserving_intIterEquiv S hS c
  have hD_inv : IsInvFactor S D := hD_rwm.1
  have hD_Sc : IsInvFactor Sc D := c5a_inv_factor_intIter hD_inv c
  have hRWM_Sc : IsRelativelyWeaklyMixing ν Sc D :=
    (hPub.ghwxz26_rwm_power Y ν S hS D hD_inv).1 hD_rwm c hc
  obtain ⟨hErg, _, hfib_int, _⟩ := c5a_fibre_props ν Sc hSc
  -- Countable `L^2`-dense family of bounded measurable functions (for EVERY prob measure `μ` on `Y`!)
  obtain ⟨P₀, hP₀c, hP₀pi, hP₀m, hP₀gen⟩ :=
    CantorSzemeredi.Proof.ErgodicDecomp.exists_countable_piSystem Y
  let P : Set (Set Y) := insert Set.univ P₀
  have hPc : P.Countable := hP₀c.insert _
  have hPpi : IsPiSystem P := by
    intro s hs t ht hne; rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · exact Or.inl (Set.univ_inter _)
    · rw [Set.univ_inter]; exact Or.inr ht
    · rw [Set.inter_univ]; exact Or.inr hs
    · exact Or.inr (hP₀pi s hs t ht hne)
  have hPm : ∀ s ∈ P, MeasurableSet s := by rintro s (rfl | hs); exact MeasurableSet.univ; exact hP₀m s hs
  have hPgen : mY = MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hPm)
    change (inferInstance : MeasurableSpace Y) ≤ _; rw [hP₀gen]
    exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
  let coeff : Set ℂ := Set.range fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I
  have hcoeff_c : coeff.Countable := Set.countable_range _
  haveI : Countable coeff := hcoeff_c.to_subtype
  haveI : Countable P := hPc.to_subtype
  let G_idx := List (coeff × P)
  haveI : Countable G_idx := inferInstance
  let G_fun : G_idx → Y → ℂ := fun L y => (L.map fun p => (p.2.1).indicator (fun _ => (p.1.1 : ℂ)) y).sum
  have hG_m : ∀ L, Measurable (G_fun L) := fun L => by
    induction L with
    | nil => exact measurable_const
    | cons a L ih => exact (measurable_const.indicator (hPm a.2.1 a.2.2)).add ih
  have hG_bdd : ∀ L, ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖G_fun L y‖ ≤ M := fun L => by
    induction L with
    | nil => exact ⟨0, le_rfl, fun _ => by simp [G_fun]⟩
    | cons a L ih =>
      obtain ⟨M, hM, hMb⟩ := ih
      refine ⟨‖(a.1.1 : ℂ)‖ + M, by positivity, fun y => ?_⟩
      change ‖(a.2.1).indicator (fun _ => (a.1.1 : ℂ)) y + G_fun L y‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ (hMb y))
      by_cases hy : y ∈ a.2.1 <;> simp [hy]
  -- Helper: for any fixed bounded `f, g` with `ν[f | D.ms] =ᵐ 0`, the component Cesaro energy tends to `0` a.e.
  have hpair_zero : ∀ (L₁ L₂ : G_idx),
      let g := G_fun L₁
      let f := fun z => G_fun L₂ z - (ν[G_fun L₂ | D.ms]) z
      ∀ᵐ y ∂ν, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        ((∫ z, ‖((κc y)[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y) : ℝ) : ℂ))) atTop (𝓝 0) := by
    intro L₁ L₂ g f
    obtain ⟨M₁, hM₁, hM₁b⟩ := hG_bdd L₁
    obtain ⟨M₂, hM₂, hM₂b⟩ := hG_bdd L₂
    have hg_top : MemLp g ⊤ ν := memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁ (Eventually.of_forall hM₁b)
    have hf₀_top : MemLp (G_fun L₂) ⊤ ν := memLp_top_of_bound (hG_m L₂).aestronglyMeasurable M₂ (Eventually.of_forall hM₂b)
    have hfD_bdd : ∀ᵐ z ∂ν, ‖(ν[G_fun L₂ | D.ms]) z‖ ≤ M₂ :=
      c5a_norm_condExp_le ν D (G_fun L₂) M₂ hM₂ (hG_m L₂) hM₂b
    let fD_b : Y → ℂ := fun z => if ‖(ν[G_fun L₂ | D.ms]) z‖ ≤ M₂ then (ν[G_fun L₂ | D.ms]) z else 0
    have hfDb_m : Measurable[D.ms] fD_b := by
      letI : MeasurableSpace Y := D.ms
      exact Measurable.ite (measurableSet_le stronglyMeasurable_condExp.measurable.norm measurable_const)
        stronglyMeasurable_condExp.measurable measurable_const
    have hfDb_b : ∀ z, ‖fD_b z‖ ≤ M₂ := fun z => by dsimp only [fD_b]; split_ifs with h; exact h; simpa using hM₂
    have hfDb_ae : ν[G_fun L₂ | D.ms] =ᵐ[ν] fD_b := hfD_bdd.mono fun z hz => by
      dsimp only [fD_b]; rw [ite_eq_left_iff.mpr fun h => absurd hz h]
    let fb : Y → ℂ := fun z => G_fun L₂ z - fD_b z
    have hfb_m : Measurable fb := (hG_m L₂).sub (hfDb_m.mono D.le le_rfl)
    have hfb_b : ∀ z, ‖fb z‖ ≤ 2 * M₂ := fun z => (norm_sub_le _ _).trans (by linarith [hM₂b z, hfDb_b z])
    have hfb_ae : f =ᵐ[ν] fb := hfDb_ae.mono fun z hz => by dsimp only [f, fb]; rw [hz]
    have hfb_top : MemLp fb ⊤ ν := memLp_top_of_bound hfb_m.aestronglyMeasurable (2 * M₂) (Eventually.of_forall hfb_b)
    have hfb_D0 : ν[fb | D.ms] =ᵐ[ν] 0 := by
      have h1 : ν[fb | D.ms] =ᵐ[ν] ν[G_fun L₂ | D.ms] - ν[fD_b | D.ms] :=
        condExp_sub (hf₀_top.integrable le_top) ((memLp_top_of_bound (hfDb_m.mono D.le le_rfl).aestronglyMeasurable M₂
          (Eventually.of_forall hfDb_b)).integrable le_top) D.ms
      have h2 : ν[fD_b | D.ms] = fD_b := condExp_of_stronglyMeasurable D.le hfDb_m.stronglyMeasurable
        ((memLp_top_of_bound (hfDb_m.mono D.le le_rfl).aestronglyMeasurable M₂ (Eventually.of_forall hfDb_b)).integrable le_top)
      filter_upwards [h1, hfDb_ae] with z hz1 hz2
      rw [hz1, Pi.sub_apply, h2, hz2, sub_self]; rfl
    have hglob_zero := (hPub.ghwxz26_rwm_power Y ν Sc hSc D hD_Sc).2.mp hRWM_Sc fb g hfb_top hg_top hfb_D0
    -- For each `h`, component conditional expectation matches global conditional expectation a.e.
    have hce_h : ∀ h : ℕ, ∀ᵐ y ∂ν,
        (κc y)[fun z' => g z' * f (intIter Sc h z') | D.ms] =ᵐ[κc y]
          ν[fun z' => g z' * fb (intIter Sc h z') | D.ms] := fun h => by
      have hprod_top : MemLp (fun z' => g z' * fb (intIter Sc h z')) ⊤ ν :=
        memLp_top_of_bound ((hG_m L₁).mul (hfb_m.comp (measurable_intIter Sc h))).aestronglyMeasurable (M₁ * (2 * M₂))
          (Eventually.of_forall fun z' => by rw [norm_mul]; exact mul_le_mul (hM₁b z') (hfb_b _) (norm_nonneg _) hM₁)
      have hae_fb := (c5a_fibre_props ν Sc hSc).2.1
        ((measurePreserving_intIter Sc hSc h).quasiMeasurePreserving.ae_eq_comp hfb_ae)
      filter_upwards [c5a_condExp_ergodic_comp ν Sc hSc D hD_cg hRWM_Sc _ hprod_top, hae_fb] with y hy1 hy2
      have hcongr : (κc y)[fun z' => g z' * f (intIter Sc h z') | D.ms] =ᵐ[κc y]
          (κc y)[fun z' => g z' * fb (intIter Sc h z') | D.ms] :=
        condExp_congr_ae (hy2.mono fun z' hz' => by simp only [Function.comp_apply] at hz'; dsimp only; rw [hz'])
      exact hcongr.trans hy1
    -- Component energy identity via `relIndepSquare (κc y) D.ms D.le` + von Neumann MET
    have hconv_y : ∀ᵐ y ∂ν, ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun H : ℕ =>
        (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H,
          ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)) atTop (𝓝 L) := by
      filter_upwards [hErg, ae_all_iff.2 hce_h,
        (c5a_fibre_props ν Sc hSc).2.1 hfb_ae] with y hyErg hyce hyf_eq
      haveI : IsProbabilityMeasure (κc y) := inferInstance
      let μ := κc y
      let μsq := relIndepSquare μ D.ms D.le
      haveI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure μ D.ms D.le
      have hmp_sq := c5a_relIndepSquare_mp_inv μ Sc hyErg.toMeasurePreserving D hD_Sc
      let U : Lp ℂ 2 μsq →L[ℂ] Lp ℂ 2 μsq := c5aKoopman μsq (Sc.prodCongr Sc) hmp_sq
      have hU_iso : ∀ x : Lp ℂ 2 μsq, ‖U x‖ = ‖x‖ := fun x => by
        rw [Lp.norm_def, Lp.norm_def]
        have h1 : eLpNorm (U x : Y × Y → ℂ) 2 μsq = eLpNorm ((x : Y × Y → ℂ) ∘ (Sc.prodCongr Sc)) 2 μsq :=
          eLpNorm_congr_ae (c5aKoopman_coeFn μsq (Sc.prodCongr Sc) hmp_sq x)
        rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable x) hmp_sq]
      have hg_tens_mem : MemLp (fun p : Y × Y => conj (g p.1) * g p.2) 2 μsq :=
        (memLp_top_of_bound (((Complex.continuous_conj.measurable.comp (hG_m L₁)).comp measurable_fst).mul
          ((hG_m L₁).comp measurable_snd)).aestronglyMeasurable (M₁ * M₁)
          (Eventually.of_forall fun p => by
            change ‖conj (g p.1) * g p.2‖ ≤ M₁ * M₁
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hM₁b p.1) (hM₁b p.2) (norm_nonneg _) hM₁)).mono_exponent le_top
      have hf_tens_mem : MemLp (fun p : Y × Y => fb p.1 * conj (fb p.2)) 2 μsq :=
        (memLp_top_of_bound ((hfb_m.comp measurable_fst).mul
          ((Complex.continuous_conj.measurable.comp hfb_m).comp measurable_snd)).aestronglyMeasurable ((2 * M₂) * (2 * M₂))
          (Eventually.of_forall fun p => by
            change ‖fb p.1 * conj (fb p.2)‖ ≤ (2 * M₂) * (2 * M₂)
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hfb_b p.1) (hfb_b p.2) (norm_nonneg _) (by positivity))).mono_exponent le_top
      let g_tens : Lp ℂ 2 μsq := hg_tens_mem.toLp (fun p => conj (g p.1) * g p.2)
      let f_tens : Lp ℂ 2 μsq := hf_tens_mem.toLp (fun p => fb p.1 * conj (fb p.2))
      have hinner_eq : ∀ h : ℕ,
          ((∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ : ℝ) : ℂ) =
            inner ℂ g_tens ((U ^ h) f_tens) := fun h => by
        have hU_pow : ((U ^ h) f_tens : Y × Y → ℂ) =ᵐ[μsq] fun p => fb (intIter Sc h p.1) * conj (fb (intIter Sc h p.2)) := by
          induction h with
          | zero => simpa [intIter_zero] using hf_tens_mem.coeFn_toLp
          | succ h ih =>
            have h1 := c5aKoopman_coeFn μsq (Sc.prodCongr Sc) hmp_sq ((U ^ h) f_tens)
            have h2 := hmp_sq.quasiMeasurePreserving.ae_eq_comp ih
            filter_upwards [h1, h2] with p hp1 hp2
            rw [pow_succ', ContinuousLinearMap.mul_apply, hp1]
            simp only [Function.comp_apply] at hp2
            change ((U ^ h) f_tens : Y × Y → ℂ) (Sc p.1, Sc p.2) =
              fb (intIter Sc h (Sc p.1)) * conj (fb (intIter Sc h (Sc p.2))) at hp2
            change ((U ^ h) f_tens : Y × Y → ℂ) (Sc p.1, Sc p.2) = _
            rw [hp2, Nat.cast_succ, intIter_add, intIter_one, intIter_add, intIter_one]
        have hce_y : μ[fun z' => g z' * fb (intIter Sc h z') | D.ms] =ᵐ[μ]
            ν[fun z' => g z' * fb (intIter Sc h z') | D.ms] := by
          have h1 : μ[fun z' => g z' * f (intIter Sc h z') | D.ms] =ᵐ[μ]
              μ[fun z' => g z' * fb (intIter Sc h z') | D.ms] :=
            condExp_congr_ae (((measurePreserving_intIter Sc hyErg.toMeasurePreserving h).quasiMeasurePreserving.ae_eq_comp hyf_eq).mono
              fun z' hz' => by simp only [Function.comp_apply] at hz'; dsimp only; rw [hz'])
          exact h1.symm.trans (hyce h)
        let φ : Y → ℂ := fun z => g z * fb (intIter Sc h z)
        have hφ_m : Measurable φ := (hG_m L₁).mul (hfb_m.comp (measurable_intIter Sc h))
        have hφ_b : ∀ z, ‖φ z‖ ≤ M₁ * (2 * M₂) := fun z => by
          rw [norm_mul]; exact mul_le_mul (hM₁b z) (hfb_b _) (norm_nonneg _) hM₁
        have hsq_eval : ∫ p, φ p.1 * conj (φ p.2) ∂μsq = ∫ z, ((‖(μ[φ | D.ms]) z‖ ^ 2 : ℝ) : ℂ) ∂μ :=
          c5a_relIndepSquare_integral_sq μ D φ (M₁ * (2 * M₂)) (by positivity) hφ_m hφ_b
        have hLHS_eq : ((∫ z, ‖(ν[φ | D.ms]) z‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ z, ((‖(μ[φ | D.ms]) z‖ ^ 2 : ℝ) : ℂ) ∂μ := by
          have hint_sq : Integrable (fun z => ‖(μ[φ | D.ms]) z‖ ^ 2) μ := by
            have h2 : MemLp (μ[φ | D.ms]) 2 μ :=
              (eLpNorm_condExp_le_eLpNorm (m := D.ms) (μ := μ) (p := 2) φ one_le_two).trans_lt
                ((memLp_top_of_bound hφ_m.aestronglyMeasurable (M₁ * (2 * M₂)) (Eventually.of_forall hφ_b)).mono_exponent le_top).eLpNorm_lt_top
            exact h2.norm.integrable_sq
          have hInt_eq : ∫ z, ‖(ν[φ | D.ms]) z‖ ^ 2 ∂μ = ∫ z, ‖(μ[φ | D.ms]) z‖ ^ 2 ∂μ :=
            integral_congr_ae (hce_y.symm.mono fun z hz => by
              change (ν[φ | D.ms]) z = (μ[φ | D.ms]) z at hz; dsimp only; rw [hz])
          rw [hInt_eq]
          exact (Complex.ofRealCLM.integral_comp_comm hint_sq).symm
        rw [hLHS_eq, ← hsq_eval, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_tens_mem.coeFn_toLp, hU_pow] with p hp1 hp2
        dsimp only [g_tens] at hp1 ⊢
        rw [hp1, hp2, RCLike.inner_apply]; simp only [φ, map_mul, starRingEnd_self_apply]; ring
      obtain ⟨L_vec, hL_vec⟩ := c5a_von_neumann_met U hU_iso f_tens
      have hL_inner : Tendsto (fun H : ℕ => inner ℂ g_tens (((H : ℂ)⁻¹) • ∑ h ∈ Finset.range H, (U ^ h) f_tens))
          atTop (𝓝 (inner ℂ g_tens L_vec)) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hL_vec
      have hre_tend : Tendsto (fun H : ℕ =>
          (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H,
            ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ)
          atTop (𝓝 (inner ℂ g_tens L_vec).re) := by
        refine (Complex.continuous_re.tendsto _ |>.comp hL_inner).congr fun H => ?_
        dsimp only [Function.comp_apply]
        rw [inner_smul_right, inner_sum]
        simp_rw [← hinner_eq, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      refine ⟨(inner ℂ g_tens L_vec).re, ?_, hre_tend⟩
      exact ge_of_tendsto' hre_tend fun H =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    -- Dominated convergence in `y`: `∫ L(y) ∂ν = 0` -> `L(y) = 0` a.e.
    let aH : ℕ → Y → ℝ := fun H y =>
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)
    let Llim : Y → ℝ := fun y => limUnder atTop (fun H => aH H y)
    have hce_h_bdd : ∀ h : ℕ, ∀ᵐ z ∂ν, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ≤ M₁ * (2 * M₂) := fun h =>
      c5a_norm_condExp_le ν D _ (M₁ * (2 * M₂)) (by positivity)
        ((hG_m L₁).mul (hfb_m.comp (measurable_intIter Sc h)))
        (fun z' => by rw [norm_mul]; exact mul_le_mul (hM₁b z') (hfb_b _) (norm_nonneg _) hM₁)
    have haH_bdd : ∀ᵐ y ∂ν, ∀ H : ℕ, 0 ≤ aH H y ∧ aH H y ≤ (M₁ * (2 * M₂)) ^ 2 := by
      have hfib_b : ∀ h : ℕ, ∀ᵐ y ∂ν, ∀ᵐ z ∂(κc y),
          ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ≤ (M₁ * (2 * M₂)) ^ 2 := fun h => by
        have h1 : ∀ᵐ z ∂ν, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ≤ (M₁ * (2 * M₂)) ^ 2 :=
          (hce_h_bdd h).mono fun z hz => pow_le_pow_left₀ (norm_nonneg _) hz 2
        have h2 : (fun z => if ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ≤ (M₁ * (2 * M₂)) ^ 2 then (1 : ℂ) else 0) =ᵐ[ν]
            fun _ => (1 : ℂ) := h1.mono fun z hz => by simp [hz]
        filter_upwards [(c5a_fibre_props ν Sc hSc).2.1 h2] with y hy
        filter_upwards [hy] with z hz
        by_contra hnot; simp [hnot] at hz
      filter_upwards [ae_all_iff.2 hfib_b] with y hy H
      haveI : IsProbabilityMeasure (κc y) := inferInstance
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _), ?_⟩
      by_cases hH : H = 0
      · simp [aH, hH, sq_nonneg]
      · dsimp only [aH]
        have hterm : ∀ h : ℕ, ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y) ≤
            (M₁ * (2 * M₂)) ^ 2 := fun h => by
          have hint_sq : Integrable (fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2) (κc y) :=
            (integrable_const ((M₁ * (2 * M₂)) ^ 2)).mono'
              (((stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable.norm).pow 2)
              ((hy h).mono fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hz)
          calc ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)
              ≤ ∫ _z, ((M₁ * (2 * M₂)) ^ 2 : ℝ) ∂(κc y) := integral_mono_ae hint_sq (integrable_const _) (hy h)
            _ = (M₁ * (2 * M₂)) ^ 2 := by simp
        calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)
            ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, ((M₁ * (2 * M₂)) ^ 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm h) (by positivity)
          _ = (M₁ * (2 * M₂)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hH)]
    have haH_int_eq : ∀ H : ℕ, ∫ y, aH H y ∂ν =
        (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂ν := fun H => by
      have hterm_int : ∀ h : ℕ, Integrable (fun y =>
          ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)) ν := fun h => by
        have hsq_int : Integrable (fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2) ν :=
          (integrable_const ((M₁ * (2 * M₂)) ^ 2)).mono'
            (((stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable.norm).pow 2)
            ((hce_h_bdd h).mono fun z hz => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
        have hce_real : (fun y => ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)) =ᵐ[ν]
            ν[fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 |
              CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν Sc] := by
          filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν)
            (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc) hsq_int] with y hy
          rw [hy, CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply]
        exact integrable_condExp.congr hce_real.symm
      dsimp only [aH]
      rw [integral_const_mul, integral_finset_sum (Finset.range H) fun h _ => hterm_int h]
      congr 1; refine Finset.sum_congr rfl fun h _ => ?_
      have hsq_int : Integrable (fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2) ν :=
        (integrable_const ((M₁ * (2 * M₂)) ^ 2)).mono'
          (((stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable.norm).pow 2)
          ((hce_h_bdd h).mono fun z hz => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
      have hce_real : (fun y => ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)) =ᵐ[ν]
          ν[fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 |
            CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν Sc] := by
        filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν)
          (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc) hsq_int] with y hy
        rw [hy, CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply]
      exact (integral_congr_ae hce_real).trans (integral_condExp (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc))
    have haH_asm : ∀ H : ℕ, AEStronglyMeasurable (aH H) ν := fun H => by
      dsimp only [aH]
      refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun h _ => ?_)
      have hsq_int : Integrable (fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2) ν :=
        (integrable_const ((M₁ * (2 * M₂)) ^ 2)).mono'
          (((stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable.norm).pow 2)
          ((hce_h_bdd h).mono fun z hz => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2)
      have hce_real : (fun y => ∫ z, ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂(κc y)) =ᵐ[ν]
          ν[fun z => ‖(ν[fun z' => g z' * fb (intIter Sc h z') | D.ms]) z‖ ^ 2 |
            CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν Sc] := by
        filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν)
          (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc) hsq_int] with y hy
        rw [hy, CantorSzemeredi.Proof.ErgodicDecomp.fibre_apply]
      exact (stronglyMeasurable_condExp.mono (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν Sc)).aestronglyMeasurable.congr hce_real.symm
    have hInt_L0 : ∫ y, Llim y ∂ν = 0 := by
      have hlim_int := tendsto_integral_of_dominated_convergence (fun _ : Y => ((M₁ * (2 * M₂)) ^ 2 : ℝ))
        haH_asm (integrable_const _)
        (fun H => haH_bdd.mono fun y hy => by rw [Real.norm_eq_abs, abs_of_nonneg (hy H).1]; exact (hy H).2)
        (hconv_y.mono fun y ⟨L, _, hL⟩ => by change Tendsto (fun H => aH H y) atTop (𝓝 (limUnder atTop (fun H => aH H y))); rwa [hL.limUnder_eq])
      have hglob_real : Tendsto (fun H : ℕ => ∫ y, aH H y ∂ν) atTop (𝓝 0) := by
        refine hglob_zero.congr fun H => ?_
        rw [haH_int_eq H]; rfl
      exact tendsto_nhds_unique hlim_int hglob_real
    have hLlim_0 : Llim =ᵐ[ν] 0 := by
      have hL_nn : 0 ≤ᵐ[ν] Llim := hconv_y.mono fun y ⟨L, hLnn, hL⟩ => by
        change 0 ≤ limUnder atTop (fun H => aH H y); rwa [hL.limUnder_eq]
      have hL_int : Integrable Llim ν := by
        have hL_asm : AEStronglyMeasurable Llim ν :=
          aestronglyMeasurable_of_tendsto_ae atTop haH_asm
            (hconv_y.mono fun y ⟨L, _, hL⟩ => by change Tendsto (fun H => aH H y) atTop (𝓝 (limUnder atTop (fun H => aH H y))); rwa [hL.limUnder_eq])
        refine (integrable_const ((M₁ * (2 * M₂)) ^ 2)).mono' hL_asm ?_
        filter_upwards [hconv_y, haH_bdd] with y ⟨L, hLnn, hL⟩ hb
        dsimp only [Llim]; rw [hL.limUnder_eq, Real.norm_eq_abs, abs_of_nonneg hLnn]
        exact le_of_tendsto' hL fun H => (hb H).2
      exact (integral_eq_zero_iff_of_nonneg_ae hL_nn hL_int).mp hInt_L0
    filter_upwards [hconv_y, hLlim_0, ae_all_iff.2 hce_h] with y ⟨L, _, hL⟩ hL0 hyce
    have hL_eq0 : L = 0 := by
      have h1 : Llim y = 0 := hL0
      dsimp only [Llim] at h1; rwa [hL.limUnder_eq] at h1
    rw [hL_eq0] at hL
    have hC := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hL
    simp only [Complex.ofReal_zero] at hC
    refine hC.congr fun H => ?_
    dsimp only [Function.comp_apply]
    unfold cesaro
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; exact Finset.sum_congr rfl fun h _ =>
      congrArg Complex.ofReal (integral_congr_ae ((hyce h).symm.mono fun z hz => by dsimp only; rw [hz]))
  -- Density of `G_fun` in `L^2(μ)` for ANY Borel probability measure `μ` on `Y`
  have hG_dense : ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (x : Lp ℂ 2 μ) (η : ℝ), 0 < η →
      ∃ L : G_idx, (eLpNorm ((x : Y → ℂ) - G_fun L) 2 μ).toReal < η := by
    intro μ _ x η hη
    let toL : G_idx → Lp ℂ 2 μ := fun L =>
      ((memLp_top_of_bound (hG_m L).aestronglyMeasurable (hG_bdd L).choose
        (Eventually.of_forall (hG_bdd L).choose_spec.2)).mono_exponent le_top).toLp (G_fun L)
    let Dset : Set (Lp ℂ 2 μ) := Set.range toL
    have hD_add : ∀ {u v : Lp ℂ 2 μ}, u ∈ Dset → v ∈ Dset → u + v ∈ Dset := by
      rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
      refine ⟨L₁ ++ L₂, ?_⟩
      ext1
      filter_upwards [Lp.coeFn_add (toL L₁) (toL L₂),
        ((memLp_top_of_bound (hG_m L₁).aestronglyMeasurable (hG_bdd L₁).choose (Eventually.of_forall (hG_bdd L₁).choose_spec.2)).mono_exponent le_top).coeFn_toLp,
        ((memLp_top_of_bound (hG_m L₂).aestronglyMeasurable (hG_bdd L₂).choose (Eventually.of_forall (hG_bdd L₂).choose_spec.2)).mono_exponent le_top).coeFn_toLp,
        ((memLp_top_of_bound (hG_m (L₁ ++ L₂)).aestronglyMeasurable (hG_bdd (L₁ ++ L₂)).choose (Eventually.of_forall (hG_bdd (L₁ ++ L₂)).choose_spec.2)).mono_exponent le_top).coeFn_toLp]
        with z h1 h2 h3 h4
      dsimp only [toL] at h1 ⊢
      rw [h1, Pi.add_apply, h2, h3, h4]; dsimp only [G_fun]; rw [List.map_append, List.sum_append]
    have hD_cl_add : ∀ {u v : Lp ℂ 2 μ}, u ∈ closure Dset → v ∈ closure Dset → u + v ∈ closure Dset := by
      intro u v hu hv
      rw [Metric.mem_closure_iff] at hu hv ⊢; intro ε hε
      obtain ⟨u', hu', hdu⟩ := hu (ε / 2) (half_pos hε)
      obtain ⟨v', hv', hdv⟩ := hv (ε / 2) (half_pos hε)
      refine ⟨u' + v', hD_add hu' hv', ?_⟩
      rw [dist_eq_norm] at hdu hdv ⊢
      have e1 : u + v - (u' + v') = (u - u') + (v - v') := by abel
      rw [e1]; linarith [norm_add_le (u - u') (v - v')]
    have hcoeff_dense : Dense coeff := by
      intro z; rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
      refine ⟨((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I, ⟨(q₁, q₂), rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hre : |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).re| < ε / 2 := by
        have e : (z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).re = z.re - (q₁ : ℝ) := by simp
        rw [e, abs_of_pos (by linarith)]; linarith
      have him : |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).im| < ε / 2 := by
        have e : (z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).im = z.im - (q₂ : ℝ) := by simp
        rw [e, abs_of_pos (by linarith)]; linarith
      linarith [Complex.norm_le_abs_re_add_abs_im (z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I))]
    have hD_ind_P : ∀ s (hs : s ∈ P) (c : ℂ),
        (memLp_indicator_const 2 (hPm s hs).nullMeasurableSet c (Or.inr (measure_ne_top μ s))).toLp _ ∈ closure Dset := by
      intro s hs c
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hqc, hdq⟩ := Metric.mem_closure_iff.mp (hcoeff_dense c) ε hε
      let L : G_idx := [(⟨q, hqc⟩, ⟨s, hs⟩)]
      refine ⟨_, ⟨L, rfl⟩, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsub : s.indicator (fun _ => c) - G_fun L = s.indicator (fun _ => c - q) := by
        funext z; simp [G_fun, L]; by_cases hz : z ∈ s <;> simp [hz]
      rw [hsub]
      have hle : eLpNorm (s.indicator (fun _ => c - q)) 2 μ ≤ ENNReal.ofReal (dist c q) := by
        refine (eLpNorm_indicator_le _ (hPm s hs).nullMeasurableSet).trans ?_
        calc eLpNorm (fun _ : Y => c - q) 2 μ ≤ eLpNorm (fun _ : Y => c - q) ⊤ μ :=
              eLpNorm_le_eLpNorm_of_exponent_le le_top
          _ ≤ ENNReal.ofReal ‖c - q‖ := by
              rw [eLpNorm_exponent_top aestronglyMeasurable_const]
              exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ => le_rfl)
          _ = ENNReal.ofReal (dist c q) := by rw [dist_eq_norm]
      exact (ENNReal.toReal_le_of_le_ofReal dist_nonneg hle).trans_lt hdq
    have hD_ind_all : ∀ (s : Set Y) (hs : MeasurableSet s) (c : ℂ),
        (memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top μ s))).toLp _ ∈ closure Dset := by
      intro s hs
      refine MeasurableSpace.induction_on_inter hPgen hPpi ?_ hD_ind_P ?_ ?_ s hs
      · intro c
        have h0 : (memLp_indicator_const 2 MeasurableSet.empty.nullMeasurableSet c (Or.inr (measure_ne_top μ ∅))).toLp _ =
            ((memLp_top_of_bound (hG_m []).aestronglyMeasurable (hG_bdd []).choose
              (Eventually.of_forall (hG_bdd []).choose_spec.2)).mono_exponent le_top).toLp (G_fun []) := by
          ext1; filter_upwards [(memLp_indicator_const 2 MeasurableSet.empty.nullMeasurableSet c (Or.inr (measure_ne_top μ ∅))).coeFn_toLp,
            ((memLp_top_of_bound (hG_m []).aestronglyMeasurable (hG_bdd []).choose
              (Eventually.of_forall (hG_bdd []).choose_spec.2)).mono_exponent le_top).coeFn_toLp] with z h1 h2
          rw [h1, h2]; simp [G_fun]
        rw [h0]; exact subset_closure ⟨[], rfl⟩
      · intro t ht iht c
        have h1m := memLp_indicator_const 2 ht.compl.nullMeasurableSet c (Or.inr (measure_ne_top μ tᶜ))
        have h2m := memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet c (Or.inr (measure_ne_top μ Set.univ))
        have h3m := memLp_indicator_const 2 ht.nullMeasurableSet (-c) (Or.inr (measure_ne_top μ t))
        have heq : h1m.toLp _ = h2m.toLp _ + h3m.toLp _ := by
          ext1; filter_upwards [h1m.coeFn_toLp, Lp.coeFn_add (h2m.toLp _) (h3m.toLp _),
            h2m.coeFn_toLp, h3m.coeFn_toLp] with z h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]; by_cases hz : z ∈ t <;> simp [hz]
        rw [heq]; exact hD_cl_add (hD_ind_P Set.univ (Set.mem_insert _ _) c) (iht (-c))
      · intro fs hd hfm ihf c
        have hfin : ∀ n : ℕ, (memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))).toLp _ ∈ closure Dset := by
          intro n; induction n with
          | zero =>
            have h0m := memLp_indicator_const 2
              (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < 0) => hfm k).nullMeasurableSet c
              (Or.inr (measure_ne_top μ _))
            have h0 : h0m.toLp _ = ((memLp_top_of_bound (hG_m []).aestronglyMeasurable (hG_bdd []).choose
                (Eventually.of_forall (hG_bdd []).choose_spec.2)).mono_exponent le_top).toLp (G_fun []) := by
              ext1; filter_upwards [h0m.coeFn_toLp,
                ((memLp_top_of_bound (hG_m []).aestronglyMeasurable (hG_bdd []).choose
                  (Eventually.of_forall (hG_bdd []).choose_spec.2)).mono_exponent le_top).coeFn_toLp] with z h1 h2
              rw [h1, h2]; simp [G_fun]
            rw [h0]; exact subset_closure ⟨[], rfl⟩
          | succ n ih =>
            have hdj : Disjoint (⋃ k < n, fs k) (fs n) :=
              Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
            have hm1 := memLp_indicator_const 2
              (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n + 1) => hfm k).nullMeasurableSet c
              (Or.inr (measure_ne_top μ _))
            have hm2 := memLp_indicator_const 2
              (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
              (Or.inr (measure_ne_top μ _))
            have hm3 := memLp_indicator_const 2 (hfm n).nullMeasurableSet c (Or.inr (measure_ne_top μ _))
            have heq : hm1.toLp _ = hm2.toLp _ + hm3.toLp _ := by
              ext1; filter_upwards [hm1.coeFn_toLp, Lp.coeFn_add (hm2.toLp _) (hm3.toLp _),
                hm2.coeFn_toLp, hm3.coeFn_toLp] with z h1 h2 h3 h4
              rw [h1, h2, Pi.add_apply, h3, h4]
              have hbi := congrFun (Set.indicator_union_of_disjoint hdj (fun _ => c)) z
              rw [← Set.biUnion_lt_succ] at hbi; exact hbi
            rw [heq]; exact hD_cl_add ih (ihf n c)
        rw [← closure_closure (s := Dset), Metric.mem_closure_iff]; intro ε hε
        obtain ⟨δ₀, hδ₀, hδ₀s⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2) ENNReal.ofNat_ne_top c
          (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
        have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, fs i) \ ⋃ k < n, fs k) := fun n =>
          (MeasurableSet.iUnion hfm).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k)
        have hanti : Antitone fun n : ℕ => (⋃ i, fs i) \ ⋃ k < n, fs k := fun m n hmn =>
          Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
            Set.subset_iUnion₂ (s := fun k (_ : k < n) => fs k) k (lt_of_lt_of_le hk hmn))
        have hinter : ⋂ n : ℕ, ((⋃ i, fs i) \ ⋃ k < n, fs k) = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun z hz => by
            have h1 := Set.mem_iInter.1 hz
            obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
            exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
        have hlim : Tendsto (fun n : ℕ => μ ((⋃ i, fs i) \ ⋃ k < n, fs k)) atTop (𝓝 0) := by
          have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hRm n).nullMeasurableSet) hanti
            ⟨0, measure_ne_top μ _⟩
          rwa [hinter, measure_empty] at h
        obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hδ₀))).exists
        refine ⟨_, hfin n, ?_⟩
        rw [Lp.dist_edist, Lp.edist_toLp_toLp]
        have hsub : ((⋃ i, fs i).indicator fun _ => c) - ((⋃ k < n, fs k).indicator fun _ => c) =
            ((⋃ i, fs i) \ ⋃ k < n, fs k).indicator fun _ => c := by
          funext z
          by_cases h2 : z ∈ ⋃ k < n, fs k
          · have h3 : z ∈ ⋃ i, fs i := by obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
            simp [h2, h3]
          · by_cases h3 : z ∈ ⋃ i, fs i
            · have h4 : z ∈ (⋃ i, fs i) \ ⋃ k < n, fs k := ⟨h3, h2⟩
              simp [h2, h3, h4]
            · simp [h2, h3, show z ∉ (⋃ i, fs i) \ ⋃ k < n, fs k from fun h => h3 h.1]
        rw [hsub]
        exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hδ₀s _ hn.le (hRm n).nullMeasurableSet)).trans_lt
          (half_lt_self hε)
    have hx_cl : x ∈ closure Dset := by
      rw [← closure_closure (s := Dset), Metric.mem_closure_iff]; intro ε hε
      have key := @MemLp.induction_dense Y ℂ _ _ 2 μ ENNReal.ofNat_ne_top
        (fun g => ∃ hg : MemLp g 2 μ, hg.toLp g ∈ closure Dset)
        (by intro c s hs _ δ _
            refine ⟨s.indicator fun _ => c, by simp,
              memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top μ s)), hD_ind_all s hs c⟩)
        (fun u v ⟨hu, huD⟩ ⟨hv, hvD⟩ => ⟨hu.add hv, by
          have heq : (hu.add hv).toLp (u + v) = hu.toLp u + hv.toLp v := by
            ext1; filter_upwards [(hu.add hv).coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
              hu.coeFn_toLp, hv.coeFn_toLp] with z h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
          rw [heq]; exact hD_cl_add huD hvD⟩)
        (x : Y → ℂ) (Lp.memLp x) (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
      obtain ⟨g, hge, hg, hgD⟩ := key
      refine ⟨hg.toLp g, hgD, ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have hle : eLpNorm (⇑(x - hg.toLp g)) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
        refine (eLpNorm_congr_ae ?_).trans_le hge
        filter_upwards [Lp.coeFn_sub x (hg.toLp g), hg.coeFn_toLp] with z h1 h2
        simp only [h1, Pi.sub_apply, h2]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle).trans_lt (half_lt_self hε)
    obtain ⟨_, ⟨L, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hx_cl η hη
    refine ⟨L, ?_⟩
    rw [dist_eq_norm, Lp.norm_def] at hd
    let hGL2 : MemLp (G_fun L) 2 μ := (memLp_top_of_bound (hG_m L).aestronglyMeasurable (hG_bdd L).choose
      (Eventually.of_forall (hG_bdd L).choose_spec.2)).mono_exponent le_top
    have heq : eLpNorm ((x : Y → ℂ) - G_fun L) 2 μ = eLpNorm (⇑(x - hGL2.toLp (G_fun L))) 2 μ :=
      eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub x (hGL2.toLp (G_fun L)), hGL2.coeFn_toLp] with z h1 h2
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2])
    rwa [heq]
  -- Conclude `IsRelativelyWeaklyMixing (κc y) Sc D` via `hPub.ghwxz26_rwm_power`
  have hce_G : ∀ L : G_idx, ∀ᵐ y ∂ν, (κc y)[G_fun L | D.ms] =ᵐ[κc y] ν[G_fun L | D.ms] := fun L =>
    c5a_condExp_ergodic_comp ν Sc hSc D hD_cg hRWM_Sc (G_fun L)
      (memLp_top_of_bound (hG_m L).aestronglyMeasurable (hG_bdd L).choose (Eventually.of_forall (hG_bdd L).choose_spec.2))
  filter_upwards [hErg, ae_all_iff.2 fun L₁ => ae_all_iff.2 fun L₂ => hpair_zero L₁ L₂,
    ae_all_iff.2 hce_G] with y hyErg hy_zero hy_ceG
  haveI : IsProbabilityMeasure (κc y) := inferInstance
  let μ := κc y
  refine (hPub.ghwxz26_rwm_power Y μ Sc hyErg.toMeasurePreserving D hD_Sc).2.mpr ?_
  intro f g hf_top hg_top hfD0
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨fb, Mf, hfb_m, hfb_b, hffb⟩ := c5a_rep hf_top
  obtain ⟨gb, Mg, hgb_m, hgb_b, hggb⟩ := c5a_rep hg_top
  have hMf : 0 ≤ max 1 Mf := by positivity
  let Mf' : ℝ := max 1 Mf
  have hfb_b' : ∀ z, ‖fb z‖ ≤ Mf' := fun z => (hfb_b z).trans (le_max_right _ _)
  let δ₁ : ℝ := Real.sqrt (ε / (12 * Mf' ^ 2))
  have hδ₁ : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨L₁, hL₁⟩ := hG_dense μ ((hg_top.mono_exponent le_top).toLp g) δ₁ hδ₁
  obtain ⟨M₁, hM₁, hM₁b⟩ := hG_bdd L₁
  let M₁' : ℝ := max 1 M₁
  have hM₁b' : ∀ z, ‖G_fun L₁ z‖ ≤ M₁' := fun z => (hM₁b z).trans (le_max_right _ _)
  let δ₂ : ℝ := Real.sqrt (ε / (48 * M₁' ^ 2))
  have hδ₂ : 0 < δ₂ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨L₂, hL₂⟩ := hG_dense μ ((hf_top.mono_exponent le_top).toLp f) δ₂ hδ₂
  let g' : Y → ℂ := G_fun L₁
  let f' : Y → ℂ := fun z => G_fun L₂ z - (ν[G_fun L₂ | D.ms]) z
  have hzero12 := Metric.tendsto_atTop.mp (hy_zero L₁ L₂) (ε / 6) (by positivity)
  obtain ⟨H₀, hH₀⟩ := hzero12
  refine ⟨max 1 H₀, fun H hH => ?_⟩
  rw [dist_zero_right]
  have hHpos : 0 < H := lt_of_lt_of_le one_pos (le_trans (le_max_left 1 H₀) hH)
  -- Norm bound for each term `h : ℕ`
  have hterm_le : ∀ h : ℕ,
      ∫ z, ‖(μ[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ ≤
        3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
        3 * ∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ := fun h => by
    have hf2_diff : (eLpNorm (f - f') 2 μ).toReal ≤ 2 * δ₂ := by
      have h1 : (eLpNorm (f - G_fun L₂) 2 μ).toReal < δ₂ := by
        have hf2 : MemLp f 2 μ := hf_top.mono_exponent le_top
        have heq : eLpNorm (f - G_fun L₂) 2 μ = eLpNorm ((hf2.toLp f : Y → ℂ) - G_fun L₂) 2 μ :=
          eLpNorm_congr_ae (hf2.coeFn_toLp.symm.mono fun z hz => by
            simp only [Pi.sub_apply]; rw [hz])
        rwa [heq]
      have h2 : f - f' =ᵐ[μ] (f - G_fun L₂) - μ[f - G_fun L₂ | D.ms] := by
        have hsub_ce : μ[f - G_fun L₂ | D.ms] =ᵐ[μ] μ[f | D.ms] - μ[G_fun L₂ | D.ms] :=
          condExp_sub (hf_top.integrable le_top) ((memLp_top_of_bound (hG_m L₂).aestronglyMeasurable (hG_bdd L₂).choose
            (Eventually.of_forall (hG_bdd L₂).choose_spec.2)).integrable le_top) D.ms
        filter_upwards [hsub_ce, hfD0, hy_ceG L₂] with z hs h0 hG
        change μ[G_fun L₂ | D.ms] z = ν[G_fun L₂ | D.ms] z at hG
        simp only [Pi.sub_apply, f', hs, h0, Pi.zero_apply, zero_sub, hG]; ring
      have hmem_d : MemLp (f - G_fun L₂) 2 μ :=
        (hf_top.mono_exponent le_top).sub ((memLp_top_of_bound (hG_m L₂).aestronglyMeasurable (hG_bdd L₂).choose
          (Eventually.of_forall (hG_bdd L₂).choose_spec.2)).mono_exponent le_top)
      have hce_le : eLpNorm (μ[f - G_fun L₂ | D.ms]) 2 μ ≤ eLpNorm (f - G_fun L₂) 2 μ :=
        eLpNorm_condExp_le_eLpNorm (m := D.ms) (μ := μ) (p := 2) (f - G_fun L₂) one_le_two
      have htri : eLpNorm (f - f') 2 μ ≤ eLpNorm (f - G_fun L₂) 2 μ + eLpNorm (μ[f - G_fun L₂ | D.ms]) 2 μ := by
        rw [eLpNorm_congr_ae h2]
        exact eLpNorm_sub_le (f := f - G_fun L₂) (g := μ[f - G_fun L₂ | D.ms]) (p := 2) (μ := μ) one_le_two
      have h2le : eLpNorm (f - f') 2 μ ≤ eLpNorm (f - G_fun L₂) 2 μ + eLpNorm (f - G_fun L₂) 2 μ :=
        htri.trans (add_le_add_right hce_le _)
      have hfin : eLpNorm (f - G_fun L₂) 2 μ ≠ ⊤ := hmem_d.eLpNorm_lt_top.ne
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) h2le
      rw [ENNReal.toReal_add hfin hfin] at hto
      linarith
    have hg2_diff : (eLpNorm (g - g') 2 μ).toReal < δ₁ := by
      have hg2 : MemLp g 2 μ := hg_top.mono_exponent le_top
      have heq : eLpNorm (g - g') 2 μ = eLpNorm ((hg2.toLp g : Y → ℂ) - G_fun L₁) 2 μ :=
        eLpNorm_congr_ae (hg2.coeFn_toLp.symm.mono fun z hz => by
          dsimp only [g']; simp only [Pi.sub_apply]; rw [hz])
      rwa [heq]
    let t1 : Y → ℂ := fun z' => (g z' - g' z') * f (intIter Sc h z')
    let t2 : Y → ℂ := fun z' => g' z' * (f (intIter Sc h z') - f' (intIter Sc h z'))
    let t3 : Y → ℂ := fun z' => g' z' * f' (intIter Sc h z')
    have hsplit : (fun z' => g z' * f (intIter Sc h z')) = fun z' => (t1 z' + t2 z') + t3 z' := by
      funext z'; dsimp only [t1, t2, t3]; ring
    have hmp_h : MeasurePreserving (intIter Sc h) μ μ := measurePreserving_intIter Sc hyErg.toMeasurePreserving h
    have hf'_mem2 : MemLp f' 2 μ := by
      have hG2_mem : MemLp (G_fun L₂) 2 μ :=
        (memLp_top_of_bound (hG_m L₂).aestronglyMeasurable (hG_bdd L₂).choose
          (Eventually.of_forall (hG_bdd L₂).choose_spec.2)).mono_exponent le_top
      have hce2 : MemLp (μ[G_fun L₂ | D.ms]) 2 μ :=
        (eLpNorm_condExp_le_eLpNorm (m := D.ms) (μ := μ) (p := 2) (G_fun L₂) one_le_two).trans_lt hG2_mem.eLpNorm_lt_top
      exact hG2_mem.sub (hce2.ae_eq (hy_ceG L₂))
    have ht1_mem : MemLp t1 2 μ := by
      have h1 : MemLp (fun z' => g z' - g' z') 2 μ :=
        (hg_top.mono_exponent le_top).sub ((memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁'
          (Eventually.of_forall hM₁b')).mono_exponent le_top)
      have h2 : MemLp (fun z' => f (intIter Sc h z')) ⊤ μ := hf_top.comp_measurePreserving hmp_h
      exact (h2.fun_mul h1).ae_eq (Eventually.of_forall fun z' => mul_comm _ _)
    have ht2_mem : MemLp t2 2 μ := by
      have hdiff2 : MemLp (fun z' => f (intIter Sc h z') - f' (intIter Sc h z')) 2 μ :=
        ((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h
      exact (memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁' (Eventually.of_forall hM₁b')).fun_mul hdiff2
    have ht3_mem : MemLp t3 2 μ :=
      (memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁' (Eventually.of_forall hM₁b')).fun_mul
        (hf'_mem2.comp_measurePreserving hmp_h)
    have hce_split : μ[fun z' => g z' * f (intIter Sc h z') | D.ms] =ᵐ[μ]
        fun z => (μ[t1 | D.ms]) z + (μ[t2 | D.ms]) z + (μ[t3 | D.ms]) z := by
      rw [hsplit]
      have h1 := condExp_add ((ht1_mem.add ht2_mem).integrable one_le_two) (ht3_mem.integrable one_le_two) D.ms
      have h2 := condExp_add (ht1_mem.integrable one_le_two) (ht2_mem.integrable one_le_two) D.ms
      filter_upwards [h1, h2] with z hz1 hz2
      change μ[t1 + t2 + t3 | D.ms] z = _
      simp only [Pi.add_apply] at hz1 hz2; rw [hz1, hz2]
    have hce_mem2 : ∀ (w : Y → ℂ), MemLp w 2 μ → Integrable (fun z => ‖(μ[w | D.ms]) z‖ ^ 2) μ ∧
        ∫ z, ‖(μ[w | D.ms]) z‖ ^ 2 ∂μ ≤ (eLpNorm w 2 μ).toReal ^ 2 := fun w hw => by
      have hwD : MemLp (μ[w | D.ms]) 2 μ :=
        (eLpNorm_condExp_le_eLpNorm (m := D.ms) (μ := μ) (p := 2) w one_le_two).trans_lt hw.eLpNorm_lt_top
      refine ⟨hwD.norm.integrable_sq, ?_⟩
      rw [← c5a_toReal_eLpNorm_two_sq hwD.aestronglyMeasurable]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hw.eLpNorm_lt_top.ne (eLpNorm_condExp_le_eLpNorm (m := D.ms) (μ := μ) (p := 2) w one_le_two)) 2
    have ht1_norm : (eLpNorm t1 2 μ).toReal ^ 2 ≤ Mf' ^ 2 * δ₁ ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq ht1_mem.aestronglyMeasurable]
      have hle_pt : ∀ᵐ z' ∂μ, ‖t1 z'‖ ^ 2 ≤ Mf' ^ 2 * ‖g z' - g' z'‖ ^ 2 := by
        filter_upwards [hmp_h.quasiMeasurePreserving.ae_eq_comp hffb] with z' hz'
        simp only [Function.comp_apply] at hz'
        dsimp only [t1]; rw [hz', norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfb_b' _) 2) (sq_nonneg _)
      have hgg'_sq : Integrable (fun z' => ‖g z' - g' z'‖ ^ 2) μ :=
        ((hg_top.mono_exponent le_top).sub ((memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁'
          (Eventually.of_forall hM₁b')).mono_exponent le_top)).norm.integrable_sq
      calc ∫ z', ‖t1 z'‖ ^ 2 ∂μ ≤ ∫ z', Mf' ^ 2 * ‖g z' - g' z'‖ ^ 2 ∂μ :=
            integral_mono_ae ht1_mem.norm.integrable_sq (hgg'_sq.const_mul _) hle_pt
        _ = Mf' ^ 2 * ∫ z', ‖g z' - g' z'‖ ^ 2 ∂μ := integral_const_mul _ _
        _ = Mf' ^ 2 * (eLpNorm (g - g') 2 μ).toReal ^ 2 := by
            have h1 : (fun z' => ‖g z' - g' z'‖ ^ 2) = fun z' => ‖(g - g') z'‖ ^ 2 := rfl
            have hmem_gg' : MemLp (g - g') 2 μ :=
              (hg_top.mono_exponent le_top).sub ((memLp_top_of_bound (hG_m L₁).aestronglyMeasurable M₁'
                (Eventually.of_forall hM₁b')).mono_exponent le_top)
            rw [h1, ← c5a_toReal_eLpNorm_two_sq hmem_gg'.aestronglyMeasurable]
        _ ≤ Mf' ^ 2 * δ₁ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hg2_diff.le 2) (sq_nonneg _)
    have ht2_norm : (eLpNorm t2 2 μ).toReal ^ 2 ≤ M₁' ^ 2 * (2 * δ₂) ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq ht2_mem.aestronglyMeasurable]
      have hff'_sq : Integrable (fun z' => ‖(f - f') (intIter Sc h z')‖ ^ 2) μ :=
        (((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h).norm.integrable_sq
      calc ∫ z', ‖t2 z'‖ ^ 2 ∂μ ≤ ∫ z', M₁' ^ 2 * ‖(f - f') (intIter Sc h z')‖ ^ 2 ∂μ :=
            integral_mono ht2_mem.norm.integrable_sq (hff'_sq.const_mul _) fun z' => by
              dsimp only [t2]; rw [Pi.sub_apply, norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM₁b' z') 2) (sq_nonneg _)
        _ = M₁' ^ 2 * ∫ z', ‖(f - f') (intIter Sc h z')‖ ^ 2 ∂μ := integral_const_mul _ _
        _ = M₁' ^ 2 * (eLpNorm (f - f') 2 μ).toReal ^ 2 := by
            have hcomp_eq : (fun z' => ‖(f - f') (intIter Sc h z')‖ ^ 2) =
                fun z' => ‖((f - f') ∘ intIter Sc h) z'‖ ^ 2 := rfl
            rw [hcomp_eq, ← c5a_toReal_eLpNorm_two_sq (((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h).aestronglyMeasurable,
              eLpNorm_comp_measurePreserving ((hf_top.mono_exponent le_top).sub hf'_mem2).aestronglyMeasurable hmp_h]
        _ ≤ M₁' ^ 2 * (2 * δ₂) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hf2_diff 2) (sq_nonneg _)
    have hpt3 : ∀ᵐ z ∂μ, ‖(μ[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ≤
        3 * ‖(μ[t1 | D.ms]) z‖ ^ 2 + 3 * ‖(μ[t2 | D.ms]) z‖ ^ 2 + 3 * ‖(μ[t3 | D.ms]) z‖ ^ 2 := by
      filter_upwards [hce_split] with z hz
      rw [hz]
      have htri : ‖(μ[t1 | D.ms]) z + (μ[t2 | D.ms]) z + (μ[t3 | D.ms]) z‖ ≤
          ‖(μ[t1 | D.ms]) z‖ + ‖(μ[t2 | D.ms]) z‖ + ‖(μ[t3 | D.ms]) z‖ := by
        linarith [norm_add_le ((μ[t1 | D.ms]) z + (μ[t2 | D.ms]) z) ((μ[t3 | D.ms]) z),
          norm_add_le ((μ[t1 | D.ms]) z) ((μ[t2 | D.ms]) z)]
      have hsq3 : (‖(μ[t1 | D.ms]) z‖ + ‖(μ[t2 | D.ms]) z‖ + ‖(μ[t3 | D.ms]) z‖) ^ 2 ≤
          3 * ‖(μ[t1 | D.ms]) z‖ ^ 2 + 3 * ‖(μ[t2 | D.ms]) z‖ ^ 2 + 3 * ‖(μ[t3 | D.ms]) z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(μ[t1 | D.ms]) z‖ - ‖(μ[t2 | D.ms]) z‖),
          sq_nonneg (‖(μ[t2 | D.ms]) z‖ - ‖(μ[t3 | D.ms]) z‖),
          sq_nonneg (‖(μ[t3 | D.ms]) z‖ - ‖(μ[t1 | D.ms]) z‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq3
    have hgf_mem : MemLp (fun z' => g z' * f (intIter Sc h z')) 2 μ :=
      (hg_top.fun_mul (hf_top.comp_measurePreserving hmp_h)).mono_exponent le_top
    have hi1 := (hce_mem2 t1 ht1_mem).1
    have hi2 := (hce_mem2 t2 ht2_mem).1
    have hi3 := (hce_mem2 t3 ht3_mem).1
    have hi12 : Integrable (fun x => 3 * ‖(μ[t1 | D.ms]) x‖ ^ 2 + 3 * ‖(μ[t2 | D.ms]) x‖ ^ 2) μ :=
      (hi1.const_mul 3).add (hi2.const_mul 3)
    have hi123 : Integrable (fun x => (3 * ‖(μ[t1 | D.ms]) x‖ ^ 2 + 3 * ‖(μ[t2 | D.ms]) x‖ ^ 2) + 3 * ‖(μ[t3 | D.ms]) x‖ ^ 2) μ :=
      hi12.add (hi3.const_mul 3)
    have hI := integral_mono_ae (hce_mem2 _ hgf_mem).1 hi123 hpt3
    rw [integral_add hi12 (hi3.const_mul 3), integral_add (hi1.const_mul 3) (hi2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hI
    linarith [(hce_mem2 t1 ht1_mem).2, (hce_mem2 t2 ht2_mem).2, ht1_norm, ht2_norm]
  -- Combine Cesaro average bound
  have hreal_ces : ‖cesaro H (fun h : ℕ => ∫ z, ‖(μ[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ)‖ =
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(μ[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ := by
    unfold cesaro
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hzero_H : (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ < ε / 6 := by
    have h1 := hH₀ H (le_trans (le_max_right 1 H₀) hH)
    rw [dist_zero_right] at h1
    have h2 : ‖cesaro H (fun h : ℕ => ((∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ : ℝ) : ℂ))‖ =
        (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ := by
      unfold cesaro
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    rwa [← h2]
  have hδ1_sq : 3 * (Mf' ^ 2 * δ₁ ^ 2) = ε / 4 := by
    dsimp only [δ₁]; rw [Real.sq_sqrt (by positivity)]; field_simp [show (Mf' : ℝ) ≠ 0 by positivity]; ring
  have hδ2_sq : 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) = ε / 4 := by
    dsimp only [δ₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [show (M₁' : ℝ) ≠ 0 by positivity]; ring
  rw [hreal_ces]
  calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(μ[fun z' => g z' * f (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ
      ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
          3 * ∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm_le h) (by positivity)
    _ = 3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
        3 * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ z, ‖(μ[fun z' => g' z' * f' (intIter Sc h z') | D.ms]) z‖ ^ 2 ∂μ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
          mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hHpos.ne'), one_mul]; ring
    _ < ε := by linarith

/-! ### Block 3 helpers: empirical measure, continuous `L^1` density, distal pullback/join, old-product RWM -/

private lemma c5a_prob_ext_of_cont {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ F : C(X, ℂ), ∫ x, F x ∂μ₁ = ∫ x, F x ∂μ₂) : μ₁ = μ₂ := by
  let p₁ : ProbabilityMeasure X := ⟨μ₁, inferInstance⟩
  let p₂ : ProbabilityMeasure X := ⟨μ₂, inferInstance⟩
  have heq : p₁ = p₂ := by
    have ht : Tendsto (fun _ : ℕ => p₁) atTop (𝓝 p₂) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
        let fC : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
        have hf1 : Integrable (fun x => (f x : ℝ)) μ₁ :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hf2 : Integrable (fun x => (f x : ℝ)) μ₂ :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hC := h fC
        have h1 : ∫ x, fC x ∂μ₁ = ((∫ x, f x ∂μ₁ : ℝ) : ℂ) := Complex.ofRealCLM.integral_comp_comm hf1
        have h2 : ∫ x, fC x ∂μ₂ = ((∫ x, f x ∂μ₂ : ℝ) : ℂ) := Complex.ofRealCLM.integral_comp_comm hf2
        have hR : ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := Complex.ofReal_injective (by rw [← h1, ← h2, hC])
        change Tendsto (fun _ : ℕ => ∫ x, f x ∂μ₁) atTop (𝓝 (∫ x, f x ∂μ₂))
        rw [hR]; exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds ht
  exact congrArg Subtype.val heq

private lemma c5a_exists_empirical_measure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (U : X ≃ₜ X) (z₀ : X)
    (hconv : ∀ F : C(X, ℂ), ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => F ((U^[n]) z₀))) atTop (𝓝 L)) :
    ∃ (mW : Measure X) (_ : IsProbabilityMeasure mW),
      MeasurePreserving U.toMeasurableEquiv mW mW ∧
      ∀ F : C(X, ℂ), Tendsto (fun N => cesaro N (fun n : ℕ => F ((U^[n]) z₀))) atTop (𝓝 (∫ w, F w ∂mW)) := by
  let νN : ℕ → ProbabilityMeasure X := fun N =>
    ⟨(((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1), Measure.dirac ((U^[n]) z₀),
      ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        have hsum : (∑ n ∈ Finset.range (N + 1), Measure.dirac ((U^[n]) z₀)) Set.univ = ((N + 1 : ℕ) : ℝ≥0∞) := by
          clear * -
          induction (N + 1) with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Measure.add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ]; simp
        rw [hsum]; exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩⟩
  obtain ⟨mWp, _, φ, hφ_mono, hφ_tendsto⟩ := isCompact_univ.tendsto_subseq (fun N => Set.mem_univ (νN N))
  let mW : Measure X := (mWp : Measure X)
  haveI : IsProbabilityMeasure mW := mWp.prop
  have hint_νN : ∀ (N : ℕ) (f : C(X, ℂ)),
      ∫ w, f w ∂(νN N : Measure X) = cesaro (N + 1) (fun n : ℕ => f ((U^[n]) z₀)) := by
    intro N f
    have hsum_int : ∀ (m : ℕ),
        ∫ w, f w ∂(∑ n ∈ Finset.range m, Measure.dirac ((U^[n]) z₀)) =
          ∑ n ∈ Finset.range m, f ((U^[n]) z₀) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hd : Integrable f (Measure.dirac ((U^[m]) z₀)) := integrable_dirac enorm_lt_top
        have h1 : Integrable f (∑ n ∈ Finset.range m, Measure.dirac ((U^[n]) z₀)) := by
          clear ih hd; induction m with
          | zero => simp [integrable_zero_measure]
          | succ m ih' => rw [Finset.sum_range_succ]; exact ih'.add_measure (integrable_dirac enorm_lt_top)
        rw [integral_add_measure h1 hd, ih, integral_dirac]
    change ∫ w, f w ∂((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1), Measure.dirac ((U^[n]) z₀)) = _
    rw [integral_smul_measure, hsum_int (N + 1)]
    unfold cesaro
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]; push_cast; rfl
  have htendsto_C : ∀ f : C(X, ℂ),
      Tendsto (fun k => ∫ w, f w ∂(νN (φ k) : Measure X)) atTop (𝓝 (∫ w, f w ∂mW)) := by
    intro f
    let fre : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun w => (f w).re, Complex.continuous_re.comp f.continuous⟩
    let fim : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun w => (f w).im, Complex.continuous_im.comp f.continuous⟩
    have hre := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fre
    have him := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fim
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hIntC : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        ((∫ w, fre w ∂μ : ℝ) : ℂ) + ((∫ w, fim w ∂μ : ℝ) : ℂ) * Complex.I = ∫ w, f w ∂μ := by
      intro μ _
      have hint : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hr : ∫ w, fre w ∂μ = (∫ w, f w ∂μ).re := Complex.reCLM.integral_comp_comm hint
      have hi : ∫ w, fim w ∂μ = (∫ w, f w ∂μ).im := Complex.imCLM.integral_comp_comm hint
      rw [hr, hi]; exact Complex.re_add_im _
    rw [hIntC mW] at hcomb
    exact hcomb.congr fun k => hIntC (νN (φ k) : Measure X)
  have hmp : MeasurePreserving U.toMeasurableEquiv mW mW := by
    refine ⟨U.continuous.measurable, ?_⟩
    haveI : IsProbabilityMeasure (mW.map U) := isProb_map U.continuous.measurable
    refine c5a_prob_ext_of_cont (mW.map U) mW fun f => ?_
    rw [integral_map U.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let fU : C(X, ℂ) := ⟨fun w => f (U w), f.continuous.comp U.continuous⟩
    have hdiff0 : Tendsto (fun k => ∫ w, fU w ∂(νN (φ k) : Measure X) - ∫ w, f w ∂(νN (φ k) : Measure X))
        atTop (𝓝 0) := by
      have htel : ∀ N : ℕ, ∫ w, fU w ∂(νN N : Measure X) - ∫ w, f w ∂(νN N : Measure X) =
          (((N + 1 : ℕ) : ℂ)⁻¹) * (f ((U^[N + 1]) z₀) - f z₀) := by
        intro N; rw [hint_νN N fU, hint_νN N f]; unfold cesaro
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        have hsh : ∀ n : ℕ, fU ((U^[n]) z₀) = f ((U^[n + 1]) z₀) := fun n => by
          simp [fU, Function.iterate_succ_apply']
        simp_rw [hsh]
        exact Finset.sum_range_sub (fun n => f ((U^[n]) z₀)) (N + 1)
      have hbd : ∀ N : ℕ, ‖∫ w, fU w ∂(νN N : Measure X) - ∫ w, f w ∂(νN N : Measure X)‖ ≤
          2 * ‖f‖ / ((N : ℝ) + 1) := by
        intro N
        rw [htel N, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul,
          show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖f ((U^[N + 1]) z₀) - f z₀‖ ≤ ‖f ((U^[N + 1]) z₀)‖ + ‖f z₀‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := by gcongr <;> exact f.norm_coe_le_norm _
          _ = 2 * ‖f‖ := by ring
      have h0 : Tendsto (fun N : ℕ => 2 * ‖f‖ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero_norm (fun k => hbd (φ k)) (h0.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((htendsto_C fU).sub (htendsto_C f)) hdiff0)
  refine ⟨mW, inferInstance, hmp, fun F => ?_⟩
  obtain ⟨L, hL⟩ := hconv F
  have hsub : Tendsto (fun k => cesaro (φ k + 1) (fun n : ℕ => F ((U^[n]) z₀))) atTop (𝓝 L) :=
    hL.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  have hsub' : Tendsto (fun k => cesaro (φ k + 1) (fun n : ℕ => F ((U^[n]) z₀))) atTop (𝓝 (∫ w, F w ∂mW)) :=
    (htendsto_C F).congr fun k => hint_νN (φ k) F
  rwa [tendsto_nhds_unique hsub hsub'] at hL

private lemma c5a_cont_dense_L1 {X : Type*} [MetricSpace X] [CompactSpace X]
    [mX : MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℂ) (M : ℝ) (hM : 0 ≤ M) (hfm : Measurable f) (hfb : ∀ x, ‖f x‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(X, ℂ), (∀ x, ‖g x‖ ≤ M) ∧ ∫ x, ‖f x - g x‖ ∂μ < ε := by
  by_cases hM0 : M = 0
  · refine ⟨0, fun _ => by simp [hM0], ?_⟩
    have h0 : ∀ x, ‖f x - (0 : C(X, ℂ)) x‖ = 0 := fun x => by
      have : ‖f x‖ ≤ 0 := by simpa [hM0] using hfb x
      have : ‖f x‖ = 0 := le_antisymm this (norm_nonneg _)
      simp [this]
    have h0' : (fun x => ‖f x - (0 : C(X, ℂ)) x‖) = fun _ => (0 : ℝ) := funext h0
    rw [h0', integral_zero X ℝ]; exact hε
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let toL : C(X, ℂ) → Lp ℂ 2 μ := fun g =>
    ((memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x => g.norm_coe_le_norm x)).mono_exponent le_top).toLp g
  let Cset : Set (Lp ℂ 2 μ) := Set.range toL
  have hC_add : ∀ {u v : Lp ℂ 2 μ}, u ∈ Cset → v ∈ Cset → u + v ∈ Cset := by
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    refine ⟨g₁ + g₂, ?_⟩
    ext1
    filter_upwards [Lp.coeFn_add (toL g₁) (toL g₂),
      ((memLp_top_of_bound g₁.continuous.aestronglyMeasurable ‖g₁‖ (Eventually.of_forall fun x => g₁.norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp,
      ((memLp_top_of_bound g₂.continuous.aestronglyMeasurable ‖g₂‖ (Eventually.of_forall fun x => g₂.norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp,
      ((memLp_top_of_bound (g₁ + g₂).continuous.aestronglyMeasurable ‖g₁ + g₂‖ (Eventually.of_forall fun x => (g₁ + g₂).norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp]
      with x h1 h2 h3 h4
    dsimp only [toL] at h1 ⊢
    rw [h1, Pi.add_apply, h2, h3, h4]; rfl
  have hC_cl_add : ∀ {u v : Lp ℂ 2 μ}, u ∈ closure Cset → v ∈ closure Cset → u + v ∈ closure Cset := by
    intro u v hu hv
    rw [Metric.mem_closure_iff] at hu hv ⊢; intro δ hδ
    obtain ⟨u', hu', hdu⟩ := hu (δ / 2) (half_pos hδ)
    obtain ⟨v', hv', hdv⟩ := hv (δ / 2) (half_pos hδ)
    refine ⟨u' + v', hC_add hu' hv', ?_⟩
    rw [dist_eq_norm] at hdu hdv ⊢
    have e1 : u + v - (u' + v') = (u - u') + (v - v') := by abel
    rw [e1]; linarith [norm_add_le (u - u') (v - v')]
  have hC_cl_smul : ∀ (a : ℂ) {u : Lp ℂ 2 μ}, u ∈ closure Cset → a • u ∈ closure Cset := by
    intro a u hu
    have hsm : ∀ v ∈ Cset, a • v ∈ Cset := by
      rintro _ ⟨g, rfl⟩
      refine ⟨a • g, ?_⟩
      ext1
      filter_upwards [Lp.coeFn_smul a (toL g),
        ((memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall fun x => g.norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp,
        ((memLp_top_of_bound (a • g).continuous.aestronglyMeasurable ‖a • g‖ (Eventually.of_forall fun x => (a • g).norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp]
        with x h1 h2 h3
      dsimp only [toL] at h1 ⊢
      rw [h1, Pi.smul_apply, h2, h3]; rfl
    have himg : (fun v : Lp ℂ 2 μ => a • v) '' Cset ⊆ Cset := by rintro _ ⟨v, hv, rfl⟩; exact hsm v hv
    exact (closure_mono himg) (image_closure_subset_closure_image (continuous_const_smul a) ⟨u, hu, rfl⟩)
  have hopen : ∀ (U : Set X) (hU : IsOpen U),
      (memLp_indicator_const 2 hU.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ U))).toLp _ ∈
        closure Cset := by
    intro U hU
    by_cases hne : Uᶜ.Nonempty
    · let gm : ℕ → C(X, ℂ) := fun m =>
        ⟨fun x => ((min (1 : ℝ) ((m : ℝ) * Metric.infDist x Uᶜ) : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)))⟩
      have hgm_bd : ∀ m x, ‖gm m x‖ ≤ 1 := fun m x => by
        change ‖((min (1 : ℝ) ((m : ℝ) * Metric.infDist x Uᶜ) : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg))]
        exact min_le_left _ _
      have hgm_tend : ∀ x, Tendsto (fun m : ℕ => ‖U.indicator (fun _ => (1 : ℂ)) x - gm m x‖ ^ 2) atTop (𝓝 0) := by
        intro x
        by_cases hx : x ∈ U
        · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
          have hpos : 0 < Metric.infDist x Uᶜ :=
            hr.trans_le ((Metric.le_infDist hne).mpr fun y hy => by
              by_contra hlt; push Not at hlt
              exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt)))
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop m₀] with m hm
          have h1 : (1 : ℝ) ≤ (m : ℝ) * Metric.infDist x Uᶜ := by
            have hm' : 1 / Metric.infDist x Uᶜ < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr hm)
            exact ((div_lt_iff₀ hpos).mp hm').le
          simp [gm, hx, min_eq_left h1]
        · have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
          refine tendsto_const_nhds.congr fun m => by simp [gm, hx, h0]
      have hdom := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : X => (4 : ℝ))
        (fun m => ((measurable_const.indicator hU.measurableSet).sub (gm m).continuous.measurable).norm.pow_const 2 |>.aestronglyMeasurable)
        (integrable_const 4)
        (fun m => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri : ‖U.indicator (fun _ => (1 : ℂ)) x - gm m x‖ ≤ 2 := by
            calc ‖U.indicator (fun _ => (1 : ℂ)) x - gm m x‖
                ≤ ‖U.indicator (fun _ => (1 : ℂ)) x‖ + ‖gm m x‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (by by_cases hx : x ∈ U <;> simp [hx]) (hgm_bd m x)
              _ = 2 := by norm_num
          change ‖U.indicator (fun _ => (1 : ℂ)) x - gm m x‖ ^ 2 ≤ 4
          nlinarith [norm_nonneg (U.indicator (fun _ => (1 : ℂ)) x - gm m x)])
        (Eventually.of_forall hgm_tend)
      rw [integral_zero X ℝ] at hdom
      rw [Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨m, hm⟩ := (hdom.eventually (eventually_lt_nhds (sq_pos_of_pos hδ))).exists
      refine ⟨_, ⟨gm m, rfl⟩, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsq : (eLpNorm (U.indicator (fun _ => (1 : ℂ)) - (gm m : X → ℂ)) 2 μ).toReal ^ 2 < δ ^ 2 := by
        rw [c5a_toReal_eLpNorm_two_sq ((measurable_const.indicator hU.measurableSet).sub (gm m).continuous.measurable).aestronglyMeasurable]
        exact hm
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (U.indicator (fun _ => (1 : ℂ)) - (gm m : X → ℂ)) 2 μ)]
    · have hUuniv : U = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne; exact hne
      subst hUuniv
      refine subset_closure ⟨1, ?_⟩
      ext1
      filter_upwards [(memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ Set.univ))).coeFn_toLp,
        ((memLp_top_of_bound (1 : C(X, ℂ)).continuous.aestronglyMeasurable ‖(1 : C(X, ℂ))‖
          (Eventually.of_forall fun x => (1 : C(X, ℂ)).norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp
  have hPpi : IsPiSystem {U : Set X | IsOpen U} := fun U hU V hV _ => hU.inter hV
  have hPgen : mX = MeasurableSpace.generateFrom {U : Set X | IsOpen U} := BorelSpace.measurable_eq
  have hind_all : ∀ (s : Set X) (hs : MeasurableSet s) (c : ℂ),
      (memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top μ s))).toLp _ ∈ closure Cset := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hPgen hPpi ?_ ?_ ?_ ?_ s hs
    · intro c
      refine subset_closure ⟨0, ?_⟩
      ext1
      filter_upwards [(memLp_indicator_const 2 MeasurableSet.empty.nullMeasurableSet c (Or.inr (measure_ne_top μ ∅))).coeFn_toLp,
        ((memLp_top_of_bound (0 : C(X, ℂ)).continuous.aestronglyMeasurable ‖(0 : C(X, ℂ))‖
          (Eventually.of_forall fun x => (0 : C(X, ℂ)).norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp
    · intro U hU c
      have h1m := memLp_indicator_const 2 hU.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ U))
      have hcm := memLp_indicator_const 2 hU.measurableSet.nullMeasurableSet c (Or.inr (measure_ne_top μ U))
      have heq : hcm.toLp _ = c • h1m.toLp _ := by
        ext1; filter_upwards [hcm.coeFn_toLp, Lp.coeFn_smul c (h1m.toLp _), h1m.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; by_cases hx : x ∈ U <;> simp [hx]
      rw [heq]; exact hC_cl_smul c (hopen U hU)
    · intro t ht iht c
      have h1m := memLp_indicator_const 2 ht.compl.nullMeasurableSet c (Or.inr (measure_ne_top μ tᶜ))
      have h2m := memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet c (Or.inr (measure_ne_top μ Set.univ))
      have h3m := memLp_indicator_const 2 ht.nullMeasurableSet (-c) (Or.inr (measure_ne_top μ t))
      have heq : h1m.toLp _ = h2m.toLp _ + h3m.toLp _ := by
        ext1; filter_upwards [h1m.coeFn_toLp, Lp.coeFn_add (h2m.toLp _) (h3m.toLp _),
          h2m.coeFn_toLp, h3m.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; by_cases hx : x ∈ t <;> simp [hx]
      rw [heq]
      have hu : h2m.toLp _ ∈ closure Cset := by
        have h1u := memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ Set.univ))
        have heq2 : h2m.toLp _ = c • h1u.toLp _ := by
          ext1; filter_upwards [h2m.coeFn_toLp, Lp.coeFn_smul c (h1u.toLp _), h1u.coeFn_toLp] with x h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; simp
        rw [heq2]; exact hC_cl_smul c (hopen Set.univ isOpen_univ)
      exact hC_cl_add hu (iht (-c))
    · intro fs hd hfm ihf c
      have hfin : ∀ n : ℕ, (memLp_indicator_const 2
          (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
          (Or.inr (measure_ne_top μ _))).toLp _ ∈ closure Cset := by
        intro n; induction n with
        | zero =>
          refine subset_closure ⟨0, ?_⟩
          ext1; filter_upwards [(memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < 0) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))).coeFn_toLp,
            ((memLp_top_of_bound (0 : C(X, ℂ)).continuous.aestronglyMeasurable ‖(0 : C(X, ℂ))‖
              (Eventually.of_forall fun x => (0 : C(X, ℂ)).norm_coe_le_norm x)).mono_exponent le_top).coeFn_toLp] with x h1 h2
          rw [h1, h2]; simp
        | succ n ih =>
          have hdj : Disjoint (⋃ k < n, fs k) (fs n) :=
            Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
          have hm1 := memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n + 1) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))
          have hm2 := memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top μ _))
          have hm3 := memLp_indicator_const 2 (hfm n).nullMeasurableSet c (Or.inr (measure_ne_top μ _))
          have heq : hm1.toLp _ = hm2.toLp _ + hm3.toLp _ := by
            ext1; filter_upwards [hm1.coeFn_toLp, Lp.coeFn_add (hm2.toLp _) (hm3.toLp _),
              hm2.coeFn_toLp, hm3.coeFn_toLp] with x h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, h3, h4]
            have hbi := congrFun (Set.indicator_union_of_disjoint hdj (fun _ => c)) x
            rw [← Set.biUnion_lt_succ] at hbi; exact hbi
          rw [heq]; exact hC_cl_add ih (ihf n c)
      rw [← closure_closure (s := Cset), Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2) ENNReal.ofNat_ne_top c
        (ENNReal.ofReal_pos.2 (half_pos hδ)).ne'
      have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, fs i) \ ⋃ k < n, fs k) := fun n =>
        (MeasurableSet.iUnion hfm).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k)
      have hanti : Antitone fun n : ℕ => (⋃ i, fs i) \ ⋃ k < n, fs k := fun m n hmn =>
        Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
          Set.subset_iUnion₂ (s := fun k (_ : k < n) => fs k) k (lt_of_lt_of_le hk hmn))
      have hinter : ⋂ n : ℕ, ((⋃ i, fs i) \ ⋃ k < n, fs k) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun x hx => by
          have h1 := Set.mem_iInter.1 hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
          exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
      have hlim : Tendsto (fun n : ℕ => μ ((⋃ i, fs i) \ ⋃ k < n, fs k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hRm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
      refine ⟨_, hfin n, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsub : ((⋃ i, fs i).indicator fun _ => c) - ((⋃ k < n, fs k).indicator fun _ => c) =
          ((⋃ i, fs i) \ ⋃ k < n, fs k).indicator fun _ => c := by
        funext x
        by_cases h2 : x ∈ ⋃ k < n, fs k
        · have h3 : x ∈ ⋃ i, fs i := by obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
          simp [h2, h3]
        · by_cases h3 : x ∈ ⋃ i, fs i
          · have h4 : x ∈ (⋃ i, fs i) \ ⋃ k < n, fs k := ⟨h3, h2⟩
            simp [h2, h3, h4]
          · simp [h2, h3, show x ∉ (⋃ i, fs i) \ ⋃ k < n, fs k from fun h => h3 h.1]
      rw [hsub]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_lt
        (half_lt_self hδ)
  have hf2 : MemLp f 2 μ := (memLp_top_of_bound hfm.aestronglyMeasurable M (Eventually.of_forall hfb)).mono_exponent le_top
  have key := @MemLp.induction_dense X ℂ _ _ 2 μ ENNReal.ofNat_ne_top
    (fun h => ∃ hh : MemLp h 2 μ, hh.toLp h ∈ closure Cset)
    (fun c s hs _ _ _ => ⟨s.indicator fun _ => c, by simp,
      memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top μ s)), hind_all s hs c⟩)
    (fun u v ⟨hu, huC⟩ ⟨hv, hvC⟩ => ⟨hu.add hv, by
      have heq : (hu.add hv).toLp (u + v) = hu.toLp u + hv.toLp v := by
        ext1; filter_upwards [(hu.add hv).coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
          hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      rw [heq]; exact hC_cl_add huC hvC⟩)
    f hf2 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨h, hhε, hh2, hhC⟩ := key
  obtain ⟨_, ⟨g₀, rfl⟩, hdg⟩ := Metric.mem_closure_iff.mp hhC (ε / 2) (half_pos hε)
  have hg₀2 : MemLp (g₀ : X → ℂ) 2 μ :=
    (memLp_top_of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖ (Eventually.of_forall fun x => g₀.norm_coe_le_norm x)).mono_exponent le_top
  have hL2_lt : (eLpNorm (f - (g₀ : X → ℂ)) 2 μ).toReal < ε := by
    have h1 : (eLpNorm (f - h) 2 μ).toReal ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hhε
    have h2 : (eLpNorm (h - (g₀ : X → ℂ)) 2 μ).toReal < ε / 2 := by
      rw [Lp.dist_edist, Lp.edist_toLp_toLp] at hdg; exact hdg
    have hsub : f - (g₀ : X → ℂ) = (f - h) + (h - (g₀ : X → ℂ)) := by funext x; simp
    rw [hsub]
    have hle := eLpNorm_add_le (f := f - h) (g := h - (g₀ : X → ℂ)) (p := 2) (μ := μ) one_le_two
    have hf1 : eLpNorm (f - h) 2 μ ≠ ⊤ := (hf2.sub hh2).eLpNorm_lt_top.ne
    have hf2' : eLpNorm (h - (g₀ : X → ℂ)) 2 μ ≠ ⊤ := (hh2.sub hg₀2).eLpNorm_lt_top.ne
    have htri : (eLpNorm ((f - h) + (h - (g₀ : X → ℂ))) 2 μ).toReal ≤
        (eLpNorm (f - h) 2 μ).toReal + (eLpNorm (h - (g₀ : X → ℂ)) 2 μ).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2'⟩) hle).trans_eq (ENNReal.toReal_add hf1 hf2')
    linarith
  -- Radially clamp `g₀` onto the closed disk `‖z‖ ≤ M`
  let clamp : ℂ → ℂ := fun z => ((M / max M ‖z‖ : ℝ) : ℂ) * z
  have hclamp_cont : Continuous clamp := by
    refine (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
      fun z => (hMpos.trans_le (le_max_left M ‖z‖)).ne')).mul continuous_id
  let g : C(X, ℂ) := ⟨fun x => clamp (g₀ x), hclamp_cont.comp g₀.continuous⟩
  have hgb : ∀ x, ‖g x‖ ≤ M := fun x => by
    change ‖((M / max M ‖g₀ x‖ : ℝ) : ℂ) * g₀ x‖ ≤ M
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hM (hM.trans (le_max_left _ _)))]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hMpos.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right M ‖g₀ x‖) hM
  have hpt : ∀ x, ‖f x - g x‖ ≤ ‖f x - g₀ x‖ := fun x => by
    by_cases hz : ‖g₀ x‖ ≤ M
    · have hmax : max M ‖g₀ x‖ = M := max_eq_left hz
      have hgx : g x = g₀ x := by change ((M / max M ‖g₀ x‖ : ℝ) : ℂ) * g₀ x = g₀ x; rw [hmax, div_self hMpos.ne']; simp
      rw [hgx]
    · push Not at hz
      have hmax : max M ‖g₀ x‖ = ‖g₀ x‖ := max_eq_right hz.le
      let s : ℝ := ‖g₀ x‖ / M
      have hs1 : 1 < s := (one_lt_div hMpos).mpr hz
      have hz_eq : g₀ x = (s : ℂ) * g x := by
        change g₀ x = ((‖g₀ x‖ / M : ℝ) : ℂ) * (((M / max M ‖g₀ x‖ : ℝ) : ℂ) * g₀ x)
        rw [hmax, ← mul_assoc, ← Complex.ofReal_mul]
        have h1 : (‖g₀ x‖ / M) * (M / ‖g₀ x‖) = 1 := by field_simp [hMpos.ne', (hMpos.trans hz).ne']
        rw [h1]; simp
      have hgn : ‖g x‖ = M := by
        change ‖((M / max M ‖g₀ x‖ : ℝ) : ℂ) * g₀ x‖ = M
        rw [hmax, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp [(hMpos.trans hz).ne']
      have hsq : ‖g x - f x‖ ^ 2 ≤ ‖g₀ x - f x‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ) (g x) (f x), norm_sub_sq (𝕜 := ℂ) (g₀ x) (f x), hz_eq]
        have hsn : ‖(s : ℂ) * g x‖ = s * ‖g x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hin : (inner ℂ ((s : ℂ) * g x) (f x)).re = s * (inner ℂ (g x) (f x)).re := by
          rw [show (s : ℂ) * g x = (s : ℂ) • g x from rfl, inner_smul_left, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hcs : (inner ℂ (g x) (f x)).re ≤ M ^ 2 := by
          calc (inner ℂ (g x) (f x)).re ≤ ‖inner ℂ (g x) (f x)‖ := Complex.re_le_norm _
            _ ≤ ‖g x‖ * ‖f x‖ := norm_inner_le_norm _ _
            _ ≤ M * M := by rw [hgn]; exact mul_le_mul_of_nonneg_left (hfb x) hM
            _ = M ^ 2 := by ring
        change ‖g x‖ ^ 2 - 2 * (inner ℂ (g x) (f x)).re + ‖f x‖ ^ 2 ≤
          ‖(s : ℂ) * g x‖ ^ 2 - 2 * (inner ℂ ((s : ℂ) * g x) (f x)).re + ‖f x‖ ^ 2
        rw [hsn, hin, hgn]
        nlinarith [sq_nonneg (s - 1), mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ M ^ 2 - (inner ℂ (g x) (f x)).re by linarith),
          mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg M)]
      rw [norm_sub_rev (f x) (g x), norm_sub_rev (f x) (g₀ x)]
      nlinarith [norm_nonneg (g x - f x), norm_nonneg (g₀ x - f x)]
  refine ⟨g, hgb, ?_⟩
  have h1_int : Integrable (fun x => ‖f x - g x‖) μ :=
    ((hf2.sub ((memLp_top_of_bound g.continuous.aestronglyMeasurable M (Eventually.of_forall hgb)).mono_exponent le_top)).integrable one_le_two).norm
  have h2_int : Integrable (fun x => ‖f x - g₀ x‖) μ := ((hf2.sub hg₀2).integrable one_le_two).norm
  have h2_sq : Integrable (fun x => ‖f x - g₀ x‖ ^ 2) μ := (hf2.sub hg₀2).norm.integrable_sq
  have hcs : (∫ x, ‖f x - g₀ x‖ ∂μ) ^ 2 ≤ ∫ x, ‖f x - g₀ x‖ ^ 2 ∂μ := by
    let c := ∫ x, ‖f x - g₀ x‖ ∂μ
    have hnn : 0 ≤ ∫ x, (‖f x - g₀ x‖ - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (‖f x - g₀ x‖ - c) ^ 2) = fun x => ‖f x - g₀ x‖ ^ 2 - 2 * c * ‖f x - g₀ x‖ + c ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x => ‖f x - g₀ x‖ ^ 2 - 2 * c * ‖f x - g₀ x‖) μ := h2_sq.sub (h2_int.const_mul _)
    rw [hexp, integral_add hi1 (integrable_const _), integral_sub h2_sq (h2_int.const_mul _),
      integral_const_mul, integral_const] at hnn
    have h1 : (μ.real Set.univ) • c ^ 2 = c ^ 2 := by simp [Measure.real]
    rw [h1] at hnn
    nlinarith
  have hL1_le_L2 : ∫ x, ‖f x - g₀ x‖ ∂μ ≤ (eLpNorm (f - (g₀ : X → ℂ)) 2 μ).toReal := by
    have h1 : (∫ x, ‖f x - g₀ x‖ ∂μ) ^ 2 ≤ (eLpNorm (f - (g₀ : X → ℂ)) 2 μ).toReal ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq (hf2.sub hg₀2).aestronglyMeasurable]; exact hcs
    nlinarith [integral_nonneg (μ := μ) (f := fun x => ‖f x - g₀ x‖) fun x => norm_nonneg _,
      ENNReal.toReal_nonneg (a := eLpNorm (f - (g₀ : X → ℂ)) 2 μ)]
  calc ∫ x, ‖f x - g x‖ ∂μ ≤ ∫ x, ‖f x - g₀ x‖ ∂μ := integral_mono h1_int h2_int hpt
    _ ≤ (eLpNorm (f - (g₀ : X → ℂ)) 2 μ).toReal := hL1_le_L2
    _ < ε := hL2_lt

private lemma c5a_condExp_comap {Z X : Type*} [mZ : MeasurableSpace Z] [mX : MeasurableSpace X]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ]
    (π : Z → X) (hπ : MeasurePreserving π ρ μ) (B : SubSigma X)
    (f : X → ℂ) (hf : Integrable f μ) :
    ρ[f ∘ π | (SubSigma.comap π hπ.measurable B).ms] =ᵐ[ρ] (μ[f | B.ms]) ∘ π := by
  have hB : (SubSigma.comap π hπ.measurable B).ms ≤ mZ := (SubSigma.comap π hπ.measurable B).le
  have hce_int : Integrable ((μ[f | B.ms]) ∘ π) ρ := hπ.integrable_comp_of_integrable integrable_condExp
  have hce_asm : AEStronglyMeasurable[(SubSigma.comap π hπ.measurable B).ms] ((μ[f | B.ms]) ∘ π) ρ :=
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable π)).aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hB (hπ.integrable_comp_of_integrable hf)
    (fun _ _ _ => hce_int.integrableOn) (fun s hs _ => ?_) hce_asm).symm
  obtain ⟨t, htB, rfl⟩ := hs
  have htm : MeasurableSet t := B.le t htB
  have h1 : ∫ z in π ⁻¹' t, ((μ[f | B.ms]) ∘ π) z ∂ρ = ∫ x in t, (μ[f | B.ms]) x ∂μ := by
    rw [← integral_indicator (hπ.measurable htm), ← integral_indicator htm]
    have hcomp : (π ⁻¹' t).indicator ((μ[f | B.ms]) ∘ π) = (t.indicator (μ[f | B.ms])) ∘ π := by
      funext z; by_cases hz : π z ∈ t <;> simp [hz]
    rw [hcomp]
    have hasm : AEStronglyMeasurable (t.indicator (μ[f | B.ms])) (ρ.map π) := by
      rw [hπ.map_eq]; exact ((stronglyMeasurable_condExp.mono B.le).indicator htm).aestronglyMeasurable
    calc ∫ z, (t.indicator (μ[f | B.ms]) ∘ π) z ∂ρ = ∫ x, t.indicator (μ[f | B.ms]) x ∂(ρ.map π) :=
          (integral_map hπ.measurable.aemeasurable hasm).symm
      _ = ∫ x, t.indicator (μ[f | B.ms]) x ∂μ := by rw [hπ.map_eq]
  have h2 : ∫ z in π ⁻¹' t, (f ∘ π) z ∂ρ = ∫ x in t, f x ∂μ := by
    rw [← integral_indicator (hπ.measurable htm), ← integral_indicator htm]
    have hcomp : (π ⁻¹' t).indicator (f ∘ π) = (t.indicator f) ∘ π := by
      funext z; by_cases hz : π z ∈ t <;> simp [hz]
    rw [hcomp]
    have hasm : AEStronglyMeasurable (t.indicator f) (ρ.map π) := by
      rw [hπ.map_eq]; exact hf.aestronglyMeasurable.indicator htm
    calc ∫ z, (t.indicator f ∘ π) z ∂ρ = ∫ x, t.indicator f x ∂(ρ.map π) :=
          (integral_map hπ.measurable.aemeasurable hasm).symm
      _ = ∫ x, t.indicator f x ∂μ := by rw [hπ.map_eq]
  exact h1.trans ((setIntegral_condExp B.le hf htB).trans h2.symm)

private lemma c5a_ae_of_ae_fibre {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y) (hT : MeasurePreserving T ν ν)
    (E : Set Y) (hEm : MeasurableSet E)
    (hfib : ∀ᵐ z ∂ν, ∀ᵐ y ∂(CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (T : Y → Y) z), y ∈ E) :
    ∀ᵐ y ∂ν, y ∈ E := by
  let κ := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (T : Y → Y)
  haveI : IsMarkovKernel κ := inferInstance
  obtain ⟨_, _, hfib_int, _⟩ := c5a_fibre_props ν T hT
  have hint : Integrable (E.indicator (fun _ : Y => (1 : ℝ))) ν := (integrable_const (1 : ℝ)).indicator hEm
  have hdis := (hfib_int hint).2.2
  have h1 : ∫ z, (∫ y, E.indicator (fun _ : Y => (1 : ℝ)) y ∂(κ z)) ∂ν = 1 := by
    have hae : (fun z => ∫ y, E.indicator (fun _ : Y => (1 : ℝ)) y ∂(κ z)) =ᵐ[ν] fun _ => (1 : ℝ) := by
      filter_upwards [hfib] with z hz
      haveI : IsProbabilityMeasure (κ z) := inferInstance
      have h1' : E.indicator (fun _ : Y => (1 : ℝ)) =ᵐ[κ z] fun _ => (1 : ℝ) :=
        hz.mono fun y hy => by simp [hy]
      rw [integral_congr_ae h1']; simp
    rw [integral_congr_ae hae]; simp
  have h2 : ∫ y, E.indicator (fun _ : Y => (1 : ℝ)) y ∂ν = (ν E).toReal := by
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hE1 : (ν E).toReal = 1 := by linarith
  have hνE : ν E = 1 := (ENNReal.toReal_eq_one_iff (ν E)).mp hE1
  rw [ae_iff, show {y | ¬ y ∈ E} = Eᶜ from rfl, measure_compl hEm (measure_ne_top ν _), hνE, measure_univ, tsub_self]

private lemma c5a_inv_comap {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {R : Z ≃ᵐ Z} {T : Y ≃ᵐ Y} (π : Z → Y) (hπm : Measurable π)
    (hπeq : ∀ z, π (R z) = T (π z)) {A : SubSigma Y} (hA : IsInvFactor T A) :
    IsInvFactor R (SubSigma.comap π hπm A) := by
  change MeasurableSpace.comap R (MeasurableSpace.comap π A.ms) = MeasurableSpace.comap π A.ms
  rw [MeasurableSpace.comap_comp]
  have hcomp : π ∘ R = T ∘ π := funext hπeq
  rw [hcomp, ← MeasurableSpace.comap_comp, hA]

private lemma c5a_subSigma_ext {Z : Type*} [MeasurableSpace Z] {A B : SubSigma Z}
    (h : A.ms = B.ms) : A = B := by
  cases A; cases B; simp only [SubSigma.mk.injEq]; exact h

private lemma c5a_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma c5a_compact_pullback {Z Y : Type*} [mZ : MeasurableSpace Z] [mY : MeasurableSpace Y]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure Y} [IsProbabilityMeasure μ]
    {R : Z ≃ᵐ Z} (hR : MeasurePreserving R ρ ρ) {T : Y ≃ᵐ Y}
    (π : Z → Y) (hπ : MeasurePreserving π ρ μ) (hπeq : ∀ z, π (R z) = T (π z))
    {A B : SubSigma Y} (hcomp : IsCompactExtension μ T A B) :
    IsCompactExtension ρ R (SubSigma.comap π hπ.measurable A) (SubSigma.comap π hπ.measurable B) := by
  let A' := SubSigma.comap π hπ.measurable A
  let B' := SubSigma.comap π hπ.measurable B
  have hA' : IsInvFactor R A' := c5a_inv_comap π hπ.measurable hπeq hcomp.1
  have hB' : IsInvFactor R B' := c5a_inv_comap π hπ.measurable hπeq hcomp.2.1
  have hAB' : A'.ms ≤ B'.ms := MeasurableSpace.comap_mono hcomp.2.2.1
  have hπsymm : ∀ z, π (R.symm z) = T.symm (π z) := fun z => by
    have h1 := hπeq (R.symm z); rw [R.apply_symm_apply] at h1
    exact (T.symm_apply_eq.mpr h1).symm
  let P : Set (Set Z) := {s | MeasurableSet[B'.ms] s}
  refine c5a_compact_of_piSystem_dense ρ R hR A' B' hA' hB' hAB' P
    (@MeasurableSpace.generateFrom_measurableSet Z B'.ms).symm
    (fun s hs t ht _ => @MeasurableSet.inter Z B'.ms s t hs ht) (@MeasurableSet.univ Z B'.ms) (fun _ hs => hs) ?_
  intro s hs
  obtain ⟨t, htB, rfl⟩ := hs
  rw [Metric.mem_closure_iff]; intro ε hε
  have ht1 : MemLp (t.indicator (fun _ => (1 : ℂ))) 2 μ :=
    memLp_indicator_const 2 (B.le t htB).nullMeasurableSet 1 (Or.inr (measure_ne_top μ t))
  obtain ⟨M, g₀, hM, hg₀M, hg₀ε⟩ := hcomp.2.2.2 (t.indicator (fun _ => (1 : ℂ)))
    (stronglyMeasurable_const.indicator htB).aestronglyMeasurable ht1 ε hε
  obtain ⟨_, _, _, hM_in, hM_T, _, _, d, e₀, he₀M, hM_span⟩ := hM
  let e : Fin d → Y → ℂ := fun r => (hM_in (e₀ r) (he₀M r)).1.mk (e₀ r)
  have he_sm : ∀ r, StronglyMeasurable[B.ms] (e r) := fun r => (hM_in (e₀ r) (he₀M r)).1.stronglyMeasurable_mk
  have he_ae : ∀ r, e₀ r =ᵐ[μ] e r := fun r => (hM_in (e₀ r) (he₀M r)).1.ae_eq_mk
  have he_2 : ∀ r, MemLp (e r) 2 μ := fun r => (hM_in (e₀ r) (he₀M r)).2.ae_eq (he_ae r)
  let g : Y → ℂ := (hM_in g₀ hg₀M).1.mk g₀
  have hg_sm : StronglyMeasurable[B.ms] g := (hM_in g₀ hg₀M).1.stronglyMeasurable_mk
  have hg_ae : g₀ =ᵐ[μ] g := (hM_in g₀ hg₀M).1.ae_eq_mk
  have hg_2 : MemLp g 2 μ := (hM_in g₀ hg₀M).2.ae_eq hg_ae
  have he_T : c5aStable ρ A' R (fun r => e r ∘ π) := by
    have hstep : ∀ r, ∃ a : Fin d → Z → ℂ, (∀ k, Measurable[A'.ms] (a k)) ∧
        ((e r ∘ π) ∘ R) =ᵐ[ρ] fun z => ∑ k, a k z * (e k ∘ π) z := fun r => by
      obtain ⟨a, ham, ha⟩ := hM_span (e₀ r ∘ T) (hM_T (e₀ r) (he₀M r)).1
      refine ⟨fun k => a k ∘ π, fun k => (ham k).comp (comap_measurable π), ?_⟩
      have h1 := hπ.quasiMeasurePreserving.ae_eq_comp ha
      have h2 := ae_all_iff.2 fun k => hπ.quasiMeasurePreserving.ae_eq_comp (he_ae k)
      have h3 := hR.quasiMeasurePreserving.ae_eq_comp (hπ.quasiMeasurePreserving.ae_eq_comp (he_ae r))
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      simp only [Function.comp_apply] at hz1 hz2 hz3 ⊢
      rw [← hz3, hπeq z, hz1]; exact Finset.sum_congr rfl fun k _ => by rw [hz2 k]
    choose a ham ha using hstep; exact ⟨a, ham, ha⟩
  have he_Tsymm : c5aStable ρ A' R.symm (fun r => e r ∘ π) := by
    have hstep : ∀ r, ∃ a : Fin d → Z → ℂ, (∀ k, Measurable[A'.ms] (a k)) ∧
        ((e r ∘ π) ∘ R.symm) =ᵐ[ρ] fun z => ∑ k, a k z * (e k ∘ π) z := fun r => by
      obtain ⟨a, ham, ha⟩ := hM_span (e₀ r ∘ T.symm) (hM_T (e₀ r) (he₀M r)).2
      refine ⟨fun k => a k ∘ π, fun k => (ham k).comp (comap_measurable π), ?_⟩
      have h1 := hπ.quasiMeasurePreserving.ae_eq_comp ha
      have h2 := ae_all_iff.2 fun k => hπ.quasiMeasurePreserving.ae_eq_comp (he_ae k)
      have h3 := (hR.symm R).quasiMeasurePreserving.ae_eq_comp (hπ.quasiMeasurePreserving.ae_eq_comp (he_ae r))
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      simp only [Function.comp_apply] at hz1 hz2 hz3 ⊢
      rw [← hz3, hπsymm z, hz1]; exact Finset.sum_congr rfl fun k _ => by rw [hz2 k]
    choose a ham ha using hstep; exact ⟨a, ham, ha⟩
  obtain ⟨u, hum, hu⟩ := hM_span g₀ hg₀M
  have hgπ_2 : MemLp (g ∘ π) 2 ρ := hg_2.comp_measurePreserving hπ
  refine ⟨hgπ_2.toLp (g ∘ π), ?_, ?_⟩
  · refine ⟨Fin d, inferInstance, fun r => e r ∘ π,
      fun r => ⟨((he_sm r).comp_measurable (comap_measurable π)).aestronglyMeasurable, (he_2 r).comp_measurePreserving hπ⟩,
      he_T, he_Tsymm, (hg_sm.comp_measurable (comap_measurable π)).aestronglyMeasurable.congr hgπ_2.coeFn_toLp.symm,
      Lp.memLp _, fun r => u r ∘ π, fun r => (hum r).comp (comap_measurable π), ?_⟩
    filter_upwards [hgπ_2.coeFn_toLp, hπ.quasiMeasurePreserving.ae_eq_comp hg_ae,
      hπ.quasiMeasurePreserving.ae_eq_comp hu, ae_all_iff.2 fun r => hπ.quasiMeasurePreserving.ae_eq_comp (he_ae r)]
      with z h1 h2 h3 h4
    simp only [Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, ← h2, h3]; exact Finset.sum_congr rfl fun r _ => by rw [h4 r]
  · rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    have hcomp_eq : (π ⁻¹' t).indicator (fun _ => (1 : ℂ)) - g ∘ π = (t.indicator (fun _ => (1 : ℂ)) - g) ∘ π := by
      funext z; by_cases hz : π z ∈ t <;> simp [hz]
    have hcongr : eLpNorm (t.indicator (fun _ => (1 : ℂ)) - g) 2 μ = eLpNorm (t.indicator (fun _ => (1 : ℂ)) - g₀) 2 μ :=
      eLpNorm_congr_ae (hg_ae.symm.mono fun y hy => by simp only [Pi.sub_apply]; rw [hy])
    rw [hcomp_eq, eLpNorm_comp_measurePreserving (ht1.sub hg_2).aestronglyMeasurable hπ, hcongr]
    exact hg₀ε

private lemma c5a_distal_pullback {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure Y} [IsProbabilityMeasure μ]
    {R : Z ≃ᵐ Z} (hR : MeasurePreserving R ρ ρ) {T : Y ≃ᵐ Y}
    (π : Z → Y) (hπ : MeasurePreserving π ρ μ) (hπeq : ∀ z, π (R z) = T (π z))
    {A₀ B : SubSigma Y} (hDist : IsDistalOver μ T A₀ B) :
    IsDistalOver ρ R (SubSigma.comap π hπ.measurable A₀) (SubSigma.comap π hπ.measurable B) := by
  induction hDist with
  | base hA₀ => exact IsDistalOver.base (c5a_inv_comap π hπ.measurable hπeq hA₀)
  | compact _ hcomp ih => exact IsDistalOver.compact ih (c5a_compact_pullback hR π hπ hπeq hcomp)
  | @limit F hmono _ ih =>
    have heq : SubSigma.comap π hπ.measurable (SubSigma.iSup F) =
        SubSigma.iSup (fun n => SubSigma.comap π hπ.measurable (F n)) :=
      c5a_subSigma_ext (MeasurableSpace.comap_iSup)
    rw [heq]
    exact IsDistalOver.limit (fun n => MeasurableSpace.comap_mono (hmono n)) ih

private lemma c5a_distal_sup {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {R : Z ≃ᵐ Z} (hR : MeasurePreserving R ρ ρ)
    {A B W : SubSigma Z} (hW : IsInvFactor R W) (hDist : IsDistalOver ρ R A B) :
    IsDistalOver ρ R (A.sup W) (B.sup W) := by
  induction hDist with
  | base hA => exact IsDistalOver.base (c5a_inv_sup hA hW)
  | compact _ hcomp ih => exact IsDistalOver.compact ih (c5a_compact_sup hR hW hcomp)
  | @limit F hmono _ ih =>
    have heq : (SubSigma.iSup F).sup W = SubSigma.iSup (fun n => (F n).sup W) :=
      c5a_subSigma_ext (by change (⨆ n, (F n).ms) ⊔ W.ms = ⨆ n, ((F n).ms ⊔ W.ms); rw [iSup_sup])
    rw [heq]
    exact IsDistalOver.limit (fun n => sup_le_sup_right (hmono n) _) ih

private lemma c5a_distal_trans {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {R : Z ≃ᵐ Z} {A B C : SubSigma Z}
    (hAB : IsDistalOver ρ R A B) (hBC : IsDistalOver ρ R B C) :
    IsDistalOver ρ R A C := by
  induction hBC with
  | base _ => exact hAB
  | compact _ hcomp ih => exact IsDistalOver.compact ih hcomp
  | limit hmono _ ih => exact IsDistalOver.limit hmono ih

private lemma c5a_distal_join_fin {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {R : Z ≃ᵐ Z} (hR : MeasurePreserving R ρ ρ)
    {D : SubSigma Z} (hD : IsInvFactor R D) :
    ∀ {K : ℕ} (Dj : Fin K → SubSigma Z), (∀ j, IsDistalFactor ρ R (Dj j)) →
      IsDistalOver ρ R D (D.sup (SubSigma.iSup Dj)) := by
  intro K
  induction K with
  | zero =>
    intro Dj _
    have heq : D.sup (SubSigma.iSup Dj) = D :=
      c5a_subSigma_ext (by change D.ms ⊔ (⨆ j : Fin 0, (Dj j).ms) = D.ms; simp)
    rw [heq]; exact IsDistalOver.base hD
  | succ K ih =>
    intro Dj hDj
    let D' : SubSigma Z := D.sup (SubSigma.iSup fun j : Fin K => Dj j.castSucc)
    have hD_D' : IsDistalOver ρ R D D' := ih (fun j => Dj j.castSucc) (fun j => hDj j.castSucc)
    have hD'_inv : IsInvFactor R D' := by
      have hinv_of_dist : ∀ {A B : SubSigma Z}, IsDistalOver ρ R A B → IsInvFactor R B := fun h => by
        induction h with
        | base hA => exact hA
        | compact _ hcomp _ => exact hcomp.2.1
        | @limit F _ _ ih' =>
          change MeasurableSpace.comap R (⨆ n, (F n).ms) = ⨆ n, (F n).ms
          rw [MeasurableSpace.comap_iSup]; exact iSup_congr ih'
      exact hinv_of_dist hD_D'
    have hstep : IsDistalOver ρ R ((SubSigma.bot Z).sup D') ((Dj (Fin.last K)).sup D') :=
      c5a_distal_sup hR hD'_inv (hDj (Fin.last K))
    have hbot : (SubSigma.bot Z).sup D' = D' :=
      c5a_subSigma_ext (by change (⊥ : MeasurableSpace Z) ⊔ D'.ms = D'.ms; simp)
    have htop : (Dj (Fin.last K)).sup D' = D.sup (SubSigma.iSup Dj) := by
      refine c5a_subSigma_ext ?_
      change (Dj (Fin.last K)).ms ⊔ (D.ms ⊔ ⨆ j : Fin K, (Dj j.castSucc).ms) = D.ms ⊔ ⨆ j : Fin (K + 1), (Dj j).ms
      refine le_antisymm (sup_le (le_sup_of_le_right (le_iSup (fun j => (Dj j).ms) (Fin.last K)))
        (sup_le le_sup_left (iSup_le fun j => le_sup_of_le_right (le_iSup (fun i => (Dj i).ms) j.castSucc))))
        (sup_le (le_sup_of_le_right le_sup_left) (iSup_le fun j => ?_))
      exact Fin.lastCases le_sup_left
        (fun i => le_sup_of_le_right (le_sup_of_le_right (le_iSup (fun k : Fin K => (Dj k.castSucc).ms) i))) j
    rw [hbot, htop] at hstep
    exact c5a_distal_trans hD_D' hstep

private lemma c5a_orbit_ud_coord (O : OrbitSpace) (d : ℕ) (n : ℤ) (w : O.Space) (i : Fin O.r) :
    intIter (intIterEquiv O.homeo.toMeasurableEquiv d) n w i = intIter (O.coordStep i d) n (w i) := by
  change ((O.homeo.toEquiv ^ (d : ℤ)) ^ n) w i = (((O.U i).toEquiv ^ (d : ℤ)) ^ n) (w i)
  rw [← zpow_mul, ← zpow_mul]
  have hpow : ∀ (k : ℤ) (w' : O.Space), (O.homeo.toEquiv ^ k) w' i = ((O.U i).toEquiv ^ k) (w' i) := fun k => by
    induction k using Int.induction_on with
    | zero => intro w'; simp
    | succ m ih =>
      intro w'; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
    | pred m ih =>
      intro w'; rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, zpow_add, Equiv.Perm.mul_apply, ih]; congr 1
  exact hpow ((d : ℤ) * n) w

private lemma c5a_rwm_old_ce_prod
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (D : ∀ i : Fin O.r, SubSigma (O.K i))
    (hD_inv : ∀ i : Fin O.r, IsInvFactor (O.coordStep i d) (D i))
    (hD_prod :
      let DW : SubSigma O.Space :=
        SubSigma.iSup fun i : Fin O.r =>
          SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)
      ∀ (ψ : O.Space → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : O.Space => w i))) →
        ∫ w, ψ w * (∏ i : Fin O.r, φ i (w i)) ∂mW =
        ∫ w, ψ w * (∏ i : Fin O.r,
          ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) ∂mW) :
    let DW : SubSigma O.Space :=
      SubSigma.iSup fun i : Fin O.r =>
        SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)
    let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
    IsInvFactor Ud DW ∧
    (∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
      (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
      mW[fun w => ∏ i : Fin O.r, φ i (w i) | DW.ms] =ᵐ[mW]
        fun w => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) := by
  intro DW Ud
  have hDW_inv : IsInvFactor Ud DW := by
    change MeasurableSpace.comap Ud (⨆ i, MeasurableSpace.comap (fun w : O.Space => w i) (D i).ms) =
      ⨆ i, MeasurableSpace.comap (fun w : O.Space => w i) (D i).ms
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun i => ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : (fun w : O.Space => w i) ∘ Ud = (O.coordStep i d) ∘ (fun w : O.Space => w i) :=
      funext fun w => by simpa [intIter_one] using c5a_orbit_ud_coord O d 1 w i
    rw [hcomp, ← MeasurableSpace.comap_comp, hD_inv i]
  have hmp_coord : ∀ i : Fin O.r, MeasurePreserving (fun w : O.Space => w i) mW (mW.map (fun w => w i)) :=
    fun i => ⟨measurable_pi_apply i, rfl⟩
  have hprob_i : ∀ i : Fin O.r, IsProbabilityMeasure (mW.map (fun w : O.Space => w i)) :=
    fun i => isProb_map (measurable_pi_apply i)
  refine ⟨hDW_inv, ?_⟩
  intro φ hφ
  choose M hM0 hMb using fun i => (hφ i).2
  have hφ_top : ∀ i, MemLp (φ i) ⊤ (mW.map (fun w : O.Space => w i)) := fun i =>
    memLp_top_of_bound (hφ i).1.aestronglyMeasurable (M i) (Eventually.of_forall (hMb i))
  have hprod_int : Integrable (fun w : O.Space => ∏ i : Fin O.r, φ i (w i)) mW :=
    (integrable_const (∏ i : Fin O.r, M i)).mono'
      (Finset.aestronglyMeasurable_fun_prod _ fun i _ => ((hφ i).1.comp (measurable_pi_apply i)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [norm_prod]; exact c5a_prod_le_prod _ _ _ (fun i _ => norm_nonneg _) (fun i _ => hMb i _))
  have hce_bdd : ∀ i, ∀ᵐ w ∂mW, ‖((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)‖ ≤ M i := fun i => by
    haveI := hprob_i i
    exact (hmp_coord i).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ (D i) (φ i) (M i) (hM0 i) (hφ i).1 (hMb i))
  have hce_sm : StronglyMeasurable[DW.ms]
      (fun w : O.Space => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) := by
    refine Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_
    exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable (fun w : O.Space => w i))).mono
      (le_iSup (fun j : Fin O.r => (SubSigma.comap (fun w : O.Space => w j) (measurable_pi_apply j) (D j)).ms) i)
  have hce_int : Integrable (fun w : O.Space => ∏ i : Fin O.r,
      ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) mW :=
    (integrable_const (∏ i : Fin O.r, M i)).mono' (hce_sm.mono DW.le).aestronglyMeasurable
      ((ae_all_iff.2 hce_bdd).mono fun w hw => by
        rw [norm_prod]; exact c5a_prod_le_prod _ _ _ (fun i _ => norm_nonneg _) (fun i _ => hw i))
  refine (ae_eq_condExp_of_forall_setIntegral_eq DW.le hprod_int (fun _ _ _ => hce_int.integrableOn)
    (fun s hs _ => ?_) hce_sm.aestronglyMeasurable).symm
  have h1 := hD_prod (s.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hs)
    (memLp_indicator_const ⊤ (DW.le s hs).nullMeasurableSet 1 (Or.inr (measure_ne_top mW s)))
    φ (fun i => ⟨(hφ i).1, hφ_top i⟩)
  rw [← integral_indicator (DW.le s hs), ← integral_indicator (DW.le s hs)]
  have heq1 : s.indicator (fun w => ∏ i : Fin O.r, φ i (w i)) =
      fun w => s.indicator (fun _ => (1 : ℂ)) w * ∏ i : Fin O.r, φ i (w i) := by
    funext w; by_cases hw : w ∈ s <;> simp [hw]
  have heq2 : s.indicator (fun w => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) =
      fun w => s.indicator (fun _ => (1 : ℂ)) w * ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i) := by
    funext w; by_cases hw : w ∈ s <;> simp [hw]
  rw [heq1, heq2]; exact h1.symm

private def c5aOrbitDW (O : OrbitSpace) (D : ∀ i : Fin O.r, SubSigma (O.K i)) : SubSigma O.Space :=
  SubSigma.iSup fun i : Fin O.r =>
    SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)

set_option maxHeartbeats 800000 in
private lemma c5a_rwm_old_vanish_prod (hPub : PublishedInputs)
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (D : ∀ i : Fin O.r, SubSigma (O.K i))
    (hD_rwm : ∀ i : Fin O.r,
      let μi : Measure (O.K i) := mW.map (fun w => w i)
      haveI : IsProbabilityMeasure μi := isProb_map (measurable_pi_apply i)
      IsRelativelyWeaklyMixing μi (O.coordStep i d) (D i))
    (hce_prod :
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
        mW[fun w => ∏ i : Fin O.r, φ i (w i) | (c5aOrbitDW O D).ms] =ᵐ[mW]
          fun w => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i))
    (v u : ∀ i : Fin O.r, O.K i → ℂ)
    (hv : ∀ i, Measurable (v i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v i x‖ ≤ M)
    (hu : ∀ i, Measurable (u i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖u i x‖ ≤ M)
    (hj0_ex : ∃ j : Fin O.r, (mW.map (fun w => w j))[u j | (D j).ms] =ᵐ[mW.map (fun w => w j)] 0) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, u i (intIter (intIterEquiv O.homeo.toMeasurableEquiv d) h w' i)) |
        (c5aOrbitDW O D).ms]) w‖ ^ 2 ∂mW))
      atTop (𝓝 0) := by
  let DW := c5aOrbitDW O D
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  obtain ⟨j, hj0⟩ := hj0_ex
  have hmp_coord : ∀ i : Fin O.r, MeasurePreserving (fun w : O.Space => w i) mW (mW.map (fun w => w i)) :=
    fun i => ⟨measurable_pi_apply i, rfl⟩
  have hprob_i : ∀ i : Fin O.r, IsProbabilityMeasure (mW.map (fun w : O.Space => w i)) :=
    fun i => isProb_map (measurable_pi_apply i)
  let μj : Measure (O.K j) := mW.map (fun w => w j)
  haveI : IsProbabilityMeasure μj := hprob_i j
  have hmp_step_j : MeasurePreserving (O.coordStep j d) μj μj := by
    refine ⟨(O.coordStep j d).measurable, ?_⟩
    change (mW.map (fun w => w j)).map (O.coordStep j d) = mW.map (fun w => w j)
    rw [Measure.map_map (O.coordStep j d).measurable (measurable_pi_apply j)]
    have hcomp : (O.coordStep j d : O.K j → O.K j) ∘ (fun w : O.Space => w j) = (fun w : O.Space => w j) ∘ Ud :=
      funext fun w => by symm; simpa [intIter_one] using c5a_orbit_ud_coord O d 1 w j
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) hmp.measurable, hmp.map_eq]
  choose Mv hMv0 hMvb using fun i => (hv i).2
  choose Mu hMu0 hMub using fun i => (hu i).2
  let C : ℝ := ∏ i ∈ Finset.univ.erase j, (Mv i * Mu i) ^ 2
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hj_tend : Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
      ∫ x, ‖(μj[fun x' => v j x' * u j (intIter (O.coordStep j d) h x') | (D j).ms]) x‖ ^ 2 ∂μj))
      atTop (𝓝 0) :=
    (hPub.ghwxz26_rwm_power (O.K j) μj (O.coordStep j d) hmp_step_j
      (D j) (hD_rwm j).1).2.mp (hD_rwm j) (u j) (v j)
      (memLp_top_of_bound (hu j).1.aestronglyMeasurable (Mu j) (Eventually.of_forall (hMub j)))
      (memLp_top_of_bound (hv j).1.aestronglyMeasurable (Mv j) (Eventually.of_forall (hMvb j))) hj0
  have hterm_le : ∀ h : ℕ,
      ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, u i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW ≤
        C * ∫ x, ‖(μj[fun x' => v j x' * u j (intIter (O.coordStep j d) h x') | (D j).ms]) x‖ ^ 2 ∂μj := fun h => by
    let φh : ∀ i : Fin O.r, O.K i → ℂ := fun i x => v i x * u i (intIter (O.coordStep i d) h x)
    have hφh_m : ∀ i, Measurable (φh i) := fun i => (hv i).1.mul ((hu i).1.comp (measurable_intIter _ _))
    have hφh_b : ∀ i x, ‖φh i x‖ ≤ Mv i * Mu i := fun i x => by
      rw [norm_mul]; exact mul_le_mul (hMvb i x) (hMub i _) (norm_nonneg _) (hMv0 i)
    have hprod_eq : (fun w' : O.Space => (∏ i, v i (w' i)) * (∏ i, u i (intIter Ud h w' i))) =
        fun w' => ∏ i, φh i (w' i) := funext fun w' => by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simp [φh, Ud, c5a_orbit_ud_coord]
    have hce_eq := hce_prod φh (fun i => ⟨hφh_m i, Mv i * Mu i, mul_nonneg (hMv0 i) (hMu0 i), hφh_b i⟩)
    have hce_b : ∀ i, ∀ᵐ w ∂mW, ‖((mW.map (fun w' => w' i))[φh i | (D i).ms]) (w i)‖ ≤ Mv i * Mu i := fun i => by
      haveI := hprob_i i
      exact (hmp_coord i).quasiMeasurePreserving.ae (c5a_norm_condExp_le (mW.map (fun w' => w' i)) (D i) (φh i) (Mv i * Mu i)
        (mul_nonneg (hMv0 i) (hMu0 i)) (hφh_m i) (hφh_b i))
    have hpt_le : ∀ᵐ w ∂mW,
        ‖(mW[fun w' => ∏ i, φh i (w' i) | DW.ms]) w‖ ^ 2 ≤
          C * ‖(μj[φh j | (D j).ms]) (w j)‖ ^ 2 := by
      filter_upwards [hce_eq, ae_all_iff.2 hce_b] with w hw hwb
      rw [hw, norm_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      have hprod_le : (∏ i ∈ Finset.univ.erase j, ‖((mW.map (fun w' => w' i))[φh i | (D i).ms]) (w i)‖ ^ 2) ≤ C :=
        c5a_prod_le_prod (Finset.univ.erase j)
          (fun i => ‖((mW.map (fun w' => w' i))[φh i | (D i).ms]) (w i)‖ ^ 2)
          (fun i => (Mv i * Mu i) ^ 2)
          (fun i _ => sq_nonneg _) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hwb i) 2)
      exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
    have hLHS_int : Integrable (fun w => ‖(mW[fun w' => ∏ i, φh i (w' i) | DW.ms]) w‖ ^ 2) mW := by
      have hmem_p : MemLp (fun w' : O.Space => ∏ i, φh i (w' i)) 2 mW :=
        (memLp_top_of_bound (Finset.aestronglyMeasurable_fun_prod _ fun i _ => ((hφh_m i).comp (measurable_pi_apply i)).aestronglyMeasurable)
          (∏ i, Mv i * Mu i) (Eventually.of_forall fun w => by
            rw [norm_prod]
            exact c5a_prod_le_prod Finset.univ (fun i => ‖φh i (w i)‖) (fun i => Mv i * Mu i)
              (fun i _ => norm_nonneg _) (fun i _ => hφh_b i _))).mono_exponent le_top
      have h2 : MemLp (mW[fun w' => ∏ i, φh i (w' i) | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hmem_p.eLpNorm_lt_top
      exact h2.norm.integrable_sq
    have hRHS_int_j : Integrable (fun x => ‖(μj[φh j | (D j).ms]) x‖ ^ 2) μj := by
      have hmem_j : MemLp (φh j) 2 μj :=
        (memLp_top_of_bound (hφh_m j).aestronglyMeasurable (Mv j * Mu j) (Eventually.of_forall (hφh_b j))).mono_exponent le_top
      have h2 : MemLp (μj[φh j | (D j).ms]) 2 μj :=
        (eLpNorm_condExp_le_eLpNorm (m := (D j).ms) (μ := μj) (p := 2) _ one_le_two).trans_lt hmem_j.eLpNorm_lt_top
      exact h2.norm.integrable_sq
    have hRHS_int : Integrable (fun w => ‖(μj[φh j | (D j).ms]) (w j)‖ ^ 2) mW :=
      (hmp_coord j).integrable_comp_of_integrable hRHS_int_j
    rw [hprod_eq]
    calc ∫ w, ‖(mW[fun w' => ∏ i, φh i (w' i) | DW.ms]) w‖ ^ 2 ∂mW
        ≤ ∫ w, C * ‖(μj[φh j | (D j).ms]) (w j)‖ ^ 2 ∂mW :=
          integral_mono_ae hLHS_int (hRHS_int.const_mul C) hpt_le
      _ = C * ∫ w, ‖(μj[φh j | (D j).ms]) (w j)‖ ^ 2 ∂mW := integral_const_mul _ _
      _ = C * ∫ x, ‖(μj[φh j | (D j).ms]) x‖ ^ 2 ∂μj := by
          congr 1; exact (integral_map (measurable_pi_apply j).aemeasurable hRHS_int_j.aestronglyMeasurable).symm
  have hC_lim : Tendsto (fun H : ℕ => C * cesaro H (fun h : ℕ =>
      ∫ x, ‖(μj[fun x' => v j x' * u j (intIter (O.coordStep j d) h x') | (D j).ms]) x‖ ^ 2 ∂μj)) atTop (𝓝 0) := by
    have h1 := hj_tend.const_mul C
    rwa [mul_zero] at h1
  refine squeeze_zero (fun H => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (fun H => ?_) hC_lim
  calc cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, u i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW)
      = (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, u i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW := rfl
    _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (C * ∫ x, ‖(μj[fun x' => v j x' * u j (intIter (O.coordStep j d) h x') | (D j).ms]) x‖ ^ 2 ∂μj) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm_le h) (by positivity)
    _ = C * cesaro H (fun h : ℕ => ∫ x, ‖(μj[fun x' => v j x' * u j (intIter (O.coordStep j d) h x') | (D j).ms]) x‖ ^ 2 ∂μj) := by
          unfold cesaro; rw [← Finset.mul_sum, mul_left_comm]

private noncomputable def c5aOrbitProdFun (O : OrbitSpace) (u : ∀ i : Fin O.r, C(O.K i, ℂ)) : C(O.Space, ℂ) :=
  ∏ i : Fin O.r, (u i).comp ⟨fun w : O.Space => w i, continuous_apply i⟩

private lemma c5aOrbitProdFun_apply (O : OrbitSpace) (u : ∀ i : Fin O.r, C(O.K i, ℂ)) (w : O.Space) :
    c5aOrbitProdFun O u w = ∏ i : Fin O.r, u i (w i) := by
  simp [c5aOrbitProdFun, ContinuousMap.prod_apply]

private noncomputable def c5aOrbitEAlg (O : OrbitSpace) : StarSubalgebra ℂ C(O.Space, ℂ) where
  carrier := Submodule.span ℂ (Set.range (c5aOrbitProdFun O))
  mul_mem' := fun {x y} hx hy => by
    have h := Submodule.mul_mem_mul (SetLike.mem_coe.mp hx) (SetLike.mem_coe.mp hy)
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    refine ⟨fun i => u i * v i, ?_⟩
    ext w; simp [c5aOrbitProdFun_apply, Finset.prod_mul_distrib]
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  algebraMap_mem' := fun c => by
    have h1 : (1 : C(O.Space, ℂ)) ∈ Submodule.span ℂ (Set.range (c5aOrbitProdFun O)) :=
      Submodule.subset_span ⟨fun _ => 1, by ext w; simp [c5aOrbitProdFun_apply]⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c h1
  star_mem' := fun {x} hx => by
    refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ (Set.range (c5aOrbitProdFun O)))
      ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [star_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 => by rw [star_smul]; exact Submodule.smul_mem _ _ h1) hx
    rintro _ ⟨u, rfl⟩
    refine Submodule.subset_span ⟨fun i => star (u i), ?_⟩
    ext w; simp [c5aOrbitProdFun_apply]

private lemma c5a_orbitEAlg_dense (O : OrbitSpace) (F : C(O.Space, ℂ)) :
    F ∈ closure ((c5aOrbitEAlg O : StarSubalgebra ℂ C(O.Space, ℂ)) : Set C(O.Space, ℂ)) := by
  classical
  have hsep : (c5aOrbitEAlg O).SeparatesPoints := by
    intro w₁ w₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let u : ∀ j : Fin O.r, C(O.K j, ℂ) := fun j => if h : j = i then h ▸ c5aDistFun (w₂ i) else 1
    refine ⟨_, ⟨c5aOrbitProdFun O u,
      Submodule.subset_span (⟨u, rfl⟩ : c5aOrbitProdFun O u ∈ Set.range (c5aOrbitProdFun O)), rfl⟩, ?_⟩
    have heval : ∀ w : O.Space, c5aOrbitProdFun O u w = c5aDistFun (w₂ i) (w i) := fun w => by
      rw [c5aOrbitProdFun_apply, Finset.prod_eq_single i]
      · simp [u]
      · intro j _ hj; simp [u, hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    dsimp only; rw [heval w₁, heval w₂]; exact c5aDistFun_ne hi
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (c5aOrbitEAlg O) hsep
  have hmem : F ∈ (c5aOrbitEAlg O).topologicalClosure := by rw [htop]; exact StarSubalgebra.mem_top
  exact hmem

private lemma c5a_rwm_old_vanish_elem (hPub : PublishedInputs)
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (D : ∀ i : Fin O.r, SubSigma (O.K i))
    (hD_rwm : ∀ i : Fin O.r,
      let μi : Measure (O.K i) := mW.map (fun w => w i)
      haveI : IsProbabilityMeasure μi := isProb_map (measurable_pi_apply i)
      IsRelativelyWeaklyMixing μi (O.coordStep i d) (D i))
    (hce_prod :
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
        mW[fun w => ∏ i : Fin O.r, φ i (w i) | (c5aOrbitDW O D).ms] =ᵐ[mW]
          fun w => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i))
    (v u : ∀ i : Fin O.r, C(O.K i, ℂ)) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' *
        ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | (c5aOrbitDW O D).ms]) (intIter (intIterEquiv O.homeo.toMeasurableEquiv d) h w')) |
          (c5aOrbitDW O D).ms]) w‖ ^ 2 ∂mW))
      atTop (𝓝 0) := by
  let DW := c5aOrbitDW O D
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  have hmp_coord : ∀ i : Fin O.r, MeasurePreserving (fun w : O.Space => w i) mW (mW.map (fun w => w i)) :=
    fun i => ⟨measurable_pi_apply i, rfl⟩
  have hprob_i : ∀ i : Fin O.r, IsProbabilityMeasure (mW.map (fun w : O.Space => w i)) :=
    fun i => isProb_map (measurable_pi_apply i)
  let uD : ∀ i : Fin O.r, O.K i → ℂ := fun i x =>
    if ‖((mW.map (fun w => w i))[u i | (D i).ms]) x‖ ≤ ‖u i‖ then
      ((mW.map (fun w => w i))[u i | (D i).ms]) x
    else 0
  have huD_m : ∀ i, Measurable[(D i).ms] (uD i) := fun i => by
    letI : MeasurableSpace (O.K i) := (D i).ms
    exact Measurable.ite (measurableSet_le stronglyMeasurable_condExp.measurable.norm measurable_const)
      stronglyMeasurable_condExp.measurable measurable_const
  have huD_b : ∀ i x, ‖uD i x‖ ≤ ‖u i‖ := fun i x => by
    dsimp only [uD]; split_ifs with h; exact h; simp
  have huD_ae : ∀ i, ((mW.map (fun w => w i))[u i | (D i).ms]) =ᵐ[mW.map (fun w => w i)] uD i := fun i => by
    haveI := hprob_i i
    exact (c5a_norm_condExp_le _ (D i) (u i) ‖u i‖ (norm_nonneg _) (u i).continuous.measurable
      (fun x => (u i).norm_coe_le_norm x)).mono fun x hx => by
        dsimp only [uD]; rw [ite_eq_left_iff.mpr fun h => absurd hx h]
  have hce_u : mW[c5aOrbitProdFun O u | DW.ms] =ᵐ[mW] fun w => ∏ i, uD i (w i) := by
    have h1 := hce_prod (fun i => (u i : O.K i → ℂ))
      (fun i => ⟨(u i).continuous.measurable, ‖u i‖, norm_nonneg _, fun x => (u i).norm_coe_le_norm x⟩)
    have hfun : (c5aOrbitProdFun O u : O.Space → ℂ) = fun w => ∏ i, u i (w i) := funext (c5aOrbitProdFun_apply O u)
    rw [hfun]
    filter_upwards [h1, ae_all_iff.2 fun i => (hmp_coord i).quasiMeasurePreserving.ae_eq_comp (huD_ae i)] with w hw1 hw2
    rw [hw1]; exact Finset.prod_congr rfl fun i _ => hw2 i
  let term : Fin O.r → ∀ i : Fin O.r, O.K i → ℂ := fun j i x =>
    if i.val < j.val then uD i x else if i = j then u i x - uD i x else u i x
  have htelescope : ∀ w : O.Space,
      (∏ i : Fin O.r, u i (w i)) - (∏ i : Fin O.r, uD i (w i)) =
        ∑ j : Fin O.r, ∏ i : Fin O.r, term j i (w i) := by
    intro w
    have hgen : ∀ (k : ℕ) (hk : k ≤ O.r),
        (∏ i : Fin O.r, if i.val < k then uD i (w i) else u i (w i)) =
          (∏ i : Fin O.r, u i (w i)) - ∑ j : Fin O.r with j.val < k, ∏ i : Fin O.r, term j i (w i) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : k < O.r := Nat.lt_of_succ_le hk
        let j₀ : Fin O.r := ⟨k, hlt⟩
        have hfilt : (Finset.univ.filter fun j : Fin O.r => j.val < k + 1) =
            insert j₀ (Finset.univ.filter fun j : Fin O.r => j.val < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]; omega
        have hnotmem : j₀ ∉ Finset.univ.filter fun j : Fin O.r => j.val < k := by simp [j₀]
        have hsplit := c5a_prod_split j₀
          (fun i => if i.val < k then uD i (w i) else u i (w i))
          (fun i => if i.val < k + 1 then uD i (w i) else u i (w i))
          (fun i => term j₀ i (w i))
          (by simp [j₀, term])
          (fun i hi => by
            have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            by_cases h1 : i.val < k
            · simp [h1, Nat.lt_succ_of_lt h1]
            · have h2 : ¬ i.val < k + 1 := by omega
              simp [h1, h2])
          (fun i hi => by
            by_cases h1 : i.val < k
            · have hlt' : i.val < j₀.val := h1
              simp only [term, h1, hlt', ↓reduceIte]
            · have hnlt : ¬ i.val < j₀.val := h1
              simp only [term, h1, hnlt, hi, ↓reduceIte])
        have hih := ih (Nat.le_of_lt hlt)
        rw [hfilt, Finset.sum_insert hnotmem]
        linear_combination -hsplit + hih
    have htop := hgen O.r le_rfl
    have h1 : (∏ i : Fin O.r, if i.val < O.r then uD i (w i) else u i (w i)) = ∏ i, uD i (w i) :=
      Finset.prod_congr rfl fun i _ => ite_eq_left_iff.mpr fun h => absurd i.isLt h
    have h2 : (Finset.univ.filter fun j : Fin O.r => j.val < O.r) = Finset.univ := by ext j; simp
    rw [h1, h2] at htop
    linear_combination -htop
  have hterm_zero : ∀ j : Fin O.r,
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW))
        atTop (𝓝 0) := fun j => by
    haveI := hprob_i j
    refine c5a_rwm_old_vanish_prod hPub O d mW hmp D hD_rwm hce_prod (fun i => (v i : O.K i → ℂ)) (term j)
      (fun i => ⟨(v i).continuous.measurable, ‖v i‖, norm_nonneg _, fun x => (v i).norm_coe_le_norm x⟩)
      (fun i => by
        dsimp only [term]; split_ifs
        · exact ⟨(huD_m i).mono (D i).le le_rfl, ‖u i‖, norm_nonneg _, huD_b i⟩
        · exact ⟨(u i).continuous.measurable.sub ((huD_m i).mono (D i).le le_rfl), 2 * ‖u i‖, by positivity,
            fun x => (norm_sub_le _ _).trans (by linarith [(u i).norm_coe_le_norm x, huD_b i x])⟩
        · exact ⟨(u i).continuous.measurable, ‖u i‖, norm_nonneg _, fun x => (u i).norm_coe_le_norm x⟩)
      ⟨j, ?_⟩
    have htj : term j j = (u j : O.K j → ℂ) - uD j := funext fun x => by simp [term]
    rw [htj]
    have h1 := condExp_sub
      ((memLp_top_of_bound (μ := mW.map (fun w => w j)) (u j).continuous.aestronglyMeasurable ‖u j‖ (Eventually.of_forall fun x => (u j).norm_coe_le_norm x)).integrable le_top)
      ((memLp_top_of_bound (μ := mW.map (fun w => w j)) ((huD_m j).mono (D j).le le_rfl).aestronglyMeasurable ‖u j‖ (Eventually.of_forall (huD_b j))).integrable le_top)
      (D j).ms
    have h2 : (mW.map (fun w => w j))[uD j | (D j).ms] = uD j :=
      condExp_of_stronglyMeasurable (D j).le (huD_m j).stronglyMeasurable
        ((memLp_top_of_bound ((huD_m j).mono (D j).le le_rfl).aestronglyMeasurable ‖u j‖ (Eventually.of_forall (huD_b j))).integrable le_top)
    filter_upwards [h1, huD_ae j] with x hx1 hx2
    change ((mW.map (fun w => w j))[(u j : O.K j → ℂ) - uD j | (D j).ms]) x = 0
    rw [hx1, Pi.sub_apply, h2, hx2, sub_self]
  have hsum_zero : Tendsto (fun H : ℕ => (O.r : ℝ) * ∑ j : Fin O.r, cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW))
      atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun j _ => hterm_zero j
    simpa using h1.const_mul (O.r : ℝ)
  refine squeeze_zero (fun H => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (fun H => ?_) hsum_zero
  have hterm_h : ∀ h : ℕ,
      ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW ≤
        (O.r : ℝ) * ∑ j : Fin O.r,
          ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
    have hmp_h := measurePreserving_intIter Ud hmp h
    have hfun_ae : (fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w'))) =ᵐ[mW]
        ∑ j : Fin O.r, fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) := by
      filter_upwards [hmp_h.quasiMeasurePreserving.ae_eq_comp hce_u] with w' hw'
      simp only [Function.comp_apply, Pi.sub_apply, Finset.sum_apply, c5aOrbitProdFun_apply] at hw' ⊢
      rw [hw', ← Finset.mul_sum, ← htelescope]
    have hterm_bd : ∀ j w', ‖(∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i))‖ ≤
        (∏ i, ‖v i‖) * (∏ i, (2 * ‖u i‖)) := fun j w' => by
      rw [norm_mul, norm_prod, norm_prod]
      exact mul_le_mul (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm _))
        (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => by
          dsimp only [term]; split_ifs
          · linarith [huD_b i (intIter Ud h w' i), norm_nonneg (u i)]
          · exact (norm_sub_le _ _).trans (by linarith [(u i).norm_coe_le_norm (intIter Ud h w' i), huD_b i (intIter Ud h w' i)])
          · linarith [(u i).norm_coe_le_norm (intIter Ud h w' i), norm_nonneg (u i)]))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hint_j : ∀ j : Fin O.r, Integrable (fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i))) mW := fun j =>
      (integrable_const ((∏ i, ‖v i‖) * (∏ i, (2 * ‖u i‖)))).mono'
        ((Finset.aestronglyMeasurable_fun_prod _ fun i _ => ((v i).continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable).mul
          (Finset.aestronglyMeasurable_fun_prod _ fun i _ => by
            have hm : Measurable (term j i) := by
              dsimp only [term]; split_ifs
              · exact (huD_m i).mono (D i).le le_rfl
              · exact (u i).continuous.measurable.sub ((huD_m i).mono (D i).le le_rfl)
              · exact (u i).continuous.measurable
            exact (hm.comp ((measurable_pi_apply i).comp (measurable_intIter Ud h))).aestronglyMeasurable))
        (Eventually.of_forall (hterm_bd j))
    have hce_sum : mW[fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms] =ᵐ[mW]
        fun w => ∑ j : Fin O.r, (mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w :=
      ((condExp_congr_ae hfun_ae).trans (condExp_finsetSum (fun j _ => hint_j j) DW.ms)).mono
        fun w hw => by simpa [Finset.sum_apply] using hw
    have hsq_j : ∀ j : Fin O.r, Integrable (fun w =>
        ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2) mW := fun j => by
      have hmem2 : MemLp (fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i))) 2 mW :=
        (memLp_top_of_bound (hint_j j).aestronglyMeasurable ((∏ i, ‖v i‖) * (∏ i, (2 * ‖u i‖)))
          (Eventually.of_forall (hterm_bd j))).mono_exponent le_top
      have hce2 : MemLp (mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hmem2.eLpNorm_lt_top
      exact hce2.norm.integrable_sq
    have hLHS_int : Integrable (fun w => ‖(mW[fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2) mW := by
      have hu2 : MemLp (c5aOrbitProdFun O u : O.Space → ℂ) 2 mW :=
        (memLp_top_of_bound (c5aOrbitProdFun O u).continuous.aestronglyMeasurable ‖c5aOrbitProdFun O u‖
          (Eventually.of_forall fun w => (c5aOrbitProdFun O u).norm_coe_le_norm w)).mono_exponent le_top
      have huD2 : MemLp (mW[c5aOrbitProdFun O u | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hu2.eLpNorm_lt_top
      have hprod2 : MemLp (fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w'))) 2 mW :=
        (memLp_top_of_bound (c5aOrbitProdFun O v).continuous.aestronglyMeasurable ‖c5aOrbitProdFun O v‖
          (Eventually.of_forall fun w => (c5aOrbitProdFun O v).norm_coe_le_norm w)).fun_mul ((hu2.sub huD2).comp_measurePreserving hmp_h)
      have hce2 : MemLp (mW[fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hprod2.eLpNorm_lt_top
      exact hce2.norm.integrable_sq
    have hpt : ∀ᵐ w ∂mW,
        ‖(mW[fun w' => c5aOrbitProdFun O v w' *
            ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ≤
          (O.r : ℝ) * ∑ j : Fin O.r, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 := by
      filter_upwards [hce_sum] with w hw
      rw [hw]
      calc ‖∑ j : Fin O.r, (mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2
          ≤ (∑ j : Fin O.r, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (O.r : ℝ) * ∑ j : Fin O.r,
              ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin O.r)))
              (f := fun j => ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖)
    calc ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' *
            ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW
        ≤ ∫ w, (O.r : ℝ) * ∑ j : Fin O.r, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW :=
          integral_mono_ae hLHS_int ((integrable_finsetSum _ fun j _ => hsq_j j).const_mul _) hpt
      _ = (O.r : ℝ) * ∑ j : Fin O.r, ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hsq_j j]
  calc cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' *
        ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW)
      = (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' *
          ((c5aOrbitProdFun O u - mW[c5aOrbitProdFun O u | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := rfl
    _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ((O.r : ℝ) * ∑ j : Fin O.r,
          ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm_h h) (by positivity)
    _ = (O.r : ℝ) * ∑ j : Fin O.r, cesaro H (fun h : ℕ =>
          ∫ w, ‖(mW[fun w' => (∏ i, v i (w' i)) * (∏ i, term j i (intIter Ud h w' i)) | DW.ms]) w‖ ^ 2 ∂mW) := by
        unfold cesaro
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_left_comm]

private def c5aVanishProp (O : OrbitSpace) (d : ℕ) (mW : Measure O.Space) (DW : SubSigma O.Space)
    (g₀ f₀ : C(O.Space, ℂ)) : Prop :=
  Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
    ∫ w, ‖(mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter (intIterEquiv O.homeo.toMeasurableEquiv d) h w')) | DW.ms]) w‖ ^ 2 ∂mW))
    atTop (𝓝 0)

private lemma c5a_rwm_old_alg_add_left
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (DW : SubSigma O.Space) (g₁ g₂ f₀ : C(O.Space, ℂ))
    (h1 : c5aVanishProp O d mW DW g₁ f₀) (h2 : c5aVanishProp O d mW DW g₂ f₀) :
    c5aVanishProp O d mW DW (g₁ + g₂) f₀ := by
  unfold c5aVanishProp at h1 h2 ⊢
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  have hi_ce : ∀ (w : O.Space → ℂ), MemLp w 2 mW → Integrable (fun x => ‖(mW[w | DW.ms]) x‖ ^ 2) mW := fun w hw => by
    have h2 : MemLp (mW[w | DW.ms]) 2 mW :=
      (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) w one_le_two).trans_lt hw.eLpNorm_lt_top
    exact h2.norm.integrable_sq
  have hmk : MemLp ((f₀ : O.Space → ℂ) - mW[f₀ | DW.ms]) 2 mW := by
    have hf0_2 : MemLp (f₀ : O.Space → ℂ) 2 mW :=
      (memLp_top_of_bound f₀.continuous.aestronglyMeasurable ‖f₀‖ (Eventually.of_forall fun w => f₀.norm_coe_le_norm w)).mono_exponent le_top
    have hf0D_2 : MemLp (mW[f₀ | DW.ms]) 2 mW :=
      (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hf0_2.eLpNorm_lt_top
    exact hf0_2.sub hf0D_2
  have hsq2 : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have htri := norm_add_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
  refine squeeze_zero (fun H => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (fun H => ?_) (by have h := (h1.add h2).const_mul (2 : ℝ); rwa [add_zero, mul_zero] at h)
  have hterm : ∀ h : ℕ,
      ∫ w, ‖(mW[fun w' => (g₁ + g₂) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW ≤
        2 * ∫ w, ‖(mW[fun w' => g₁ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW +
        2 * ∫ w, ‖(mW[fun w' => g₂ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
    have hmp_h := measurePreserving_intIter Ud hmp h
    let m1 : O.Space → ℂ := fun w' => g₁ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w'))
    let m2 : O.Space → ℂ := fun w' => g₂ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w'))
    have hm1 : MemLp m1 2 mW :=
      (memLp_top_of_bound g₁.continuous.aestronglyMeasurable ‖g₁‖ (Eventually.of_forall fun w => g₁.norm_coe_le_norm w)).fun_mul (hmk.comp_measurePreserving hmp_h)
    have hm2 : MemLp m2 2 mW :=
      (memLp_top_of_bound g₂.continuous.aestronglyMeasurable ‖g₂‖ (Eventually.of_forall fun w => g₂.norm_coe_le_norm w)).fun_mul (hmk.comp_measurePreserving hmp_h)
    have hEq : (fun w' => (g₁ + g₂) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w'))) = m1 + m2 :=
      funext fun w' => by simp [m1, m2, add_mul]
    have hce := condExp_add (hm1.integrable one_le_two) (hm2.integrable one_le_two) DW.ms
    have hpt : ∀ᵐ w ∂mW, ‖(mW[m1 + m2 | DW.ms]) w‖ ^ 2 ≤ 2 * ‖(mW[m1 | DW.ms]) w‖ ^ 2 + 2 * ‖(mW[m2 | DW.ms]) w‖ ^ 2 :=
      hce.mono fun w hw => by rw [hw, Pi.add_apply]; exact hsq2 _ _
    have hi12 : Integrable (fun w => 2 * ‖(mW[m1 | DW.ms]) w‖ ^ 2 + 2 * ‖(mW[m2 | DW.ms]) w‖ ^ 2) mW :=
      ((hi_ce m1 hm1).const_mul 2).add ((hi_ce m2 hm2).const_mul 2)
    rw [hEq]
    have hI := integral_mono_ae (hi_ce (m1 + m2) (hm1.add hm2)) hi12 hpt
    rw [integral_add ((hi_ce m1 hm1).const_mul 2) ((hi_ce m2 hm2).const_mul 2), integral_const_mul, integral_const_mul] at hI
    exact hI
  calc cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => (g₁ + g₂) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW)
      = (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => (g₁ + g₂) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := rfl
    _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (2 * ∫ w, ‖(mW[fun w' => g₁ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW +
          2 * ∫ w, ‖(mW[fun w' => g₂ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm h) (by positivity)
    _ = 2 * (cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₁ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) +
          cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₂ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW)) := by
        unfold cesaro; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, mul_left_comm (H : ℝ)⁻¹, mul_left_comm (H : ℝ)⁻¹]

private lemma c5a_rwm_old_alg_smul_left
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (DW : SubSigma O.Space) (c : ℂ) (g₀ f₀ : C(O.Space, ℂ))
    (h1 : c5aVanishProp O d mW DW g₀ f₀) :
    c5aVanishProp O d mW DW (c • g₀) f₀ := by
  unfold c5aVanishProp at h1 ⊢
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  have heq : ∀ H : ℕ, cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => (c • g₀) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) =
      ‖c‖ ^ 2 * cesaro H (fun h : ℕ =>
        ∫ w, ‖(mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) := fun H => by
    have hterm : ∀ h : ℕ,
        ∫ w, ‖(mW[fun w' => (c • g₀) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW =
          ‖c‖ ^ 2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
      rw [← integral_const_mul]
      have hce : mW[fun w' => (c • g₀) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms] =ᵐ[mW]
          fun w => c * (mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w := by
        have he : (fun w' => (c • g₀) w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w'))) =
            c • fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) := funext fun w' => by simp [mul_assoc]
        rw [he]; exact condExp_smul c _ DW.ms
      exact integral_congr_ae (hce.mono fun w hw => by dsimp only; rw [hw, norm_mul, mul_pow])
    unfold cesaro; simp_rw [hterm]; rw [← Finset.mul_sum, mul_left_comm]
  have h := h1.const_mul (‖c‖ ^ 2); rw [mul_zero] at h
  exact h.congr fun H => (heq H).symm

private lemma c5a_rwm_old_alg_add_right
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (DW : SubSigma O.Space) (g₀ f₁ f₂ : C(O.Space, ℂ))
    (h1 : c5aVanishProp O d mW DW g₀ f₁) (h2 : c5aVanishProp O d mW DW g₀ f₂) :
    c5aVanishProp O d mW DW g₀ (f₁ + f₂) := by
  unfold c5aVanishProp at h1 h2 ⊢
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  have hi_ce : ∀ (w : O.Space → ℂ), MemLp w 2 mW → Integrable (fun x => ‖(mW[w | DW.ms]) x‖ ^ 2) mW := fun w hw => by
    have h2 : MemLp (mW[w | DW.ms]) 2 mW :=
      (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) w one_le_two).trans_lt hw.eLpNorm_lt_top
    exact h2.norm.integrable_sq
  have hmk : ∀ f₀ : C(O.Space, ℂ), MemLp ((f₀ : O.Space → ℂ) - mW[f₀ | DW.ms]) 2 mW := fun f₀ => by
    have hf0_2 : MemLp (f₀ : O.Space → ℂ) 2 mW :=
      (memLp_top_of_bound f₀.continuous.aestronglyMeasurable ‖f₀‖ (Eventually.of_forall fun w => f₀.norm_coe_le_norm w)).mono_exponent le_top
    have hf0D_2 : MemLp (mW[f₀ | DW.ms]) 2 mW :=
      (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hf0_2.eLpNorm_lt_top
    exact hf0_2.sub hf0D_2
  have hsq2 : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have htri := norm_add_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
  refine squeeze_zero (fun H => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (fun H => ?_) (by have h := (h1.add h2).const_mul (2 : ℝ); rwa [add_zero, mul_zero] at h)
  have hterm : ∀ h : ℕ,
      ∫ w, ‖(mW[fun w' => g₀ w' * (((f₁ + f₂) - mW[f₁ + f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW ≤
        2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₁ - mW[f₁ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW +
        2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₂ - mW[f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
    have hmp_h := measurePreserving_intIter Ud hmp h
    let m1 : O.Space → ℂ := fun w' => g₀ w' * ((f₁ - mW[f₁ | DW.ms]) (intIter Ud h w'))
    let m2 : O.Space → ℂ := fun w' => g₀ w' * ((f₂ - mW[f₂ | DW.ms]) (intIter Ud h w'))
    have hm1 : MemLp m1 2 mW :=
      (memLp_top_of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖ (Eventually.of_forall fun w => g₀.norm_coe_le_norm w)).fun_mul ((hmk f₁).comp_measurePreserving hmp_h)
    have hm2 : MemLp m2 2 mW :=
      (memLp_top_of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖ (Eventually.of_forall fun w => g₀.norm_coe_le_norm w)).fun_mul ((hmk f₂).comp_measurePreserving hmp_h)
    have hce_f : mW[⇑(f₁ + f₂) | DW.ms] =ᵐ[mW] mW[⇑f₁ | DW.ms] + mW[⇑f₂ | DW.ms] := by
      rw [ContinuousMap.coe_add]
      exact condExp_add (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) DW.ms
    have hfun_ae : (fun w' => g₀ w' * (((f₁ + f₂) - mW[f₁ + f₂ | DW.ms]) (intIter Ud h w'))) =ᵐ[mW] m1 + m2 := by
      filter_upwards [hmp_h.quasiMeasurePreserving.ae_eq_comp hce_f] with w' hw'
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, m1, m2] at hw' ⊢
      rw [hw']; ring
    have hce := (condExp_congr_ae hfun_ae).trans (condExp_add (hm1.integrable one_le_two) (hm2.integrable one_le_two) DW.ms)
    have hpt : ∀ᵐ w ∂mW, ‖(mW[fun w' => g₀ w' * (((f₁ + f₂) - mW[f₁ + f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ≤
        2 * ‖(mW[m1 | DW.ms]) w‖ ^ 2 + 2 * ‖(mW[m2 | DW.ms]) w‖ ^ 2 :=
      hce.mono fun w hw => by rw [hw, Pi.add_apply]; exact hsq2 _ _
    have hi12 : Integrable (fun w => 2 * ‖(mW[m1 | DW.ms]) w‖ ^ 2 + 2 * ‖(mW[m2 | DW.ms]) w‖ ^ 2) mW :=
      ((hi_ce m1 hm1).const_mul 2).add ((hi_ce m2 hm2).const_mul 2)
    have hI := integral_mono_ae (hi_ce _ ((hm1.add hm2).ae_eq hfun_ae.symm)) hi12 hpt
    rw [integral_add ((hi_ce m1 hm1).const_mul 2) ((hi_ce m2 hm2).const_mul 2), integral_const_mul, integral_const_mul] at hI
    exact hI
  calc cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₀ w' * (((f₁ + f₂) - mW[f₁ + f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW)
      = (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g₀ w' * (((f₁ + f₂) - mW[f₁ + f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := rfl
    _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₁ - mW[f₁ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW +
          2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₂ - mW[f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm h) (by positivity)
    _ = 2 * (cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₀ w' * ((f₁ - mW[f₁ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) +
          cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₀ w' * ((f₂ - mW[f₂ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW)) := by
        unfold cesaro; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, mul_left_comm (H : ℝ)⁻¹, mul_left_comm (H : ℝ)⁻¹]

private lemma c5a_rwm_old_alg_smul_right
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (DW : SubSigma O.Space) (c : ℂ) (g₀ f₀ : C(O.Space, ℂ))
    (h1 : c5aVanishProp O d mW DW g₀ f₀) :
    c5aVanishProp O d mW DW g₀ (c • f₀) := by
  unfold c5aVanishProp at h1 ⊢
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  have heq : ∀ H : ℕ, cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => g₀ w' * (((c • f₀) - mW[c • f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) =
      ‖c‖ ^ 2 * cesaro H (fun h : ℕ =>
        ∫ w, ‖(mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) := fun H => by
    have hterm : ∀ h : ℕ,
        ∫ w, ‖(mW[fun w' => g₀ w' * (((c • f₀) - mW[c • f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW =
          ‖c‖ ^ 2 * ∫ w, ‖(mW[fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
      rw [← integral_const_mul]
      have hmp_h := measurePreserving_intIter Ud hmp h
      have hce_f : mW[⇑(c • f₀) | DW.ms] =ᵐ[mW] c • mW[⇑f₀ | DW.ms] := by
        rw [ContinuousMap.coe_smul]
        exact condExp_smul c (f₀ : O.Space → ℂ) DW.ms
      have hfun_ae : (fun w' => g₀ w' * (((c • f₀) - mW[c • f₀ | DW.ms]) (intIter Ud h w'))) =ᵐ[mW]
          c • fun w' => g₀ w' * ((f₀ - mW[f₀ | DW.ms]) (intIter Ud h w')) := by
        filter_upwards [hmp_h.quasiMeasurePreserving.ae_eq_comp hce_f] with w' hw'
        simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hw' ⊢
        rw [hw']; ring
      have hce := (condExp_congr_ae hfun_ae).trans (condExp_smul c _ DW.ms)
      exact integral_congr_ae (hce.mono fun w hw => by dsimp only; rw [hw, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow])
    unfold cesaro; simp_rw [hterm]; rw [← Finset.mul_sum, mul_left_comm]
  have h := h1.const_mul (‖c‖ ^ 2); rw [mul_zero] at h
  exact h.congr fun H => (heq H).symm

private lemma c5a_rwm_old_alg_vanish_aux
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (DW : SubSigma O.Space)
    (hbase : ∀ (v u : ∀ i : Fin O.r, C(O.K i, ℂ)),
      c5aVanishProp O d mW DW (c5aOrbitProdFun O v) (c5aOrbitProdFun O u))
    (g' f' : C(O.Space, ℂ)) (hg' : g' ∈ c5aOrbitEAlg O) (hf' : f' ∈ c5aOrbitEAlg O) :
    c5aVanishProp O d mW DW g' f' := by
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  refine Submodule.span_induction (p := fun g₀ _ => c5aVanishProp O d mW DW g₀ f')
    ?_
    (by
      unfold c5aVanishProp
      have h0 : ∀ H : ℕ, cesaro H (fun h : ℕ =>
          ∫ w, ‖(mW[fun w' => (0 : C(O.Space, ℂ)) w' * ((f' - mW[f' | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) = 0 := fun H => by
        have hterm : ∀ h : ℕ, ∫ w, ‖(mW[fun w' => (0 : C(O.Space, ℂ)) w' * ((f' - mW[f' | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW = 0 := fun h => by
          have hz : (fun w' : O.Space => (0 : C(O.Space, ℂ)) w' * ((f' - mW[f' | DW.ms]) (intIter Ud h w'))) = 0 := funext fun w' => by simp
          rw [hz, condExp_zero]; simp
        unfold cesaro; simp_rw [hterm]; simp
      exact tendsto_const_nhds.congr fun H => (h0 H).symm)
    (fun x y _ _ h1 h2 => c5a_rwm_old_alg_add_left O d mW hmp DW x y f' h1 h2)
    (fun c x _ h1 => c5a_rwm_old_alg_smul_left O d mW DW c x f' h1) hg'
  rintro _ ⟨v, rfl⟩
  refine Submodule.span_induction (p := fun f₀ _ => c5aVanishProp O d mW DW (c5aOrbitProdFun O v) f₀)
    ?_
    (by
      unfold c5aVanishProp
      have h0 : ∀ H : ℕ, cesaro H (fun h : ℕ =>
          ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' * (((0 : C(O.Space, ℂ)) - mW[(0 : C(O.Space, ℂ)) | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW) = 0 := fun H => by
        have hterm : ∀ h : ℕ, ∫ w, ‖(mW[fun w' => c5aOrbitProdFun O v w' * (((0 : C(O.Space, ℂ)) - mW[(0 : C(O.Space, ℂ)) | DW.ms]) (intIter Ud h w')) | DW.ms]) w‖ ^ 2 ∂mW = 0 := fun h => by
          have hz : (fun w' : O.Space => c5aOrbitProdFun O v w' * (((0 : C(O.Space, ℂ)) - mW[(0 : C(O.Space, ℂ)) | DW.ms]) (intIter Ud h w'))) = 0 := funext fun w' => by
            have hcz : mW[(0 : C(O.Space, ℂ)) | DW.ms] = 0 := by
              change mW[(0 : O.Space → ℂ) | DW.ms] = 0; exact condExp_zero
            simp [hcz]
          rw [hz, condExp_zero]; simp
        unfold cesaro; simp_rw [hterm]; simp
      exact tendsto_const_nhds.congr fun H => (h0 H).symm)
    (fun x y _ _ h1 h2 => c5a_rwm_old_alg_add_right O d mW hmp DW (c5aOrbitProdFun O v) x y h1 h2)
    (fun c x _ h1 => c5a_rwm_old_alg_smul_right O d mW hmp DW c (c5aOrbitProdFun O v) x h1) hf'
  rintro _ ⟨u, rfl⟩
  exact hbase v u

private lemma c5a_rwm_old_alg_vanish (hPub : PublishedInputs)
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (D : ∀ i : Fin O.r, SubSigma (O.K i))
    (hD_rwm : ∀ i : Fin O.r,
      let μi : Measure (O.K i) := mW.map (fun w => w i)
      haveI : IsProbabilityMeasure μi := isProb_map (measurable_pi_apply i)
      IsRelativelyWeaklyMixing μi (O.coordStep i d) (D i))
    (hce_prod :
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
        mW[fun w => ∏ i : Fin O.r, φ i (w i) | (c5aOrbitDW O D).ms] =ᵐ[mW]
          fun w => ∏ i : Fin O.r, ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i))
    (g' f' : C(O.Space, ℂ)) (hg' : g' ∈ c5aOrbitEAlg O) (hf' : f' ∈ c5aOrbitEAlg O) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
      ∫ w, ‖(mW[fun w' => g' w' * ((f' - mW[f' | (c5aOrbitDW O D).ms]) (intIter (intIterEquiv O.homeo.toMeasurableEquiv d) h w')) |
        (c5aOrbitDW O D).ms]) w‖ ^ 2 ∂mW))
      atTop (𝓝 0) :=
  c5a_rwm_old_alg_vanish_aux O d mW hmp (c5aOrbitDW O D)
    (fun v u => c5a_rwm_old_vanish_elem hPub O d mW hmp D hD_rwm hce_prod v u)
    g' f' hg' hf'

/-- Relative weak mixing of an admissible orbit's empirical law over the join of coordinate distal bases. -/
private lemma c5a_rwm_product_old (hPub : PublishedInputs)
    (O : OrbitSpace) (d : ℕ)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv O.homeo.toMeasurableEquiv d) mW mW)
    (D : ∀ i : Fin O.r, SubSigma (O.K i))
    (hD_rwm : ∀ i : Fin O.r,
      let μi : Measure (O.K i) := mW.map (fun w => w i)
      haveI : IsProbabilityMeasure μi := isProb_map (measurable_pi_apply i)
      IsRelativelyWeaklyMixing μi (O.coordStep i d) (D i))
    (hD_prod :
      let DW : SubSigma O.Space :=
        SubSigma.iSup fun i : Fin O.r =>
          SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)
      ∀ (ψ : O.Space → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : O.Space => w i))) →
        ∫ w, ψ w * (∏ i : Fin O.r, φ i (w i)) ∂mW =
        ∫ w, ψ w * (∏ i : Fin O.r,
          ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) ∂mW) :
    let DW : SubSigma O.Space :=
      SubSigma.iSup fun i : Fin O.r =>
        SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)
    IsRelativelyWeaklyMixing mW (intIterEquiv O.homeo.toMeasurableEquiv d) DW := by
  intro DW
  let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
  obtain ⟨hDW_inv, hce_prod⟩ := c5a_rwm_old_ce_prod O d mW D (fun i => (hD_rwm i).1) hD_prod
  have hvanish_alg := c5a_rwm_old_alg_vanish hPub O d mW hmp D hD_rwm hce_prod
  have hEAlg_L2 : ∀ (f : O.Space → ℂ) (M : ℝ), 0 ≤ M → Measurable f → (∀ w, ‖f w‖ ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∃ u : C(O.Space, ℂ), u ∈ c5aOrbitEAlg O ∧ (eLpNorm (f - (u : O.Space → ℂ)) 2 mW).toReal < δ := by
    intro f M hM hfm hfb δ hδ
    have hδ' : 0 < (δ / 2) ^ 2 / (2 * M + 1) := by positivity
    obtain ⟨g, hgb, hgL1⟩ := c5a_cont_dense_L1 mW f M hM hfm hfb ((δ / 2) ^ 2 / (2 * M + 1)) hδ'
    obtain ⟨u, huAlg, hdu⟩ := Metric.mem_closure_iff.mp (c5a_orbitEAlg_dense O g) (δ / 2) (half_pos hδ)
    refine ⟨u, huAlg, ?_⟩
    have hf2 : MemLp f 2 mW := (memLp_top_of_bound hfm.aestronglyMeasurable M (Eventually.of_forall hfb)).mono_exponent le_top
    have hg2 : MemLp (g : O.Space → ℂ) 2 mW := (memLp_top_of_bound g.continuous.aestronglyMeasurable M (Eventually.of_forall hgb)).mono_exponent le_top
    have hu2 : MemLp (u : O.Space → ℂ) 2 mW := (memLp_top_of_bound u.continuous.aestronglyMeasurable ‖u‖ (Eventually.of_forall fun w => u.norm_coe_le_norm w)).mono_exponent le_top
    have hfg : (eLpNorm (f - (g : O.Space → ℂ)) 2 mW).toReal < δ / 2 := by
      have hsq : (eLpNorm (f - (g : O.Space → ℂ)) 2 mW).toReal ^ 2 < (δ / 2) ^ 2 := by
        rw [c5a_toReal_eLpNorm_two_sq (hf2.sub hg2).aestronglyMeasurable]
        have hpt : ∀ w, ‖f w - g w‖ ^ 2 ≤ (2 * M + 1) * ‖f w - g w‖ := fun w => by
          have h1 : ‖f w - g w‖ ≤ 2 * M + 1 := (norm_sub_le _ _).trans (by linarith [hfb w, hgb w])
          nlinarith [norm_nonneg (f w - g w)]
        have hle := integral_mono (hf2.sub hg2).norm.integrable_sq
          (((hf2.sub hg2).integrable one_le_two).norm.const_mul (2 * M + 1)) hpt
        rw [integral_const_mul] at hle
        have hlt := (mul_lt_mul_of_pos_left hgL1 (show (0 : ℝ) < 2 * M + 1 by linarith))
        rw [mul_div_cancel₀ _ (show (2 * M + 1 : ℝ) ≠ 0 by linarith)] at hlt
        exact hle.trans_lt hlt
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f - (g : O.Space → ℂ)) 2 mW)]
    have hgu : (eLpNorm ((g : O.Space → ℂ) - (u : O.Space → ℂ)) 2 mW).toReal < δ / 2 := by
      have hsq : (eLpNorm ((g : O.Space → ℂ) - (u : O.Space → ℂ)) 2 mW).toReal ^ 2 < (δ / 2) ^ 2 := by
        rw [c5a_toReal_eLpNorm_two_sq (hg2.sub hu2).aestronglyMeasurable]
        have hpt : ∀ w, ‖g w - u w‖ ^ 2 ≤ (dist g u) ^ 2 := fun w => by
          rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg (ContinuousMap.dist_apply_le_dist w) 2
        calc ∫ w, ‖g w - u w‖ ^ 2 ∂mW ≤ ∫ _w, (dist g u) ^ 2 ∂mW :=
              integral_mono (hg2.sub hu2).norm.integrable_sq (integrable_const _) hpt
          _ = (dist g u) ^ 2 := by simp
          _ < (δ / 2) ^ 2 := by nlinarith [dist_nonneg (x := g) (y := u)]
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm ((g : O.Space → ℂ) - (u : O.Space → ℂ)) 2 mW)]
    have hsub : f - (u : O.Space → ℂ) = (f - (g : O.Space → ℂ)) + ((g : O.Space → ℂ) - (u : O.Space → ℂ)) := by funext w; simp
    rw [hsub]
    have hle := eLpNorm_add_le (f := f - (g : O.Space → ℂ)) (g := (g : O.Space → ℂ) - (u : O.Space → ℂ)) (p := 2) (μ := mW) one_le_two
    have h1 : eLpNorm (f - (g : O.Space → ℂ)) 2 mW ≠ ⊤ := (hf2.sub hg2).eLpNorm_lt_top.ne
    have h2 : eLpNorm ((g : O.Space → ℂ) - (u : O.Space → ℂ)) 2 mW ≠ ⊤ := (hg2.sub hu2).eLpNorm_lt_top.ne
    have htri := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle).trans_eq (ENNReal.toReal_add h1 h2)
    linarith
  refine (hPub.ghwxz26_rwm_power O.Space mW Ud hmp DW hDW_inv).2.mpr ?_
  intro f g hf_top hg_top hfD0
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨fb, Mf, hfb_m, hfb_b, hffb⟩ := c5a_rep hf_top
  obtain ⟨gb, Mg, hgb_m, hgb_b, hggb⟩ := c5a_rep hg_top
  let Mf' : ℝ := max 1 Mf
  have hMf' : 0 < Mf' := by positivity
  have hfb_b' : ∀ w, ‖fb w‖ ≤ Mf' := fun w => (hfb_b w).trans (le_max_right _ _)
  let δ₁ : ℝ := Real.sqrt (ε / (12 * Mf' ^ 2))
  let Mg' : ℝ := max 1 Mg
  obtain ⟨g₁, hg₁_alg, hg₁_diff⟩ := hEAlg_L2 gb Mg' (by positivity) hgb_m (fun w => (hgb_b w).trans (le_max_right _ _)) δ₁ (Real.sqrt_pos.mpr (by positivity))
  let M₁' : ℝ := max 1 ‖g₁‖
  have hM₁' : 0 < M₁' := by positivity
  let δ₂ : ℝ := Real.sqrt (ε / (48 * M₁' ^ 2))
  obtain ⟨f₁, hf₁_alg, hf₁_diff⟩ := hEAlg_L2 fb Mf' hMf'.le hfb_m hfb_b' δ₂ (Real.sqrt_pos.mpr (by positivity))
  let f' : O.Space → ℂ := f₁ - mW[f₁ | DW.ms]
  obtain ⟨H₀, hH₀⟩ := Metric.tendsto_atTop.mp (hvanish_alg g₁ f₁ hg₁_alg hf₁_alg) (ε / 6) (by positivity)
  refine ⟨max 1 H₀, fun H hH => ?_⟩
  rw [dist_zero_right]
  have hHpos : 0 < H := lt_of_lt_of_le one_pos (le_trans (le_max_left 1 H₀) hH)
  have hgg₁ : (eLpNorm (g - (g₁ : O.Space → ℂ)) 2 mW).toReal < δ₁ := by
    have heq : eLpNorm (g - (g₁ : O.Space → ℂ)) 2 mW = eLpNorm (gb - (g₁ : O.Space → ℂ)) 2 mW :=
      eLpNorm_congr_ae (hggb.mono fun w hw => by simp only [Pi.sub_apply]; rw [hw])
    rwa [heq]
  have hff' : (eLpNorm (f - f') 2 mW).toReal ≤ 2 * δ₂ := by
    have h1 : (eLpNorm (f - (f₁ : O.Space → ℂ)) 2 mW).toReal < δ₂ := by
      have heq : eLpNorm (f - (f₁ : O.Space → ℂ)) 2 mW = eLpNorm (fb - (f₁ : O.Space → ℂ)) 2 mW :=
        eLpNorm_congr_ae (hffb.mono fun w hw => by simp only [Pi.sub_apply]; rw [hw])
      rwa [heq]
    have h2 : f - f' =ᵐ[mW] (f - (f₁ : O.Space → ℂ)) - mW[f - (f₁ : O.Space → ℂ) | DW.ms] := by
      have hsub := condExp_sub (hf_top.integrable le_top)
        (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) DW.ms
      filter_upwards [hsub, hfD0] with w hs h0
      simp only [Pi.sub_apply, f', hs, h0, Pi.zero_apply, zero_sub]; ring
    have hmem_d : MemLp (f - (f₁ : O.Space → ℂ)) 2 mW :=
      (hf_top.mono_exponent le_top).sub ((memLp_top_of_bound f₁.continuous.aestronglyMeasurable ‖f₁‖
        (Eventually.of_forall fun w => f₁.norm_coe_le_norm w)).mono_exponent le_top)
    have hce_le : eLpNorm (mW[f - (f₁ : O.Space → ℂ) | DW.ms]) 2 mW ≤ eLpNorm (f - (f₁ : O.Space → ℂ)) 2 mW :=
      eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two
    have htri : eLpNorm (f - f') 2 mW ≤ eLpNorm (f - (f₁ : O.Space → ℂ)) 2 mW + eLpNorm (mW[f - (f₁ : O.Space → ℂ) | DW.ms]) 2 mW := by
      rw [eLpNorm_congr_ae h2]
      exact eLpNorm_sub_le (f := f - (f₁ : O.Space → ℂ)) (g := mW[f - (f₁ : O.Space → ℂ) | DW.ms]) (p := 2) (μ := mW) one_le_two
    have hfin : eLpNorm (f - (f₁ : O.Space → ℂ)) 2 mW ≠ ⊤ := hmem_d.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) (htri.trans (add_le_add_right hce_le _))
    rw [ENNReal.toReal_add hfin hfin] at hto; linarith
  have hterm_le : ∀ h : ℕ,
      ∫ w, ‖(mW[fun w' => g w' * f (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW ≤
        3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
        3 * ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW := fun h => by
    let t1 : O.Space → ℂ := fun w' => (g w' - g₁ w') * f (intIter Ud h w')
    let t2 : O.Space → ℂ := fun w' => g₁ w' * (f (intIter Ud h w') - f' (intIter Ud h w'))
    let t3 : O.Space → ℂ := fun w' => g₁ w' * f' (intIter Ud h w')
    have hsplit : (fun w' => g w' * f (intIter Ud h w')) = fun w' => (t1 w' + t2 w') + t3 w' := by
      funext w'; dsimp only [t1, t2, t3]; ring
    have hmp_h := measurePreserving_intIter Ud hmp h
    have hf'_mem2 : MemLp f' 2 mW := by
      have hf1_2 : MemLp (f₁ : O.Space → ℂ) 2 mW :=
        (memLp_top_of_bound f₁.continuous.aestronglyMeasurable ‖f₁‖ (Eventually.of_forall fun w => f₁.norm_coe_le_norm w)).mono_exponent le_top
      have hce2 : MemLp (mW[f₁ | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) _ one_le_two).trans_lt hf1_2.eLpNorm_lt_top
      exact hf1_2.sub hce2
    have hg1_top : MemLp (g₁ : O.Space → ℂ) ⊤ mW :=
      memLp_top_of_bound g₁.continuous.aestronglyMeasurable M₁' (Eventually.of_forall fun w => (g₁.norm_coe_le_norm w).trans (le_max_right _ _))
    have ht1_mem : MemLp t1 2 mW := by
      have hgg1_2 : MemLp (g - (g₁ : O.Space → ℂ)) 2 mW :=
        (hg_top.mono_exponent le_top).sub (hg1_top.mono_exponent le_top)
      exact ((hf_top.comp_measurePreserving hmp_h).fun_mul hgg1_2).ae_eq
        (Eventually.of_forall fun w' => mul_comm _ _)
    have ht2_mem : MemLp t2 2 mW := hg1_top.fun_mul (((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h)
    have ht3_mem : MemLp t3 2 mW := hg1_top.fun_mul (hf'_mem2.comp_measurePreserving hmp_h)
    have hce_split : mW[fun w' => g w' * f (intIter Ud h w') | DW.ms] =ᵐ[mW]
        fun w => (mW[t1 | DW.ms]) w + (mW[t2 | DW.ms]) w + (mW[t3 | DW.ms]) w := by
      rw [hsplit]
      have h1 := condExp_add ((ht1_mem.add ht2_mem).integrable one_le_two) (ht3_mem.integrable one_le_two) DW.ms
      have h2 := condExp_add (ht1_mem.integrable one_le_two) (ht2_mem.integrable one_le_two) DW.ms
      filter_upwards [h1, h2] with w hw1 hw2
      change mW[t1 + t2 + t3 | DW.ms] w = _
      simp only [Pi.add_apply] at hw1 hw2; rw [hw1, hw2]
    have hce_mem2 : ∀ (w : O.Space → ℂ), MemLp w 2 mW → Integrable (fun x => ‖(mW[w | DW.ms]) x‖ ^ 2) mW ∧
        ∫ x, ‖(mW[w | DW.ms]) x‖ ^ 2 ∂mW ≤ (eLpNorm w 2 mW).toReal ^ 2 := fun w hw => by
      have hwD : MemLp (mW[w | DW.ms]) 2 mW :=
        (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) w one_le_two).trans_lt hw.eLpNorm_lt_top
      refine ⟨hwD.norm.integrable_sq, ?_⟩
      rw [← c5a_toReal_eLpNorm_two_sq hwD.aestronglyMeasurable]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hw.eLpNorm_lt_top.ne (eLpNorm_condExp_le_eLpNorm (m := DW.ms) (μ := mW) (p := 2) w one_le_two)) 2
    have ht1_norm : (eLpNorm t1 2 mW).toReal ^ 2 ≤ Mf' ^ 2 * δ₁ ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq ht1_mem.aestronglyMeasurable]
      have hle_pt : ∀ᵐ w' ∂mW, ‖t1 w'‖ ^ 2 ≤ Mf' ^ 2 * ‖g w' - g₁ w'‖ ^ 2 := by
        filter_upwards [hmp_h.quasiMeasurePreserving.ae_eq_comp hffb] with w' hw'
        simp only [Function.comp_apply] at hw'
        dsimp only [t1]; rw [hw', norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfb_b' _) 2) (sq_nonneg _)
      have hgg1_sq : Integrable (fun w' => ‖g w' - g₁ w'‖ ^ 2) mW :=
        ((hg_top.mono_exponent le_top).sub (hg1_top.mono_exponent le_top)).norm.integrable_sq
      calc ∫ w', ‖t1 w'‖ ^ 2 ∂mW ≤ ∫ w', Mf' ^ 2 * ‖g w' - g₁ w'‖ ^ 2 ∂mW :=
            integral_mono_ae ht1_mem.norm.integrable_sq (hgg1_sq.const_mul _) hle_pt
        _ = Mf' ^ 2 * ∫ w', ‖g w' - g₁ w'‖ ^ 2 ∂mW := integral_const_mul _ _
        _ = Mf' ^ 2 * (eLpNorm (g - (g₁ : O.Space → ℂ)) 2 mW).toReal ^ 2 := by
            have h1 : (fun w' => ‖g w' - g₁ w'‖ ^ 2) = fun w' => ‖(g - (g₁ : O.Space → ℂ)) w'‖ ^ 2 := rfl
            rw [h1, ← c5a_toReal_eLpNorm_two_sq ((hg_top.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).sub (hg1_top.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top))).aestronglyMeasurable]
        _ ≤ Mf' ^ 2 * δ₁ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hgg₁.le 2) (sq_nonneg _)
    have ht2_norm : (eLpNorm t2 2 mW).toReal ^ 2 ≤ M₁' ^ 2 * (2 * δ₂) ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq ht2_mem.aestronglyMeasurable]
      have hff'_sq : Integrable (fun w' => ‖(f - f') (intIter Ud h w')‖ ^ 2) mW :=
        (((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h).norm.integrable_sq
      calc ∫ w', ‖t2 w'‖ ^ 2 ∂mW ≤ ∫ w', M₁' ^ 2 * ‖(f - f') (intIter Ud h w')‖ ^ 2 ∂mW :=
            integral_mono ht2_mem.norm.integrable_sq (hff'_sq.const_mul _) fun w' => by
              dsimp only [t2]; rw [Pi.sub_apply, norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((g₁.norm_coe_le_norm w').trans (le_max_right _ _)) 2) (sq_nonneg _)
        _ = M₁' ^ 2 * ∫ w', ‖(f - f') (intIter Ud h w')‖ ^ 2 ∂mW := integral_const_mul _ _
        _ = M₁' ^ 2 * (eLpNorm (f - f') 2 mW).toReal ^ 2 := by
            have hcomp_eq : (fun w' => ‖(f - f') (intIter Ud h w')‖ ^ 2) = fun w' => ‖((f - f') ∘ intIter Ud h) w'‖ ^ 2 := rfl
            rw [hcomp_eq, ← c5a_toReal_eLpNorm_two_sq (((hf_top.mono_exponent le_top).sub hf'_mem2).comp_measurePreserving hmp_h).aestronglyMeasurable,
              eLpNorm_comp_measurePreserving ((hf_top.mono_exponent le_top).sub hf'_mem2).aestronglyMeasurable hmp_h]
        _ ≤ M₁' ^ 2 * (2 * δ₂) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hff' 2) (sq_nonneg _)
    have hpt3 : ∀ᵐ w ∂mW, ‖(mW[fun w' => g w' * f (intIter Ud h w') | DW.ms]) w‖ ^ 2 ≤
        3 * ‖(mW[t1 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t2 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t3 | DW.ms]) w‖ ^ 2 := by
      filter_upwards [hce_split] with w hw
      rw [hw]
      have htri : ‖(mW[t1 | DW.ms]) w + (mW[t2 | DW.ms]) w + (mW[t3 | DW.ms]) w‖ ≤
          ‖(mW[t1 | DW.ms]) w‖ + ‖(mW[t2 | DW.ms]) w‖ + ‖(mW[t3 | DW.ms]) w‖ := by
        linarith [norm_add_le ((mW[t1 | DW.ms]) w + (mW[t2 | DW.ms]) w) ((mW[t3 | DW.ms]) w),
          norm_add_le ((mW[t1 | DW.ms]) w) ((mW[t2 | DW.ms]) w)]
      have hsq3 : (‖(mW[t1 | DW.ms]) w‖ + ‖(mW[t2 | DW.ms]) w‖ + ‖(mW[t3 | DW.ms]) w‖) ^ 2 ≤
          3 * ‖(mW[t1 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t2 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t3 | DW.ms]) w‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(mW[t1 | DW.ms]) w‖ - ‖(mW[t2 | DW.ms]) w‖),
          sq_nonneg (‖(mW[t2 | DW.ms]) w‖ - ‖(mW[t3 | DW.ms]) w‖),
          sq_nonneg (‖(mW[t3 | DW.ms]) w‖ - ‖(mW[t1 | DW.ms]) w‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq3
    have hgf_top : MemLp (fun w' => g w' * f (intIter Ud h w')) ⊤ mW :=
      hg_top.fun_mul (hf_top.comp_measurePreserving hmp_h)
    have hgf_mem : MemLp (fun w' => g w' * f (intIter Ud h w')) 2 mW := hgf_top.mono_exponent le_top
    have hi1 := (hce_mem2 t1 ht1_mem).1
    have hi2 := (hce_mem2 t2 ht2_mem).1
    have hi3 := (hce_mem2 t3 ht3_mem).1
    have hi12 : Integrable (fun w => 3 * ‖(mW[t1 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t2 | DW.ms]) w‖ ^ 2) mW :=
      (hi1.const_mul 3).add (hi2.const_mul 3)
    have hi123 : Integrable (fun w => (3 * ‖(mW[t1 | DW.ms]) w‖ ^ 2 + 3 * ‖(mW[t2 | DW.ms]) w‖ ^ 2) + 3 * ‖(mW[t3 | DW.ms]) w‖ ^ 2) mW :=
      hi12.add (hi3.const_mul 3)
    have hI := integral_mono_ae (hce_mem2 _ hgf_mem).1 hi123 hpt3
    rw [integral_add hi12 (hi3.const_mul 3), integral_add (hi1.const_mul 3) (hi2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hI
    linarith [(hce_mem2 t1 ht1_mem).2, (hce_mem2 t2 ht2_mem).2, ht1_norm, ht2_norm]
  have hreal_ces : ‖cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g w' * f (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW)‖ =
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g w' * f (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW := by
    unfold cesaro; rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hzero_H : (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW < ε / 6 := by
    have h1 := hH₀ H (le_trans (le_max_right 1 H₀) hH)
    rw [dist_zero_right] at h1
    have h2 : ‖cesaro H (fun h : ℕ => ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW)‖ =
        (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW := by
      unfold cesaro; rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    rwa [← h2]
  have hδ1_sq : 3 * (Mf' ^ 2 * δ₁ ^ 2) = ε / 4 := by
    dsimp only [δ₁]; rw [Real.sq_sqrt (by positivity)]; field_simp [hMf'.ne']; ring
  have hδ2_sq : 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) = ε / 4 := by
    dsimp only [δ₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hM₁'.ne']; ring
  rw [hreal_ces]
  calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g w' * f (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW
      ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
          3 * ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hterm_le h) (by positivity)
    _ = 3 * (Mf' ^ 2 * δ₁ ^ 2) + 3 * (M₁' ^ 2 * (2 * δ₂) ^ 2) +
        3 * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∫ w, ‖(mW[fun w' => g₁ w' * f' (intIter Ud h w') | DW.ms]) w‖ ^ 2 ∂mW) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
          mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hHpos.ne'), one_mul]; ring
    _ < ε := by linarith

/-! ### Final Block 3 helpers: `L^1` condExp contraction, `relIndepSquare` pullback, coordinate transport, and `c5a_closure_c` -/

private lemma c5a_integral_norm_condExp_le {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (D : SubSigma Y) (φ : Y → ℂ) (hφ : Integrable φ μ) :
    ∫ y, ‖(μ[φ | D.ms]) y‖ ∂μ ≤ ∫ y, ‖φ y‖ ∂μ := by
  let κD : @Kernel Y Y D.ms mY := @condExpKernel Y mY _ μ _ D.ms
  have hκD_markov : @IsMarkovKernel Y Y D.ms mY κD :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y D.ms mY _ μ _
  have hce_φ := condExp_ae_eq_integral_condExpKernel (μ := μ) D.le hφ
  have hce_n := condExp_ae_eq_integral_condExpKernel (μ := μ) D.le hφ.norm
  have hle : ∀ᵐ y ∂μ, ‖(μ[φ | D.ms]) y‖ ≤ (μ[fun z => ‖φ z‖ | D.ms]) y := by
    filter_upwards [hce_φ, hce_n] with y h1 h2
    rw [h1, h2]
    exact norm_integral_le_integral_norm _
  calc ∫ y, ‖(μ[φ | D.ms]) y‖ ∂μ ≤ ∫ y, (μ[fun z => ‖φ z‖ | D.ms]) y ∂μ :=
        integral_mono_ae integrable_condExp.norm integrable_condExp hle
    _ = ∫ y, ‖φ y‖ ∂μ := integral_condExp D.le

private lemma c5a_norm_prod_sub_prod_le_M {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (M : ℝ) (hM : 1 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ M ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  have hM0 : 0 ≤ M := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have haM : ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖a i‖ ≤ ∏ _i ∈ s, M :=
            c5a_prod_le_prod s _ _ (fun _ _ => norm_nonneg _) (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        _ = M ^ s.card := by simp
    have hMs : M ^ s.card ≤ M ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hM0 s.card]
    have hbx : ‖b x‖ ≤ M := hb x (Finset.mem_insert_self x s)
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖a x - b x‖ * M ^ (s.card + 1) + M * (M ^ s.card * ∑ i ∈ s, ‖a i - b i‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (haM.trans hMs) (norm_nonneg _))
            (mul_le_mul hbx hih (norm_nonneg _) hM0)
      _ = M ^ (s.card + 1) * (‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖) := by rw [pow_succ]; ring

private lemma c5a_relIndepSquare_map_comap {Z X : Type*} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    [mX : MeasurableSpace X] [StandardBorelSpace X]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ]
    (π : Z → X) (hπ : MeasurePreserving π ρ μ) (B : SubSigma X) :
    (relIndepSquare ρ (SubSigma.comap π hπ.measurable B).ms (SubSigma.comap π hπ.measurable B).le).map (Prod.map π π) =
      relIndepSquare μ B.ms B.le := by
  let D := SubSigma.comap π hπ.measurable B
  haveI : IsProbabilityMeasure (relIndepSquare ρ D.ms D.le) := relIndepSquare_isProbabilityMeasure ρ D.ms D.le
  haveI : IsProbabilityMeasure (relIndepSquare μ B.ms B.le) := relIndepSquare_isProbabilityMeasure μ B.ms B.le
  haveI : IsProbabilityMeasure ((relIndepSquare ρ D.ms D.le).map (Prod.map π π)) :=
    isProb_map (hπ.measurable.prodMap hπ.measurable)
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (hπ.measurable.prodMap hπ.measurable) (hs.prod ht)]
  have hpre : Prod.map π π ⁻¹' (s ×ˢ t) = (π ⁻¹' s) ×ˢ (π ⁻¹' t) := rfl
  rw [hpre, c5a_relIndepSquare_eq_compProd ρ D, c5a_relIndepSquare_eq_compProd μ B,
    Measure.compProd_apply_prod (hπ.measurable hs) (hπ.measurable ht),
    Measure.compProd_apply_prod hs ht]
  let κD' : Kernel Z Z := Kernel.comap (@condExpKernel Z mZ _ ρ _ D.ms) id (measurable_id'' D.le)
  let κB' : Kernel X X := Kernel.comap (@condExpKernel X mX _ μ _ B.ms) id (measurable_id'' B.le)
  haveI : IsMarkovKernel κD' := inferInstance
  haveI : IsMarkovKernel κB' := inferInstance
  have hce_C : ρ[(t.indicator (fun _ => (1 : ℂ))) ∘ π | D.ms] =ᵐ[ρ] (μ[t.indicator (fun _ => (1 : ℂ)) | B.ms]) ∘ π :=
    c5a_condExp_comap π hπ B (t.indicator fun _ => (1 : ℂ)) ((integrable_const (1 : ℂ)).indicator ht)
  have hind_D : Integrable ((t.indicator (fun _ => (1 : ℂ))) ∘ π) ρ :=
    hπ.integrable_comp_of_integrable ((integrable_const (1 : ℂ)).indicator ht)
  have hind_B : Integrable (t.indicator (fun _ => (1 : ℂ))) μ := (integrable_const (1 : ℂ)).indicator ht
  have hk_ae : ∀ᵐ z ∂ρ, κD' z (π ⁻¹' t) = κB' (π z) t := by
    filter_upwards [hce_C, condExp_ae_eq_integral_condExpKernel (μ := ρ) D.le hind_D,
      hπ.quasiMeasurePreserving.ae (condExp_ae_eq_integral_condExpKernel (μ := μ) B.le hind_B)]
      with z h1 h2 h3
    haveI : IsProbabilityMeasure (κD' z) := inferInstance
    haveI : IsProbabilityMeasure (κB' (π z)) := inferInstance
    change (ρ[(t.indicator (fun _ => (1 : ℂ))) ∘ π | D.ms]) z = ∫ z', ((t.indicator (fun _ => (1 : ℂ))) ∘ π) z' ∂(κD' z) at h2
    change (μ[t.indicator (fun _ => (1 : ℂ)) | B.ms]) (π z) = ∫ x', t.indicator (fun _ => (1 : ℂ)) x' ∂(κB' (π z)) at h3
    have hcomp : (t.indicator (fun _ => (1 : ℂ))) ∘ π = (π ⁻¹' t).indicator (fun _ => (1 : ℂ)) := by
      funext z'; by_cases hz' : π z' ∈ t <;> simp [hz']
    have hL : ∫ z', ((t.indicator (fun _ => (1 : ℂ))) ∘ π) z' ∂(κD' z) = (((κD' z (π ⁻¹' t)).toReal : ℝ) : ℂ) := by
      rw [hcomp, integral_indicator (hπ.measurable ht), setIntegral_const, Complex.real_smul, mul_one]; rfl
    have hR : ∫ x', t.indicator (fun _ => (1 : ℂ)) x' ∂(κB' (π z)) = (((κB' (π z) t).toReal : ℝ) : ℂ) := by
      rw [integral_indicator ht, setIntegral_const, Complex.real_smul, mul_one]; rfl
    have hEqR : (κD' z (π ⁻¹' t)).toReal = (κB' (π z) t).toReal :=
      Complex.ofReal_injective (by rw [← hL, ← h2, h1, Function.comp_apply, h3, hR])
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEqR
  rw [← lintegral_indicator (hπ.measurable hs), ← lintegral_indicator hs]
  have h1 : ∫⁻ z, (π ⁻¹' s).indicator (fun z => κD' z (π ⁻¹' t)) z ∂ρ =
      ∫⁻ z, (π ⁻¹' s).indicator (fun z => κB' (π z) t) z ∂ρ :=
    lintegral_congr_ae (hk_ae.mono fun z hz => by by_cases h : z ∈ π ⁻¹' s <;> simp [h, hz])
  rw [h1]
  have hcomp : (π ⁻¹' s).indicator (fun z => κB' (π z) t) = (s.indicator (fun x => κB' x t)) ∘ π := by
    funext z; by_cases hz : π z ∈ s <;> simp [hz]
  rw [hcomp]
  have h2 := lintegral_map (μ := ρ) ((Kernel.measurable_coe κB' ht).indicator hs) hπ.measurable
  rw [hπ.map_eq] at h2
  exact h2.symm

private lemma c5a_transport_coord_props {X₁ X₂ : Type*} [m₁ : MeasurableSpace X₁] [StandardBorelSpace X₁]
    [m₂ : MeasurableSpace X₂] [StandardBorelSpace X₂]
    (e : X₁ ≃ᵐ X₂) (T₁ : X₁ ≃ᵐ X₁) (T₂ : X₂ ≃ᵐ X₂) (heq : ∀ x, e (T₁ x) = T₂ (e x))
    (μ₁ : Measure X₁) [IsProbabilityMeasure μ₁] (D₂ : SubSigma X₂) :
    let μ₂ : Measure X₂ := μ₁.map e
    haveI : IsProbabilityMeasure μ₂ := isProb_map e.measurable
    Ergodic T₂ μ₂ → IsDistalFactor μ₂ T₂ D₂ → IsRelativelyWeaklyMixing μ₂ T₂ D₂ →
      Ergodic T₁ μ₁ ∧
      IsDistalFactor μ₁ T₁ (SubSigma.comap e e.measurable D₂) ∧
      IsRelativelyWeaklyMixing μ₁ T₁ (SubSigma.comap e e.measurable D₂) := by
  intro μ₂ hErg hDist hRWM
  have hmp_e : MeasurePreserving e μ₁ μ₂ := ⟨e.measurable, rfl⟩
  have hmp_esymm : MeasurePreserving e.symm μ₂ μ₁ :=
    ⟨e.symm.measurable, by rw [Measure.map_map e.symm.measurable e.measurable]; simp⟩
  have hT₁_eq : (T₁ : X₁ → X₁) = e.symm ∘ T₂ ∘ e := funext fun x => by
    simp only [Function.comp_apply, ← heq x, e.symm_apply_apply]
  have hmp_T₁ : MeasurePreserving T₁ μ₁ μ₁ := by
    rw [show (T₁ : X₁ → X₁) = e.symm ∘ (T₂ ∘ e) from hT₁_eq]
    exact hmp_esymm.comp (hErg.toMeasurePreserving.comp hmp_e)
  have hErg₁ : Ergodic T₁ μ₁ := by
    refine Ergodic.of_preimage_eq hmp_T₁ fun s hs hsT => ?_
    have hs₂m : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs
    have hs₂T : T₂ ⁻¹' (e.symm ⁻¹' s) = e.symm ⁻¹' s := by
      ext y; simp only [Set.mem_preimage]
      have h1 : e.symm (T₂ y) = T₁ (e.symm y) := by
        have := heq (e.symm y); rw [e.apply_symm_apply] at this; exact e.symm_apply_eq.mpr this.symm
      rw [h1]; exact Set.ext_iff.mp hsT (e.symm y)
    rcases hErg.ae_empty_or_univ hs₂m.nullMeasurableSet hs₂T.eventuallyEq with h0 | h1
    · have hm0 : μ₁ s = 0 := by
        have h := ae_eq_empty.mp h0
        have heq_s : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
        rwa [Measure.map_apply e.measurable hs₂m, heq_s] at h
      exact (Filter.eventuallyEmptyOrUniv_iff').mpr (Or.inl (ae_eq_empty.mpr hm0))
    · have hm1 : μ₁ sᶜ = 0 := by
        have h := ae_eq_univ.mp h1
        have heq_s : e ⁻¹' (e.symm ⁻¹' s)ᶜ = sᶜ := by ext x; simp
        rwa [Measure.map_apply e.measurable hs₂m.compl, heq_s] at h
      exact (Filter.eventuallyEmptyOrUniv_iff').mpr (Or.inr (ae_eq_univ.mpr hm1))
  let D₁ := SubSigma.comap e e.measurable D₂
  have hDist₁ : IsDistalFactor μ₁ T₁ D₁ := by
    have hbot : SubSigma.comap e e.measurable (SubSigma.bot X₂) = SubSigma.bot X₁ :=
      c5a_subSigma_ext (by change MeasurableSpace.comap e ⊥ = ⊥; exact MeasurableSpace.comap_bot)
    have h := c5a_distal_pullback hmp_T₁ e hmp_e heq hDist
    rwa [hbot] at h
  have hRWM₁ : IsRelativelyWeaklyMixing μ₁ T₁ D₁ := by
    refine ⟨c5a_inv_comap e e.measurable heq hRWM.1, ?_⟩
    intro H hH2 hHinv
    have hmap_sq := c5a_relIndepSquare_map_comap e hmp_e D₂
    have hmp_ee : MeasurePreserving (e.prodCongr e) (relIndepSquare μ₁ D₁.ms D₁.le) (relIndepSquare μ₂ D₂.ms D₂.le) :=
      ⟨(e.prodCongr e).measurable, hmap_sq⟩
    have hmp_ees : MeasurePreserving (e.symm.prodCongr e.symm) (relIndepSquare μ₂ D₂.ms D₂.le) (relIndepSquare μ₁ D₁.ms D₁.le) :=
      ⟨(e.symm.prodCongr e.symm).measurable, by
        rw [← hmap_sq, Measure.map_map (e.symm.prodCongr e.symm).measurable (e.measurable.prodMap e.measurable)]
        have hid : ((e.symm.prodCongr e.symm : X₂ × X₂ → X₁ × X₁) ∘ Prod.map e e) = id :=
          funext fun p => Prod.ext (e.symm_apply_apply p.1) (e.symm_apply_apply p.2)
        rw [hid, Measure.map_id]⟩
    let H₂ : X₂ × X₂ → ℂ := H ∘ (e.symm.prodCongr e.symm)
    have hH₂2 : MemLp H₂ 2 (relIndepSquare μ₂ D₂.ms D₂.le) := hH2.comp_measurePreserving hmp_ees
    have hH₂inv : (fun p => H₂ (T₂ p.1, T₂ p.2)) =ᵐ[relIndepSquare μ₂ D₂.ms D₂.le] H₂ := by
      have h1 := hmp_ees.quasiMeasurePreserving.ae_eq_comp hHinv
      refine h1.mono fun p hp => ?_
      have he1 : e.symm (T₂ p.1) = T₁ (e.symm p.1) := by
        have := heq (e.symm p.1); rw [e.apply_symm_apply] at this; exact e.symm_apply_eq.mpr this.symm
      have he2 : e.symm (T₂ p.2) = T₁ (e.symm p.2) := by
        have := heq (e.symm p.2); rw [e.apply_symm_apply] at this; exact e.symm_apply_eq.mpr this.symm
      change H (e.symm (T₂ p.1), e.symm (T₂ p.2)) = H (e.symm p.1, e.symm p.2)
      rw [he1, he2]; exact hp
    obtain ⟨g₂, hg₂m, hg₂ae⟩ := hRWM.2 H₂ hH₂2 hH₂inv
    refine ⟨g₂ ∘ e, hg₂m.comp (comap_measurable e), ?_⟩
    filter_upwards [hmp_ee.quasiMeasurePreserving.ae_eq_comp hg₂ae] with p hp
    simp only [Function.comp_apply, H₂] at hp ⊢
    change H (e.symm (e p.1), e.symm (e p.2)) = g₂ (e p.1) at hp
    simpa only [e.symm_apply_apply] using hp
  exact ⟨hErg₁, hDist₁, hRWM₁⟩

/-- Extension of the new-coordinate conditional product law from dense continuous tuples to all
bounded `D_all`-measurable multipliers and bounded measurable factors. -/
private lemma c5a_closure_c_new_ext
    (W Y : Type) [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (K : ℕ) (ρ : Measure (W × (Fin K → Y))) [IsProbabilityMeasure ρ]
    (DW₀ : SubSigma W) (D_glob : SubSigma Y)
    (hdense : ∀ (k₀ : ℕ) (ks : Fin K → ℕ),
      let F := TopologicalSpace.denseSeq C(W, ℂ) k₀
      let h := fun j => TopologicalSpace.denseSeq C(Y, ℂ) (ks j)
      ∫ p, F p.1 * ∏ j : Fin K, h j (p.2 j) ∂ρ =
      ∫ p, F p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ) :
    let D_all : SubSigma (W × (Fin K → Y)) :=
      (SubSigma.comap Prod.fst measurable_fst DW₀).sup
        (SubSigma.iSup fun j : Fin K => SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob)
    ∀ (ψ : W × (Fin K → Y) → ℂ), Measurable[D_all.ms] ψ → MemLp ψ ⊤ ρ →
    ∀ (f₀ : W → ℂ), Measurable f₀ → MemLp f₀ ⊤ (ρ.map Prod.fst) →
    ∀ (φ : Fin K → Y → ℂ), (∀ j, Measurable (φ j) ∧ MemLp (φ j) ⊤ (ρ.map (fun q => q.2 j))) →
      ∫ p, ψ p * (f₀ p.1 * ∏ j : Fin K, φ j (p.2 j)) ∂ρ =
      ∫ p, ψ p * (f₀ p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)) ∂ρ := by
  intro D_all
  have hmp_fst : MeasurePreserving Prod.fst ρ (ρ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have hmp_j : ∀ j : Fin K, MeasurePreserving (fun q : W × (Fin K → Y) => q.2 j) ρ (ρ.map (fun q => q.2 j)) :=
    fun j => ⟨(measurable_pi_apply j).comp measurable_snd, rfl⟩
  haveI hprob_fst : IsProbabilityMeasure (ρ.map Prod.fst) := isProb_map measurable_fst
  have hprob_j : ∀ j : Fin K, IsProbabilityMeasure (ρ.map (fun q => q.2 j)) :=
    fun j => isProb_map ((measurable_pi_apply j).comp measurable_snd)
  -- Helper: integral difference when changing one `F` or one `h j`
  have hcont_all : ∀ (F : C(W, ℂ)) (h : Fin K → C(Y, ℂ)),
      ∫ p, F p.1 * ∏ j : Fin K, h j (p.2 j) ∂ρ =
      ∫ p, F p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ := by
    intro F h
    refine eq_of_forall_dist_le fun ε hε => ?_
    let M : ℝ := max 1 (‖F‖ + 1 + ∑ j : Fin K, (‖h j‖ + 1))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMF : ‖F‖ + 1 ≤ M := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)).trans (le_max_right _ _)
    have hMh : ∀ j : Fin K, ‖h j‖ + 1 ≤ M := fun j =>
      ((Finset.single_le_sum (f := fun i : Fin K => ‖h i‖ + 1) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (by positivity))).trans (le_max_right _ _)
    let δ : ℝ := min 1 (ε / (4 * M ^ (K + 1) * ((K : ℝ) + 1)))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := Metric.mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq C(W, ℂ) F) δ hδ
    have hex_j : ∀ j : Fin K, ∃ k : ℕ, dist (h j) (TopologicalSpace.denseSeq C(Y, ℂ) k) < δ := fun j => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq C(Y, ℂ) (h j)) δ hδ
      exact ⟨k, hk⟩
    choose ks hks using hex_j
    let F' := TopologicalSpace.denseSeq C(W, ℂ) k₀
    let h' := fun j => TopologicalSpace.denseSeq C(Y, ℂ) (ks j)
    have hF'M : ∀ w, ‖F' w‖ ≤ M := fun w => by
      have hd : dist (F w) (F' w) ≤ δ := (ContinuousMap.dist_apply_le_dist w).trans hk₀.le
      rw [dist_eq_norm, norm_sub_rev] at hd
      calc ‖F' w‖ ≤ ‖F' w - F w‖ + ‖F w‖ := by have := norm_add_le (F' w - F w) (F w); simpa using this
        _ ≤ δ + ‖F‖ := add_le_add hd (F.norm_coe_le_norm w)
        _ ≤ 1 + ‖F‖ := add_le_add (min_le_left _ _) le_rfl
        _ ≤ M := by linarith
    have hh'M : ∀ j z, ‖h' j z‖ ≤ M := fun j z => by
      have hd : dist (h j z) (h' j z) ≤ δ := (ContinuousMap.dist_apply_le_dist z).trans (hks j).le
      rw [dist_eq_norm, norm_sub_rev] at hd
      calc ‖h' j z‖ ≤ ‖h' j z - h j z‖ + ‖h j z‖ := by have := norm_add_le (h' j z - h j z) (h j z); simpa using this
        _ ≤ δ + ‖h j‖ := add_le_add hd ((h j).norm_coe_le_norm z)
        _ ≤ 1 + ‖h j‖ := add_le_add (min_le_left _ _) le_rfl
        _ ≤ M := by linarith [hMh j]
    have hce_hM : ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ ≤ M := fun j => by
      haveI := hprob_j j
      exact (hmp_j j).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ D_glob (h j) M (by linarith)
        (h j).continuous.measurable (fun z => ((h j).norm_coe_le_norm z).trans (by linarith [hMh j])))
    have hce_h'M : ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ ≤ M := fun j => by
      haveI := hprob_j j
      exact (hmp_j j).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ D_glob (h' j) M (by linarith)
        (h' j).continuous.measurable (hh'M j))
    have hce_diff : ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
        ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ ≤ δ := fun j => by
      haveI := hprob_j j
      have hsub : (ρ.map (fun q => q.2 j))[(h j : Y → ℂ) - (h' j : Y → ℂ) | D_glob.ms] =ᵐ[ρ.map (fun q => q.2 j)]
          (ρ.map (fun q => q.2 j))[h j | D_glob.ms] - (ρ.map (fun q => q.2 j))[h' j | D_glob.ms] :=
        condExp_sub ((h j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((h' j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) D_glob.ms
      have hbd := c5a_norm_condExp_le (ρ.map (fun q => q.2 j)) D_glob ((h j : Y → ℂ) - h' j) δ hδ.le
        ((h j).continuous.measurable.sub (h' j).continuous.measurable) (fun z => by
          rw [Pi.sub_apply, ← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist z).trans (hks j).le)
      refine (hmp_j j).quasiMeasurePreserving.ae (p := fun z =>
        ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) z - ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) z‖ ≤ δ) ?_
      filter_upwards [hsub, hbd] with z hz1 hz2
      change ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms] - (ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) z‖ ≤ δ
      rw [← hz1]; exact hz2
    have hLHS_diff : ‖∫ p, F p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, F' p.1 * ∏ j, h' j (p.2 j) ∂ρ‖ ≤ ε / 2 := by
      have hint1 : Integrable (fun p : W × (Fin K → Y) => F p.1 * ∏ j, h j (p.2 j)) ρ :=
        (integrable_const (M ^ (K + 1))).mono'
          ((F.continuous.measurable.comp measurable_fst).mul
            (Finset.measurable_fun_prod _ fun j _ => (h j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [norm_mul, norm_prod, pow_succ']
            exact mul_le_mul ((F.norm_coe_le_norm p.1).trans (by linarith))
              ((c5a_prod_le_prod Finset.univ _ (fun _ => M) (fun _ _ => norm_nonneg _) (fun j _ => ((h j).norm_coe_le_norm _).trans (by linarith [hMh j]))).trans_eq (by simp))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith))
      have hint2 : Integrable (fun p : W × (Fin K → Y) => F' p.1 * ∏ j, h' j (p.2 j)) ρ :=
        (integrable_const (M ^ (K + 1))).mono'
          ((F'.continuous.measurable.comp measurable_fst).mul
            (Finset.measurable_fun_prod _ fun j _ => (h' j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [norm_mul, norm_prod, pow_succ']
            exact mul_le_mul (hF'M p.1)
              ((c5a_prod_le_prod Finset.univ _ (fun _ => M) (fun _ _ => norm_nonneg _) (fun j _ => hh'M j _)).trans_eq (by simp))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith))
      rw [← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ p : W × (Fin K → Y), ‖F p.1 * ∏ j, h j (p.2 j) - F' p.1 * ∏ j, h' j (p.2 j)‖ ≤
          M ^ (K + 1) * ((K : ℝ) + 1) * δ := fun p => by
        have hsp : F p.1 * ∏ j, h j (p.2 j) - F' p.1 * ∏ j, h' j (p.2 j) =
            (F p.1 - F' p.1) * ∏ j, h j (p.2 j) + F' p.1 * (∏ j, h j (p.2 j) - ∏ j, h' j (p.2 j)) := by ring
        rw [hsp]
        have h1 : ‖F p.1 - F' p.1‖ ≤ δ := by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist p.1).trans hk₀.le
        have h2 : ‖∏ j : Fin K, h j (p.2 j)‖ ≤ M ^ K := by
          rw [norm_prod]
          exact (c5a_prod_le_prod Finset.univ _ (fun _ => M) (fun _ _ => norm_nonneg _) (fun j _ => ((h j).norm_coe_le_norm _).trans (by linarith [hMh j]))).trans_eq (by simp)
        have h3 := c5a_norm_prod_sub_prod_le_M Finset.univ (fun j => h j (p.2 j)) (fun j => h' j (p.2 j)) M hM1
          (fun j _ => ((h j).norm_coe_le_norm _).trans (by linarith [hMh j])) (fun j _ => hh'M j _)
        have h4 : ∑ j : Fin K, ‖h j (p.2 j) - h' j (p.2 j)‖ ≤ (K : ℝ) * δ := by
          calc ∑ j : Fin K, ‖h j (p.2 j) - h' j (p.2 j)‖ ≤ ∑ _j : Fin K, δ :=
                Finset.sum_le_sum fun j _ => by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans (hks j).le
            _ = (K : ℝ) * δ := by simp
        calc ‖(F p.1 - F' p.1) * ∏ j, h j (p.2 j) + F' p.1 * (∏ j, h j (p.2 j) - ∏ j, h' j (p.2 j))‖
            ≤ ‖F p.1 - F' p.1‖ * ‖∏ j, h j (p.2 j)‖ + ‖F' p.1‖ * ‖∏ j, h j (p.2 j) - ∏ j, h' j (p.2 j)‖ := by
              rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
          _ ≤ δ * M ^ (K + 1) + M * (M ^ K * ((K : ℝ) * δ)) := by
              have hMK : M ^ K ≤ M ^ (K + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ M by linarith) K]
              exact add_le_add (mul_le_mul h1 (h2.trans hMK) (norm_nonneg _) hδ.le)
                (mul_le_mul (hF'M p.1) ((h3.trans (by simp [Finset.card_univ])).trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (norm_nonneg _) (by linarith))
          _ = M ^ (K + 1) * ((K : ℝ) + 1) * δ := by rw [pow_succ]; ring
      calc ∫ p, ‖F p.1 * ∏ j, h j (p.2 j) - F' p.1 * ∏ j, h' j (p.2 j)‖ ∂ρ
          ≤ ∫ _p, M ^ (K + 1) * ((K : ℝ) + 1) * δ ∂ρ := integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = M ^ (K + 1) * ((K : ℝ) + 1) * δ := by simp
        _ ≤ M ^ (K + 1) * ((K : ℝ) + 1) * (ε / (4 * M ^ (K + 1) * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 4 := by field_simp [show (M : ℝ) ≠ 0 by positivity, show ((K : ℝ) + 1) ≠ 0 by positivity]
        _ ≤ ε / 2 := by linarith
    have hRHS_diff : ‖∫ p, F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ -
        ∫ p, F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j) ∂ρ‖ ≤ ε / 2 := by
      have hint1 : Integrable (fun p : W × (Fin K → Y) => F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)) ρ :=
        (integrable_const (M ^ (K + 1))).mono'
          ((F.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
            (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
              ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
          ((ae_all_iff.2 hce_hM).mono fun p hp => by
            rw [norm_mul, norm_prod, pow_succ']
            exact mul_le_mul ((F.norm_coe_le_norm p.1).trans (by linarith))
              ((c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j)).trans_eq (by simp))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith))
      have hint2 : Integrable (fun p : W × (Fin K → Y) => F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)) ρ :=
        (integrable_const (M ^ (K + 1))).mono'
          ((F'.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
            (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
              ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
          ((ae_all_iff.2 hce_h'M).mono fun p hp => by
            rw [norm_mul, norm_prod, pow_succ']
            exact mul_le_mul (hF'M p.1)
              ((c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j)).trans_eq (by simp))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith))
      rw [← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ᵐ p ∂ρ, ‖F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
          F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ ≤ M ^ (K + 1) * ((K : ℝ) + 1) * δ := by
        filter_upwards [ae_all_iff.2 hce_hM, ae_all_iff.2 hce_h'M, ae_all_iff.2 hce_diff] with p hM1' hM2' hcd
        have hsp : F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
            F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j) =
            (F p.1 - F' p.1) * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) +
            F' p.1 * (∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
              ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)) := by ring
        rw [hsp]
        have h1 : ‖F p.1 - F' p.1‖ ≤ δ := by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist p.1).trans hk₀.le
        have h2 : ‖∏ j : Fin K, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ ≤ M ^ K := by
          rw [norm_prod]
          exact (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hM1' j)).trans_eq (by simp)
        have h3 := c5a_norm_prod_sub_prod_le_M Finset.univ
          (fun j => ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j))
          (fun j => ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)) M hM1 (fun j _ => hM1' j) (fun j _ => hM2' j)
        have h4 : ∑ j : Fin K, ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
            ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ ≤ (K : ℝ) * δ := by
          calc _ ≤ ∑ _j : Fin K, δ := Finset.sum_le_sum fun j _ => hcd j
            _ = (K : ℝ) * δ := by simp
        calc ‖(F p.1 - F' p.1) * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) +
              F' p.1 * (∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
                ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j))‖
            ≤ ‖F p.1 - F' p.1‖ * ‖∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ +
              ‖F' p.1‖ * ‖∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
                ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ := by
              rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
          _ ≤ δ * M ^ (K + 1) + M * (M ^ K * ((K : ℝ) * δ)) := by
              have hMK : M ^ K ≤ M ^ (K + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ M by linarith) K]
              exact add_le_add (mul_le_mul h1 (h2.trans hMK) (norm_nonneg _) hδ.le)
                (mul_le_mul (hF'M p.1) ((h3.trans (by simp [Finset.card_univ])).trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (norm_nonneg _) (by linarith))
          _ = M ^ (K + 1) * ((K : ℝ) + 1) * δ := by rw [pow_succ]; ring
      calc ∫ p, ‖F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
            F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j)‖ ∂ρ
          ≤ ∫ _p, M ^ (K + 1) * ((K : ℝ) + 1) * δ ∂ρ := integral_mono_ae (hint1.sub hint2).norm (integrable_const _) hpt
        _ = M ^ (K + 1) * ((K : ℝ) + 1) * δ := by simp
        _ ≤ ε / 2 := by
            have h1 : M ^ (K + 1) * ((K : ℝ) + 1) * δ ≤ M ^ (K + 1) * ((K : ℝ) + 1) * (ε / (4 * M ^ (K + 1) * ((K : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            have h2 : M ^ (K + 1) * ((K : ℝ) + 1) * (ε / (4 * M ^ (K + 1) * ((K : ℝ) + 1))) = ε / 4 := by
              field_simp [show (M : ℝ) ≠ 0 by positivity, show ((K : ℝ) + 1) ≠ 0 by positivity]
            linarith
    have hmid := hdense k₀ ks
    rw [dist_eq_norm]
    have htri : ∫ p, F p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ =
        (∫ p, F p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, F' p.1 * ∏ j, h' j (p.2 j) ∂ρ) -
        (∫ p, F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ -
          ∫ p, F' p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h' j | D_glob.ms]) (p.2 j) ∂ρ) := by rw [hmid]; ring
    rw [htri]; exact (norm_sub_le _ _).trans (by linarith)
  -- Step 2a: replace `F` by any bounded measurable `f₀ : W → ℂ`
  have hmeas_F : ∀ (f₀ : W → ℂ) (Mf : ℝ), 0 ≤ Mf → Measurable f₀ → (∀ w, ‖f₀ w‖ ≤ Mf) →
      ∀ (h : Fin K → C(Y, ℂ)),
      ∫ p, f₀ p.1 * ∏ j : Fin K, h j (p.2 j) ∂ρ =
      ∫ p, f₀ p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ := by
    intro f₀ Mf hMf hf₀m hf₀b h
    refine eq_of_forall_dist_le fun ε hε => ?_
    let C : ℝ := ∏ j : Fin K, max 1 ‖h j‖
    have hCpos : 0 < C := Finset.prod_pos fun _ _ => by positivity
    obtain ⟨F, hFb, hFL1⟩ := c5a_cont_dense_L1 (ρ.map Prod.fst) f₀ Mf hMf hf₀m hf₀b (ε / (2 * C)) (by positivity)
    have hdiff_F : ∫ p, ‖f₀ p.1 - F p.1‖ ∂ρ < ε / (2 * C) := by
      have hint_w : Integrable (fun w => ‖f₀ w - F w‖) (ρ.map Prod.fst) :=
        (integrable_const (2 * Mf)).mono' (hf₀m.sub F.continuous.measurable).norm.aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hf₀b w, hFb w]))
      rw [integral_map measurable_fst.aemeasurable hint_w.aestronglyMeasurable] at hFL1
      exact hFL1
    have hprod_b : ∀ p : W × (Fin K → Y), ‖∏ j : Fin K, h j (p.2 j)‖ ≤ C := fun p => by
      rw [norm_prod]
      exact c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => ((h j).norm_coe_le_norm _).trans (le_max_right _ _))
    have hce_b : ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ ≤ max 1 ‖h j‖ := fun j => by
      haveI := hprob_j j
      exact (hmp_j j).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ D_glob (h j) (max 1 ‖h j‖) (by positivity)
        (h j).continuous.measurable (fun z => ((h j).norm_coe_le_norm z).trans (le_max_right _ _)))
    have hint_diff : Integrable (fun p : W × (Fin K → Y) => ‖f₀ p.1 - F p.1‖) ρ :=
      (integrable_const (2 * Mf)).mono' ((hf₀m.sub F.continuous.measurable).comp measurable_fst).norm.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hf₀b p.1, hFb p.1]))
    have h1 : ‖∫ p, f₀ p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, F p.1 * ∏ j, h j (p.2 j) ∂ρ‖ ≤ ε / 2 := by
      have hi1 : Integrable (fun p : W × (Fin K → Y) => f₀ p.1 * ∏ j, h j (p.2 j)) ρ :=
        (integrable_const (Mf * C)).mono'
          ((hf₀m.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ => (h j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [norm_mul]; exact mul_le_mul (hf₀b p.1) (hprod_b p) (norm_nonneg _) hMf)
      have hi2 : Integrable (fun p : W × (Fin K → Y) => F p.1 * ∏ j, h j (p.2 j)) ρ :=
        (integrable_const (Mf * C)).mono'
          ((F.continuous.measurable.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ => (h j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [norm_mul]; exact mul_le_mul (hFb p.1) (hprod_b p) (norm_nonneg _) hMf)
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ p, ‖f₀ p.1 * ∏ j, h j (p.2 j) - F p.1 * ∏ j, h j (p.2 j)‖ ∂ρ
          ≤ ∫ p, C * ‖f₀ p.1 - F p.1‖ ∂ρ := integral_mono (hi1.sub hi2).norm (hint_diff.const_mul C) fun p => by
            rw [← sub_mul, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hprod_b p) (norm_nonneg _)
        _ = C * ∫ p, ‖f₀ p.1 - F p.1‖ ∂ρ := integral_const_mul _ _
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hdiff_F.le hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
    have h2 : ‖∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ -
        ∫ p, F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ‖ ≤ ε / 2 := by
      have hce_prod_b : ∀ᵐ p ∂ρ, ‖∏ j : Fin K, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ ≤ C :=
        (ae_all_iff.2 hce_b).mono fun p hp => by
          rw [norm_prod]; exact c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j)
      have hi1 : Integrable (fun p : W × (Fin K → Y) => f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)) ρ :=
        (integrable_const (Mf * C)).mono'
          ((hf₀m.comp measurable_fst).aestronglyMeasurable.mul
            (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
              ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
          (hce_prod_b.mono fun p hp => by rw [norm_mul]; exact mul_le_mul (hf₀b p.1) hp (norm_nonneg _) hMf)
      have hi2 : Integrable (fun p : W × (Fin K → Y) => F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)) ρ :=
        (integrable_const (Mf * C)).mono'
          ((F.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
            (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
              ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
          (hce_prod_b.mono fun p hp => by rw [norm_mul]; exact mul_le_mul (hFb p.1) hp (norm_nonneg _) hMf)
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ p, ‖f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) -
            F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j)‖ ∂ρ
          ≤ ∫ p, C * ‖f₀ p.1 - F p.1‖ ∂ρ := integral_mono_ae (hi1.sub hi2).norm (hint_diff.const_mul C)
            (hce_prod_b.mono fun p hp => by dsimp only; rw [← sub_mul, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        _ = C * ∫ p, ‖f₀ p.1 - F p.1‖ ∂ρ := integral_const_mul _ _
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hdiff_F.le hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
    rw [dist_eq_norm]
    have hmid := hcont_all F h
    have htri : ∫ p, f₀ p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ =
        (∫ p, f₀ p.1 * ∏ j, h j (p.2 j) ∂ρ - ∫ p, F p.1 * ∏ j, h j (p.2 j) ∂ρ) -
        (∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ -
          ∫ p, F p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[h j | D_glob.ms]) (p.2 j) ∂ρ) := by rw [hmid]; ring
    rw [htri]; exact (norm_sub_le _ _).trans (by linarith)
  -- Step 2b: replace each `φ j` from continuous to bounded measurable one coordinate at a time
  have hmeas_all : ∀ (f₀ : W → ℂ) (Mf : ℝ), 0 ≤ Mf → Measurable f₀ → (∀ w, ‖f₀ w‖ ≤ Mf) →
      ∀ (s : Finset (Fin K)) (φ : Fin K → Y → ℂ) (Mφ : Fin K → ℝ),
      (∀ j, 0 ≤ Mφ j ∧ Measurable (φ j) ∧ ∀ z, ‖φ j z‖ ≤ Mφ j) →
      (∀ j, j ∉ s → Continuous (φ j)) →
      ∫ p, f₀ p.1 * ∏ j : Fin K, φ j (p.2 j) ∂ρ =
      ∫ p, f₀ p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) ∂ρ := by
    intro f₀ Mf hMf hf₀m hf₀b s
    induction s using Finset.induction_on with
    | empty =>
      intro φ _ _ hcont
      exact hmeas_F f₀ Mf hMf hf₀m hf₀b (fun j => ⟨φ j, hcont j (Finset.notMem_empty j)⟩)
    | @insert j₀ s hj₀ ih =>
      intro φ Mφ hφ hcont
      haveI := hprob_j j₀
      refine eq_of_forall_dist_le fun ε hε => ?_
      let C : ℝ := max 1 Mf * ∏ j ∈ Finset.univ.erase j₀, max 1 (Mφ j)
      have hCpos : 0 < C := mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
      obtain ⟨g, hgb, hgL1⟩ := c5a_cont_dense_L1 (ρ.map (fun q => q.2 j₀)) (φ j₀) (Mφ j₀) (hφ j₀).1 (hφ j₀).2.1
        (hφ j₀).2.2 (ε / (2 * C)) (by positivity)
      let φ' : Fin K → Y → ℂ := Function.update φ j₀ g
      have hmid : ∫ p, f₀ p.1 * ∏ j, φ' j (p.2 j) ∂ρ =
          ∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j) ∂ρ :=
        ih φ' Mφ (fun j => by
          by_cases hjj : j = j₀
          · subst hjj; simp only [φ', Function.update_self]; exact ⟨(hφ j).1, g.continuous.measurable, hgb⟩
          · simp only [φ', Function.update_of_ne hjj]; exact hφ j)
          (fun j hj => by
            by_cases hjj : j = j₀
            · subst hjj; simp only [φ', Function.update_self]; exact g.continuous
            · simp only [φ', Function.update_of_ne hjj]; exact hcont j (by simp [hjj, hj]))
      have hce_b : ∀ (ψ_f : Fin K → Y → ℂ), (∀ j, Measurable (ψ_f j) ∧ ∀ z, ‖ψ_f j z‖ ≤ Mφ j) →
          ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[ψ_f j | D_glob.ms]) (p.2 j)‖ ≤ Mφ j := fun ψ_f hψ j => by
        haveI := hprob_j j
        exact (hmp_j j).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ D_glob (ψ_f j) (Mφ j) (hφ j).1 (hψ j).1 (hψ j).2)
      have hφ'_prop : ∀ j, Measurable (φ' j) ∧ ∀ z, ‖φ' j z‖ ≤ Mφ j := fun j => by
        by_cases hjj : j = j₀
        · subst hjj; simp only [φ', Function.update_self]; exact ⟨g.continuous.measurable, hgb⟩
        · simp only [φ', Function.update_of_ne hjj]; exact (hφ j).2
      have hdiff_j₀_int : Integrable (fun z => ‖φ j₀ z - g z‖) (ρ.map (fun q => q.2 j₀)) :=
        (integrable_const (2 * Mφ j₀)).mono' ((hφ j₀).2.1.sub g.continuous.measurable).norm.aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [(hφ j₀).2.2 z, hgb z]))
      have hdiff_p_int : Integrable (fun p : W × (Fin K → Y) => ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖) ρ :=
        (hmp_j j₀).integrable_comp_of_integrable hdiff_j₀_int
      have hL1_p : ∫ p, ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ ∂ρ < ε / (2 * C) := by
        rw [integral_map (hmp_j j₀).measurable.aemeasurable hdiff_j₀_int.aestronglyMeasurable] at hgL1
        exact hgL1
      have h1 : ‖∫ p, f₀ p.1 * ∏ j, φ j (p.2 j) ∂ρ - ∫ p, f₀ p.1 * ∏ j, φ' j (p.2 j) ∂ρ‖ ≤ ε / 2 := by
        have hi : ∀ (ψ_f : Fin K → Y → ℂ), (∀ j, Measurable (ψ_f j) ∧ ∀ z, ‖ψ_f j z‖ ≤ Mφ j) →
            Integrable (fun p : W × (Fin K → Y) => f₀ p.1 * ∏ j, ψ_f j (p.2 j)) ρ := fun ψ_f hψ =>
          (integrable_const (Mf * ∏ j, Mφ j)).mono'
            ((hf₀m.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ => (hψ j).1.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [norm_mul, norm_prod]; exact mul_le_mul (hf₀b p.1) (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => (hψ j).2 _))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf)
        rw [← integral_sub (hi φ fun j => (hφ j).2) (hi φ' hφ'_prop)]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ p : W × (Fin K → Y), ‖f₀ p.1 * ∏ j, φ j (p.2 j) - f₀ p.1 * ∏ j, φ' j (p.2 j)‖ ≤
            C * ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ := fun p => by
          have hpr : ∏ j : Fin K, φ j (p.2 j) - ∏ j : Fin K, φ' j (p.2 j) =
              (φ j₀ (p.2 j₀) - g (p.2 j₀)) * ∏ j ∈ Finset.univ.erase j₀, φ j (p.2 j) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j => φ j (p.2 j)) (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase Finset.univ (fun j => φ' j (p.2 j)) (Finset.mem_univ j₀)]
            have hrest : ∏ j ∈ Finset.univ.erase j₀, φ' j (p.2 j) = ∏ j ∈ Finset.univ.erase j₀, φ j (p.2 j) :=
              Finset.prod_congr rfl fun j hj => by simp [φ', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hrest, show φ' j₀ (p.2 j₀) = g (p.2 j₀) by simp [φ']]; ring
          rw [← mul_sub, hpr, norm_mul, norm_mul, norm_prod]
          have hb1 : ‖f₀ p.1‖ ≤ max 1 Mf := (hf₀b p.1).trans (le_max_right _ _)
          have hb2 : ∏ j ∈ Finset.univ.erase j₀, ‖φ j (p.2 j)‖ ≤ ∏ j ∈ Finset.univ.erase j₀, max 1 (Mφ j) :=
            c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => ((hφ j).2.2 _).trans (le_max_right _ _))
          calc ‖f₀ p.1‖ * (‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ * ∏ j ∈ Finset.univ.erase j₀, ‖φ j (p.2 j)‖)
              = (‖f₀ p.1‖ * ∏ j ∈ Finset.univ.erase j₀, ‖φ j (p.2 j)‖) * ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ := by ring
            _ ≤ C * ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
        calc ∫ p, ‖f₀ p.1 * ∏ j, φ j (p.2 j) - f₀ p.1 * ∏ j, φ' j (p.2 j)‖ ∂ρ
            ≤ ∫ p, C * ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ ∂ρ := integral_mono ((hi φ fun j => (hφ j).2).sub (hi φ' hφ'_prop)).norm (hdiff_p_int.const_mul C) hpt
          _ = C * ∫ p, ‖φ j₀ (p.2 j₀) - g (p.2 j₀)‖ ∂ρ := integral_const_mul _ _
          _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hL1_p.le hCpos.le
          _ = ε / 2 := by field_simp [hCpos.ne']
      have h2 : ‖∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) ∂ρ -
          ∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j) ∂ρ‖ ≤ ε / 2 := by
        have hi : ∀ (ψ_f : Fin K → Y → ℂ), (∀ j, Measurable (ψ_f j) ∧ ∀ z, ‖ψ_f j z‖ ≤ Mφ j) →
            Integrable (fun p : W × (Fin K → Y) => f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[ψ_f j | D_glob.ms]) (p.2 j)) ρ := fun ψ_f hψ =>
          (integrable_const (Mf * ∏ j, Mφ j)).mono'
            ((hf₀m.comp measurable_fst).aestronglyMeasurable.mul
              (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
                ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
            ((ae_all_iff.2 (hce_b ψ_f hψ)).mono fun p hp => by
              rw [norm_mul, norm_prod]; exact mul_le_mul (hf₀b p.1) (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf)
        rw [← integral_sub (hi φ fun j => (hφ j).2) (hi φ' hφ'_prop)]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hce_sub : (ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms] =ᵐ[ρ.map (fun q => q.2 j₀)]
            (ρ.map (fun q => q.2 j₀))[φ j₀ | D_glob.ms] - (ρ.map (fun q => q.2 j₀))[g | D_glob.ms] := condExp_sub
          ((memLp_top_of_bound (hφ j₀).2.1.aestronglyMeasurable (Mφ j₀) (Eventually.of_forall (hφ j₀).2.2)).integrable le_top)
          ((memLp_top_of_bound g.continuous.aestronglyMeasurable (Mφ j₀) (Eventually.of_forall hgb)).integrable le_top)
          D_glob.ms
        have hce_diff_int : Integrable (fun z => ‖((ρ.map (fun q => q.2 j₀))[(φ j₀) - (g : Y → ℂ) | D_glob.ms]) z‖)
            (ρ.map (fun q => q.2 j₀)) := integrable_condExp.norm
        have hce_diff_p_int : Integrable (fun p : W × (Fin K → Y) =>
            ‖((ρ.map (fun q => q.2 j₀))[(φ j₀) - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖) ρ :=
          (hmp_j j₀).integrable_comp_of_integrable hce_diff_int
        have hpt : ∀ᵐ p ∂ρ, ‖f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) -
            f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j)‖ ≤
            C * ‖((ρ.map (fun q => q.2 j₀))[(φ j₀) - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ := by
          filter_upwards [ae_all_iff.2 (hce_b φ fun j => (hφ j).2),
            (hmp_j j₀).quasiMeasurePreserving.ae hce_sub] with p hpb hsub
          have hpr : ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) -
              ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j) =
              (((ρ.map (fun q => q.2 j₀))[φ j₀ | D_glob.ms]) (p.2 j₀) -
                ((ρ.map (fun q => q.2 j₀))[g | D_glob.ms]) (p.2 j₀)) *
                ∏ j ∈ Finset.univ.erase j₀, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j => ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)) (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase Finset.univ (fun j => ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j)) (Finset.mem_univ j₀)]
            have hrest : ∏ j ∈ Finset.univ.erase j₀, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j) =
                ∏ j ∈ Finset.univ.erase j₀, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) :=
              Finset.prod_congr rfl fun j hj => by simp [φ', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hj0' : ((ρ.map (fun q => q.2 j₀))[φ' j₀ | D_glob.ms]) (p.2 j₀) =
                ((ρ.map (fun q => q.2 j₀))[g | D_glob.ms]) (p.2 j₀) := by simp [φ']
            rw [hrest, hj0']; ring
          rw [← mul_sub, hpr, ← Pi.sub_apply, ← hsub, norm_mul, norm_mul, norm_prod]
          have hb1 : ‖f₀ p.1‖ ≤ max 1 Mf := (hf₀b p.1).trans (le_max_right _ _)
          have hb2 : ∏ j ∈ Finset.univ.erase j₀, ‖((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)‖ ≤
              ∏ j ∈ Finset.univ.erase j₀, max 1 (Mφ j) :=
            c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => (hpb j).trans (le_max_right _ _))
          calc ‖f₀ p.1‖ * (‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ *
                ∏ j ∈ Finset.univ.erase j₀, ‖((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)‖)
              = (‖f₀ p.1‖ * ∏ j ∈ Finset.univ.erase j₀, ‖((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)‖) *
                ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ := by ring
            _ ≤ C * ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
        have hcontr : ∫ z, ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) z‖ ∂(ρ.map (fun q => q.2 j₀)) ≤
            ∫ z, ‖φ j₀ z - g z‖ ∂(ρ.map (fun q => q.2 j₀)) :=
          c5a_integral_norm_condExp_le (ρ.map (fun q => q.2 j₀)) D_glob (φ j₀ - (g : Y → ℂ))
            (((memLp_top_of_bound (hφ j₀).2.1.aestronglyMeasurable (Mφ j₀) (Eventually.of_forall (hφ j₀).2.2)).sub
              (memLp_top_of_bound g.continuous.aestronglyMeasurable (Mφ j₀) (Eventually.of_forall hgb))).integrable le_top)
        calc ∫ p, ‖f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) -
              f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j)‖ ∂ρ
            ≤ ∫ p, C * ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ ∂ρ :=
              integral_mono_ae ((hi φ fun j => (hφ j).2).sub (hi φ' hφ'_prop)).norm (hce_diff_p_int.const_mul C) hpt
          _ = C * ∫ p, ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) (p.2 j₀)‖ ∂ρ := integral_const_mul _ _
          _ = C * ∫ z, ‖((ρ.map (fun q => q.2 j₀))[φ j₀ - (g : Y → ℂ) | D_glob.ms]) z‖ ∂(ρ.map (fun q => q.2 j₀)) := by
              congr 1; exact (integral_map (hmp_j j₀).measurable.aemeasurable hce_diff_int.aestronglyMeasurable).symm
          _ ≤ C * ∫ z, ‖φ j₀ z - g z‖ ∂(ρ.map (fun q => q.2 j₀)) := mul_le_mul_of_nonneg_left hcontr hCpos.le
          _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hgL1.le hCpos.le
          _ = ε / 2 := by field_simp [hCpos.ne']
      rw [dist_eq_norm]
      have htri : ∫ p, f₀ p.1 * ∏ j, φ j (p.2 j) ∂ρ -
          ∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) ∂ρ =
          (∫ p, f₀ p.1 * ∏ j, φ j (p.2 j) ∂ρ - ∫ p, f₀ p.1 * ∏ j, φ' j (p.2 j) ∂ρ) -
          (∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j) ∂ρ -
            ∫ p, f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ' j | D_glob.ms]) (p.2 j) ∂ρ) := by rw [hmid]; ring
      rw [htri]; exact (norm_sub_le _ _).trans (by linarith)
  -- Step 3 & 4: pi-system of `D_all`-rectangles -> `ρ[diff | D_all.ms] =ᵐ 0` -> arbitrary `D_all`-measurable `ψ`
  intro ψ hψm hψtop f₀ hf₀m hf₀top φ hφ
  obtain ⟨f₀b, Mf, hf₀bm, hf₀bb, hf₀ae⟩ := c5a_rep hf₀top
  have hMf0 : 0 ≤ max 0 Mf := le_max_left _ _
  have hφ_rep : ∀ j, ∃ g : Y → ℂ, ∃ M : ℝ, 0 ≤ M ∧ Measurable g ∧ (∀ z, ‖g z‖ ≤ M) ∧ φ j =ᵐ[ρ.map (fun q => q.2 j)] g := fun j => by
    obtain ⟨g, M, hgm, hgb, hgae⟩ := c5a_rep (hφ j).2
    exact ⟨g, max 0 M, le_max_left _ _, hgm, fun z => (hgb z).trans (le_max_right _ _), hgae⟩
  choose φb Mφ hMφ0 hφbm hφbb hφae using hφ_rep
  let diff : W × (Fin K → Y) → ℂ := fun p =>
    f₀b p.1 * ∏ j, φb j (p.2 j) - f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)
  have hce_φb : ∀ j, ∀ᵐ p ∂ρ, ‖((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)‖ ≤ Mφ j := fun j => by
    haveI := hprob_j j
    exact (hmp_j j).quasiMeasurePreserving.ae (c5a_norm_condExp_le _ D_glob (φb j) (Mφ j) (hMφ0 j) (hφbm j) (hφbb j))
  have hdiff_top : MemLp diff ⊤ ρ := by
    have h1 : MemLp (fun p : W × (Fin K → Y) => f₀b p.1 * ∏ j, φb j (p.2 j)) ⊤ ρ :=
      memLp_top_of_bound ((hf₀bm.comp measurable_fst).mul
        (Finset.measurable_fun_prod _ fun j _ => (hφbm j).comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
        (max 0 Mf * ∏ j, Mφ j) (Eventually.of_forall fun p => by
          rw [norm_mul, norm_prod]
          exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
            (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hφbb j _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0)
    have h2 : MemLp (fun p : W × (Fin K → Y) => f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) ⊤ ρ :=
      memLp_top_of_bound ((hf₀bm.comp measurable_fst).aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
          ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
        (max 0 Mf * ∏ j, Mφ j) ((ae_all_iff.2 hce_φb).mono fun p hp => by
          rw [norm_mul, norm_prod]
          exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
            (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0)
    exact h1.sub h2
  have hdiff_int : Integrable diff ρ := hdiff_top.integrable le_top
  let P_rect : Set (Set (W × (Fin K → Y))) :=
    {E | ∃ (A₀ : Set W) (B : Fin K → Set Y), MeasurableSet[DW₀.ms] A₀ ∧ (∀ j, MeasurableSet[D_glob.ms] (B j)) ∧
      E = {p | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}}
  have hPpi : IsPiSystem P_rect := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, fun j => B₁ j ∩ B₂ j, hA₁.inter hA₂, fun j => (hB₁ j).inter (hB₂ j), ?_⟩
    ext p; simp [and_assoc, and_left_comm, forall_and]
  have hPuniv : Set.univ ∈ P_rect := ⟨Set.univ, fun _ => Set.univ, @MeasurableSet.univ W DW₀.ms,
    fun _ => @MeasurableSet.univ Y D_glob.ms, by ext p; simp⟩
  have hPgen : D_all.ms = MeasurableSpace.generateFrom P_rect := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le ?_ (iSup_le fun j => ?_)
      · rintro _ ⟨A₀, hA₀, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨A₀, fun _ => Set.univ, hA₀,
          fun _ => @MeasurableSet.univ Y D_glob.ms, by ext p; simp⟩
      · rintro _ ⟨Bj, hBj, rfl⟩
        classical
        refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, fun i => if i = j then Bj else Set.univ,
          @MeasurableSet.univ W DW₀.ms, fun i => by dsimp only; split_ifs; exact hBj; exact @MeasurableSet.univ Y D_glob.ms, ?_⟩
        ext p; simp only [Set.mem_preimage, Set.mem_univ, true_and, Set.mem_ofPred_eq]
        constructor
        · intro h i; split_ifs with hi; rwa [hi]; exact Set.mem_univ _
        · intro h; simpa using h j
    · rintro _ ⟨A₀, B, hA₀, hB, rfl⟩
      have h1 : MeasurableSet[D_all.ms] (Prod.fst ⁻¹' A₀) :=
        @le_sup_left (MeasurableSpace _) _ _ _ _ ⟨A₀, hA₀, rfl⟩
      have h2 : ∀ j : Fin K, MeasurableSet[D_all.ms] ((fun p : W × (Fin K → Y) => p.2 j) ⁻¹' B j) := fun j =>
        @le_sup_right (MeasurableSpace _) _ _ _ _
          (le_iSup (fun i : Fin K => (SubSigma.comap (fun p : W × (Fin K → Y) => p.2 i)
            ((measurable_pi_apply i).comp measurable_snd) D_glob).ms) j _ ⟨B j, hB j, rfl⟩)
      have heq : {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j} =
          (Prod.fst ⁻¹' A₀) ∩ ⋂ j : Fin K, ((fun p : W × (Fin K → Y) => p.2 j) ⁻¹' B j) := by
        ext p; simp
      rw [heq]
      exact @MeasurableSet.inter _ D_all.ms _ _ h1 (@MeasurableSet.iInter _ _ D_all.ms _ _ h2)
  have hPzero : ∀ E ∈ P_rect, ∫ p in E, diff p ∂ρ = 0 := by
    rintro _ ⟨A₀, B, hA₀, hB, rfl⟩
    have hE_m : MeasurableSet {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j} :=
      D_all.le _ (by rw [hPgen]; exact MeasurableSpace.measurableSet_generateFrom ⟨A₀, B, hA₀, hB, rfl⟩)
    rw [← integral_indicator hE_m]
    have hstep := hmeas_all (A₀.indicator f₀b) (max 0 Mf) hMf0 (hf₀bm.indicator (DW₀.le A₀ hA₀))
      (fun w => by
        by_cases hw : w ∈ A₀
        · rw [Set.indicator_of_mem hw]; exact (hf₀bb w).trans (le_max_right _ _)
        · simp [hw, hMf0])
      Finset.univ (fun j => (B j).indicator (φb j)) Mφ
      (fun j => ⟨hMφ0 j, (hφbm j).indicator (D_glob.le (B j) (hB j)),
        fun z => by
          by_cases hz : z ∈ B j
          · rw [Set.indicator_of_mem hz]; exact hφbb j z
          · simp [hz, hMφ0 j]⟩)
      (fun j hj => absurd (Finset.mem_univ j) hj)
    have hce_ind : ∀ j : Fin K, (ρ.map (fun q => q.2 j))[(B j).indicator (φb j) | D_glob.ms] =ᵐ[ρ.map (fun q => q.2 j)]
        (B j).indicator ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) := fun j => by
      haveI := hprob_j j
      have h1 : (B j).indicator (φb j) = fun z => (B j).indicator (fun _ => (1 : ℂ)) z * φb j z := by
        funext z; by_cases hz : z ∈ B j <;> simp [hz]
      have h2 := c5a_condExp_indicator_mul (ρ.map (fun q => q.2 j)) D_glob (hB j)
        ((memLp_top_of_bound (μ := ρ.map (fun q => q.2 j)) (hφbm j).aestronglyMeasurable (Mφ j) (Eventually.of_forall (hφbb j))).integrable le_top)
      rw [h1]; exact h2.mono fun z hz => by by_cases hzB : z ∈ B j <;> simp [hzB, hz]
    have hLHS_eq : ∫ p, {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}.indicator
        (fun p => f₀b p.1 * ∏ j, φb j (p.2 j)) p ∂ρ =
        ∫ p, A₀.indicator f₀b p.1 * ∏ j, (B j).indicator (φb j) (p.2 j) ∂ρ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      by_cases h1 : p.1 ∈ A₀
      · by_cases h2 : ∀ j, p.2 j ∈ B j
        · have hmem : p ∈ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j} := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1]
          congr 1; exact Finset.prod_congr rfl fun j _ => (Set.indicator_of_mem (h2 j) _).symm
        · push Not at h2; obtain ⟨j, hj⟩ := h2
          have hnot : p ∉ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ i, p.2 i ∈ B i} := fun h => hj (h.2 j)
          rw [Set.indicator_of_notMem hnot]
          have hprod0 : ∏ i : Fin K, (B i).indicator (φb i) (p.2 i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
          rw [hprod0, mul_zero]
      · have hnot : p ∉ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ i, p.2 i ∈ B i} := fun h => h1 h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1, zero_mul]
    have hRHS_eq : ∫ p, {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}.indicator
        (fun p => f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) p ∂ρ =
        ∫ p, A₀.indicator f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[(B j).indicator (φb j) | D_glob.ms]) (p.2 j) ∂ρ := by
      refine integral_congr_ae ((ae_all_iff.2 fun j => (hmp_j j).quasiMeasurePreserving.ae_eq_comp (hce_ind j)).mono fun p hp => ?_)
      dsimp only
      have hprod_eq : ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[(B j).indicator (φb j) | D_glob.ms]) (p.2 j) =
          ∏ j : Fin K, (B j).indicator ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j) :=
        Finset.prod_congr rfl fun j _ => hp j
      rw [hprod_eq]
      by_cases h1 : p.1 ∈ A₀
      · by_cases h2 : ∀ j, p.2 j ∈ B j
        · have hmem : p ∈ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j} := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1]
          congr 1; exact Finset.prod_congr rfl fun j _ => (Set.indicator_of_mem (h2 j) _).symm
        · push Not at h2; obtain ⟨j, hj⟩ := h2
          have hnot : p ∉ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ i, p.2 i ∈ B i} := fun h => hj (h.2 j)
          rw [Set.indicator_of_notMem hnot]
          have hprod0 : ∏ i : Fin K, (B i).indicator ((ρ.map (fun q => q.2 i))[φb i | D_glob.ms]) (p.2 i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
          rw [hprod0, mul_zero]
      · have hnot : p ∉ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ i, p.2 i ∈ B i} := fun h => h1 h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1, zero_mul]
    have hsub_ind : {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}.indicator diff =
        {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}.indicator (fun p => f₀b p.1 * ∏ j, φb j (p.2 j)) -
        {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j}.indicator (fun p => f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) := by
      funext p; by_cases hp : p ∈ {p : W × (Fin K → Y) | p.1 ∈ A₀ ∧ ∀ j, p.2 j ∈ B j} <;> simp [hp, diff]
    have hi1 : Integrable (fun p : W × (Fin K → Y) => f₀b p.1 * ∏ j, φb j (p.2 j)) ρ :=
      (integrable_const (max 0 Mf * ∏ j, Mφ j)).mono'
        ((hf₀bm.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ => (hφbm j).comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [norm_mul, norm_prod]; exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
            (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hφbb j _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0)
    have hi2 : Integrable (fun p : W × (Fin K → Y) => f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) ρ :=
      (integrable_const (max 0 Mf * ∏ j, Mφ j)).mono'
        ((hf₀bm.comp measurable_fst).aestronglyMeasurable.mul
          (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
            ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
        ((ae_all_iff.2 hce_φb).mono fun p hp => by
          rw [norm_mul, norm_prod]; exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
            (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0)
    rw [hsub_ind]; simp only [Pi.sub_apply]
    rw [integral_sub (hi1.indicator hE_m) (hi2.indicator hE_m), hLHS_eq, hRHS_eq, hstep, sub_self]
  -- Every `D_all`-measurable set has zero integral of `diff`, so `ρ[diff | D_all.ms] =ᵐ 0`
  have hall_zero : ∀ E, MeasurableSet[D_all.ms] E → ∫ p in E, diff p ∂ρ = 0 := by
    intro E hE
    refine @MeasurableSpace.induction_on_inter _ D_all.ms (fun E _ => ∫ p in E, diff p ∂ρ = 0)
      P_rect hPgen hPpi (by simp) hPzero ?_ ?_ E hE
    · intro t ht iht
      have hadd := integral_add_compl (D_all.le t ht) hdiff_int
      rw [iht, zero_add] at hadd
      rw [hadd, ← setIntegral_univ, hPzero Set.univ hPuniv]
    · intro fs hd hfm ihf
      rw [integral_iUnion (fun i => D_all.le _ (hfm i)) hd hdiff_int.integrableOn]; simp [ihf]
  have hce_diff0 : ρ[diff | D_all.ms] =ᵐ[ρ] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq D_all.le hdiff_int (fun _ _ _ => integrableOn_zero)
      (fun E hE _ => by simp [hall_zero E hE]) aestronglyMeasurable_zero).symm
  have hψ_diff_int : Integrable (fun p => ψ p * diff p) ρ := (hψtop.fun_mul hdiff_top).integrable le_top
  have h0 : ∫ p, ψ p * diff p ∂ρ = 0 := by
    rw [← integral_condExp D_all.le (f := fun p => ψ p * diff p)]
    have hmul := c5a_condExp_mul_left ρ D_all hψm.stronglyMeasurable hψ_diff_int hdiff_int
    have hzero : ρ[fun p => ψ p * diff p | D_all.ms] =ᵐ[ρ] 0 := by
      filter_upwards [hmul, hce_diff0] with p h1 h2; rw [h1, h2, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hzero]; simp
  have hLHS_congr : ∫ p, ψ p * (f₀ p.1 * ∏ j, φ j (p.2 j)) ∂ρ = ∫ p, ψ p * (f₀b p.1 * ∏ j, φb j (p.2 j)) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae_eq_comp hf₀ae,
      ae_all_iff.2 fun j => (hmp_j j).quasiMeasurePreserving.ae_eq_comp (hφae j)] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1]; congr 2; exact Finset.prod_congr rfl fun j _ => h2 j
  have hRHS_congr : ∫ p, ψ p * (f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)) ∂ρ =
      ∫ p, ψ p * (f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae_eq_comp hf₀ae,
      ae_all_iff.2 fun j => (hmp_j j).quasiMeasurePreserving.ae_eq_comp (condExp_congr_ae (hφae j))] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1]; congr 2; exact Finset.prod_congr rfl fun j _ => h2 j
  have h1_top : MemLp (fun p : W × (Fin K → Y) => ψ p * (f₀b p.1 * ∏ j, φb j (p.2 j))) ⊤ ρ :=
    hψtop.fun_mul (memLp_top_of_bound ((hf₀bm.comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun j _ => (hφbm j).comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
      (max 0 Mf * ∏ j, Mφ j) (Eventually.of_forall fun p => by
        rw [norm_mul, norm_prod]; exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
          (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hφbb j _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0))
  have h2_top : MemLp (fun p : W × (Fin K → Y) => ψ p * (f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j))) ⊤ ρ :=
    hψtop.fun_mul (memLp_top_of_bound ((hf₀bm.comp measurable_fst).aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
        ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
      (max 0 Mf * ∏ j, Mφ j) ((ae_all_iff.2 hce_φb).mono fun p hp => by
        rw [norm_mul, norm_prod]; exact mul_le_mul ((hf₀bb p.1).trans (le_max_right _ _))
          (c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hp j)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMf0))
  rw [hLHS_congr, hRHS_congr]
  have hsub_eq : (fun p => ψ p * diff p) =
      fun p => ψ p * (f₀b p.1 * ∏ j, φb j (p.2 j)) - ψ p * (f₀b p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φb j | D_glob.ms]) (p.2 j)) :=
    funext fun p => mul_sub _ _ _
  rw [hsub_eq, integral_sub (h1_top.integrable le_top) (h2_top.integrable le_top)] at h0
  exact sub_eq_zero.mp h0

/-- Combining the new-coordinate conditional product law with relative disjointness (`[GHWXZ26]`)
to obtain the joint conditional product law across all `O.r + K` coordinates on `O.Space × (Fin K → Y)`. -/
private lemma c5a_closure_c_disjoint (hPub : PublishedInputs)
    (O : OrbitSpace) (d : ℕ)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (y₀ : Y) (K : ℕ) (R_new : Fin K → Y ≃ᵐ Y)
    (ρ : Measure (O.Space × (Fin K → Y))) [IsProbabilityMeasure ρ]
    (hR : MeasurePreserving ((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr (MeasurableEquiv.piCongrRight R_new)) ρ ρ)
    (D₀ : ∀ i : Fin O.r, SubSigma (O.K i)) (D_glob : SubSigma Y)
    (hOld_rwm :
      haveI : IsProbabilityMeasure (ρ.map Prod.fst) := isProb_map measurable_fst
      IsRelativelyWeaklyMixing (ρ.map Prod.fst) (intIterEquiv O.homeo.toMeasurableEquiv d) (c5aOrbitDW O D₀))
    (hOld_ce_prod :
      ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
        (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
        (ρ.map Prod.fst)[fun w => ∏ i : Fin O.r, φ i (w i) | (c5aOrbitDW O D₀).ms] =ᵐ[ρ.map Prod.fst]
          fun w => ∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w' : O.Space => w' i))[φ i | (D₀ i).ms]) (w i))
    (hNew_dist : ∀ j : Fin K, IsDistalFactor (ρ.map (fun q => q.2 j)) (R_new j) D_glob)
    (hNew_law :
      let D_all : SubSigma (O.Space × (Fin K → Y)) :=
        (SubSigma.comap Prod.fst measurable_fst (c5aOrbitDW O D₀)).sup
          (SubSigma.iSup fun j : Fin K => SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob)
      ∀ (ψ : O.Space × (Fin K → Y) → ℂ), Measurable[D_all.ms] ψ → MemLp ψ ⊤ ρ →
      ∀ (f₀ : O.Space → ℂ), Measurable f₀ → MemLp f₀ ⊤ (ρ.map Prod.fst) →
      ∀ (φ : Fin K → Y → ℂ), (∀ j, Measurable (φ j) ∧ MemLp (φ j) ⊤ (ρ.map (fun q => q.2 j))) →
        ∫ p, ψ p * (f₀ p.1 * ∏ j : Fin K, φ j (p.2 j)) ∂ρ =
        ∫ p, ψ p * (f₀ p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ j | D_glob.ms]) (p.2 j)) ∂ρ) :
    let D_all : SubSigma (O.Space × (Fin K → Y)) :=
      (SubSigma.comap Prod.fst measurable_fst (c5aOrbitDW O D₀)).sup
        (SubSigma.iSup fun j : Fin K => SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob)
    ∀ (ψ : O.Space × (Fin K → Y) → ℂ), Measurable[D_all.ms] ψ → MemLp ψ ⊤ ρ →
    ∀ (φ_old : ∀ i : Fin O.r, O.K i → ℂ), (∀ i, Measurable (φ_old i) ∧ MemLp (φ_old i) ⊤ ((ρ.map Prod.fst).map (fun w => w i))) →
    ∀ (φ_new : Fin K → Y → ℂ), (∀ j, Measurable (φ_new j) ∧ MemLp (φ_new j) ⊤ (ρ.map (fun q => q.2 j))) →
      ∫ p, ψ p * ((∏ i : Fin O.r, φ_old i (p.1 i)) * (∏ j : Fin K, φ_new j (p.2 j))) ∂ρ =
      ∫ p, ψ p * ((∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) *
                  (∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j))) ∂ρ := by
  intro D_all ψ hψm hψtop φ_old hφ_old φ_new hφ_new
  let R := (intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr (MeasurableEquiv.piCongrRight R_new)
  let Ud₀ := intIterEquiv O.homeo.toMeasurableEquiv d
  let mW₀ := ρ.map Prod.fst
  haveI : IsProbabilityMeasure mW₀ := isProb_map measurable_fst
  have hmp_fst : MeasurePreserving Prod.fst ρ mW₀ := ⟨measurable_fst, rfl⟩
  have hmp_j : ∀ j : Fin K, MeasurePreserving (fun q : O.Space × (Fin K → Y) => q.2 j) ρ (ρ.map (fun q => q.2 j)) :=
    fun j => ⟨(measurable_pi_apply j).comp measurable_snd, rfl⟩
  have hprob_j : ∀ j : Fin K, IsProbabilityMeasure (ρ.map (fun q => q.2 j)) :=
    fun j => isProb_map ((measurable_pi_apply j).comp measurable_snd)
  have hprob_old : ∀ i : Fin O.r, IsProbabilityMeasure (mW₀.map (fun w => w i)) :=
    fun i => isProb_map (measurable_pi_apply i)
  -- Step 1: Apply `hNew_law` to replace `φ_new j` by its conditional expectation on `D_glob`
  have hφ_old_rep : ∀ i, ∃ g : O.K i → ℂ, ∃ M : ℝ, 0 ≤ M ∧ Measurable g ∧ (∀ x, ‖g x‖ ≤ M) ∧ φ_old i =ᵐ[mW₀.map (fun w => w i)] g := fun i => by
    obtain ⟨g, M, hgm, hgb, hgae⟩ := c5a_rep (hφ_old i).2
    exact ⟨g, max 0 M, le_max_left _ _, hgm, fun x => (hgb x).trans (le_max_right _ _), hgae⟩
  choose φob Mob hMob0 hφobm hφobb hφoae using hφ_old_rep
  let f₀ : O.Space → ℂ := fun w => ∏ i : Fin O.r, φ_old i (w i)
  let f₀b : O.Space → ℂ := fun w => ∏ i : Fin O.r, φob i (w i)
  have hf₀m : Measurable f₀ := Finset.measurable_fun_prod _ fun i _ => (hφ_old i).1.comp (measurable_pi_apply i)
  have hf₀bm : Measurable f₀b := Finset.measurable_fun_prod _ fun i _ => (hφobm i).comp (measurable_pi_apply i)
  have hf₀ae : f₀ =ᵐ[mW₀] f₀b := by
    have hmp_i : ∀ i : Fin O.r, MeasurePreserving (fun w : O.Space => w i) mW₀ (mW₀.map (fun w => w i)) :=
      fun i => ⟨measurable_pi_apply i, rfl⟩
    filter_upwards [ae_all_iff.2 fun i => (hmp_i i).quasiMeasurePreserving.ae_eq_comp (hφoae i)] with w hw
    exact Finset.prod_congr rfl fun i _ => hw i
  have hf₀b_top : MemLp f₀b ⊤ mW₀ :=
    memLp_top_of_bound hf₀bm.aestronglyMeasurable (∏ i, Mob i) (Eventually.of_forall fun w => by
      rw [norm_prod]; exact c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => hφobb i _))
  have hf₀_top : MemLp f₀ ⊤ mW₀ := hf₀b_top.ae_eq hf₀ae.symm
  have hstep1 := hNew_law ψ hψm hψtop f₀ hf₀m hf₀_top φ_new hφ_new
  rw [hstep1]
  -- Step 2: Build bounded `D_all`-measurable multiplier `ψ'` absorbing `∏ j, E(φ_new j | D_glob)`
  have hφn_ce : ∀ j, ∃ g : Y → ℂ, ∃ M : ℝ, 0 ≤ M ∧ Measurable[D_glob.ms] g ∧ (∀ z, ‖g z‖ ≤ M) ∧
      (ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms] =ᵐ[ρ.map (fun q => q.2 j)] g := fun j => by
    haveI := hprob_j j
    obtain ⟨fb, M, hfbm, hfbb, hfbae⟩ := c5a_rep (hφ_new j).2
    let M' := max 0 M
    have hce_b := c5a_norm_condExp_le (ρ.map (fun q => q.2 j)) D_glob fb M' (le_max_left _ _) hfbm
      (fun z => (hfbb z).trans (le_max_right _ _))
    let g : Y → ℂ := fun z => if ‖((ρ.map (fun q => q.2 j))[fb | D_glob.ms]) z‖ ≤ M' then
      ((ρ.map (fun q => q.2 j))[fb | D_glob.ms]) z else 0
    have hgm : Measurable[D_glob.ms] g := by
      letI : MeasurableSpace Y := D_glob.ms
      exact Measurable.ite (measurableSet_le stronglyMeasurable_condExp.measurable.norm measurable_const)
        stronglyMeasurable_condExp.measurable measurable_const
    refine ⟨g, M', le_max_left _ _, hgm, fun z => by dsimp only [g]; split_ifs with h; exact h; simp [M'], ?_⟩
    refine (condExp_congr_ae hfbae).trans (hce_b.mono fun z hz => ?_)
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd hz h]
  choose gn Mgn hMgn0 hgnm hgnb hgnae using hφn_ce
  let ψ' : O.Space × (Fin K → Y) → ℂ := fun p => ψ p * ∏ j : Fin K, gn j (p.2 j)
  have hψ'm : Measurable[D_all.ms] ψ' := by
    refine hψm.mul (Finset.measurable_fun_prod _ fun j _ => ?_)
    have h1 : Measurable[SubSigma.comap (fun p : O.Space × (Fin K → Y) => p.2 j)
        ((measurable_pi_apply j).comp measurable_snd) D_glob |>.ms] (fun p : O.Space × (Fin K → Y) => gn j (p.2 j)) :=
      (hgnm j).comp (comap_measurable _)
    exact h1.mono (le_sup_of_le_right (le_iSup (fun i : Fin K => (SubSigma.comap (fun p : O.Space × (Fin K → Y) => p.2 i)
      ((measurable_pi_apply i).comp measurable_snd) D_glob).ms) j)) le_rfl
  have hψ'top : MemLp ψ' ⊤ ρ :=
    hψtop.fun_mul (memLp_top_of_bound (Finset.measurable_fun_prod _ fun j _ =>
      ((hgnm j).mono D_glob.le le_rfl).comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
      (∏ j, Mgn j) (Eventually.of_forall fun p => by
        rw [norm_prod]; exact c5a_prod_le_prod _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hgnb j _)))
  -- Step 3: Apply `hPub.ghwxz26_rwm_disjoint` to `(O.Space × (Fin K → Y), ρ, R)`
  let F_sub : SubSigma (O.Space × (Fin K → Y)) := SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space)
  let D_sub : SubSigma (O.Space × (Fin K → Y)) := SubSigma.comap Prod.fst measurable_fst (c5aOrbitDW O D₀)
  have hF_inv : IsInvFactor R F_sub :=
    c5a_inv_comap Prod.fst measurable_fst (fun _ => rfl) (by
      change MeasurableSpace.comap Ud₀ (inferInstance : MeasurableSpace O.Space) = (inferInstance : MeasurableSpace O.Space)
      refine le_antisymm Ud₀.measurable.comap_le ?_
      intro s hs
      exact ⟨Ud₀.symm ⁻¹' s, Ud₀.symm.measurable hs, by ext x; simp⟩)
  have hD_inv : IsInvFactor R D_sub := c5a_inv_comap Prod.fst measurable_fst (fun _ => rfl) hOld_rwm.1
  have hDj_dist : ∀ j : Fin K, IsDistalFactor ρ R (SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob) := fun j => by
    haveI := hprob_j j
    have hbot : SubSigma.comap (fun p : O.Space × (Fin K → Y) => p.2 j) ((measurable_pi_apply j).comp measurable_snd) (SubSigma.bot Y) =
        SubSigma.bot (O.Space × (Fin K → Y)) :=
      c5a_subSigma_ext (by change MeasurableSpace.comap _ ⊥ = ⊥; exact MeasurableSpace.comap_bot)
    have h := c5a_distal_pullback hR (fun p : O.Space × (Fin K → Y) => p.2 j) (hmp_j j) (fun _ => rfl) (hNew_dist j)
    rwa [hbot] at h
  have hDP_dist : IsDistalOver ρ R D_sub D_all := c5a_distal_join_fin hR hD_inv _ hDj_dist
  have hP_inv : IsInvFactor R D_all := by
    have hinv_of_dist : ∀ {A B : SubSigma (O.Space × (Fin K → Y))}, IsDistalOver ρ R A B → IsInvFactor R B := fun h => by
      induction h with
      | base hA => exact hA
      | compact _ hcomp _ => exact hcomp.2.1
      | @limit F _ _ ih =>
        change MeasurableSpace.comap R (⨆ n, (F n).ms) = ⨆ n, (F n).ms
        rw [MeasurableSpace.comap_iSup]; exact iSup_congr ih
    exact hinv_of_dist hDP_dist
  have hRWM_FD : ∀ H : (O.Space × (Fin K → Y)) × (O.Space × (Fin K → Y)) → ℂ,
      MemLp H 2 (relIndepSquare ρ D_sub.ms D_sub.le) →
      AEStronglyMeasurable[F_sub.ms.prod F_sub.ms] H (relIndepSquare ρ D_sub.ms D_sub.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare ρ D_sub.ms D_sub.le] H →
      ∃ g : O.Space × (Fin K → Y) → ℂ, Measurable[D_sub.ms] g ∧ H =ᵐ[relIndepSquare ρ D_sub.ms D_sub.le] (fun p => g p.1) := by
    intro H hH2 hHF hHinv
    obtain ⟨H', hH'sm, hHH'⟩ := hHF
    let sec : O.Space → O.Space × (Fin K → Y) := fun w => (w, fun _ => y₀)
    have hsec_m : Measurable sec := measurable_id.prodMk measurable_const
    let H₀ : O.Space × O.Space → ℂ := fun q => H' (sec q.1, sec q.2)
    have hH₀_eq : ∀ p : (O.Space × (Fin K → Y)) × (O.Space × (Fin K → Y)), H' p = H₀ (p.1.1, p.2.1) := fun p => by
      have hset : MeasurableSet[F_sub.ms.prod F_sub.ms] (H' ⁻¹' {H' p}) := hH'sm.measurable (measurableSet_singleton _)
      have hle_prod : F_sub.ms.prod F_sub.ms ≤ MeasurableSpace.comap (Prod.map Prod.fst Prod.fst) inferInstance := by
        refine sup_le ?_ ?_
        · change MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Prod.fst inferInstance) ≤
            MeasurableSpace.comap (Prod.map Prod.fst Prod.fst) (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance)
          rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
          exact le_sup_of_le_left le_rfl
        · change MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Prod.fst inferInstance) ≤
            MeasurableSpace.comap (Prod.map Prod.fst Prod.fst) (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance)
          rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
          exact le_sup_of_le_right le_rfl
      obtain ⟨S, _, hS⟩ := hle_prod _ hset
      have hp_mem : p ∈ H' ⁻¹' {H' p} := rfl
      rw [← hS] at hp_mem
      have hsec_mem : (sec p.1.1, sec p.2.1) ∈ Prod.map Prod.fst Prod.fst ⁻¹' S := hp_mem
      rw [hS] at hsec_mem
      exact hsec_mem.symm
    have hH₀_m : Measurable H₀ :=
      (hH'sm.mono (sup_le_sup (MeasurableSpace.comap_mono F_sub.le) (MeasurableSpace.comap_mono F_sub.le))).measurable.comp (hsec_m.prodMap hsec_m)
    have hmap_sq := c5a_relIndepSquare_map_comap Prod.fst hmp_fst (c5aOrbitDW O D₀)
    have hmp_π₂ : MeasurePreserving (Prod.map Prod.fst Prod.fst) (relIndepSquare ρ D_sub.ms D_sub.le)
        (relIndepSquare mW₀ (c5aOrbitDW O D₀).ms (c5aOrbitDW O D₀).le) :=
      ⟨measurable_fst.prodMap measurable_fst, hmap_sq⟩
    have hH_H₀ : H =ᵐ[relIndepSquare ρ D_sub.ms D_sub.le] H₀ ∘ Prod.map Prod.fst Prod.fst :=
      hHH'.mono fun p hp => by rw [hp, hH₀_eq p]; rfl
    have hH₀_2 : MemLp H₀ 2 (relIndepSquare mW₀ (c5aOrbitDW O D₀).ms (c5aOrbitDW O D₀).le) := by
      have h1 : MemLp (H₀ ∘ Prod.map Prod.fst Prod.fst) 2 (relIndepSquare ρ D_sub.ms D_sub.le) := hH2.ae_eq hH_H₀
      rw [memLp_iff, ← hmap_sq, eLpNorm_map_measure hH₀_m.aestronglyMeasurable hmp_π₂.measurable.aemeasurable]
      exact h1.eLpNorm_lt_top
    have hH₀_inv : (fun q => H₀ (Ud₀ q.1, Ud₀ q.2)) =ᵐ[relIndepSquare mW₀ (c5aOrbitDW O D₀).ms (c5aOrbitDW O D₀).le] H₀ := by
      rw [Filter.EventuallyEq, ae_iff, ← hmap_sq]
      have hsetm : MeasurableSet {q : O.Space × O.Space | ¬ H₀ (Ud₀ q.1, Ud₀ q.2) = H₀ q} :=
        (measurableSet_eq_fun (hH₀_m.comp (Ud₀.measurable.prodMap Ud₀.measurable)) hH₀_m).compl
      rw [Measure.map_apply hmp_π₂.measurable hsetm]
      have hpre_ae : (fun p => H₀ (Ud₀ p.1.1, Ud₀ p.2.1)) =ᵐ[relIndepSquare ρ D_sub.ms D_sub.le]
          fun p => H₀ (p.1.1, p.2.1) := by
        have hmp_RR := c5a_relIndepSquare_mp_inv ρ R hR D_sub hD_inv
        filter_upwards [hmp_RR.quasiMeasurePreserving.ae_eq_comp hH_H₀, hHinv, hH_H₀] with p h1 h2 h3
        simp only [Function.comp_apply] at h1 h3
        change H (R p.1, R p.2) = H₀ (Ud₀ p.1.1, Ud₀ p.2.1) at h1
        rw [← h1, h2, h3]; rfl
      exact ae_iff.mp hpre_ae
    obtain ⟨g₀, hg₀m, hg₀ae⟩ := hOld_rwm.2 H₀ hH₀_2 hH₀_inv
    refine ⟨g₀ ∘ Prod.fst, hg₀m.comp (comap_measurable Prod.fst), ?_⟩
    filter_upwards [hH_H₀, hmp_π₂.quasiMeasurePreserving.ae_eq_comp hg₀ae] with p h1 h2
    rw [h1]; exact h2
  have hdisj : ρ[f₀ ∘ Prod.fst | D_all.ms] =ᵐ[ρ] ρ[f₀ ∘ Prod.fst | D_sub.ms] :=
    hPub.ghwxz26_rwm_disjoint (O.Space × (Fin K → Y)) ρ R hR F_sub D_sub D_all hF_inv hD_inv hP_inv
      (MeasurableSpace.comap_mono (c5aOrbitDW O D₀).le) le_sup_left hRWM_FD hDP_dist
      (f₀ ∘ Prod.fst) (hf₀m.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
      (hf₀_top.comp_measurePreserving hmp_fst)
  have hce_comap := c5a_condExp_comap Prod.fst hmp_fst (c5aOrbitDW O D₀) f₀ (hf₀_top.integrable le_top)
  have hce_old := (condExp_congr_ae hf₀ae).trans
    (hOld_ce_prod φob (fun i => ⟨hφobm i, Mob i, hMob0 i, hφobb i⟩))
  have hce_old_ae : ρ[f₀ ∘ Prod.fst | D_all.ms] =ᵐ[ρ]
      fun p => ∏ i : Fin O.r, ((mW₀.map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i) := by
    have hmp_i : ∀ i : Fin O.r, MeasurePreserving (fun p : O.Space × (Fin K → Y) => p.1 i) ρ (mW₀.map (fun w => w i)) :=
      fun i => ⟨(measurable_pi_apply i).comp measurable_fst, by rw [Measure.map_map (measurable_pi_apply i) measurable_fst]; rfl⟩
    filter_upwards [hdisj, hce_comap, hmp_fst.quasiMeasurePreserving.ae_eq_comp hce_old,
      ae_all_iff.2 fun i => (hmp_i i).quasiMeasurePreserving.ae_eq_comp (condExp_congr_ae (hφoae i))] with p h1 h2 h3 h4
    simp only [Function.comp_apply] at h2 h3 h4
    rw [h1, h2, h3]; exact Finset.prod_congr rfl fun i _ => (h4 i).symm
  -- Step 4: Evaluate integral against `ψ'` via `c5a_condExp_mul_left`
  have hLHS_congr : ∫ p, ψ p * (f₀ p.1 * ∏ j, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j)) ∂ρ =
      ∫ p, ψ' p * f₀ p.1 ∂ρ := by
    refine integral_congr_ae ((ae_all_iff.2 fun j => (hmp_j j).quasiMeasurePreserving.ae_eq_comp (hgnae j)).mono fun p hp => ?_)
    have hpr : ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j) = ∏ j : Fin K, gn j (p.2 j) :=
      Finset.prod_congr rfl fun j _ => hp j
    dsimp only [ψ']; rw [hpr]; ring
  have hRHS_congr : ∫ p, ψ p * ((∏ i, ((mW₀.map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) *
        (∏ j, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j))) ∂ρ =
      ∫ p, ψ' p * (∏ i, ((mW₀.map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) ∂ρ := by
    refine integral_congr_ae ((ae_all_iff.2 fun j => (hmp_j j).quasiMeasurePreserving.ae_eq_comp (hgnae j)).mono fun p hp => ?_)
    have hpr : ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j) = ∏ j : Fin K, gn j (p.2 j) :=
      Finset.prod_congr rfl fun j _ => hp j
    dsimp only [ψ']; rw [hpr]; ring
  rw [hLHS_congr, hRHS_congr, ← integral_condExp D_all.le (f := fun p => ψ' p * f₀ p.1)]
  have hmul := c5a_condExp_mul_left ρ D_all hψ'm.stronglyMeasurable
    ((hψ'top.fun_mul (hf₀_top.comp_measurePreserving hmp_fst)).integrable le_top)
    ((hf₀_top.comp_measurePreserving hmp_fst).integrable le_top)
  refine integral_congr_ae ?_
  filter_upwards [hmul, hce_old_ae] with p h1 h2
  dsimp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2]

private lemma c5aCoordIso_zpow (C C' : OrbitCoord) (h : C = C') (k : ℤ) (x : C.K) :
    letI := C.metric; letI := C'.metric
    c5aCoordIso C C' h ((C.U.toEquiv ^ k) x) = (C'.U.toEquiv ^ k) (c5aCoordIso C C' h x) := by
  subst h; rfl

private lemma c5aAppendHomeo_zpow (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) (d : ℕ)
    (w : (appendOrbit O Y S b y).Space) :
    c5aAppendHomeo O Y S b y (intIterEquiv (appendOrbit O Y S b y).homeo.toMeasurableEquiv d w) =
      ((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr
        (MeasurableEquiv.piCongrRight fun j => intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j)))
        (c5aAppendHomeo O Y S b y w) := by
  have hpi_zpow : ∀ (O₁ : OrbitSpace) (k : ℤ) (v : O₁.Space) (i : Fin O₁.r),
      (O₁.homeo.toEquiv ^ k) v i = ((O₁.U i).toEquiv ^ k) (v i) := fun O₁ k => by
    induction k using Int.induction_on with
    | zero => intro v i; simp
    | succ m ih => intro v i; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
    | pred m ih => intro v i; rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, zpow_add, Equiv.Perm.mul_apply, ih]; congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt
        (((appendOrbit O Y S b y).homeo.toEquiv ^ (d : ℤ)) w ⟨i.val, Nat.lt_add_right K i.isLt⟩) =
      (O.homeo.toEquiv ^ (d : ℤ)) (fun i' => c5aAppendCoordLeft O Y S b y ⟨i'.val, Nat.lt_add_right K i'.isLt⟩ i'.isLt
        (w ⟨i'.val, Nat.lt_add_right K i'.isLt⟩)) i
    rw [hpi_zpow (appendOrbit O Y S b y) d w, hpi_zpow O d]
    exact c5aCoordIso_zpow (c5aAppendCoord O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩)
      (c5aLeftCoord O i) (c5aAppendCoord_left O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt) d _
  · have hnot : ¬ (O.r + j.val < O.r) := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
    have hj : (⟨O.r + j.val - O.r, by omega⟩ : Fin K) = j := Fin.ext (Nat.add_sub_cancel_left O.r j.val)
    change c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot
        (((appendOrbit O Y S b y).homeo.toEquiv ^ (d : ℤ)) w ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩) =
      intIter S.toMeasurableEquiv ((d : ℤ) * b j)
        (c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot
          (w ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩))
    rw [hpi_zpow (appendOrbit O Y S b y) d w]
    have h1 := c5aCoordIso_zpow (c5aAppendCoord O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩)
      (c5aRightCoord Y S b y ⟨O.r + j.val - O.r, by omega⟩)
      (c5aAppendCoord_right O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot) d
      (w ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩)
    refine h1.trans ?_
    change ((S.toEquiv ^ b ⟨O.r + j.val - O.r, by omega⟩) ^ (d : ℤ)) _ = (S.toEquiv ^ ((d : ℤ) * b j)) _
    have hpow : (S.toEquiv ^ b ⟨O.r + j.val - O.r, by omega⟩) ^ (d : ℤ) = S.toEquiv ^ ((d : ℤ) * b j) := by
      rw [hj, ← zpow_mul, mul_comm]
    rw [hpow]; rfl

private lemma c5a_rwm_congr_measure {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {T : X ≃ᵐ X} {D : SubSigma X} (h : μ₁ = μ₂) :
    IsRelativelyWeaklyMixing μ₁ T D → IsRelativelyWeaklyMixing μ₂ T D := by
  subst h; exact id

private lemma c5a_coord_props_congr_measure {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {T : X ≃ᵐ X} {D : SubSigma X} (h : μ₁ = μ₂) :
    (Ergodic T μ₁ ∧ IsDistalFactor μ₁ T D ∧ IsRelativelyWeaklyMixing μ₁ T D) →
    (Ergodic T μ₂ ∧ IsDistalFactor μ₂ T D ∧ IsRelativelyWeaklyMixing μ₂ T D) := by
  subst h; exact id

/-- Transporting property (c) from `ρ = mW.map (c5aAppendHomeo ...)` back to `mW` on
`(appendOrbit O Y S b y).Space`. -/
private lemma c5a_closure_c_transport
    (O : OrbitSpace) (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) (d : ℕ) (t : ℤ)
    (mW : Measure (appendOrbit O Y S b y).Space) [IsProbabilityMeasure mW]
    (hmp : MeasurePreserving (intIterEquiv (appendOrbit O Y S b y).homeo.toMeasurableEquiv d) mW mW)
    (hconv : ∀ F : C((appendOrbit O Y S b y).Space, ℂ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F ((appendOrbit O Y S b y).point (d * (n : ℤ) + t))))
        atTop (𝓝 (∫ w, F w ∂mW)))
    (D₀ : ∀ i : Fin O.r, SubSigma (O.K i)) (D_glob : SubSigma Y)
    (hOld : ∀ i : Fin O.r,
      let ρ := mW.map (c5aAppendHomeo O Y S b y)
      let μi := (ρ.map Prod.fst).map (fun w => w i)
      haveI : IsProbabilityMeasure μi := by
        haveI : IsProbabilityMeasure ρ := isProb_map (c5aAppendHomeo O Y S b y).continuous.measurable
        haveI : IsProbabilityMeasure (ρ.map Prod.fst) := isProb_map measurable_fst
        exact isProb_map (measurable_pi_apply i)
      Ergodic (O.coordStep i d) μi ∧ IsDistalFactor μi (O.coordStep i d) (D₀ i) ∧
        IsRelativelyWeaklyMixing μi (O.coordStep i d) (D₀ i))
    (hNew : ∀ j : Fin K,
      let ρ := mW.map (c5aAppendHomeo O Y S b y)
      let μj := ρ.map (fun p => p.2 j)
      haveI : IsProbabilityMeasure μj := by
        haveI : IsProbabilityMeasure ρ := isProb_map (c5aAppendHomeo O Y S b y).continuous.measurable
        exact isProb_map ((measurable_pi_apply j).comp measurable_snd)
      Ergodic (intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j)) μj ∧
        IsDistalFactor μj (intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j)) D_glob ∧
        IsRelativelyWeaklyMixing μj (intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j)) D_glob)
    (hJoint :
      let ρ := mW.map (c5aAppendHomeo O Y S b y)
      let D_all : SubSigma (O.Space × (Fin K → Y)) :=
        (SubSigma.comap Prod.fst measurable_fst (c5aOrbitDW O D₀)).sup
          (SubSigma.iSup fun j : Fin K => SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob)
      ∀ (ψ : O.Space × (Fin K → Y) → ℂ), Measurable[D_all.ms] ψ → MemLp ψ ⊤ ρ →
      ∀ (φ_old : ∀ i : Fin O.r, O.K i → ℂ), (∀ i, Measurable (φ_old i) ∧ MemLp (φ_old i) ⊤ ((ρ.map Prod.fst).map (fun w => w i))) →
      ∀ (φ_new : Fin K → Y → ℂ), (∀ j, Measurable (φ_new j) ∧ MemLp (φ_new j) ⊤ (ρ.map (fun q => q.2 j))) →
        ∫ p, ψ p * ((∏ i : Fin O.r, φ_old i (p.1 i)) * (∏ j : Fin K, φ_new j (p.2 j))) ∂ρ =
        ∫ p, ψ p * ((∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) *
                    (∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j))) ∂ρ) :
    c5aPropC (appendOrbit O Y S b y) d t := by
  let O' := appendOrbit O Y S b y
  let e := c5aAppendHomeo O Y S b y
  let ρ := mW.map e
  haveI : IsProbabilityMeasure ρ := isProb_map e.continuous.measurable
  haveI : IsProbabilityMeasure (ρ.map Prod.fst) := isProb_map measurable_fst
  let D' : ∀ i : Fin O'.r, SubSigma (O'.K i) := fun i =>
    if h : i.val < O.r then
      SubSigma.comap (c5aAppendCoordLeft O Y S b y i h) (c5aAppendCoordLeft O Y S b y i h).continuous.measurable
        (D₀ ⟨i.val, h⟩)
    else
      SubSigma.comap (c5aAppendCoordRight O Y S b y i h) (c5aAppendCoordRight O Y S b y i h).continuous.measurable
        D_glob
  refine ⟨mW, inferInstance, hmp, hconv, D', ?_, ?_⟩
  · intro i
    haveI : IsProbabilityMeasure (mW.map (fun w : O'.Space => w i)) := isProb_map (measurable_pi_apply i)
    by_cases h : i.val < O.r
    · let eL := c5aAppendCoordLeft O Y S b y i h
      have hD'i : D' i = SubSigma.comap eL.toMeasurableEquiv eL.toMeasurableEquiv.measurable (D₀ ⟨i.val, h⟩) := by
        dsimp only [D']; rw [dif_pos h]; rfl
      rw [hD'i]
      have hmap_eq : (mW.map (fun w : O'.Space => w i)).map eL.toMeasurableEquiv =
          (ρ.map Prod.fst).map (fun w : O.Space => w ⟨i.val, h⟩) := by
        have hm1 : Measurable (fun w : O.Space => w ⟨i.val, h⟩) := measurable_pi_apply (⟨i.val, h⟩ : Fin O.r)
        rw [Measure.map_map eL.toMeasurableEquiv.measurable (measurable_pi_apply i),
          Measure.map_map hm1 measurable_fst,
          Measure.map_map (hm1.comp measurable_fst) e.continuous.measurable]
        congr 1
      have heq : ∀ x : O'.K i, eL.toMeasurableEquiv (O'.coordStep i d x) = O.coordStep ⟨i.val, h⟩ d (eL.toMeasurableEquiv x) := fun x =>
        c5aCoordIso_zpow (c5aAppendCoord O Y S b y i) (c5aLeftCoord O ⟨i.val, h⟩)
          (c5aAppendCoord_left O Y S b y i h) d x
      haveI : IsProbabilityMeasure ((mW.map (fun w : O'.Space => w i)).map eL.toMeasurableEquiv) :=
        isProb_map eL.toMeasurableEquiv.measurable
      haveI : IsProbabilityMeasure ((ρ.map Prod.fst).map (fun w : O.Space => w ⟨i.val, h⟩)) :=
        isProb_map (measurable_pi_apply (⟨i.val, h⟩ : Fin O.r))
      have h3 := c5a_coord_props_congr_measure hmap_eq.symm (hOld ⟨i.val, h⟩)
      exact c5a_transport_coord_props eL.toMeasurableEquiv (O'.coordStep i d) (O.coordStep ⟨i.val, h⟩ d) heq
        (mW.map (fun w : O'.Space => w i)) (D₀ ⟨i.val, h⟩) h3.1 h3.2.1 h3.2.2
    · let j : Fin K := ⟨i.val - O.r, by have := i.isLt; change i.val < O.r + K at this; omega⟩
      let eR := c5aAppendCoordRight O Y S b y i h
      have hD'i : D' i = SubSigma.comap eR.toMeasurableEquiv eR.toMeasurableEquiv.measurable D_glob := by
        dsimp only [D']; rw [dif_neg h]; rfl
      rw [hD'i]
      have hmap_eq : (mW.map (fun w : O'.Space => w i)).map eR.toMeasurableEquiv = ρ.map (fun p => p.2 j) := by
        have hm_j : Measurable (fun p : O.Space × (Fin K → Y) => p.2 j) := (measurable_pi_apply j).comp measurable_snd
        rw [Measure.map_map eR.toMeasurableEquiv.measurable (measurable_pi_apply i),
          Measure.map_map hm_j e.continuous.measurable]
        congr 1; funext w
        have hi : (⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ : Fin O'.r) = i := Fin.ext (by dsimp only [j]; omega)
        have hcongr : ∀ (i₁ i₂ : Fin O'.r) (h₁ : ¬ i₁.val < O.r) (h₂ : ¬ i₂.val < O.r), i₁ = i₂ →
            c5aAppendCoordRight O Y S b y i₁ h₁ (w i₁) = c5aAppendCoordRight O Y S b y i₂ h₂ (w i₂) := by
          rintro i₁ _ h₁ h₂ rfl; rfl
        exact (hcongr _ _ _ h hi).symm
      have heq : ∀ x : O'.K i, eR.toMeasurableEquiv (O'.coordStep i d x) =
          intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j) (eR.toMeasurableEquiv x) := fun x => by
        have h1 := c5aCoordIso_zpow (c5aAppendCoord O Y S b y i) (c5aRightCoord Y S b y j)
          (c5aAppendCoord_right O Y S b y i h) d x
        refine h1.trans ?_
        change ((S.toEquiv ^ b j) ^ (d : ℤ)) _ = (S.toEquiv ^ ((d : ℤ) * b j)) _
        rw [← zpow_mul, mul_comm]; rfl
      haveI : IsProbabilityMeasure ((mW.map (fun w : O'.Space => w i)).map eR.toMeasurableEquiv) :=
        isProb_map eR.toMeasurableEquiv.measurable
      haveI : IsProbabilityMeasure (ρ.map (fun p => p.2 j)) :=
        isProb_map ((measurable_pi_apply j).comp measurable_snd)
      have h3 := c5a_coord_props_congr_measure hmap_eq.symm (hNew j)
      exact c5a_transport_coord_props eR.toMeasurableEquiv (O'.coordStep i d)
        (intIterEquiv S.toMeasurableEquiv ((d : ℤ) * b j)) heq
        (mW.map (fun w : O'.Space => w i)) D_glob h3.1 h3.2.1 h3.2.2
  · intro DW ψ hψm hψtop φ hφ
    let D_all : SubSigma (O.Space × (Fin K → Y)) :=
      (SubSigma.comap Prod.fst measurable_fst (c5aOrbitDW O D₀)).sup
        (SubSigma.iSup fun j : Fin K => SubSigma.comap (fun p => p.2 j) ((measurable_pi_apply j).comp measurable_snd) D_glob)
    have hDW_eq : DW.ms = MeasurableSpace.comap e D_all.ms := by
      change (⨆ i : Fin O'.r, MeasurableSpace.comap (fun w : O'.Space => w i) (D' i).ms) =
        MeasurableSpace.comap e ((MeasurableSpace.comap Prod.fst (⨆ i : Fin O.r, MeasurableSpace.comap (fun w : O.Space => w i) (D₀ i).ms)) ⊔
          (⨆ j : Fin K, MeasurableSpace.comap (fun p : O.Space × (Fin K → Y) => p.2 j) D_glob.ms))
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
      refine le_antisymm (iSup_le fun i => ?_) (sup_le (iSup_le fun i => ?_) (iSup_le fun j => ?_))
      · by_cases h : i.val < O.r
        · dsimp only [D']; rw [dif_pos h]; dsimp only [SubSigma.comap]; rw [MeasurableSpace.comap_comp]
          refine le_sup_of_le_left (le_iSup_of_le ⟨i.val, h⟩ ?_)
          rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
          have hcomp : (fun w : O.Space => w ⟨i.val, h⟩) ∘ Prod.fst ∘ e =
              (c5aAppendCoordLeft O Y S b y i h) ∘ (fun w : O'.Space => w i) := funext fun w => by
            rcases i with ⟨v, hv⟩; rfl
          rw [hcomp]
        · let j : Fin K := ⟨i.val - O.r, by have := i.isLt; change i.val < O.r + K at this; omega⟩
          dsimp only [D']; rw [dif_neg h]; dsimp only [SubSigma.comap]; rw [MeasurableSpace.comap_comp]
          refine le_sup_of_le_right (le_iSup_of_le j ?_)
          rw [MeasurableSpace.comap_comp]
          have hcomp : (fun p : O.Space × (Fin K → Y) => p.2 j) ∘ e =
              (c5aAppendCoordRight O Y S b y i h) ∘ (fun w : O'.Space => w i) := funext fun w => by
            have hi : (⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ : Fin O'.r) = i := Fin.ext (by dsimp only [j]; omega)
            have hcongr : ∀ (i₁ i₂ : Fin O'.r) (h₁ : ¬ i₁.val < O.r) (h₂ : ¬ i₂.val < O.r), i₁ = i₂ →
                c5aAppendCoordRight O Y S b y i₁ h₁ (w i₁) = c5aAppendCoordRight O Y S b y i₂ h₂ (w i₂) := by
              rintro i₁ _ h₁ h₂ rfl; rfl
            exact hcongr _ _ _ h hi
          rw [hcomp]
      · refine le_iSup_of_le (⟨i.val, Nat.lt_add_right K i.isLt⟩ : Fin O'.r) ?_
        dsimp only [D']; rw [dif_pos i.isLt]; dsimp only [SubSigma.comap]
        rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
        have hcomp : (fun w : O.Space => w i) ∘ Prod.fst ∘ e =
            (c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt) ∘
              (fun w : O'.Space => w ⟨i.val, Nat.lt_add_right K i.isLt⟩) := funext fun w => rfl
        rw [hcomp]
      · have hnot : ¬ (O.r + j.val < O.r) := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
        refine le_iSup_of_le (⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ : Fin O'.r) ?_
        dsimp only [D']; rw [dif_neg hnot]; dsimp only [SubSigma.comap]
        rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
        have hcomp : (fun p : O.Space × (Fin K → Y) => p.2 j) ∘ e =
            (c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot) ∘
              (fun w : O'.Space => w ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩) := funext fun w => rfl
        rw [hcomp]
    have hmp_e : MeasurePreserving e mW ρ := ⟨e.continuous.measurable, rfl⟩
    have hmp_esymm : MeasurePreserving e.symm ρ mW :=
      ⟨e.symm.continuous.measurable, by rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp⟩
    let ψρ : O.Space × (Fin K → Y) → ℂ := ψ ∘ e.symm
    have hψρm : Measurable[D_all.ms] ψρ := by
      have h1 : Measurable[MeasurableSpace.comap e D_all.ms] ψ := hDW_eq ▸ hψm
      intro s hs
      obtain ⟨t, ht, hpre⟩ := h1 hs
      have hEq : ψρ ⁻¹' s = t := by
        ext p; simp only [Set.mem_preimage, ψρ, Function.comp_apply]
        have hp : e.symm p ∈ e ⁻¹' t ↔ p ∈ t := by simp
        rw [hpre] at hp; exact hp
      rwa [hEq]
    have hψρtop : MemLp ψρ ⊤ ρ := hψtop.comp_measurePreserving hmp_esymm
    let φ_old : ∀ i : Fin O.r, O.K i → ℂ := fun i x =>
      φ ⟨i.val, Nat.lt_add_right K i.isLt⟩ ((c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt).symm x)
    let φ_new : Fin K → Y → ℂ := fun j z =>
      φ ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
        ((c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
          (Nat.not_lt.mpr (Nat.le_add_right O.r j.val))).symm z)
    have hmap_old : ∀ i : Fin O.r,
        let i' : Fin O'.r := ⟨i.val, Nat.lt_add_right K i.isLt⟩
        MeasurePreserving (c5aAppendCoordLeft O Y S b y i' i.isLt).symm
          ((ρ.map Prod.fst).map (fun w => w i)) (mW.map (fun w => w i')) := by
      intro i i'
      let eL := c5aAppendCoordLeft O Y S b y i' i.isLt
      refine ⟨eL.symm.continuous.measurable, ?_⟩
      rw [Measure.map_map eL.symm.continuous.measurable (measurable_pi_apply i),
        Measure.map_map ((eL.symm.continuous.measurable).comp (measurable_pi_apply i)) measurable_fst,
        Measure.map_map (((eL.symm.continuous.measurable).comp (measurable_pi_apply i)).comp measurable_fst) e.continuous.measurable]
      congr 1; funext w
      dsimp only [Function.comp_apply, e, c5aAppendHomeo, eL, i']
      exact (c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt).symm_apply_apply _
    have hmap_new : ∀ j : Fin K,
        let i' : Fin O'.r := ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
        let hnot : ¬ i'.val < O.r := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
        MeasurePreserving (c5aAppendCoordRight O Y S b y i' hnot).symm
          (ρ.map (fun p => p.2 j)) (mW.map (fun w => w i')) := by
      intro j i' hnot
      let eR := c5aAppendCoordRight O Y S b y i' hnot
      have hmeas_j : Measurable (fun p : O.Space × (Fin K → Y) => p.2 j) := (measurable_pi_apply j).comp measurable_snd
      refine ⟨eR.symm.continuous.measurable, ?_⟩
      rw [Measure.map_map eR.symm.continuous.measurable hmeas_j,
        Measure.map_map (eR.symm.continuous.measurable.comp hmeas_j) e.continuous.measurable]
      congr 1; funext w
      dsimp only [Function.comp_apply, e, c5aAppendHomeo, eR, i', hnot]
      exact (c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ _).symm_apply_apply _
    have hJoint_inst := hJoint ψρ hψρm hψρtop φ_old
      (fun i => ⟨(hφ ⟨i.val, Nat.lt_add_right K i.isLt⟩).1.comp (c5aAppendCoordLeft O Y S b y _ i.isLt).symm.continuous.measurable,
        (hφ ⟨i.val, Nat.lt_add_right K i.isLt⟩).2.comp_measurePreserving (hmap_old i)⟩)
      φ_new
      (fun j => ⟨(hφ ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩).1.comp (c5aAppendCoordRight O Y S b y _ _).symm.continuous.measurable,
        (hφ ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩).2.comp_measurePreserving (hmap_new j)⟩)
    -- Split `∏ i : Fin (O.r + K)` into `∏ i : Fin O.r` and `∏ j : Fin K`
    have hprod_split : ∀ (F : Fin O'.r → ℂ),
        ∏ i : Fin O'.r, F i =
          (∏ i : Fin O.r, F ⟨i.val, Nat.lt_add_right K i.isLt⟩) *
          (∏ j : Fin K, F ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩) := fun F => by
      change ∏ i : Fin (O.r + K), F i = _
      exact Fin.prod_univ_add F
    -- Transport `condExp` along `eL` and `eR`
    have hce_old_eq : ∀ i : Fin O.r,
        let i' : Fin O'.r := ⟨i.val, Nat.lt_add_right K i.isLt⟩
        let eL := c5aAppendCoordLeft O Y S b y i' i.isLt
        (mW.map (fun w => w i'))[φ i' | (D' i').ms] =ᵐ[mW.map (fun w => w i')]
          (((ρ.map Prod.fst).map (fun w => w i))[φ_old i | (D₀ i).ms]) ∘ eL := by
      intro i i' eL
      haveI : IsProbabilityMeasure (mW.map (fun w => w i')) := isProb_map (measurable_pi_apply i')
      haveI : IsProbabilityMeasure ((ρ.map Prod.fst).map (fun w => w i)) := isProb_map (measurable_pi_apply i)
      have hmp_eL : MeasurePreserving eL (mW.map (fun w => w i')) ((ρ.map Prod.fst).map (fun w => w i)) := by
        refine ⟨eL.continuous.measurable, ?_⟩
        rw [← (hmap_old i).map_eq, Measure.map_map eL.continuous.measurable eL.symm.continuous.measurable]
        simp
      have hD'eq : (D' i').ms = (SubSigma.comap eL hmp_eL.measurable (D₀ i)).ms := by dsimp only [D']; rw [dif_pos i.isLt]
      have hφeq : φ i' = φ_old i ∘ eL := funext fun x => by
        dsimp only [Function.comp_apply, φ_old, eL, i']
        exact congrArg (φ ⟨i.val, Nat.lt_add_right K i.isLt⟩)
          ((c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt).symm_apply_apply x).symm
      rw [hD'eq, hφeq]
      exact c5a_condExp_comap eL hmp_eL (D₀ i) (φ_old i) (((hφ i').2.comp_measurePreserving (hmap_old i)).integrable le_top)
    have hce_new_eq : ∀ j : Fin K,
        let i' : Fin O'.r := ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
        let hnot : ¬ i'.val < O.r := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
        let eR := c5aAppendCoordRight O Y S b y i' hnot
        (mW.map (fun w => w i'))[φ i' | (D' i').ms] =ᵐ[mW.map (fun w => w i')]
          ((ρ.map (fun p => p.2 j))[φ_new j | D_glob.ms]) ∘ eR := by
      intro j i' hnot eR
      haveI : IsProbabilityMeasure (mW.map (fun w => w i')) := isProb_map (measurable_pi_apply i')
      haveI : IsProbabilityMeasure (ρ.map (fun p => p.2 j)) := isProb_map ((measurable_pi_apply j).comp measurable_snd)
      have hmp_eR : MeasurePreserving eR (mW.map (fun w => w i')) (ρ.map (fun p => p.2 j)) := by
        refine ⟨eR.continuous.measurable, ?_⟩
        rw [← (hmap_new j).map_eq, Measure.map_map eR.continuous.measurable eR.symm.continuous.measurable]
        simp
      have hD'eq : (D' i').ms = (SubSigma.comap eR hmp_eR.measurable D_glob).ms := by dsimp only [D']; rw [dif_neg hnot]
      have hφeq : φ i' = φ_new j ∘ eR := funext fun x => by
        dsimp only [Function.comp_apply, φ_new, eR, i', hnot]
        exact congrArg (φ ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩)
          ((c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ _).symm_apply_apply x).symm
      rw [hD'eq, hφeq]
      exact c5a_condExp_comap eR hmp_eR D_glob (φ_new j) (((hφ i').2.comp_measurePreserving (hmap_new j)).integrable le_top)
    have hLHS_trans : ∫ w, ψ w * (∏ i : Fin O'.r, φ i (w i)) ∂mW =
        ∫ p, ψρ p * ((∏ i : Fin O.r, φ_old i (p.1 i)) * (∏ j : Fin K, φ_new j (p.2 j))) ∂ρ := by
      have hmeas_int : AEStronglyMeasurable (fun p : O.Space × (Fin K → Y) =>
          ψρ p * ((∏ i : Fin O.r, φ_old i (p.1 i)) * (∏ j : Fin K, φ_new j (p.2 j)))) ρ :=
        ((hψρm.mono D_all.le le_rfl).mul
          ((Finset.measurable_fun_prod _ fun i _ => ((hφ _).1.comp (c5aAppendCoordLeft O Y S b y _ i.isLt).symm.continuous.measurable).comp ((measurable_pi_apply i).comp measurable_fst)).mul
            (Finset.measurable_fun_prod _ fun j _ => ((hφ _).1.comp (c5aAppendCoordRight O Y S b y _ _).symm.continuous.measurable).comp ((measurable_pi_apply j).comp measurable_snd)))).aestronglyMeasurable
      rw [integral_map e.continuous.measurable.aemeasurable hmeas_int]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [ψρ, Function.comp_apply, e.symm_apply_apply, hprod_split]
      congr 1; congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [φ_old, e, c5aAppendHomeo]
      · exact Finset.prod_congr rfl fun j _ => by simp [φ_new, e, c5aAppendHomeo]
    have hRHS_trans : ∫ w, ψ w * (∏ i : Fin O'.r, ((mW.map (fun w' : O'.Space => w' i))[φ i | (D' i).ms]) (w i)) ∂mW =
        ∫ p, ψρ p * ((∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) *
                    (∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j))) ∂ρ := by
      have hmeas_int : AEStronglyMeasurable (fun p : O.Space × (Fin K → Y) =>
          ψρ p * ((∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w => w i))[φ_old i | (D₀ i).ms]) (p.1 i)) *
                  (∏ j : Fin K, ((ρ.map (fun q => q.2 j))[φ_new j | D_glob.ms]) (p.2 j)))) ρ :=
        (hψρm.mono D_all.le le_rfl).aestronglyMeasurable.mul
          ((Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
            ((stronglyMeasurable_condExp.mono (D₀ i).le).comp_measurable ((measurable_pi_apply i).comp measurable_fst)).aestronglyMeasurable).mul
            (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
              ((stronglyMeasurable_condExp.mono D_glob.le).comp_measurable ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable))
      rw [integral_map e.continuous.measurable.aemeasurable hmeas_int]
      have hmp_coord : ∀ i : Fin O'.r, MeasurePreserving (fun w : O'.Space => w i) mW (mW.map (fun w => w i)) :=
        fun i => ⟨measurable_pi_apply i, rfl⟩
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun i : Fin O.r => (hmp_coord ⟨i.val, Nat.lt_add_right K i.isLt⟩).quasiMeasurePreserving.ae_eq_comp (hce_old_eq i),
        ae_all_iff.2 fun j : Fin K => (hmp_coord ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩).quasiMeasurePreserving.ae_eq_comp (hce_new_eq j)]
        with w hw1 hw2
      simp only [ψρ, Function.comp_apply, e.symm_apply_apply, hprod_split]
      congr 1; congr 1
      · exact Finset.prod_congr rfl fun i _ => hw1 i
      · exact Finset.prod_congr rfl fun j _ => hw2 j
    rw [hLHS_trans, hRHS_trans, hJoint_inst]

/-- Closure of property (c) along one progression. -/
private lemma c5a_closure_c (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (d : ℕ) (hd : 0 < d) (t : ℤ) :
    ∀ᵐ y ∂ν, c5aPropC (appendOrbit O Y S b y) d t := by
  let Sme : Y ≃ᵐ Y := S.toMeasurableEquiv
  have hSme : MeasurePreserving Sme ν ν := hS
  let c : Fin K → ℤ := fun j => (d : ℤ) * b j
  let s : Fin K → ℤ := fun j => t * b j
  have hc_inj : Function.Injective c := fun i j hij =>
    hb (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') hij)
  have hc0 : ∀ j, c j ≠ 0 := fun j => mul_ne_zero (Int.natCast_ne_zero.mpr hd.ne') (hb0 j)
  -- Step 1: Global maximal distal factor `D_glob` for `(Y, ν, S)`
  obtain ⟨A₀, D_glob, hA₀_le, hD_cgDist, hD_rwm⟩ := c5a_global_max_distal ν Sme hSme
  have hD_cg : c5aIsCG D_glob := (c5aCGDistalOver_props hD_cgDist).2.1
  have hD_inv : IsInvFactor Sme D_glob := hD_rwm.1
  -- Step 2: Ergodic components of `S` (`κ₁`) and `S^{c j}` (`κc j`)
  let κ₁ := CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (Sme : Y → Y)
  haveI : IsMarkovKernel κ₁ := inferInstance
  let Sc : Fin K → Y ≃ᵐ Y := fun j => intIterEquiv Sme (c j)
  let κc : Fin K → Kernel Y Y := fun j => CantorSzemeredi.Proof.ErgodicDecomp.fibre ν (Sc j : Y → Y)
  have hκc_markov : ∀ j, IsMarkovKernel (κc j) := fun _ => inferInstance
  have hSc_mp : ∀ j, MeasurePreserving (Sc j) ν ν := fun j => measurePreserving_intIterEquiv Sme hSme (c j)
  have hs_mp : ∀ j, MeasurePreserving (intIterEquiv Sme (s j)) ν ν := fun j => measurePreserving_intIterEquiv Sme hSme (s j)
  -- On a.e. `z`, `(Y, κ₁ z, S)` is ergodic with maximal distal factor `D_glob`
  have hκ₁_max : ∀ᵐ z ∂ν, Ergodic Sme (κ₁ z) ∧ IsMaximalDistalFactor (κ₁ z) Sme D_glob := by
    have h1_eq : intIterEquiv Sme 1 = Sme := by ext x; exact intIter_one Sme x
    have hdist1 := c5a_distal_ergodic_comp ν Sme hSme A₀ D_glob hA₀_le hD_cgDist 1
    have hrwm1 := c5a_rwm_ergodic_comp hPub ν Sme hSme D_glob hD_cg hD_rwm 1 one_ne_zero
    have herg1 := (c5a_fibre_props ν Sme hSme).1
    rw [h1_eq] at hdist1 hrwm1
    filter_upwards [herg1, hdist1, hrwm1] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- For each `j`, on a.e. `y`, `μj := κc j (S^{s j} y)` is ergodic for `Sc j` with distal + RWM `D_glob`
  have hκc_good : ∀ j : Fin K, ∀ᵐ y ∂ν,
      let μj := κc j (intIter Sme (s j) y)
      haveI : IsProbabilityMeasure μj := (hκc_markov j).isProbabilityMeasure _
      Ergodic (Sc j) μj ∧ IsDistalFactor μj (Sc j) D_glob ∧ IsRelativelyWeaklyMixing μj (Sc j) D_glob := fun j => by
    have h1 : ∀ᵐ z ∂ν, Ergodic (Sc j) (κc j z) ∧ IsDistalFactor (κc j z) (Sc j) D_glob ∧
        IsRelativelyWeaklyMixing (κc j z) (Sc j) D_glob := by
      filter_upwards [(c5a_fibre_props ν (Sc j) (hSc_mp j)).1,
        c5a_distal_ergodic_comp ν Sme hSme A₀ D_glob hA₀_le hD_cgDist (c j),
        c5a_rwm_ergodic_comp hPub ν Sme hSme D_glob hD_cg hD_rwm (c j) (hc0 j)] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact (hs_mp j).quasiMeasurePreserving.ae h1
  -- Step 3: Dense continuous sequences, bounded `D_glob`-measurable reps `hD k`, and `L^1` approximants `u_approx k m`
  let Fseq : ℕ → C(O.Space, ℂ) := TopologicalSpace.denseSeq C(O.Space, ℂ)
  let hseq : ℕ → C(Y, ℂ) := TopologicalSpace.denseSeq C(Y, ℂ)
  let hD : ℕ → Y → ℂ := fun k z =>
    if ‖(ν[hseq k | D_glob.ms]) z‖ ≤ ‖hseq k‖ then (ν[hseq k | D_glob.ms]) z else 0
  have hhD_m : ∀ k, Measurable[D_glob.ms] (hD k) := fun k => by
    letI : MeasurableSpace Y := D_glob.ms
    exact Measurable.ite (measurableSet_le stronglyMeasurable_condExp.measurable.norm measurable_const)
      stronglyMeasurable_condExp.measurable measurable_const
  have hhD_b : ∀ k z, ‖hD k z‖ ≤ ‖hseq k‖ := fun k z => by dsimp only [hD]; split_ifs with h; exact h; simp
  have hhD_ae : ∀ k, ν[hseq k | D_glob.ms] =ᵐ[ν] hD k := fun k =>
    (c5a_norm_condExp_le ν D_glob (hseq k) ‖hseq k‖ (norm_nonneg _) (hseq k).continuous.measurable
      (fun z => (hseq k).norm_coe_le_norm z)).mono fun z hz => by
        dsimp only [hD]; rw [ite_eq_left_iff.mpr fun h => absurd hz h]
  -- Continuous `L^1(ν)` approximations `u_approx k m` to `hD k` with error `< 4^{-(m+1)}`
  have hex_approx : ∀ (k m : ℕ), ∃ u : C(Y, ℂ), (∀ z, ‖u z‖ ≤ ‖hseq k‖) ∧
      ∫ z, ‖hD k z - u z‖ ∂ν < ((4 : ℝ) ^ (m + 1))⁻¹ := fun k m =>
    c5a_cont_dense_L1 ν (hD k) ‖hseq k‖ (norm_nonneg _) ((hhD_m k).mono D_glob.le le_rfl) (hhD_b k)
      (((4 : ℝ) ^ (m + 1))⁻¹) (by positivity)
  choose u_approx hu_b hu_L1 using hex_approx
  -- Component conditional expectation matches `hD k` on `κc j (S^{s j} y)`
  have hce_κc : ∀ (j : Fin K) (k : ℕ), ∀ᵐ y ∂ν,
      (κc j (intIter Sme (s j) y))[hseq k | D_glob.ms] =ᵐ[κc j (intIter Sme (s j) y)] hD k := fun j k => by
    have hRWM_j : IsRelativelyWeaklyMixing ν (Sc j) D_glob :=
      (hPub.ghwxz26_rwm_power Y ν Sme hSme D_glob hD_inv).1 hD_rwm (c j) (hc0 j)
    have h1 : ∀ᵐ z ∂ν, (κc j z)[hseq k | D_glob.ms] =ᵐ[κc j z] hD k := by
      filter_upwards [c5a_condExp_ergodic_comp ν (Sc j) (hSc_mp j) D_glob hD_cg hRWM_j (hseq k)
        (memLp_top_of_bound (hseq k).continuous.aestronglyMeasurable ‖hseq k‖ (Eventually.of_forall fun z => (hseq k).norm_coe_le_norm z)),
        (c5a_fibre_props ν (Sc j) (hSc_mp j)).2.1 (hhD_ae k)] with z hz1 hz2
      exact hz1.trans hz2
    exact (hs_mp j).quasiMeasurePreserving.ae h1
  -- Summable fiberwise `L^1` error `∫ ‖hD k - u_approx k m‖ ∂(κc j (S^{s j} y)) → 0`
  have hfib_L1_tend : ∀ (j : Fin K) (k : ℕ), ∀ᵐ y ∂ν,
      Tendsto (fun m : ℕ => ∫ z, ‖hD k z - u_approx k m z‖ ∂(κc j (intIter Sme (s j) y))) atTop (𝓝 0) := fun j k => by
    have h1 : ∀ᵐ z ∂ν, Tendsto (fun m : ℕ => ∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z)) atTop (𝓝 0) := by
      have hfib_int := fun {f : Y → ℝ} (hf : Integrable f ν) => (c5a_fibre_props ν (Sc j) (hSc_mp j)).2.2.1 hf
      have hdiff_int : ∀ m : ℕ, Integrable (fun w => ‖hD k w - u_approx k m w‖) ν := fun m =>
        (integrable_const (2 * ‖hseq k‖)).mono'
          (((hhD_m k).mono D_glob.le le_rfl).sub (u_approx k m).continuous.measurable).norm.aestronglyMeasurable
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (by linarith [hhD_b k w, hu_b k m w]))
      have hm_each : ∀ m : ℕ, AEMeasurable (fun z => ENNReal.ofReal (∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z))) ν := fun m => by
        have hce : ν[fun w => ‖hD k w - u_approx k m w‖ | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc j : Y → Y)] =ᵐ[ν]
            fun z => ∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z) :=
          (hfib_int (hdiff_int m)).2.1.mono fun z hz => hz.symm
        have h1' : AEStronglyMeasurable (ν[fun w => ‖hD k w - u_approx k m w‖ |
            CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc j : Y → Y)]) ν :=
          ((stronglyMeasurable_condExp (μ := ν) (m := CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc j))
            (f := fun w => ‖hD k w - u_approx k m w‖)).mono
            (CantorSzemeredi.Proof.ErgodicDecomp.aeInv_le ν (Sc j))).aestronglyMeasurable
        exact ENNReal.measurable_ofReal.comp_aemeasurable (h1'.congr hce).aemeasurable
      have htsum_lt : ∫⁻ z, ∑' m : ℕ, ENNReal.ofReal (∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z)) ∂ν < ⊤ := by
        rw [lintegral_tsum hm_each]
        have hterm : ∀ m : ℕ, ∫⁻ z, ENNReal.ofReal (∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z)) ∂ν ≤
            ENNReal.ofReal (((4 : ℝ) ^ (m + 1))⁻¹) := fun m => by
          have hce : ν[fun w => ‖hD k w - u_approx k m w‖ | CantorSzemeredi.Proof.ErgodicDecomp.aeInv ν (Sc j : Y → Y)] =ᵐ[ν]
              fun z => ∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z) :=
            (hfib_int (hdiff_int m)).2.1.mono fun z hz => hz.symm
          have hint_z : Integrable (fun z => ∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z)) ν :=
            integrable_condExp.congr hce
          rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _),
            (hfib_int (hdiff_int m)).2.2]
          exact ENNReal.ofReal_le_ofReal (hu_L1 k m).le
        have hsumm : Summable (fun m : ℕ => ((4 : ℝ) ^ (m + 1))⁻¹) := by
          refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)).congr fun m => ?_
          rw [← pow_succ']; simp [one_div, inv_pow]
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
      have hae_fin := ae_lt_top' (AEMeasurable.tsum hm_each) htsum_lt.ne
      filter_upwards [hae_fin] with z hz
      have hsumm_z : Summable (fun m : ℕ => ∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z)) :=
        (ENNReal.summable_toReal hz.ne).congr fun m =>
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)
      exact hsumm_z.tendsto_atTop_zero
    exact (hs_mp j).quasiMeasurePreserving.ae h1
  have hiter_nat : ∀ (T : Y ≃ᵐ Y) (n : ℕ) (z : Y), ((T : Y → Y)^[n]) z = intIter T (n : ℤ) z := by
    intro T n; induction n with
    | zero => intro z; simp [intIter_zero]
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm, intIter_add, intIter_one]
  -- Birkhoff on `Sc j` pulled back by `S^{s j}` for `hseq k` and `‖hD k - u_approx k m‖`
  have hbirk_hseq : ∀ (j : Fin K) (k : ℕ), ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n : ℕ => hseq k (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
        atTop (𝓝 (∫ w, hseq k w ∂(κc j (intIter Sme (s j) y)))) := fun j k => by
    have h1 := (c5a_fibre_props ν (Sc j) (hSc_mp j)).2.2.2 (hseq k)
      (memLp_top_of_bound (hseq k).continuous.aestronglyMeasurable ‖hseq k‖ (Eventually.of_forall fun z => (hseq k).norm_coe_le_norm z))
    refine ((hs_mp j).quasiMeasurePreserving.ae h1).mono fun y hy => hy.congr fun N => ?_
    unfold cesaro; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    have hiter : ((Sc j : Y → Y)^[n]) (intIter Sme (s j) y) = intIter Sme (b j * (d * (n : ℤ) + t)) y := by
      rw [hiter_nat (Sc j) n]
      change ((Sme.toEquiv ^ c j) ^ (n : ℤ)) ((Sme.toEquiv ^ s j) y) = (Sme.toEquiv ^ (b j * (d * (n : ℤ) + t))) y
      rw [← zpow_mul, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; dsimp only [c, s]; ring
    change hseq k (((Sc j : Y → Y)^[n]) (intIter Sme (s j) y)) = _
    rw [hiter]
  have hbirk_diff : ∀ (j : Fin K) (k m : ℕ), ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ((‖hD k (intIter Sme (b j * (d * (n : ℤ) + t)) y) - u_approx k m (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ : ℝ) : ℂ)))
        atTop (𝓝 (((∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j (intIter Sme (s j) y)) : ℝ) : ℂ))) := fun j k m => by
    let g_diff : Y → ℂ := fun w => ((‖hD k w - u_approx k m w‖ : ℝ) : ℂ)
    have hg_top : MemLp g_diff ⊤ ν :=
      memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
        (((hhD_m k).mono D_glob.le le_rfl).sub (u_approx k m).continuous.measurable).norm).aestronglyMeasurable
        (2 * ‖hseq k‖) (Eventually.of_forall fun w => by
          dsimp only [g_diff]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hhD_b k w, hu_b k m w]))
    have h1 := (c5a_fibre_props ν (Sc j) (hSc_mp j)).2.2.2 g_diff hg_top
    have hfib_int_diff := ((c5a_fibre_props ν (Sc j) (hSc_mp j)).2.2.1 (f := fun w => ‖hD k w - u_approx k m w‖)
      ((integrable_const (2 * ‖hseq k‖)).mono'
        (((hhD_m k).mono D_glob.le le_rfl).sub (u_approx k m).continuous.measurable).norm.aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hhD_b k w, hu_b k m w])))).1
    have hcomb : ∀ᵐ z ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ => g_diff (((Sc j : Y → Y)^[n]) z)))
        atTop (𝓝 (((∫ w, ‖hD k w - u_approx k m w‖ ∂(κc j z) : ℝ) : ℂ))) := by
      filter_upwards [h1, hfib_int_diff] with z hz1 hz2
      change Tendsto _ atTop (𝓝 (∫ w, Complex.ofRealCLM ‖hD k w - u_approx k m w‖ ∂(κc j z))) at hz1
      rw [Complex.ofRealCLM.integral_comp_comm hz2] at hz1
      exact hz1
    refine ((hs_mp j).quasiMeasurePreserving.ae hcomb).mono fun y hy => hy.congr fun N => ?_
    unfold cesaro; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    have hiter : ((Sc j : Y → Y)^[n]) (intIter Sme (s j) y) = intIter Sme (b j * (d * (n : ℤ) + t)) y := by
      rw [hiter_nat (Sc j) n]
      change ((Sme.toEquiv ^ c j) ^ (n : ℤ)) ((Sme.toEquiv ^ s j) y) = (Sme.toEquiv ^ (b j * (d * (n : ℤ) + t))) y
      rw [← zpow_mul, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; dsimp only [c, s]; ring
    dsimp only [g_diff]
    change ((‖hD k (((Sc j : Y → Y)^[n]) (intIter Sme (s j) y)) - u_approx k m (((Sc j : Y → Y)^[n]) (intIter Sme (s j) y))‖ : ℝ) : ℂ) = _
    rw [hiter]
  -- Step 4: Centered-term vanishing via `thm_3_2_distal_red` on `κ₁ z` + `c5a_ae_of_ae_fibre`
  have hcentered_zero : ∀ (k₀ : ℕ) (ks : Fin K → ℕ) (mask : Fin K → Bool),
      (∃ j : Fin K, mask j = false) →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
        Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K,
          (if mask j then hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)
           else hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
             hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)))) atTop (𝓝 0) := by
    intro k₀ ks mask ⟨j₀, hj₀⟩
    let g_mask : Fin K → Y → ℂ := fun j y =>
      (if mask j then hD (ks j) else fun w => hseq (ks j) w - hD (ks j) w) (intIter Sme (s j) y)
    have hg_m : ∀ j, Measurable (g_mask j) := fun j => by
      dsimp only [g_mask]; split_ifs
      · exact ((hhD_m (ks j)).mono D_glob.le le_rfl).comp (measurable_intIter Sme _)
      · exact ((hseq (ks j)).continuous.measurable.sub ((hhD_m (ks j)).mono D_glob.le le_rfl)).comp (measurable_intIter Sme _)
    have hg_b : ∀ j y, ‖g_mask j y‖ ≤ 2 * ‖hseq (ks j)‖ := fun j y => by
      dsimp only [g_mask]; split_ifs
      · linarith [hhD_b (ks j) (intIter Sme (s j) y), norm_nonneg (hseq (ks j))]
      · exact (norm_sub_le _ _).trans (by linarith [(hseq (ks j)).norm_coe_le_norm (intIter Sme (s j) y), hhD_b (ks j) (intIter Sme (s j) y)])
    let E_zero : Set Y := {y | Tendsto (fun N => cesaro N (fun n : ℕ =>
      Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, g_mask j (intIter Sme (c j * (n : ℤ)) y))) atTop (𝓝 0)}
    have hE_m : MeasurableSet E_zero := by
      have havg_m : ∀ N : ℕ, Measurable (fun y => cesaro N (fun n : ℕ =>
          Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, g_mask j (intIter Sme (c j * (n : ℤ)) y))) := fun N =>
        c5a_measurable_avg Sme c (fun n => Fseq k₀ ((O.prog d t).point n)) hg_m N
      have hEq : E_zero = ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ N ≥ N₀,
          {y | ‖cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, g_mask j (intIter Sme (c j * (n : ℤ)) y))‖ <
            ((m + 1 : ℕ) : ℝ)⁻¹} := by
        ext y; simp only [E_zero, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop, dist_zero_right]
        constructor
        · intro h m; exact h (((m + 1 : ℕ) : ℝ)⁻¹) (by positivity)
        · intro h ε hε
          obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
          have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]; exact hm.trans (by push_cast; linarith)
          obtain ⟨N₀, hN₀⟩ := h m
          exact ⟨N₀, fun N hN => (hN₀ N hN).trans hlt⟩
      rw [hEq]
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N₀ =>
        MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
          measurableSet_lt (havg_m N).norm measurable_const
    have hce_g0 : ν[g_mask j₀ | D_glob.ms] =ᵐ[ν] 0 := by
      have hg0_eq : g_mask j₀ = ((hseq (ks j₀) : Y → ℂ) - hD (ks j₀)) ∘ intIterEquiv Sme (s j₀) := by
        funext y; simp [g_mask, hj₀, intIterEquiv_apply]
      rw [hg0_eq]
      have hD_sj : (SubSigma.comap (intIterEquiv Sme (s j₀)) (measurable_intIter Sme (s j₀)) D_glob).ms = D_glob.ms :=
        c5a_inv_factor_intIter hD_inv (s j₀)
      have h1 := c5a_condExp_comap (intIterEquiv Sme (s j₀)) (hs_mp j₀) D_glob
        ((hseq (ks j₀) : Y → ℂ) - hD (ks j₀))
        (((memLp_top_of_bound (hseq (ks j₀)).continuous.aestronglyMeasurable ‖hseq (ks j₀)‖
          (Eventually.of_forall fun z => (hseq (ks j₀)).norm_coe_le_norm z)).sub
          (memLp_top_of_bound ((hhD_m (ks j₀)).mono D_glob.le le_rfl).aestronglyMeasurable ‖hseq (ks j₀)‖
            (Eventually.of_forall (hhD_b (ks j₀))))).integrable le_top)
      rw [hD_sj] at h1
      have h2 : ν[(hseq (ks j₀) : Y → ℂ) - hD (ks j₀) | D_glob.ms] =ᵐ[ν] 0 := by
        have hs1 : ν[(hseq (ks j₀) : Y → ℂ) - hD (ks j₀) | D_glob.ms] =ᵐ[ν]
            ν[hseq (ks j₀) | D_glob.ms] - ν[hD (ks j₀) | D_glob.ms] := condExp_sub
          ((memLp_top_of_bound (hseq (ks j₀)).continuous.aestronglyMeasurable ‖hseq (ks j₀)‖
            (Eventually.of_forall fun z => (hseq (ks j₀)).norm_coe_le_norm z)).integrable le_top)
          ((memLp_top_of_bound ((hhD_m (ks j₀)).mono D_glob.le le_rfl).aestronglyMeasurable ‖hseq (ks j₀)‖
            (Eventually.of_forall (hhD_b (ks j₀)))).integrable le_top) D_glob.ms
        have hs2 : ν[hD (ks j₀) | D_glob.ms] = hD (ks j₀) :=
          condExp_of_stronglyMeasurable D_glob.le (hhD_m (ks j₀)).stronglyMeasurable
            ((memLp_top_of_bound ((hhD_m (ks j₀)).mono D_glob.le le_rfl).aestronglyMeasurable ‖hseq (ks j₀)‖
              (Eventually.of_forall (hhD_b (ks j₀)))).integrable le_top)
        filter_upwards [hs1, hhD_ae (ks j₀)] with z hz1 hz2
        rw [hz1, Pi.sub_apply, hs2, hz2, sub_self]; rfl
      exact h1.trans ((hs_mp j₀).quasiMeasurePreserving.ae_eq_comp h2)
    have hfib_zero : ∀ᵐ z ∂ν, ∀ᵐ y ∂(κ₁ z), y ∈ E_zero := by
      have hce_κ₁ := c5a_condExp_ergodic_comp ν Sme hSme D_glob hD_cg hD_rwm (g_mask j₀)
        (memLp_top_of_bound (hg_m j₀).aestronglyMeasurable (2 * ‖hseq (ks j₀)‖) (Eventually.of_forall (hg_b j₀)))
      have hae_0 := (c5a_fibre_props ν Sme hSme).2.1 hce_g0
      filter_upwards [hκ₁_max, hce_κ₁, hae_0] with z ⟨hErg_z, hMax_z⟩ hz_ce hz_0
      haveI : IsProbabilityMeasure (κ₁ z) := inferInstance
      exact thm_3_2_distal_red hPub (O.prog d t) (admissibleOrbit_prog O hO d hd t) (Fseq k₀)
        K hK c hc_inj hc0 Y (κ₁ z) Sme hErg_z D_glob hMax_z g_mask
        (fun j => memLp_top_of_bound (hg_m j).aestronglyMeasurable (2 * ‖hseq (ks j)‖) (Eventually.of_forall (hg_b j)))
        j₀ (hz_ce.trans hz_0)
    have hν_E := c5a_ae_of_ae_fibre ν Sme hSme E_zero hE_m hfib_zero
    refine hν_E.mono fun y hy => hy.congr fun N => ?_
    unfold cesaro; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    have hiter : intIter Sme (s j) (intIter Sme (c j * (n : ℤ)) y) = intIter Sme (b j * (d * (n : ℤ) + t)) y := by
      rw [← intIter_add]; congr 1; dsimp only [c, s]; ring
    dsimp only [g_mask]; split_ifs <;> rw [hiter]
  -- Step 5: Assemble the conull set of `y` and prove `c5aPropC` at each good `y`
  have hO_prog := hO d hd t
  obtain ⟨_, mW₀, hprob_mW₀, hmp_mW₀, hconv_mW₀, _, D₀, hD₀_coords, hD₀_prod⟩ := hO_prog
  haveI := hprob_mW₀
  filter_upwards [c5a_closure_a hPub O hO Y ν S hS K hK b hb hb0 d hd t,
    ae_all_iff.2 hκc_good,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => hce_κc j k,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => hfib_L1_tend j k,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => hbirk_hseq j k,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun m => hbirk_diff j k m,
    ae_all_iff.2 fun k₀ => ae_all_iff.2 fun ks => ae_all_iff.2 fun (mask : Fin K → Bool) =>
      (by by_cases hm : ∃ j : Fin K, mask j = false
          · exact (hcentered_zero k₀ ks mask hm).mono fun y hy _ => hy
          · exact Eventually.of_forall fun _ h => absurd h hm :
            ∀ᵐ y ∂ν, (∃ j : Fin K, mask j = false) → _)]
    with y hy_propA hy_κc hy_ceκc hy_L1 hy_birkH hy_birkD hy_cent
  let O' := appendOrbit O Y S b y
  let e := c5aAppendHomeo O Y S b y
  let Ud : O'.Space ≃ᵐ O'.Space := intIterEquiv O'.homeo.toMeasurableEquiv d
  let Ud_homeo : O'.Space ≃ₜ O'.Space := homeoZPow O'.homeo d
  have hUd_eq : (Ud : O'.Space → O'.Space) = Ud_homeo := rfl
  have hpoint_iter : ∀ n : ℕ, ((Ud_homeo^[n]) (O'.point t)) = O'.point (d * (n : ℤ) + t) := fun n => by
    funext i
    have h1 : ∀ m : ℕ, ((Ud_homeo^[m]) (O'.point t)) i = (((O'.U i).toEquiv ^ (d : ℤ)) ^ m) (O'.point t i) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih]
        change ((O'.homeo.toEquiv ^ (d : ℤ)) ((Ud_homeo^[m]) (O'.point t))) i = _
        have hpi : ∀ (k : ℤ) (v : O'.Space), (O'.homeo.toEquiv ^ k) v i = ((O'.U i).toEquiv ^ k) (v i) := fun k => by
          induction k using Int.induction_on with
          | zero => intro v; simp
          | succ r ihr => intro v; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply, ihr]; rfl
          | pred r ihr => intro v; rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, zpow_add, Equiv.Perm.mul_apply, ihr]; congr 1
        exact hpi d _
    rw [h1 n]
    change (((O'.U i).toEquiv ^ (d : ℤ)) ^ (n : ℤ)) (((O'.U i).toEquiv ^ t) (O'.z₀ i)) =
      ((O'.U i).toEquiv ^ ((d : ℤ) * n + t)) (O'.z₀ i)
    rw [← zpow_mul, ← Equiv.Perm.mul_apply, ← zpow_add]
  have hconv_all : ∀ F : C(O'.Space, ℂ),
      ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => F ((Ud_homeo^[n]) (O'.point t)))) atTop (𝓝 L) := fun F => by
    obtain ⟨L, hL⟩ := hy_propA F (fun _ => (1 : ℂ)) ⟨1, c5a_isNilsequenceOfStep_const 1 1⟩
    refine ⟨L, hL.congr fun N => ?_⟩
    unfold cesaro; congr 1; refine Finset.sum_congr rfl fun n _ => by dsimp only; rw [one_mul, hpoint_iter n]
  obtain ⟨mW, _, hmp_Ud_homeo, hconv_mW_iter⟩ := c5a_exists_empirical_measure Ud_homeo (O'.point t) hconv_all
  have hmp_Ud : MeasurePreserving Ud mW mW := hmp_Ud_homeo
  have hconv_mW : ∀ F : C(O'.Space, ℂ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F (O'.point (d * (n : ℤ) + t)))) atTop (𝓝 (∫ w, F w ∂mW)) := fun F =>
    (hconv_mW_iter F).congr fun N => by
      unfold cesaro; congr 1; exact Finset.sum_congr rfl fun n _ => by dsimp only; rw [hpoint_iter n]
  let ρ : Measure (O.Space × (Fin K → Y)) := mW.map e
  haveI : IsProbabilityMeasure ρ := isProb_map e.continuous.measurable
  haveI : IsProbabilityMeasure (ρ.map Prod.fst) := isProb_map measurable_fst
  have hprob_j : ∀ j : Fin K, IsProbabilityMeasure (ρ.map (fun p => p.2 j)) :=
    fun j => isProb_map ((measurable_pi_apply j).comp measurable_snd)
  -- Identify marginals of `ρ`: `ρ.map Prod.fst = mW₀` and `ρ.map (·.2 j) = κc j (S^{s j} y)`
  have hρ_fst : ρ.map Prod.fst = mW₀ := by
    refine c5a_prob_ext_of_cont (ρ.map Prod.fst) mW₀ fun F => ?_
    rw [integral_map measurable_fst.aemeasurable F.continuous.aestronglyMeasurable]
    change ∫ x, (F ∘ Prod.fst) x ∂(mW.map e) = _
    rw [integral_map e.continuous.measurable.aemeasurable (F.continuous.comp continuous_fst).aestronglyMeasurable]
    let Fe : C(O'.Space, ℂ) := F.comp ⟨fun w => (e w).1, continuous_fst.comp e.continuous⟩
    have h1 : Tendsto (fun N => cesaro N (fun n : ℕ => F (O.point (d * (n : ℤ) + t)))) atTop (𝓝 (∫ w, Fe w ∂mW)) :=
      (hconv_mW Fe).congr fun N => by
        unfold cesaro; congr 1; exact Finset.sum_congr rfl fun n _ => by
          simp only [Fe, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e, O', c5aAppendHomeo_point_fst]
    exact tendsto_nhds_unique h1 (hconv_mW₀ F)
  have hρ_snd : ∀ j : Fin K, ρ.map (fun p => p.2 j) = κc j (intIter Sme (s j) y) := fun j => by
    haveI := hprob_j j
    haveI : IsProbabilityMeasure (κc j (intIter Sme (s j) y)) := (hκc_markov j).isProbabilityMeasure _
    refine c5a_prob_ext_of_cont (ρ.map (fun p => p.2 j)) (κc j (intIter Sme (s j) y)) fun h => ?_
    have hdense_eq : ∀ k : ℕ, ∫ z, hseq k z ∂(ρ.map (fun p => p.2 j)) =
        ∫ z, hseq k z ∂(κc j (intIter Sme (s j) y)) := fun k => by
      have hmeas_j : Measurable (fun p : O.Space × (Fin K → Y) => p.2 j) := (measurable_pi_apply j).comp measurable_snd
      have hcont_j : Continuous (fun p : O.Space × (Fin K → Y) => hseq k (p.2 j)) :=
        (hseq k).continuous.comp ((continuous_apply j).comp continuous_snd)
      rw [integral_map hmeas_j.aemeasurable (hseq k).continuous.aestronglyMeasurable,
        integral_map e.continuous.measurable.aemeasurable hcont_j.aestronglyMeasurable]
      let hk_e : C(O'.Space, ℂ) := (hseq k).comp ⟨fun w => (e w).2 j, ((continuous_apply j).comp continuous_snd).comp e.continuous⟩
      have h1 : Tendsto (fun N => cesaro N (fun n : ℕ => hseq k (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
          atTop (𝓝 (∫ w, hk_e w ∂mW)) :=
        (hconv_mW hk_e).congr fun N => by
          unfold cesaro; congr 1; exact Finset.sum_congr rfl fun n _ => by
            simp only [hk_e, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e, O', c5aAppendHomeo_point_snd, Sme]
      exact tendsto_nhds_unique h1 (hy_birkH j k)
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq C(Y, ℂ) h) (ε / 2) (half_pos hε)
    have hdiff : ∀ (μ : Measure Y) [IsProbabilityMeasure μ],
        ‖∫ z, h z ∂μ - ∫ z, hseq k z ∂μ‖ ≤ ε / 2 := fun μ _ => by
      rw [← integral_sub (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hseq k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ z, ‖h z - hseq k z‖ ∂μ ≤ ∫ _z, ε / 2 ∂μ :=
            integral_mono ((h.continuous.sub (hseq k).continuous).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun z => by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist z).trans hk.le
        _ = ε / 2 := by simp
    rw [dist_eq_norm]
    have htri : ∫ z, h z ∂(ρ.map (fun p => p.2 j)) - ∫ z, h z ∂(κc j (intIter Sme (s j) y)) =
        (∫ z, h z ∂(ρ.map (fun p => p.2 j)) - ∫ z, hseq k z ∂(ρ.map (fun p => p.2 j))) -
        (∫ z, h z ∂(κc j (intIter Sme (s j) y)) - ∫ z, hseq k z ∂(κc j (intIter Sme (s j) y))) := by
      rw [hdense_eq k]; ring
    rw [htri]; exact (norm_sub_le _ _).trans (by linarith [hdiff (ρ.map (fun p => p.2 j)), hdiff (κc j (intIter Sme (s j) y))])
  -- Dense continuous identity on `O.Space × (Fin K → Y)` via telescoping + `u_approx k m`
  have hdense_new : ∀ (k₀ : ℕ) (ks : Fin K → ℕ),
      ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ =
      ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, ((ρ.map (fun q => q.2 j))[hseq (ks j) | D_glob.ms]) (p.2 j) ∂ρ := by
    intro k₀ ks
    -- First show `∫ F * ∏ hseq = ∫ F * ∏ hD`
    have hD_eq : ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ =
        ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hD (ks j) (p.2 j) ∂ρ := by
      -- Step A: `cesaro N (F ∏ hseq) - cesaro N (F ∏ hD) → 0` by splitting `hseq = hD + (hseq - hD)`
      have hsplit_zero : Tendsto (fun N =>
          cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) -
          cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
          atTop (𝓝 0) := by
        have hdecomp : ∀ (n : ℕ),
            (∏ j : Fin K, hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) -
              (∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) =
              ∑ mask ∈ (Finset.univ : Finset (Fin K → Bool)).filter (fun m => ∃ j, m j = false),
                ∏ j : Fin K, (if mask j then hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)
                  else hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                    hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) := fun n => by
          let a : Fin K → ℂ := fun j => hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)
          let b' : Fin K → ℂ := fun j => hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) - a j
          have hab : ∀ j, hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) = a j + b' j := fun j => by dsimp only [a, b']; ring
          have hexp : ∏ j : Fin K, (a j + b' j) = ∑ mask : Fin K → Bool, ∏ j : Fin K, if mask j then a j else b' j := by
            calc ∏ j : Fin K, (a j + b' j)
                = ∏ j : Fin K, ∑ x : Bool, (if x then a j else b' j) :=
                  Finset.prod_congr rfl fun j _ => by simp
              _ = ∑ mask : Fin K → Bool, ∏ j : Fin K, if mask j then a j else b' j :=
                  Fintype.prod_sum _
          have hfilt : (Finset.univ : Finset (Fin K → Bool)) =
              insert (fun _ => true) ((Finset.univ : Finset (Fin K → Bool)).filter fun m => ∃ j, m j = false) := by
            ext mask; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
            by_cases h : ∀ j, mask j = true
            · left; funext j; exact h j
            · right; push Not at h; obtain ⟨j, hj⟩ := h; exact ⟨j, Bool.eq_false_iff.mpr hj⟩
          have hnotmem : (fun _ : Fin K => true) ∉ (Finset.univ : Finset (Fin K → Bool)).filter fun m => ∃ j, m j = false := by simp
          have hsplit_sum : ∑ mask : Fin K → Bool, (∏ j : Fin K, if mask j then a j else b' j) =
              (∏ j : Fin K, a j) + ∑ mask ∈ (Finset.univ : Finset (Fin K → Bool)).filter (fun m => ∃ j, m j = false),
                ∏ j : Fin K, if mask j then a j else b' j := by
            conv_lhs => rw [hfilt]
            rw [Finset.sum_insert hnotmem]; simp
          simp_rw [hab, hexp, hsplit_sum]
          simp [a, b']
        have hsum0 : Tendsto (fun N => ∑ mask ∈ (Finset.univ : Finset (Fin K → Bool)).filter (fun m => ∃ j, m j = false),
            cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K,
              (if mask j then hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)
               else hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                 hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)))) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum ((Finset.univ : Finset (Fin K → Bool)).filter fun m => ∃ j, m j = false)
            fun mask hmask => hy_cent k₀ ks mask (Finset.mem_filter.mp hmask).2
        refine hsum0.congr fun N => ?_
        unfold cesaro
        rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_sub, ← Finset.mul_sum, hdecomp n]
      have hLHS_tend : Tendsto (fun N => cesaro N (fun n : ℕ =>
          Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hseq (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
          atTop (𝓝 (∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ)) := by
        let Φ : C(O'.Space, ℂ) := (c5aElem (Fseq k₀) (fun j => hseq (ks j))).comp ⟨e, e.continuous⟩
        have h1 := hconv_mW Φ
        have hInt : ∫ w, Φ w ∂mW = ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ := by
          change ∫ w, (c5aElem (Fseq k₀) (fun j => hseq (ks j))) (e w) ∂mW = _
          rw [← integral_map e.continuous.measurable.aemeasurable (c5aElem (Fseq k₀) (fun j => hseq (ks j))).continuous.aestronglyMeasurable]
          exact integral_congr_ae (Eventually.of_forall fun p => c5aElem_apply _ _ p)
        rw [hInt] at h1
        exact h1.congr fun N => by
          unfold cesaro; congr 1; exact Finset.sum_congr rfl fun n _ => by
            simp only [Φ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, c5aElem_apply, e, O',
              c5aAppendHomeo_point_fst, c5aAppendHomeo_point_snd, OrbitSpace.prog_point, Sme]
      have hhD_tend : Tendsto (fun N => cesaro N (fun n : ℕ =>
          Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
          atTop (𝓝 (∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ)) := by
        simpa using hLHS_tend.sub hsplit_zero
      -- Step B: Compare `hD (ks j)` with `u_approx (ks j) m` and let `m → ∞`
      refine eq_of_forall_dist_le fun ε hε => ?_
      let M : ℝ := max 1 (‖Fseq k₀‖ + ∑ j : Fin K, ‖hseq (ks j)‖)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMF : ‖Fseq k₀‖ ≤ M := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _)
      have hMj : ∀ j : Fin K, ‖hseq (ks j)‖ ≤ M := fun j =>
        ((Finset.single_le_sum (f := fun i : Fin K => ‖hseq (ks i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left (norm_nonneg _))).trans (le_max_right _ _)
      have hsum_L1_tend : Tendsto (fun m : ℕ => ∑ j : Fin K, ∫ z, ‖hD (ks j) z - u_approx (ks j) m z‖ ∂(κc j (intIter Sme (s j) y)))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ => hy_L1 j (ks j)
      obtain ⟨m, hm⟩ := (hsum_L1_tend.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / (2 * M ^ (K + 1)) by positivity))).exists
      let um : Fin K → C(Y, ℂ) := fun j => u_approx (ks j) m
      have hum_tend : Tendsto (fun N => cesaro N (fun n : ℕ =>
          Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)))
          atTop (𝓝 (∫ p, Fseq k₀ p.1 * ∏ j : Fin K, um j (p.2 j) ∂ρ)) := by
        let Φm : C(O'.Space, ℂ) := (c5aElem (Fseq k₀) um).comp ⟨e, e.continuous⟩
        have h1 := hconv_mW Φm
        have hInt : ∫ w, Φm w ∂mW = ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, um j (p.2 j) ∂ρ := by
          change ∫ w, (c5aElem (Fseq k₀) um) (e w) ∂mW = _
          rw [← integral_map e.continuous.measurable.aemeasurable (c5aElem (Fseq k₀) um).continuous.aestronglyMeasurable]
          exact integral_congr_ae (Eventually.of_forall fun p => c5aElem_apply _ _ p)
        rw [hInt] at h1
        exact h1.congr fun N => by
          unfold cesaro; congr 1; exact Finset.sum_congr rfl fun n _ => by
            simp only [Φm, ContinuousMap.comp_apply, ContinuousMap.coe_mk, c5aElem_apply, e, O',
              c5aAppendHomeo_point_fst, c5aAppendHomeo_point_snd, OrbitSpace.prog_point, Sme]
      -- Bound 1: `‖∫ F ∏ hseq - ∫ F ∏ um‖ ≤ M^{K+1} * ∑_j ∫ ‖hD - um‖ ∂μ_j`
      have hbd1 : ‖∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ -
          ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, um j (p.2 j) ∂ρ‖ ≤
          M ^ (K + 1) * ∑ j : Fin K, ∫ z, ‖hD (ks j) z - um j z‖ ∂(κc j (intIter Sme (s j) y)) := by
        have hdiff_tend : Tendsto (fun N => ‖cesaro N (fun n : ℕ =>
            Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) -
            cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, um j (intIter Sme (b j * (d * (n : ℤ) + t)) y))‖)
            atTop (𝓝 ‖∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hseq (ks j) (p.2 j) ∂ρ -
              ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, um j (p.2 j) ∂ρ‖) :=
          (hhD_tend.sub hum_tend).norm
        have hRHS_tend : Tendsto (fun N => M ^ (K + 1) * ∑ j : Fin K,
            (cesaro N (fun n : ℕ => ((‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
              um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ : ℝ) : ℂ))).re)
            atTop (𝓝 (M ^ (K + 1) * ∑ j : Fin K, ∫ z, ‖hD (ks j) z - um j z‖ ∂(κc j (intIter Sme (s j) y)))) := by
          have hsum := tendsto_finsetSum Finset.univ fun j _ =>
            (Complex.continuous_re.tendsto _).comp (hy_birkD j (ks j) m)
          simpa using hsum.const_mul (M ^ (K + 1))
        refine le_of_tendsto_of_tendsto hdiff_tend hRHS_tend (Eventually.of_forall fun N => ?_)
        have hsub : cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y)) -
            cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) * ∏ j : Fin K, um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)) =
            cesaro N (fun n : ℕ => Fseq k₀ ((O.prog d t).point n) *
              (∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                ∏ j : Fin K, um j (intIter Sme (b j * (d * (n : ℤ) + t)) y))) := by
          unfold cesaro; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun n _ => by ring
        dsimp only; rw [hsub]
        refine (c5a_norm_cesaro_le_real_avg _ N).trans ?_
        have hre_ces : ∀ j : Fin K,
            (cesaro N (fun n : ℕ => ((‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
              um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ : ℝ) : ℂ))).re =
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
              um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ := fun j => by
          unfold cesaro
          rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
        simp_rw [hre_ces]
        rw [← Finset.mul_sum, mul_left_comm (M ^ (K + 1)), Finset.sum_comm]
        rw [show M ^ (K + 1) * ∑ n ∈ Finset.range N, ∑ j : Fin K,
              ‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ =
            ∑ n ∈ Finset.range N, M ^ (K + 1) * ∑ j : Fin K,
              ‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖ from Finset.mul_sum _ _ _]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
        rw [norm_mul]
        have h1 := c5a_norm_prod_sub_prod_le_M Finset.univ
          (fun j => hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y))
          (fun j => um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)) M hM1
          (fun j _ => (hhD_b (ks j) _).trans (hMj j)) (fun j _ => (hu_b (ks j) m _).trans (hMj j))
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        calc ‖Fseq k₀ ((O.prog d t).point n)‖ * ‖∏ j : Fin K, hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                ∏ j : Fin K, um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖
            ≤ M * (M ^ K * ∑ j : Fin K, ‖hD (ks j) (intIter Sme (b j * (d * (n : ℤ) + t)) y) -
                um j (intIter Sme (b j * (d * (n : ℤ) + t)) y)‖) :=
              mul_le_mul (((Fseq k₀).norm_coe_le_norm _).trans hMF) h1 (norm_nonneg _) (by positivity)
          _ = M ^ (K + 1) * _ := by rw [pow_succ']; ring
      -- Bound 2: `‖∫ F ∏ um - ∫ F ∏ hD‖ ≤ M^{K+1} * ∑_j ∫ ‖hD - um‖ ∂μ_j`
      have hbd2 : ‖∫ p, Fseq k₀ p.1 * ∏ j : Fin K, um j (p.2 j) ∂ρ -
          ∫ p, Fseq k₀ p.1 * ∏ j : Fin K, hD (ks j) (p.2 j) ∂ρ‖ ≤
          M ^ (K + 1) * ∑ j : Fin K, ∫ z, ‖hD (ks j) z - um j z‖ ∂(κc j (intIter Sme (s j) y)) := by
        have hi1 : Integrable (fun p : O.Space × (Fin K → Y) => Fseq k₀ p.1 * ∏ j, um j (p.2 j)) ρ :=
          (integrable_const (M ^ (K + 1))).mono'
            ((Fseq k₀).continuous.measurable.comp measurable_fst |>.mul
              (Finset.measurable_fun_prod _ fun j _ => (um j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [norm_mul, norm_prod, pow_succ']
              exact mul_le_mul (((Fseq k₀).norm_coe_le_norm _).trans hMF)
                ((c5a_prod_le_prod Finset.univ _ (fun _ => M) (fun _ _ => norm_nonneg _) (fun j _ => (hu_b (ks j) m _).trans (hMj j))).trans_eq (by simp))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
        have hi2 : Integrable (fun p : O.Space × (Fin K → Y) => Fseq k₀ p.1 * ∏ j, hD (ks j) (p.2 j)) ρ :=
          (integrable_const (M ^ (K + 1))).mono'
            ((Fseq k₀).continuous.measurable.comp measurable_fst |>.mul
              (Finset.measurable_fun_prod _ fun j _ => ((hhD_m (ks j)).mono D_glob.le le_rfl).comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [norm_mul, norm_prod, pow_succ']
              exact mul_le_mul (((Fseq k₀).norm_coe_le_norm _).trans hMF)
                ((c5a_prod_le_prod Finset.univ _ (fun _ => M) (fun _ _ => norm_nonneg _) (fun j _ => (hhD_b (ks j) _).trans (hMj j))).trans_eq (by simp))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
        have hdiff_int_j : ∀ j : Fin K, Integrable (fun z => ‖hD (ks j) z - um j z‖) (ρ.map (fun p => p.2 j)) := fun j => by
          haveI := hprob_j j
          exact (integrable_const (2 * M)).mono'
            (((hhD_m (ks j)).mono D_glob.le le_rfl).sub (um j).continuous.measurable).norm.aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (by linarith [(hhD_b (ks j) z).trans (hMj j), (hu_b (ks j) m z).trans (hMj j)]))
        have hmp_pj : ∀ j : Fin K, MeasurePreserving (fun p : O.Space × (Fin K → Y) => p.2 j) ρ (ρ.map (fun p => p.2 j)) :=
          fun j => ⟨(measurable_pi_apply j).comp measurable_snd, rfl⟩
        have hdiff_int_p : ∀ j : Fin K, Integrable (fun p : O.Space × (Fin K → Y) => ‖hD (ks j) (p.2 j) - um j (p.2 j)‖) ρ := fun j =>
          (hmp_pj j).integrable_comp_of_integrable (hdiff_int_j j)
        rw [← integral_sub hi1 hi2]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ p : O.Space × (Fin K → Y), ‖Fseq k₀ p.1 * ∏ j, um j (p.2 j) - Fseq k₀ p.1 * ∏ j, hD (ks j) (p.2 j)‖ ≤
            M ^ (K + 1) * ∑ j : Fin K, ‖hD (ks j) (p.2 j) - um j (p.2 j)‖ := fun p => by
          rw [← mul_sub, norm_mul, norm_sub_rev]
          have h1 := c5a_norm_prod_sub_prod_le_M Finset.univ (fun j => hD (ks j) (p.2 j)) (fun j => um j (p.2 j)) M hM1
            (fun j _ => (hhD_b (ks j) _).trans (hMj j)) (fun j _ => (hu_b (ks j) m _).trans (hMj j))
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          calc ‖Fseq k₀ p.1‖ * ‖∏ j : Fin K, hD (ks j) (p.2 j) - ∏ j : Fin K, um j (p.2 j)‖
              ≤ M * (M ^ K * ∑ j : Fin K, ‖hD (ks j) (p.2 j) - um j (p.2 j)‖) :=
                mul_le_mul (((Fseq k₀).norm_coe_le_norm _).trans hMF) h1 (norm_nonneg _) (by positivity)
            _ = M ^ (K + 1) * _ := by rw [pow_succ']; ring
        calc ∫ p, ‖Fseq k₀ p.1 * ∏ j, um j (p.2 j) - Fseq k₀ p.1 * ∏ j, hD (ks j) (p.2 j)‖ ∂ρ
            ≤ ∫ p, M ^ (K + 1) * ∑ j : Fin K, ‖hD (ks j) (p.2 j) - um j (p.2 j)‖ ∂ρ :=
              integral_mono (hi1.sub hi2).norm ((integrable_finsetSum Finset.univ fun j _ => hdiff_int_p j).const_mul _) hpt
          _ = M ^ (K + 1) * ∑ j : Fin K, ∫ p, ‖hD (ks j) (p.2 j) - um j (p.2 j)‖ ∂ρ := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hdiff_int_p j]
          _ = M ^ (K + 1) * ∑ j : Fin K, ∫ z, ‖hD (ks j) z - um j z‖ ∂(κc j (intIter Sme (s j) y)) := by
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              have hmeas_j : Measurable (fun p : O.Space × (Fin K → Y) => p.2 j) := (measurable_pi_apply j).comp measurable_snd
              rw [← hρ_snd j, integral_map hmeas_j.aemeasurable (hdiff_int_j j).aestronglyMeasurable]
      rw [dist_eq_norm]
      have htri : ∫ p, Fseq k₀ p.1 * ∏ j, hseq (ks j) (p.2 j) ∂ρ - ∫ p, Fseq k₀ p.1 * ∏ j, hD (ks j) (p.2 j) ∂ρ =
          (∫ p, Fseq k₀ p.1 * ∏ j, hseq (ks j) (p.2 j) ∂ρ - ∫ p, Fseq k₀ p.1 * ∏ j, um j (p.2 j) ∂ρ) +
          (∫ p, Fseq k₀ p.1 * ∏ j, um j (p.2 j) ∂ρ - ∫ p, Fseq k₀ p.1 * ∏ j, hD (ks j) (p.2 j) ∂ρ) := by ring
      rw [htri]
      have hM_mul : 2 * (M ^ (K + 1) * ∑ j : Fin K, ∫ z, ‖hD (ks j) z - um j z‖ ∂(κc j (intIter Sme (s j) y))) < ε := by
        have := mul_lt_mul_of_pos_left hm (show (0 : ℝ) < 2 * M ^ (K + 1) by positivity)
        rw [mul_div_cancel₀ _ (show (2 * M ^ (K + 1) : ℝ) ≠ 0 by positivity)] at this
        linarith
      exact (norm_add_le _ _).trans (by linarith)
    rw [hD_eq]
    refine integral_congr_ae ?_
    have hce_p : ∀ j : Fin K, ∀ᵐ p ∂ρ, hD (ks j) (p.2 j) = ((ρ.map (fun q => q.2 j))[hseq (ks j) | D_glob.ms]) (p.2 j) := fun j => by
      have hmp_j : MeasurePreserving (fun q : O.Space × (Fin K → Y) => q.2 j) ρ (ρ.map (fun q => q.2 j)) :=
        ⟨(measurable_pi_apply j).comp measurable_snd, rfl⟩
      have h1 : (ρ.map (fun q => q.2 j))[hseq (ks j) | D_glob.ms] =ᵐ[ρ.map (fun q => q.2 j)] hD (ks j) := by
        rw [hρ_snd j]; exact hy_ceκc j (ks j)
      exact (hmp_j.quasiMeasurePreserving.ae_eq_comp h1).symm
    filter_upwards [ae_all_iff.2 hce_p] with p hp
    congr 1; exact Finset.prod_congr rfl fun j _ => hp j
  -- Step 6: Apply `c5a_closure_c_new_ext`, `c5a_rwm_product_old`, `c5a_closure_c_disjoint`, and `c5a_closure_c_transport`
  have hNew_law := c5a_closure_c_new_ext O.Space Y K ρ (c5aOrbitDW O D₀) D_glob hdense_new
  have hR_mp : MeasurePreserving ((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr
      (MeasurableEquiv.piCongrRight fun j => intIterEquiv Sme (c j))) ρ ρ := by
    refine ⟨((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr (MeasurableEquiv.piCongrRight fun j => intIterEquiv Sme (c j))).measurable, ?_⟩
    rw [Measure.map_map ((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr
      (MeasurableEquiv.piCongrRight fun j => intIterEquiv Sme (c j))).measurable e.continuous.measurable]
    have hcomp : (((intIterEquiv O.homeo.toMeasurableEquiv d).prodCongr
        (MeasurableEquiv.piCongrRight fun j => intIterEquiv Sme (c j))) ∘ e) = e ∘ Ud :=
      funext fun w => (c5aAppendHomeo_zpow O Y S b y d w).symm
    rw [hcomp, ← Measure.map_map e.continuous.measurable hmp_Ud.measurable, hmp_Ud.map_eq]
  have hOld_rwm : IsRelativelyWeaklyMixing (ρ.map Prod.fst) (intIterEquiv O.homeo.toMeasurableEquiv d) (c5aOrbitDW O D₀) :=
    c5a_rwm_congr_measure hρ_fst.symm
      (c5a_rwm_product_old hPub O d mW₀ hmp_mW₀ D₀ (fun i => (hD₀_coords i).2.2) hD₀_prod)
  have hOld_ce_prod : ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
      (∀ i, Measurable (φ i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ i x‖ ≤ M) →
      (ρ.map Prod.fst)[fun w => ∏ i : Fin O.r, φ i (w i) | (c5aOrbitDW O D₀).ms] =ᵐ[ρ.map Prod.fst]
        fun w => ∏ i : Fin O.r, (((ρ.map Prod.fst).map (fun w' : O.Space => w' i))[φ i | (D₀ i).ms]) (w i) := by
    rw [hρ_fst]
    exact (c5a_rwm_old_ce_prod O d mW₀ D₀ (fun i => (hD₀_coords i).2.2.1) hD₀_prod).2
  have hNew_dist : ∀ j : Fin K, IsDistalFactor (ρ.map (fun q => q.2 j)) (intIterEquiv Sme (c j)) D_glob := fun j => by
    rw [hρ_snd j]; exact (hy_κc j).2.1
  have hJoint := c5a_closure_c_disjoint hPub O d Y y K (fun j => intIterEquiv Sme (c j)) ρ hR_mp D₀ D_glob
    hOld_rwm hOld_ce_prod hNew_dist hNew_law
  exact c5a_closure_c_transport O Y S b y d t mW hmp_Ud hconv_mW D₀ D_glob
    (fun i => by
      dsimp only
      haveI : IsProbabilityMeasure ((mW.map e).map Prod.fst |>.map fun w => w i) := isProb_map (measurable_pi_apply i)
      haveI : IsProbabilityMeasure (mW₀.map fun w => w i) := isProb_map (measurable_pi_apply i)
      exact c5a_coord_props_congr_measure (congrArg (Measure.map fun w => w i) hρ_fst.symm) (hD₀_coords i))
    (fun j => by
      dsimp only
      haveI : IsProbabilityMeasure ((mW.map e).map fun p => p.2 j) := isProb_map ((measurable_pi_apply j).comp measurable_snd)
      haveI : IsProbabilityMeasure (κc j (intIter Sme (s j) y)) := (hκc_markov j).isProbabilityMeasure _
      exact c5a_coord_props_congr_measure (hρ_snd j).symm (hy_κc j))
    hJoint

/-- **Lemma 5.3** (Closure of properties (a) and (c) under appending a compact metric block):
for any admissible orbit `O`, compact metric homeomorphism `(Y, ν, S)` (possibly non-ergodic), and
distinct nonzero speeds `b : Fin K → ℤ` (`K ≥ 1`), there exists a Borel conull set `Y' ⊆ Y` such
that for every `y ∈ Y'`, `appendOrbit O Y S b y` satisfies properties (a) and (c) of
`AdmissibleOrbit` along every progression `d n + t` (`d ≥ 1`, `t ∈ ℤ`). -/
theorem lem_5_3_closure_ac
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
          let Ud : O'.Space ≃ᵐ O'.Space := intIterEquiv O'.homeo.toMeasurableEquiv d
          (∀ (F : C(O'.Space, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
            ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (z n))) atTop (𝓝 L)) ∧
          ∃ (mW : Measure O'.Space) (_ : IsProbabilityMeasure mW),
            MeasurePreserving Ud mW mW ∧
            (∀ F : C(O'.Space, ℂ),
              Tendsto (fun N => cesaro N (fun n : ℕ => F (z n))) atTop (𝓝 (∫ w, F w ∂mW))) ∧
            ∃ (D : ∀ i : Fin O'.r, SubSigma (O'.K i)),
              (∀ i : Fin O'.r,
                let μi : Measure (O'.K i) := mW.map (fun w => w i)
                haveI : IsProbabilityMeasure μi :=
                  ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
                    Set.preimage_univ, measure_univ]⟩
                Ergodic (O'.coordStep i d) μi ∧
                  IsDistalFactor μi (O'.coordStep i d) (D i) ∧
                  IsRelativelyWeaklyMixing μi (O'.coordStep i d) (D i)) ∧
              (let DW : SubSigma O'.Space :=
                 SubSigma.iSup fun i : Fin O'.r =>
                   SubSigma.comap (fun w : O'.Space => w i) (measurable_pi_apply i) (D i)
               ∀ (ψ : O'.Space → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
               ∀ (φ : ∀ i : Fin O'.r, O'.K i → ℂ),
                 (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : O'.Space => w i))) →
                 ∫ w, ψ w * (∏ i : Fin O'.r, φ i (w i)) ∂mW =
                 ∫ w, ψ w * (∏ i : Fin O'.r,
                   ((mW.map (fun w' : O'.Space => w' i))[φ i | (D i).ms]) (w i)) ∂mW) := by
  have h : ∀ᵐ y ∂ν, ∀ (d : ℕ) (t : ℤ), 0 < d →
      c5aPropA (appendOrbit O Y S b y) d t ∧ c5aPropC (appendOrbit O Y S b y) d t := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun t => ?_
    by_cases hd : 0 < d
    · filter_upwards [c5a_closure_a hPub O hO Y ν S hS K hK b hb hb0 d hd t,
        c5a_closure_c hPub O hO Y ν S hS K hK b hb hb0 d hd t] with y hy1 hy2 _
      exact ⟨hy1, hy2⟩
    · exact Eventually.of_forall fun y h => absurd h hd
  obtain ⟨Y', hY'm, hY'1, hY'⟩ := c5a_conull h
  refine ⟨Y', hY'm, hY'1, ?_⟩
  intro y hy O' d hd t
  exact hY' y hy d t hd

end ReturnTimes
