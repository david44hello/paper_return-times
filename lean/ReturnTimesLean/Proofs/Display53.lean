-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.Birkhoff
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Proof of Display (5.3) from `[HK09]` and `[CFH11]`

Proves the vanishing form of display (5.3) (`display_5_3_joint_eq_iterated`) directly from the two
cited inputs `hPub.hk09_shift_seminorm` (`[HK09, Def. 2.3, Prop. 2.2, §2.2.2 & (10)–(11)]`) and
`hPub.cfh11_onesided_recursion` (`[CFH11, §2.2, (5)–(6)]`), evaluating the base case (`l = 1`)
via Birkhoff's ergodic theorem (`Infra/Birkhoff.lean`) and higher orders by induction on `l`.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal

/-- `l`-fold iterated Cesàro limit of a correlation function `c : (Fin l → ℤ) → ℂ` equals `L`. -/
def IteratedCesaroLimit : ∀ l : ℕ, ((Fin l → ℤ) → ℂ) → ℂ → Prop
  | 0, c, L => c Fin.elim0 = L
  | l + 1, c, L =>
      ∃ inner : (Fin l → ℤ) → ℂ,
        (∀ tail : Fin l → ℤ,
          Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => c (Fin.cons (h : ℤ) tail)))
            atTop (𝓝 (inner tail))) ∧
        IteratedCesaroLimit l inner L

private theorem iteratedCesaroLimit_zero_iff (l : ℕ) (c : (Fin l → ℤ) → ℂ) :
    IteratedCesaroLimit l c 0 ↔ IteratedCesaroZero l c := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [IteratedCesaroLimit, IteratedCesaroZero]
    exact exists_congr fun inner => and_congr_right fun _ => ih inner

private theorem iteratedCesaroLimit_unique {l : ℕ} {c : (Fin l → ℤ) → ℂ} {L₁ L₂ : ℂ}
    (h1 : IteratedCesaroLimit l c L₁) (h2 : IteratedCesaroLimit l c L₂) : L₁ = L₂ := by
  induction l with
  | zero => exact h1.symm.trans h2
  | succ l ih =>
    rcases h1 with ⟨inner1, ht1, hi1⟩
    rcases h2 with ⟨inner2, ht2, hi2⟩
    have heq : inner1 = inner2 := funext fun tail => tendsto_nhds_unique (ht1 tail) (ht2 tail)
    subst heq
    exact ih hi1 hi2

private theorem cesaro_conj (H : ℕ) (a : ℕ → ℂ) :
    cesaro H (fun h => conj (a h)) = conj (cesaro H a) := by
  simp only [cesaro, map_mul, map_inv₀, map_natCast, map_sum]

private theorem iteratedCesaroLimit_conj {l : ℕ} {c : (Fin l → ℤ) → ℂ} {L : ℂ}
    (h : IteratedCesaroLimit l c L) :
    IteratedCesaroLimit l (fun v => conj (c v)) (conj L) := by
  induction l with
  | zero => exact congrArg conj h
  | succ l ih =>
    rcases h with ⟨inner, ht, hi⟩
    refine ⟨fun tail => conj (inner tail), fun tail => ?_, ih hi⟩
    have h1 := (Complex.continuous_conj.tendsto (inner tail)).comp (ht tail)
    exact h1.congr fun H => (cesaro_conj H _).symm

private theorem fin_cons_snoc {α : Type*} {l : ℕ} (a : α) (init : Fin l → α) (b : α) :
    Fin.cons (α := fun _ => α) a (Fin.snoc (α := fun _ => α) init b) =
      Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) a init) b := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.snoc]
  · intro j
    simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc]
    · intro k
      rw [show k.castSucc.succ = k.succ.castSucc by rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.cons_succ]

private theorem iteratedCesaroLimit_snoc {l : ℕ} {c : (Fin (l + 1) → ℤ) → ℂ}
    {outer : ℤ → ℂ} {L : ℂ}
    (h_in : ∀ t : ℤ, IteratedCesaroLimit l
      (fun init => c (Fin.snoc (α := fun _ => ℤ) init t)) (outer t))
    (h_out : Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => outer h)) atTop (𝓝 L)) :
    IteratedCesaroLimit (l + 1) c L := by
  induction l with
  | zero =>
    refine ⟨fun _ => L, fun tail => ?_, rfl⟩
    refine h_out.congr fun H => ?_
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have heq : Fin.cons (α := fun _ => ℤ) (h : ℤ) tail =
        Fin.snoc (α := fun _ => ℤ) Fin.elim0 (h : ℤ) := by
      ext i; fin_cases i; simp [Fin.snoc]
    dsimp only; rw [heq]; exact (h_in (h : ℤ)).symm
  | succ l ih =>
    choose innerT hT hlimT using h_in
    let inner : (Fin (l + 1) → ℤ) → ℂ := fun tail => innerT (tail (Fin.last l)) (Fin.init tail)
    refine ⟨inner, fun tail => ?_, ?_⟩
    · have h1 := hT (tail (Fin.last l)) (Fin.init tail)
      refine h1.congr fun H => ?_
      unfold cesaro; congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      have htail : tail = Fin.snoc (α := fun _ => ℤ) (Fin.init tail) (tail (Fin.last l)) :=
        (Fin.snoc_init_self tail).symm
      dsimp only
      conv_rhs => rw [htail]
      rw [fin_cons_snoc]
    · refine ih (c := inner) ?_
      intro t
      have hfun : (fun init => inner (Fin.snoc (α := fun _ => ℤ) init t)) = innerT t := by
        funext init
        dsimp only [inner]
        rw [Fin.snoc_last, Fin.init_snoc]
      rw [hfun]
      exact hlimT t

/-- Cube correlation `c_h = ∫ ∏_{η ∈ {0,1}^l} 𝕮^{|η|} (f ∘ σ^{η·h}) dθ`. -/
private noncomputable def cubeCorr {Ω : Type*} [MeasurableSpace Ω]
    (θ : Measure Ω) (σ : Ω ≃ᵐ Ω) (l : ℕ) (f : Ω → ℂ) (h : Fin l → ℤ) : ℂ :=
  ∫ ω, ∏ η : Fin l → Bool,
    conjPow (boolWeight η) (f (intIter σ (∑ r : Fin l, if η r then h r else 0) ω)) ∂θ

private theorem conjPow_conj (k : ℕ) (z : ℂ) : conj (conjPow k z) = conjPow k (conj z) := by
  unfold conjPow; split_ifs <;> rfl

private theorem conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = conj (conjPow k z) := by
  unfold conjPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem conjPow_mul (k : ℕ) (a b : ℂ) :
    conjPow k (a * b) = conjPow k a * conjPow k b := by
  unfold conjPow; split_ifs <;> simp

private theorem boolWeight_snoc {l : ℕ} (η : Fin l → Bool) (b : Bool) :
    boolWeight (Fin.snoc (α := fun _ => Bool) η b) = boolWeight η + if b then 1 else 0 := by
  unfold boolWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin l, Fin.snoc (α := fun _ => Bool) η b i.castSucc = η i :=
    fun i => Fin.snoc_castSucc (α := fun _ => Bool) b η i
  have h2 : Fin.snoc (α := fun _ => Bool) η b (Fin.last l) = b :=
    Fin.snoc_last (α := fun _ => Bool) b η
  simp_rw [h1, h2]

private theorem cubeCorr_snoc {Ω : Type*} [MeasurableSpace Ω]
    (θ : Measure Ω) (σ : Ω ≃ᵐ Ω) (l : ℕ) (f : Ω → ℂ) (init : Fin l → ℤ) (t : ℤ) :
    cubeCorr θ σ (l + 1) f (Fin.snoc (α := fun _ => ℤ) init t) =
      conj (cubeCorr θ σ l (fun ω => f (intIter σ t ω) * conj (f ω)) init) := by
  unfold cubeCorr
  rw [← integral_conj]
  congr 1; funext ω
  let e : (Fin l → Bool) × Bool ≃ (Fin (l + 1) → Bool) :=
    { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
      invFun := fun η => (Fin.init η, η (Fin.last l))
      left_inv := fun ⟨η, b⟩ => Prod.ext (by ext i; simp [Fin.init]) (by simp)
      right_inv := fun η => Fin.snoc_init_self η }
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_prod_type, map_prod]
  refine Finset.prod_congr rfl fun η _ => ?_
  rw [Fintype.prod_bool]
  simp only [e, Equiv.coe_fn_mk, boolWeight_snoc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [conjPow_conj, map_mul, starRingEnd_self_apply, conjPow_mul, ← conjPow_conj, ← conjPow_succ]
  congr 1
  · simp [intIter_add, add_comm]

private theorem cubeCorr_one {Ω : Type*} [MeasurableSpace Ω]
    (θ : Measure Ω) (σ : Ω ≃ᵐ Ω) (f : Ω → ℂ) (h : Fin 1 → ℤ) :
    cubeCorr θ σ 1 f h = ∫ ω, f ω * conj (f (intIter σ (h 0) ω)) ∂θ := by
  unfold cubeCorr
  congr 1; funext ω
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun η => η 0
      left_inv := fun _ => rfl
      right_inv := fun η => by ext i; fin_cases i; rfl }
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_bool]
  have hw_f : boolWeight (fun _ : Fin 1 => false) = 0 := by unfold boolWeight; simp
  have hw_t : boolWeight (fun _ : Fin 1 => true) = 1 := by unfold boolWeight; simp
  simp only [e, Equiv.coe_fn_mk, hw_f, hw_t, conjPow, Fin.sum_univ_one,
    Bool.false_eq_true, ↓reduceIte, intIter_zero, Nat.zero_mod, Nat.one_mod, one_ne_zero]
  ring

private theorem invariantSigma_eq_invariants {Ω : Type*} [MeasurableSpace Ω] (σ : Ω → Ω) :
    StatLean.TimeSeries.invariantSigma σ = MeasurableSpace.invariants σ := by
  ext s; rfl

private theorem cubeCorr_one_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (θ : Measure Ω) [IsProbabilityMeasure θ] (σ : Ω ≃ᵐ Ω) (hσ : MeasurePreserving σ θ θ)
    (f : Ω → ℂ) (hf : Measurable f) (hfb : ∀ ω, ‖f ω‖ ≤ 1) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
      ∫ ω, f ω * conj (f (intIter σ (h : ℤ) ω)) ∂θ))
      atTop (𝓝 ((uniformityPower θ (intIter σ) 1 f : ℝ) : ℂ)) := by
  have hI_le : MeasurableSpace.invariants (σ : Ω → Ω) ≤ mΩ := invariants_le_ambient (σ : Ω → Ω)
  have hf_int : Integrable f θ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hfb)
  have hre_int : Integrable (fun ω => (f ω).re) θ := Complex.reCLM.integrable_comp hf_int
  have him_int : Integrable (fun ω => (f ω).im) θ := Complex.imCLM.integrable_comp hf_int
  have hB_re := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hσ σ.measurable hre_int
  have hB_im := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hσ σ.measurable him_int
  rw [invariantSigma_eq_invariants] at hB_re hB_im
  have hce_re : (fun ω => ((θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω).re) =ᵐ[θ]
      θ[fun ω => (f ω).re | MeasurableSpace.invariants (σ : Ω → Ω)] :=
    Complex.reCLM.comp_condExp_comm hf_int
  have hce_im : (fun ω => ((θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω).im) =ᵐ[θ]
      θ[fun ω => (f ω).im | MeasurableSpace.invariants (σ : Ω → Ω)] :=
    Complex.imCLM.comp_condExp_comm hf_int
  have hIter : ∀ (h : ℕ) (ω : Ω), intIter σ (h : ℤ) ω = (σ : Ω → Ω)^[h] ω := by
    intro h ω; change (σ.toEquiv ^ (h : ℤ)) ω = (σ : Ω → Ω)^[h] ω
    rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl
  have hB_ae : ∀ᵐ ω ∂θ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => f (intIter σ (h : ℤ) ω)))
      atTop (𝓝 ((θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω)) := by
    filter_upwards [hB_re, hB_im, hce_re, hce_im] with ω hre him hcr hci
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul tendsto_const_nhds (b := Complex.I))
    have hlim : (((θ[fun ω => (f ω).re | MeasurableSpace.invariants (σ : Ω → Ω)]) ω : ℝ) : ℂ) +
        (((θ[fun ω => (f ω).im | MeasurableSpace.invariants (σ : Ω → Ω)]) ω : ℝ) : ℂ) * Complex.I =
        (θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω := by
      rw [← hcr, ← hci, Complex.re_add_im]
    rw [hlim] at h1
    refine h1.congr fun H => ?_
    dsimp only [Function.comp_apply]
    simp only [cesaro, birkhoffAverage, birkhoffSum, smul_eq_mul, hIter]
    push_cast
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun h _ => Complex.re_add_im _
  have hLHS : ∀ H : ℕ, cesaro H (fun h : ℕ => ∫ ω, f ω * conj (f (intIter σ (h : ℤ) ω)) ∂θ) =
      ∫ ω, f ω * conj (cesaro H (fun h : ℕ => f (intIter σ (h : ℤ) ω))) ∂θ := by
    intro H
    simp only [cesaro, map_mul, map_inv₀, map_natCast, map_sum]
    rw [← integral_finsetSum, ← integral_const_mul]
    · congr 1; funext ω; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    · intro h _
      refine (integrable_const (1 : ℝ)).mono'
        (hf.mul (Complex.continuous_conj.measurable.comp
          (hf.comp (measurable_intIter σ (h : ℤ))))).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hfb ω) (hfb _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hdom : Tendsto (fun H : ℕ =>
      ∫ ω, f ω * conj (cesaro H (fun h : ℕ => f (intIter σ (h : ℤ) ω))) ∂θ)
      atTop (𝓝 (∫ ω, f ω * conj ((θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω) ∂θ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro H
      refine (hf.mul (Complex.continuous_conj.measurable.comp ?_)).aestronglyMeasurable
      unfold cesaro
      exact measurable_const.mul (Finset.measurable_sum _ fun h _ =>
        hf.comp (measurable_intIter σ (h : ℤ)))
    · intro H
      refine Eventually.of_forall fun ω => ?_
      rw [norm_mul, Complex.norm_conj]
      refine (mul_le_mul (hfb ω) ?_ (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      unfold cesaro
      by_cases hH : H = 0
      · simp [hH]
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum : ‖∑ n ∈ Finset.range H, f (intIter σ (n : ℤ) ω)‖ ≤ (H : ℝ) := by
          calc ‖∑ n ∈ Finset.range H, f (intIter σ (n : ℤ) ω)‖
              ≤ ∑ n ∈ Finset.range H, ‖f (intIter σ (n : ℤ) ω)‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.range H, (1 : ℝ) := Finset.sum_le_sum fun n _ => hfb _
            _ = (H : ℝ) := by simp
        have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
        rw [inv_mul_le_iff₀ hHp, mul_one]; exact hsum
    · filter_upwards [hB_ae] with ω hω
      exact tendsto_const_nhds.mul ((Complex.continuous_conj.tendsto _).comp hω)
  have hval : ∫ ω, f ω * conj ((θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]) ω) ∂θ =
      ((uniformityPower θ (intIter σ) 1 f : ℝ) : ℂ) := by
    let g := θ[f | MeasurableSpace.invariants (σ : Ω → Ω)]
    have hg_meas : StronglyMeasurable[MeasurableSpace.invariants (σ : Ω → Ω)] g :=
      stronglyMeasurable_condExp
    have hgc_meas : StronglyMeasurable[MeasurableSpace.invariants (σ : Ω → Ω)]
        (fun ω => conj (g ω)) :=
      Complex.continuous_conj.comp_stronglyMeasurable hg_meas
    have hf2 : MemLp f 2 θ :=
      (memLp_top_of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)).mono_exponent le_top
    have hg2 : MemLp g 2 θ := hf2.condExp (by norm_num)
    have hgc2 : MemLp (fun ω => conj (g ω)) 2 θ :=
      hg2.mono (hgc_meas.mono hI_le).aestronglyMeasurable (Eventually.of_forall fun ω => by simp)
    have hfg_int : Integrable (fun ω => f ω * conj (g ω)) θ := hf2.integrable_mul hgc2
    have hgg_int : Integrable (fun ω => g ω * conj (g ω)) θ := hg2.integrable_mul hgc2
    have hproj : ∫ ω, f ω * conj (g ω) ∂θ = ∫ ω, g ω * conj (g ω) ∂θ := by
      have hre_g : StronglyMeasurable[MeasurableSpace.invariants (σ : Ω → Ω)] (fun ω => (g ω).re) :=
        Complex.continuous_re.comp_stronglyMeasurable hg_meas
      have him_g : StronglyMeasurable[MeasurableSpace.invariants (σ : Ω → Ω)] (fun ω => (g ω).im) :=
        Complex.continuous_im.comp_stronglyMeasurable hg_meas
      have hg2_re : MemLp (fun ω => (g ω).re) 2 θ :=
        hg2.mono (hre_g.mono hI_le).aestronglyMeasurable
          (Eventually.of_forall fun ω => by simpa using Complex.abs_re_le_norm (g ω))
      have hg2_im : MemLp (fun ω => (g ω).im) 2 θ :=
        hg2.mono (him_g.mono hI_le).aestronglyMeasurable
          (Eventually.of_forall fun ω => by simpa using Complex.abs_im_le_norm (g ω))
      have hf2_re : MemLp (fun ω => (f ω).re) 2 θ :=
        hf2.mono (Complex.continuous_re.measurable.comp hf).aestronglyMeasurable
          (Eventually.of_forall fun ω => by simpa using Complex.abs_re_le_norm (f ω))
      have hf2_im : MemLp (fun ω => (f ω).im) 2 θ :=
        hf2.mono (Complex.continuous_im.measurable.comp hf).aestronglyMeasurable
          (Eventually.of_forall fun ω => by simpa using Complex.abs_im_le_norm (f ω))
      have hstep : ∀ (u v : Ω → ℝ), MemLp u 2 θ → Integrable u θ →
          StronglyMeasurable[MeasurableSpace.invariants (σ : Ω → Ω)] v → MemLp v 2 θ →
          ∫ ω, u ω * v ω ∂θ = ∫ ω, (θ[u | MeasurableSpace.invariants (σ : Ω → Ω)]) ω * v ω ∂θ := by
        intro u v hu2 hu hv hv2
        rw [← integral_condExp hI_le (f := fun ω => u ω * v ω)]
        exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hv (hu2.integrable_mul hv2) hu)
      have hrr := hstep _ _ hf2_re hre_int hre_g hg2_re
      have hii := hstep _ _ hf2_im him_int him_g hg2_im
      have hir := hstep _ _ hf2_im him_int hre_g hg2_re
      have hri := hstep _ _ hf2_re hre_int him_g hg2_im
      have hrr' : ∫ ω, (f ω).re * (g ω).re ∂θ = ∫ ω, (g ω).re * (g ω).re ∂θ :=
        hrr.trans (integral_congr_ae (by filter_upwards [hce_re] with ω hω; rw [← hω]))
      have hii' : ∫ ω, (f ω).im * (g ω).im ∂θ = ∫ ω, (g ω).im * (g ω).im ∂θ :=
        hii.trans (integral_congr_ae (by filter_upwards [hce_im] with ω hω; rw [← hω]))
      have hir' : ∫ ω, (f ω).im * (g ω).re ∂θ = ∫ ω, (g ω).im * (g ω).re ∂θ :=
        hir.trans (integral_congr_ae (by filter_upwards [hce_im] with ω hω; rw [← hω]))
      have hri' : ∫ ω, (f ω).re * (g ω).im ∂θ = ∫ ω, (g ω).re * (g ω).im ∂θ :=
        hri.trans (integral_congr_ae (by filter_upwards [hce_re] with ω hω; rw [← hω]))
      have hint_mul : ∀ {u v : Ω → ℝ}, MemLp u 2 θ → MemLp v 2 θ →
          Integrable (fun ω => u ω * v ω) θ := fun hu hv => hu.integrable_mul hv
      apply Complex.ext
      · change Complex.reCLM (∫ ω, f ω * conj (g ω) ∂θ) = Complex.reCLM (∫ ω, g ω * conj (g ω) ∂θ)
        rw [← Complex.reCLM.integral_comp_comm hfg_int, ← Complex.reCLM.integral_comp_comm hgg_int]
        have hl : (fun ω => (f ω * conj (g ω)).re) = fun ω => (f ω).re * (g ω).re + (f ω).im * (g ω).im := by
          funext ω; simp [Complex.mul_re]
        have hr : (fun ω => (g ω * conj (g ω)).re) = fun ω => (g ω).re * (g ω).re + (g ω).im * (g ω).im := by
          funext ω; simp [Complex.mul_re]
        change ∫ ω, (f ω * conj (g ω)).re ∂θ = ∫ ω, (g ω * conj (g ω)).re ∂θ
        rw [hl, hr, integral_add (hint_mul hf2_re hg2_re) (hint_mul hf2_im hg2_im),
          integral_add (hint_mul hg2_re hg2_re) (hint_mul hg2_im hg2_im), hrr', hii']
      · change Complex.imCLM (∫ ω, f ω * conj (g ω) ∂θ) = Complex.imCLM (∫ ω, g ω * conj (g ω) ∂θ)
        rw [← Complex.imCLM.integral_comp_comm hfg_int, ← Complex.imCLM.integral_comp_comm hgg_int]
        have hl : (fun ω => (f ω * conj (g ω)).im) = fun ω => (f ω).im * (g ω).re - (f ω).re * (g ω).im := by
          funext ω; simp [Complex.mul_im]; ring
        have hr : (fun ω => (g ω * conj (g ω)).im) = fun ω => (g ω).im * (g ω).re - (g ω).re * (g ω).im := by
          funext ω; simp [Complex.mul_im]; ring
        change ∫ ω, (f ω * conj (g ω)).im ∂θ = ∫ ω, (g ω * conj (g ω)).im ∂θ
        rw [hl, hr, integral_sub (hint_mul hf2_im hg2_re) (hint_mul hf2_re hg2_im),
          integral_sub (hint_mul hg2_im hg2_re) (hint_mul hg2_re hg2_im), hir', hri']
    rw [hproj]
    have hpt : ∀ ω, g ω * conj (g ω) = ((‖g ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have hint_sq : Integrable (fun ω => ‖g ω‖ ^ 2) θ := by
      have heq : (fun ω => ‖g ω‖ ^ 2) = fun ω => (g ω * conj (g ω)).re :=
        funext fun ω => by rw [hpt]; rfl
      rw [heq]
      exact Complex.reCLM.integrable_comp hgg_int
    simp_rw [hpt]
    rw [show (∫ ω, ((‖g ω‖ ^ 2 : ℝ) : ℂ) ∂θ) = ((∫ ω, ‖g ω‖ ^ 2 ∂θ : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hint_sq]
    have h1 : intIter σ 1 = (σ : Ω → Ω) := funext (intIter_one σ)
    unfold uniformityPower
    rw [h1]
    congr 1
    have hlint : eLpNorm g 2 θ = (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂θ) ^ ((1 : ℝ) / 2) := by
      unfold eLpNorm eLpNorm'
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
        (hg_meas.mono hI_le).aestronglyMeasurable]
    have hnn : ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂θ = ENNReal.ofReal (∫ ω, ‖g ω‖ ^ 2 ∂θ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hI0 : 0 ≤ ∫ ω, ‖g ω‖ ^ 2 ∂θ := integral_nonneg fun _ => sq_nonneg _
    rw [hlint, hnn, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI0,
      ← Real.rpow_natCast, ← Real.rpow_mul hI0]
    norm_num
  rw [← hval]
  exact hdom.congr fun H => (hLHS H).symm

private theorem cubeCorr_iteratedCesaroLimit (hPub : PublishedInputs)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (θ : Measure Ω) [IsProbabilityMeasure θ] (σ : Ω ≃ᵐ Ω) (hσ : MeasurePreserving σ θ θ) :
    ∀ (l : ℕ), 1 ≤ l → ∀ (f : Ω → ℂ), Measurable f → (∀ ω, ‖f ω‖ ≤ 1) →
      IteratedCesaroLimit l (cubeCorr θ σ l f) ((uniformityPower θ (intIter σ) l f : ℝ) : ℂ) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ l ih =>
    intro _ f hf hfb
    cases l with
    | zero =>
      refine ⟨fun _ => ((uniformityPower θ (intIter σ) 1 f : ℝ) : ℂ), fun tail => ?_, rfl⟩
      refine (cubeCorr_one_tendsto θ σ hσ f hf hfb).congr fun H => ?_
      unfold cesaro; congr 1
      refine Finset.sum_congr rfl fun h _ => (cubeCorr_one θ σ f (Fin.cons (h : ℤ) tail)).symm
    | succ l' =>
      refine iteratedCesaroLimit_snoc
        (outer := fun t : ℤ => ((uniformityPower θ (intIter σ) (l' + 1)
          (fun ω => f (intIter σ t ω) * conj (f ω)) : ℝ) : ℂ)) ?_ ?_
      · intro t
        let g : Ω → ℂ := fun ω => f (intIter σ t ω) * conj (f ω)
        have hg_m : Measurable g :=
          (hf.comp (measurable_intIter σ t)).mul (Complex.continuous_conj.measurable.comp hf)
        have hg_b : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hstep := iteratedCesaroLimit_conj (ih (Nat.succ_pos l') g hg_m hg_b)
        have hreal : conj ((uniformityPower θ (intIter σ) (l' + 1) g : ℝ) : ℂ) =
            ((uniformityPower θ (intIter σ) (l' + 1) g : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [hreal] at hstep
        have hfun : (fun init => cubeCorr θ σ (l' + 1 + 1) f
            (Fin.snoc (α := fun _ => ℤ) init t)) =
            fun init => conj (cubeCorr θ σ (l' + 1) g init) :=
          funext fun init => cubeCorr_snoc θ σ (l' + 1) f init t
        rw [hfun]
        exact hstep
      · exact hPub.cfh11_onesided_recursion Ω θ σ hσ (l' + 1) (Nat.succ_pos l') f hf hfb

/-- **Display (5.3) (vanishing form)**: derived in Lean from `hPub.hk09_shift_seminorm`
(`[HK09, Def. 2.3, Prop. 2.2, §2.2.2 & (10)–(11)]`), `hPub.cfh11_onesided_recursion`
(`[CFH11, §2.2, (5)–(6)]`), and Birkhoff's ergodic theorem. -/
theorem display_5_3_joint_eq_iterated (hPub : PublishedInputs)
    (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (l : ℕ) (hl : 2 ≤ l)
    (c : (Fin l → ℤ) → ℂ)
    (hc : ∀ h : Fin l → ℤ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Fin l → Bool,
          conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) :
    IteratedCesaroZero l c ↔
      Tendsto (fun H : ℕ => ((H : ℂ) ^ l)⁻¹ *
        ∑ h : Fin l → Fin H, c (fun r => ((h r : ℕ) : ℤ))) atTop (𝓝 0) := by
  obtain ⟨Ω, _, _, θ, _, σ, hσ, f, hf, hfb, hc_eq, hjoint⟩ :=
    hPub.hk09_shift_seminorm a ha l hl c hc
  have hceq : c = cubeCorr θ σ l f := funext hc_eq
  have hiter : IteratedCesaroLimit l c ((uniformityPower θ (intIter σ) l f : ℝ) : ℂ) := by
    rw [hceq]
    exact cubeCorr_iteratedCesaroLimit hPub θ σ hσ l (by omega) f hf hfb
  rw [← iteratedCesaroLimit_zero_iff]
  constructor
  · intro h0
    have hu0 : ((uniformityPower θ (intIter σ) l f : ℝ) : ℂ) = 0 :=
      iteratedCesaroLimit_unique hiter h0
    rwa [hu0] at hjoint
  · intro hj0
    have hu0 : ((uniformityPower θ (intIter σ) l f : ℝ) : ℂ) = 0 :=
      tendsto_nhds_unique hjoint hj0
    rwa [hu0] at hiter

end ReturnTimes
