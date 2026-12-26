-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.GenericPhase
public import ReturnTimesLean.Proofs.SkewShiftHaar
public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! Ergodicity by the Fourier coefficients of an invariant indicator. -/

public section

namespace ReturnTimes

open MeasureTheory UnitAddTorus Filter

namespace SkewProduct

private abbrev Blocks (V : Finset ℕ) := (v : V) → Fin v.val → UnitAddCircle
private abbrev Ix (V : Finset ℕ) := (v : V) × Fin v.val
private abbrev Flat (V : Finset ℕ) := UnitAddTorus (Ix V)
private abbrev Freq (V : Finset ℕ) := Ix V → ℤ

variable {V : Finset ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private def separate (V : Finset ℕ) : Flat V →+ Blocks V where
  toFun z v i := z ⟨v, i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def flatten (V : Finset ℕ) : Blocks V →+ Flat V where
  toFun y i := y i.1 i.2
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem separate_mp_proof (V : Finset ℕ) :
    MeasurePreserving (separate V) volume volume := by
  have hc : Continuous (separate V) := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  have hs : Function.Surjective (separate V) := fun y => ⟨flatten V y, rfl⟩
  refine ⟨hc.measurable, ?_⟩
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure (volume : Measure (Flat V))
    (separate V) hc hs
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (Blocks V)) :=
    Measure.pi.isAddHaarMeasure (fun v : V => (volume : Measure (Fin v.val → UnitAddCircle)))
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

private theorem flatten_mp_proof (V : Finset ℕ) :
    MeasurePreserving (flatten V) volume volume := by
  have hc : Continuous (flatten V) :=
    continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)
  refine ⟨hc.measurable, ?_⟩
  rw [← (separate_mp_proof V).map_eq, Measure.map_map hc.measurable
    (separate_mp_proof V).measurable]
  exact Measure.map_id

private noncomputable def action (β : ℕ → ℝ) (y : Blocks V) : Blocks V :=
  fun v => skewShift v (β v) (y v)

private theorem action_mp_proof (V : Finset ℕ) (β : ℕ → ℝ) :
    MeasurePreserving (@action V β) volume volume :=
  volume_preserving_pi fun v : V => (skew_shift_haar_proof v (β v)).2

private noncomputable def flatAction (β : ℕ → ℝ) (z : Flat V) : Flat V :=
  flatten V (action β (separate V z))

private theorem flatAction_mp_proof (V : Finset ℕ) (β : ℕ → ℝ) :
    MeasurePreserving (@flatAction V β) volume volume :=
  (flatten_mp_proof V).comp ((action_mp_proof V β).comp (separate_mp_proof V))

private def firstFreq {d : ℕ} (a : Fin d → ℤ) : ℤ :=
  if h : 0 < d then a ⟨0, h⟩ else 0

private def nextFreq {d : ℕ} (a : Fin d → ℤ) (i : Fin d) : ℤ :=
  if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0

private def step (k : Freq V) (j : Ix V) : ℤ :=
  k j + nextFreq (fun i => k ⟨j.1, i⟩) j.2

private noncomputable def multiplier (β : ℕ → ℝ) (k : Freq V) : ℂ :=
  ∏ v : V, fourier (firstFreq (fun i => k ⟨v, i⟩)) (β v : UnitAddCircle)

private theorem one_block_proof (d : ℕ) (a : Fin d → ℤ) (α : ℝ) (x : Fin d → UnitAddCircle) :
    (∏ i, fourier (a i) (skewShift d α x i)) =
      fourier (firstFreq a) (α : UnitAddCircle) *
        ∏ i, fourier (a i + nextFreq a i) (x i) := by
  let inc (i : Fin d) := if i.val = 0 then (α : UnitAddCircle)
    else x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have h (i : Fin d) :
      fourier (a i) (skewShift d α x i) = fourier (a i) (x i) * fourier (a i) (inc i) := by
    have hadd : skewShift d α x i = x i + inc i := by
      unfold skewShift inc
      split <;> rfl
    rw [hadd, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rfl
  simp_rw [h, fourier_add, Finset.prod_mul_distrib]
  rw [mul_left_comm (fourier (firstFreq a) _)]
  congr 1
  cases d with
  | zero => simp [firstFreq]
  | succ m =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun i => fourier (nextFreq a i) (x i))]
    simp only [firstFreq, Nat.zero_lt_succ, dite_true, inc, Fin.val_zero, ite_true, Fin.val_succ,
      Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nextFreq, Fin.val_last, lt_self_iff_false,
      dite_false, fourier_zero, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.castSucc, i.isLt, Fin.succ]
    rfl

private theorem character_step_proof (β : ℕ → ℝ) (k : Freq V) (z : Flat V) :
    mFourier k (flatAction β z) = multiplier β k * mFourier (step k) z := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_sigma, multiplier,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ =>
    one_block_proof v (fun i => k ⟨v, i⟩) (β v) (separate V z v)

private theorem free_sum_proof {β : ℕ → ℝ} (hβ : ratFree β (fun v => v ∈ V))
    (w : V → ℤ) (hw : ∃ v, w v ≠ 0) (m : ℤ) :
    (∑ v : V, (w v : ℝ) * β v) ≠ (m : ℝ) := by
  let a (v : ℕ) : ℤ := if hv : v ∈ V then w ⟨v, hv⟩ else 0
  let t := V.filter (fun v => a v ≠ 0)
  obtain ⟨v, hv⟩ := hw
  have ht : t.Nonempty := ⟨v.val, Finset.mem_filter.mpr ⟨v.property, by simpa [a] using hv⟩⟩
  have h := hβ t (fun i => (a i : ℚ)) (m : ℚ) ht
    (fun i => Int.cast_ne_zero.mpr (Finset.mem_filter.mp i.property).2)
    (fun i => (Finset.mem_filter.mp i.property).1)
  simp only [Rat.cast_intCast] at h
  have he : (∑ i : t, (a i : ℝ) * β i) = ∑ i : V, (w i : ℝ) * β i := by
    have hm : (∑ i ∈ t, (a i : ℝ) * β i) = ∑ i ∈ V, (a i : ℝ) * β i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hi'
      have hz : a i = 0 := Classical.byContradiction fun hne =>
        hi' (Finset.mem_filter.mpr ⟨hi, hne⟩)
      rw [hz, Int.cast_zero, zero_mul]
    rw [← Finset.sum_attach, ← Finset.sum_attach V] at hm
    refine hm.trans ?_
    change (∑ i : V, (a i : ℝ) * β i) = _
    exact Finset.sum_congr rfl fun i _ => by simp [a]
  rwa [← he]

private theorem multiplier_ne_one_proof {β : ℕ → ℝ} (hβ : ratFree β (fun v => v ∈ V))
    (k : Freq V) (hk : ∃ v : V, firstFreq (fun i => k ⟨v, i⟩) ≠ 0) :
    multiplier β k ≠ 1 := by
  let w (v : V) := firstFreq (fun i => k ⟨v, i⟩)
  have he : multiplier β k =
      Complex.exp (↑(∑ v : V, (w v : ℝ) * β v) * (2 * Real.pi * Complex.I)) := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast]
    dsimp only [w]
    congr 1
    ring
  rw [he]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply free_sum_proof hβ w hk m
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast]
  exact mul_right_cancel₀ hp hm

private theorem orbit_injective_proof (k : Freq V) (v : V) (i : Fin v.val)
    (hi : 0 < i.val) (hne : k ⟨v, i⟩ ≠ 0) :
    Function.Injective (fun n : ℕ => step^[n] k) := by
  let s := Finset.univ.filter fun j : Fin v.val => k ⟨v, j⟩ ≠ 0
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  let j := s.max' ⟨i, his⟩
  have hij : i ≤ j := Finset.le_max' _ _ his
  have hj : 0 < j.val := hi.trans_le hij
  have hjne : k ⟨v, j⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s ⟨i, his⟩)).2
  have hhigh (n : ℕ) (a : Fin v.val) (ha : j ≤ a) : step^[n] k ⟨v, a⟩ = k ⟨v, a⟩ := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', step, ih a ha]
      simp only [nextFreq, add_eq_left]
      split
      next h =>
        let t : Fin v.val := ⟨a.val + 1, h⟩
        have hat : a < t := Nat.lt_succ_self _
        have hjt := ha.trans_lt hat
        rw [ih t hjt.le]
        by_contra hh
        exact hjt.not_ge (Finset.le_max' s t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      next => rfl
  let p : Fin v.val := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hp : p.val + 1 = j.val := Nat.sub_add_cancel hj
  have hlin (n : ℕ) :
      step^[n] k ⟨v, p⟩ = k ⟨v, p⟩ + (n : ℤ) * k ⟨v, j⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', step, ih]
      have hlt : p.val + 1 < v.val := hp.trans_lt j.isLt
      have he : (⟨p.val + 1, hlt⟩ : Fin v.val) = j := Fin.ext hp
      simp only [nextFreq, dite_eq_left hlt, he, hhigh n j le_rfl, Nat.cast_succ]
      ring
  intro m n h
  have he := congrFun h ⟨v, p⟩
  dsimp only at he
  rw [hlin m, hlin n] at he
  exact_mod_cast mul_right_cancel₀ hjne (add_left_cancel he)

private theorem step_fixed_proof (k : Freq V)
    (h : ∀ (v : V) (i : Fin v.val), 0 < i.val → k ⟨v, i⟩ = 0) :
    step k = k := by
  funext j
  rcases j with ⟨v, i⟩
  simp only [step, nextFreq, add_eq_left]
  split
  · exact h v _ (Nat.succ_pos _)
  · rfl

private theorem multiplier_norm_proof (β : ℕ → ℝ) (k : Freq V) :
    ‖multiplier β k‖ = 1 := by
  simp only [multiplier, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

/-- Use the normalization in the Fourier library, which agrees with
ordinary circle volume at period one. -/
private noncomputable def fourierVol (V : Finset ℕ) : Measure (Flat V) :=
  Measure.pi fun _ : Ix V => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem fourierVol_eq_proof (V : Finset ℕ) :
    fourierVol V = volume := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [volume_pi, fourierVol]
  simp_rw [h]

private noncomputable abbrev Hilbert (V : Finset ℕ) := Lp ℂ 2 (fourierVol V)

private theorem coeff_step_proof (β : ℕ → ℝ) (f : Hilbert V)
    (hf : ∀ᵐ x ∂fourierVol V, f (flatAction β x) = f x) (k : Freq V) :
    mFourierCoeff f (-k) = multiplier β k * mFourierCoeff f (-(step k)) := by
  have hT : MeasurePreserving (@flatAction V β) (fourierVol V) (fourierVol V) := by
    rw [fourierVol_eq_proof]
    exact flatAction_mp_proof V β
  have hmeas : AEStronglyMeasurable (fun z : Flat V => mFourier k z * f z)
      ((fourierVol V).map (flatAction β)) := by
    rw [hT.map_eq]
    exact (mFourier k).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have h := integral_map hT.aemeasurable hmeas
  rw [hT.map_eq] at h
  simp only [mFourierCoeff, neg_neg, smul_eq_mul]
  refine h.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with z hz
  rw [hz, character_step_proof, mul_assoc]

private theorem coeff_vanish_proof {β : ℕ → ℝ} (hβ : ratFree β (fun v => v ∈ V))
    (f : Hilbert V) (hf : ∀ᵐ x ∂fourierVol V, f (flatAction β x) = f x)
    (k : Freq V) (hk : k ≠ 0) : mFourierCoeff f (-k) = 0 := by
  by_cases h : ∀ (v : V) (i : Fin v.val), 0 < i.val → k ⟨v, i⟩ = 0
  · have hex : ∃ v : V, firstFreq (fun i => k ⟨v, i⟩) ≠ 0 := by
      by_contra! hall
      apply hk
      funext j
      rcases j with ⟨v, i⟩
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · have hv : 0 < v.val := hi ▸ i.isLt
        have he : i = ⟨0, hv⟩ := Fin.ext hi
        rw [he]
        simpa [firstFreq, hv] using hall v
      · exact h v i hi
    have he := coeff_step_proof β f hf k
    rw [step_fixed_proof k h] at he
    by_contra hne
    exact multiplier_ne_one_proof hβ k hex (mul_right_cancel₀ hne
      (he.symm.trans (one_mul _).symm))
  · push Not at h
    obtain ⟨v, i, hi, hne⟩ := h
    have hinj : Function.Injective (fun n : ℕ => -(step^[n] k)) :=
      neg_injective.comp (orbit_injective_proof k v i hi hne)
    have hs := (hasSum_sq_mFourierCoeff f).summable.comp_injective hinj
    have he (n : ℕ) : ‖mFourierCoeff f (-(step^[n] k))‖ = ‖mFourierCoeff f (-k)‖ := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← ih]
        have hm := congrArg (fun z : ℂ => ‖z‖) (coeff_step_proof β f hf (step^[n] k))
        simpa only [norm_mul, multiplier_norm_proof, one_mul] using hm.symm
    have hc : Summable (fun _ : ℕ => ‖mFourierCoeff f (-k)‖ ^ 2) :=
      hs.congr fun n => congrArg (fun a : ℝ => a ^ 2) (he n)
    have hx : ‖mFourierCoeff f (-k)‖ ^ 2 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hc.tendsto_atTop_zero
    simpa using hx

private theorem indicator_zero_one_proof {β : ℕ → ℝ} (hβ : ratFree β (fun v => v ∈ V))
    (s : Set (Flat V)) (hs : MeasurableSet s) (hinv : flatAction β ⁻¹' s = s) :
    fourierVol V s = 0 ∨ fourierVol V sᶜ = 0 := by
  have hμ : IsProbabilityMeasure (fourierVol V) := by
    rw [fourierVol_eq_proof]
    infer_instance
  have hT : MeasurePreserving (@flatAction V β) (fourierVol V) (fourierVol V) := by
    rw [fourierVol_eq_proof]
    exact flatAction_mp_proof V β
  let f : Hilbert V := indicatorConstLp 2 hs (measure_ne_top (fourierVol V) s) (1 : ℂ)
  have hfi : ⇑f =ᵐ[fourierVol V] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hf : ∀ᵐ x ∂fourierVol V, f (flatAction β x) = f x := by
    filter_upwards [hfi, hT.quasiMeasurePreserving.ae hfi] with x hx htx
    have hmem : flatAction β x ∈ s ↔ x ∈ s := Set.ext_iff.mp hinv x
    rw [hx, htx]
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have hp : (∑' k, ‖mFourierCoeff f k‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 ∂fourierVol V :=
    (hasSum_sq_mFourierCoeff f).tsum_eq
  have hz (k : Freq V) (hk : k ≠ 0) : ‖mFourierCoeff f k‖ ^ 2 = 0 := by
    have h := coeff_vanish_proof hβ f hf (-k) (neg_ne_zero.mpr hk)
    rw [neg_neg] at h
    simp [h]
  have h0 : mFourierCoeff f (0 : Freq V) = ((fourierVol V).real s : ℂ) := by
    change (∫ x, mFourier (-(0 : Freq V)) x • f x ∂fourierVol V) = _
    simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
    rw [integral_congr_ae hfi, integral_indicator_const _ hs, Complex.real_smul, mul_one]
  have hnorm : (∫ x, ‖f x‖ ^ 2 ∂fourierVol V) = (fourierVol V).real s := by
    refine Eq.trans ?_ (integral_indicator_one hs)
    apply integral_congr_ae
    filter_upwards [hfi] with x hx
    by_cases h : x ∈ s <;> simp [hx, h]
  rw [tsum_eq_single 0 hz, h0, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm] at hp
  have hcases : (fourierVol V).real s = 0 ∨ (fourierVol V).real s = 1 := by
    have h : (fourierVol V).real s * ((fourierVol V).real s - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, hp, sub_self]
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
  rcases hcases with h | h
  · exact Or.inl ((measureReal_eq_zero_iff).mp h)
  · right
    apply (measureReal_eq_zero_iff).mp
    rw [probReal_compl_eq_one_sub hs, h, sub_self]

private theorem flat_ergodic_proof {β : ℕ → ℝ} (hβ : ratFree β (fun v => v ∈ V)) :
    Ergodic (@flatAction V β) volume := by
  refine Ergodic.of_preimage_eq (flatAction_mp_proof V β) ?_
  intro s hs hinv
  have h := indicator_zero_one_proof hβ s hs hinv
  rw [fourierVol_eq_proof] at h
  simpa only [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] using h

end SkewProduct

open SkewProduct

/-- Rational independence of the indexed rotation parameters together
with 1 implies ergodicity of the product skew shift. -/
theorem skew_product_ergodic_proof (V : Finset ℕ) (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V)) :
    Ergodic (fun y : (v : V) → Fin (v : ℕ) → UnitAddCircle =>
      fun v => skewShift (v : ℕ) (β v) (y v)) volume :=
  (separate_mp_proof V).ergodic_of_ergodic_semiconj (flat_ergodic_proof hβ)
    (action_mp_proof V β).measurable (fun _ => rfl)

end ReturnTimes
