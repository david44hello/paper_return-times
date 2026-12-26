-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Uniformity
public import ReturnTimesLean.Proofs.Ergodic
public import ReturnTimesLean.Proofs.Torus
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Tactic.Ring

/-! Vanishing of the uniformity power of highest-coordinate characters.
A difference of lag h lowers the highest coordinate in an occupied
block and multiplies its frequency by h. -/

public section

namespace ReturnTimes

open MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace Uniformity

private abbrev Points (V : Finset ℕ) := (v : V) → Fin v.val → UnitAddCircle
variable {V : Finset ℕ}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private noncomputable def S (β : ℕ → ℝ) (h : ℤ) (x : Points V) : Points V :=
  fun v => skewIter v (β v) h (x v)

/-- The change beyond the original translation after h steps. -/
private noncomputable def D (h : ℤ) (t : Points V) : Points V :=
  fun v i => ∑ j : Fin i.val, Ring.choose h (j.val + 1) •
    t v ⟨i.val - (j.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private theorem D_add_proof (h : ℤ) (t u : Points V) :
    D h (t + u) = D h t + D h u := by
  funext v i
  simp only [D, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem shift_add_proof (β : ℕ → ℝ) (h : ℤ) (x t : Points V) :
    S β h (x + t) = S β h x + (D h t + t) := by
  funext v i
  simp only [S, skewIter, D, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

/-- A translation character tracks the dependence on the chosen block v.
For translations supported in this block and zero below j, it is exactly
the frequency m in coordinate j. -/
private def Mode (v : V) (j : Fin v.val) (m : ℤ) (f : Points V → ℂ) : Prop :=
  ∃ χ : Points V → ℂ,
    (∀ x t, f (x + t) = f x * χ t) ∧
    (∀ t u, χ (t + u) = χ t * χ u) ∧
    (∀ t, ‖χ t‖ = 1) ∧
    ∀ t, (∀ w, w ≠ v → t w = 0) → (∀ i, i < j → t v i = 0) →
      χ t = fourier m (t v j)

private theorem mode_diff_proof (β : ℕ → ℝ) (v : V) (j : Fin v.val)
    (hj : 0 < j.val) (m : ℤ) (f : Points V → ℂ) (hf : Mode v j m f) (h : ℤ) :
    Mode v ⟨j.val - 1, by omega⟩ (m * h) (fun x => f (S β h x) * conj (f x)) := by
  obtain ⟨χ, hχ, hadd, hn, htop⟩ := hf
  refine ⟨fun t => χ (D h t), ?_, fun t u => by simp only [D_add_proof, hadd], fun t => hn _, ?_⟩
  · intro x t
    dsimp only
    rw [shift_add_proof, hχ, hadd, hχ, map_mul]
    have hc : χ t * conj (χ t) = 1 := by rw [Complex.mul_conj', hn]; simp
    calc
      _ = f (S β h x) * conj (f x) * χ (D h t) * (χ t * conj (χ t)) := by ring
      _ = _ := by rw [hc, mul_one]
  · intro t hw ht
    have hprev (i : Fin v.val) (hi : i.val < j.val - 1) : t v i = 0 := ht i hi
    have he : D h t v j = h • t v ⟨j.val - 1, by omega⟩ := by
      unfold D
      rw [Fintype.sum_eq_single (⟨0, hj⟩ : Fin j.val)]
      · simp
      · intro a ha
        have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
        rw [hprev _ (by simp only; omega), smul_zero]
    dsimp only
    rw [htop, he, fourier_apply, fourier_apply, mul_smul]
    · intro w hwv
      funext i
      simp [D, hw w hwv]
    · intro i hi
      have hij : i.val < j.val := hi
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hprev _ (by simp only; omega), smul_zero]

private theorem character_mode_proof (k : (v : V) → Fin v.val → ℤ)
    (v : V) (j : Fin v.val) (hmax : ∀ i, j < i → k v i = 0) :
    Mode v j (k v j) (fun x => ∏ w : V, ∏ i, fourier (k w i) (x w i)) := by
  let χ (x : Points V) := ∏ w : V, ∏ i, fourier (k w i) (x w i)
  have hadd (x t : Points V) : χ (x + t) = χ x * χ t := by
    simp only [χ, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
      Finset.prod_mul_distrib]
  refine ⟨χ, hadd, hadd, ?_, ?_⟩
  · intro t
    simp only [χ, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  · intro t hw ht
    unfold χ
    rw [Fintype.prod_eq_single v]
    · rw [Fintype.prod_eq_single j]
      intro i hi
      rcases lt_or_gt_of_ne hi with h | h
      · rw [ht i h, fourier_eval_zero]
      · rw [hmax i h, fourier_zero]
    · intro w h
      simp only [hw w h, Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one]

private theorem mode_integral_proof (v : V) (j : Fin v.val) (m : ℤ) (hm : m ≠ 0)
    (f : Points V → ℂ) (hf : Mode v j m f) : (∫ x, f x) = 0 := by
  classical
  obtain ⟨χ, hχ, _, _, htop⟩ := hf
  let a : UnitAddCircle := ((1 / 2 / (m : ℝ) : ℝ) : UnitAddCircle)
  let t : Points V := Pi.single v (Pi.single j a)
  have hneg : χ t = -1 := by
    rw [htop]
    · have ht : t v j = a := by simp [t]
      rw [ht]
      simpa only [zero_add, fourier_eval_zero] using fourier_add_half_inv_index hm
        (show (0 : ℝ) < 1 from zero_lt_one) 0
    · exact fun w hw => Pi.single_eq_of_ne hw _
    · intro i hi
      simp [t, hi.ne]
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (Points V)) :=
    Measure.pi.isAddHaarMeasure (fun w : V => (volume : Measure (Fin w.val → UnitAddCircle)))
  exact integral_eq_zero_of_add_right_eq_neg (g := t) (fun x => by
    rw [hχ, hneg, mul_neg_one])

private theorem mode_base_proof (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V))
    (v : V) (j : Fin v.val) (m : ℤ) (hm : m ≠ 0) (f : Points V → ℂ)
    (hf : Mode v j m f) : uniformityPower volume (S β) 1 f = 0 := by
  have hS : Ergodic (@S V β 1) volume := by
    have he : @S V β 1 = fun (x : Points V) (v : V) => skewShift v (β v) (x v) := by
      funext x w
      obtain ⟨hzero, hsucc⟩ := skew_shift_iterate_proof w (β w)
      simpa [S, hzero] using hsucc 0 (x w)
    rw [he]
    exact skew_product_ergodic_proof V β hβ
  let μ : Measure (Points V) := volume
  have hI := MeasurableSpace.invariants_le (@S V β 1)
  let g := μ[f | MeasurableSpace.invariants (@S V β 1)]
  have hmeas : Measurable[MeasurableSpace.invariants (@S V β 1)] g :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨c, hc⟩ := hS.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (hmeas.mono hI le_rfl) (MeasurableSpace.comp_eq_of_measurable_invariants hmeas)
  have hc0 : c = 0 := by
    have hi : (∫ x, g x ∂μ) = ∫ x, f x ∂μ := integral_condExp hI
    rw [integral_congr_ae hc] at hi
    have hzero : (∫ x, f x ∂μ) = 0 := mode_integral_proof v j m hm f hf
    rw [hzero] at hi
    simpa [μ, Function.const] using hi
  subst c
  rw [uniformityPower, eLpNorm_congr_ae hc]
  simp

private theorem isolated_lag_proof (G : ℤ → ℝ) (hg : ∀ h, h ≠ 0 → G h = 0) :
    limsup (fun H : ℕ => (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), G h) /
        (2 * (H : ℝ) + 1)) atTop = 0 := by
  have hsum (H : ℕ) : (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), G h) = G 0 :=
    Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr (by omega)) (fun h _ => hg h)
  simp_rw [hsum]
  have ht : Tendsto (fun H : ℕ => 2 * (H : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  exact (tendsto_const_nhds.div_atTop ht).limsup_eq

private theorem mode_uniformity_proof (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V))
    (v : V) (j : Fin v.val) (m : ℤ) (hm : m ≠ 0) (f : Points V → ℂ)
    (hf : Mode v j m f) : uniformityPower volume (S β) (j.val + 1) f = 0 := by
  suffices ∀ l : ℕ, ∀ i : Fin v.val, i.val = l → ∀ a : ℤ, a ≠ 0 →
      ∀ g : Points V → ℂ, Mode v i a g → uniformityPower volume (S β) (l + 1) g = 0 from
    this j.val j rfl m hm f hf
  intro l
  induction l with
  | zero =>
    intro i _ a ha g hg
    exact mode_base_proof β hβ v i a ha g hg
  | succ l ih =>
    intro i hi a ha g hg
    rw [uniformityPower]
    apply isolated_lag_proof
    intro h hh
    exact ih ⟨i.val - 1, by omega⟩ (by simp [hi]) (a * h) (mul_ne_zero ha hh) _
      (mode_diff_proof β v i (by omega) a g hg h)

end Uniformity

/-- A character of highest occupied coordinate r has vanishing r-th
uniformity power under a product of independent skew rotations. -/
theorem skew_character_uniformity_proof (V : Finset ℕ) (β : ℕ → ℝ)
    (hβ : ratFree β (fun v => v ∈ V)) (r : ℕ) (hr : 0 < r)
    (k : (v : V) → Fin (v : ℕ) → ℤ)
    (hmax : ∀ (v : V) (i : Fin (v : ℕ)), r ≤ i.val → k v i = 0)
    (hocc : ∃ (v : V) (i : Fin (v : ℕ)), i.val + 1 = r ∧ k v i ≠ 0) :
    uniformityPower volume
      (fun (h : ℤ) (x : (v : V) → Fin (v : ℕ) → UnitAddCircle) v =>
        skewIter (v : ℕ) (β v) h (x v)) r
      (fun x => ∏ v : V, ∏ i : Fin (v : ℕ), fourier (k v i) (x v i)) = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨v, j, hj, hjne⟩ := hocc
  have htop (i : Fin v.val) (h : j < i) : k v i = 0 :=
    hmax v i (by omega)
  rw [← hj]
  exact Uniformity.mode_uniformity_proof β hβ v j (k v j) hjne _
    (Uniformity.character_mode_proof k v j htop)

end ReturnTimes
