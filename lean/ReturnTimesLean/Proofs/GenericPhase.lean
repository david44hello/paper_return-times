-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.GenericPhase
public import ReturnTimesLean.Proofs.SkewPhase
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Ring

public section

namespace ReturnTimes

open MeasureTheory Polynomial

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private theorem affine_avoid_proof (f : E → ℝ)
    (haff : ∀ (t : ℝ) (x y z : E), f (t • (x - y) + z) = t * (f x - f y) + f z)
    (hvar : ∃ x, f x ≠ f 0) (a : ℝ) : ∀ᵐ x ∂μ, f x ≠ a := by
  let S : AffineSubspace ℝ E := {
    carrier := {x | f x = a}
    smul_vsub_vadd_mem' := by
      intro t x y z hx hy hz
      change f x = a at hx
      change f y = a at hy
      change f z = a at hz
      change f (t • (x - y) + z) = a
      rw [haff, hx, hy, hz, sub_self, mul_zero, zero_add] }
  have hS : S ≠ ⊤ := by
    intro hh
    obtain ⟨x, hx⟩ := hvar
    have hall (y : E) : f y = a := show y ∈ S by rw [hh]; trivial
    exact hx ((hall x).trans (hall 0).symm)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_affineSubspace μ S hS

/-- Triangular variation excludes every nontrivial rational relation off
a countable union of proper affine subspaces. Unchanged coefficients may
form an arbitrary pre-existing rationally independent subfamily. -/
theorem triangular_generic_proof (F : E → ℕ → ℝ) (active fresh : ℕ → Prop)
    (haff : ∀ r (t : ℝ) (x y z : E),
      F (t • (x - y) + z) r = t * (F x r - F y r) + F z r)
    (hbase : ratFree (F 0) (fun r => active r ∧ ¬fresh r))
    (hfix : ∀ r, active r → ¬fresh r → ∀ x, F x r = F 0 r)
    (hvar : ∀ r, active r → fresh r → ∃ x, F x r ≠ F 0 r ∧
      ∀ j, r < j → F x j = F 0 j) :
    ∀ᵐ x ∂μ, ratFree (F x) active := by
  classical
  unfold ratFree
  refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun w => ae_all_iff.mpr fun c => ?_
  by_cases hempty : t.Nonempty
  case neg => exact Filter.Eventually.of_forall fun _ h => (hempty h).elim
  by_cases hw : ∀ i, w i ≠ 0
  case neg => exact Filter.Eventually.of_forall fun _ _ h => (hw h).elim
  by_cases ha : ∀ i : t, active i
  case neg => exact Filter.Eventually.of_forall fun _ _ _ h => (ha h).elim
  let L (x : E) := ∑ i : t, (w i : ℝ) * F x i
  by_cases hf : (t.filter fresh).Nonempty
  · let r := (t.filter fresh).min' hf
    obtain ⟨hr, hfr⟩ := Finset.mem_filter.mp (Finset.min'_mem (t.filter fresh) hf)
    let i : t := ⟨r, hr⟩
    obtain ⟨x, hx, hu⟩ := hvar r (ha i) hfr
    have hdiff : L x ≠ L 0 := by
      rw [Ne, ← sub_eq_zero]
      unfold L
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
      · rw [← mul_sub]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr (hw i)) (sub_ne_zero.mpr hx)
      · intro j hji
        have he : F x j = F 0 j := by
          by_cases hj : fresh j
          · have hle : r ≤ j.val :=
              Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨j.property, hj⟩)
            exact hu j (lt_of_le_of_ne hle fun h => hji (Subtype.ext h.symm))
          · exact hfix _ (ha j) hj x
        rw [he, sub_self]
    have hlin (a : ℝ) (x y z : E) : L (a • (x - y) + z) = a * (L x - L y) + L z := by
      unfold L
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [haff]
      ring
    exact (affine_avoid_proof μ L hlin ⟨x, hdiff⟩ c).mono fun x h _ _ _ => h
  · have hfix' (i : t) : ¬fresh i :=
      fun hi => hf ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hi⟩⟩
    refine Filter.Eventually.of_forall fun x _ _ _ => ?_
    change L x ≠ (c : ℝ)
    have he : L x = L 0 := by
      unfold L
      exact Finset.sum_congr rfl fun i _ => by rw [hfix _ (ha i) (hfix' i) x]
    rw [he]
    exact hbase t w c hempty hw (fun i => ⟨ha i, hfix' i⟩)

end Generic

theorem ratFree_nonzero_proof {u : ℕ → ℝ} {active : ℕ → Prop}
    (h : ratFree u active) {r : ℕ} (hr : active r) : u r ≠ 0 := by
  have hsingle := h {r} (fun _ => 1) 0 (Finset.singleton_nonempty _)
    (fun _ => one_ne_zero) (fun i => by simpa [Finset.mem_singleton.mp i.property] using hr)
  simpa using hsingle

section Perturbation

variable {A : Finset ℕ} {n : ℕ} (b : Fin n → ℤ) (k : ℕ → Fin n → ℤ)
  (Q : ℝ[X]) (β : ℕ → ℝ)

theorem residual_coeff_proof (x : PhasePoints A) (j : ℕ) :
    (residualPhase b k A Q β x).coeff j = Q.coeff j +
      ∑ v ∈ A, (↑(∑ i, k v i * b i ^ j) : ℝ) *
        (skewPhase v (β v) (phasePoint x v)).coeff j := by
  rw [residualPhase, coeff_add, finsetSum_coeff]
  simp_rw [phase_coeff_proof]

private theorem residual_affine_proof (j : ℕ) (a : ℝ) (x y z : PhasePoints A) :
    (residualPhase b k A Q β (a • (x - y) + z)).coeff j =
      a * ((residualPhase b k A Q β x).coeff j - (residualPhase b k A Q β y).coeff j)
        + (residualPhase b k A Q β z).coeff j := by
  have ha (v : ℕ) (hv : v ∈ A) :
      (skewPhase v (β v) (phasePoint (a • (x - y) + z) v)).coeff j =
        a * ((skewPhase v (β v) (phasePoint x v)).coeff j -
          (skewPhase v (β v) (phasePoint y v)).coeff j) +
          (skewPhase v (β v) (phasePoint z v)).coeff j := by
    simp only [skewPhase, coeff_add, finsetSum_coeff, coeff_C_mul,
      add_sub_add_right_eq_sub, ← add_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [phasePoint, dite_eq_left (And.intro hv (Finset.mem_range.mp hr)),
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp only [residual_coeff_proof, add_sub_add_left_eq_sub]
  rw [add_left_comm, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ha v hv]
  ring

private def spike (A : Finset ℕ) (v r : ℕ) : PhasePoints A :=
  fun w i => if w.val = v ∧ i.val = r then 1 else 0

private theorem residual_spike_proof {v r : ℕ} (hv : v ∈ A) (hr : r < v) (j : ℕ) :
    (residualPhase b k A Q β (spike A v r)).coeff j -
    (residualPhase b k A Q β 0).coeff j =
      (↑(∑ i, k v i * b i ^ j) : ℝ) *
        ((1 / (r.factorial : ℝ)) * (descPochhammer ℝ r).coeff j) := by
  have hs (w : ℕ) (hw : w ∈ A) (i : ℕ) (hi : i < w) :
      phasePoint (spike A v r) w i = if w = v ∧ i = r then 1 else 0 := by
    simp [phasePoint, hw, hi, spike]
  have hz (w : ℕ) : phasePoint (0 : PhasePoints A) w = 0 := by
    ext i
    simp [phasePoint]
  simp only [residual_coeff_proof, hz, add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem v hv]
  · rw [← mul_sub]
    congr 1
    simp only [skewPhase, coeff_add, finsetSum_coeff, coeff_C_mul, Pi.zero_apply,
      zero_div, zero_mul, Finset.sum_const_zero, add_sub_add_right_eq_sub, sub_zero]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
    · simp [hs v hv r hr]
    · intro i hi hir
      simp [hs v hv i (Finset.mem_range.mp hi), hir]
  · intro w hw hwv
    have hzero : phasePoint (spike A v r) w = 0 := by
      ext i
      by_cases hi : i < w
      · simp [hs w hw i hi, hwv]
      · simp [phasePoint, hi]
    rw [hzero, sub_self]

end Perturbation

section Independence

variable {A : Finset ℕ} {n : ℕ} (b : Fin n → ℤ) (k : ℕ → Fin n → ℤ)
  (Q : ℝ[X]) (β : ℕ → ℝ)

/-- A coefficient changes with the new point just when some longer block
has nonzero moment at its index. -/
private theorem residual_fixed_proof (r : ℕ)
    (h : ¬∃ v ∈ A, r < v ∧ (∑ i, k v i * b i ^ r) ≠ 0)
    (x : PhasePoints A) :
    (residualPhase b k A Q β x).coeff r = (residualPhase b k A Q β 0).coeff r := by
  rw [residual_coeff_proof, residual_coeff_proof]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rcases lt_trichotomy r v with hrv | rfl | hvr
  · have hz : (∑ i, k v i * b i ^ r) = 0 :=
      Classical.byContradiction fun hh => h ⟨v, hv, hrv, hh⟩
    rw [hz, Int.cast_zero, zero_mul, zero_mul]
  · rw [(skewPhase_data_proof _ _ _).2, (skewPhase_data_proof _ _ _).2]
  · rw [coeff_eq_zero_of_natDegree_lt ((skewPhase_data_proof v (β v) (phasePoint x v)).1.trans_lt hvr),
      coeff_eq_zero_of_natDegree_lt ((skewPhase_data_proof v (β v)
        (phasePoint (0 : PhasePoints A) v)).1.trans_lt hvr)]

private theorem residual_generic_proof (active : ℕ → Prop)
    (hbase : ratFree (residualPhase b k A Q β 0).coeff
      (fun r => active r ∧ ¬∃ v ∈ A, r < v ∧ (∑ i, k v i * b i ^ r) ≠ 0)) :
    ∀ᵐ x : PhasePoints A, ratFree (residualPhase b k A Q β x).coeff active := by
  refine triangular_generic_proof volume (fun x => (residualPhase b k A Q β x).coeff)
    active (fun r => ∃ v ∈ A, r < v ∧ (∑ i, k v i * b i ^ r) ≠ 0)
    (residual_affine_proof b k Q β) hbase
    (fun r _ => residual_fixed_proof b k Q β r) ?_
  rintro r _ ⟨v, hv, hr, hmoment⟩
  refine ⟨spike A v r, sub_ne_zero.mp ?_, fun j hj => sub_eq_zero.mp ?_⟩
  · have ht : (descPochhammer ℝ r).coeff r = 1 := by
      simpa only [← coeff_natDegree, descPochhammer_natDegree] using
        (monic_descPochhammer ℝ r).leadingCoeff
    rw [residual_spike_proof b k Q β hv hr, ht, mul_one]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hmoment)
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  · rw [residual_spike_proof b k Q β hv hr,
      coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree] :
        (descPochhammer ℝ r).natDegree < j), mul_zero, mul_zero]

/-- Rational independence survives every later stage. The surviving orders
include both the old nonzero coefficients and all new nonzero moments. -/
theorem later_generic_proof (s : ℕ) (hA : ∀ v ∈ A, s < v)
    (hQ : ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0)) :
    ∀ᵐ x : PhasePoints A, ratFree (residualPhase b k A Q β x).coeff
      (fun r => 0 < r ∧ r ≤ s ∧ (Q.coeff r ≠ 0 ∨ ∃ v ∈ A, (∑ i, k v i * b i ^ r) ≠ 0)) := by
  apply residual_generic_proof
  intro t w c ht hw ha
  have hz (i : t) (v : ℕ) (hv : v ∈ A) : (∑ j, k v j * b j ^ i.val) = 0 := by
    by_contra h
    exact (ha i).2 ⟨v, hv, (ha i).1.2.1.trans_lt (hA v hv), h⟩
  have he (i : t) : (residualPhase b k A Q β 0).coeff i = Q.coeff i := by
    rw [residual_coeff_proof, Finset.sum_eq_zero (fun v hv => by rw [hz i v hv,
      Int.cast_zero, zero_mul]), add_zero]
  simp_rw [he]
  apply hQ t w c ht hw
  intro i
  refine ⟨(ha i).1.1, (ha i).1.2.2.resolve_right ?_⟩
  rintro ⟨v, hv, hm⟩
  exact hm (hz i v hv)

end Independence

/-- The rational rescaling of active incoming coefficients gives the same
independence for the indexed rotation parameters. -/
theorem rotations_free_proof {Q : ℝ[X]} {β : ℕ → ℝ}
    {s : ℕ} (B : ℕ → ℤ)
    (hQ : ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0))
    (hB : ∀ v ∈ Q.support.filter (s < ·), B v ≠ 0)
    (hβ : ∀ v ∈ Q.support.filter (s < ·),
      β v = -(v.factorial : ℝ) * Q.coeff v / (B v : ℝ)) :
    ratFree β (fun v => v ∈ Q.support.filter (s < ·)) := by
  intro t w c ht hw ha
  let u (i : t) : ℚ := w i * (-(i.val.factorial : ℚ) / (B i : ℚ))
  have hu (i : t) : u i ≠ 0 := mul_ne_zero (hw i)
    (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Int.cast_ne_zero.mpr (hB i (ha i))))
  have hact (i : t) : 0 < i.val ∧ Q.coeff i.val ≠ 0 := by
    obtain ⟨hi, hsi⟩ := Finset.mem_filter.mp (ha i)
    exact ⟨Nat.zero_le s |>.trans_lt hsi, mem_support_iff.mp hi⟩
  have he : (∑ i : t, (w i : ℝ) * β i) = ∑ i : t, (u i : ℝ) * Q.coeff i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ i (ha i)]
    simp only [u, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_intCast]
    ring
  rw [he]
  exact hQ t u c ht hu hact

/-- At the first block, the only potentially active coefficient not
involving a free point coordinate is the rotation term at degree d. -/
theorem first_generic_proof {n : ℕ} (b k : Fin n → ℤ) (s d : ℕ)
    (hsd : s ≤ d) (α : ℝ) (hα : Irrational α) :
    ∀ᵐ x : PhasePoints {d},
      ratFree (residualPhase b (fun _ => k) {d} 0 (fun _ => α) x).coeff
        (fun r => 0 < r ∧ r ≤ s ∧ (∑ i, k i * b i ^ r) ≠ 0) := by
  apply residual_generic_proof
  intro t w c ht hw ha
  have he (i : t) : i.val = d := by
    refine le_antisymm ((ha i).1.2.1.trans hsd) (le_of_not_gt ?_)
    intro hi
    exact (ha i).2 ⟨d, Finset.mem_singleton_self d, hi, (ha i).1.2.2⟩
  obtain ⟨r, hr⟩ := ht
  let i : t := ⟨r, hr⟩
  rw [Fintype.sum_eq_single i]
  · have hM := (ha i).1.2.2
    rw [he i] at hM
    rw [he i, residual_coeff_proof, coeff_zero, zero_add, Finset.sum_singleton,
      (skewPhase_data_proof _ _ _).2]
    have hirr := ((hα.div_natCast (Nat.factorial_ne_zero d)).intCast_mul hM).ratCast_mul (hw i)
    exact fun h => hirr ⟨c, h.symm⟩
  · intro j hj
    exact (hj (Subtype.ext ((he j).trans (he i).symm))).elim

end ReturnTimes
