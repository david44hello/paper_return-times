-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.SkewPhase
public import ReturnTimesLean.Proofs.Vandermonde


/-! The binomial phases used at each stage and in the final cancellation. -/

public section

namespace ReturnTimes

open Polynomial

private theorem pochhammer_coeff_proof (d : ℕ) :
    (descPochhammer ℝ d).coeff d = 1 := by
  simpa only [← coeff_natDegree, descPochhammer_natDegree] using
    (monic_descPochhammer ℝ d).leadingCoeff

/-- The top coefficient is prescribed independently of all point coordinates. -/
theorem skewPhase_data_proof (d : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    (skewPhase d α x).natDegree ≤ d ∧
    (skewPhase d α x).coeff d = α / (d.factorial : ℝ) := by
  have hlow (r : ℕ) (hr : d ≤ r) :
      (∑ j ∈ Finset.range d, C (x j / (j.factorial : ℝ)) * descPochhammer ℝ j).coeff r = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]
    exact (Finset.mem_range.mp hj).trans_le hr
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
    rw [skewPhase, coeff_add, hlow r hr.le, coeff_C_mul, coeff_eq_zero_of_natDegree_lt,
      mul_zero, zero_add]
    rwa [descPochhammer_natDegree]
  · rw [skewPhase, coeff_add, hlow d le_rfl, coeff_C_mul, pochhammer_coeff_proof, mul_one, zero_add]

/-- The last cancelling phase can be written in the binomial basis, including
at order zero. -/
theorem skewPhase_realization_proof (q : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ q) :
    ∃ (γ : ℝ) (z : ℕ → ℝ), skewPhase q γ z = Q := by
  induction q generalizing Q with
  | zero =>
    refine ⟨Q.coeff 0, 0, ?_⟩
    simpa [skewPhase] using
      (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)).symm
  | succ q ih =>
    let R := Q - C (Q.coeff (q+1)) * descPochhammer ℝ (q+1)
    have hr : R.natDegree ≤ q := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hqr => ?_
      dsimp only [R]
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (show q+1 ≤ r by omega) with he | h
      · rw [← he, pochhammer_coeff_proof, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h),
          coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℝ (q+1)), mul_zero, sub_zero]
        rwa [descPochhammer_natDegree]
    obtain ⟨β, y, hy⟩ := ih R hr
    let z (r : ℕ) := if r = q then β else y r
    refine ⟨Q.coeff (q+1) * ((q+1).factorial : ℝ), z, ?_⟩
    have hc : ((q+1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hs : (∑ r ∈ Finset.range q, C (z r / (r.factorial : ℝ)) * descPochhammer ℝ r) =
        ∑ r ∈ Finset.range q, C (y r / (r.factorial : ℝ)) * descPochhammer ℝ r := by
      exact Finset.sum_congr rfl fun r hr => by simp [z, (Finset.mem_range.mp hr).ne]
    rw [skewPhase, Finset.sum_range_succ, hs, show z q = β by simp [z],
      mul_div_cancel_right₀ _ hc]
    change skewPhase q β y + _ = Q
    rw [hy]
    exact sub_add_cancel _ _

/-- At any later stage a single triangular choice of integer frequencies
works for every incoming phase. Only the rotations depend on that phase,
and the resulting drop in degree holds for every new point. -/
theorem adaptive_skew_proof {n : ℕ} (b : Fin n → ℤ)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : ℕ → Fin n → ℤ,
      (∀ v : ℕ, s < v → v ≤ s + n →
        (∀ i, k v i ≠ 0 ↔ i.val < v - s) ∧
        (∀ r : ℕ, s < r → r < v → (∑ i, k v i * b i ^ r) = 0) ∧
        (∑ i, k v i * b i ^ s) ≠ 0 ∧ (∑ i, k v i * b i ^ v) ≠ 0) ∧
      ∀ (Q : ℝ[X]), Q.natDegree ≤ s + n →
        ∃ β : ℕ → ℝ, (∀ v ∈ Q.support.filter (s < ·),
          β v = -(v.factorial : ℝ) * Q.coeff v / (↑(∑ i, k v i * b i ^ v) : ℝ) ∧
            β v ≠ 0) ∧
        ∀ y : ℕ → ℕ → ℝ, (Q + ∑ v ∈ Q.support.filter (s < ·),
          ∑ i, C (k v i : ℝ) * (skewPhase v (β v) (y v)).comp
            (C (b i : ℝ) * X)).natDegree ≤ s := by
  obtain ⟨k, hk, hdrop⟩ := adaptive_stage_proof b hinj hne s
  let β (Q : ℝ[X]) (v : ℕ) :=
    -(v.factorial : ℝ) * Q.coeff v / (↑(∑ i, k v i * b i ^ v) : ℝ)
  refine ⟨k, hk, fun Q hQ => ⟨β Q, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨hsupp, hsv⟩ := Finset.mem_filter.mp hv
    have hvq := mem_support_iff.mp hsupp
    have hle := (le_natDegree_of_ne_zero hvq).trans hQ
    exact ⟨rfl, div_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v))) hvq)
      (Int.cast_ne_zero.mpr (hk v hsv hle).2.2.2)⟩
  · intro y
    refine hdrop Q hQ (fun v => skewPhase v (β Q v) (y v)) fun v _ => ?_
    obtain ⟨hdeg, hcoeff⟩ := skewPhase_data_proof v (β Q v) (y v)
    refine ⟨hdeg, hcoeff.trans ?_⟩
    have hc : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
    dsimp only [β]
    rw [div_right_comm, neg_mul, neg_div, mul_div_cancel_left₀ _ hc, neg_div]

/-- Induction for an arbitrary finite list of further block lengths. -/
theorem adaptive_tail_proof (q : ℕ) (ns : List ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ q + ns.sum) : adaptiveTail q ns Q := by
  induction ns generalizing Q with
  | nil =>
    rw [adaptiveTail]
    obtain ⟨γ, z, hz⟩ := skewPhase_realization_proof q (-Q) (by simpa using hQ)
    exact ⟨γ, z, by rw [hz, add_neg_cancel]⟩
  | cons n ns ih =>
    rw [adaptiveTail]
    intro b hinj hne
    have hb : Q.natDegree ≤ q + ns.sum + n := by
      rw [List.sum_cons] at hQ
      omega
    obtain ⟨k, hk, hd⟩ := adaptive_skew_proof b hinj hne (q + ns.sum)
    obtain ⟨β, hβ, hres⟩ := hd Q hb
    refine ⟨k, β, ?_, fun y => ⟨hres y, ih _ (hres y)⟩⟩
    intro v hv
    obtain ⟨hsupp, hsv⟩ := Finset.mem_filter.mp hv
    have hle := (le_natDegree_of_ne_zero (mem_support_iff.mp hsupp)).trans hb
    obtain ⟨hf, _, hlo, hhi⟩ := hk v hsv hle
    exact ⟨hf, hlo, hhi, hβ v hv⟩

/-- Arbitrary finite chains of polynomial phases. The first block has
dimension s + n − 1, where s includes the final step and all later lengths.
The later choices work for every point, with no independence hypothesis. -/
theorem polynomial_chain_proof {n : ℕ} (b : Fin n → ℤ) (hn : 0 < n)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (q : ℕ) (ns : List ℕ) :
    let s := q + ns.sum
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0) ∧ (∑ i, k i * b i ^ s) ≠ 0 ∧
      ∀ (α : ℝ) (x : ℕ → ℝ),
        let Q := ∑ i, C (k i : ℝ) *
          (skewPhase (s + n - 1) α x).comp (C (b i : ℝ) * X)
        Q.natDegree ≤ s ∧ adaptiveTail q ns Q := by
  obtain ⟨k, hk, hlo, h⟩ := first_stage_proof b hn hinj hne (q + ns.sum)
  refine ⟨k, hk, hlo, fun α x => ?_⟩
  have hQ := (h _ (skewPhase_data_proof _ α x).1).1
  exact ⟨hQ, adaptive_tail_proof q ns _ hQ⟩

end ReturnTimes
