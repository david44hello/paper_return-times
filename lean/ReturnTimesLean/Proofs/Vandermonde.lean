-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! Integer moments and triangular cancellation of polynomial phases. -/

public section

namespace ReturnTimes

open Matrix

private def powerBlock {n : ℕ} (b : Fin n → ℤ) (s : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => b i ^ (s + j.val)

private theorem powerBlock_det_proof {n : ℕ} {b : Fin n → ℤ}
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) :
    (powerBlock b s).det ≠ 0 := by
  have hm : powerBlock b s = Matrix.of fun i j => b i ^ s * vandermonde b i j := by
    ext i j
    simp only [powerBlock, Matrix.of_apply, vandermonde_apply, pow_add]
  rw [hm, Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hne i))
    (det_vandermonde_ne_zero_iff.mpr hinj)

private theorem cofactor_ne_zero_proof {n : ℕ} {b : Fin (n + 1) → ℤ}
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) (i : Fin (n + 1)) :
    (powerBlock b s).adjugate 0 i ≠ 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hm : (powerBlock b s).submatrix i.succAbove (0 : Fin (n + 1)).succAbove =
      powerBlock (b ∘ i.succAbove) (s + 1) := by
    ext j k
    simp only [Matrix.submatrix_apply, powerBlock, Matrix.of_apply, Fin.zero_succAbove,
      Function.comp_apply, Fin.val_succ, add_assoc, add_comm 1]
  rw [hm]
  exact mul_ne_zero (pow_ne_zero _ (by decide))
    (powerBlock_det_proof (hinj.comp Fin.succAbove_right_injective) (fun j => hne _) _)

/-- For a nonempty tuple of distinct nonzero speeds, kill the intervening
moments using nonzero integer frequencies, preserving both adjacent moments. -/
theorem vandermonde_proof {n : ℕ} (b : Fin n → ℤ) (hn : 0 < n)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0) ∧
      (∀ r : ℕ, s < r → r < s + n → (∑ i, k i * b i ^ r) = 0) ∧
      (∑ i, k i * b i ^ s) ≠ 0 ∧ (∑ i, k i * b i ^ (s + n)) ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let A := powerBlock b s
    let k := A.adjugate 0
    have hfreq : ∀ i, k i ≠ 0 := cofactor_ne_zero_proof hinj hne s
    have hrow (j : Fin (m + 1)) :
        (∑ i, k i * b i ^ (s + j.val)) = if 0 = j then A.det else 0 := by
      change (A.adjugate * A) 0 j = _
      rw [Matrix.adjugate_mul]
      simp [Matrix.one_apply]
    have hmid (r : ℕ) (hlo : s < r) (hhi : r < s + m.succ) :
        (∑ i, k i * b i ^ r) = 0 := by
      let j : Fin (m + 1) := ⟨r - s, by omega⟩
      have hj : (0 : Fin (m + 1)) ≠ j := by
        intro e
        have := congrArg Fin.val e
        simp only [j, Fin.val_zero] at this
        omega
      have he : s + j.val = r := Nat.add_sub_of_le hlo.le
      simpa only [he, ite_eq_right hj] using hrow j
    refine ⟨k, hfreq, hmid, ?_, ?_⟩
    · have hlow : (∑ i, k i * b i ^ s) = A.det := by simpa using hrow 0
      rw [hlow]
      exact powerBlock_det_proof hinj hne s
    · intro htop
      have hzero : k ᵥ* powerBlock b (s + 1) = 0 := by
        funext j
        change (∑ i, k i * b i ^ (s + 1 + j.val)) = 0
        rcases eq_or_lt_of_le (show s + 1 + j.val ≤ s + m.succ by omega) with he | hl
        · rw [he]
          exact htop
        · exact hmid _ (by omega) hl
      have hk := Matrix.eq_zero_of_vecMul_eq_zero (powerBlock_det_proof hinj hne _) hzero
      exact hfreq 0 (congrFun hk 0)

/-! The row for degree v uses the first v − s speeds. -/

theorem prefix_vandermonde_proof {n : ℕ} (b : Fin n → ℤ)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0)
    (s v : ℕ) (hsv : s < v) (hvn : v ≤ s + n) :
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0 ↔ i.val < v - s) ∧
      (∀ r : ℕ, s < r → r < v → (∑ i, k i * b i ^ r) = 0) ∧
      (∑ i, k i * b i ^ s) ≠ 0 ∧ (∑ i, k i * b i ^ v) ≠ 0 := by
  have hw : v - s ≤ n := by omega
  let e := Fin.castLE hw
  have hei : Function.Injective e := Fin.castLE_injective hw
  obtain ⟨a, ha, hm, hl, hu⟩ := vandermonde_proof (b ∘ e) (by omega)
    (hinj.comp hei) (fun i => hne _) s
  let k (i : Fin n) := if h : i.val < v - s then a ⟨i.val, h⟩ else 0
  have he (r : ℕ) :
      (∑ i, k i * b i ^ r) = ∑ j, a j * (b ∘ e) j ^ r := by
    symm
    apply Fintype.sum_of_injective e hei
    · intro i hi
      have hnot : ¬ i.val < v - s := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
      simp [k, hnot]
    · intro j
      simp [k, e]
  rw [Nat.add_sub_of_le hsv.le] at hm hu
  refine ⟨k, ?_, fun r hr hv => (he r).trans (hm r hr hv), ?_, ?_⟩
  · intro i
    by_cases h : i.val < v - s
    · simp [k, h, ha]
    · simp [k, h]
  · rwa [he]
  · rwa [he]

open Polynomial

/-- Each degree of a sum of dilates is scaled by the corresponding integer moment. -/
theorem phase_coeff_proof {n : ℕ} (b k : Fin n → ℤ) (P : ℝ[X]) (r : ℕ) :
    (∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).coeff r =
      (↑(∑ i, k i * b i ^ r) : ℝ) * P.coeff r := by
  rw [finsetSum_coeff, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, comp_C_mul_X_coeff, Int.cast_mul, Int.cast_pow]
  ring

/-- The first block removes the top n − 1 powers. The coefficient at s is
preserved up to a nonzero integer multiple, even for one speed. -/
theorem first_stage_proof {n : ℕ} (b : Fin n → ℤ) (hn : 0 < n)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0) ∧ (∑ i, k i * b i ^ s) ≠ 0 ∧
      ∀ P : ℝ[X], P.natDegree ≤ s + n - 1 →
        (∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).natDegree ≤ s ∧
        ((∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).coeff s ≠ 0 ↔
          P.coeff s ≠ 0) := by
  obtain ⟨k, hk, hm, hl, _⟩ := vandermonde_proof b hn hinj hne s
  refine ⟨k, hk, hl, fun P hp => ⟨?_, ?_⟩⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
    rw [phase_coeff_proof]
    by_cases h : r < s + n
    · rw [hm r hr h, Int.cast_zero, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < r), mul_zero]
  · rw [phase_coeff_proof]
    simp only [ne_eq, mul_eq_zero, Int.cast_eq_zero, hl, false_or]

/-- Choose the integer triangular array before the incoming polynomial is
known. Only its nonzero coefficients above s require a cancelling block.
The lower coefficients of each such block are completely arbitrary. -/
theorem adaptive_stage_proof {n : ℕ} (b : Fin n → ℤ)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : ℕ → Fin n → ℤ,
      (∀ v : ℕ, s < v → v ≤ s + n →
        (∀ i, k v i ≠ 0 ↔ i.val < v - s) ∧
        (∀ r : ℕ, s < r → r < v → (∑ i, k v i * b i ^ r) = 0) ∧
        (∑ i, k v i * b i ^ s) ≠ 0 ∧ (∑ i, k v i * b i ^ v) ≠ 0) ∧
      ∀ (Q : ℝ[X]), Q.natDegree ≤ s + n →
        ∀ P : ℕ → ℝ[X], (∀ v ∈ Q.support.filter (s < ·),
          (P v).natDegree ≤ v ∧
          (P v).coeff v = -Q.coeff v / (↑(∑ i, k v i * b i ^ v) : ℝ)) →
        (Q + ∑ v ∈ Q.support.filter (s < ·),
          ∑ i, C (k v i : ℝ) * (P v).comp (C (b i : ℝ) * X)).natDegree ≤ s := by
  choose! k hk using fun v hsv hvn => prefix_vandermonde_proof b hinj hne s v hsv hvn
  refine ⟨k, hk, fun Q hQ P hP => natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro r hr
  rw [coeff_add, finsetSum_coeff]
  simp_rw [phase_coeff_proof]
  have hle (v : ℕ) (hv : v ∈ Q.support.filter (s < ·)) : v ≤ s + n :=
    (le_natDegree_of_ne_zero (mem_support_iff.mp (Finset.mem_filter.mp hv).1)).trans hQ
  have hoff (v : ℕ) (hv : v ∈ Q.support.filter (s < ·)) (hvr : v ≠ r) :
      (↑(∑ i, k v i * b i ^ r) : ℝ) * (P v).coeff r = 0 := by
    rcases lt_or_gt_of_ne hvr with h | h
    · rw [coeff_eq_zero_of_natDegree_lt ((hP v hv).1.trans_lt h), mul_zero]
    · rw [(hk v (hr.trans h) (hle v hv)).2.1 r hr h, Int.cast_zero, zero_mul]
  by_cases hm : r ∈ Q.support.filter (s < ·)
  · have hnz : (↑(∑ i, k r i * b i ^ r) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (hk r hr (hle r hm)).2.2.2
    rw [Finset.sum_eq_single_of_mem r hm hoff, (hP r hm).2, mul_div_cancel₀ _ hnz,
      add_neg_cancel]
  · have hq : Q.coeff r = 0 := by
      by_contra h
      exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, hr⟩)
    rw [hq, Finset.sum_eq_zero (fun v hv => hoff v hv (by rintro rfl; exact hm hv)), add_zero]

end ReturnTimes
