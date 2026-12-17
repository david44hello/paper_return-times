-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Orders
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Proofs of the order formulas of Theorem 1.3 (`orders_formula`) and the worked examples
(`orders_examples`). -/

@[expose] public section

namespace ReturnTimes

/-- Peeling off the bottom endpoint: `Σ_{r=m}^M J_r = J_m + Σ_{r=m+1}^M J_r`. -/
private theorem sum_Icc_eq_add_sum_Ioc (J : ℕ → ℕ) {m M : ℕ} (hmM : m ≤ M) :
    ∑ r ∈ Finset.Icc m M, J r = J m + ∑ r ∈ Finset.Ioc m M, J r := by
  rw [Finset.Icc_eq_cons_Ioc hmM, Finset.sum_cons]

/-- `s_m` as a list sum over `[m+1, …, M]`. -/
private theorem sOrder_eq_list_sum (q M : ℕ) (J : ℕ → ℕ) (m : ℕ) :
    sOrder q M J m = q + ((List.range' (m + 1) (M - m)).map J).sum := by
  have hset : Finset.Ioc m M = (List.range' (m + 1) (M - m)).toFinset := by
    ext x
    simp only [Finset.mem_Ioc, List.mem_toFinset, List.mem_range'_1]
    omega
  rw [sOrder, hset, List.sum_toFinset _ List.nodup_range']

theorem orders_formula_proof (q M : ℕ) (J : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M)
    (_hJ : ∀ r, 1 ≤ r → r ≤ M → 1 ≤ J r) :
    dOrder q M J m = q + ∑ r ∈ Finset.Icc m M, J r - (if m = 1 then 1 else 0) ∧
    (2 ≤ m → sOrder q M J (m - 1) = dOrder q M J m) ∧
    sOrder q M J m = q + ((List.range' (m + 1) (M - m)).map J).sum := by
  refine ⟨?_, fun h2 => ?_, sOrder_eq_list_sum q M J m⟩
  · rw [dOrder, sOrder, sum_Icc_eq_add_sum_Ioc J hmM]
    congr 1
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : k + 1 ≠ 1 := by omega
    have hset : Finset.Ioc k M = Finset.Icc (k + 1) M := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [Nat.add_sub_cancel, dOrder, sOrder, sOrder, hset, sum_Icc_eq_add_sum_Ioc J hmM]
    simp only [hk, ite_false, Nat.sub_zero]
    omega

theorem orders_examples_proof :
    (∀ J K : ℕ, 1 ≤ J → 1 ≤ K →
      dOrder 0 2 (fun r => if r = 1 then J else K) 1 = J + K - 1 ∧
      dOrder 0 2 (fun r => if r = 1 then J else K) 2 = K) ∧
    (∀ M m : ℕ, 1 ≤ m → m ≤ M →
      dOrder 0 M (fun _ => 1) m = M - m + 1 - (if m = 1 then 1 else 0)) ∧
    ((List.range 4).map (fun i => dOrder 2 4 (fun r => [0, 3, 2, 3, 2].getD r 0) (i + 1)) =
      [11, 9, 7, 4]) ∧
    ((List.range 4).map (fun i => dOrder 0 4 (fun r => [0, 3, 2, 3, 2].getD r 0) (i + 1)) =
      [9, 7, 5, 2]) := by
  refine ⟨fun J K _ _ => ⟨?_, ?_⟩, fun M m _ hmM => ?_, by decide, by decide⟩
  · simp [dOrder, sOrder, Nat.Ioc_succ_singleton]
  · simp [dOrder, sOrder]
  · simp only [dOrder, sOrder, Finset.sum_const, Nat.card_Ioc, Nat.nsmul_eq_mul, mul_one,
      zero_add]
    congr 1
    omega

end ReturnTimes
