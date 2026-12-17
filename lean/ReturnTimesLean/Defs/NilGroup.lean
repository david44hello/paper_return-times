-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! Section 6.1, end of the proof of Theorem 6.2.

"Let A be the unipotent linear part of the skew shift R_{q,γ} on ℝ^q, i.e.
(A v)_1 = v_1, (A v)_i = v_i + v_{i-1} for 2 ≤ i ≤ q. The semidirect product Lie group
G := ℝ^q ⋊_A ℤ, (v, k)(w, m) := (v + A^k w, k + m), ..."

Lean index 0 is paper index 1. `ℝ^q` is `Fin q → ℝ`. Mathlib's `SemidirectProduct` is
multiplicative, so `ℝ^q` and `ℤ` enter through `Multiplicative`. -/

@[expose] public section

namespace ReturnTimes

open Multiplicative

/-- Telescoping identity behind the inverse of `A`:
`Σ_{r ≤ n} (-1)^r f(n-r) + Σ_{r < n} (-1)^r f(n-1-r) = f n`. -/
theorem alt_sum_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * f (n - r)) +
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * f (n - 1 - r) = f n := by
  rw [Finset.sum_range_succ']
  have h : ∀ r ∈ Finset.range n,
      (-1 : ℝ) ^ (r + 1) * f (n - (r + 1)) = -((-1 : ℝ) ^ r * f (n - 1 - r)) := by
    intro r _
    rw [pow_succ, show n - (r + 1) = n - 1 - r by omega]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, pow_zero, one_mul, Nat.sub_zero]
  ring

/-- Second telescoping identity (inverse after `A`):
`Σ_{r ≤ n} (-1)^r (F(n-r) + [n-r ≠ 0] F(n-r-1)) = F n`. -/
theorem alt_sum_telescope' (F : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ r * (F (n - r) + if n - r = 0 then 0 else F (n - r - 1)) = F n := by
  have hsplit : ∑ r ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ r * (F (n - r) + if n - r = 0 then 0 else F (n - r - 1)) =
      (∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * F (n - r)) +
        ∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * (if n - r = 0 then 0 else F (n - r - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => mul_add _ _ _
  have hlast : ∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * (if n - r = 0 then 0 else F (n - r - 1)) =
      ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * F (n - 1 - r) := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left rfl, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := Finset.mem_range.mp hr
    rw [ite_eq_right (by omega), show n - r - 1 = n - 1 - r by omega]
  rw [hsplit, hlast, alt_sum_telescope]

/-- Zero extension of `v : Fin q → ℝ` to `ℕ` (proof device only). -/
def extendZero {q : ℕ} (v : Fin q → ℝ) (n : ℕ) : ℝ := if h : n < q then v ⟨n, h⟩ else 0

theorem extendZero_eq {q : ℕ} (v : Fin q → ℝ) {n : ℕ} (h : n < q) :
    v ⟨n, h⟩ = extendZero v n := by
  simp [extendZero, h]

theorem extendZero_val {q : ℕ} (v : Fin q → ℝ) (i : Fin q) : v i = extendZero v i := by
  simp [extendZero, i.isLt]

/-- The paper's `A` on `ℝ^q`: `(A v)_1 = v_1`, `(A v)_i = v_i + v_{i-1}` (`2 ≤ i ≤ q`).
In Lean indices: `(A v) i = v i + (if i = 0 then 0 else v (i-1))`.
Its inverse is given explicitly: `(A⁻¹ v)_i = Σ_{r=0}^{i} (-1)^r v_{i-r}`. -/
noncomputable def skewLinear (q : ℕ) : (Fin q → ℝ) ≃+ (Fin q → ℝ) where
  toFun v i := v i + if (i : ℕ) = 0 then 0 else v ⟨i - 1, by have := i.isLt; omega⟩
  invFun v i := ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ r * v ⟨i - r, by have := i.isLt; omega⟩
  left_inv v := by
    funext i
    simp only [extendZero_eq v]
    exact alt_sum_telescope' (extendZero v) i
  right_inv v := by
    funext i
    simp only [extendZero_eq v]
    by_cases hi : (i : ℕ) = 0
    · rw [ite_eq_left hi, add_zero, hi]
      simp
    · rw [ite_eq_right hi, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
      exact alt_sum_telescope (extendZero v) i
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring

/-- `A − I`, i.e. the shift `v ↦ (0, v_1, …, v_{q-1})`, as an additive endomorphism of `ℝ^q`
(used only to state `G_{j+1} ⊆ (A − I)^j ℝ^q × {0}`). -/
noncomputable def nilShift (q : ℕ) : AddMonoid.End (Fin q → ℝ) :=
  (skewLinear q).toAddMonoidHom - AddMonoidHom.id (Fin q → ℝ)

/-- `A` as a multiplicative automorphism of `Multiplicative ℝ^q`. -/
noncomputable def skewAut (q : ℕ) : MulAut (Multiplicative (Fin q → ℝ)) :=
  AddEquiv.toMultiplicative (skewLinear q)

/-- The action `φ : ℤ → Aut(ℝ^q)`, `φ k = A^k`. -/
noncomputable def skewAction (q : ℕ) : Multiplicative ℤ →* MulAut (Multiplicative (Fin q → ℝ)) :=
  zpowersHom _ (skewAut q)

/-- The paper's `G = ℝ^q ⋊_A ℤ`. -/
abbrev NilG (q : ℕ) : Type :=
  Multiplicative (Fin q → ℝ) ⋊[skewAction q] Multiplicative ℤ

/-- The element `(v, k)` of `G`. -/
noncomputable def NilG.mk {q : ℕ} (v : Fin q → ℝ) (k : ℤ) : NilG q := ⟨ofAdd v, ofAdd k⟩

/-- The paper's multiplication: `(v, k)(w, m) = (v + A^k w, k + m)`. -/
theorem nilG_mul_eq {q : ℕ} (v w : Fin q → ℝ) (k m : ℤ) :
    NilG.mk v k * NilG.mk w m = NilG.mk (v + toAdd ((skewAut q ^ k) (ofAdd w))) (k + m) :=
  rfl

end ReturnTimes
