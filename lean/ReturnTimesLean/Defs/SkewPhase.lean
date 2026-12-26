-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Basic.Real.Basic

/-! The polynomial phase in the simultaneous sharpness construction. -/

@[expose] public section

namespace ReturnTimes

open Polynomial

/-- For dimension d > 0, x r denotes the point's coordinate numbered d − r,
for 0 ≤ r < d. The rotation parameter α is the coefficient of the last
binomial polynomial. In dimension zero this denotes the constant α. -/
noncomputable def skewPhase (d : ℕ) (α : ℝ) (x : ℕ → ℝ) : ℝ[X] :=
  (∑ r ∈ Finset.range d, C (x r / (r.factorial : ℝ)) * descPochhammer ℝ r) +
    C (α / (d.factorial : ℝ)) * descPochhammer ℝ d

/-- Polynomial cancellation after the first stage. Each subsequent block
chooses its speeds after the preceding phase Q is fixed. The frequencies
and rotations are then chosen before the new point y. Only active degrees
of Q are used. At the end a single binomial phase cancels the remainder. -/
def adaptiveTail (q : ℕ) : List ℕ → ℝ[X] → Prop
  | [], Q => ∃ (γ : ℝ) (z : ℕ → ℝ), Q + skewPhase q γ z = 0
  | n :: ns, Q =>
    let s := q + ns.sum
    ∀ b : Fin n → ℤ, Function.Injective b → (∀ i, b i ≠ 0) →
      ∃ (k : ℕ → Fin n → ℤ) (β : ℕ → ℝ),
        (∀ v ∈ Q.support.filter (s < ·),
          (∀ i, k v i ≠ 0 ↔ i.val < v - s) ∧
          (∑ i, k v i * b i ^ s) ≠ 0 ∧
          (∑ i, k v i * b i ^ v) ≠ 0 ∧
          β v = -(v.factorial : ℝ) * Q.coeff v / (↑(∑ i, k v i * b i ^ v) : ℝ) ∧
          β v ≠ 0) ∧
        ∀ y : ℕ → ℕ → ℝ,
          let R := Q + ∑ v ∈ Q.support.filter (s < ·),
            ∑ i, C (k v i : ℝ) * (skewPhase v (β v) (y v)).comp (C (b i : ℝ) * X)
          R.natDegree ≤ s ∧ adaptiveTail q ns R

end ReturnTimes
