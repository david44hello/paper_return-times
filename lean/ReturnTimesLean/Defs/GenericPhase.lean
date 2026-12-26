-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.SkewPhase
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace ReturnTimes

/-- Rational independence of 1 and an indexed family. A nontrivial
relation is tested on the finite support of its nonconstant coefficients. -/
def ratFree (u : ℕ → ℝ) (active : ℕ → Prop) : Prop :=
  ∀ (t : Finset ℕ) (w : t → ℚ) (c : ℚ), t.Nonempty →
    (∀ i, w i ≠ 0) → (∀ i : t, active i) →
      (∑ i : t, (w i : ℝ) * u i) ≠ (c : ℝ)

/-- Coordinates for the blocks in a finite set of active dimensions. -/
abbrev PhasePoints (A : Finset ℕ) := (v : A) → Fin v.val → ℝ

/-- Use only the coordinates of the v-dimensional block. -/
noncomputable def phasePoint {A : Finset ℕ} (x : PhasePoints A) (v r : ℕ) : ℝ :=
  if h : v ∈ A ∧ r < v then x ⟨v, h.1⟩ ⟨r, h.2⟩ else 0

open Polynomial

/-- Add the skew phases along each speed, using only the designated blocks. -/
noncomputable def residualPhase {n : ℕ} (b : Fin n → ℤ) (k : ℕ → Fin n → ℤ)
    (A : Finset ℕ) (Q : ℝ[X]) (β : ℕ → ℝ) (x : PhasePoints A) : ℝ[X] :=
  Q + ∑ v ∈ A, ∑ i, C (k v i : ℝ) *
    (skewPhase v (β v) (phasePoint x v)).comp (C (b i : ℝ) * X)

end ReturnTimes
