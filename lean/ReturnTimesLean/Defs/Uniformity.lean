-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Torus
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter
open scoped ComplexConjugate

/-- Display (4.1), c = 1, for bounded complex observables on a probability space.
Here S h denotes the integer powers of the transformation. At order r ≥ 1
we store the power ‖f‖_{U^r}^{2^r}, so the recursion is exactly the limsup
of the symmetric averages of the preceding powers. Order zero is unused. -/
noncomputable def uniformityPower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : ℤ → X → X) : ℕ → (X → ℂ) → ℝ
  | 0, _ => 0
  | 1, f => (eLpNorm (μ[f | MeasurableSpace.invariants (S 1)]) 2 μ).toReal ^ 2
  | l + 2, f => limsup (fun H : ℕ =>
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        uniformityPower μ S (l + 1) (fun x => f (S h x) * conj (f x))) /
        (2 * (H : ℝ) + 1)) atTop

end ReturnTimes
