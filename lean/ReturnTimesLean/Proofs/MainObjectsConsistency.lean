-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.MainObjects
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Joint-consistency witnesses for the paper real-object definitions

Verifies base-case exactness for `Display42At` (display (4.2)) and `IsNilsequenceOfStep`:
1. For every standard invertible system `(X, μ, T)` and `f ∈ L^∞(μ)`, `Display42At μ T 0 f`
   holds unconditionally (`k = 0`: `‖f‖_{U^1} = 0 ↔ E_μ(f | Z_0) = 0`).
2. Constant sequences are `0`-step nilsequences (`IsNilsequenceOfStep 0`).
(Higher-order `Nilrotation` witnesses for `q ≥ 1` are constructed in `NilManifoldRealization.lean`.)
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter

/-- At `k = 0`, display (4.2) holds unconditionally for EVERY standard invertible system `(X, μ, T)`
and every `f ∈ L^∞(μ)`: `uniformityPower μ (intIter T) 1 f = 0 ↔ μ[f | Z_0(T)] =ᵐ[μ] 0`. -/
theorem display42At_zero {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (f : X → ℂ) :
    Display42At μ T 0 f := by
  intro hf
  have h1 : (fun x => intIter T 1 x) = (T : X → X) := funext (intIter_one T)
  simp only [uniformityPower, hostKraFactor, h1]
  have hf2 : MemLp f 2 μ := hf.mono_exponent le_top
  have hle : eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ ≤ eLpNorm f 2 μ :=
    eLpNorm_condExp_le_eLpNorm f (by norm_num)
  have hne : eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf2.eLpNorm_ne_top hle
  constructor
  · intro h0
    have hsq : (eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ).toReal = 0 := by
      nlinarith [sq_nonneg (eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ).toReal]
    have hzero : eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hsq |>.resolve_right hne
    exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).mp hzero
  · intro hae
    have hzero : eLpNorm (μ[f | MeasurableSpace.invariants (T : X → X)]) 2 μ = 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).mpr hae
    simp [hzero]

/-- Constant sequences are `0`-step nilsequences. -/
theorem isNilsequenceOfStep_zero_const (c : ℂ) :
    IsNilsequenceOfStep 0 (fun _ => c) := by
  simp [IsNilsequenceOfStep]

end ReturnTimes
