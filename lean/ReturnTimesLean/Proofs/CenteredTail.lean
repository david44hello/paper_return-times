-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Centered tail bound: if `f = fR + r` with `μ[f|m] = 0` a.e., then
`‖f - (fR - μ[fR|m])‖ ≤ ‖r‖ + μ[‖r‖|m]` a.e. -/

public section

namespace ReturnTimes

open MeasureTheory Filter

-- `hm` is unused by the proof; kept so the binders match the statement verbatim.
set_option linter.unusedVariables false in
theorem centered_tail_proof {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f fR r : Ω → ℂ) (hf : Integrable f μ) (hr : Integrable r μ)
    (hdecomp : f = fR + r) (hcent : μ[f|m] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ‖f x - (fR x - μ[fR|m] x)‖ ≤ ‖r x‖ + μ[fun y => ‖r y‖|m] x := by
  have hfR_eq : fR = f - r := by rw [hdecomp, add_sub_cancel_right]
  have hfR : Integrable fR μ := hfR_eq ▸ hf.sub hr
  have hadd : μ[fR + r|m] =ᵐ[μ] μ[fR|m] + μ[r|m] := condExp_add hfR hr m
  rw [← hdecomp] at hadd
  filter_upwards [hadd, hcent, norm_condExp_le (m := m) (μ := μ) r] with x h1 h2 h3
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
  have hx : f x = fR x + r x := congrFun hdecomp x
  have key : f x - (fR x - μ[fR|m] x) = r x - μ[r|m] x := by
    linear_combination hx - h1 + h2
  rw [key]
  calc ‖r x - μ[r|m] x‖ ≤ ‖r x‖ + ‖μ[r|m] x‖ := norm_sub_le _ _
    _ ≤ ‖r x‖ + μ[fun y => ‖r y‖|m] x := by gcongr

end ReturnTimes
