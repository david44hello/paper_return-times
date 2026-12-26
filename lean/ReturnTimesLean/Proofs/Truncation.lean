-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic

/-! Proof of the truncation limit lemma: if `A` is uniformly approximated (up to `ε R → 0`) by
convergent sequences `B R`, then `A` converges. The proof shows `A` is Cauchy and uses that `ℂ` is
complete. -/

@[expose] public section

namespace ReturnTimes

open Filter Topology

theorem truncation_limit_proof (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (ε : ℕ → ℝ)
    (hB : ∀ R, ∃ L, Tendsto (B R) atTop (𝓝 L))
    (hbound : ∀ R, ∀ δ > 0, ∀ᶠ N in atTop, ‖A N - B R N‖ ≤ ε R + δ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ L, Tendsto A atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro e he
  have he5 : 0 < e / 5 := by positivity
  -- choose a truncation level `R` with `ε R < e/5`
  obtain ⟨R, hR⟩ := (hε.eventually (eventually_lt_nhds he5)).exists
  obtain ⟨L, hL⟩ := hB R
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq (e / 5) he5
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hbound R (e / 5) he5)
  refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
  have h1 := hN₂ m (le_of_max_le_right hm)
  have h2 := hN₂ n (le_of_max_le_right hn)
  have h3 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have h4 := dist_triangle4 (A m) (B R m) (B R n) (A n)
  rw [dist_eq_norm (A m) (B R m), dist_comm (B R n) (A n), dist_eq_norm (A n) (B R n)] at h4
  linarith

end ReturnTimes
