-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.GenericPhase
public import ReturnTimesLean.Defs.Torus

@[expose] public section

namespace ReturnTimes

open MeasureTheory

/-- A chain of skew products with rationally independent rotations.
At each later stage the rotations, dimensions and frequencies are chosen
before the new point. The induction continues for almost every point
with respect to the product of the circle measures. -/
noncomputable def IndependentChain (q : ℕ) : List ℕ → (ℤ → ℂ) → Prop
  | [], w => ∃ Q : Polynomial ℝ, Q.natDegree ≤ q ∧ ∀ n : ℤ, e (Q.eval (n : ℝ)) * w n = 1
  | J :: rest, w =>
    ∀ b : Fin J → ℤ, Function.Injective b → (∀ i, b i ≠ 0) →
      ∃ (V : Finset ℕ) (β : ℕ → ℝ) (l : ℕ → Fin J → ℤ),
        (∀ v ∈ V, q + rest.sum < v ∧ v ≤ J + (q + rest.sum)) ∧
        J + (q + rest.sum) ∈ V ∧
        (∀ i, l (J + (q + rest.sum)) i ≠ 0) ∧ ratFree β (fun v => v ∈ V) ∧
        ∀ᵐ y : (v : V) → Fin (v : ℕ) → UnitAddCircle,
          IndependentChain q rest (fun n => w n * ∏ i : Fin J, ∏ v : V,
            fourier (l v i) (lastCoord (skewIter (v : ℕ) (β v) (b i * n) (y v))))

end ReturnTimes
