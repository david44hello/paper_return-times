-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Complex.Exponential

/-! Skew shifts on tori, their iterates, characters, and the nested quantifier order of the
sharpness construction (Theorem 1.3(2) and its proof in Section 6.1). -/

@[expose] public section

namespace ReturnTimes

/-- The skew shift `R_{d,α}(x₁, …, x_d) = (x₁ + α, x₂ + x₁, …, x_d + x_{d-1})` on `𝕋^d = (ℝ/ℤ)^d`.
Lean index `i` is the paper's coordinate `i + 1`. -/
noncomputable def skewShift (d : ℕ) (α : ℝ) (x : Fin d → UnitAddCircle) : Fin d → UnitAddCircle :=
  fun i => if (i : ℕ) = 0 then x i + (α : UnitAddCircle)
    else x i + x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The closed form of the `n`-th iterate (`n ∈ ℤ`) of `R_{d,α}`: coordinate `i` (paper index `i + 1`)
is `x_i + Σ_{r=1}^{i} C(n, r) x_{i-r} + C(n, i+1) α`, with the generalized binomial coefficient
`C(n, r) = Ring.choose n r` for negative `n`. That this is the iterate of `skewShift` is a theorem
(`ReturnTimesLean.skew_shift_iterate`). -/
noncomputable def skewIter (d : ℕ) (α : ℝ) (n : ℤ) (x : Fin d → UnitAddCircle) :
    Fin d → UnitAddCircle :=
  fun i => x i + (∑ r : Fin (i : ℕ), Ring.choose n ((r : ℕ) + 1) •
      x ⟨(i : ℕ) - ((r : ℕ) + 1), lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
    + Ring.choose n ((i : ℕ) + 1) • (α : UnitAddCircle)

/-- The last coordinate `x_d` of a point of `𝕋^d` (`0` when `d = 0`). -/
noncomputable def lastCoord {d : ℕ} (x : Fin d → UnitAddCircle) : UnitAddCircle :=
  if h : 0 < d then x ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

/-- The paper's `𝐞(t) := exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The nested quantifier order of Theorem 1.3(2) after stage 1, at the level of the identity
`u_n ∏ f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`. `w` is the product of the earlier stages along their fixed points.
For a remaining block of size `J` (with `s = q + (sizes of the later blocks)`, `d = J + s`): for its
distinct nonzero speeds `b`, there are tori `𝕋^v` (`v ∈ V ⊆ (s, d]`, `d ∈ V`), rotations `β_v`, and
integer frequencies `l_{v,i}` (with `l_{d,i} ≠ 0`, so each observable has top coordinate index `d`), such
that for EVERY point `y` of `∏_{v ∈ V} 𝕋^v` the observables `f_i(y) = ∏_v 𝐞(l_{v,i} y^{(v)}_v)` under
`T = ∏_v R_{v,β_v}` continue the chain. After the last block, the product times `𝐞(Q(n))` is `1` for a
real polynomial `Q` of degree at most `q` (so `u_n = 𝐞(Q(n))`). -/
noncomputable def ChainCloses (q : ℕ) : List ℕ → (ℤ → ℂ) → Prop
  | [], w => ∃ Q : Polynomial ℝ, Q.natDegree ≤ q ∧ ∀ n : ℤ, e (Q.eval (n : ℝ)) * w n = 1
  | J :: rest, w =>
    ∀ b : Fin J → ℤ, Function.Injective b → (∀ i, b i ≠ 0) →
      ∃ (V : Finset ℕ) (β : ℕ → ℝ) (l : ℕ → Fin J → ℤ),
        (∀ v ∈ V, q + rest.sum < v ∧ v ≤ J + (q + rest.sum)) ∧
        J + (q + rest.sum) ∈ V ∧
        (∀ i, l (J + (q + rest.sum)) i ≠ 0) ∧
        ∀ y : (v : V) → Fin (v : ℕ) → UnitAddCircle,
          ChainCloses q rest (fun n => w n * ∏ i : Fin J, ∏ v : V,
            fourier (l v i) (lastCoord (skewIter (v : ℕ) (β v) (b i * n) (y v))))

end ReturnTimes
