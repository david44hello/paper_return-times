-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Torus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Section 6.1: the skew shift `R_{d,α}` is a bijection of `𝕋^d` preserving Haar measure.

Bijectivity: injectivity by induction on the coordinate index; surjectivity by building the preimage
coordinate by coordinate (`x₀ = y₀ - α`, `x_{n+1} = y_{n+1} - x_n`).
Measure preservation: `R_{d,α} x = c + A x` with `A` a continuous surjective additive endomorphism of the
compact group `𝕋^d`; the image of Haar probability under `A` is again a Haar probability measure, hence equal
to it (uniqueness of Haar probability), and translation by `c` preserves Haar measure. -/

@[expose] public section

namespace ReturnTimes

open MeasureTheory

/-- Coordinates of the preimage of `y` under `R_{d,α}` (with `a = α`), built recursively:
`x₀ = y₀ - a`, `x_{n+1} = y_{n+1} - x_n`. -/
private noncomputable def skewPre (y : ℕ → UnitAddCircle) (a : UnitAddCircle) : ℕ → UnitAddCircle
  | 0 => y 0 - a
  | n + 1 => y (n + 1) - skewPre y a n

private theorem skewShift_injective (d : ℕ) (α : ℝ) : Function.Injective (skewShift d α) := by
  intro x y hxy
  have key : ∀ n : ℕ, ∀ i : Fin d, (i : ℕ) = n → x i = y i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have h := congrFun hxy i
      simp only [skewShift, hi, ↓reduceIte] at h
      exact add_right_cancel h
    | succ n ih =>
      intro i hi
      have h := congrFun hxy i
      have hne : (i : ℕ) ≠ 0 := by omega
      simp only [skewShift, hne, ↓reduceIte] at h
      rw [ih ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        (by show (i : ℕ) - 1 = n; omega)] at h
      exact add_right_cancel h
  funext i
  exact key _ i rfl

private theorem skewShift_surjective (d : ℕ) (α : ℝ) : Function.Surjective (skewShift d α) := by
  intro y
  let y' : ℕ → UnitAddCircle := fun n => if h : n < d then y ⟨n, h⟩ else 0
  refine ⟨fun i => skewPre y' (α : UnitAddCircle) i, ?_⟩
  funext i
  rcases i with ⟨n, hn⟩
  cases n with
  | zero => simp [skewShift, skewPre, y', hn]
  | succ n => simp [skewShift, skewPre, y', hn]

/-- The additive part `A` of `R_{d,α}`: `(Ax)₀ = x₀`, `(Ax)_i = x_i + x_{i-1}` for `i ≥ 1`. -/
private noncomputable def skewLin (d : ℕ) :
    (Fin d → UnitAddCircle) →+ (Fin d → UnitAddCircle) where
  toFun x := fun i => if (i : ℕ) = 0 then x i
    else x i + x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    by_cases h : (i : ℕ) = 0
    · simp [h]
    · simp only [h, ↓reduceIte, Pi.add_apply]
      abel

private theorem skewLin_apply (d : ℕ) (x : Fin d → UnitAddCircle) (i : Fin d) :
    skewLin d x i = if (i : ℕ) = 0 then x i
      else x i + x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := rfl

/-- The translation part `c` of `R_{d,α}`: `α` in coordinate `0`, zero elsewhere. -/
private noncomputable def skewConst (d : ℕ) (α : ℝ) : Fin d → UnitAddCircle :=
  fun i => if (i : ℕ) = 0 then (α : UnitAddCircle) else 0

private theorem skewShift_eq (d : ℕ) (α : ℝ) :
    skewShift d α = fun x => skewConst d α + skewLin d x := by
  funext x i
  by_cases h : (i : ℕ) = 0
  · simp [skewShift, skewConst, skewLin_apply, h, add_comm]
  · simp [skewShift, skewConst, skewLin_apply, h]

private theorem skewLin_continuous (d : ℕ) : Continuous (skewLin d) := by
  refine continuous_pi fun i => ?_
  simp only [skewLin_apply]
  split_ifs
  · exact continuous_apply i
  · exact (continuous_apply i).add (continuous_apply _)

private theorem skewLin_surjective (d : ℕ) : Function.Surjective (skewLin d) := by
  intro y
  obtain ⟨x, hx⟩ := skewShift_surjective d 0 (skewConst d 0 + y)
  refine ⟨x, ?_⟩
  rw [skewShift_eq] at hx
  exact add_left_cancel hx

private theorem skewLin_map_volume (d : ℕ) :
    Measure.map (skewLin d) (volume : Measure (Fin d → UnitAddCircle)) = volume := by
  have hc := skewLin_continuous d
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := by
    rw [volume_pi]
    infer_instance
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    (volume : Measure (Fin d → UnitAddCircle)) (skewLin d) hc (skewLin_surjective d)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Section 6.1: `R_{d,α}` is invertible and preserves Haar measure on `𝕋^d`. -/
theorem skew_shift_haar_proof (d : ℕ) (α : ℝ) :
    Function.Bijective (skewShift d α) ∧ MeasurePreserving (skewShift d α) volume volume := by
  refine ⟨⟨skewShift_injective d α, skewShift_surjective d α⟩, ?_⟩
  rw [skewShift_eq]
  exact (measurePreserving_add_left volume (skewConst d α)).comp
    ⟨(skewLin_continuous d).measurable, skewLin_map_volume d⟩

end ReturnTimes
