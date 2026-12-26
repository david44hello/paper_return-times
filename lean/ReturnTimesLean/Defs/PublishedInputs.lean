-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.ChallengeDefs
public import ReturnTimesLean.Defs.MainObjects
public import ReturnTimesLean.Defs.Orders

/-!
# Auxiliary proof-level definitions (`OrbitSpace`, `AdmissibleOrbit`, `IteratedCesaroZero`)

Re-exports `PublishedInputs` and all compared statement predicates from `ChallengeDefs.lean`, and
defines proof-internal objects (`OrbitSpace`, `AdmissibleOrbit`, `SubSigma.Le`, `SubSigma.sup`,
`IteratedCesaroZero`) used across Sections 3–6.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexConjugate ENNReal

theorem intIterEquiv_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) (x : X) :
    intIterEquiv T k x = intIter T k x := rfl

theorem measurePreserving_intIterEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (intIterEquiv T k) μ μ :=
  measurePreserving_intIter T hT k

/-- Order on sub-σ-algebras. -/
def SubSigma.Le {Y : Type*} [MeasurableSpace Y] (A B : SubSigma Y) : Prop :=
  A.ms ≤ B.ms

/-- Join of two sub-σ-algebras. -/
def SubSigma.sup {Y : Type*} [MeasurableSpace Y] (A B : SubSigma Y) : SubSigma Y :=
  ⟨A.ms ⊔ B.ms, sup_le A.le B.le⟩

/-- A finite product of compact metric spaces equipped with a product of homeomorphisms and a base
point `z₀`, generating the orbit `z_n = U^n z₀` (`n ∈ ℤ`). -/
structure OrbitSpace where
  r : ℕ
  K : Fin r → Type
  [metric : ∀ i, MetricSpace (K i)]
  [compact : ∀ i, CompactSpace (K i)]
  [borel : ∀ i, MeasurableSpace (K i)]
  [borelEq : ∀ i, BorelSpace (K i)]
  [standard : ∀ i, StandardBorelSpace (K i)]
  U : ∀ i, K i ≃ₜ K i
  z₀ : ∀ i, K i

attribute [instance] OrbitSpace.metric OrbitSpace.compact OrbitSpace.borel OrbitSpace.borelEq
  OrbitSpace.standard

/-- The ambient product space `K_W = ∏_{i < r} K_i`. -/
abbrev OrbitSpace.Space (O : OrbitSpace) : Type := ∀ i : Fin O.r, O.K i

/-- The product homeomorphism `U : K_W ≃ₜ K_W`. -/
def OrbitSpace.homeo (O : OrbitSpace) : O.Space ≃ₜ O.Space :=
  Homeomorph.piCongrRight O.U

/-- The `n`-th orbit point `z_n = U^n z₀` (`n ∈ ℤ`). -/
def OrbitSpace.point (O : OrbitSpace) (n : ℤ) : O.Space :=
  fun i => ((O.U i).toEquiv ^ n) (O.z₀ i)

/-- The `i`-th coordinate homeomorphism raised to power `d` as a `MeasurableEquiv`. -/
def OrbitSpace.coordStep (O : OrbitSpace) (i : Fin O.r) (d : ℤ) : O.K i ≃ᵐ O.K i :=
  intIterEquiv (O.U i).toMeasurableEquiv d

/-- Definition 3.1 (Admissible source orbit): along every arithmetic progression `n ↦ d n + t`
(`d ≥ 1`, `t ∈ ℤ`), the orbit `z_{dn+t}` satisfies properties (a), (b), and (c). -/
def AdmissibleOrbit (O : OrbitSpace) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (t : ℤ),
    let z : ℤ → O.Space := fun n => O.point (d * n + t)
    let Ud : O.Space ≃ᵐ O.Space := intIterEquiv O.homeo.toMeasurableEquiv d
    (∀ (F : C(O.Space, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
      ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (z n))) atTop (𝓝 L)) ∧
    ∃ (mW : Measure O.Space) (_ : IsProbabilityMeasure mW),
      MeasurePreserving Ud mW mW ∧
      (∀ F : C(O.Space, ℂ),
        Tendsto (fun N => cesaro N (fun n : ℕ => F (z n))) atTop (𝓝 (∫ w, F w ∂mW))) ∧
      (∀ (F : C(O.Space, ℂ)) (Y : Type) [MeasurableSpace Y] (ν : Measure Y)
        [IsProbabilityMeasure ν] (S : Y → Y), MeasurePreserving S ν ν →
        ∀ G : Y → ℂ, MemLp G ⊤ ν →
          ∀ᵐ y ∂ν, ∃ L : ℂ,
            Tendsto (fun N => cesaro N (fun n : ℕ => F (z n) * G (S^[n] y))) atTop (𝓝 L)) ∧
      ∃ (D : ∀ i : Fin O.r, SubSigma (O.K i)),
        (∀ i : Fin O.r,
          let μi : Measure (O.K i) := mW.map (fun w => w i)
          haveI : IsProbabilityMeasure μi :=
            ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
          Ergodic (O.coordStep i d) μi ∧
            IsDistalFactor μi (O.coordStep i d) (D i) ∧
            IsRelativelyWeaklyMixing μi (O.coordStep i d) (D i)) ∧
        (let DW : SubSigma O.Space :=
           SubSigma.iSup fun i : Fin O.r =>
             SubSigma.comap (fun w : O.Space => w i) (measurable_pi_apply i) (D i)
         ∀ (ψ : O.Space → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
         ∀ (φ : ∀ i : Fin O.r, O.K i → ℂ),
           (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : O.Space => w i))) →
           ∫ w, ψ w * (∏ i : Fin O.r, φ i (w i)) ∂mW =
           ∫ w, ψ w * (∏ i : Fin O.r,
             ((mW.map (fun w' : O.Space => w' i))[φ i | (D i).ms]) (w i)) ∂mW)

/-- Helper: `l`-fold iterated Cesàro limit of a correlation function `c : (Fin l → ℤ) → ℂ`
equals `0` (`lim_{H_l} E_{h_l < H_l} ... lim_{H_1} E_{h_1 < H_1} c(h_1, ..., h_l) = 0`). -/
def IteratedCesaroZero : ∀ l : ℕ, ((Fin l → ℤ) → ℂ) → Prop
  | 0, c => c Fin.elim0 = 0
  | l + 1, c =>
      ∃ inner : (Fin l → ℤ) → ℂ,
        (∀ tail : Fin l → ℤ,
          Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => c (Fin.cons (h : ℤ) tail)))
            atTop (𝓝 (inner tail))) ∧
        IteratedCesaroZero l inner

end ReturnTimes
