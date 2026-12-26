-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Canonical definitions for the seven compared main statements

All real mathematical objects and typed published-input interfaces appearing in the seven main
theorems (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`,
`theorem_1_3_part2`, `corollary_1_4_part1`, `corollary_1_4_part2`), consolidated in one module in
the exact order mirrored by `RegistryChallenge.lean`.
-/

@[expose] public section

set_option warn.classDefReducibility false

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexConjugate ENNReal Manifold ProbabilityTheory

/-! ### 1. Cesàro averages, skew shifts, and uniformity seminorms -/

/-- `𝔼_{n<N} c_n := (1/N) Σ_{n=0}^{N-1} c_n`. -/
def cesaro {𝕜 : Type*} [DivisionRing 𝕜] (N : ℕ) (c : ℕ → 𝕜) : 𝕜 :=
  (N : 𝕜)⁻¹ * ∑ n ∈ Finset.range N, c n

/-- The skew shift `R_{d,α}(x₁, …, x_d) = (x₁ + α, x₂ + x₁, …, x_d + x_{d-1})` on `𝕋^d = (ℝ/ℤ)^d`. -/
noncomputable def skewShift (d : ℕ) (α : ℝ) (x : Fin d → UnitAddCircle) : Fin d → UnitAddCircle :=
  fun i => if (i : ℕ) = 0 then x i + (α : UnitAddCircle)
    else x i + x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Display (4.1), `c = 1`: uniformity seminorm power `‖f‖_{U^r}^{2^r}` (`r ≥ 1`). -/
noncomputable def uniformityPower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : ℤ → X → X) : ℕ → (X → ℂ) → ℝ
  | 0, _ => 0
  | 1, f => (eLpNorm (μ[f | MeasurableSpace.invariants (S 1)]) 2 μ).toReal ^ 2
  | l + 2, f => limsup (fun H : ℕ =>
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        uniformityPower μ S (l + 1) (fun x => f (S h x) * conj (f x))) /
        (2 * (H : ℝ) + 1)) atTop

/-! ### 2. Orbit iteration -/

/-- Integer iterate `T^k` of an invertible measurable transformation `T : X ≃ᵐ X`. -/
def intIter {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) (x : X) : X :=
  (T.toEquiv ^ k) x

theorem intIter_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    intIter T 0 x = x := by simp [intIter]

theorem intIter_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    intIter T 1 x = T x := by simp [intIter]

theorem intIter_add {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (a b : ℤ) (x : X) :
    intIter T (a + b) x = intIter T a (intIter T b x) := by simp [intIter, zpow_add]

theorem measurable_intIter {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) :
    Measurable (intIter T k) := by
  induction k using Int.induction_on with
  | zero =>
    have h0 : intIter T 0 = id := funext (intIter_zero T)
    rw [h0]; exact measurable_id
  | succ n ih =>
    have h : intIter T (↑n + 1) = T ∘ intIter T ↑n := by
      funext x; rw [add_comm, intIter_add, intIter_one]; rfl
    rw [h]; exact T.measurable.comp ih
  | pred n ih =>
    have h : intIter T (-(↑n : ℤ) - 1) = T.symm ∘ intIter T (-(↑n : ℤ)) := by
      funext x
      rw [show -(↑n : ℤ) - 1 = (-1) + (-(↑n : ℤ)) by ring, intIter_add]
      simp [intIter]
    rw [h]; exact T.symm.measurable.comp ih

/-- General orbit step `T^k x` for a possibly non-invertible measurable map `T : X → X`. -/
noncomputable def orbitStep {X : Type*} [MeasurableSpace X] (T : X → X) (k : ℤ) (x : X) : X :=
  open scoped Classical in
  if _hk : 0 ≤ k then T^[k.toNat] x
  else if h : ∃ e : X ≃ᵐ X, (e : X → X) = T then
    (Classical.choose h).symm^[(-k).toNat] x
  else x

/-! ### 3. Host–Kra cube measures and Host–Kra factors `Z_k(T)` -/

/-- The `k`-dimensional Boolean cube `{0, 1}^k`. -/
abbrev Cube (k : ℕ) : Type := Fin k → Bool

theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Relative independent square `ν ×_{m} ν` of a probability measure `ν` over a sub-σ-algebra `m`. -/
noncomputable def relIndepSquare {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (m : MeasurableSpace Y) (hm : m ≤ mY) :
    @Measure (Y × Y) (mY.prod mY) :=
  let κ : @Kernel Y Y m mY := @condExpKernel Y mY _ ν _ m
  (κ ×ₖ κ) ∘ₘ (ν.trim hm)

theorem relIndepSquare_isProbabilityMeasure {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [hν : IsProbabilityMeasure ν]
    (m : MeasurableSpace Y) (hm : m ≤ mY) :
    @IsProbabilityMeasure (Y × Y) (mY.prod mY) (@relIndepSquare Y mY _ ν hν m hm) := by
  unfold relIndepSquare
  have hfin : @IsFiniteMeasure Y mY ν := ⟨by rw [@measure_univ Y mY ν hν]; exact ENNReal.one_lt_top⟩
  let κ : @Kernel Y Y m mY := @condExpKernel Y mY _ ν hfin m
  let μ' : @Measure Y m := @Measure.trim Y m mY ν hm
  have hμ' : @IsProbabilityMeasure Y m μ' := ⟨by
    change (@Measure.trim Y m mY ν hm) Set.univ = 1
    rw [trim_measurableSet_eq hm (@MeasurableSet.univ Y m), @measure_univ Y mY ν hν]⟩
  have hκ : @IsMarkovKernel Y Y m mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y m mY _ ν hfin
  refine ⟨?_⟩
  change ((κ ×ₖ κ) ∘ₘ μ') Set.univ = 1
  rw [Measure.bind_apply (@MeasurableSet.univ (Y × Y) (mY.prod mY)) (Kernel.aemeasurable _)]
  have h1 : ∀ y : Y, (κ ×ₖ κ) y Set.univ = 1 := fun y => by
    have : @IsProbabilityMeasure Y mY (κ y) := hκ.isProbabilityMeasure y
    have : @SFinite Y mY (κ y) := inferInstance
    rw [Kernel.prod_apply, ← Set.univ_prod_univ,
      @Measure.prod_prod Y Y mY mY (κ y) (κ y) _ Set.univ Set.univ,
      @measure_univ Y mY (κ y) _, one_mul]
  simp_rw [h1]; rw [lintegral_const, one_mul]; exact @measure_univ Y m μ' hμ'

/-- The diagonal action `T^{[k]}` on `X^{{0,1}^k}`. -/
def cubeShift {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℕ) :
    (Cube k → X) ≃ᵐ (Cube k → X) :=
  MeasurableEquiv.piCongrRight (fun _ => T)

/-- Splitting `X^{{0,1}^{k+1}}` into opposite `k`-faces `X^{{0,1}^k} × X^{{0,1}^k}`. -/
def cubeSplitEquiv (X : Type*) [MeasurableSpace X] (k : ℕ) :
    ((Cube k → X) × (Cube k → X)) ≃ᵐ (Cube (k + 1) → X) where
  toFun := fun p v => if v 0 then p.2 (v ∘ Fin.succ) else p.1 (v ∘ Fin.succ)
  invFun := fun c => (fun v => c (Fin.cons false v), fun v => c (Fin.cons true v))
  left_inv := by rintro ⟨c₀, c₁⟩; ext v <;> simp [Function.comp_def]
  right_inv := by
    intro c; funext v; cases h : v 0 with
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte]; congr 1; funext i
      exact Fin.cases (by simp [h]) (fun j => by simp) i
    | true =>
      simp only [h, ↓reduceIte]; congr 1; funext i
      exact Fin.cases (by simp [h]) (fun j => by simp) i
  measurable_toFun := by
    refine Measurable.of_eval fun v => ?_
    change Measurable fun p : (Cube k → X) × (Cube k → X) =>
      if v 0 then p.2 (v ∘ Fin.succ) else p.1 (v ∘ Fin.succ)
    cases v 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (measurable_pi_apply (v ∘ Fin.succ)).comp measurable_fst
    · simp only [↓reduceIte]
      exact (measurable_pi_apply (v ∘ Fin.succ)).comp measurable_snd
  measurable_invFun := Measurable.prodMk
    (Measurable.of_eval fun v => measurable_pi_apply (Fin.cons (α := fun _ => Bool) false v))
    (Measurable.of_eval fun v => measurable_pi_apply (Fin.cons (α := fun _ => Bool) true v))

theorem invariants_le_ambient {Y : Type*} [mY : MeasurableSpace Y] (S : Y → Y) :
    MeasurableSpace.invariants S ≤ mY := fun _ hs => hs.1

/-- Inductive construction of Host–Kra cube measures `μ^{[k]}` (`[HK05, §3]`, `[CFH11, §2.2]`). -/
noncomputable def cubeMeasurePair {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) :
    ∀ k : ℕ, { ν : Measure (Cube k → X) // IsProbabilityMeasure ν }
  | 0 =>
    let f : X → (Cube 0 → X) := fun x _ => x
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
    ⟨μ.map f, isProb_map hf⟩
  | k + 1 =>
    let prev := cubeMeasurePair μ T k
    letI : IsProbabilityMeasure prev.1 := prev.2
    let sq : Measure ((Cube k → X) × (Cube k → X)) :=
      relIndepSquare prev.1
        (MeasurableSpace.invariants (cubeShift T k : (Cube k → X) → (Cube k → X)))
        (invariants_le_ambient _)
    haveI : IsProbabilityMeasure sq :=
      relIndepSquare_isProbabilityMeasure prev.1
        (MeasurableSpace.invariants (cubeShift T k : (Cube k → X) → (Cube k → X)))
        (invariants_le_ambient _)
    let e := cubeSplitEquiv X k
    ⟨sq.map e, isProb_map e.measurable⟩

/-- The `k`-th Host–Kra cube measure `μ^{[k]}` on `X^{{0,1}^k}`. -/
noncomputable def cubeMeasure {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (k : ℕ) :
    Measure (Cube k → X) :=
  (cubeMeasurePair μ T k).1

instance cubeMeasure_isProbabilityMeasure {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (k : ℕ) :
    IsProbabilityMeasure (cubeMeasure μ T k) :=
  (cubeMeasurePair μ T k).2

/-- The σ-algebra `ℱ_n^*` generated by all non-origin vertices `v ≠ 0^n` of the `n`-cube. -/
def faceSigma (X : Type*) [MeasurableSpace X] (n : ℕ) : MeasurableSpace (Cube n → X) :=
  MeasurableSpace.comap
    (fun (c : Cube n → X) (v : {u : Cube n // u ≠ fun _ => false}) => c v.1) inferInstance

/-- The `k`-th Host–Kra factor `Z_k(T)` (`[HK05, §4.2]`, `[CFH11, §2.2]`). -/
noncomputable def hostKraFactor {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : ℕ → MeasurableSpace X
  | 0 => MeasurableSpace.invariants (T : X → X)
  | k + 1 =>
    let μc := cubeMeasure μ T (k + 2)
    let π₀ : (Cube (k + 2) → X) → X := fun c => c (fun _ => false)
    { MeasurableSet' := fun A =>
        MeasurableSet A ∧ ∃ B : Set (Cube (k + 2) → X),
          MeasurableSet[faceSigma X (k + 2)] B ∧ μc (symmDiff (π₀ ⁻¹' A) B) = 0
      measurableSet_empty :=
        ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ (faceSigma X (k + 2)), by simp⟩
      measurableSet_compl := fun A ⟨hA, B, hB, h0⟩ => by
        refine ⟨hA.compl, Bᶜ, hB.compl, ?_⟩
        have hsd : symmDiff (π₀ ⁻¹' Aᶜ) Bᶜ = symmDiff (π₀ ⁻¹' A) B := by ext c; simp [symmDiff]; tauto
        rw [hsd]; exact h0
      measurableSet_iUnion := fun f hf =>
        ⟨MeasurableSet.iUnion fun n => (hf n).1,
          ⟨⋃ n, Classical.choose (hf n).2,
            MeasurableSet.iUnion fun n => (Classical.choose_spec (hf n).2).1,
            measure_mono_null (fun c hc =>
              match hc with
              | Or.inl ⟨h1, h2⟩ =>
                let ⟨n, hn⟩ := Set.mem_iUnion.mp (by rw [← Set.preimage_iUnion]; exact h1)
                Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hn, fun hb => h2 (Set.mem_iUnion.mpr ⟨n, hb⟩)⟩⟩
              | Or.inr ⟨h1, h2⟩ =>
                let ⟨n, hn⟩ := Set.mem_iUnion.mp h1
                Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun ha => h2 (by rw [Set.preimage_iUnion]; exact Set.mem_iUnion.mpr ⟨n, ha⟩)⟩⟩)
            (measure_iUnion_null fun n => (Classical.choose_spec (hf n).2).2)⟩⟩ }

/-- The join `Z_∞(T) := ⋁_{k ≥ 0} Z_k(T)` of all Host–Kra factors. -/
noncomputable def hostKraInfFactor {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) : MeasurableSpace X :=
  ⨆ k : ℕ, hostKraFactor μ T k

/-- General (possibly non-standard) Host–Kra factor `Z_K(S)` (§1.1, p. 4). -/
noncomputable def hostKraFactorGeneral {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (K : ℕ) : MeasurableSpace Y :=
  ⨆ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (R : Z ≃ᵐ Z)
    (π : Y → Z) (hπ : Measurable π) (_ : ∀ y, π (S y) = R (π y)),
    letI : IsProbabilityMeasure (ν.map π) := isProb_map hπ
    MeasurableSpace.comap π (hostKraFactor (ν.map π) R K)

/-- Display (4.1): modified uniformity seminorm power `‖f‖_{U^l(T, c)}^{2^l}` (`[ZK18, Def. 2.1]`). -/
noncomputable def uniformityPowerMod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) (c : ℤ) : ℕ → (X → ℂ) → ℝ
  | 0, _ => 0
  | 1, f => (eLpNorm (μ[f | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal ^ 2
  | l + 2, f => limsup (fun H : ℕ =>
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        uniformityPowerMod μ T c (l + 1) (fun x => f (intIter T h x) * conj (f x))) /
        (2 * (H : ℝ) + 1)) atTop

/-! ### 4. `q`-step nilmanifolds and nilsequences (`[HK09, Definition 1.2]`) -/

open scoped ContDiff in
/-- A `q`-step nilmanifold `G / Γ` with translating element `g ∈ G`. -/
structure Nilrotation (q : ℕ) where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dimension : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  step_le : (⊤ : Subgroup G).lowerCentralSeries q = ⊥
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G

attribute [instance] Nilrotation.norm Nilrotation.space Nilrotation.dimension
  Nilrotation.group Nilrotation.top Nilrotation.hausdorff Nilrotation.secondCountable
  Nilrotation.charts Nilrotation.lie Nilrotation.discrete Nilrotation.cocompact

/-- A `q`-step basic nilsequence (`q ≥ 1`, `[HK09, Definition 1.2]`). -/
def IsBasicNilsequence (q : ℕ) (u : ℤ → ℂ) : Prop :=
  1 ≤ q ∧ ∃ (M : Nilrotation q) (ψ : C(M.G ⧸ M.Γ, ℂ)),
    ∀ n : ℤ, u n = ψ (QuotientGroup.mk (M.g ^ n))

/-- A `q`-step nilsequence (`q ≥ 0`, `[HK09, Definition 1.2]`, §1.1). -/
def IsNilsequenceOfStep (q : ℕ) (u : ℤ → ℂ) : Prop :=
  if q = 0 then ∃ c : ℂ, ∀ n : ℤ, u n = c
  else ∀ ε : ℝ, 0 < ε → ∃ v : ℤ → ℂ, IsBasicNilsequence q v ∧ ∀ n : ℤ, ‖u n - v n‖ < ε

/-- A nilsequence is a `q`-step nilsequence for some `q ≥ 0`. -/
def IsNilsequence (u : ℤ → ℂ) : Prop := ∃ q : ℕ, IsNilsequenceOfStep q u

/-! ### 5. Display (4.2) and sharpness predicate for Theorem 1.3(2) -/

/-- Display (4.2) at `(X, μ, T, k, f)`: `‖f‖_{U^{k+1}(T)} = 0 ↔ E_μ(f | Z_k(T)) = 0`. -/
def Display42At {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (k : ℕ) (f : X → ℂ) : Prop :=
  MemLp f ⊤ μ → (uniformityPower μ (intIter T) (k + 1) f = 0 ↔ μ[f | hostKraFactor μ T k] =ᵐ[μ] 0)

/-- Published input `[CFH11, (10)]` & `[HK05, Lem. 4.3, (11)]` (display (4.2)). -/
def HK05_CFH11_Display42 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ → ∀ (k : ℕ) (f : X → ℂ), Display42At μ T k f

/-- Nested quantifier predicate for stages `2, …, M` of Theorem 1.3(2). -/
def SharpnessChain (q : ℕ) : List ℕ → (ℤ → ℂ) → Prop
  | [], w =>
      ∃ u : ℤ → ℂ, IsNilsequenceOfStep q u ∧
        (q = 0 → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n : ℤ, u n = c) ∧ ∀ n : ℤ, u n * w n = 1
  | J :: tail, w =>
      ∀ a : Fin J → ℤ, Function.Injective a → (∀ j, a j ≠ 0) →
        ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
          (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : X ≃ᵐ X),
          MeasurePreserving T μ μ ∧ Ergodic T μ ∧
          ∃ f : Fin J → X → ℂ, (∀ j, Measurable (f j)) ∧ (∀ j x, ‖f j x‖ = 1) ∧
            (∀ j, μ[f j | hostKraFactor μ T (J + (q + tail.sum) - 1)] =ᵐ[μ] 0) ∧
            ∀ᵐ x ∂μ, SharpnessChain q tail
              (fun n => w n * ∏ j : Fin J, f j (intIter T (a j * n) x))

/-! ### 6. Sub-σ-algebras, distal towers, nested predicates, and `PublishedInputs` -/

/-- The `k`-th iterate `T^k` of an invertible measurable map `T : X ≃ᵐ X`. -/
def intIterEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) : X ≃ᵐ X where
  toEquiv := T.toEquiv ^ k
  measurable_toFun := measurable_intIter T k
  measurable_invFun := by
    have hinv : ((T.toEquiv ^ k).symm : X → X) = intIter T (-k) := by
      funext x; change ((T.toEquiv ^ k)⁻¹ : Equiv.Perm X) x = (T.toEquiv ^ (-k)) x; rw [zpow_neg]
    rw [hinv]; exact measurable_intIter T (-k)

/-- Speed admissibility: arbitrary integers if invertible, nonnegative integers otherwise. -/
def SpeedsAdmissible {X : Type*} [MeasurableSpace X] (T : X → X) {J : ℕ} (a : Fin J → ℤ) : Prop :=
  (∀ j, 0 ≤ a j) ∨ ∃ e : X ≃ᵐ X, (e : X → X) = T

/-- Conjugate `z` iff `n` is odd (`𝕮^n z`). -/
def conjPow (n : ℕ) (z : ℂ) : ℂ := if n % 2 = 0 then z else conj z

/-- Count the number of `true` coordinates in `ω : Fin l → Bool`. -/
def boolWeight {l : ℕ} (ω : Fin l → Bool) : ℕ :=
  (Finset.univ.filter fun r => ω r = true).card

/-- A sub-σ-algebra of a measurable space `(Y, mY)`. -/
structure SubSigma (Y : Type*) [mY : MeasurableSpace Y] where
  ms : MeasurableSpace Y
  le : ms ≤ mY

def SubSigma.bot (Y : Type*) [MeasurableSpace Y] : SubSigma Y := ⟨⊥, bot_le⟩
def SubSigma.top (Y : Type*) [mY : MeasurableSpace Y] : SubSigma Y := ⟨mY, le_rfl⟩
def SubSigma.iSup {Y : Type*} [MeasurableSpace Y] {ι : Sort*} (F : ι → SubSigma Y) : SubSigma Y :=
  ⟨⨆ i, (F i).ms, iSup_le fun i => (F i).le⟩
def SubSigma.comap {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (π : Y → Z) (hπ : Measurable π) (B : SubSigma Z) : SubSigma Y :=
  ⟨MeasurableSpace.comap π B.ms, (MeasurableSpace.comap_mono B.le).trans hπ.comap_le⟩

/-- Invariant factor `S⁻¹(A) = A`. -/
def IsInvFactor {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) (A : SubSigma Y) : Prop :=
  MeasurableSpace.comap S A.ms = A.ms

/-- Relative weak mixing of `(Y, ν, S)` over `A` (Appendix A & `[GHWXZ26, §2.3]`). -/
def IsRelativelyWeaklyMixing {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (A : SubSigma Y) : Prop :=
  IsInvFactor S A ∧
    ∀ H : Y × Y → ℂ, MemLp H 2 (relIndepSquare ν A.ms A.le) →
      (fun p => H (S p.1, S p.2)) =ᵐ[relIndepSquare ν A.ms A.le] H →
      ∃ g : Y → ℂ, Measurable[A.ms] g ∧ H =ᵐ[relIndepSquare ν A.ms A.le] (fun p => g p.1)

/-- `S`-invariant `L^∞(A)`-submodule `M ⊆ L^2(B, ν)` of finite fiber rank (§4.2 & Appendix A). -/
def IsFiniteRankModule {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (S : Y ≃ᵐ Y)
    (A B : SubSigma Y) (M : Set (Y → ℂ)) : Prop :=
  IsInvFactor S A ∧ IsInvFactor S B ∧ A.ms ≤ B.ms ∧
    (∀ f ∈ M, AEStronglyMeasurable[B.ms] f ν ∧ MemLp f 2 ν) ∧
    (∀ f ∈ M, (f ∘ S) ∈ M ∧ (f ∘ S.symm) ∈ M) ∧
    (∀ f g, f ∈ M → g ∈ M → (fun y => f y + g y) ∈ M) ∧
    (∀ c f, Measurable[A.ms] c → MemLp c ⊤ ν → f ∈ M → (fun y => c y * f y) ∈ M) ∧
    ∃ (d : ℕ) (e : Fin d → Y → ℂ), (∀ r, e r ∈ M) ∧
      ∀ f ∈ M, ∃ c : Fin d → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
        f =ᵐ[ν] (fun y => ∑ r : Fin d, c r y * e r y)

/-- Compact extension `B → A` (§4.2). -/
def IsCompactExtension {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (S : Y ≃ᵐ Y)
    (A B : SubSigma Y) : Prop :=
  IsInvFactor S A ∧ IsInvFactor S B ∧ A.ms ≤ B.ms ∧
    ∀ f : Y → ℂ, AEStronglyMeasurable[B.ms] f ν → MemLp f 2 ν → ∀ ε : ℝ, 0 < ε →
      ∃ (M : Set (Y → ℂ)) (g : Y → ℂ), IsFiniteRankModule ν S A B M ∧ g ∈ M ∧
        (eLpNorm (f - g) 2 ν).toReal < ε

/-- Countable transfinite tower of compact extensions over a base factor `A₀`. -/
inductive IsDistalOver {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (S : Y ≃ᵐ Y)
    (A₀ : SubSigma Y) : SubSigma Y → Prop
  | base : IsInvFactor S A₀ → IsDistalOver ν S A₀ A₀
  | compact {A B : SubSigma Y} :
      IsDistalOver ν S A₀ A → IsCompactExtension ν S A B → IsDistalOver ν S A₀ B
  | limit {F : ℕ → SubSigma Y} :
      (∀ n, (F n).ms ≤ (F (n + 1)).ms) → (∀ n, IsDistalOver ν S A₀ (F n)) →
        IsDistalOver ν S A₀ (SubSigma.iSup F)

/-- Distal factor over the trivial factor `⊥`. -/
def IsDistalFactor {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (S : Y ≃ᵐ Y)
    (D : SubSigma Y) : Prop :=
  IsDistalOver ν S (SubSigma.bot Y) D

/-- Maximal distal factor `D(Y, S)` (Lemma A.1). -/
def IsMaximalDistalFactor {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (D : SubSigma Y) : Prop :=
  IsDistalFactor ν S D ∧ IsRelativelyWeaklyMixing ν S D

/-- Nested quantifier predicate for Theorem 1.2 on the complete Hölder range `∑ 1/p ≤ 1`. -/
def IteratedReturnTimes : List ℕ → ENNReal → (ℕ → ℂ) → Prop
  | [], _, w =>
      ∀ u : ℤ → ℂ, IsNilsequence u →
        ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * w n)) atTop (𝓝 L)
  | J :: rest, budget, w =>
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : X → X), MeasurePreserving T μ μ →
        ∀ (a : Fin J → ℤ), SpeedsAdmissible T a →
        ∀ (p : Fin J → ENNReal), (∀ j, 1 ≤ p j) → (∑ j : Fin J, (p j)⁻¹) ≤ budget →
        ∀ (f : Fin J → X → ℂ), (∀ j, MemLp (f j) (p j) μ) →
          ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
            ∀ x ∈ X', IteratedReturnTimes rest (budget - ∑ j : Fin J, (p j)⁻¹)
              (fun n => w n * ∏ j : Fin J, f j (orbitStep T (a j * n) x))

/-- Nested quantifier predicate for Theorem 1.3(1) across chains of `M ≥ 2` standard systems. -/
def IteratedHKVanish (q : ℕ) : Bool → Bool → List ℕ → ENNReal → (ℕ → ℂ) → Prop
  | _, vanished, [], _, w =>
      vanished = true →
        ∀ u : ℤ → ℂ, IsNilsequenceOfStep q u →
          Tendsto (fun N => cesaro N (fun n : ℕ => u n * w n)) atTop (𝓝 0)
  | isFirst, vanished, J :: rest, budget, w =>
      let d : ℕ := J + (q + rest.sum) - if isFirst then 1 else 0
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ (a : Fin J → ℤ), Function.Injective a → (∀ j, a j ≠ 0) →
        ∀ (p : Fin J → ENNReal), (∀ j, 1 ≤ p j) → (∑ j : Fin J, (p j)⁻¹) ≤ budget →
        ∀ (f : Fin J → X → ℂ), (∀ j, MemLp (f j) (p j) μ) →
          ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
            ∀ x ∈ X', ∀ (hit : Bool),
              (hit = true → ∃ j : Fin J, μ[f j | hostKraFactor μ T d] =ᵐ[μ] 0) →
              IteratedHKVanish q false (vanished || hit) rest (budget - ∑ j : Fin J, (p j)⁻¹)
                (fun n => w n * ∏ j : Fin J, f j (intIter T (a j * n) x))

/-- BFKO orthogonality condition `(⊥)` of `[ZK14, p. 2]` along `{0, ..., N-1}`. -/
def SatisfiesBFKO (a : ℤ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ L : ℕ, 1 ≤ L ∧ ∀ R : ℕ, L ≤ R →
      1 - ε ≤ liminf (fun H : ℕ =>
        cesaro H (fun h : ℕ =>
          if ∀ N : ℕ, L ≤ N → N ≤ R →
              ‖cesaro N (fun n : ℕ => a n * conj (a (n + h)))‖ < δ
          then (1 : ℝ) else 0)) atTop

/-- Typed `Prop` record collecting the external published theorems cited by the paper (`[HK05]`,
`[CFH11]`, `[HK09]`, `[ZK14]`, `[ZK18]`, `[GHWXZ26]`). No main theorem is assumed. Some fields
combine or extend cited statements and include short steps of this paper as listed in the README. -/
structure PublishedInputs : Prop where
  /-- `[CFH11, (10)]` & `[HK05, Lem. 4.3, (11)]` (display (4.2)). -/
  hk05_display42 : HK05_CFH11_Display42
  /-- `[HK05, Prop. 4.6]` with display (4.2): functoriality of `Z_k` under ergodic factor maps. -/
  hk05_factor_functoriality :
    ∀ (Y Z : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
      [MeasurableSpace Z] [StandardBorelSpace Z]
      (ν : Measure Y) [IsProbabilityMeasure ν] (νZ : Measure Z) [IsProbabilityMeasure νZ]
      (S : Y ≃ᵐ Y) (SZ : Z ≃ᵐ Z), Ergodic S ν → Ergodic SZ νZ →
      ∀ (π : Y → Z), MeasurePreserving π ν νZ → (∀ y, π (S y) = SZ (π y)) →
        ∀ (k : ℕ) (f : Z → ℂ), MemLp f ⊤ νZ →
          ν[f ∘ π | hostKraFactor ν S k] =ᵐ[ν] (fun y => (νZ[f | hostKraFactor νZ SZ k]) (π y))
  /-- `[HK05, Lem. 6.2 & Prop. 6.3]` combined with `[GHWXZ26, (2.6)]`: `Z_∞(S) ⊆ D(S)`. -/
  hk05_zinf_le_distal :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), Ergodic S ν → ∀ (D : SubSigma Y), IsMaximalDistalFactor ν S D →
        ∀ (f : Y → ℂ), MemLp f ⊤ ν → ν[f | D.ms] =ᵐ[ν] 0 → ν[f | hostKraInfFactor ν S] =ᵐ[ν] 0
  /-- `[CFH11, (5)--(6)]` & `[HK05, §3--4]`: subadditivity of `‖·‖_{U^l(S)}`. -/
  cfh11_seminorm_subadd :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (l : ℕ), 1 ≤ l →
      ∀ (f g : Y → ℂ), MemLp f ⊤ ν → MemLp g ⊤ ν →
        (uniformityPower ν (intIter S) l (f + g)) ^ ((2 : ℝ) ^ (-(l : ℤ))) ≤
          (uniformityPower ν (intIter S) l f) ^ ((2 : ℝ) ^ (-(l : ℤ))) +
          (uniformityPower ν (intIter S) l g) ^ ((2 : ℝ) ^ (-(l : ℤ)))
  /-- `[CFH11, (13)]` (`I(S^{-p}) = I(S^p)`): `‖f‖_{U^{l+1}(S)} = 0 → ‖f‖_{U^l(S^p)} = 0`. -/
  cfh11_power_vanish :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (l : ℕ), 1 ≤ l → ∀ (p : ℤ), p ≠ 0 →
      ∀ (f : Y → ℂ), MemLp f ⊤ ν → uniformityPower ν (intIter S) (l + 1) f = 0 →
        uniformityPower ν (intIter (intIterEquiv S p)) l f = 0
  /-- `[CFH11, (9)]` / `[ZK18, (2.2)]` (extended to arbitrary measurable `S`-invariant
  disintegrations of `ν`): disintegration of `‖f‖_{U^l(S, c)}^{2^l}`. -/
  cfh11_ergodic_disint :
    ∀ (Y T : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T]
      (ν : Measure Y) [IsProbabilityMeasure ν] (lam : Measure T) [IsProbabilityMeasure lam]
      (κ : T → Measure Y) (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
      (∀ t, IsProbabilityMeasure (κ t) ∧ MeasurePreserving S (κ t) (κ t)) →
      (∀ s, MeasurableSet s → Measurable (fun t => κ t s) ∧ ν s = ∫⁻ t, κ t s ∂lam) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (c : ℤ), c ≠ 0 → ∀ (f : Y → ℂ), MemLp f ⊤ ν →
        uniformityPowerMod ν S c l f = ∫ t, uniformityPowerMod (κ t) S c l f ∂lam
  /-- `[CFH11, §2.2, (5)--(6)]`: one-sided Cesàro recursion for `‖f‖_{U^{l+1}(σ)}^{2^{l+1}}`. -/
  cfh11_onesided_recursion :
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (θ : Measure Ω) [IsProbabilityMeasure θ]
      (σ : Ω ≃ᵐ Ω), MeasurePreserving σ θ θ → ∀ (l : ℕ), 1 ≤ l →
      ∀ (f : Ω → ℂ), Measurable f → (∀ ω, ‖f ω‖ ≤ 1) →
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          ((uniformityPower θ (intIter σ) l (fun ω => f (intIter σ h ω) * conj (f ω)) : ℝ) : ℂ)))
          atTop (𝓝 ((uniformityPower θ (intIter σ) (l + 1) f : ℝ) : ℂ))
  /-- `[CFH11, Prop. 3.1 & Cor. 3.7]` & `[HK05, Thm. 10.1]`: `L^1`-approximation of real
  `1`-bounded `Z_k`-measurable observables by `k`-step nilsequence orbits. -/
  cfh11_nil_approx :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (k : ℕ) (g : Y → ℝ),
      AEStronglyMeasurable[hostKraFactor ν S k] g ν → (∀ y, |g y| ≤ 1) → ∀ ε : ℝ, 0 < ε →
        ∃ ψ : Y → ℝ, Measurable ψ ∧ (∀ y, |ψ y| ≤ 1) ∧ (∫ y, |g y - ψ y| ∂ν) < ε ∧
          ∀ᵐ y ∂ν, ∃ v : ℤ → ℂ, IsNilsequenceOfStep k v ∧
            ∀ n : ℕ, 1 ≤ n → ((ψ (intIter S n y) : ℝ) : ℂ) = v n
  /-- `[HK09, Cor. 3.4]`: Cesàro averages of any nilsequence converge. -/
  hk09_const_nilseq :
    ∀ u : ℤ → ℂ, IsNilsequence u → ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n)) atTop (𝓝 L)
  /-- `[HK09, Def. 2.1, Def. 2.3, Prop. 2.2, Cor. 2.14]`: `‖a‖_{I, s+1} = 0` annihilates `s`-step nilsequences. -/
  hk09_local_seminorm_kill :
    ∀ (a : ℤ → ℂ), (∀ n, ‖a n‖ ≤ 1) → ∀ (s : ℕ), 1 ≤ s → ∀ (c : (Fin (s + 1) → ℤ) → ℂ),
      (∀ h : Fin (s + 1) → ℤ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Fin (s + 1) → Bool,
          conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin (s + 1), if ω r then h r else 0))))
        atTop (𝓝 (c h))) →
      Tendsto (fun H : ℕ => ((H : ℂ) ^ (s + 1))⁻¹ *
        ∑ h : Fin (s + 1) → Fin H, c (fun r => ((h r : ℕ) : ℤ))) atTop (𝓝 0) →
      ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ => a n * u n)) atTop (𝓝 0)
  /-- `[HK09, Def. 2.3, Prop. 2.2, §2.2.2 & (10)--(11)]`: empirical shift-system model `(Ω, θ, σ)`
  realizing the correlations `c(h)` and equating the joint `[0, H)^l` average to `‖f‖_{U^l(θ, σ)}^{2^l}`. -/
  hk09_shift_seminorm :
    ∀ (a : ℤ → ℂ), (∀ n, ‖a n‖ ≤ 1) → ∀ (l : ℕ), 2 ≤ l → ∀ (c : (Fin l → ℤ) → ℂ),
      (∀ h : Fin l → ℤ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Fin l → Bool,
          conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
        (θ : Measure Ω) (_ : IsProbabilityMeasure θ) (σ : Ω ≃ᵐ Ω), MeasurePreserving σ θ θ ∧
        ∃ f : Ω → ℂ, Measurable f ∧ (∀ ω, ‖f ω‖ ≤ 1) ∧
          (∀ h : Fin l → ℤ, c h = ∫ ω, ∏ η : Fin l → Bool,
            conjPow (boolWeight η) (f (intIter σ (∑ r : Fin l, if η r then h r else 0) ω)) ∂θ) ∧
          Tendsto (fun H : ℕ => ((H : ℂ) ^ l)⁻¹ *
            ∑ h : Fin l → Fin H, c (fun r => ((h r : ℕ) : ℤ)))
            atTop (𝓝 ((uniformityPower θ (intIter σ) l f : ℝ) : ℂ))
  /-- `[ZK14, Thm. 1.2]`: BFKO condition `(⊥)` implies universally good weight with limit `0`. -/
  zk14_bfko :
    ∀ (a : ℤ → ℂ), (∀ n, ‖a n‖ ≤ 1) → (∀ n, (a n).im = 0) → SatisfiesBFKO a →
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), Ergodic S ν →
        ∀ g : Y → ℂ, MemLp g ⊤ ν →
          ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ => a n * g (intIter S n y))) atTop (𝓝 0)
  /-- `[ZK18, Lem. 2.4]`: `L^2` bound for unweighted multiple averages by `‖g_j‖_{U^K(S, c)}`. -/
  zk18_lem_2_4 :
    ∀ (K : ℕ), 1 ≤ K → ∀ (b : Fin K → ℤ), Function.Injective b → (∀ i, b i ≠ 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (g : Fin K → Y → ℝ), (∀ i, Measurable (g i) ∧ ∀ y, |g i y| ≤ 1) →
        ∀ (j : Fin K) (c : ℤ),
          ((K = 1 ∧ c = |b j|) ∨ (2 ≤ K ∧ ∃ i₁ : Fin K, i₁ ≠ j ∧ c = |b j - b i₁|)) →
          limsup (fun N : ℕ => (eLpNorm (fun y => cesaro N (fun n : ℕ =>
            ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ))) 2 ν).toReal) atTop ≤
            C * (uniformityPowerMod ν S c K (fun y => (g j y : ℂ))) ^ ((2 : ℝ) ^ (-(K : ℤ)))
  /-- `[ZK18, Lem. 2.6, p. 4]`: product seminorm bound `‖u ⊗ v‖_{U^l(S×S, c)}`. -/
  zk18_lem_2_6 :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (l : ℕ), 1 ≤ l → ∀ (c : ℕ), 1 ≤ c →
      ∀ (u v : Y → ℝ), Measurable u → Measurable v → (∀ y, |u y| ≤ 1) → (∀ y, |v y| ≤ 1) →
        (uniformityPowerMod (ν.prod ν) (S.prodCongr S) (c : ℤ) l
          (fun p => ((u p.1 * v p.2 : ℝ) : ℂ))) ^ ((2 : ℝ) ^ (-(l : ℤ))) ≤
        (c : ℝ) ^ ((2 : ℝ) ^ (-(l : ℤ))) *
          (uniformityPower ν (intIter S) (l + 1) (fun y => (u y : ℂ))) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) *
          (uniformityPower ν (intIter S) (l + 1) (fun y => (v y : ℂ))) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))
  /-- `[GHWXZ26, Thm. 1.1]`: unweighted one-system linear multiple ergodic averages converge a.e. -/
  ghwxz26_thm_1_1 :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (K : ℕ) (b : Fin K → ℤ) (g : Fin K → Y → ℂ),
      (∀ i, MemLp (g i) ⊤ ν) → ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ => ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L)
  /-- `[GHWXZ26, (2.4)]`: RWM passes to nonzero powers and is characterized by vanishing correlation averages. -/
  ghwxz26_rwm_power :
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y ≃ᵐ Y), MeasurePreserving S ν ν → ∀ (D : SubSigma Y), IsInvFactor S D →
        (IsRelativelyWeaklyMixing ν S D → ∀ c : ℤ, c ≠ 0 →
          IsRelativelyWeaklyMixing ν (intIterEquiv S c) D) ∧
        (IsRelativelyWeaklyMixing ν S D ↔
          ∀ (f g : Y → ℂ), MemLp f ⊤ ν → MemLp g ⊤ ν → ν[f | D.ms] =ᵐ[ν] 0 →
            Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
              ∫ y, ‖(ν[fun y' => g y' * f (intIter S h y') | D.ms]) y‖ ^ 2 ∂ν)) atTop (𝓝 0))
  /-- `[GHWXZ26, (2.5)--(2.6)]`: relative disjointness of RWM and distal extensions. -/
  ghwxz26_rwm_disjoint :
    ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
      (R : Z ≃ᵐ Z), MeasurePreserving R lam lam → ∀ (F D P : SubSigma Z),
      IsInvFactor R F → IsInvFactor R D → IsInvFactor R P → D.ms ≤ F.ms → D.ms ≤ P.ms →
      (∀ H : Z × Z → ℂ, MemLp H 2 (relIndepSquare lam D.ms D.le) →
        AEStronglyMeasurable[F.ms.prod F.ms] H (relIndepSquare lam D.ms D.le) →
        (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] H →
        ∃ g : Z → ℂ, Measurable[D.ms] g ∧ H =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.1)) →
      IsDistalOver lam R D P → ∀ f : Z → ℂ, AEStronglyMeasurable[F.ms] f lam → MemLp f ⊤ lam →
        lam[f | P.ms] =ᵐ[lam] lam[f | D.ms]
  /-- `[GHWXZ26, (2.7)]`: finite-cyclic `I(T^c)` bound and orthonormal eigenfunction basis. -/
  ghwxz26_cyclic_inv :
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X ≃ᵐ X), Ergodic T μ → ∀ (c : ℤ), c ≠ 0 →
        (∀ g : X → ℝ, Measurable g → (∀ x, 0 ≤ g x) → MemLp g ⊤ μ →
          ∀ᵐ x ∂μ, (μ[g | MeasurableSpace.invariants (intIter T c : X → X)]) x ≤
            (|c| : ℝ) * ∫ y, g y ∂μ) ∧
        ∃ (s : ℕ), s ≤ c.natAbs ∧ ∃ (e : Fin s → X → ℂ) (ζ : Fin s → ℂ),
          (∀ i, Measurable (e i) ∧ (∀ x, ‖e i x‖ = 1) ∧ ‖ζ i‖ = 1 ∧
            ∀ᵐ x ∂μ, e i (T x) = ζ i * e i x) ∧
          (∀ i j, ∫ x, e i x * conj (e j x) ∂μ = if i = j then 1 else 0) ∧
          (∀ f : X → ℂ, MemLp f ⊤ μ →
            μ[f | MeasurableSpace.invariants (intIter T c : X → X)] =ᵐ[μ]
              fun x => ∑ i : Fin s, (∫ y, f y * conj (e i y) ∂μ) * e i x)
  /-- `[GHWXZ26, Lem. 3.2 & Prop. 4.1]` combined (joining-regularity predicate bridging `Lem. 3.2`
  to the row estimate of `Prop. 4.1`). -/
  ghwxz26_lem_3_2_prop_4_1 :
    ∃ (IsJoiningRegular :
        ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
          (μ : Measure X) [IsProbabilityMeasure μ] (_T : X ≃ᵐ X) (_D : SubSigma X), (X → ℝ) → Prop),
      (∀ (Ω X₁ X₂ : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
        [MeasurableSpace X₁] [StandardBorelSpace X₁] [MeasurableSpace X₂] [StandardBorelSpace X₂]
        (lam : Measure Ω) [IsProbabilityMeasure lam]
        (μ₁ : Measure X₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure X₂) [IsProbabilityMeasure μ₂]
        (R : Ω ≃ᵐ Ω) (T₁ : X₁ ≃ᵐ X₁) (T₂ : X₂ ≃ᵐ X₂),
        MeasurePreserving R lam lam → MeasurePreserving T₁ μ₁ μ₁ → MeasurePreserving T₂ μ₂ μ₂ →
        ∀ (D₁ : SubSigma X₁) (D₂ : SubSigma X₂), IsInvFactor T₁ D₁ → IsRelativelyWeaklyMixing μ₂ T₂ D₂ →
        ∀ (π₁ : Ω → X₁) (π₂ : Ω → X₂)
          (hπ₁ : MeasurePreserving π₁ lam μ₁) (_hπ₁eq : ∀ ω, π₁ (R ω) = T₁ (π₁ ω))
          (hπ₂ : MeasurePreserving π₂ lam μ₂) (_hπ₂eq : ∀ ω, π₂ (R ω) = T₂ (π₂ ω)),
        ∀ (C : SubSigma Ω), IsInvFactor R C →
          (SubSigma.comap π₁ hπ₁.measurable D₁).ms ≤ C.ms →
          (SubSigma.comap π₂ hπ₂.measurable D₂).ms ≤ C.ms →
          (∀ f : X₁ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
            lam[f ∘ π₁ | C.ms] =ᵐ[lam] (fun ω => (μ₁[f | D₁.ms]) (π₁ ω))) →
          (∀ g : X₂ → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
            lam[g ∘ π₂ | C.ms] =ᵐ[lam] (fun ω => (μ₂[g | D₂.ms]) (π₂ ω))) →
          (∀ (f : X₁ → ℝ) (g : X₂ → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
            Measurable g → (∀ x, |g x| ≤ 1) →
            lam[fun ω => f (π₁ ω) * g (π₂ ω) |
              (SubSigma.comap π₁ hπ₁.measurable D₁).ms ⊔
                (SubSigma.comap π₂ hπ₂.measurable D₂).ms] =ᵐ[lam]
            fun ω => (μ₁[f | D₁.ms]) (π₁ ω) * (μ₂[g | D₂.ms]) (π₂ ω)) →
          (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A₁ : Set X₁) (A₂ : Set X₂), MeasurableSet A₁ → MeasurableSet A₂ →
            (lam (π₁ ⁻¹' A₁ ∩ π₂ ⁻¹' A₂)).toReal ≤ C₀ * (μ₁ A₁).toReal * (μ₂ A₂).toReal) →
          ∀ (H : Ω → ℝ) (KH : X₁ → ℝ),
            Measurable[(SubSigma.comap π₂ hπ₂.measurable (SubSigma.top X₂)).ms ⊔ C.ms] H →
            (∀ ω, |H ω| ≤ 1) → lam[H | (SubSigma.comap π₁ hπ₁.measurable D₁).ms] =ᵐ[lam] 0 →
            Measurable KH → (∀ x, |KH x| ≤ 1) →
            (∀ f : X₁ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
              ∫ ω, f (π₁ ω) * H ω ∂lam = ∫ x, f x * KH x ∂μ₁) →
            IsJoiningRegular X₁ μ₁ T₁ D₁ KH) ∧
      (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), Ergodic T μ →
        ∀ (D : SubSigma X), IsMaximalDistalFactor μ T D → ∀ (b : ℤ), b ≠ 0 →
        ∀ (h : X → ℝ), Measurable h → (∀ x, |h x| ≤ 1) → IsJoiningRegular X μ (intIterEquiv T b) D h →
        ∀ (s : ℕ) (c : Fin s → ℤ), Function.Injective c → (∀ r, c r ≠ 0 ∧ c r ≠ b) →
        ∀ (f : Fin s → X → ℝ), (∀ r, Measurable (f r) ∧ ∀ x, |f r x| ≤ 1) →
          let u : ℕ → X → ℝ := fun n x =>
            h (intIter T (b * n) x) * ∏ r : Fin s, f r (intIter T (c r * n) x)
          let rN : ℕ → ℕ := fun N => Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2)
          ∃ (CN : ℕ → X → ℝ),
            (∀ N, Measurable[D.ms] (CN N) ∧ ∀ x, 0 ≤ CN N x ∧ CN N x ≤ 1) ∧
            (∀ (N : ℕ) (hN : 1 ≤ N) (a : Fin (rN N) → Fin N → ℝ), (∀ r n, |a r n| ≤ 1) →
              ∀ᵐ x ∂μ,
                (μ[fun y => Finset.univ.sup'
                    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.ceil_pos.mpr
                      (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
                        (Real.log_nonneg (Nat.one_le_cast.mpr hN))))⟩⟩)
                    (fun r => |(N : ℝ)⁻¹ * ∑ n : Fin N, a r n * u n.val y|) | D.ms]) x ≤
                  CN N x) ∧
            Tendsto (fun N => ∫ x, CN N x ∂μ) atTop (𝓝 0))

/-- Probability measure instance for Haar measure on `UnitAddCircle`. -/
instance instIsProbabilityMeasureUnitAddCircleVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

end ReturnTimes

namespace ReturnTimesLean

open ReturnTimes MeasureTheory Filter Topology
open scoped ENNReal


theorem theorem_1_1
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : SpeedsAdmissible T a)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (K : ℕ), 0 < K → ∀ (b : Fin K → ℤ), SpeedsAdmissible S b →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
            ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
              ∀ y ∈ Y', ∀ u : ℤ → ℂ, IsNilsequence u →
                ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
                  u n * (∏ j : Fin J, f j (orbitStep T (a j * n) x)) *
                    (∏ i : Fin K, g i (orbitStep S (b i * n) y)))) atTop (𝓝 L) := by
  sorry

theorem theorem_1_2
    (hPub : PublishedInputs)
    (sizes : List ℕ) (hsizes : sizes ≠ []) (hpos : ∀ J ∈ sizes, 0 < J) :
    IteratedReturnTimes sizes 1 (fun _ => 1) := by
  sorry

theorem theorem_1_3_part1
    (hPub : PublishedInputs)
    (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ []) (hrest : ∀ J ∈ rest, 0 < J) :
    IteratedHKVanish q true false (J₁ :: rest) 1 (fun _ => 1) := by
  sorry

theorem theorem_1_3_part1_nonstandard_target
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y ≃ᵐ Y), Ergodic S ν →
          ∀ (K : ℕ), 0 < K →
          ∀ (b : Fin K → ℤ), Function.Injective b → (∀ i, b i ≠ 0) →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
          (∃ i₀ : Fin K, ν[g i₀ | hostKraFactorGeneral ν S K] =ᵐ[ν] 0) →
            ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (intIter T (a j * n) x)) *
                (∏ i : Fin K, g i (intIter S (b i * n) y)))) atTop (𝓝 0) := by
  sorry

theorem theorem_1_3_part2
    (hHK : HK05_CFH11_Display42)
    (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J)
    (a₁ : Fin J₁ → ℤ) (ha₁ : Function.Injective a₁) (ha₁0 : ∀ j, a₁ j ≠ 0) :
    let d₁ : ℕ := J₁ + (q + rest.sum) - 1
    let X₁ := Fin d₁ → UnitAddCircle
    ∃ (T₁ : X₁ ≃ᵐ X₁) (α : ℝ),
      Irrational α ∧
      (∀ x, T₁ x = skewShift d₁ α x) ∧
      MeasurePreserving T₁ volume volume ∧ Ergodic T₁ volume ∧
      ∃ f₁ : Fin J₁ → X₁ → ℂ,
        (∀ j, Measurable (f₁ j)) ∧
        (∀ j x, ‖f₁ j x‖ = 1) ∧
        (∀ j, (volume : Measure X₁)[f₁ j | hostKraFactor (volume : Measure X₁) T₁ (d₁ - 1)]
          =ᵐ[volume] 0) ∧
        ∀ᵐ x₁ ∂(volume : Measure X₁), SharpnessChain q rest
          (fun n => ∏ j : Fin J₁, f₁ j (intIter T₁ (a₁ j * n) x₁)) := by
  sorry

theorem corollary_1_4_part1
    (hPub : PublishedInputs)
    (J K : ℕ) (hJ : 0 < J) (hK : 0 < K)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (g : Fin K → Y → ℂ), (∀ k, MemLp (g k) ⊤ ν) →
            ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (T^[((j : ℕ) + 1) * n] x)) *
                (∏ k : Fin K, g k (S^[((k : ℕ) + 1) * n] y)))) atTop (𝓝 L) := by
  sorry

theorem corollary_1_4_part2
    (hPub : PublishedInputs)
    (Ω : Type) [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    (S : Ω → Ω) (hS : MeasurePreserving S μ₀ μ₀)
    (h : Ω → ℂ) (hh : MemLp h ⊤ μ₀) :
    ∃ Ωh : Set Ω, MeasurableSet Ωh ∧ μ₀ Ωh = 1 ∧
      ∀ ω ∈ Ωh,
        ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ (f g : X → ℂ), MemLp f ⊤ μ → MemLp g ⊤ μ →
            ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              h (S^[n] ω) * f (intIter T (n : ℤ) x) * g (intIter T (-(n : ℤ)) x)))
              atTop (𝓝 L) := by
  sorry

end ReturnTimesLean
