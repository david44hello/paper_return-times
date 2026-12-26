-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.Birkhoff
public import ReturnTimesLean.Infra.ErgodicDecomposition
public import ReturnTimesLean.Proofs.Prop41
public import ReturnTimesLean.Proofs.DistalTowers
public import ReturnTimesLean.Proofs.DistalConvergence
public import ReturnTimesLean.Proofs.WeightedDistalReduction
public import ReturnTimesLean.Proofs.Display53
import ReturnTimesLean.Proofs.NilManifoldRealization
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sections 5.1–5.3 — Transfer Theorem, Simultaneous Nilsequence Testing, and Closure of (a) & (c)

Formalizes:
- `emptyOrbit` & `emptyOrbit_admissible`: the empty (`r = 0`) one-point orbit is admissible;
- `thm_5_1_transfer` (Theorem 5.1): general transfer theorem from any admissible orbit to any
  (not necessarily ergodic) standard invertible target, with universal `Z_K(S)` vanishing;
- `lem_5_2_sim_nil` (Lemma 5.2): simultaneous nilsequence convergence on a Borel conull set,
  vanishing whenever some `g_j ⊥ Z_∞(S)`;
- `appendOrbit`: appending `K` coordinate orbits `(S^{b_i n} y)` of a compact metric system
  `(Y, S)` to an `OrbitSpace O`;
- `lem_5_3_closure_ac` (Lemma 5.3): closure of properties (a) and (c) on a Borel conull set.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal Manifold

/-- The empty (`r = 0`) one-point `OrbitSpace`. -/
def emptyOrbit : OrbitSpace where
  r := 0
  K := Fin.elim0
  metric := fun i => i.elim0
  compact := fun i => i.elim0
  borel := fun i => i.elim0
  borelEq := fun i => i.elim0
  standard := fun i => i.elim0
  U := fun i => i.elim0
  z₀ := fun i => i.elim0

/-! ### Averages -/

private lemma c5a_cesaro_add (N : ℕ) (u v : ℕ → ℂ) :
    cesaro N (fun n => u n + v n) = cesaro N u + cesaro N v := by
  simp only [cesaro, Finset.sum_add_distrib, mul_add]

private lemma c5a_cesaro_mul_const (N : ℕ) (u : ℕ → ℂ) (c : ℂ) :
    cesaro N (fun n => u n * c) = cesaro N u * c := by
  simp only [cesaro, ← Finset.sum_mul, mul_assoc]

private lemma c5a_cesaro_const_mul (N : ℕ) (u : ℕ → ℂ) (c : ℂ) :
    cesaro N (fun n => c * u n) = c * cesaro N u := by
  simp only [cesaro, ← Finset.mul_sum]
  ring

lemma c5a_cesaro_birkhoff {Y : Type*} (S : Y → Y) (G : Y → ℂ) (N : ℕ) (y : Y) :
    ((birkhoffAverage ℝ S (fun z => (G z).re) N y : ℝ) : ℂ) +
      ((birkhoffAverage ℝ S (fun z => (G z).im) N y : ℝ) : ℂ) * Complex.I =
      cesaro N (fun n : ℕ => G (S^[n] y)) := by
  simp only [cesaro, birkhoffAverage, birkhoffSum, smul_eq_mul]
  push_cast
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => Complex.re_add_im _

/-- Birkhoff's theorem for complex bounded observables. -/
private lemma c5a_birkhoff {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (S : Y → Y) (hS : MeasurePreserving S ν ν) (G : Y → ℂ)
    (hG : MemLp G ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ => G (S^[n] y))) atTop (𝓝 L) := by
  have hi : Integrable G ν := hG.integrable le_top
  have h1 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hS hS.measurable
    (g := fun y => (G y).re) hi.re
  have h2 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hS hS.measurable
    (g := fun y => (G y).im) hi.im
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨_, Tendsto.congr (fun N => c5a_cesaro_birkhoff S G N y)
    (((Complex.continuous_ofReal.tendsto _).comp hy1).add
      (((Complex.continuous_ofReal.tendsto _).comp hy2).mul_const Complex.I))⟩

private instance c5a_empty_subsingleton : Subsingleton emptyOrbit.Space :=
  ⟨fun _ _ => funext fun i => (show Fin 0 from i).elim0⟩

/-- The empty one-point orbit is admissible (`[HK09, Cor. 3.4]` for (a), Birkhoff for (b),
vacuously for (c)). -/
theorem emptyOrbit_admissible (hPub : PublishedInputs) : AdmissibleOrbit emptyOrbit := by
  intro d hd t
  have hF : ∀ (F : C(emptyOrbit.Space, ℂ)) (w : emptyOrbit.Space),
      F w = F (emptyOrbit.point 0) := fun F w => congrArg F (Subsingleton.elim _ _)
  refine ⟨?_, Measure.dirac (emptyOrbit.point 0), inferInstance, ?_, ?_, ?_, ?_⟩
  · intro F u hu
    obtain ⟨L, hL⟩ := hPub.hk09_const_nilseq u hu
    refine ⟨L * F (emptyOrbit.point 0), (hL.mul_const _).congr fun N => ?_⟩
    exact (c5a_cesaro_mul_const N (fun n : ℕ => u n) _).symm.trans
      (congrArg (cesaro N) (funext fun n => congrArg (u n * ·) (hF F _).symm))
  · refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [Measure.map_dirac' (MeasurableEquiv.measurable _)]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  · intro F
    have h2 : ∫ w, F w ∂(Measure.dirac (emptyOrbit.point 0)) = F (emptyOrbit.point 0) :=
      (integral_congr_ae (Eventually.of_forall fun w => hF F w)).trans (by simp)
    rw [h2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have h3 : (fun n : ℕ => F (emptyOrbit.point ((d : ℤ) * (n : ℤ) + t))) =
        fun _ : ℕ => F (emptyOrbit.point 0) := funext fun n => hF F _
    change F (emptyOrbit.point 0) =
      cesaro N (fun n : ℕ => F (emptyOrbit.point ((d : ℤ) * (n : ℤ) + t)))
    rw [h3]
    simp only [cesaro, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro F Y _ ν _ S hS G hG
    filter_upwards [c5a_birkhoff ν S hS G hG] with y hy
    obtain ⟨L, hL⟩ := hy
    refine ⟨F (emptyOrbit.point 0) * L, (hL.const_mul _).congr fun N => ?_⟩
    exact (c5a_cesaro_const_mul N (fun n : ℕ => G (S^[n] y)) _).symm.trans
      (congrArg (cesaro N) (funext fun n => congrArg (· * G (S^[n] y)) (hF F _).symm))
  · refine ⟨fun i => (show Fin 0 from i).elim0, fun i => (show Fin 0 from i).elim0, ?_⟩
    intro DW ψ _ _ φ _
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact congrArg (ψ w * ·) (Finset.prod_congr rfl fun i _ => (show Fin 0 from i).elim0)

/-- Helper homeomorphism `S ^ k : Y ≃ₜ Y` for integer `k : ℤ`. -/
def homeoZPow {Y : Type*} [TopologicalSpace Y] (S : Y ≃ₜ Y) (k : ℤ) : Y ≃ₜ Y where
  toEquiv := S.toEquiv ^ k
  continuous_toFun := by
    change Continuous ⇑(S.toEquiv ^ k)
    cases k with
    | ofNat m =>
      have eq1 : ⇑(S.toEquiv ^ (Int.ofNat m)) = S^[m] := by
        ext u; simp [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      rw [eq1]; exact S.continuous.iterate m
    | negSucc m =>
      have eq1 : ⇑(S.toEquiv ^ (Int.negSucc m)) = S.symm^[m + 1] := by
        ext u
        change ⇑((S.toEquiv ^ (m + 1))⁻¹) u = S.symm^[m + 1] u
        rw [← inv_pow, Equiv.Perm.coe_pow]
        rfl
      rw [eq1]; exact S.symm.continuous.iterate (m + 1)
  continuous_invFun := by
    change Continuous ⇑((S.toEquiv ^ k).symm)
    cases k with
    | ofNat m =>
      have eq1 : ⇑((S.toEquiv ^ (Int.ofNat m)).symm) = S.symm^[m] := by
        ext u
        change ⇑((S.toEquiv ^ (m : ℤ))⁻¹) u = S.symm^[m] u
        rw [zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
        rfl
      rw [eq1]; exact S.symm.continuous.iterate m
    | negSucc m =>
      have eq1 : ⇑((S.toEquiv ^ (Int.negSucc m)).symm) = S^[m + 1] := by
        ext u
        change ⇑(((S.toEquiv ^ (m + 1))⁻¹)⁻¹) u = S^[m + 1] u
        rw [inv_inv, Equiv.Perm.coe_pow]
        rfl
      rw [eq1]; exact S.continuous.iterate (m + 1)

structure OrbitCoord where
  K : Type
  [metric : MetricSpace K]
  [compact : CompactSpace K]
  [borel : MeasurableSpace K]
  [borelEq : BorelSpace K]
  [standard : StandardBorelSpace K]
  U : K ≃ₜ K
  z₀ : K

/-- Appending `K` coordinate orbits `(S^{b_i n} y)_{i : Fin K}` of a compact metric homeomorphism
`(Y, S)` to an existing `OrbitSpace O` at point `y : Y`. -/
def appendOrbit (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y)
    {K : ℕ} (b : Fin K → ℤ) (y : Y) : OrbitSpace :=
  let c : Fin (O.r + K) → OrbitCoord := fun i =>
    if h : i.val < O.r then
      { K := O.K ⟨i.val, h⟩
        metric := O.metric ⟨i.val, h⟩
        compact := O.compact ⟨i.val, h⟩
        borel := O.borel ⟨i.val, h⟩
        borelEq := O.borelEq ⟨i.val, h⟩
        standard := O.standard ⟨i.val, h⟩
        U := O.U ⟨i.val, h⟩
        z₀ := O.z₀ ⟨i.val, h⟩ }
    else
      { K := Y
        U := homeoZPow S (b ⟨i.val - O.r, by omega⟩)
        z₀ := y }
  { r := O.r + K
    K := fun i => (c i).K
    metric := fun i => (c i).metric
    compact := fun i => (c i).compact
    borel := fun i => (c i).borel
    borelEq := fun i => (c i).borelEq
    standard := fun i => (c i).standard
    U := fun i => (c i).U
    z₀ := fun i => (c i).z₀ }

/-! ### Multilinear splitting -/

lemma c5a_prod_split {K : ℕ} (j : Fin K) (a u v : Fin K → ℂ) (hj : a j = u j + v j)
    (hu : ∀ i, i ≠ j → u i = a i) (hv : ∀ i, i ≠ j → v i = a i) :
    ∏ i, a i = ∏ i, u i + ∏ i, v i := by
  have e : ∀ c : Fin K → ℂ, (∀ i, i ≠ j → c i = a i) →
      ∏ i, c i = c j * ∏ i ∈ Finset.univ.erase j, a i := fun c hc => by
    rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => hc i (Finset.ne_of_mem_erase hi)
  rw [e a fun _ _ => rfl, e u hu, e v hv, hj, add_mul]

private lemma c5a_avg_split {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) {K : ℕ} (b : Fin K → ℤ)
    (w : ℕ → ℂ) (g : Fin K → Y → ℂ) (j : Fin K) (u v : Y → ℂ) (huv : ∀ y, g j y = u y + v y)
    (y : Y) (N : ℕ) :
    cesaro N (fun n : ℕ => w n * ∏ i : Fin K, Function.update g j u i (intIter S (b i * n) y)) +
      cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, Function.update g j v i (intIter S (b i * n) y)) =
      cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)) := by
  rw [← c5a_cesaro_add]
  congr 1
  funext n
  rw [← mul_add]
  congr 1
  refine (c5a_prod_split j (fun i => g i (intIter S (b i * n) y)) _ _ ?_ ?_ ?_).symm
  · simp only [Function.update_self]
    exact huv _
  · intro i hi
    simp only [Function.update_of_ne hi]
  · intro i hi
    simp only [Function.update_of_ne hi]

/-- Convergence for tuples that are measurable for a factor `D`, together with vanishing for tuples
with one `D`-centered entry, gives convergence for all bounded tuples; simultaneously for a set `W`
of weights. -/
private lemma c5a_split {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) {K : ℕ} (b : Fin K → ℤ) (W : Set (ℕ → ℂ)) (D : SubSigma Y)
    (h0 : ∀ g : Fin K → Y → ℂ,
      (∀ i, AEStronglyMeasurable[D.ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∀ w ∈ W, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L))
    (h1 : ∀ g : Fin K → Y → ℂ, (∀ i, MemLp (g i) ⊤ ν) → (∃ j, ν[g j | D.ms] =ᵐ[ν] 0) →
      ∀ᵐ y ∂ν, ∀ w ∈ W, Tendsto (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0))
    (s : Finset (Fin K)) :
    ∀ g : Fin K → Y → ℂ, (∀ i, MemLp (g i) ⊤ ν) →
      (∀ i, i ∉ s → AEStronglyMeasurable[D.ms] (g i) ν) →
      ∀ᵐ y ∂ν, ∀ w ∈ W, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  induction s using Finset.induction_on with
  | empty => exact fun g hg hD => h0 g fun i => ⟨hD i (Finset.notMem_empty i), hg i⟩
  | insert j s hj ih =>
    intro g hg hD
    have hu : MemLp (ν[g j | D.ms]) ⊤ ν := (hg j).condExp le_top
    have hum : AEStronglyMeasurable[D.ms] (ν[g j | D.ms]) ν :=
      stronglyMeasurable_condExp.aestronglyMeasurable
    have hv : MemLp (g j - ν[g j | D.ms]) ⊤ ν := (hg j).sub hu
    have hv0 : ν[g j - ν[g j | D.ms] | D.ms] =ᵐ[ν] 0 := by
      have e1 := condExp_sub ((hg j).integrable le_top) (hu.integrable le_top) D.ms
      have e2 : ν[ν[g j | D.ms] | D.ms] =ᵐ[ν] ν[g j | D.ms] :=
        condExp_condExp_of_le le_rfl D.le
      filter_upwards [e1, e2] with y hy1 hy2
      change _ = (0 : ℂ)
      rw [hy1, Pi.sub_apply, hy2, sub_self]
    have c1 := ih (Function.update g j (ν[g j | D.ms]))
      (fun i => by
        by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact hu
        · rw [Function.update_of_ne hij]
          exact hg i)
      (fun i hi => by
        by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact hum
        · rw [Function.update_of_ne hij]
          exact hD i fun h => (Finset.mem_insert.1 h).elim hij hi)
    have c2 := h1 (Function.update g j (g j - ν[g j | D.ms]))
      (fun i => by
        by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact hv
        · rw [Function.update_of_ne hij]
          exact hg i)
      ⟨j, by rw [Function.update_self]; exact hv0⟩
    filter_upwards [c1, c2] with y hy1 hy2 w hw
    obtain ⟨L, hL⟩ := hy1 w hw
    refine ⟨L + 0, (hL.add (hy2 w hw)).congr fun N => ?_⟩
    exact c5a_avg_split S b w g j _ _ (fun z => by simp) y N

/-! ### Invariance of the Host--Kra factors -/

private lemma c5a_sq_fst {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (m : SubSigma Y) {A : Set Y}
    (hA : MeasurableSet A) : relIndepSquare ν m.ms m.le (Prod.fst ⁻¹' A) = ν A := by
  let κ : @Kernel Y Y m.ms mY := @condExpKernel Y mY _ ν _ m.ms
  have hκ_markov : @IsMarkovKernel Y Y m.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y m.ms mY _ ν _
  have h1 : (κ ∘ₘ ν.trim m.le) A = ν A := by
    rw [@condExpKernel_comp_trim Y m.ms mY _ ν _ m.le]
  rw [← h1]
  change ((κ ×ₖ κ) ∘ₘ (ν.trim m.le)) (Prod.fst ⁻¹' A) = _
  rw [@Measure.bind_apply Y (Y × Y) m.ms (mY.prod mY) _ _ _ (measurable_fst hA) (Kernel.aemeasurable _),
    @Measure.bind_apply Y Y m.ms mY _ _ _ hA (Kernel.aemeasurable _)]
  refine lintegral_congr fun y => ?_
  haveI : IsProbabilityMeasure (κ y) := hκ_markov.isProbabilityMeasure y
  rw [← Set.prod_univ, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]

private lemma c5a_cube_vertex {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) {A : Set Y} (hA : MeasurableSet A)
    (k : ℕ) :
    cubeMeasure ν S k ((fun c : Cube k → Y => c (fun _ => false)) ⁻¹' A) = ν A := by
  induction k with
  | zero =>
    have hf : Measurable (fun (x : Y) (_ : Cube 0) => x) := Measurable.of_eval fun _ => measurable_id
    exact Measure.map_apply hf (measurable_pi_apply (fun _ => false) hA)
  | succ k ih =>
    change ((relIndepSquare (cubeMeasure ν S k)
      (MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)))
      (invariants_le_ambient _)).map (cubeSplitEquiv Y k)) _ = _
    rw [Measure.map_apply (cubeSplitEquiv Y k).measurable (measurable_pi_apply _ hA), ← ih]
    have hpre : (cubeSplitEquiv Y k) ⁻¹' ((fun c : Cube (k + 1) → Y => c (fun _ => false)) ⁻¹' A) =
        Prod.fst ⁻¹' ((fun c : Cube k → Y => c (fun _ => false)) ⁻¹' A) := by
      ext ⟨c₀, c₁⟩; rfl
    rw [hpre]
    exact c5a_sq_fst (cubeMeasure ν S k) ⟨_, invariants_le_ambient _⟩ (measurable_pi_apply _ hA)

/-- `Z_{k+1}` contains every measurable set that agrees a.e. with one of its members. -/
private lemma c5a_hk_ae {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (k : ℕ) {A A' : Set Y}
    (hA : MeasurableSet A) (hA' : MeasurableSet[hostKraFactor ν S (k + 1)] A')
    (h : ν (symmDiff A A') = 0) : MeasurableSet[hostKraFactor ν S (k + 1)] A := by
  have hA'm : MeasurableSet A' := hostKraFactor_le ν S (k + 1) _ hA'
  obtain ⟨_, B, hB, h0⟩ := hA'
  refine ⟨hA, B, hB, ?_⟩
  have h1 : cubeMeasure ν S (k + 2)
      ((fun c : Cube (k + 2) → Y => c (fun _ => false)) ⁻¹' (symmDiff A A')) = 0 := by
    rw [c5a_cube_vertex ν S (hA.symmDiff hA'm) (k + 2)]
    exact h
  refine measure_mono_null ?_ (measure_union_null h1 h0)
  intro c hc
  simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_preimage] at hc ⊢
  tauto

private lemma c5a_hk_preimage (hPub : PublishedInputs) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y)
    (hS : Ergodic S ν) (π : Y → Y) (hπ : MeasurePreserving π ν ν)
    (hc : ∀ y, π (S y) = S (π y)) (k : ℕ) {A : Set Y}
    (hA : MeasurableSet[hostKraFactor ν S k] A) :
    MeasurableSet[hostKraFactor ν S k] (π ⁻¹' A) := by
  have hAm : MeasurableSet A := hostKraFactor_le ν S k _ hA
  cases k with
  | zero =>
    obtain ⟨_, h2⟩ := MeasurableSpace.measurableSet_invariants.1 hA
    refine MeasurableSpace.measurableSet_invariants.2 ⟨hπ.measurable hAm, ?_⟩
    ext y
    have h3 : π y ∈ S ⁻¹' A ↔ π y ∈ A := by rw [h2]
    change π (S y) ∈ A ↔ π y ∈ A
    rw [hc]
    exact h3
  | succ k =>
    have hle := hostKraFactor_le ν S (k + 1)
    have hfs : StronglyMeasurable[hostKraFactor ν S (k + 1)]
        (A.indicator (fun _ => (1 : ℂ))) := stronglyMeasurable_const.indicator hA
    have hfL : MemLp (A.indicator (fun _ => (1 : ℂ))) ⊤ ν :=
      memLp_indicator_const ⊤ hAm.nullMeasurableSet 1 (Or.inr (measure_ne_top ν A))
    have h1 := hPub.hk05_factor_functoriality Y Y ν ν S S hS hS π hπ hc (k + 1) _ hfL
    rw [condExp_of_stronglyMeasurable hle hfs (hfL.integrable le_top)] at h1
    have hg : StronglyMeasurable[hostKraFactor ν S (k + 1)]
        (ν[(A.indicator (fun _ => (1 : ℂ))) ∘ π | hostKraFactor ν S (k + 1)]) :=
      stronglyMeasurable_condExp
    refine c5a_hk_ae ν S k (hπ.measurable hAm)
      (hg.measurable (measurableSet_singleton (1 : ℂ))) ?_
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with y hy
    have h2 : y ∈ ((ν[(A.indicator (fun _ => (1 : ℂ))) ∘ π | hostKraFactor ν S (k + 1)]) ⁻¹' {1})
        ↔ π y ∈ A := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hy]
      by_cases hyA : π y ∈ A <;> simp [hyA]
    intro h
    rcases Set.mem_symmDiff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h4 (h2.2 h3)
    · exact h4 (h2.1 h3)

private lemma c5a_zinf_inv (hPub : PublishedInputs) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y)
    (hS : Ergodic S ν) :
    IsInvFactor S (⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩ : SubSigma Y) := by
  change MeasurableSpace.comap S (⨆ k : ℕ, hostKraFactor ν S k) = ⨆ k : ℕ, hostKraFactor ν S k
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun k => le_antisymm ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    exact c5a_hk_preimage hPub ν S hS S hS.toMeasurePreserving (fun _ => rfl) k hA
  · intro A hA
    refine ⟨S.symm ⁻¹' A, c5a_hk_preimage hPub ν S hS S.symm
      (MeasurePreserving.symm S hS.toMeasurePreserving) (fun y => by simp) k hA, ?_⟩
    ext y
    simp
/-! ### Joining a distal tower with a fixed invariant factor -/

lemma c5a_inv_meas {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y} {A : SubSigma Y}
    (h : IsInvFactor S A) : Measurable[A.ms, A.ms] (S : Y → Y) := by
  intro s hs
  have h' : MeasurableSpace.comap S A.ms ≤ A.ms := le_of_eq h
  exact h' _ ⟨s, hs, rfl⟩

lemma c5a_inv_meas_symm {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y} {A : SubSigma Y}
    (h : IsInvFactor S A) : Measurable[A.ms, A.ms] (S.symm : Y → Y) := by
  intro s hs
  have h' : A.ms ≤ MeasurableSpace.comap S A.ms := ge_of_eq h
  obtain ⟨t, ht, hst⟩ := h' _ hs
  have e : (S.symm : Y → Y) ⁻¹' s = t := by
    rw [← hst]
    ext y
    simp
  rw [e]
  exact ht

lemma c5a_inv_sup {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y} {A Z : SubSigma Y}
    (hA : IsInvFactor S A) (hZ : IsInvFactor S Z) : IsInvFactor S (A.sup Z) := by
  have hA' : MeasurableSpace.comap S A.ms = A.ms := hA
  have hZ' : MeasurableSpace.comap S Z.ms = Z.ms := hZ
  change MeasurableSpace.comap S (A.ms ⊔ Z.ms) = A.ms ⊔ Z.ms
  rw [MeasurableSpace.comap_sup, hA', hZ']

section Join

variable {Y : Type*} [MeasurableSpace Y]

/-- `L²` functions with `A`-measurable coefficients in the finite family `e`. -/
def c5aSpan (ν : Measure Y) (A B : SubSigma Y) {ι : Type} [Fintype ι] (e : ι → Y → ℂ) :
    Set (Y → ℂ) :=
  {f | AEStronglyMeasurable[B.ms] f ν ∧ MemLp f 2 ν ∧
    ∃ c : ι → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧ f =ᵐ[ν] fun y => ∑ r, c r y * e r y}

/-- The family `e` is mapped by `T` into its own span. -/
def c5aStable (ν : Measure Y) (A : SubSigma Y) (T : Y ≃ᵐ Y) {ι : Type} [Fintype ι]
    (e : ι → Y → ℂ) : Prop :=
  ∃ a : ι → ι → Y → ℂ, (∀ r s, Measurable[A.ms] (a r s)) ∧
    ∀ r, (e r ∘ T) =ᵐ[ν] fun y => ∑ s, a r s y * e s y

lemma c5aSpan_comp {ν : Measure Y} {A B : SubSigma Y} {T : Y ≃ᵐ Y}
    (hT : MeasurePreserving T ν ν) (hA : Measurable[A.ms, A.ms] (T : Y → Y))
    (hB : Measurable[B.ms, B.ms] (T : Y → Y)) {ι : Type} [Fintype ι] {e : ι → Y → ℂ}
    (he : c5aStable ν A T e) {f : Y → ℂ} (hf : f ∈ c5aSpan ν A B e) :
    (f ∘ T) ∈ c5aSpan ν A B e := by
  obtain ⟨hf1, hf2, c, hc, hfc⟩ := hf
  obtain ⟨a, ha, hea⟩ := he
  refine ⟨?_, hf2.comp_measurePreserving hT, fun s y => ∑ r, c r (T y) * a r s y, ?_, ?_⟩
  · obtain ⟨f', hf', hff⟩ := hf1
    exact ⟨f' ∘ T, hf'.comp_measurable hB, hT.quasiMeasurePreserving.ae_eq_comp hff⟩
  · intro s
    exact Finset.measurable_fun_sum _ fun r _ => ((hc r).comp hA).mul (ha r s)
  · have h1 := hT.quasiMeasurePreserving.ae_eq_comp hfc
    have h2 := ae_all_iff.2 hea
    filter_upwards [h1, h2] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 hy2 ⊢
    rw [hy1]
    simp_rw [hy2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

private lemma c5aSpan_mul {ν : Measure Y} {A B : SubSigma Y} (hAB : A.ms ≤ B.ms) {ι : Type}
    [Fintype ι] {e : ι → Y → ℂ} {c f : Y → ℂ} (hc : Measurable[A.ms] c) (hcb : MemLp c ⊤ ν)
    (hf : f ∈ c5aSpan ν A B e) : (fun y => c y * f y) ∈ c5aSpan ν A B e := by
  obtain ⟨hf1, hf2, d, hd, hfd⟩ := hf
  have hcs : AEStronglyMeasurable[B.ms] c ν :=
    ⟨c, hc.stronglyMeasurable.mono hAB, Filter.EventuallyEq.rfl⟩
  refine ⟨hcs.mul hf1, hcb.fun_mul hf2, fun r y => c y * d r y, fun r => hc.mul (hd r), ?_⟩
  filter_upwards [hfd] with y hy
  simp only [hy, Finset.mul_sum, mul_assoc]

lemma c5aSpan_module {ν : Measure Y} {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A B : SubSigma Y} (hA : IsInvFactor S A) (hB : IsInvFactor S B) (hAB : A.ms ≤ B.ms)
    {ι : Type} [Fintype ι] {e : ι → Y → ℂ}
    (he : ∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ MemLp (e r) 2 ν)
    (h1 : c5aStable ν A S e) (h2 : c5aStable ν A S.symm e) :
    IsFiniteRankModule ν S A B (c5aSpan ν A B e) := by
  classical
  refine ⟨hA, hB, hAB, fun f hf => ⟨hf.1, hf.2.1⟩, fun f hf =>
    ⟨c5aSpan_comp hS (c5a_inv_meas hA) (c5a_inv_meas hB) h1 hf,
      c5aSpan_comp (MeasurePreserving.symm S hS) (c5a_inv_meas_symm hA) (c5a_inv_meas_symm hB)
        h2 hf⟩, ?_, fun c f hc hcb hf => c5aSpan_mul hAB hc hcb hf,
    Fintype.card ι, fun r => e ((Fintype.equivFin ι).symm r), fun r => ?_, ?_⟩
  · rintro f g ⟨hf1, hf2, c, hc, hfc⟩ ⟨hg1, hg2, d, hd, hgd⟩
    refine ⟨hf1.add hg1, hf2.add hg2, fun r y => c r y + d r y,
      fun r => (hc r).add (hd r), ?_⟩
    filter_upwards [hfc, hgd] with y hy1 hy2
    simp only [hy1, hy2, add_mul, Finset.sum_add_distrib]
  · refine ⟨(he _).1, (he _).2,
      fun s _ => if s = (Fintype.equivFin ι).symm r then 1 else 0,
      fun s => measurable_const, Eventually.of_forall fun y => ?_⟩
    simp
  · rintro f ⟨_, _, c, hc, hfc⟩
    refine ⟨fun r => c ((Fintype.equivFin ι).symm r), fun r => hc _, ?_⟩
    filter_upwards [hfc] with y hy
    rw [hy]
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun r => c r y * e r y)).symm

/-- Members of some finite-rank invariant module of the form `c5aSpan`. -/
def c5aGood (ν : Measure Y) (S : Y ≃ᵐ Y) (A B : SubSigma Y) (f : Y → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Y → ℂ),
    (∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ MemLp (e r) 2 ν) ∧
      c5aStable ν A S e ∧ c5aStable ν A S.symm e ∧ f ∈ c5aSpan ν A B e

lemma c5aGood.congr {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f g : Y → ℂ}
    (hf : c5aGood ν S A B f) (h : f =ᵐ[ν] g) : c5aGood ν S A B g := by
  obtain ⟨ι, _, e, he, h1, h2, hf1, hf2, c, hc, hfc⟩ := hf
  exact ⟨ι, inferInstance, e, he, h1, h2, hf1.congr h, hf2.ae_eq h, c, hc, h.symm.trans hfc⟩

lemma c5aStable_sum {ν : Measure Y} {A : SubSigma Y} {T : Y ≃ᵐ Y} {ι κ : Type}
    [Fintype ι] [Fintype κ] {e : ι → Y → ℂ} {e' : κ → Y → ℂ} (h : c5aStable ν A T e)
    (h' : c5aStable ν A T e') : c5aStable ν A T (Sum.elim e e') := by
  obtain ⟨a, ha, hea⟩ := h
  obtain ⟨a', ha', hea'⟩ := h'
  refine ⟨Sum.elim (fun r => Sum.elim (a r) fun _ _ => 0)
    (fun r => Sum.elim (fun _ _ => 0) (a' r)), ?_, ?_⟩
  · rintro (r | r) (s | s)
    · exact ha r s
    · exact measurable_const
    · exact measurable_const
    · exact ha' r s
  · rintro (r | r)
    · filter_upwards [hea r] with y hy
      simpa using hy
    · filter_upwards [hea' r] with y hy
      simpa using hy

lemma c5aGood.add {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f g : Y → ℂ}
    (hf : c5aGood ν S A B f) (hg : c5aGood ν S A B g) : c5aGood ν S A B (f + g) := by
  obtain ⟨ι, _, e, he, h1, h2, hf1, hf2, c, hc, hfc⟩ := hf
  obtain ⟨κ, _, e', he', h1', h2', hg1, hg2, d, hd, hgd⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim e e', ?_, c5aStable_sum h1 h1', c5aStable_sum h2 h2',
    hf1.add hg1, hf2.add hg2, Sum.elim c d, ?_, ?_⟩
  · rintro (r | r)
    · exact he r
    · exact he' r
  · rintro (r | r)
    · exact hc r
    · exact hd r
  · filter_upwards [hfc, hgd] with y hy1 hy2
    simp [hy1, hy2]

lemma c5aGood.indicator {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    {A B : SubSigma Y} (hAB : A.ms ≤ B.ms) {f : Y → ℂ} (hf : c5aGood ν S A B f) {z : Set Y}
    (hz : MeasurableSet[A.ms] z) : c5aGood ν S A B (z.indicator f) := by
  obtain ⟨ι, _, e, he, h1, h2, hf⟩ := hf
  have hc : Measurable[A.ms] (z.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hz
  have hcb : MemLp (z.indicator fun _ => (1 : ℂ)) ⊤ ν :=
    memLp_indicator_const ⊤ (A.le _ hz).nullMeasurableSet 1 (Or.inr (measure_ne_top ν z))
  have h3 := c5aSpan_mul hAB hc hcb hf
  have h4 : (fun y => z.indicator (fun _ => (1 : ℂ)) y * f y) = z.indicator f := by
    funext y
    by_cases hy : y ∈ z <;> simp [hy]
  rw [h4] at h3
  exact ⟨ι, inferInstance, e, he, h1, h2, h3⟩

private lemma c5aGood_of_module {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ B₀ A B : SubSigma Y}
    (hA : A₀.ms ≤ A.ms) (hB : B₀.ms ≤ B.ms) {M : Set (Y → ℂ)}
    (hM : IsFiniteRankModule ν S A₀ B₀ M) {f : Y → ℂ} (hf : f ∈ M) : c5aGood ν S A B f := by
  obtain ⟨_, _, _, hL, hinv, _, _, d, e, heM, hsp⟩ := hM
  choose! c hc hfc using hsp
  refine ⟨Fin d, inferInstance, e, fun r => ⟨(hL _ (heM r)).1.mono hB, (hL _ (heM r)).2⟩,
    ⟨fun r => c (e r ∘ S), fun r s => (hc _ (hinv _ (heM r)).1 s).mono hA le_rfl,
      fun r => hfc _ (hinv _ (heM r)).1⟩,
    ⟨fun r => c (e r ∘ S.symm), fun r s => (hc _ (hinv _ (heM r)).2 s).mono hA le_rfl,
      fun r => hfc _ (hinv _ (heM r)).2⟩,
    (hL _ hf).1.mono hB, (hL _ hf).2, c f, fun r => (hc _ hf r).mono hA le_rfl, hfc _ hf⟩

/-- `L²`-approximability by members of `c5aGood`. -/
private def c5aApp (ν : Measure Y) (S : Y ≃ᵐ Y) (A B : SubSigma Y) (f : Y → ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ g, c5aGood ν S A B g ∧ eLpNorm (f - g) 2 ν ≤ ε

private lemma c5aApp.add {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {f g : Y → ℂ}
    (hf : c5aApp ν S A B f) (hg : c5aApp ν S A B g) : c5aApp ν S A B (f + g) := by
  intro ε hε
  obtain ⟨f', hf', h1⟩ := hf (ε / 2) (ENNReal.half_pos hε).ne'
  obtain ⟨g', hg', h2⟩ := hg (ε / 2) (ENNReal.half_pos hε).ne'
  refine ⟨f' + g', hf'.add hg', ?_⟩
  have e : f + g - (f' + g') = (f - f') + (g - g') := by abel
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε))

private lemma c5aApp_of_compact {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ B₀ A B : SubSigma Y}
    (hA : A₀.ms ≤ A.ms) (hB : B₀.ms ≤ B.ms) (hC : IsCompactExtension ν S A₀ B₀) {f : Y → ℂ}
    (hf : AEStronglyMeasurable[B₀.ms] f ν) (hf2 : MemLp f 2 ν) : c5aApp ν S A B f := by
  intro ε hε
  have hm0 : min ε 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne'
  have hmt : min ε 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨M, g, hM, hg, hlt⟩ := hC.2.2.2 f hf hf2 (min ε 1).toReal (ENNReal.toReal_pos hm0 hmt)
  have hg2 : MemLp g 2 ν := (hM.2.2.2.1 g hg).2
  refine ⟨g, c5aGood_of_module hA hB hM hg, ?_⟩
  have h1 : eLpNorm (f - g) 2 ν ≠ ⊤ := (hf2.sub hg2).ne
  exact ((ENNReal.toReal_lt_toReal h1 hmt).1 hlt).le.trans (min_le_left _ _)

private lemma c5aApp.indicator {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    {A B : SubSigma Y} (hAB : A.ms ≤ B.ms) {f : Y → ℂ} (hf : c5aApp ν S A B f) {z : Set Y}
    (hz : MeasurableSet[A.ms] z) : c5aApp ν S A B (z.indicator f) := by
  intro ε hε
  obtain ⟨g, hg, h1⟩ := hf ε hε
  refine ⟨z.indicator g, hg.indicator hAB hz, ?_⟩
  have e : z.indicator f - z.indicator g = z.indicator (f - g) := by
    funext y
    by_cases hy : y ∈ z <;> simp [hy]
  rw [e]
  exact (eLpNorm_indicator_le _ (A.le _ hz).nullMeasurableSet).trans h1

private lemma c5aApp_iUnion {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    {A B : SubSigma Y} (c : ℂ) (h0 : c5aApp ν S A B ((∅ : Set Y).indicator fun _ => c))
    (f : ℕ → Set Y) (hd : Pairwise (Function.onFun Disjoint f)) (hfm : ∀ i, MeasurableSet (f i))
    (hf : ∀ i, c5aApp ν S A B ((f i).indicator fun _ => c)) :
    c5aApp ν S A B ((⋃ i, f i).indicator fun _ => c) := by
  have hfin : ∀ n : ℕ, c5aApp ν S A B ((⋃ k < n, f k).indicator fun _ => c) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hdj : Disjoint (⋃ k < n, f k) (f n) :=
        Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
      have e : (⋃ k < n + 1, f k).indicator (fun _ => c) =
          ((⋃ k < n, f k).indicator fun _ => c) + (f n).indicator fun _ => c := by
        rw [Set.biUnion_lt_succ, Set.indicator_union_of_disjoint hdj]
        rfl
      rw [e]
      exact ih.add (hf n)
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨η, hη, hηs⟩ :=
    exists_eLpNorm_indicator_le (μ := ν) (p := 2) ENNReal.ofNat_ne_top c hε2
  have hUm : ∀ n : ℕ, MeasurableSet (⋃ k < n, f k) := fun n =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k
  have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, f i) \ ⋃ k < n, f k) := fun n =>
    MeasurableSet.diff (MeasurableSet.iUnion hfm) (hUm n)
  have hanti : Antitone fun n : ℕ => (⋃ i, f i) \ ⋃ k < n, f k := by
    intro m n hmn
    refine Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk => ?_)
    exact Set.subset_iUnion₂ (s := fun k (_ : k < n) => f k) k (lt_of_lt_of_le hk hmn)
  have hinter : ⋂ n : ℕ, ((⋃ i, f i) \ ⋃ k < n, f k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    have h1 := Set.mem_iInter.1 hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
    exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
  have hlim : Tendsto (fun n : ℕ => ν ((⋃ i, f i) \ ⋃ k < n, f k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hRm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ν _⟩
    have h' : ν (⋂ n : ℕ, ((⋃ i, f i) \ ⋃ k < n, f k)) = 0 := by rw [hinter, measure_empty]
    rw [← h']
    exact h
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
  obtain ⟨g, hg, h1⟩ := hfin n (ε / 2) hε2
  refine ⟨g, hg, ?_⟩
  have e : ((⋃ i, f i).indicator fun _ => c) - g =
      (((⋃ k < n, f k).indicator fun _ => c) - g) +
        ((⋃ i, f i) \ ⋃ k < n, f k).indicator fun _ => c := by
    funext y
    by_cases h2 : y ∈ ⋃ k < n, f k
    · have h3 : y ∈ ⋃ i, f i := by
        obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2
        exact Set.mem_iUnion.2 ⟨k, hk⟩
      simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
        Set.indicator_of_notMem (fun h : y ∈ (⋃ i, f i) \ ⋃ k < n, f k => h.2 h2), add_zero]
    · by_cases h3 : y ∈ ⋃ i, f i
      · have h4 : y ∈ (⋃ i, f i) \ ⋃ k < n, f k := ⟨h3, h2⟩
        simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h3, Set.indicator_of_mem h4]
        ring
      · simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3,
          Set.indicator_of_notMem (fun h : y ∈ (⋃ i, f i) \ ⋃ k < n, f k => h3 h.1), add_zero]
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans
    ((add_le_add h1 (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_eq (ENNReal.add_halves ε))

private lemma c5aApp_set {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    {A₀ B₀ Z : SubSigma Y} (hC : IsCompactExtension ν S A₀ B₀) (s : Set Y)
    (hs : MeasurableSet[(B₀.sup Z).ms] s) :
    ∀ c : ℂ, c5aApp ν S (A₀.sup Z) (B₀.sup Z) (s.indicator fun _ => c) := by
  have hA : A₀.ms ≤ (A₀.sup Z).ms := le_sup_left
  have hB : B₀.ms ≤ (B₀.sup Z).ms := le_sup_left
  have hZA : Z.ms ≤ (A₀.sup Z).ms := le_sup_right
  have hZB : Z.ms ≤ (B₀.sup Z).ms := le_sup_right
  have hAB : (A₀.sup Z).ms ≤ (B₀.sup Z).ms := sup_le_sup_right hC.2.2.1 _
  have hbasic : ∀ b z : Set Y, MeasurableSet[B₀.ms] b → MeasurableSet[Z.ms] z → ∀ c : ℂ,
      c5aApp ν S (A₀.sup Z) (B₀.sup Z) ((b ∩ z).indicator fun _ => c) := by
    intro b z hb hz c
    have h1 : c5aApp ν S (A₀.sup Z) (B₀.sup Z) (b.indicator fun _ => c) :=
      c5aApp_of_compact hA hB hC
        ⟨_, stronglyMeasurable_const.indicator hb, Filter.EventuallyEq.rfl⟩
        (memLp_indicator_const 2 (B₀.le _ hb).nullMeasurableSet c
          (Or.inr (measure_ne_top ν b)))
    have h2 := h1.indicator hAB (hZA _ hz)
    rwa [Set.indicator_indicator, Set.inter_comm] at h2
  have hempty : ∀ c : ℂ,
      c5aApp ν S (A₀.sup Z) (B₀.sup Z) ((∅ : Set Y).indicator fun _ => c) := by
    intro c
    have h := hbasic ∅ ∅ (@MeasurableSet.empty _ B₀.ms) (@MeasurableSet.empty _ Z.ms) c
    rwa [Set.inter_self] at h
  let C : Set (Set Y) :=
    {s | ∃ b z : Set Y, MeasurableSet[B₀.ms] b ∧ MeasurableSet[Z.ms] z ∧ s = b ∩ z}
  have hgen : (B₀.sup Z).ms = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, @MeasurableSet.univ _ Z.ms, (Set.inter_univ s).symm⟩
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, @MeasurableSet.univ _ B₀.ms, hs, (Set.univ_inter s).symm⟩
    · rintro _ ⟨b, z, hb, hz, rfl⟩
      exact @MeasurableSet.inter _ (B₀.sup Z).ms _ _ (hB _ hb) (hZB _ hz)
  have hpi : IsPiSystem C := by
    rintro _ ⟨b, z, hb, hz, rfl⟩ _ ⟨b', z', hb', hz', rfl⟩ _
    exact ⟨b ∩ b', z ∩ z', @MeasurableSet.inter _ B₀.ms _ _ hb hb',
      @MeasurableSet.inter _ Z.ms _ _ hz hz', Set.inter_inter_inter_comm _ _ _ _⟩
  refine @MeasurableSpace.induction_on_inter Y (B₀.sup Z).ms
    (fun s _ => ∀ c : ℂ, c5aApp ν S (A₀.sup Z) (B₀.sup Z) (s.indicator fun _ => c)) C hgen hpi
    hempty ?_ ?_ ?_ s hs
  · rintro _ ⟨b, z, hb, hz, rfl⟩ c
    exact hbasic b z hb hz c
  · intro t _ ht c
    have h := hbasic Set.univ Set.univ (@MeasurableSet.univ _ B₀.ms) (@MeasurableSet.univ _ Z.ms) c
    have e : (tᶜ.indicator fun _ => c) =
        ((Set.univ ∩ Set.univ : Set Y).indicator fun _ => c) + t.indicator fun _ => -c := by
      funext y
      by_cases hy : y ∈ t <;> simp [hy]
    rw [e]
    exact h.add (ht (-c))
  · intro f hd hfm hf c
    exact c5aApp_iUnion c (hempty c) f hd (fun i => (B₀.sup Z).le _ (hfm i)) fun i => hf i c

private lemma c5aApp_all {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    {A₀ B₀ Z : SubSigma Y} (hC : IsCompactExtension ν S A₀ B₀) {f : Y → ℂ}
    (hf : AEStronglyMeasurable[(B₀.sup Z).ms] f ν) (hf2 : MemLp f 2 ν) :
    c5aApp ν S (A₀.sup Z) (B₀.sup Z) f := by
  intro ε hε
  obtain ⟨f', hf', hff⟩ := hf
  have hle := (B₀.sup Z).le
  have hf'2 : MemLp f' 2 (ν.trim hle) := by
    rw [memLp_iff, eLpNorm_trim hle hf']
    exact hf2.ae_eq hff
  have key := @MemLp.induction_dense Y ℂ (B₀.sup Z).ms _ 2 (ν.trim hle) ENNReal.ofNat_ne_top
    (fun g => c5aGood ν S (A₀.sup Z) (B₀.sup Z) g ∧ StronglyMeasurable[(B₀.sup Z).ms] g)
    (by
      intro c s hs _ δ hδ
      obtain ⟨g, hg, hgδ⟩ := c5aApp_set (Z := Z) hC s hs c δ hδ
      obtain ⟨g', hg', hgg⟩ : AEStronglyMeasurable[(B₀.sup Z).ms] g ν := by
        obtain ⟨_, _, _, _, _, _, h, _⟩ := hg
        exact h
      refine ⟨g', ?_, hg.congr hgg, hg'⟩
      rw [eLpNorm_trim hle (hg'.sub (stronglyMeasurable_const.indicator hs)), eLpNorm_sub_comm]
      refine (eLpNorm_congr_ae ?_).trans_le hgδ
      filter_upwards [hgg] with y hy
      simp only [Pi.sub_apply, hy])
    (fun g h hg hh => ⟨hg.1.add hh.1, hg.2.add hh.2⟩) f' hf'2 ε hε
  obtain ⟨g, hgε, hg, hgm⟩ := key
  refine ⟨g, hg, ?_⟩
  rw [eLpNorm_trim hle (hf'.sub hgm)] at hgε
  refine (eLpNorm_congr_ae ?_).trans_le hgε
  filter_upwards [hff] with y hy
  simp only [Pi.sub_apply, hy]

/-- Compact extensions are stable under joining with an invariant factor `Z`. -/
lemma c5a_compact_sup {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y}
    (hS : MeasurePreserving S ν ν) {A B Z : SubSigma Y} (hZ : IsInvFactor S Z)
    (h : IsCompactExtension ν S A B) : IsCompactExtension ν S (A.sup Z) (B.sup Z) := by
  have hA := c5a_inv_sup h.1 hZ
  have hB := c5a_inv_sup h.2.1 hZ
  have hAB : (A.sup Z).ms ≤ (B.sup Z).ms := sup_le_sup_right h.2.2.1 _
  refine ⟨hA, hB, hAB, fun f hf hf2 ε hε => ?_⟩
  obtain ⟨g, ⟨ι, _, e, he, h1, h2, hg⟩, hgε⟩ :=
    c5aApp_all (Z := Z) h hf hf2 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  refine ⟨c5aSpan ν (A.sup Z) (B.sup Z) e, g, c5aSpan_module hS hA hB hAB he h1 h2, hg, ?_⟩
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hgε).trans_lt (half_lt_self hε)

end Join
/-! ### Theorem 5.1 -/

private lemma c5a_propA {O : OrbitSpace} (hO : AdmissibleOrbit O) : BasePropA O := by
  intro F u hu
  have h := (hO 1 one_pos 0).1 F u hu
  simpa only [Nat.cast_one, one_mul, add_zero] using h

/-- Convergence for tuples measurable for `B ⊔ Z_∞(S)`, for every distal factor `B`. -/
private lemma c5a_distal_conv (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : Ergodic S ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (B : SubSigma Y)
    (hB : IsDistalFactor ν S B) :
    ∀ (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[(B.sup ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩).ms] (h i) ν ∧
        MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  have hZ := c5a_zinf_inv hPub ν S hS
  unfold IsDistalFactor at hB
  induction hB with
  | base _ =>
    intro G h hh
    refine prop_4_2_base_zinf hPub O (c5a_propA hO) Y ν S hS K hK b hb hb0 G h fun i =>
      ⟨(hh i).1.mono ?_, (hh i).2⟩
    change (⊥ : MeasurableSpace Y) ⊔ hostKraInfFactor ν S ≤ hostKraInfFactor ν S
    exact sup_le bot_le le_rfl
  | compact _ hAB ih =>
    exact (prop_4_3_compact_step hPub O Y ν S hS _ _
      (c5a_compact_sup hS.toMeasurePreserving hZ hAB) le_sup_right K hK b hb hb0 ih).2
  | @limit F hmono _ ih =>
    intro G h hh
    refine prop_4_4_limit_stage O Y ν S hS.toMeasurePreserving
      (fun n => (F n).sup ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩)
      (fun n => sup_le_sup_right (hmono n) _) K hK b hb hb0 ih G h fun i =>
      ⟨(hh i).1.mono ?_, (hh i).2⟩
    change (⨆ n, (F n).ms) ⊔ hostKraInfFactor ν S ≤ ⨆ n, ((F n).ms ⊔ hostKraInfFactor ν S)
    rw [iSup_sup]

/-- Theorem 5.1 for ergodic targets (convergence). -/
private lemma c5a_ergodic_conv (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : Ergodic S ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  obtain ⟨D, hD⟩ := lem_A_1_fz_dichotomy ν S hS
  have h := c5a_split ν S b {fun n : ℕ => F (O.point n)} D
    (fun h hh => by
      filter_upwards [c5a_distal_conv hPub O hO Y ν S hS K hK b hb hb0 D hD.1 F h
        fun i => ⟨(hh i).1.mono le_sup_left, (hh i).2⟩] with y hy w hw
      rw [Set.mem_singleton_iff.1 hw]
      exact hy)
    (fun h hh hj => by
      obtain ⟨j, hj⟩ := hj
      filter_upwards [thm_3_2_distal_red hPub O hO F K hK b hb hb0 Y ν S hS D hD h hh j hj]
        with y hy w hw
      rw [Set.mem_singleton_iff.1 hw]
      exact hy)
    Finset.univ g hg (fun i hi => absurd (Finset.mem_univ i) hi)
  filter_upwards [h] with y hy
  exact hy _ (Set.mem_singleton _)

/-- A bounded measurable representative of an `L^∞` function. -/
lemma c5a_rep {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → ℂ}
    (hg : MemLp g ⊤ ν) :
    ∃ (g' : Y → ℂ) (M : ℝ), Measurable g' ∧ (∀ y, ‖g' y‖ ≤ M) ∧ g =ᵐ[ν] g' := by
  have hm := hg.aestronglyMeasurable
  have hfin : eLpNormEssSup g ν ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hm]
    exact hg.ne
  have hmk : Measurable (hm.mk g) := hm.stronglyMeasurable_mk.measurable
  refine ⟨{y | ‖hm.mk g y‖ ≤ (eLpNormEssSup g ν).toReal}.indicator (hm.mk g),
    (eLpNormEssSup g ν).toReal, hmk.indicator (measurableSet_le hmk.norm measurable_const),
    fun y => ?_, ?_⟩
  · by_cases hy : y ∈ {y | ‖hm.mk g y‖ ≤ (eLpNormEssSup g ν).toReal}
    · rw [Set.indicator_of_mem hy]
      exact hy
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact ENNReal.toReal_nonneg
  · filter_upwards [hm.ae_eq_mk, enorm_ae_le_eLpNormEssSup g ν] with y hy1 hy2
    have hy3 : ‖hm.mk g y‖ ≤ (eLpNormEssSup g ν).toReal := by
      rw [← hy1, ← toReal_enorm]
      exact ENNReal.toReal_mono hfin hy2
    rw [Set.indicator_of_mem (show y ∈ {y | ‖hm.mk g y‖ ≤ (eLpNormEssSup g ν).toReal} from hy3)]
    exact hy1

lemma c5a_measurable_avg {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) {K : ℕ}
    (b : Fin K → ℤ) (w : ℕ → ℂ) {g : Fin K → Y → ℂ} (hg : ∀ i, Measurable (g i)) (N : ℕ) :
    Measurable fun y =>
      cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)) := by
  unfold cesaro
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun n _ => measurable_const.mul ?_)
  exact Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_intIter S _)

private lemma c5a_measurableSet_conv {Y : Type*} [MeasurableSpace Y] {A : ℕ → Y → ℂ}
    (hA : ∀ N, Measurable (A N)) :
    MeasurableSet {y | ∃ L : ℂ, Tendsto (fun N => A N y) atTop (𝓝 L)} :=
  StronglyMeasurable.measurableSet_exists_tendsto fun N => (hA N).stronglyMeasurable

/-- Along the whole orbit, a.e. equal observables take equal values. -/
private lemma c5a_orbit_congr {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S ν ν) {K : ℕ} (b : Fin K → ℤ) {g g' : Fin K → Y → ℂ}
    (h : ∀ i, g i =ᵐ[ν] g' i) :
    ∀ᵐ y ∂ν, ∀ (n : ℕ) (i : Fin K),
      g i (intIter S (b i * n) y) = g' i (intIter S (b i * n) y) := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
  exact (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae
    (p := fun x => g i x = g' i x) (h i)

/-- **Theorem 5.1**, convergence part. -/
private lemma c5a_conv (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  choose g' M hg'm hg'b hgg using fun i => c5a_rep (hg i)
  have hCm := c5a_measurableSet_conv
    (c5a_measurable_avg S b (fun n : ℕ => F (O.point n)) hg'm)
  obtain ⟨κ, hκ, hint, herg⟩ :=
    CantorSzemeredi.Proof.exists_ergodic_decomposition ν S hS
  have h0 : ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))) atTop (𝓝 L) := by
    rw [ae_iff]
    refine (hint _ hCm.compl).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [herg] with y hy
    have h1 := c5a_ergodic_conv hPub O hO F Y (κ y) S hy K hK b hb hb0 g' fun i =>
      memLp_top_of_bound (hg'm i).aestronglyMeasurable (M i) (Eventually.of_forall (hg'b i))
    exact ae_iff.1 h1
  filter_upwards [h0, c5a_orbit_congr S hS b hgg] with y ⟨L, hL⟩ hy
  refine ⟨L, hL.congr fun N => ?_⟩
  congr 1
  funext n
  congr 1
  exact Finset.prod_congr rfl fun i _ => (hy n i).symm

private lemma c5a_weight_bdd (O : OrbitSpace) (F : C(O.Space, ℂ)) :
    ∃ M : ℝ, ∀ n : ℕ, ‖F (O.point n)‖ ≤ M :=
  ⟨‖F‖, fun _n => F.norm_coe_le_norm _⟩

/-- **Theorem 5.1** (Transfer theorem):
from any admissible source orbit `O` and `F ∈ C(O.Space, ℂ)` to any (possibly non-ergodic)
standard invertible system `(Y, ν, S)` with distinct nonzero speeds `b : Fin K → ℤ` (`K ≥ 1`) and
bounded observables `g_i ∈ L^∞(ν)`, the weighted averages converge `ν`-a.e., and vanish `ν`-a.e.
whenever `ν[g_j | Z_K(S)] =ᵐ 0` for some `j`. -/
theorem thm_5_1_transfer
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν) :
    (∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L)) ∧
    ((∃ j : Fin K, ν[g j | hostKraFactor ν S K] =ᵐ[ν] 0) →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0)) := by
  refine ⟨c5a_conv hPub O hO F Y ν S hS K hK b hb hb0 g hg, fun hj => ?_⟩
  obtain ⟨j, hj⟩ := hj
  exact cor_4_6_target_zk hPub Y ν S hS K hK b hb hb0 (fun n => F (O.point n))
    (c5a_weight_bdd O F) g hg (c5a_conv hPub O hO F Y ν S hS K hK b hb hb0 g hg) j hj

/-! ### Lemma 5.2: nilsequence algebra, empirical shift, and the two halves -/

private lemma c5a_invariants_symm_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    MeasurableSpace.invariants (intIter T.symm 1) = MeasurableSpace.invariants (intIter T 1) := by
  have hT1 : intIter T 1 = (T : X → X) := by
    funext x; change (T.toEquiv ^ (1 : ℤ)) x = T x; simp
  have hTs1 : intIter T.symm 1 = (T.symm : X → X) := by
    funext x; change (T.symm.toEquiv ^ (1 : ℤ)) x = T.symm x; simp
  rw [hT1, hTs1]
  ext s
  change (MeasurableSet s ∧ T.symm ⁻¹' s = s) ↔ (MeasurableSet s ∧ T ⁻¹' s = s)
  refine and_congr_right fun _ => ?_
  constructor
  · intro hs; ext x; change T x ∈ s ↔ x ∈ s
    constructor
    · intro hx; have h1 : T x ∈ T.symm ⁻¹' s := by rwa [hs]
      change T.symm (T x) ∈ s at h1; rwa [T.symm_apply_apply] at h1
    · intro hx; have h1 : T.symm (T x) ∈ s := by rwa [T.symm_apply_apply]
      have h2 : T x ∈ T.symm ⁻¹' s := h1; rwa [hs] at h2
  · intro hs; ext x; change T.symm x ∈ s ↔ x ∈ s
    constructor
    · intro hx; have h1 : T.symm x ∈ T ⁻¹' s := by rwa [hs]
      change T (T.symm x) ∈ s at h1; rwa [T.apply_symm_apply] at h1
    · intro hx; have h1 : T (T.symm x) ∈ s := by rwa [T.apply_symm_apply]
      have h2 : T.symm x ∈ T ⁻¹' s := h1; rwa [hs] at h2

private lemma c5a_intIter_symm_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (h : ℤ) :
    intIter T.symm h = intIter T (-h) := by
  funext x
  change (T.symm.toEquiv ^ h) x = (T.toEquiv ^ (-h)) x
  have h1 : T.symm.toEquiv = T.toEquiv⁻¹ := rfl
  rw [h1, inv_zpow, zpow_neg]

private lemma c5a_uniformityPower_symm_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) :
    ∀ (l : ℕ) (f : X → ℂ),
      uniformityPower μ (intIter T.symm) l f = uniformityPower μ (intIter T) l f
  | 0, _ => rfl
  | 1, f => by simp only [uniformityPower, c5a_invariants_symm_eq]
  | l + 2, f => by
      simp only [uniformityPower]
      congr 1; funext H; congr 1
      refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ _ h₂ _ heq; linarith
      · intro h hh; refine ⟨-h, ?_, neg_neg h⟩; simp only [Finset.mem_Icc] at hh ⊢; omega
      · intro h _; rw [c5a_uniformityPower_symm_eq μ T (l + 1)]; simp only [c5a_intIter_symm_eq]

private lemma c5a_condExp_symm_zero_iff (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (hPub : PublishedInputs) (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℂ) (hf : MemLp f ⊤ μ) :
    μ[f | hostKraFactor μ T d] =ᵐ[μ] 0 ↔ μ[f | hostKraFactor μ T.symm d] =ᵐ[μ] 0 := by
  have hTs : MeasurePreserving T.symm μ μ := hT.symm T
  have h1 := hPub.hk05_display42 X μ T hT d f hf
  have h2 := hPub.hk05_display42 X μ T.symm hTs d f hf
  rw [← h1, ← h2, c5a_uniformityPower_symm_eq]

private lemma c5a_integral_mul_condExp_eq_complex {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {mS : SubSigma X}
    {f g : X → ℂ} (hf_sm : StronglyMeasurable[mS.ms] f) (hf_bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (hg_int : Integrable g μ) (hg_bd : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
    ∫ x, f x * g x ∂μ = ∫ x, f x * (μ[g | mS.ms]) x ∂μ := by
  have hreal : ∀ (u v : X → ℝ), StronglyMeasurable[mS.ms] u → (∀ᵐ x ∂μ, |u x| ≤ 1) →
      Integrable v μ → (∀ᵐ x ∂μ, |v x| ≤ 1) →
      ∫ x, u x * v x ∂μ = ∫ x, u x * (μ[v | mS.ms]) x ∂μ := by
    intro u v hu_sm hu_bd hv_int hv_bd
    have huv_int : Integrable (u * v) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((hu_sm.mono mS.le).aestronglyMeasurable.mul hv_int.aestronglyMeasurable)
        (by
          filter_upwards [hu_bd, hv_bd] with x hxu hxv
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          nlinarith [abs_nonneg (u x), abs_nonneg (v x)])
    have hce := condExp_mul_of_stronglyMeasurable_left hu_sm huv_int hv_int
    change ∫ x, (u * v) x ∂μ = ∫ x, (u * μ[v | mS.ms]) x ∂μ
    rw [← integral_condExp mS.le (f := u * v), integral_congr_ae hce]
  have hf_re_sm : StronglyMeasurable[mS.ms] (fun x => (f x).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hf_sm
  have hf_im_sm : StronglyMeasurable[mS.ms] (fun x => (f x).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hf_sm
  have hf_re_bd : ∀ᵐ x ∂μ, |(f x).re| ≤ 1 :=
    hf_bd.mono fun x hx => (Complex.abs_re_le_norm (f x)).trans hx
  have hf_im_bd : ∀ᵐ x ∂μ, |(f x).im| ≤ 1 :=
    hf_bd.mono fun x hx => (Complex.abs_im_le_norm (f x)).trans hx
  have hg_re_int : Integrable (fun x => (g x).re) μ := Complex.reCLM.integrable_comp hg_int
  have hg_im_int : Integrable (fun x => (g x).im) μ := Complex.imCLM.integrable_comp hg_int
  have hg_re_bd : ∀ᵐ x ∂μ, |(g x).re| ≤ 1 :=
    hg_bd.mono fun x hx => (Complex.abs_re_le_norm (g x)).trans hx
  have hg_im_bd : ∀ᵐ x ∂μ, |(g x).im| ≤ 1 :=
    hg_bd.mono fun x hx => (Complex.abs_im_le_norm (g x)).trans hx
  have hce_re : μ[fun x => (g x).re | mS.ms] =ᵐ[μ] fun x => ((μ[g | mS.ms]) x).re :=
    (Complex.reCLM.comp_condExp_comm hg_int).symm
  have hce_im : μ[fun x => (g x).im | mS.ms] =ᵐ[μ] fun x => ((μ[g | mS.ms]) x).im :=
    (Complex.imCLM.comp_condExp_comm hg_int).symm
  have hfg_int : Integrable (fun x => f x * g x) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((hf_sm.mono mS.le).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (by
        filter_upwards [hf_bd, hg_bd] with x hxf hxg
        rw [norm_mul]; nlinarith [norm_nonneg (f x), norm_nonneg (g x)])
  have hce_bd : ∀ᵐ x ∂μ, ‖(μ[g | mS.ms]) x‖ ≤ 1 := by
    have h1 := norm_condExp_le (m := mS.ms) (μ := μ) g
    have h2 : μ[fun y => ‖g y‖ | mS.ms] ≤ᵐ[μ] μ[fun _ : X => (1 : ℝ) | mS.ms] :=
      condExp_mono hg_int.norm (integrable_const 1) hg_bd
    have hc : μ[fun _ : X => (1 : ℝ) | mS.ms] = fun _ => (1 : ℝ) := condExp_const mS.le (1 : ℝ)
    filter_upwards [h1, h2] with x hx1 hx2
    exact (hx1.trans hx2).trans (by rw [hc])
  have hfce_int : Integrable (fun x => f x * (μ[g | mS.ms]) x) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((hf_sm.mono mS.le).aestronglyMeasurable.mul
        (stronglyMeasurable_condExp.mono mS.le).aestronglyMeasurable)
      (by
        filter_upwards [hf_bd, hce_bd] with x hxf hxg
        rw [norm_mul]; nlinarith [norm_nonneg (f x), norm_nonneg ((μ[g | mS.ms]) x)])
  have hre_prod_int : ∀ (u v : X → ℝ), AEStronglyMeasurable u μ → (∀ᵐ x ∂μ, |u x| ≤ 1) →
      AEStronglyMeasurable v μ → (∀ᵐ x ∂μ, |v x| ≤ 1) → Integrable (fun x => u x * v x) μ := by
    intro u v hu hbu hv hbv
    refine (integrable_const (1 : ℝ)).mono' (hu.mul hv) ?_
    filter_upwards [hbu, hbv] with x hxu hxv
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (u x), abs_nonneg (v x)]
  have hce_re_bd : ∀ᵐ x ∂μ, |((μ[g | mS.ms]) x).re| ≤ 1 :=
    hce_bd.mono fun x hx => (Complex.abs_re_le_norm _).trans hx
  have hce_im_bd : ∀ᵐ x ∂μ, |((μ[g | mS.ms]) x).im| ≤ 1 :=
    hce_bd.mono fun x hx => (Complex.abs_im_le_norm _).trans hx
  apply Complex.ext
  · change Complex.reCLM (∫ x, f x * g x ∂μ) = Complex.reCLM (∫ x, f x * (μ[g | mS.ms]) x ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hfg_int, ← Complex.reCLM.integral_comp_comm hfce_int]
    change ∫ x, (f x * g x).re ∂μ = ∫ x, (f x * (μ[g | mS.ms]) x).re ∂μ
    simp_rw [Complex.mul_re]
    rw [integral_sub
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd hg_re_int.aestronglyMeasurable hg_re_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd hg_im_int.aestronglyMeasurable hg_im_bd),
      integral_sub
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd
          (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_re_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd
          (Complex.continuous_im.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_im_bd)]
    rw [hreal _ _ hf_re_sm hf_re_bd hg_re_int hg_re_bd, hreal _ _ hf_im_sm hf_im_bd hg_im_int hg_im_bd]
    congr 1
    · exact integral_congr_ae (hce_re.mono fun x hx => by simp [hx])
    · exact integral_congr_ae (hce_im.mono fun x hx => by simp [hx])
  · change Complex.imCLM (∫ x, f x * g x ∂μ) = Complex.imCLM (∫ x, f x * (μ[g | mS.ms]) x ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hfg_int, ← Complex.imCLM.integral_comp_comm hfce_int]
    change ∫ x, (f x * g x).im ∂μ = ∫ x, (f x * (μ[g | mS.ms]) x).im ∂μ
    simp_rw [Complex.mul_im]
    rw [integral_add
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd hg_im_int.aestronglyMeasurable hg_im_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd hg_re_int.aestronglyMeasurable hg_re_bd),
      integral_add
        (hre_prod_int _ _ (hf_re_sm.mono mS.le).aestronglyMeasurable hf_re_bd
          (Complex.continuous_im.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_im_bd)
        (hre_prod_int _ _ (hf_im_sm.mono mS.le).aestronglyMeasurable hf_im_bd
          (Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono mS.le)).aestronglyMeasurable hce_re_bd)]
    rw [hreal _ _ hf_re_sm hf_re_bd hg_im_int hg_im_bd, hreal _ _ hf_im_sm hf_im_bd hg_re_int hg_re_bd]
    congr 1
    · exact integral_congr_ae (hce_im.mono fun x hx => by simp [hx])
    · exact integral_congr_ae (hce_re.mono fun x hx => by simp [hx])

lemma c5a_toReal_eLpNorm_two_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have e2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf, e2]
  have h : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have e3 : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h, e3, Real.rpow_one]
  exact integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two ‖f x‖)

private lemma c5a_aestronglyMeasurable_symm_of_zk (X : Type) [MeasurableSpace X]
    [StandardBorelSpace X] (hPub : PublishedInputs) (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℝ)
    (hf_meas : AEStronglyMeasurable[hostKraFactor μ T d] f μ) (hf_bdd : ∀ x, |f x| ≤ 1) :
    AEStronglyMeasurable[hostKraFactor μ T.symm d] f μ := by
  let fC : X → ℂ := fun x => (f x : ℂ)
  have hfC_meas : AEStronglyMeasurable[hostKraFactor μ T d] fC μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas
  have hfC_top : MemLp fC ⊤ μ :=
    memLp_top_of_bound (hfC_meas.mono (hostKraFactor_le μ T d)) 1
      (Eventually.of_forall fun x => by simpa [fC] using hf_bdd x)
  let gC : X → ℂ := μ[fC | hostKraFactor μ T.symm d]
  have hgC_meas : StronglyMeasurable[hostKraFactor μ T.symm d] gC := stronglyMeasurable_condExp
  have hgC_ae_le1 : ∀ᵐ x ∂μ, ‖gC x‖ ≤ 1 := by
    have hnorm : ∀ᵐ x ∂μ, ‖gC x‖ ≤ (μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d]) x :=
      norm_condExp_le (m := hostKraFactor μ T.symm d) (μ := μ) fC
    have hle1 : μ[fun y => ‖fC y‖ | hostKraFactor μ T.symm d] ≤ᵐ[μ]
        μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] :=
      condExp_mono (hfC_top.integrable le_top).norm (integrable_const 1)
        (Eventually.of_forall fun x => by simpa [fC] using hf_bdd x)
    have hconst : μ[fun _ : X => (1 : ℝ) | hostKraFactor μ T.symm d] = fun _ => (1 : ℝ) :=
      condExp_const (hostKraFactor_le μ T.symm d) (1 : ℝ)
    filter_upwards [hnorm, hle1] with x hx1 hx2
    exact (hx1.trans hx2).trans (by rw [hconst])
  have hgC_top : MemLp gC ⊤ μ :=
    memLp_top_of_bound (hgC_meas.mono (hostKraFactor_le μ T.symm d)).aestronglyMeasurable 1 hgC_ae_le1
  have hdiff_symm : μ[fC - gC | hostKraFactor μ T.symm d] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (hfC_top.integrable le_top) (hgC_top.integrable le_top)
      (hostKraFactor μ T.symm d)
    have h2 : μ[gC | hostKraFactor μ T.symm d] = gC :=
      condExp_of_stronglyMeasurable (hostKraFactor_le μ T.symm d) hgC_meas
        (hgC_top.integrable le_top)
    filter_upwards [h1] with x hx1
    simp [hx1, h2, gC]
  have hdiff_T : μ[fC - gC | hostKraFactor μ T d] =ᵐ[μ] 0 :=
    (c5a_condExp_symm_zero_iff X hPub μ T hT d (fC - gC) (hfC_top.sub hgC_top)).mpr hdiff_symm
  have hsub_T : fC =ᵐ[μ] μ[fC | hostKraFactor μ T d] :=
    (condExp_of_aestronglyMeasurable' (hostKraFactor_le μ T d) hfC_meas
      (hfC_top.integrable le_top)).symm
  have hfC_eq_gC_cond : μ[gC | hostKraFactor μ T d] =ᵐ[μ] fC := by
    have h1 := condExp_sub (hfC_top.integrable le_top) (hgC_top.integrable le_top)
      (hostKraFactor μ T d)
    filter_upwards [h1, hdiff_T, hsub_T] with x hx1 hx2 hx3
    have hsub0 : μ[fC | hostKraFactor μ T d] x - μ[gC | hostKraFactor μ T d] x = 0 := by
      have hx1' : μ[fC - gC | hostKraFactor μ T d] x =
          μ[fC | hostKraFactor μ T d] x - μ[gC | hostKraFactor μ T d] x := hx1
      rw [← hx1']; exact hx2
    have h4 : μ[gC | hostKraFactor μ T d] x = μ[fC | hostKraFactor μ T d] x :=
      (sub_eq_zero.mp hsub0).symm
    rw [h4, ← hx3]
  have hnorm_sq : ∫ x, ‖fC x - gC x‖ ^ 2 ∂μ = 0 := by
    have hsq_exp : ∀ x, ‖fC x - gC x‖ ^ 2 =
        ‖fC x‖ ^ 2 + ‖gC x‖ ^ 2 - 2 * (conj (fC x) * gC x).re := by
      intro x
      have h := norm_sub_sq_real (fC x) (gC x)
      have hre : inner ℝ (fC x) (gC x) = (conj (fC x) * gC x).re := by
        rw [Complex.inner, mul_comm]
      rw [hre] at h; linarith
    have hfg_int : Integrable (fun x => conj (fC x) * gC x) μ :=
      (integrable_const (1 : ℝ)).mono'
        ((Complex.continuous_conj.comp_aestronglyMeasurable hfC_top.aestronglyMeasurable).mul
          hgC_top.aestronglyMeasurable)
        (hgC_ae_le1.mono fun x hx => by
          rw [norm_mul, Complex.norm_conj]
          have h1 : ‖fC x‖ ≤ 1 := by simpa [fC] using hf_bdd x
          nlinarith [norm_nonneg (fC x), norm_nonneg (gC x)])
    have hint1 : Integrable (fun x => ‖fC x‖ ^ 2) μ :=
      (hfC_top.norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq
    have hint2 : Integrable (fun x => ‖gC x‖ ^ 2) μ :=
      (hgC_top.norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq
    have hcross : ∫ x, conj (fC x) * gC x ∂μ = ∫ x, (‖fC x‖ ^ 2 : ℂ) ∂μ := by
      let f0 := hfC_meas.mk fC
      have hf0_sm : StronglyMeasurable[hostKraFactor μ T d] f0 := hfC_meas.stronglyMeasurable_mk
      have hf0_ae : fC =ᵐ[μ] f0 := hfC_meas.ae_eq_mk
      have hf0_bd : ∀ᵐ x ∂μ, ‖conj (f0 x)‖ ≤ 1 := by
        filter_upwards [hf0_ae] with x hx
        rw [Complex.norm_conj, ← hx]; simpa [fC] using hf_bdd x
      have h1 : ∫ x, conj (fC x) * gC x ∂μ = ∫ x, conj (f0 x) * gC x ∂μ :=
        integral_congr_ae (hf0_ae.mono fun x hx => by simp [hx])
      rw [h1, c5a_integral_mul_condExp_eq_complex (mS := ⟨hostKraFactor μ T d, hostKraFactor_le μ T d⟩)
        (Complex.continuous_conj.comp_stronglyMeasurable hf0_sm) hf0_bd
        (hgC_top.integrable le_top) hgC_ae_le1]
      refine integral_congr_ae ?_
      filter_upwards [hf0_ae, hfC_eq_gC_cond] with x hx1 hx2
      rw [← hx1, hx2, Complex.conj_mul']
    have hg_le_f : ∫ x, ‖gC x‖ ^ 2 ∂μ ≤ ∫ x, ‖fC x‖ ^ 2 ∂μ := by
      have hle : eLpNorm gC 2 μ ≤ eLpNorm fC 2 μ := eLpNorm_condExp_le_eLpNorm fC (by norm_num)
      have h1 : (eLpNorm gC 2 μ).toReal ≤ (eLpNorm fC 2 μ).toReal :=
        ENNReal.toReal_mono (hfC_top.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).eLpNorm_lt_top.ne hle
      rw [← c5a_toReal_eLpNorm_two_sq hgC_top.aestronglyMeasurable,
        ← c5a_toReal_eLpNorm_two_sq hfC_top.aestronglyMeasurable]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    have hre_cross : ∫ x, (conj (fC x) * gC x).re ∂μ = ∫ x, ‖fC x‖ ^ 2 ∂μ := by
      have h1 : ∫ x, (conj (fC x) * gC x).re ∂μ = (∫ x, conj (fC x) * gC x ∂μ).re :=
        Complex.reCLM.integral_comp_comm hfg_int
      rw [h1, hcross]
      have h2 : ∫ x, ((‖fC x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖fC x‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
      have h3 : (fun x => (‖fC x‖ : ℂ) ^ 2) = (fun x => ((‖fC x‖ ^ 2 : ℝ) : ℂ)) := by
        funext x; push_cast; rfl
      rw [h3, h2, Complex.ofReal_re]
    have hle0 : ∫ x, ‖fC x - gC x‖ ^ 2 ∂μ ≤ 0 := by
      simp_rw [hsq_exp]
      have hsum_int : Integrable (fun x => ‖fC x‖ ^ 2 + ‖gC x‖ ^ 2) μ := hint1.add hint2
      have hre_int : Integrable (fun x => 2 * (conj (fC x) * gC x).re) μ :=
        (Complex.reCLM.integrable_comp hfg_int).const_mul 2
      rw [integral_sub hsum_int hre_int, integral_add hint1 hint2, integral_const_mul, hre_cross]
      linarith
    exact le_antisymm hle0 (integral_nonneg fun _ => sq_nonneg _)
  have hae_eq : fC =ᵐ[μ] gC := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((hfC_top.sub hgC_top).norm.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq).mp hnorm_sq
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have hae_re : f =ᵐ[μ] fun x => (gC x).re := by
    filter_upwards [hae_eq] with x hx
    have := congrArg Complex.re hx
    simpa [fC] using this
  exact (Complex.continuous_re.comp_stronglyMeasurable hgC_meas).aestronglyMeasurable.congr hae_re.symm

private lemma c5a_isBasicNilsequence_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v)
    (k : ℤ) : IsBasicNilsequence q (fun n => v (k * n)) := by
  rcases hv with ⟨hq, M, ψ, hψ⟩
  refine ⟨hq, { M with g := M.g ^ k }, ψ, ?_⟩
  intro n; dsimp only; rw [hψ (k * n), ← zpow_mul]

private lemma c5a_isNilsequenceOfStep_dilate {q : ℕ} {v : ℤ → ℂ} (hv : IsNilsequenceOfStep q v)
    (k : ℤ) : IsNilsequenceOfStep q (fun n => v (k * n)) := by
  unfold IsNilsequenceOfStep at hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hv ⊢
    rcases hv with ⟨c, hc⟩; exact ⟨c, fun n => hc (k * n)⟩
  · rw [if_neg hq] at hv ⊢
    intro ε hε; obtain ⟨w, hw, hbd⟩ := hv ε hε
    exact ⟨fun n => w (k * n), c5a_isBasicNilsequence_dilate hw k, fun n => hbd (k * n)⟩

private lemma c5a_isBasicNilsequence_const {q : ℕ} (hq : 1 ≤ q) (c : ℂ) :
    IsBasicNilsequence q (fun _ => c) := by
  have h0 : IsNilsequenceOfStep q (fun n : ℤ => e ((0 : Polynomial ℝ).eval (n : ℝ))) :=
    (poly_phase_isNilsequenceOfStep q 0 (by simp)).1
  unfold IsNilsequenceOfStep at h0
  rw [if_neg (by omega)] at h0
  obtain ⟨_, ⟨_, M, _, _⟩, _⟩ := h0 1 zero_lt_one
  exact ⟨hq, M, ContinuousMap.const _ c, fun _ => rfl⟩

lemma c5a_isNilsequenceOfStep_const (q : ℕ) (c : ℂ) :
    IsNilsequenceOfStep q (fun _ => c) := by
  unfold IsNilsequenceOfStep
  by_cases hq : q = 0
  · rw [if_pos hq]; exact ⟨c, fun _ => rfl⟩
  · rw [if_neg hq]; intro ε hε
    exact ⟨fun _ => c, c5a_isBasicNilsequence_const (by omega) c, fun _ => by simp [hε]⟩

private lemma c5a_lowerCentralSeries_antitone_top {G : Type*} [Group G] {p q : ℕ} (hpq : p ≤ q) :
    (⊤ : Subgroup G).lowerCentralSeries q ≤ (⊤ : Subgroup G).lowerCentralSeries p := by
  induction hpq with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_le_left _ _

private lemma c5a_isNilsequenceOfStep_mono {p q : ℕ} (hpq : p ≤ q) {u : ℤ → ℂ}
    (hu : IsNilsequenceOfStep p u) : IsNilsequenceOfStep q u := by
  by_cases hp : p = 0
  · subst hp
    unfold IsNilsequenceOfStep at hu
    rw [if_pos rfl] at hu
    rcases hu with ⟨c, hc⟩
    have hu' : u = fun _ => c := funext hc
    rw [hu']; exact c5a_isNilsequenceOfStep_const q c
  · have hq0 : q ≠ 0 := by omega
    unfold IsNilsequenceOfStep at hu ⊢
    rw [if_neg hp] at hu; rw [if_neg hq0]
    intro ε hε
    obtain ⟨v, ⟨_, M, ψ, hψ⟩, hbd⟩ := hu ε hε
    let M' : Nilrotation q :=
      { M with step_le := le_bot_iff.mp ((c5a_lowerCentralSeries_antitone_top hpq).trans M.step_le.le) }
    exact ⟨v, ⟨by omega, M', ψ, hψ⟩, hbd⟩

private lemma c5a_prod_lowerCentralSeries_le {G₁ G₂ : Type*} [Group G₁] [Group G₂] (k : ℕ) :
    (⊤ : Subgroup (G₁ × G₂)).lowerCentralSeries k ≤
      ((⊤ : Subgroup G₁).lowerCentralSeries k).prod ((⊤ : Subgroup G₂).lowerCentralSeries k) := by
  induction k with
  | zero => intro p _; exact ⟨trivial, trivial⟩
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have hx' := ih hx
    exact ⟨Subgroup.commutator_mem_commutator hx'.1 (trivial : y.1 ∈ (⊤ : Subgroup G₁)),
      Subgroup.commutator_mem_commutator hx'.2 (trivial : y.2 ∈ (⊤ : Subgroup G₂))⟩

private noncomputable def c5a_nilrotationProd {q : ℕ} (M₁ M₂ : Nilrotation q) : Nilrotation q := by
  letI : ChartedSpace (M₁.E × M₂.E) (M₁.G × M₂.G) := prodChartedSpace M₁.E M₁.G M₂.E M₂.G
  letI : LieGroup 𝓘(ℝ, M₁.E × M₂.E) ((⊤ : ℕ∞) : WithTop ℕ∞) (M₁.G × M₂.G) := by
    rw [modelWithCornersSelf_prod]; exact Prod.instLieGroup
  haveI : ContinuousMul M₁.G := ⟨M₁.lie.contMDiff_mul.continuous⟩
  haveI : ContinuousMul M₂.G := ⟨M₂.lie.contMDiff_mul.continuous⟩
  haveI : ContinuousInv M₁.G := ⟨M₁.lie.contMDiff_inv.continuous⟩
  haveI : ContinuousInv M₂.G := ⟨M₂.lie.contMDiff_inv.continuous⟩
  exact
    { E := M₁.E × M₂.E
      G := M₁.G × M₂.G
      charts := prodChartedSpace M₁.E M₁.G M₂.E M₂.G
      lie := inferInstance
      step_le := by
        refine le_bot_iff.mp ((c5a_prod_lowerCentralSeries_le q).trans ?_)
        rw [M₁.step_le, M₂.step_le]
        intro ⟨a, b⟩ ⟨ha, hb⟩; exact Prod.ext ha hb
      Γ := M₁.Γ.prod M₂.Γ
      discrete := by
        let e : (M₁.Γ.prod M₂.Γ) → (M₁.Γ × M₂.Γ) :=
          fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        have he_inj : Function.Injective e := by
          intro x y hxy; ext
          · exact congrArg (fun p => p.1.1) hxy
          · exact congrArg (fun p => p.2.1) hxy
        have he_cont : Continuous e :=
          Continuous.prodMk
            (continuous_subtype_val.fst.subtype_mk _)
            (continuous_subtype_val.snd.subtype_mk _)
        exact DiscreteTopology.of_continuous_injective he_cont he_inj
      cocompact := by
        let f : (M₁.G ⧸ M₁.Γ) × (M₂.G ⧸ M₂.Γ) → (M₁.G × M₂.G) ⧸ (M₁.Γ.prod M₂.Γ) :=
          fun p => Quotient.liftOn₂ p.1 p.2
            (fun a b => (QuotientGroup.mk (a, b) : (M₁.G × M₂.G) ⧸ (M₁.Γ.prod M₂.Γ)))
            (fun a₁ b₁ a₂ b₂ ha hb => by
              have ha' : a₁⁻¹ * a₂ ∈ M₁.Γ := QuotientGroup.leftRel_apply.mp ha
              have hb' : b₁⁻¹ * b₂ ∈ M₂.Γ := QuotientGroup.leftRel_apply.mp hb
              exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨ha', hb'⟩))
        have hf_cont : Continuous f := by
          have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : M₁.G → M₁.G ⧸ M₁.Γ)
              (QuotientGroup.mk : M₂.G → M₂.G ⧸ M₂.Γ)) :=
            QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
          exact hq.isQuotientMap.continuous_iff.mpr
            (show Continuous (f ∘ Prod.map QuotientGroup.mk QuotientGroup.mk) from
              QuotientGroup.continuous_mk)
        have hf_surj : Function.Surjective f := by
          intro qx
          refine Quotient.inductionOn' qx fun ⟨a, b⟩ => ⟨(QuotientGroup.mk a, QuotientGroup.mk b), rfl⟩
        exact ⟨by rw [← Set.image_univ_of_surjective hf_surj]; exact isCompact_univ.image hf_cont⟩
      g := (M₁.g, M₂.g) }

private lemma c5a_isBasicNilsequence_op {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsBasicNilsequence q u) (hv : IsBasicNilsequence q v)
    (op : ℂ → ℂ → ℂ) (hop : Continuous (fun p : ℂ × ℂ => op p.1 p.2)) :
    IsBasicNilsequence q (fun n => op (u n) (v n)) := by
  rcases hu with ⟨hq, M₁, ψ₁, hψ₁⟩
  rcases hv with ⟨_, M₂, ψ₂, hψ₂⟩
  let M := c5a_nilrotationProd M₁ M₂
  let ψfun : M.G ⧸ M.Γ → ℂ :=
    Quotient.lift (fun p : M₁.G × M₂.G => op (ψ₁ (QuotientGroup.mk p.1)) (ψ₂ (QuotientGroup.mk p.2)))
      (fun p₁ p₂ hrel => by
        have hrel' : p₁⁻¹ * p₂ ∈ M₁.Γ.prod M₂.Γ := QuotientGroup.leftRel_apply.mp hrel
        have h1 : (QuotientGroup.mk p₁.1 : M₁.G ⧸ M₁.Γ) = QuotientGroup.mk p₂.1 :=
          Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel'.1)
        have h2 : (QuotientGroup.mk p₁.2 : M₂.G ⧸ M₂.Γ) = QuotientGroup.mk p₂.2 :=
          Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel'.2)
        rw [h1, h2])
  have hψ_cont : Continuous ψfun := by
    refine continuous_quot_lift _ ?_
    exact hop.comp ((ψ₁.continuous.comp (QuotientGroup.continuous_mk.comp continuous_fst)).prodMk
      (ψ₂.continuous.comp (QuotientGroup.continuous_mk.comp continuous_snd)))
  refine ⟨hq, M, ⟨ψfun, hψ_cont⟩, fun n => ?_⟩
  change op (u n) (v n) = ψfun (QuotientGroup.mk ((M₁.g, M₂.g) ^ n))
  have hzpow : ((M₁.g, M₂.g) : M₁.G × M₂.G) ^ n = (M₁.g ^ n, M₂.g ^ n) := rfl
  rw [hzpow]
  change op (u n) (v n) = op (ψ₁ (QuotientGroup.mk (M₁.g ^ n))) (ψ₂ (QuotientGroup.mk (M₂.g ^ n)))
  rw [hψ₁ n, hψ₂ n]

private lemma c5a_isBasicNilsequence_bdd {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖v n‖ ≤ U := by
  rcases hv with ⟨_, M, ψ, hψ⟩
  obtain ⟨U, hU⟩ := (isCompact_range ψ.continuous).isBounded.exists_pos_norm_le
  refine ⟨U, le_of_lt hU.1, fun n => ?_⟩
  rw [hψ n]; exact hU.2 _ ⟨_, rfl⟩

private lemma c5a_isNilsequenceOfStep_bdd {q : ℕ} {u : ℤ → ℂ} (hu : IsNilsequenceOfStep q u) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℤ, ‖u n‖ ≤ U := by
  unfold IsNilsequenceOfStep at hu
  split_ifs at hu with hq
  · rcases hu with ⟨c, hc⟩
    exact ⟨‖c‖, norm_nonneg c, fun n => by rw [hc n]⟩
  · obtain ⟨v, hv, huv⟩ := hu 1 zero_lt_one
    obtain ⟨U, hU0, hU⟩ := c5a_isBasicNilsequence_bdd hv
    refine ⟨U + 1, by linarith, fun n => ?_⟩
    have h1 : ‖u n‖ ≤ ‖u n - v n‖ + ‖v n‖ := by simpa using norm_add_le (u n - v n) (v n)
    linarith [huv n, hU n]

private lemma c5a_isNilsequenceOfStep_mul {q : ℕ} {u v : ℤ → ℂ}
    (hu : IsNilsequenceOfStep q u) (hv : IsNilsequenceOfStep q v) :
    IsNilsequenceOfStep q (fun n => u n * v n) := by
  unfold IsNilsequenceOfStep at hu hv ⊢
  by_cases hq : q = 0
  · rw [if_pos hq] at hu hv ⊢
    rcases hu with ⟨c₁, hc₁⟩; rcases hv with ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, fun n => by dsimp only; rw [hc₁ n, hc₂ n]⟩
  · rw [if_neg hq] at hu hv ⊢
    obtain ⟨U, hU0, hU⟩ := c5a_isNilsequenceOfStep_bdd (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hu)
    obtain ⟨V, hV0, hV⟩ := c5a_isNilsequenceOfStep_bdd (by unfold IsNilsequenceOfStep; rw [if_neg hq]; exact hv)
    intro ε hε
    let δ : ℝ := min 1 (ε / (U + V + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    obtain ⟨u', hu', hdu⟩ := hu δ hδ
    obtain ⟨v', hv', hdv⟩ := hv δ hδ
    refine ⟨fun n => u' n * v' n, c5a_isBasicNilsequence_op hu' hv' (· * ·) continuous_mul, fun n => ?_⟩
    have hu'bd : ‖u' n‖ ≤ U + 1 := by
      have h1 : ‖u' n‖ ≤ ‖u n‖ + ‖u n - u' n‖ := by
        simpa using (norm_add_le (u n) (u' n - u n)).trans (by rw [norm_sub_rev])
      linarith [hU n, hdu n, min_le_left (1 : ℝ) (ε / (U + V + 2))]
    have hsplit : u n * v n - u' n * v' n = (u n - u' n) * v n + u' n * (v n - v' n) := by ring
    calc ‖u n * v n - u' n * v' n‖
        ≤ ‖(u n - u' n) * v n‖ + ‖u' n * (v n - v' n)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u n - u' n‖ * ‖v n‖ + ‖u' n‖ * ‖v n - v' n‖ := by rw [norm_mul, norm_mul]
      _ ≤ δ * V + (U + 1) * δ := by gcongr; exact (hdu n).le; exact hV n; exact (hdv n).le
      _ = δ * (U + V + 1) := by ring
      _ < δ * (U + V + 2) := by nlinarith
      _ ≤ (ε / (U + V + 2)) * (U + V + 2) := by gcongr; exact min_le_right _ _
      _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma c5a_isNilsequenceOfStep_finset_prod {ι : Type*} {q : ℕ} (s : Finset ι)
    (u : ι → ℤ → ℂ) (hu : ∀ i ∈ s, IsNilsequenceOfStep q (u i)) :
    IsNilsequenceOfStep q (fun n => ∏ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c5a_isNilsequenceOfStep_const q 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact c5a_isNilsequenceOfStep_mul (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

private lemma c5a_conjPow_mul (n : ℕ) (z w : ℂ) :
    conjPow n (z * w) = conjPow n z * conjPow n w := by
  unfold conjPow; split_ifs <;> simp

private lemma c5a_conjPow_conj (n : ℕ) (z : ℂ) :
    conjPow n (conj z) = conj (conjPow n z) := by
  unfold conjPow; split_ifs <;> simp

private lemma c5a_conjPow_succ (n : ℕ) (z : ℂ) :
    conjPow (n + 1) z = conj (conjPow n z) := by
  unfold conjPow
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma c5a_norm_conjPow (n : ℕ) (z : ℂ) : ‖conjPow n z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

private lemma c5a_conjPow_finset_prod {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow n (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow n (f i) := by
  unfold conjPow; split_ifs <;> simp

private lemma c5a_boolWeight_cons_false {k : ℕ} (v : Cube k) :
    boolWeight (Fin.cons false v) = boolWeight v := by
  unfold boolWeight
  refine Finset.card_bij (fun i _ => i.pred (by intro h0; subst h0; simp at *)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases i using Fin.cases with
    | zero => simp at hi
    | succ j => simpa using hi
  · intro i₁ hi₁ i₂ hi₂ heq
    cases i₁ using Fin.cases with
    | zero => simp at hi₁
    | succ j₁ =>
      cases i₂ using Fin.cases with
      | zero => simp at hi₂
      | succ j₂ => simpa using congrArg Fin.succ heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.succ, by simpa using hj, rfl⟩

private lemma c5a_boolWeight_cons_true {k : ℕ} (v : Cube k) :
    boolWeight (Fin.cons true v) = boolWeight v + 1 := by
  unfold boolWeight
  have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun r => Fin.cons (α := fun _ => Bool) true v r = true) := by simp
  rw [← Finset.card_erase_add_one h0]
  congr 1
  refine Finset.card_bij (fun i hi => i.pred (by intro h0'; exact (Finset.mem_erase.mp hi).1 h0')) ?_ ?_ ?_
  · intro i hi
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    cases i using Fin.cases with
    | zero => exact absurd rfl hne
    | succ j => simpa using hmem
  · intro i₁ hi₁ i₂ hi₂ heq
    cases i₁ using Fin.cases with
    | zero => exact absurd rfl (Finset.mem_erase.mp hi₁).1
    | succ j₁ =>
      cases i₂ using Fin.cases with
      | zero => exact absurd rfl (Finset.mem_erase.mp hi₂).1
      | succ j₂ => simpa using congrArg Fin.succ heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, ?_⟩, rfl⟩
    simpa using hj

private lemma c5a_relIndepSquare_mp_prod {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (R : Y ≃ᵐ Y) (hR : MeasurePreserving R ν ν) :
    MeasurePreserving (R.prodCongr R)
      (relIndepSquare ν (MeasurableSpace.invariants (R : Y → Y)) (invariants_le_ambient _))
      (relIndepSquare ν (MeasurableSpace.invariants (R : Y → Y)) (invariants_le_ambient _)) := by
  let mS : SubSigma Y := ⟨MeasurableSpace.invariants (R : Y → Y), invariants_le_ambient _⟩
  let μsq := relIndepSquare ν mS.ms mS.le
  haveI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure ν mS.ms mS.le
  refine ⟨(R.prodCongr R).measurable, ?_⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (R.prodCongr R).measurable (hs.prod ht)]
  have hpre : (R.prodCongr R) ⁻¹' (s ×ˢ t) = (R ⁻¹' s) ×ˢ (R ⁻¹' t) := rfl
  rw [hpre]
  let κ : @Kernel Y Y mS.ms mY := @condExpKernel Y mY _ ν _ mS.ms
  have hκ_prob : ∀ y, IsProbabilityMeasure (κ y) :=
    (@ProbabilityTheory.instIsMarkovKernelCondExpKernel Y mS.ms mY _ ν _).isProbabilityMeasure
  have hrect : ∀ (A B : Set Y), MeasurableSet A → MeasurableSet B →
      μsq (A ×ˢ B) = ∫⁻ y, κ y A * κ y B ∂(ν.trim mS.le) := by
    intro A B hA hB
    change ((κ ×ₖ κ) ∘ₘ (ν.trim mS.le)) (A ×ˢ B) = _
    rw [@Measure.bind_apply Y (Y × Y) mS.ms (mY.prod mY) _ _ _ (hA.prod hB) (Kernel.aemeasurable _)]
    refine lintegral_congr fun y => ?_
    haveI := hκ_prob y
    rw [Kernel.prod_apply, Measure.prod_prod]
  rw [hrect (R ⁻¹' s) (R ⁻¹' t) (R.measurable hs) (R.measurable ht), hrect s t hs ht]
  have hκ_inv : ∀ (A : Set Y), MeasurableSet A →
      (fun y => κ y (R ⁻¹' A)) =ᵐ[ν.trim mS.le] (fun y => κ y A) := by
    intro A hA
    have h1 : ∀ᵐ y ∂ν, (κ y (R ⁻¹' A)).toReal = (ν[(R ⁻¹' A).indicator (fun _ => (1 : ℝ)) | mS.ms]) y := by
      have hce := condExp_ae_eq_integral_condExpKernel (μ := ν) mS.le
        (integrable_const (1 : ℝ) |>.indicator (R.measurable hA))
      filter_upwards [hce] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) (R.measurable hA)]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have h2 : ∀ᵐ y ∂ν, (κ y A).toReal = (ν[A.indicator (fun _ => (1 : ℝ)) | mS.ms]) y := by
      have hce := condExp_ae_eq_integral_condExpKernel (μ := ν) mS.le
        (integrable_const (1 : ℝ) |>.indicator hA)
      filter_upwards [hce] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) hA]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have hce_eq : ν[(R ⁻¹' A).indicator (fun _ => (1 : ℝ)) | mS.ms] =ᵐ[ν]
        ν[A.indicator (fun _ => (1 : ℝ)) | mS.ms] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq mS.le
        ((integrable_const (1 : ℝ)).indicator hA)
        (fun _ _ _ => integrable_condExp.integrableOn) ?_
        stronglyMeasurable_condExp.aestronglyMeasurable
      intro S hS _
      rw [setIntegral_condExp mS.le ((integrable_const (1 : ℝ)).indicator (R.measurable hA)) hS]
      have hSm : MeasurableSet S := mS.le S hS
      have hSinv : R ⁻¹' S = S := hS.2
      rw [setIntegral_indicator (R.measurable hA), setIntegral_indicator hA,
        setIntegral_const, setIntegral_const]
      congr 1
      have : S ∩ R ⁻¹' A = R ⁻¹' (S ∩ A) := by rw [Set.preimage_inter, hSinv]
      simp only [Measure.real, this, hR.measure_preimage (hSm.inter hA).nullMeasurableSet]
    have hae_ν : (fun y => κ y (R ⁻¹' A)) =ᵐ[ν] (fun y => κ y A) := by
      filter_upwards [h1, h2, hce_eq] with y hy1 hy2 hy3
      haveI := hκ_prob y
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (by rw [hy1, hy2, hy3])
    have hmeas1 : Measurable[mS.ms] (fun y => κ y (R ⁻¹' A)) := Kernel.measurable_coe κ (R.measurable hA)
    have hmeas2 : Measurable[mS.ms] (fun y => κ y A) := Kernel.measurable_coe κ hA
    rw [Filter.EventuallyEq, ae_iff] at hae_ν ⊢
    have hset : MeasurableSet[mS.ms] {y | ¬κ y (R ⁻¹' A) = κ y A} :=
      (measurableSet_eq_fun hmeas1 hmeas2).compl
    rw [trim_measurableSet_eq mS.le hset]
    exact hae_ν
  refine lintegral_congr_ae ?_
  filter_upwards [hκ_inv s hs, hκ_inv t ht] with y hys hyt
  rw [hys, hyt]

private lemma c5a_cubeMeasure_mp {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    ∀ k : ℕ, MeasurePreserving (cubeShift T k) (cubeMeasure μ T k) (cubeMeasure μ T k)
  | 0 => by
    change MeasurePreserving (cubeShift T 0) (μ.map fun x _ => x) (μ.map fun x _ => x)
    have hf : Measurable (fun (x : X) (_ : Cube 0) => x) := Measurable.of_eval fun _ => measurable_id
    refine ⟨(cubeShift T 0).measurable, ?_⟩
    rw [Measure.map_map (cubeShift T 0).measurable hf]
    have hcomp : (cubeShift T 0 : (Cube 0 → X) → (Cube 0 → X)) ∘ (fun x _ => x) =
        (fun x _ => x) ∘ T := by funext x v; rfl
    rw [hcomp, ← Measure.map_map hf hT.measurable, hT.map_eq]
  | k + 1 => by
    have ih := c5a_cubeMeasure_mp μ T hT k
    have hsq := c5a_relIndepSquare_mp_prod (cubeShift T k) ih
    let e := cubeSplitEquiv X k
    have hcomm : (cubeShift T (k + 1) : (Cube (k + 1) → X) → (Cube (k + 1) → X)) ∘ e =
        e ∘ ((cubeShift T k).prodCongr (cubeShift T k)) := by
      funext ⟨c₀, c₁⟩ v
      change T (if v 0 then c₁ (v ∘ Fin.succ) else c₀ (v ∘ Fin.succ)) =
        if v 0 then T (c₁ (v ∘ Fin.succ)) else T (c₀ (v ∘ Fin.succ))
      cases v 0 <;> rfl
    refine ⟨(cubeShift T (k + 1)).measurable, ?_⟩
    change ((relIndepSquare (cubeMeasure μ T k) _ _).map e).map (cubeShift T (k + 1)) =
      (relIndepSquare (cubeMeasure μ T k) _ _).map e
    rw [Measure.map_map (cubeShift T (k + 1)).measurable e.measurable, hcomm,
      ← Measure.map_map e.measurable ((cubeShift T k).prodCongr (cubeShift T k)).measurable,
      hsq.map_eq]

private lemma c5a_integral_comp_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : β → ℂ) (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, (∫ y, f y ∂(κ x)) ∂μ := by
  have hcomp : κ ∘ₘ μ = (μ ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd μ κ).symm
  have hf' : Integrable (fun q : α × β => f q.2) (μ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hf.1).mpr hf
  rw [hcomp, integral_map measurable_snd.aemeasurable (by rw [← hcomp]; exact hf.1),
    Measure.integral_compProd hf']

private lemma c5a_integral_relIndepSquare_mul_conj {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (mS : SubSigma Y)
    (Φ : Y → ℂ) (hΦm : Measurable Φ) (hΦ1 : ∀ y, ‖Φ y‖ ≤ 1) :
    ∫ p, Φ p.1 * conj (Φ p.2) ∂(relIndepSquare ν mS.ms mS.le) =
      ∫ y, ((‖(ν[Φ | mS.ms]) y‖ ^ 2 : ℝ) : ℂ) ∂ν := by
  let κ : @Kernel Y Y mS.ms mY := @condExpKernel Y mY _ ν _ mS.ms
  have hκ_markov : @IsMarkovKernel Y Y mS.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y mS.ms mY _ ν _
  have hκ_prob : ∀ y, IsProbabilityMeasure (κ y) := hκ_markov.isProbabilityMeasure
  have hΦint : Integrable Φ ν :=
    (integrable_const (1 : ℝ)).mono' hΦm.aestronglyMeasurable (Eventually.of_forall hΦ1)
  have hprod_meas : Measurable (fun p : Y × Y => Φ p.1 * conj (Φ p.2)) :=
    (hΦm.comp measurable_fst).mul ((Complex.continuous_conj.measurable.comp hΦm).comp measurable_snd)
  have hprod_bd : ∀ p : Y × Y, ‖Φ p.1 * conj (Φ p.2)‖ ≤ 1 := fun p => by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [hΦ1 p.1, hΦ1 p.2, norm_nonneg (Φ p.1), norm_nonneg (Φ p.2)]
  haveI : IsProbabilityMeasure (relIndepSquare ν mS.ms mS.le) :=
    relIndepSquare_isProbabilityMeasure ν mS.ms mS.le
  have hprod_int : Integrable (fun p : Y × Y => Φ p.1 * conj (Φ p.2)) (relIndepSquare ν mS.ms mS.le) :=
    (integrable_const (1 : ℝ)).mono' hprod_meas.aestronglyMeasurable (Eventually.of_forall hprod_bd)
  have htrim_fin : @IsFiniteMeasure Y mS.ms (ν.trim mS.le) := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq mS.le (@MeasurableSet.univ Y mS.ms), measure_univ]
    exact ENNReal.one_lt_top
  change ∫ p, Φ p.1 * conj (Φ p.2) ∂((κ ×ₖ κ) ∘ₘ (ν.trim mS.le)) = _
  rw [@c5a_integral_comp_kernel Y (Y × Y) mS.ms (mY.prod mY) (ν.trim mS.le) htrim_fin
    (κ ×ₖ κ) _ (fun p => Φ p.1 * conj (Φ p.2)) hprod_int]
  have hinner : ∀ y : Y,
      ∫ p, Φ p.1 * conj (Φ p.2) ∂((κ ×ₖ κ) y) =
        (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) := by
    intro y; haveI := hκ_prob y
    rw [Kernel.prod_apply, integral_prod_mul (f := Φ) (g := fun y₂ => conj (Φ y₂)), integral_conj]
  simp_rw [hinner]
  have hκ_sm : StronglyMeasurable[mS.ms] (fun y => ∫ y₁, Φ y₁ ∂(κ y)) :=
    hΦm.stronglyMeasurable.integral_kernel
  have htrim_eq : ∫ y, (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) ∂(ν.trim mS.le) =
      ∫ y, (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)) ∂ν :=
    (integral_trim mS.le (f := fun y => (∫ y₁, Φ y₁ ∂(κ y)) * conj (∫ y₂, Φ y₂ ∂(κ y)))
      (hκ_sm.mul (Complex.continuous_conj.comp_stronglyMeasurable hκ_sm))).symm
  rw [htrim_eq]
  have hce := condExp_ae_eq_integral_condExpKernel mS.le hΦint
  refine integral_congr_ae ?_
  filter_upwards [hce] with y hy
  rw [← hy, Complex.mul_conj']; push_cast; rfl

private lemma c5a_tendsto_cesaro_corr_condExp {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y) (hR : MeasurePreserving R ν ν)
    (Φ : Y → ℂ) (hΦm : Measurable Φ) (hΦ1 : ∀ y, ‖Φ y‖ ≤ 1) :
    Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => ∫ y, Φ y * conj (Φ (R^[h] y)) ∂ν))
      atTop (𝓝 (∫ y, ((‖(ν[Φ | MeasurableSpace.invariants (R : Y → Y)]) y‖ ^ 2 : ℝ) : ℂ) ∂ν)) := by
  let mS : SubSigma Y := ⟨MeasurableSpace.invariants (R : Y → Y), invariants_le_ambient _⟩
  have hinv_eq : StatLean.TimeSeries.invariantSigma (R : Y → Y) = mS.ms := rfl
  have hre_int : Integrable (fun y => (Φ y).re) ν :=
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_re.measurable.comp hΦm).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using (Complex.abs_re_le_norm (Φ y)).trans (hΦ1 y))
  have him_int : Integrable (fun y => (Φ y).im) ν :=
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_im.measurable.comp hΦm).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using (Complex.abs_im_le_norm (Φ y)).trans (hΦ1 y))
  have hΦint : Integrable Φ ν :=
    (integrable_const (1 : ℝ)).mono' hΦm.aestronglyMeasurable (Eventually.of_forall hΦ1)
  have hbre := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hR R.measurable hre_int
  have hbim := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hR R.measurable him_int
  have hre_ce : ν[fun y => (Φ y).re | mS.ms] =ᵐ[ν] fun y => ((ν[Φ | mS.ms]) y).re :=
    (Complex.reCLM.comp_condExp_comm hΦint).symm
  have him_ce : ν[fun y => (Φ y).im | mS.ms] =ᵐ[ν] fun y => ((ν[Φ | mS.ms]) y).im :=
    (Complex.imCLM.comp_condExp_comm hΦint).symm
  have hae_avg : ∀ᵐ y ∂ν,
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ => Φ (R^[h] y))) atTop (𝓝 ((ν[Φ | mS.ms]) y)) := by
    filter_upwards [hbre, hbim, hre_ce, him_ce] with y hre him hce_r hce_i
    rw [hinv_eq, hce_r] at hre; rw [hinv_eq, hce_i] at him
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hlim : (((ν[Φ | mS.ms]) y).re : ℂ) + (((ν[Φ | mS.ms]) y).im : ℂ) * Complex.I = (ν[Φ | mS.ms]) y :=
      Complex.re_add_im _
    rw [hlim] at hcomb
    exact hcomb.congr fun H => c5a_cesaro_birkhoff R Φ H y
  have hswap : ∀ H : ℕ,
      cesaro H (fun h : ℕ => ∫ y, Φ y * conj (Φ (R^[h] y)) ∂ν) =
        ∫ y, Φ y * conj (cesaro H (fun h : ℕ => Φ (R^[h] y))) ∂ν := by
    intro H; unfold cesaro
    have hint_k : ∀ k ∈ Finset.range H, Integrable (fun y => Φ y * conj (Φ (R^[k] y))) ν := fun k _ =>
      (integrable_const (1 : ℝ)).mono'
        (hΦm.mul ((Complex.continuous_conj.measurable.comp hΦm).comp (R.measurable.iterate k))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [hΦ1 y, hΦ1 (R^[k] y), norm_nonneg (Φ y), norm_nonneg (Φ (R^[k] y))])
    rw [← integral_finset_sum (Finset.range H) hint_k, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdom : Tendsto (fun H : ℕ => ∫ y, Φ y * conj (cesaro H (fun h : ℕ => Φ (R^[h] y))) ∂ν)
      atTop (𝓝 (∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro H
      refine (hΦm.mul (Complex.continuous_conj.measurable.comp ?_)).aestronglyMeasurable
      unfold cesaro
      exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hΦm.comp (R.measurable.iterate k))
    · intro H; refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_conj]
      have havg1 : ‖cesaro H (fun h : ℕ => Φ (R^[h] y))‖ ≤ 1 := by
        unfold cesaro
        by_cases hH : H = 0
        · simp [hH]
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
          calc (H : ℝ)⁻¹ * ‖∑ k ∈ Finset.range H, Φ (R^[k] y)‖
              ≤ (H : ℝ)⁻¹ * ∑ k ∈ Finset.range H, ‖Φ (R^[k] y)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ (H : ℝ)⁻¹ * ∑ _k ∈ Finset.range H, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hΦ1 _) (by positivity)
            _ = 1 := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hH)
      nlinarith [hΦ1 y, norm_nonneg (Φ y), norm_nonneg (cesaro H (fun h : ℕ => Φ (R^[h] y)))]
    · filter_upwards [hae_avg] with y hy
      exact tendsto_const_nhds.mul (Complex.continuous_conj.tendsto _ |>.comp hy)
  have heq_lim : ∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν =
      ∫ y, ((‖(ν[Φ | mS.ms]) y‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    have hce_sm : StronglyMeasurable[mS.ms] (ν[Φ | mS.ms]) := stronglyMeasurable_condExp
    have hce_bd : ∀ᵐ y ∂ν, ‖(ν[Φ | mS.ms]) y‖ ≤ 1 := by
      have h1 := norm_condExp_le (m := mS.ms) (μ := ν) Φ
      have h2 : ν[fun y => ‖Φ y‖ | mS.ms] ≤ᵐ[ν] ν[fun _ : Y => (1 : ℝ) | mS.ms] :=
        condExp_mono hΦint.norm (integrable_const 1) (Eventually.of_forall hΦ1)
      have hc : ν[fun _ : Y => (1 : ℝ) | mS.ms] = fun _ => (1 : ℝ) := condExp_const mS.le (1 : ℝ)
      filter_upwards [h1, h2] with y hy1 hy2
      exact (hy1.trans hy2).trans (by rw [hc])
    have hce_conj_bd : ∀ᵐ y ∂ν, ‖conj ((ν[Φ | mS.ms]) y)‖ ≤ 1 :=
      hce_bd.mono fun y hy => by simpa [Complex.norm_conj] using hy
    have h1 : ∫ y, Φ y * conj ((ν[Φ | mS.ms]) y) ∂ν = ∫ y, conj ((ν[Φ | mS.ms]) y) * Φ y ∂ν :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    rw [h1, c5a_integral_mul_condExp_eq_complex (mS := mS)
      (Complex.continuous_conj.comp_stronglyMeasurable hce_sm) hce_conj_bd hΦint
      (Eventually.of_forall hΦ1)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [Complex.conj_mul']; push_cast; rfl
  rw [← heq_lim]
  exact hdom.congr fun H => (hswap H).symm

private abbrev C5aDiskVal : Type := Metric.closedBall (0 : ℂ) 1
private abbrev C5aDiskShift : Type := ℤ → C5aDiskVal

private def c5aDiskShiftHomeo : C5aDiskShift ≃ₜ C5aDiskShift where
  toFun ω k := ω (k + 1)
  invFun ω k := ω (k - 1)
  left_inv ω := by funext k; simp
  right_inv ω := by funext k; simp
  continuous_toFun := continuous_pi fun k => continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k => continuous_apply (k - 1)

private lemma c5a_real_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) : ∏ i ∈ s, u i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have h1a := h1 a (Finset.mem_insert_self a s)
    have h0s : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∏ i ∈ s, u i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma c5a_norm_cesaro_le_one {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ) :
    ‖cesaro N u‖ ≤ 1 := by
  unfold cesaro
  by_cases hN : N = 0
  · simp [hN]
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, u n‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖u n‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hu _) (by positivity)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)

lemma c5a_norm_cesaro_le_real_avg (u : ℕ → ℂ) (N : ℕ) :
    ‖cesaro N u‖ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖u n‖ := by
  unfold cesaro
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private lemma c5a_exists_empirical_disk_measure (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (l : ℕ) (c : (Fin l → ℤ) → ℂ)
    (hc : ∀ h : Fin l → ℤ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Cube l, conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) :
    ∃ (θ : Measure C5aDiskShift) (_ : IsProbabilityMeasure θ),
      MeasurePreserving c5aDiskShiftHomeo.toMeasurableEquiv θ θ ∧
      ∀ h : Fin l → ℤ,
        c h = ∫ ω, (∏ v : Cube l, conjPow (boolWeight v)
          ((ω (∑ r : Fin l, if v r then h r else 0) : C5aDiskVal) : ℂ)) ∂θ := by
  letI : MetricSpace C5aDiskShift := TopologicalSpace.metrizableSpaceMetric C5aDiskShift
  haveI : CompactSpace C5aDiskShift := inferInstance
  let x₀ : C5aDiskShift := fun k => ⟨a k, by simpa using ha k⟩
  let νN : ℕ → ProbabilityMeasure C5aDiskShift := fun N =>
    ⟨(((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1),
        Measure.dirac ((c5aDiskShiftHomeo^[n]) x₀),
      ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        have hsum : (∑ n ∈ Finset.range (N + 1),
            Measure.dirac ((c5aDiskShiftHomeo^[n]) x₀)) Set.univ = ((N + 1 : ℕ) : ℝ≥0∞) := by
          clear * -
          induction (N + 1) with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Measure.add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ]
            simp
        rw [hsum]
        exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩⟩
  obtain ⟨θp, _, φ, hφ_mono, hφ_tendsto⟩ := isCompact_univ.tendsto_subseq (fun N => Set.mem_univ (νN N))
  let θ : Measure C5aDiskShift := (θp : Measure C5aDiskShift)
  haveI : IsProbabilityMeasure θ := θp.prop
  have hint_νN : ∀ (N : ℕ) (f : C(C5aDiskShift, ℂ)),
      ∫ ω, f ω ∂(νN N : Measure C5aDiskShift) =
        cesaro (N + 1) (fun n : ℕ => f ((c5aDiskShiftHomeo^[n]) x₀)) := by
    intro N f
    have hsum_int : ∀ (m : ℕ),
        ∫ ω, f ω ∂(∑ n ∈ Finset.range m, Measure.dirac ((c5aDiskShiftHomeo^[n]) x₀)) =
          ∑ n ∈ Finset.range m, f ((c5aDiskShiftHomeo^[n]) x₀) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hd : Integrable f (Measure.dirac ((c5aDiskShiftHomeo^[m]) x₀)) :=
          integrable_dirac enorm_lt_top
        have h1 : Integrable f (∑ n ∈ Finset.range m, Measure.dirac ((c5aDiskShiftHomeo^[n]) x₀)) := by
          clear ih hd
          induction m with
          | zero => simp [integrable_zero_measure]
          | succ m ih' =>
            rw [Finset.sum_range_succ]
            exact ih'.add_measure (integrable_dirac enorm_lt_top)
        rw [integral_add_measure h1 hd, ih, integral_dirac]
    change ∫ ω, f ω ∂((((N + 1 : ℕ) : ℝ≥0∞)⁻¹) •
      ∑ n ∈ Finset.range (N + 1), Measure.dirac ((c5aDiskShiftHomeo^[n]) x₀)) = _
    rw [integral_smul_measure, hsum_int (N + 1)]
    unfold cesaro
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]; push_cast; rfl
  have htendsto_C : ∀ f : C(C5aDiskShift, ℂ),
      Tendsto (fun k => ∫ ω, f ω ∂(νN (φ k) : Measure C5aDiskShift)) atTop (𝓝 (∫ ω, f ω ∂θ)) := by
    intro f
    let fre : BoundedContinuousFunction C5aDiskShift ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => (f ω).re, Complex.continuous_re.comp f.continuous⟩
    let fim : BoundedContinuousFunction C5aDiskShift ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun ω => (f ω).im, Complex.continuous_im.comp f.continuous⟩
    have hre := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fre
    have him := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) fim
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hIntC : ∀ (μ : Measure C5aDiskShift) [IsProbabilityMeasure μ],
        ((∫ ω, fre ω ∂μ : ℝ) : ℂ) + ((∫ ω, fim ω ∂μ : ℝ) : ℂ) * Complex.I = ∫ ω, f ω ∂μ := by
      intro μ _
      have hint : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hr : ∫ ω, fre ω ∂μ = (∫ ω, f ω ∂μ).re := Complex.reCLM.integral_comp_comm hint
      have hi : ∫ ω, fim ω ∂μ = (∫ ω, f ω ∂μ).im := Complex.imCLM.integral_comp_comm hint
      rw [hr, hi]
      exact Complex.re_add_im _
    rw [hIntC θ] at hcomb
    exact hcomb.congr fun k => hIntC (νN (φ k) : Measure C5aDiskShift)
  have hiter_eval : ∀ (n : ℕ) (k : ℤ), ((c5aDiskShiftHomeo^[n]) x₀ k : ℂ) = a ((n : ℤ) + k) := by
    intro n; induction n with
    | zero => intro k; simp [x₀]
    | succ n ih =>
      intro k; rw [Function.iterate_succ_apply']
      change ((c5aDiskShiftHomeo^[n]) x₀ (k + 1) : ℂ) = a (((n + 1 : ℕ) : ℤ) + k)
      rw [ih (k + 1)]; congr 1; push_cast; ring
  have hmp : MeasurePreserving c5aDiskShiftHomeo.toMeasurableEquiv θ θ := by
    refine ⟨c5aDiskShiftHomeo.continuous.measurable, ?_⟩
    haveI : IsProbabilityMeasure (θ.map c5aDiskShiftHomeo) := isProb_map c5aDiskShiftHomeo.continuous.measurable
    let θS : ProbabilityMeasure C5aDiskShift := ⟨θ.map c5aDiskShiftHomeo, inferInstance⟩
    have heq : θS = θp := by
      have ht : Tendsto (fun _ : ℕ => θS) atTop (𝓝 θp) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
          have hf_eq : ∫ ω, f ω ∂(θS : Measure C5aDiskShift) = ∫ ω, f ω ∂θ := by
            change ∫ ω, f ω ∂(θ.map c5aDiskShiftHomeo) = ∫ ω, f ω ∂θ
            rw [integral_map c5aDiskShiftHomeo.continuous.measurable.aemeasurable
              f.continuous.aestronglyMeasurable]
            let fC : C(C5aDiskShift, ℂ) := ⟨fun ω => (f ω : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
            let fSC : C(C5aDiskShift, ℂ) := ⟨fun ω => (f (c5aDiskShiftHomeo ω) : ℂ),
              Complex.continuous_ofReal.comp (f.continuous.comp c5aDiskShiftHomeo.continuous)⟩
            have hdiff0 : Tendsto (fun k => ∫ ω, fSC ω ∂(νN (φ k) : Measure C5aDiskShift) -
                ∫ ω, fC ω ∂(νN (φ k) : Measure C5aDiskShift)) atTop (𝓝 0) := by
              have htel : ∀ N : ℕ,
                  ∫ ω, fSC ω ∂(νN N : Measure C5aDiskShift) - ∫ ω, fC ω ∂(νN N : Measure C5aDiskShift) =
                    (((N + 1 : ℕ) : ℂ)⁻¹) * (fC ((c5aDiskShiftHomeo^[N + 1]) x₀) - fC x₀) := by
                intro N; rw [hint_νN N fSC, hint_νN N fC]; unfold cesaro
                rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
                have hsh : ∀ n : ℕ, fSC ((c5aDiskShiftHomeo^[n]) x₀) = fC ((c5aDiskShiftHomeo^[n + 1]) x₀) := by
                  intro n; simp [fSC, fC, Function.iterate_succ_apply']
                simp_rw [hsh]
                exact Finset.sum_range_sub (fun n => fC ((c5aDiskShiftHomeo^[n]) x₀)) (N + 1)
              have hbd : ∀ N : ℕ, ‖∫ ω, fSC ω ∂(νN N : Measure C5aDiskShift) -
                  ∫ ω, fC ω ∂(νN N : Measure C5aDiskShift)‖ ≤ 2 * ‖f‖ / ((N : ℝ) + 1) := by
                intro N
                rw [htel N, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul,
                  show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc ‖fC ((c5aDiskShiftHomeo^[N + 1]) x₀) - fC x₀‖
                    ≤ ‖fC ((c5aDiskShiftHomeo^[N + 1]) x₀)‖ + ‖fC x₀‖ := norm_sub_le _ _
                  _ ≤ ‖f‖ + ‖f‖ := by gcongr <;> simpa [fC] using f.norm_coe_le_norm _
                  _ = 2 * ‖f‖ := by ring
              have h0 : Tendsto (fun N : ℕ => 2 * ‖f‖ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              exact squeeze_zero_norm (fun k => hbd (φ k)) (h0.comp hφ_mono.tendsto_atTop)
            have hdiff_lim := (htendsto_C fSC).sub (htendsto_C fC)
            have hCeq : ∫ ω, fSC ω ∂θ = ∫ ω, fC ω ∂θ := sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0)
            have h1 : ∫ ω, fSC ω ∂θ = ((∫ ω, f (c5aDiskShiftHomeo ω) ∂θ : ℝ) : ℂ) := integral_ofReal
            have h2 : ∫ ω, fC ω ∂θ = ((∫ ω, f ω ∂θ : ℝ) : ℂ) := integral_ofReal
            exact Complex.ofReal_injective (by rw [← h1, ← h2, hCeq])
          rw [hf_eq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds ht
    exact congrArg Subtype.val heq
  refine ⟨θ, inferInstance, hmp, fun h => ?_⟩
  let Fh : C(C5aDiskShift, ℂ) :=
    ⟨fun ω => ∏ v : Cube l, conjPow (boolWeight v)
        ((ω (∑ r : Fin l, if v r then h r else 0) : C5aDiskVal) : ℂ),
      continuous_finsetProd _ fun v _ => by
        unfold conjPow; split_ifs
        · exact continuous_subtype_val.comp (continuous_apply _)
        · exact Complex.continuous_conj.comp (continuous_subtype_val.comp (continuous_apply _))⟩
  have h1 := htendsto_C Fh
  have h2 : Tendsto (fun k => ∫ ω, Fh ω ∂(νN (φ k) : Measure C5aDiskShift)) atTop (𝓝 (c h)) := by
    have hshift : Tendsto (fun N => cesaro (N + 1) (fun n : ℕ =>
        ∏ v : Cube l, conjPow (boolWeight v) (a ((n : ℤ) + ∑ r : Fin l, if v r then h r else 0))))
        atTop (𝓝 (c h)) := (hc h).comp (tendsto_add_atTop_nat 1)
    refine (hshift.comp hφ_mono.tendsto_atTop).congr fun k => ?_
    rw [hint_νN (φ k) Fh]; unfold cesaro
    refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun v _ => ?_)
    simp only [Fh, ContinuousMap.coe_mk, hiter_eval]
  exact tendsto_nhds_unique h2 h1

private lemma c5a_exists_iterated_cesaro_cube_limits (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (l : ℕ) (hl : 2 ≤ l) (c : (Fin l → ℤ) → ℂ)
    (hc : ∀ h : Fin l → ℤ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        ∏ ω : Cube l, conjPow (boolWeight ω) (a ((n : ℤ) + ∑ r : Fin l, if ω r then h r else 0))))
        atTop (𝓝 (c h))) :
    ∃ (val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ),
      (∀ h : Fin l → ℤ, val 0 (Nat.zero_le l) h = c h) ∧
      (∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ), ‖val k hk tail‖ ≤ 1) ∧
      (∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          val k (Nat.le_of_lt hk)
            (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
          atTop (𝓝 (val (k + 1) hk tail))) ∧
      0 ≤ (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∧
      (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).im = 0 := by
  obtain ⟨θ, _, hθ_mp, hθ_c⟩ := c5a_exists_empirical_disk_measure a ha l c hc
  let σ : C5aDiskShift ≃ᵐ C5aDiskShift := c5aDiskShiftHomeo.toMeasurableEquiv
  let ψ : ∀ m : ℕ, (Fin m → ℤ) → C5aDiskShift → ℂ := fun m tail ω =>
    ∏ u : Cube m, conjPow (boolWeight u)
      ((ω (∑ r : Fin m, if u r then tail r else 0) : C5aDiskVal) : ℂ)
  have hψ_meas : ∀ m tail, Measurable (ψ m tail) := fun m tail =>
    Finset.measurable_prod _ fun u _ => by
      unfold conjPow; split_ifs
      · exact continuous_subtype_val.measurable.comp (measurable_pi_apply _)
      · exact Complex.continuous_conj.measurable.comp
          (continuous_subtype_val.measurable.comp (measurable_pi_apply _))
  have hψ_bd : ∀ m tail ω, ‖ψ m tail ω‖ ≤ 1 := fun m tail ω => by
    rw [norm_prod]
    exact c5a_real_prod_le_one (Finset.univ : Finset (Cube m)) _
      (fun _ _ => norm_nonneg _) fun u _ => by
        rw [c5a_norm_conjPow]; exact mem_closedBall_zero_iff.mp (ω _).2
  let cubeEval : ∀ k m : ℕ, (Fin m → ℤ) → (Cube k → C5aDiskShift) → ℂ := fun k m tail w =>
    ∏ v : Cube k, conjPow (boolWeight v) (ψ m tail (w v))
  have hcubeEval_meas : ∀ k m tail, Measurable (cubeEval k m tail) := fun k m tail =>
    Finset.measurable_prod _ fun v _ => by
      unfold conjPow; split_ifs
      · exact (hψ_meas m tail).comp (measurable_pi_apply v)
      · exact Complex.continuous_conj.measurable.comp ((hψ_meas m tail).comp (measurable_pi_apply v))
  have hcubeEval_bd : ∀ k m tail w, ‖cubeEval k m tail w‖ ≤ 1 := fun k m tail w => by
    rw [norm_prod]
    exact c5a_real_prod_le_one (Finset.univ : Finset (Cube k)) _
      (fun _ _ => norm_nonneg _) fun v _ => by
        rw [c5a_norm_conjPow]; exact hψ_bd m tail (w v)
  let val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ := fun k _ tail =>
    ∫ w, cubeEval k (l - k) tail w ∂(cubeMeasure θ σ k)
  have hval_last : ∀ (k : ℕ) (hk : l = k + 1),
      val (k + 1) (hk ▸ le_rfl) (fun i => (i.cast (by omega)).elim0) =
        ((∫ y, ‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
          MeasurableSpace.invariants (cubeShift σ k : (Cube k → C5aDiskShift) → (Cube k → C5aDiskShift))]) y‖ ^ 2
          ∂(cubeMeasure θ σ k) : ℝ) : ℂ) := by
    rintro k rfl
    have hval_eq0 : val (k + 1) le_rfl (fun i => (i.cast (Nat.sub_self (k + 1))).elim0) =
        ∫ w, cubeEval (k + 1) 0 Fin.elim0 w ∂(cubeMeasure θ σ (k + 1)) := by
      have haux : ∀ (m : ℕ) (_ : m = 0) (f : Fin m → ℤ),
          cubeEval (k + 1) m f = cubeEval (k + 1) 0 Fin.elim0 := by
        rintro _ rfl f; congr 1; funext i; exact i.elim0
      dsimp only [val]; rw [haux _ (Nat.sub_self (k + 1)) _]
    have hof : ∫ y, ((‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → C5aDiskShift) → (Cube k → C5aDiskShift))]) y‖ ^ 2 : ℝ) : ℂ)
        ∂(cubeMeasure θ σ k) =
      ((∫ y, ‖((cubeMeasure θ σ k)[cubeEval k 0 Fin.elim0 |
        MeasurableSpace.invariants (cubeShift σ k : (Cube k → C5aDiskShift) → (Cube k → C5aDiskShift))]) y‖ ^ 2
        ∂(cubeMeasure θ σ k) : ℝ) : ℂ) := integral_ofReal
    rw [hval_eq0, ← hof,
      ← c5a_integral_relIndepSquare_mul_conj (cubeMeasure θ σ k) ⟨_, invariants_le_ambient _⟩
        (cubeEval k 0 Fin.elim0) (hcubeEval_meas k 0 Fin.elim0) (hcubeEval_bd k 0 Fin.elim0)]
    change ∫ w, cubeEval (k + 1) 0 Fin.elim0 w
        ∂((relIndepSquare (cubeMeasure θ σ k) _ _).map (cubeSplitEquiv C5aDiskShift k)) = _
    rw [integral_map (cubeSplitEquiv C5aDiskShift k).measurable.aemeasurable
      (hcubeEval_meas (k + 1) 0 Fin.elim0).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ⟨w₀, w₁⟩ => ?_)
    dsimp only [cubeEval]
    let e : Bool × Cube k ≃ Cube (k + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, v ∘ Fin.succ)
        left_inv := fun ⟨b, v⟩ => by ext <;> simp
        right_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.prod_equiv e
      (fun p => conjPow (boolWeight (e p)) (ψ 0 Fin.elim0 (cubeSplitEquiv C5aDiskShift k (w₀, w₁) (e p))))
      (fun v => conjPow (boolWeight v) (ψ 0 Fin.elim0 (cubeSplitEquiv C5aDiskShift k (w₀, w₁) v))) (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, c5a_boolWeight_cons_false]
    · exact Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, c5a_boolWeight_cons_true, c5a_conjPow_succ]
  refine ⟨val, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hconst_meas : Measurable (fun (x : C5aDiskShift) (_ : Cube 0) => x) :=
      Measurable.of_eval fun _ => measurable_id
    change ∫ w, cubeEval 0 l h w ∂(θ.map (fun (x : C5aDiskShift) (_ : Cube 0) => x)) = c h
    rw [integral_map hconst_meas.aemeasurable (hcubeEval_meas 0 l h).aestronglyMeasurable, hθ_c h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [cubeEval, boolWeight, conjPow, ψ]
  · intro k hk tail
    calc ‖val k hk tail‖
        ≤ ∫ w, ‖cubeEval k (l - k) tail w‖ ∂(cubeMeasure θ σ k) := norm_integral_le_integral_norm _
      _ ≤ ∫ _w, (1 : ℝ) ∂(cubeMeasure θ σ k) :=
          integral_mono
            ((integrable_const (1 : ℝ)).mono' (hcubeEval_meas k (l - k) tail).norm.aestronglyMeasurable
              (Eventually.of_forall fun w => by simp [hcubeEval_bd k (l - k) tail w]))
            (integrable_const 1) (fun w => hcubeEval_bd k (l - k) tail w)
      _ = 1 := by simp
  · intro k hk tail
    let m' : ℕ := l - (k + 1)
    have hmk : l - k = m' + 1 := by omega
    let Φ : (Cube k → C5aDiskShift) → ℂ := cubeEval k m' tail
    have hΦm : Measurable Φ := hcubeEval_meas k m' tail
    have hΦ1 : ∀ w, ‖Φ w‖ ≤ 1 := hcubeEval_bd k m' tail
    have hmpk := c5a_cubeMeasure_mp θ σ hθ_mp k
    have ht := c5a_tendsto_cesaro_corr_condExp (cubeMeasure θ σ k) (cubeShift σ k) hmpk Φ hΦm hΦ1
    have hlim_eq :
        ∫ y, ((‖((cubeMeasure θ σ k)[Φ | MeasurableSpace.invariants (cubeShift σ k : (Cube k → C5aDiskShift) → (Cube k → C5aDiskShift))]) y‖ ^ 2 : ℝ) : ℂ) ∂(cubeMeasure θ σ k) =
          val (k + 1) hk tail := by
      rw [← c5a_integral_relIndepSquare_mul_conj (cubeMeasure θ σ k) ⟨_, invariants_le_ambient _⟩ Φ hΦm hΦ1]
      change ∫ p, Φ p.1 * conj (Φ p.2) ∂(relIndepSquare (cubeMeasure θ σ k) _ _) =
        ∫ w, cubeEval (k + 1) m' tail w ∂((relIndepSquare (cubeMeasure θ σ k) _ _).map (cubeSplitEquiv C5aDiskShift k))
      rw [integral_map (cubeSplitEquiv C5aDiskShift k).measurable.aemeasurable
        (hcubeEval_meas (k + 1) m' tail).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ⟨w₀, w₁⟩ => ?_)
      dsimp only [Φ, cubeEval]
      let e : Bool × Cube k ≃ Cube (k + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun v => (v 0, v ∘ Fin.succ)
          left_inv := fun ⟨b, v⟩ => by ext <;> simp
          right_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.prod_equiv e
        (fun p => conjPow (boolWeight (e p)) (ψ m' tail (cubeSplitEquiv C5aDiskShift k (w₀, w₁) (e p))))
        (fun v => conjPow (boolWeight v) (ψ m' tail (cubeSplitEquiv C5aDiskShift k (w₀, w₁) v))) (fun _ => rfl)]
      rw [Fintype.prod_prod_type, Fintype.prod_bool, map_prod]
      conv_rhs => rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, c5a_boolWeight_cons_false]
      · exact Finset.prod_congr rfl fun v _ => by simp [e, cubeSplitEquiv, c5a_boolWeight_cons_true, c5a_conjPow_succ]
    rw [hlim_eq] at ht
    refine ht.congr fun H => ?_
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [Φ, cubeEval]
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← c5a_conjPow_conj, ← c5a_conjPow_mul]; congr 1
    have hshift_w : ((cubeShift σ k)^[h] w) v = (c5aDiskShiftHomeo^[h]) (w v) := by
      clear * -; induction h with
      | zero => rfl
      | succ h ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change c5aDiskShiftHomeo (((cubeShift σ k)^[h] w) v) = _; rw [ih]
    have hshift_eval : ∀ (ω : C5aDiskShift) (n : ℕ) (z : ℤ),
        ((c5aDiskShiftHomeo^[n]) ω z : ℂ) = (ω ((n : ℤ) + z) : ℂ) := by
      intro ω n; induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z; rw [Function.iterate_succ_apply']
        change ((c5aDiskShiftHomeo^[n]) ω (z + 1) : ℂ) = (ω (((n + 1 : ℕ) : ℤ) + z) : ℂ)
        rw [ih (z + 1)]; congr 2; push_cast; ring
    rw [hshift_w]; dsimp only [ψ]
    let e : Bool × Cube m' ≃ Cube (l - k) :=
      { toFun := fun p i => Fin.cons (α := fun _ => Bool) p.1 p.2 (i.cast hmk)
        invFun := fun u => (u (Fin.cast hmk.symm 0), fun j => u (Fin.cast hmk.symm j.succ))
        left_inv := fun ⟨b, u⟩ => Prod.ext (by simp) (by funext j; simp)
        right_inv := fun u => by
          funext i
          have hcast : ∀ j : Fin (m' + 1),
              Fin.cons (α := fun _ => Bool) (u (Fin.cast hmk.symm 0))
                (fun r => u (Fin.cast hmk.symm r.succ)) j = u (Fin.cast hmk.symm j) := by
            intro j; refine Fin.cases ?_ ?_ j <;> simp
          dsimp only; rw [hcast (i.cast hmk)]; simp }
    rw [← Fintype.prod_equiv e
      (fun p => conjPow (boolWeight (e p)) ((w v (∑ r : Fin (l - k), if e p r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) : C5aDiskVal) : ℂ))
      (fun u => conjPow (boolWeight u) ((w v (∑ r : Fin (l - k), if u r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) : C5aDiskVal) : ℂ))
      (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, map_prod]
    conv_rhs => rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun u _ => ?_
      have hbw : boolWeight (e (false, u)) = boolWeight u := by
        have h1 : boolWeight (e (false, u)) = boolWeight (Fin.cons (α := fun _ => Bool) false u) := by
          unfold boolWeight
          refine Finset.card_bij (fun r _ => r.cast hmk) ?_ ?_ ?_
          · intro r hr; simpa [e] using hr
          · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
          · intro j hj; exact ⟨j.cast hmk.symm, by simpa [e] using hj, by ext; simp⟩
        rw [h1, c5a_boolWeight_cons_false]
      have hsum : (∑ r : Fin (l - k), if e (false, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) =
          ∑ r : Fin m', if u r then tail r else 0 := by
        rw [Fintype.sum_equiv (finCongr hmk)
          (fun r => if e (false, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0)
          (fun j => if Fin.cons (α := fun _ => Bool) false u j then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail j else 0)
          (fun r => by simp [e])]
        rw [Fin.sum_univ_succ]; simp
      rw [hbw, hsum]
    · refine Finset.prod_congr rfl fun u _ => ?_
      have hbw : boolWeight (e (true, u)) = boolWeight u + 1 := by
        have h1 : boolWeight (e (true, u)) = boolWeight (Fin.cons (α := fun _ => Bool) true u) := by
          unfold boolWeight
          refine Finset.card_bij (fun r _ => r.cast hmk) ?_ ?_ ?_
          · intro r hr; simpa [e] using hr
          · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
          · intro j hj; exact ⟨j.cast hmk.symm, by simpa [e] using hj, by ext; simp⟩
        rw [h1, c5a_boolWeight_cons_true]
      have hsum : (∑ r : Fin (l - k), if e (true, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0) =
          (h : ℤ) + ∑ r : Fin m', if u r then tail r else 0 := by
        rw [Fintype.sum_equiv (finCongr hmk)
          (fun r => if e (true, u) r then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (r.cast hmk) else 0)
          (fun j => if Fin.cons (α := fun _ => Bool) true u j then Fin.cons (α := fun _ => ℤ) (h : ℤ) tail j else 0)
          (fun r => by simp [e])]
        rw [Fin.sum_univ_succ]; simp
      rw [hbw, c5a_conjPow_succ, hsum, hshift_eval]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [hval_last k rfl, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [hval_last k rfl, Complex.ofReal_im]

private lemma c5a_uniformityPowerMod_nonneg_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ) (l : ℕ)
    (v : X → ℂ) (hvm : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1) :
    0 ≤ uniformityPowerMod μ T c l v ∧ uniformityPowerMod μ T c l v ≤ 1 := by
  induction l generalizing v with
  | zero => simp [uniformityPowerMod]
  | succ l ih =>
    cases l with
    | zero =>
      dsimp only [uniformityPowerMod]
      refine ⟨sq_nonneg _, ?_⟩
      have hce_le : eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ ≤ eLpNorm v 2 μ :=
        eLpNorm_condExp_le_eLpNorm v one_le_two
      have hv_le1 : eLpNorm v 2 μ ≤ 1 := by
        calc eLpNorm v 2 μ ≤ eLpNorm v ⊤ μ := eLpNorm_le_eLpNorm_of_exponent_le le_top
          _ ≤ 1 := by
              rw [eLpNorm_exponent_top hvm.aestronglyMeasurable]
              simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (Eventually.of_forall hv1)
      have hto : (eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal ≤ 1 := by
        have hle := hce_le.trans hv_le1
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (μ[v | MeasurableSpace.invariants (intIter T c)]) 2 μ)]
    | succ l' =>
      dsimp only [uniformityPowerMod]
      have hterm : ∀ h : ℤ,
          0 ≤ uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x)) ∧
          uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x)) ≤ 1 := fun h =>
        ih (fun x => v (intIter T h x) * conj (v x))
          ((hvm.comp (measurable_intIter T h)).mul (Complex.continuous_conj.measurable.comp hvm))
          (fun x => by
            rw [norm_mul, Complex.norm_conj]
            nlinarith [hv1 (intIter T h x), hv1 x, norm_nonneg (v (intIter T h x)), norm_nonneg (v x)])
      have havg_bounds : ∀ H : ℕ,
          0 ≤ (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1) ∧
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1) ≤ 1 := by
        intro H
        have hden : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
        refine ⟨div_nonneg (Finset.sum_nonneg fun h _ => (hterm h).1) hden.le, ?_⟩
        rw [div_le_one hden]
        have hcard : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = 2 * (H : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
          rw [this]; push_cast; ring
        calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))
            ≤ ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (1 : ℝ) :=
              Finset.sum_le_sum fun h _ => (hterm h).2
          _ = 2 * (H : ℝ) + 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun H : ℕ =>
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1)) :=
        ⟨1, eventually_map.mpr (Eventually.of_forall fun H => (havg_bounds H).2)⟩
      have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun H : ℕ =>
          (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            uniformityPowerMod μ T c (l' + 1) (fun x => v (intIter T h x) * conj (v x))) /
            (2 * (H : ℝ) + 1)) :=
        Filter.isCoboundedUnder_le_of_le atTop (fun H => (havg_bounds H).1)
      refine ⟨?_, ?_⟩
      · exact Filter.le_limsup_of_le hbdd_above (fun b hb => by
          obtain ⟨H, hH⟩ := (Filter.eventually_atTop.mp hb)
          exact (havg_bounds H).1.trans (hH H le_rfl))
      · exact Filter.limsup_le_of_le hbdd_below (Eventually.of_forall fun H => (havg_bounds H).2)

private lemma c5a_avg_rpow_le_rpow_avg {u : ℕ → ℝ} (hu : ∀ h, 0 ≤ u h)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {H : ℕ} (hH : 1 ≤ H) :
    (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α ≤
      ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h) ^ α := by
  have hconc := Real.concaveOn_rpow hα0 hα1
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hle := hconc.le_map_sum (t := Finset.range H) (w := fun _ => (H : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr hHpos.le)
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hHpos.ne'])
    (fun h _ => hu h)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hle

private lemma c5a_uniformityPowerMod_cesaro_step {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ)
    (r : ℕ) (hr : 1 ≤ r) (step : ℤ) (hstep : step ≠ 0)
    (v : X → ℂ) (hvm : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (w : ℕ → ℂ) (L : ℂ) (hwL : Tendsto (fun H => cesaro H w) atTop (𝓝 L))
    (hw_bd : ∀ h : ℕ, ‖w h‖ ≤
      C * (uniformityPowerMod μ T c r (fun x => v (intIter T (step * (h : ℤ)) x) * conj (v x))) ^ α) :
    ‖L‖ ≤ C * (3 * (step.natAbs : ℝ) * uniformityPowerMod μ T c (r + 1) v) ^ α := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set U := uniformityPowerMod μ T c (r' + 2) v
  have hstep_pos : 1 ≤ step.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hstep)
  have hstep_real : (1 : ℝ) ≤ (step.natAbs : ℝ) := by exact_mod_cast hstep_pos
  have hS_bd : ∀ M : ℕ,
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1) ≤ 1 := by
    intro M
    have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    rw [div_le_one hden]
    have hcard : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = 2 * (M : ℝ) + 1 := by
      rw [Int.card_Icc]
      have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [this]; push_cast; ring
    calc ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))
        ≤ ∑ _m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => (c5a_uniformityPowerMod_nonneg_le_one μ T c (r' + 1) _
            ((hvm.comp (measurable_intIter T m)).mul (Complex.continuous_conj.measurable.comp hvm))
            (fun x => by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              rw [norm_mul, Complex.norm_conj]
              nlinarith [hv1 (intIter T m x), hv1 x, norm_nonneg (v (intIter T m x)), norm_nonneg (v x)])).2
      _ = 2 * (M : ℝ) + 1 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun M : ℕ =>
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
        (2 * (M : ℝ) + 1)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall hS_bd)⟩
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖L‖ ≤ C * (3 * (step.natAbs : ℝ) * (U + ε)) ^ α := by
    intro ε hε
    have hevM : ∀ᶠ M : ℕ in atTop,
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) /
          (2 * (M : ℝ) + 1) < U + ε :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right U hε) hbdd
    have hmul_tendsto : Tendsto (fun H : ℕ => step.natAbs * H) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun H hH => by nlinarith⟩
    have hevH : ∀ᶠ H : ℕ in atTop, ‖cesaro H w‖ ≤ C * (3 * (step.natAbs : ℝ) * (U + ε)) ^ α := by
      filter_upwards [hmul_tendsto.eventually hevM, Filter.eventually_ge_atTop (1 : ℕ)] with H hM hH1
      let M := step.natAbs * H
      let u : ℕ → ℝ := fun h =>
        uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T (step * (h : ℤ)) x) * conj (v x))
      have hu0 : ∀ h, 0 ≤ u h := fun h =>
        (c5a_uniformityPowerMod_nonneg_le_one μ T c (r' + 1) _
          ((hvm.comp (measurable_intIter T _)).mul (Complex.continuous_conj.measurable.comp hvm))
          (fun x => by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [norm_mul, Complex.norm_conj]
            nlinarith [hv1 (intIter T (step * (h : ℤ)) x), hv1 x,
              norm_nonneg (v (intIter T (step * (h : ℤ)) x)), norm_nonneg (v x)])).1
      have h1 : ‖cesaro H w‖ ≤ C * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α) := by
        calc ‖cesaro H w‖ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ‖w h‖ := c5a_norm_cesaro_le_real_avg w H
          _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, C * (u h) ^ α :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hw_bd h) (by positivity)
          _ = C * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, (u h) ^ α) := by rw [← Finset.mul_sum]; ring
      have h2 := c5a_avg_rpow_le_rpow_avg hu0 hα0.le hα1 hH1
      have hsum_le : ∑ h ∈ Finset.range H, u h ≤
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
        have hinj : Set.InjOn (fun h : ℕ => step * (h : ℤ)) (Finset.range H : Set ℕ) := by
          intro h₁ _ h₂ _ heq
          exact Int.ofNat.inj (mul_left_cancel₀ hstep heq)
        have hmaps : (Finset.range H).image (fun h : ℕ => step * (h : ℤ)) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨h, hh, rfl⟩
          have hhlt : h < H := Finset.mem_range.mp hh
          rw [Finset.mem_Icc]
          have habs : |step * (h : ℤ)| ≤ (M : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg h), Int.abs_eq_natAbs step]
            exact_mod_cast Nat.mul_le_mul_left step.natAbs hhlt.le
          exact abs_le.mp habs
        calc ∑ h ∈ Finset.range H, u h
            = ∑ m ∈ (Finset.range H).image (fun h : ℕ => step * (h : ℤ)),
                uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
              rw [Finset.sum_image (fun h₁ hh₁ h₂ hh₂ heq => hinj hh₁ hh₂ heq)]
          _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun m _ _ => ?_
              exact (c5a_uniformityPowerMod_nonneg_le_one μ T c (r' + 1) _
                ((hvm.comp (measurable_intIter T m)).mul (Complex.continuous_conj.measurable.comp hvm))
                (fun x => by
                  dsimp only [Pi.mul_apply, Function.comp_apply]
                  rw [norm_mul, Complex.norm_conj]
                  nlinarith [hv1 (intIter T m x), hv1 x,
                    norm_nonneg (v (intIter T m x)), norm_nonneg (v x)])).1
      have havg_le : (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h ≤ 3 * (step.natAbs : ℝ) * (U + ε) := by
        have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
        have hMden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
        have hM_mul : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            uniformityPowerMod μ T c (r' + 1) (fun x => v (intIter T m x) * conj (v x))) ≤
            (2 * (M : ℝ) + 1) * (U + ε) := by rw [mul_comm]; exact (div_le_iff₀ hMden).mp hM.le
        have hratio : (H : ℝ)⁻¹ * (2 * (M : ℝ) + 1) ≤ 3 * (step.natAbs : ℝ) := by
          rw [inv_mul_le_iff₀ hHpos]
          have hMcast : (M : ℝ) = (step.natAbs : ℝ) * (H : ℝ) := by push_cast [M]; rfl
          have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
          rw [hMcast]; nlinarith
        have hU0 := (c5a_uniformityPowerMod_nonneg_le_one μ T c (r' + 2) v hvm hv1).1
        calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h
            ≤ (H : ℝ)⁻¹ * ((2 * (M : ℝ) + 1) * (U + ε)) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans hM_mul) (by positivity)
          _ = ((H : ℝ)⁻¹ * (2 * (M : ℝ) + 1)) * (U + ε) := by ring
          _ ≤ (3 * (step.natAbs : ℝ)) * (U + ε) := mul_le_mul_of_nonneg_right hratio (by linarith)
          _ = 3 * (step.natAbs : ℝ) * (U + ε) := by ring
      have hrpow_le : ((H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, u h) ^ α ≤
          (3 * (step.natAbs : ℝ) * (U + ε)) ^ α :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => hu0 h))
          havg_le hα0.le
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hrpow_le) hC)
    exact le_of_tendsto (hwL.norm) hevH
  have hcont : Continuous (fun t : ℝ => C * (3 * (step.natAbs : ℝ) * (U + t)) ^ α) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add continuous_id)).rpow_const
      fun _ => Or.inr hα0.le)
  have htend : Tendsto (fun n : ℕ => C * (3 * (step.natAbs : ℝ) * (U + ((n + 1 : ℕ) : ℝ)⁻¹)) ^ α)
      atTop (𝓝 (C * (3 * (step.natAbs : ℝ) * (U + 0)) ^ α)) :=
    (hcont.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall fun n => hle_eps _ (by positivity))

private def c5aCubeProd {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (m : ℕ) (tail : Fin m → ℤ) (x : X) : ℂ :=
  ((∏ ω : Cube m, f (intIter T (step * ∑ r : Fin m, if ω r then tail r else 0) x) : ℝ) : ℂ)

private lemma c5aCubeProd_meas {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (hfm : Measurable f) (m : ℕ) (tail : Fin m → ℤ) :
    Measurable (c5aCubeProd T step f m tail) :=
  Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod _ fun _ _ => hfm.comp (measurable_intIter T _))

private lemma c5aCubeProd_norm_le_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ)
    (f : X → ℝ) (hf1 : ∀ x, |f x| ≤ 1) (m : ℕ) (tail : Fin m → ℤ) (x : X) :
    ‖c5aCubeProd T step f m tail x‖ ≤ 1 := by
  unfold c5aCubeProd
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact c5a_real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun _ _ => hf1 _)

private lemma c5aCubeProd_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (tail : Fin 0 → ℤ) (x : X) : c5aCubeProd T step f 0 tail x = (f x : ℂ) := by
  unfold c5aCubeProd
  have huniv : (Finset.univ : Finset (Cube 0)) = {Fin.elim0} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact i.elim0
  rw [huniv, Finset.prod_singleton]; simp [intIter]

private lemma c5aCubeProd_cons {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (step : ℤ) (f : X → ℝ)
    (m : ℕ) (h : ℤ) (tail : Fin m → ℤ) (x : X) :
    c5aCubeProd T step f (m + 1) (Fin.cons h tail) x =
      c5aCubeProd T step f m tail (intIter T (step * h) x) * conj (c5aCubeProd T step f m tail x) := by
  unfold c5aCubeProd
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1
  let e : Bool × Cube m ≃ Cube (m + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ω => (ω 0, ω ∘ Fin.succ)
      left_inv := fun ⟨b, ω⟩ => by ext <;> simp
      right_inv := fun ω => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.prod_equiv e
    (fun p => f (intIter T (step * ∑ r : Fin (m + 1), if e p r then Fin.cons h tail r else 0) x))
    (fun ω => f (intIter T (step * ∑ r : Fin (m + 1), if ω r then Fin.cons h tail r else 0) x))
    (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ r : Fin (m + 1), if e (true, ω) r then Fin.cons h tail r else 0) =
        h + ∑ r : Fin m, if ω r then tail r else 0 := by rw [Fin.sum_univ_succ]; simp [e]
    rw [hsum, mul_add, add_comm (step * h), intIter_add]
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ r : Fin (m + 1), if e (false, ω) r then Fin.cons h tail r else 0) =
        ∑ r : Fin m, if ω r then tail r else 0 := by rw [Fin.sum_univ_succ]; simp [e]
    rw [hsum]

private lemma c5a_uniformityPowerMod_iterated_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (c : ℤ)
    (step : ℤ) (hstep : step ≠ 0) (f : X → ℝ) (hfm : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (l : ℕ) (V : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ)
    (hV_step : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (V (k + 1) hk tail))) :
    ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ l) (r : ℕ) (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C),
      (∀ tail : Fin (l - k₀) → ℤ,
        ‖V k₀ hk₀ tail‖ ≤ C * (uniformityPowerMod μ T c r (c5aCubeProd T step f (l - k₀) tail)) ^ α) →
      ∃ C' : ℝ, 0 ≤ C' ∧
        ‖V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)‖ ≤
          C' * (uniformityPowerMod μ T c (r + (l - k₀)) (fun x => (f x : ℂ))) ^ α := by
  intro k₀ hk₀
  obtain ⟨d, hd⟩ : ∃ d, l - k₀ = d := ⟨l - k₀, rfl⟩
  induction d generalizing k₀ with
  | zero =>
    intro r _ C hC hbd
    have hkl : k₀ = l := by omega
    subst hkl; refine ⟨C, hC, ?_⟩
    have h0 := hbd (fun i => (i.cast (Nat.sub_self k₀)).elim0)
    have hcp : c5aCubeProd T step f (k₀ - k₀) (fun i => (i.cast (Nat.sub_self k₀)).elim0) =
        (fun x => (f x : ℂ)) := by
      have haux : ∀ (m : ℕ) (_ : m = 0) (t : Fin m → ℤ),
          c5aCubeProd T step f m t = fun x => (f x : ℂ) := by
        rintro _ rfl t; funext x; exact c5aCubeProd_zero T step f t x
      exact haux _ (Nat.sub_self k₀) _
    rw [hcp] at h0; simpa [Nat.sub_self] using h0
  | succ d ih =>
    intro r hr C hC hbd
    have hk₀_lt : k₀ < l := by omega
    have hstep_bd : ∀ tail : Fin (l - (k₀ + 1)) → ℤ,
        ‖V (k₀ + 1) hk₀_lt tail‖ ≤
          (C * (3 * (step.natAbs : ℝ)) ^ α) *
            (uniformityPowerMod μ T c (r + 1) (c5aCubeProd T step f (l - (k₀ + 1)) tail)) ^ α := by
      intro tail
      have hU := c5a_uniformityPowerMod_cesaro_step μ T c r hr step hstep
        (c5aCubeProd T step f (l - (k₀ + 1)) tail)
        (c5aCubeProd_meas T step f hfm _ _)
        (c5aCubeProd_norm_le_one T step f hf1 _ _)
        hα0 hα1 hC _ _ (hV_step k₀ hk₀_lt tail)
        (fun h => by
          have h1 := hbd (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail
            (i.cast (show l - k₀ = (l - (k₀ + 1)) + 1 by omega)))
          have hcp_eq : c5aCubeProd T step f (l - k₀)
              (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail
                (i.cast (show l - k₀ = (l - (k₀ + 1)) + 1 by omega))) =
              fun x => c5aCubeProd T step f (l - (k₀ + 1)) tail (intIter T (step * (h : ℤ)) x) *
                conj (c5aCubeProd T step f (l - (k₀ + 1)) tail x) := by
            have haux : ∀ (m : ℕ) (hm : m = (l - (k₀ + 1)) + 1),
                c5aCubeProd T step f m (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast hm)) =
                c5aCubeProd T step f ((l - (k₀ + 1)) + 1) (Fin.cons (h : ℤ) tail) := by
              rintro _ rfl; rfl
            rw [haux _ (by omega)]; funext x
            exact c5aCubeProd_cons T step f (l - (k₀ + 1)) (h : ℤ) tail x
          rw [hcp_eq] at h1; exact h1)
      have hU0 := (c5a_uniformityPowerMod_nonneg_le_one μ T c (r + 1)
        (c5aCubeProd T step f (l - (k₀ + 1)) tail)
        (c5aCubeProd_meas T step f hfm _ _) (c5aCubeProd_norm_le_one T step f hf1 _ _)).1
      rw [Real.mul_rpow (by positivity) hU0, ← mul_assoc] at hU; exact hU
    obtain ⟨C', hC', hres⟩ := ih (k₀ + 1) hk₀_lt (by omega) (r + 1) (by omega)
      (C * (3 * (step.natAbs : ℝ)) ^ α) (mul_nonneg hC (by positivity)) hstep_bd
    refine ⟨C', hC', ?_⟩
    have hr_eq : r + 1 + (l - (k₀ + 1)) = r + (l - k₀) := by omega
    rw [hr_eq] at hres; exact hres

private lemma c5a_iteratedCesaroZero_of_val {l : ℕ}
    (val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ)
    (hstep : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        val k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (val (k + 1) hk tail)))
    (h0 : val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0) :
    ∀ (k : ℕ) (hk : k ≤ l), IteratedCesaroZero (l - k) (val k hk) := by
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d, l - k = d := ⟨l - k, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkl : k = l := by omega
    subst hkl
    have haux : ∀ (m : ℕ) (hm : m = 0) (g : (Fin m → ℤ) → ℂ),
        g (fun i => (i.cast hm).elim0) = 0 → IteratedCesaroZero m g := by
      rintro _ rfl g hg; exact hg
    exact haux _ (Nat.sub_self k) (val k hk) h0
  | succ d ih =>
    have hkl : k < l := by omega
    have hsub : l - (k + 1) = d := by omega
    have haux : ∀ (m : ℕ) (hm : m = d + 1) (g : (Fin m → ℤ) → ℂ)
        (inner : (Fin d → ℤ) → ℂ),
        (∀ tail : Fin d → ℤ, Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          g (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast hm)))) atTop (𝓝 (inner tail))) →
        IteratedCesaroZero d inner → IteratedCesaroZero m g := by
      rintro _ rfl g inner h1 h2; exact ⟨inner, h1, h2⟩
    have hih : IteratedCesaroZero (l - (k + 1)) (val (k + 1) hkl) := ih (k + 1) hkl hsub
    have hcast_iter : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (g : (Fin m₁ → ℤ) → ℂ),
        IteratedCesaroZero m₁ g → IteratedCesaroZero m₂ (fun tail => g (fun i => tail (i.cast h))) := by
      rintro _ _ rfl g h; exact h
    have hinner := hcast_iter (l - (k + 1)) d hsub (val (k + 1) hkl) hih
    refine haux (l - k) hd (val k hk) (fun tail => val (k + 1) hkl (fun i => tail (i.cast hsub)))
      ?_ hinner
    intro tail
    have ht := hstep k hkl (fun i => tail (i.cast hsub))
    refine ht.congr fun H => ?_
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only; congr 1; funext i
    have hcast_eq : ∀ (a b : ℕ) (hab : a = b) (t : Fin b → ℤ) (x : Fin (a + 1)),
        Fin.cons (α := fun _ => ℤ) (h : ℤ) (fun j => t (j.cast hab)) x =
        Fin.cons (α := fun _ => ℤ) (h : ℤ) t (x.cast (congrArg (· + 1) hab)) := by
      rintro _ _ rfl t x; rfl
    rw [hcast_eq (l - (k + 1)) d hsub tail]; rfl

private lemma c5a_condExp_re_im_zero {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : MeasurableSpace X} (_hm : m ≤ mX)
    {g : X → ℂ} (hg : Integrable g μ) (h0 : μ[g | m] =ᵐ[μ] 0) :
    μ[fun x => ((g x).re : ℂ) | m] =ᵐ[μ] 0 ∧ μ[fun x => ((g x).im : ℂ) | m] =ᵐ[μ] 0 := by
  have hre : μ[fun x => ((g x).re : ℂ) | m] =ᵐ[μ] fun x => (((μ[g | m]) x).re : ℂ) :=
    ((Complex.ofRealCLM.comp Complex.reCLM).comp_condExp_comm hg).symm
  have him : μ[fun x => ((g x).im : ℂ) | m] =ᵐ[μ] fun x => (((μ[g | m]) x).im : ℂ) :=
    ((Complex.ofRealCLM.comp Complex.imCLM).comp_condExp_comm hg).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hre, h0] with x hx1 hx2; rw [hx1, hx2]; simp
  · filter_upwards [him, h0] with x hx1 hx2; rw [hx1, hx2]; simp

/-- A measurable conull set on which an a.e. property holds. -/
lemma c5a_conull {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : Y → Prop} (h : ∀ᵐ y ∂ν, P y) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧ ∀ y ∈ Y', P y := by
  refine ⟨(toMeasurable ν {y | ¬ P y})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_iff (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact ae_iff.1 h
  · intro y hy
    by_contra hP
    exact hy (subset_toMeasurable ν {y | ¬ P y} hP)

private lemma c5a_vanish_step_real_bdd
    (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ)) (hF1 : ∀ w, ‖F w‖ ≤ 1)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (f : Fin K → Y → ℝ) (hf_m : ∀ i, Measurable (f i)) (hf1 : ∀ i y, |f i y| ≤ 1)
    (s : ℕ) (hs1 : 1 ≤ s) (j : Fin K)
    (hj : ν[fun y => (f j y : ℂ) | hostKraFactor ν S (K + s)] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        u n * (F (O.point n) * ∏ i : Fin K, ((f i (intIter S (b i * n) y) : ℝ) : ℂ)))) atTop (𝓝 0) := by
  let l : ℕ := s + 1
  have hl2 : 2 ≤ l := by omega
  let A : Y → ℤ → ℂ := fun y n =>
    F (O.point n) * ∏ i : Fin K, ((f i (intIter S (b i * n) y) : ℝ) : ℂ)
  have hA1 : ∀ y n, ‖A y n‖ ≤ 1 := fun y n => by
    dsimp only [A]; rw [norm_mul, norm_prod]
    have hp : ∏ i : Fin K, ‖((f i (intIter S (b i * n) y) : ℝ) : ℂ)‖ ≤ 1 :=
      c5a_real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 i _)
    have hp0 : 0 ≤ ∏ i : Fin K, ‖((f i (intIter S (b i * n) y) : ℝ) : ℂ)‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    nlinarith [hF1 (O.point n), norm_nonneg (F (O.point n))]
  let shift : Cube l → (Fin l → ℤ) → ℤ := fun ω h => ∑ r : Fin l, if ω r then h r else 0
  let Fh : (Fin l → ℤ) → C(O.Space, ℂ) := fun h =>
    ⟨fun w => ∏ ω : Cube l, conjPow (boolWeight ω) (F ((O.homeo.toEquiv ^ shift ω h) w)),
      continuous_finset_prod _ fun ω _ => by
        have hcont_pow : Continuous (fun w : O.Space => (O.homeo.toEquiv ^ shift ω h) w) :=
          (homeoZPow O.homeo (shift ω h)).continuous
        unfold conjPow; split_ifs
        · exact F.continuous.comp hcont_pow
        · exact Complex.continuous_conj.comp (F.continuous.comp hcont_pow)⟩
  have hFh1 : ∀ h w, ‖Fh h w‖ ≤ 1 := fun h w => by
    dsimp only [Fh, ContinuousMap.coe_mk]; rw [norm_prod]
    exact c5a_real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun ω _ => by
      rw [c5a_norm_conjPow]; exact hF1 _)
  let Gh_real : (Fin l → ℤ) → Fin K → Y → ℝ := fun h i y =>
    ∏ ω : Cube l, f i (intIter S (b i * shift ω h) y)
  have hGh_meas : ∀ h i, Measurable (Gh_real h i) := fun h i =>
    Finset.measurable_prod _ fun ω _ => (hf_m i).comp (measurable_intIter S _)
  have hGh1 : ∀ h i y, |Gh_real h i y| ≤ 1 := fun h i y => by
    dsimp only [Gh_real]; rw [Finset.abs_prod]
    exact c5a_real_prod_le_one _ _ (fun _ _ => abs_nonneg _) (fun ω _ => hf1 i _)
  let Ph : (Fin l → ℤ) → Y → ℕ → ℂ := fun h y n =>
    ∏ ω : Cube l, conjPow (boolWeight ω) (A y ((n : ℤ) + shift ω h))
  have hPh_factor : ∀ h y n,
      Ph h y n = Fh h (O.point n) * ∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ) := by
    intro h y n
    dsimp only [Ph, A, Fh, ContinuousMap.coe_mk, Gh_real]
    have h1 : ∀ ω : Cube l,
        conjPow (boolWeight ω) (F (O.point ((n : ℤ) + shift ω h)) *
          ∏ i : Fin K, ((f i (intIter S (b i * ((n : ℤ) + shift ω h)) y) : ℝ) : ℂ)) =
        conjPow (boolWeight ω) (F ((O.homeo.toEquiv ^ shift ω h) (O.point n))) *
          ∏ i : Fin K, ((f i (intIter S (b i * shift ω h) (intIter S (b i * n) y)) : ℝ) : ℂ) := by
      intro ω
      rw [c5a_conjPow_mul, c5a_conjPow_finset_prod]
      congr 1
      · congr 2; funext r
        dsimp only [OrbitSpace.point, OrbitSpace.homeo]
        have hz : ∀ (m : ℤ) (w : O.Space),
            ((Homeomorph.piCongrRight O.U).toEquiv ^ m) w r = ((O.U r).toEquiv ^ m) (w r) := by
          intro m; induction m using Int.induction_on with
          | zero => intro w; rfl
          | succ k ih =>
            intro w; rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
            exact ih ((Homeomorph.piCongrRight O.U) w)
          | pred k ih =>
            intro w; rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
            exact ih ((Homeomorph.piCongrRight O.U).symm w)
        rw [hz (shift ω h) (O.point n)]
        change ((O.U r).toEquiv ^ ((n : ℤ) + shift ω h)) (O.z₀ r) =
          ((O.U r).toEquiv ^ shift ω h) (((O.U r).toEquiv ^ (n : ℤ)) (O.z₀ r))
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hre : conjPow (boolWeight ω) ((f i (intIter S (b i * ((n : ℤ) + shift ω h)) y) : ℝ) : ℂ) =
            ((f i (intIter S (b i * ((n : ℤ) + shift ω h)) y) : ℝ) : ℂ) := by
          unfold conjPow; split_ifs <;> simp
        rw [hre, mul_add, add_comm (b i * (n : ℤ)), intIter_add]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => (Complex.ofReal_prod _ _).symm
  have hconv_all : ∀ᵐ y ∂ν, ∀ h : Fin l → ℤ,
      ∃ L : ℂ, Tendsto (fun N => cesaro N (Ph h y)) atTop (𝓝 L) := by
    refine ae_all_iff.2 fun h => ?_
    have htr := (thm_5_1_transfer hPub O hO (Fh h) Y ν S hS K hK b hb hb0
      (fun i y => (Gh_real h i y : ℂ))
      (fun i => memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hGh_meas h i)).aestronglyMeasurable
        1 (Eventually.of_forall fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i y))).1
    filter_upwards [htr] with y hx
    refine hx.imp fun L hL => hL.congr fun N => ?_
    unfold cesaro; congr 1
    exact Finset.sum_congr rfl fun n _ => (hPh_factor h y n).symm
  obtain ⟨Y₀, hY₀m, hY₀1, hY₀_conv⟩ := c5a_conull hconv_all
  let c : Y → (Fin l → ℤ) → ℂ := fun y h =>
    limUnder atTop (fun N => Y₀.indicator (fun z => cesaro N (Ph h z)) y)
  have hc_tendsto : ∀ y ∈ Y₀, ∀ h : Fin l → ℤ, Tendsto (fun N => cesaro N (Ph h y)) atTop (𝓝 (c y h)) := by
    intro y hy h
    obtain ⟨L, hL⟩ := hY₀_conv y hy h
    have hL' : Tendsto (fun N => Y₀.indicator (fun z => cesaro N (Ph h z)) y) atTop (𝓝 L) :=
      hL.congr fun N => (Set.indicator_of_mem hy _).symm
    rw [show c y h = L from hL'.limUnder_eq]; exact hL
  have hc_tendsto_all : ∀ y h,
      Tendsto (fun N => Y₀.indicator (fun z => cesaro N (Ph h z)) y) atTop (𝓝 (c y h)) := by
    intro y h
    by_cases hy : y ∈ Y₀
    · exact (hc_tendsto y hy h).congr fun N => (Set.indicator_of_mem hy _).symm
    · have h0 : Tendsto (fun N => Y₀.indicator (fun z => cesaro N (Ph h z)) y) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem hy _).symm
      rw [show c y h = 0 from h0.limUnder_eq]; exact h0
  have hPh_meas : ∀ h n, Measurable (fun y => Ph h y n) := fun h n => by
    have heq : (fun y => Ph h y n) =
        fun y => Fh h (O.point n) * ∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ) :=
      funext fun y => hPh_factor h y n
    rw [heq]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      Complex.continuous_ofReal.measurable.comp ((hGh_meas h i).comp (measurable_intIter S _)))
  have hPh1 : ∀ h y n, ‖Ph h y n‖ ≤ 1 := fun h y n => by
    dsimp only [Ph]; rw [norm_prod]
    exact c5a_real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun ω _ => by
      rw [c5a_norm_conjPow]; exact hA1 y _)
  have hc_meas : ∀ h, Measurable (fun y => c y h) := fun h =>
    measurable_of_tendsto_metrizable
      (fun N => (measurable_const.mul (Finset.measurable_sum _ fun n _ => hPh_meas h n)).indicator hY₀m)
      (tendsto_pi_nhds.mpr fun y => hc_tendsto_all y h)
  have hval_ex : ∀ y : Y, ∃ val : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ,
      (∀ h : Fin l → ℤ, val 0 (Nat.zero_le l) h = c y h) ∧
      (∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ), ‖val k hk tail‖ ≤ 1) ∧
      (∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
        Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
          val k (Nat.le_of_lt hk)
            (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
          atTop (𝓝 (val (k + 1) hk tail))) ∧
      0 ≤ (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∧
      (val l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).im = 0 := by
    intro y
    by_cases hy : y ∈ Y₀
    · exact c5a_exists_iterated_cesaro_cube_limits (A y) (hA1 y) l hl2 (c y) (hc_tendsto y hy)
    · refine ⟨fun _ _ _ => 0, fun h => ?_, fun _ _ _ => by simp, fun _ _ _ => by
        simpa [cesaro] using tendsto_const_nhds (x := (0 : ℂ)), by simp, by simp⟩
      have h0 : Tendsto (fun N => Y₀.indicator (fun z => cesaro N (Ph h z)) y) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem hy _).symm
      exact h0.limUnder_eq.symm
  choose val hval0 hval1 hval_step hval_re hval_im using hval_ex
  have hval_meas : ∀ (k : ℕ) (hk : k ≤ l) (tail : Fin (l - k) → ℤ),
      Measurable (fun y => val y k hk tail) := by
    intro k; induction k with
    | zero =>
      intro hk tail
      have heq : (fun y => val y 0 hk tail) = fun y => c y tail := funext fun y => hval0 y tail
      rw [heq]; exact hc_meas tail
    | succ k ih =>
      intro hk tail
      exact measurable_of_tendsto_metrizable
        (fun H => measurable_const.mul (Finset.measurable_sum _ fun h _ => ih (Nat.le_of_lt hk) _))
        (tendsto_pi_nhds.mpr fun y => hval_step y k hk tail)
  let V : ∀ k : ℕ, k ≤ l → (Fin (l - k) → ℤ) → ℂ := fun k hk tail => ∫ y, val y k hk tail ∂ν
  have hV_step : ∀ (k : ℕ) (hk : k < l) (tail : Fin (l - (k + 1)) → ℤ),
      Tendsto (fun H : ℕ => cesaro H (fun h : ℕ =>
        V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))))
        atTop (𝓝 (V (k + 1) hk tail)) := by
    intro k hk tail
    have hswap : ∀ H : ℕ,
        cesaro H (fun h : ℕ => V k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))) =
        ∫ y, cesaro H (fun h : ℕ => val y k (Nat.le_of_lt hk)
          (fun i => Fin.cons (α := fun _ => ℤ) (h : ℤ) tail (i.cast (show l - k = (l - (k + 1)) + 1 by omega)))) ∂ν := by
      intro H; dsimp only [V, cesaro]
      rw [← integral_finset_sum _ (fun h _ =>
        (integrable_const (1 : ℝ)).mono' (hval_meas k (Nat.le_of_lt hk) _).aestronglyMeasurable
          (Eventually.of_forall fun y => hval1 y k (Nat.le_of_lt hk) _)), ← integral_const_mul]
    simp_rw [hswap]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro H
      exact (measurable_const.mul (Finset.measurable_sum _ fun h _ => hval_meas k (Nat.le_of_lt hk) _)).aestronglyMeasurable
    · intro H
      exact Eventually.of_forall fun y => c5a_norm_cesaro_le_one (fun h => hval1 y k (Nat.le_of_lt hk) _) H
    · exact Eventually.of_forall fun y => hval_step y k hk tail
  have hV0_tendsto : ∀ h : Fin l → ℤ,
      Tendsto (fun N : ℕ => ∫ y, cesaro N (Ph h y) ∂ν) atTop (𝓝 (V 0 (Nat.zero_le l) h)) := by
    intro h
    have hV0_eq : V 0 (Nat.zero_le l) h = ∫ y, c y h ∂ν := by
      dsimp only [V]; congr 1; funext y; exact hval0 y h
    rw [hV0_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N; exact (measurable_const.mul (Finset.measurable_sum _ fun n _ => hPh_meas h n)).aestronglyMeasurable
    · intro N; exact Eventually.of_forall fun y => c5a_norm_cesaro_le_one (hPh1 h y) N
    · have haeY₀ : ∀ᵐ y ∂ν, y ∈ Y₀ := by
        rw [ae_iff, show {y | ¬ y ∈ Y₀} = Y₀ᶜ from rfl, measure_compl hY₀m (measure_ne_top ν _),
          hY₀1, measure_univ, tsub_self]
      filter_upwards [haeY₀] with y hy; exact hc_tendsto y hy h
  have hU_zero : uniformityPower ν (intIter S) ((K + s) + 1) (fun y => (f j y : ℂ)) = 0 :=
    (hPub.hk05_display42 Y ν S hS (K + s) (fun y => (f j y : ℂ))
      (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp (hf_m j)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf1 j y))).mpr hj
  obtain ⟨C₁, hC₁pos, hP41⟩ := prop_4_1_part1 hPub K hK b hb hb0
  let α : ℝ := (2 : ℝ) ^ (-(K : ℤ))
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
  have hV0_bd : ∀ h : Fin l → ℤ,
      ‖V 0 (Nat.zero_le l) h‖ ≤
        Real.sqrt C₁ * (uniformityPowerMod ν S 1 K (c5aCubeProd S (b j) (f j) l h)) ^ α := by
    intro h
    have hI_sq : ∀ N : ℕ, 1 ≤ N →
        ‖∫ y, cesaro N (Ph h y) ∂ν‖ ^ 2 ≤
          cesaro N (fun n : ℕ => ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν‖ ^ 2) := by
      intro N hN1
      have hswapN : ∫ y, cesaro N (Ph h y) ∂ν =
          cesaro N (fun n : ℕ => Fh h (O.point n) *
            ∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν) := by
        dsimp only [cesaro]
        rw [integral_const_mul, integral_finset_sum _ (fun n _ =>
          (integrable_const (1 : ℝ)).mono' (hPh_meas h n).aestronglyMeasurable
            (Eventually.of_forall fun y => hPh1 h y n))]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        simp_rw [hPh_factor h _ n]; exact integral_const_mul _ _
      rw [hswapN]
      let bseq : ℕ → ℝ := fun n =>
        ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν‖
      have htri : ‖cesaro N (fun n : ℕ => Fh h (O.point n) *
          ∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν)‖ ≤
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n := by
        calc _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
                ‖Fh h (O.point n) * ∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν‖ :=
              c5a_norm_cesaro_le_real_avg _ N
          _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (inv_nonneg.mpr (Nat.cast_nonneg N))
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hFh1 h _)
      have hcs : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, bseq n) ^ 2 ≤
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (bseq n) ^ 2 := by
        have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 2) := convexOn_pow 2
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hle := hconv.map_sum_le (t := Finset.range N) (w := fun _ => (N : ℝ)⁻¹)
          (p := bseq) (fun _ _ => inv_nonneg.mpr hNpos.le)
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne'])
          (fun _ _ => norm_nonneg _)
        simpa only [smul_eq_mul, ← Finset.mul_sum] using hle
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by simpa only [cesaro, smul_eq_mul] using hcs)
    have hP41_h := hP41 Y ν S hS (fun i y => (Gh_real h i y : ℂ))
      (fun i => ⟨Complex.continuous_ofReal.measurable.comp (hGh_meas h i),
        fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i y⟩) j
    have hsq_le : ‖V 0 (Nat.zero_le l) h‖ ^ 2 ≤
        C₁ * ((uniformityPower ν (intIter S) K (fun y => (Gh_real h j y : ℂ))) ^ α) ^ 2 := by
      have hbdd_P : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ =>
          cesaro N (fun n : ℕ => ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν‖ ^ 2)) := by
        refine ⟨1, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
        unfold cesaro; simp only [smul_eq_mul]
        by_cases hN : N = 0
        · simp [hN]
        · have hterm1 : ∀ n, ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * (n : ℤ)) y) : ℝ) : ℂ)) ∂ν‖ ^ 2 ≤ 1 := fun n => by
            have h1 : ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * (n : ℤ)) y) : ℝ) : ℂ)) ∂ν‖ ≤ 1 := by
              calc _ ≤ ∫ y, ‖∏ i : Fin K, ((Gh_real h i (intIter S (b i * (n : ℤ)) y) : ℝ) : ℂ)‖ ∂ν :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _y, (1 : ℝ) ∂ν := by
                    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                      (integrable_const 1) (Eventually.of_forall fun y => ?_)
                    dsimp only; rw [norm_prod]
                    exact c5a_real_prod_le_one _ _ (fun _ _ => norm_nonneg _)
                      (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h i _)
                _ = 1 := by simp
            nlinarith [norm_nonneg (∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * (n : ℤ)) y) : ℝ) : ℂ)) ∂ν)]
          calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm1 n) (by positivity)
            _ = 1 := by
                have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hNR]
      have hlim_le : ‖V 0 (Nat.zero_le l) h‖ ^ 2 ≤
          limsup (fun N : ℕ => cesaro N (fun n : ℕ =>
            ‖∫ y, (∏ i : Fin K, ((Gh_real h i (intIter S (b i * n) y) : ℝ) : ℂ)) ∂ν‖ ^ 2)) atTop := by
        rw [← ((hV0_tendsto h).norm.pow 2).limsup_eq]
        exact Filter.limsup_le_limsup (by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1; exact hI_sq N hN1)
          (Filter.isCoboundedUnder_le_of_le atTop fun _ => sq_nonneg _) hbdd_P
      exact hlim_le.trans hP41_h
    have hrhs : C₁ * ((uniformityPower ν (intIter S) K (fun y => (Gh_real h j y : ℂ))) ^ α) ^ 2 =
        (Real.sqrt C₁ * (uniformityPower ν (intIter S) K (fun y => (Gh_real h j y : ℂ))) ^ α) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₁pos.le]
    rw [hrhs] at hsq_le
    have hsqrt := Real.le_sqrt_of_sq_le hsq_le
    have hU0 : 0 ≤ uniformityPower ν (intIter S) K (fun y => (Gh_real h j y : ℂ)) := by
      rw [← uniformityPowerMod_one_eq]
      exact (c5a_uniformityPowerMod_nonneg_le_one ν S 1 K _
        (Complex.continuous_ofReal.measurable.comp (hGh_meas h j))
        (fun y => by dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hGh1 h j y)).1
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hU0 _))] at hsqrt
    rw [uniformityPowerMod_one_eq]; exact hsqrt
  obtain ⟨C', _, hres⟩ := c5a_uniformityPowerMod_iterated_bound ν S 1 (b j) (hb0 j) (f j) (hf_m j) (hf1 j)
    hα0 hα1 l V hV_step 0 (Nat.zero_le l) K hK (Real.sqrt C₁) (Real.sqrt_nonneg _) hV0_bd
  have hVl_zero : V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0 := by
    have hm_eq : K + (l - 0) = (K + s) + 1 := by dsimp only [l]; omega
    rw [hm_eq, uniformityPowerMod_one_eq, hU_zero, Real.zero_rpow hα0.ne', mul_zero] at hres
    exact norm_le_zero_iff.mp hres
  have hre_int0 : ∫ y, (val y l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∂ν = 0 := by
    have hint : Integrable (fun y => val y l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)) ν :=
      (integrable_const (1 : ℝ)).mono' (hval_meas l le_rfl _).aestronglyMeasurable
        (Eventually.of_forall fun y => hval1 y l le_rfl _)
    have hre_eq : (V l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re =
        ∫ y, (val y l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re ∂ν :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [← hre_eq, hVl_zero, Complex.zero_re]
  have hae_val0 : ∀ᵐ y ∂ν, val y l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0) = 0 := by
    have hre_int : Integrable (fun y => (val y l le_rfl (fun i => (i.cast (Nat.sub_self l)).elim0)).re) ν :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_re.measurable.comp (hval_meas l le_rfl _)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          simpa using (Complex.abs_re_le_norm _).trans (hval1 y l le_rfl _))
    have hre0 := (integral_eq_zero_iff_of_nonneg (fun y => hval_re y) hre_int).mp hre_int0
    filter_upwards [hre0] with y hy; exact Complex.ext hy (hval_im y)
  have haeY₀ : ∀ᵐ y ∂ν, y ∈ Y₀ := by
    rw [ae_iff, show {y | ¬ y ∈ Y₀} = Y₀ᶜ from rfl, measure_compl hY₀m (measure_ne_top ν _),
      hY₀1, measure_univ, tsub_self]
  filter_upwards [haeY₀, hae_val0] with y hy₀ hyv u hu
  have hiter0 : IteratedCesaroZero l (c y) := by
    have h0 := c5a_iteratedCesaroZero_of_val (val y) (hval_step y) hyv 0 (Nat.zero_le l)
    have heq : val y 0 (Nat.zero_le l) = c y := funext (hval0 y)
    rw [heq] at h0; simpa only [Nat.sub_zero] using h0
  have hjoint0 := (display_5_3_joint_eq_iterated hPub (A y) (hA1 y) l hl2 (c y) (hc_tendsto y hy₀)).mp hiter0
  have hkill := hPub.hk09_local_seminorm_kill (A y) (hA1 y) s hs1 (c y) (hc_tendsto y hy₀) hjoint0 u hu
  refine hkill.congr fun N => ?_
  unfold cesaro; congr 1
  exact Finset.sum_congr rfl fun n _ => by dsimp only [A]; ring

private lemma c5a_vanish_step (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν)
    (s : ℕ) (j : Fin K) (hj : ν[g j | hostKraFactor ν S (K + s)] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.add_zero] at hj
    filter_upwards [(thm_5_1_transfer hPub O hO F Y ν S hS K hK b hb hb0 g hg).2 ⟨j, hj⟩]
      with y hy u hu
    rcases (by simpa [IsNilsequenceOfStep] using hu : ∃ c : ℂ, ∀ n : ℤ, u n = c) with ⟨c, hc⟩
    have hmul := hy.const_mul c
    rw [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    unfold cesaro
    rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ => by dsimp only; rw [hc n]; ring
  · have hs1 : 1 ≤ s := by omega
    let MF : ℝ := max 1 ‖F‖
    have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let F' : C(O.Space, ℂ) := ⟨fun w => ((MF : ℂ)⁻¹) * F w, continuous_const.mul F.continuous⟩
    have hF'1 : ∀ w, ‖F' w‖ ≤ 1 := fun w => by
      dsimp only [F', ContinuousMap.coe_mk, MF]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMF_pos]
      exact (inv_mul_le_iff₀ hMF_pos).mpr ((F.norm_coe_le_norm w).trans (le_max_right _ _) |>.trans (by linarith))
    have hrep : ∀ i : Fin K, ∃ (Mi : ℝ) (gi : Y → ℂ), 0 < Mi ∧ Measurable gi ∧ (∀ y, ‖gi y‖ ≤ 1) ∧
        (∀ᵐ y ∂ν, g i y = (Mi : ℂ) * gi y) := by
      intro i
      obtain ⟨g', M₀, hg'm, hg'b, hgg'⟩ := c5a_rep (hg i)
      let M := max 1 M₀
      have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨M, fun y => ((M : ℂ)⁻¹) * g' y, hMpos, measurable_const.mul hg'm, fun y => ?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
        exact (inv_mul_le_iff₀ hMpos).mpr (((hg'b y).trans (le_max_right _ _)).trans (by linarith))
      · filter_upwards [hgg'] with y hy
        rw [hy, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne'), one_mul]
    choose M g1 hMpos hg1m hg1b hgg1 using hrep
    have hgj_orth : ν[g1 j | hostKraFactor ν S (K + s)] =ᵐ[ν] 0 := by
      have hgj_eq : g1 j =ᵐ[ν] fun y => ((M j : ℂ)⁻¹) * g j y := by
        filter_upwards [hgg1 j] with y hy
        rw [hy, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hMpos j).ne'), one_mul]
      have hce1 := condExp_congr_ae (m := hostKraFactor ν S (K + s)) hgj_eq
      have hce2 := condExp_smul ((M j : ℂ)⁻¹) (g j) (hostKraFactor ν S (K + s)) (μ := ν)
      filter_upwards [hce1, hce2, hj] with y hy1 hy2 hy3
      rw [hy1]; change (ν[((M j : ℂ)⁻¹) • g j | _]) y = 0
      rw [hy2, Pi.smul_apply, hy3, Pi.zero_apply, smul_zero]
    have hgj_int : Integrable (g1 j) ν :=
      (integrable_const (1 : ℝ)).mono' (hg1m j).aestronglyMeasurable (Eventually.of_forall (hg1b j))
    have hgj_re_im := c5a_condExp_re_im_zero (hostKraFactor_le ν S _) hgj_int hgj_orth
    let gpart : Bool → Fin K → Y → ℝ := fun b i y => if b then (g1 i y).im else (g1 i y).re
    have hpart_all : ∀ᵐ y ∂ν, ∀ ε : Fin K → Bool, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F' (O.point n) * ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ))))
          atTop (𝓝 0) := by
      refine ae_all_iff.2 fun ε => ?_
      refine c5a_vanish_step_real_bdd hPub O hO F' hF'1 Y ν S hS K hK b hb hb0
        (fun i => gpart (ε i) i)
        (fun i => by dsimp only [gpart]; split_ifs
                     · exact Complex.continuous_im.measurable.comp (hg1m i)
                     · exact Complex.continuous_re.measurable.comp (hg1m i))
        (fun i y => by dsimp only [gpart]; split_ifs
                       · exact (Complex.abs_im_le_norm _).trans (hg1b i y)
                       · exact (Complex.abs_re_le_norm _).trans (hg1b i y))
        s hs1 j ?_
      dsimp only [gpart]; cases ε j
      · exact hgj_re_im.1
      · exact hgj_re_im.2
    have horbit_eq : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ),
        g i (intIter S (b i * n) y) = (M i : ℂ) * g1 i (intIter S (b i * n) y) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
        (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae_eq_comp (hgg1 i)
    filter_upwards [hpart_all, horbit_eq] with y hy_kill hy_orb u hu
    let Cscale : ℂ := (MF : ℂ) * ∏ i : Fin K, (M i : ℂ)
    have hsum_tend : Tendsto (fun N : ℕ =>
        Cscale * ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) *
          cesaro N (fun n : ℕ =>
            u n * (F' (O.point n) * ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ))))
        atTop (𝓝 0) := by
      have h0 : Cscale * ∑ _ε : Fin K → Bool, (Complex.I ^ boolWeight _ε) * (0 : ℂ) = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun ε _ =>
        tendsto_const_nhds.mul (hy_kill ε u hu))
    refine hsum_tend.congr fun N => ?_
    unfold cesaro; rw [Finset.mul_sum]
    have hrew : ∀ ε : Fin K → Bool,
        Cscale * ((Complex.I ^ boolWeight ε) * ((N : ℂ)⁻¹ *
          ∑ n ∈ Finset.range N, u n * (F' (O.point n) *
            ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ)))) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          Cscale * (Complex.I ^ boolWeight ε) * (u n * (F' (O.point n) *
            ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ))) := fun ε => by
      rw [← mul_assoc, mul_left_comm _ ((N : ℂ)⁻¹), Finset.mul_sum]
    simp_rw [hrew, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hF_eq : F (O.point n) = (MF : ℂ) * F' (O.point n) := by
      dsimp only [F', ContinuousMap.coe_mk]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMF_pos.ne'), one_mul]
    have hprod_eq : ∏ i : Fin K, g i (intIter S (b i * n) y) =
        (∏ i : Fin K, (M i : ℂ)) * ∏ i : Fin K, g1 i (intIter S (b i * n) y) := by
      simp_rw [hy_orb]; exact Finset.prod_mul_distrib
    have hsplit_g : ∏ i : Fin K, g1 i (intIter S (b i * n) y) =
        ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) *
          ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ) := by
      have hpt : ∀ i : Fin K, g1 i (intIter S (b i * n) y) =
          Complex.I * ((gpart true i (intIter S (b i * n) y) : ℝ) : ℂ) +
          ((gpart false i (intIter S (b i * n) y) : ℝ) : ℂ) := fun i => by
        dsimp only [gpart]; simp only [↓reduceIte, Bool.false_eq_true, mul_comm Complex.I, add_comm]
        exact (Complex.re_add_im _).symm
      simp_rw [hpt]; rw [Fintype.prod_add]
      refine Fintype.sum_equiv
        { toFun := fun T_set i => decide (i ∈ T_set)
          invFun := fun ε => Finset.univ.filter fun i => ε i = true
          left_inv := fun T_set => by ext i; simp
          right_inv := fun ε => by funext i; cases h : ε i <;> simp [h] } _ _ fun T_set => ?_
      dsimp only [Equiv.coe_fn_mk]
      have hbw : boolWeight (fun i => decide (i ∈ T_set)) = T_set.card := by
        unfold boolWeight; congr 1; ext i; simp
      rw [hbw, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]; congr 1
      rw [← Finset.prod_mul_prod_compl T_set (fun i => ((gpart (decide (i ∈ T_set)) i (intIter S (b i * n) y) : ℝ) : ℂ))]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · exact Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ T_set := Finset.mem_compl.mp hi; simp [hni]
    rw [hF_eq, hprod_eq, hsplit_g]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε _ => by dsimp only [Cscale]; ring

/-- Part A of Lemma 5.2: a factor centered over `Z_∞(S)` kills all nilsequences at once. -/
private lemma c5a_sim_vanish (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν)
    (hj : ∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, ∀ u : ℤ → ℂ, IsNilsequence u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := hj
  have hall : ∀ᵐ y ∂ν, ∀ s : ℕ, ∀ u : ℤ → ℂ, IsNilsequenceOfStep s u →
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun s => c5a_vanish_step hPub O hO F Y ν S hS K hK b hb hb0 g hg s j ?_
    have hle : hostKraFactor ν S (K + s) ≤ hostKraInfFactor ν S :=
      le_iSup (hostKraFactor ν S) (K + s)
    have htower := condExp_condExp_of_le hle (hostKraInfFactor_le ν S) (f := g j) (μ := ν)
    have hcongr := condExp_congr_ae (m := hostKraFactor ν S (K + s)) hj
    filter_upwards [htower, hcongr] with y hy1 hy2
    rw [← hy1, hy2, condExp_zero]
  filter_upwards [hall] with y hy u ⟨s, hs⟩
  exact hy s u hs

/-! ### Part B of Lemma 5.2: `Z_k` monotonicity, `Z_∞` approximation, and simultaneous convergence -/

private lemma c5a_sq_inv_diag {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (m : SubSigma Y)
    {E : Set Y} (hE : MeasurableSet[m.ms] E) :
    relIndepSquare ν m.ms m.le (E ×ˢ Eᶜ) = 0 ∧ relIndepSquare ν m.ms m.le (Eᶜ ×ˢ E) = 0 := by
  let κ : @Kernel Y Y m.ms mY := @condExpKernel Y mY _ ν _ m.ms
  have hκ_markov : @IsMarkovKernel Y Y m.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y m.ms mY _ ν _
  have hEm : MeasurableSet E := m.le E hE
  have hrect : ∀ (A B : Set Y), MeasurableSet A → MeasurableSet B →
      relIndepSquare ν m.ms m.le (A ×ˢ B) = ∫⁻ y, κ y A * κ y B ∂(ν.trim m.le) := by
    intro A B hA hB
    change ((κ ×ₖ κ) ∘ₘ (ν.trim m.le)) (A ×ˢ B) = _
    rw [@Measure.bind_apply Y (Y × Y) m.ms (mY.prod mY) _ _ _ (hA.prod hB) (Kernel.aemeasurable _)]
    refine lintegral_congr fun y => ?_
    haveI := hκ_markov.isProbabilityMeasure y
    rw [Kernel.prod_apply, Measure.prod_prod]
  have hκE : ∀ᵐ y ∂ν, (κ y E).toReal = E.indicator (fun _ => (1 : ℝ)) y := by
    have h1 := condExp_ae_eq_integral_condExpKernel (μ := ν) m.le
      ((integrable_const (1 : ℝ)).indicator hEm)
    have h2 : ν[E.indicator (fun _ => (1 : ℝ)) | m.ms] = E.indicator (fun _ => (1 : ℝ)) :=
      condExp_of_stronglyMeasurable m.le (stronglyMeasurable_const.indicator hE)
        ((integrable_const (1 : ℝ)).indicator hEm)
    filter_upwards [h1] with y hy
    rw [← h2, hy, integral_indicator_const (1 : ℝ) hEm]
    simp only [Measure.real, smul_eq_mul, mul_one]; rfl
  have hκ0 : ∀ᵐ y ∂ν, κ y E * κ y Eᶜ = 0 := by
    filter_upwards [hκE] with y hy
    haveI := hκ_markov.isProbabilityMeasure y
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE] at hy
      have h1 : κ y E = 1 :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (by simpa using hy)
      rw [h1, one_mul, measure_compl hEm (measure_ne_top _ _), h1, measure_univ, tsub_self]
    · rw [Set.indicator_of_notMem hyE] at hy
      have h0 : κ y E = 0 :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using hy)
      rw [h0, zero_mul]
  have hmeas_prod : Measurable[m.ms] (fun y => κ y E * κ y Eᶜ) :=
    (Kernel.measurable_coe κ hEm).mul (Kernel.measurable_coe κ hEm.compl)
  have hκ0_trim : ∀ᵐ y ∂(ν.trim m.le), κ y E * κ y Eᶜ = 0 := by
    rw [ae_iff] at hκ0 ⊢
    have hset : MeasurableSet[m.ms] {y | ¬ κ y E * κ y Eᶜ = 0} :=
      (measurableSet_eq_fun hmeas_prod measurable_const).compl
    rw [trim_measurableSet_eq m.le hset]; exact hκ0
  refine ⟨?_, ?_⟩
  · rw [hrect E Eᶜ hEm hEm.compl]
    exact (lintegral_congr_ae hκ0_trim).trans lintegral_zero
  · rw [hrect Eᶜ E hEm.compl hEm]
    refine (lintegral_congr_ae (hκ0_trim.mono fun y hy => ?_)).trans lintegral_zero
    rw [mul_comm]; exact hy

private lemma c5a_hostKra_step_le {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (k : ℕ) :
    hostKraFactor ν S k ≤ hostKraFactor ν S (k + 1) := by
  cases k with
  | zero =>
    intro A hA
    obtain ⟨hAm, hAinv⟩ := MeasurableSpace.measurableSet_invariants.1 hA
    let v₁ : Cube 2 := Fin.cons true (fun _ => false)
    have hv₁_ne : v₁ ≠ fun _ => false := fun h => by
      have := congrFun h 0; simp [v₁] at this
    let B : Set (Cube 2 → Y) := (fun c => c v₁) ⁻¹' A
    have hB : MeasurableSet[faceSigma Y 2] B :=
      ⟨(fun f : {u : Cube 2 // u ≠ fun _ => false} → Y => f ⟨v₁, hv₁_ne⟩) ⁻¹' A,
        measurable_pi_apply (a := (⟨v₁, hv₁_ne⟩ : {u : Cube 2 // u ≠ fun _ => false})) hAm, rfl⟩
    refine ⟨hAm, B, hB, ?_⟩
    let E : Set (Cube 1 → Y) := (fun c : Cube 1 → Y => c (fun _ => false)) ⁻¹' A
    have hEinv : MeasurableSet[MeasurableSpace.invariants (cubeShift S 1 : (Cube 1 → Y) → (Cube 1 → Y))] E := by
      refine MeasurableSpace.measurableSet_invariants.2 ⟨measurable_pi_apply _ hAm, ?_⟩
      ext c
      change S (c (fun _ => false)) ∈ A ↔ c (fun _ => false) ∈ A
      change c (fun _ => false) ∈ S ⁻¹' A ↔ c (fun _ => false) ∈ A
      rw [hAinv]
    have hpre : (cubeSplitEquiv Y 1) ⁻¹' (symmDiff ((fun c : Cube 2 → Y => c (fun _ => false)) ⁻¹' A) B) =
        E ×ˢ Eᶜ ∪ Eᶜ ×ˢ E := by
      ext ⟨c₀, c₁⟩
      have h0 : cubeSplitEquiv Y 1 (c₀, c₁) (fun _ => false) = c₀ (fun _ => false) := rfl
      have h1 : cubeSplitEquiv Y 1 (c₀, c₁) v₁ = c₁ (fun _ => false) := by
        simp [cubeSplitEquiv, v₁]
      simp only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
        B, E, h0, h1]
      tauto
    have hsd_m : MeasurableSet (symmDiff ((fun c : Cube 2 → Y => c (fun _ => false)) ⁻¹' A) B) :=
      (measurable_pi_apply _ hAm).symmDiff (measurable_pi_apply v₁ hAm)
    change ((relIndepSquare (cubeMeasure ν S 1) _ _).map (cubeSplitEquiv Y 1)) _ = 0
    rw [Measure.map_apply (cubeSplitEquiv Y 1).measurable hsd_m, hpre]
    have hdiag := c5a_sq_inv_diag (cubeMeasure ν S 1) ⟨_, invariants_le_ambient _⟩ hEinv
    exact measure_union_null hdiag.1 hdiag.2
  | succ k =>
    intro A hA
    obtain ⟨hAm, B, hB, hB0⟩ := hA
    obtain ⟨B₀, hB₀m, rfl⟩ := hB
    let proj : (Cube (k + 3) → Y) → (Cube (k + 2) → Y) := fun c v => c (Fin.cons false v)
    let lift : ({u : Cube (k + 3) // u ≠ fun _ => false} → Y) →
        ({u : Cube (k + 2) // u ≠ fun _ => false} → Y) :=
      fun f v => f ⟨Fin.cons false v.1, fun h => v.2 (by
        funext i; have := congrFun h i.succ; simpa using this)⟩
    have hlift_m : Measurable lift :=
      Measurable.of_eval fun v => measurable_pi_apply _
    let B' : Set (Cube (k + 3) → Y) :=
      (fun (c : Cube (k + 3) → Y) (w : {u : Cube (k + 3) // u ≠ fun _ => false}) => c w.1) ⁻¹' (lift ⁻¹' B₀)
    have hB'm : MeasurableSet[faceSigma Y (k + 3)] B' := ⟨lift ⁻¹' B₀, hlift_m hB₀m, rfl⟩
    refine ⟨hAm, B', hB'm, ?_⟩
    have hproj_m : Measurable proj := Measurable.of_eval fun v => measurable_pi_apply _
    have hB'_eq : B' = proj ⁻¹' ((fun (c : Cube (k + 2) → Y)
        (v : {u : Cube (k + 2) // u ≠ fun _ => false}) => c v.1) ⁻¹' B₀) := rfl
    have hπ_eq : (fun c : Cube (k + 3) → Y => c (fun _ => false)) ⁻¹' A =
        proj ⁻¹' ((fun c : Cube (k + 2) → Y => c (fun _ => false)) ⁻¹' A) := by
      ext c; simp only [Set.mem_preimage, proj]
      have h0 : Fin.cons (α := fun _ => Bool) false (fun _ : Fin (k + 2) => false) = fun _ => false := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [h0]
    let S0 : Set (Cube (k + 2) → Y) :=
      symmDiff ((fun c : Cube (k + 2) → Y => c (fun _ => false)) ⁻¹' A)
        ((fun (c : Cube (k + 2) → Y) (v : {u : Cube (k + 2) // u ≠ fun _ => false}) => c v.1) ⁻¹' B₀)
    have hsd_eq : symmDiff ((fun c : Cube (k + 3) → Y => c (fun _ => false)) ⁻¹' A) B' =
        proj ⁻¹' S0 := by
      rw [hπ_eq, hB'_eq]; ext c; simp [S0, symmDiff]
    have hS_m : MeasurableSet S0 := by
      refine (measurable_pi_apply _ hAm).symmDiff ?_
      exact (Measurable.of_eval fun v : {u : Cube (k + 2) // u ≠ fun _ => false} =>
        measurable_pi_apply v.1) hB₀m
    rw [hsd_eq]
    change ((relIndepSquare (cubeMeasure ν S (k + 2)) _ _).map (cubeSplitEquiv Y (k + 2))) _ = 0
    rw [Measure.map_apply (cubeSplitEquiv Y (k + 2)).measurable (hproj_m hS_m)]
    have hcomp : (cubeSplitEquiv Y (k + 2)) ⁻¹' (proj ⁻¹' S0) = Prod.fst ⁻¹' S0 := by
      ext ⟨c₀, c₁⟩; simp [proj, cubeSplitEquiv]
    rw [hcomp, c5a_sq_fst (cubeMeasure ν S (k + 2)) ⟨_, invariants_le_ambient _⟩ hS_m, hB0]

private lemma c5a_hostKra_mono {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    Monotone (hostKraFactor ν S) :=
  monotone_nat_of_le_succ (c5a_hostKra_step_le ν S)

private lemma c5a_zinf_approx_zk {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y)
    (g : Y → ℝ) (hg : AEStronglyMeasurable[hostKraInfFactor ν S] g ν)
    (hg1 : ∀ y, |g y| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (g' : Y → ℝ), Measurable[hostKraFactor ν S k] g' ∧ (∀ y, |g' y| ≤ 1) ∧
      (∫ y, |g y - g' y| ∂ν) < ε := by
  let Zk := hostKraFactor ν S
  let Zinf : SubSigma Y := ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩
  have hmono : Monotone Zk := c5a_hostKra_mono ν S
  let Good : (Y → ℝ) → Prop := fun h => ∃ k : ℕ, Measurable[Zk k] h ∧ MemLp h 1 ν
  have hGood_add : ∀ {u v}, Good u → Good v → Good (u + v) := by
    rintro u v ⟨k₁, hu1, hu2⟩ ⟨k₂, hv1, hv2⟩
    refine ⟨max k₁ k₂, (hu1.mono (hmono (le_max_left _ _)) le_rfl).add
      (hv1.mono (hmono (le_max_right _ _)) le_rfl), hu2.add hv2⟩
  let App : (Y → ℝ) → Prop := fun h =>
    ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ h', Good h' ∧ eLpNorm (h - h') 1 ν ≤ δ
  have hApp_add : ∀ {u v}, App u → App v → App (u + v) := by
    intro u v hu hv δ hδ
    obtain ⟨u', hu', h1⟩ := hu (δ / 2) (ENNReal.half_pos hδ).ne'
    obtain ⟨v', hv', h2⟩ := hv (δ / 2) (ENNReal.half_pos hδ).ne'
    refine ⟨u' + v', hGood_add hu' hv', ?_⟩
    have e : u + v - (u' + v') = (u - u') + (v - v') := by abel
    rw [e]
    exact (eLpNorm_add_le le_rfl).trans ((add_le_add h1 h2).trans_eq (ENNReal.add_halves δ))
  let C : Set (Set Y) := {s | ∃ k, MeasurableSet[Zk k] s}
  have hgen : Zinf.ms = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun k s hs => MeasurableSpace.measurableSet_generateFrom ⟨k, hs⟩)
      (MeasurableSpace.generateFrom_le ?_)
    rintro s ⟨k, hs⟩; exact le_iSup Zk k s hs
  have hpi : IsPiSystem C := by
    rintro s ⟨k₁, hs₁⟩ t ⟨k₂, ht₂⟩ _
    exact ⟨max k₁ k₂, @MeasurableSet.inter _ (Zk (max k₁ k₂)) _ _
      (hmono (le_max_left _ _) _ hs₁) (hmono (le_max_right _ _) _ ht₂)⟩
  have hbasic : ∀ s ∈ C, ∀ c : ℝ, App (s.indicator fun _ => c) := by
    rintro s ⟨k, hs⟩ c δ _
    refine ⟨s.indicator fun _ => c, ⟨k, measurable_const.indicator hs,
      memLp_indicator_const 1 (hostKraFactor_le ν S k _ hs).nullMeasurableSet c
        (Or.inr (measure_ne_top ν s))⟩, by simp⟩
  have hApp_set : ∀ s, MeasurableSet[Zinf.ms] s → ∀ c : ℝ, App (s.indicator fun _ => c) := by
    intro s hs
    refine @MeasurableSpace.induction_on_inter Y Zinf.ms
      (fun s _ => ∀ c : ℝ, App (s.indicator fun _ => c)) C hgen hpi
      (fun c => hbasic ∅ ⟨0, @MeasurableSet.empty _ (Zk 0)⟩ c)
      (fun s hs c => hbasic s hs c) ?_ ?_ s hs
    · intro t _ ht c
      have h1 := hbasic Set.univ ⟨0, @MeasurableSet.univ _ (Zk 0)⟩ c
      have e : (tᶜ.indicator fun _ => c) =
          ((Set.univ : Set Y).indicator fun _ => c) + t.indicator fun _ => -c := by
        funext y; by_cases hy : y ∈ t <;> simp [hy]
      rw [e]; exact hApp_add h1 (ht (-c))
    · intro f hd hfm hf c
      have hfin : ∀ n : ℕ, App ((⋃ k < n, f k).indicator fun _ => c) := by
        intro n; induction n with
        | zero => simpa using hbasic ∅ ⟨0, @MeasurableSet.empty _ (Zk 0)⟩ c
        | succ n ih =>
          have hdj : Disjoint (⋃ k < n, f k) (f n) :=
            Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
          have e : (⋃ k < n + 1, f k).indicator (fun _ => c) =
              ((⋃ k < n, f k).indicator fun _ => c) + (f n).indicator fun _ => c := by
            rw [Set.biUnion_lt_succ, Set.indicator_union_of_disjoint hdj]; rfl
          rw [e]; exact hApp_add ih (hf n c)
      intro δ hδ
      have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
      obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := ν) (p := 1) ENNReal.one_ne_top c hδ2
      have hfm' : ∀ i, MeasurableSet (f i) := fun i => Zinf.le _ (hfm i)
      have hUm : ∀ n : ℕ, MeasurableSet (⋃ k < n, f k) := fun n =>
        MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm' k
      have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, f i) \ ⋃ k < n, f k) := fun n =>
        MeasurableSet.diff (MeasurableSet.iUnion hfm') (hUm n)
      have hanti : Antitone fun n : ℕ => (⋃ i, f i) \ ⋃ k < n, f k := by
        intro m n hmn
        exact Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
          Set.subset_iUnion₂ (s := fun k (_ : k < n) => f k) k (lt_of_lt_of_le hk hmn))
      have hinter : ⋂ n : ℕ, ((⋃ i, f i) \ ⋃ k < n, f k) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
        have h1 := Set.mem_iInter.1 hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
        exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
      have hlim : Tendsto (fun n : ℕ => ν ((⋃ i, f i) \ ⋃ k < n, f k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hRm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top ν _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
      obtain ⟨h', hh', h1⟩ := hfin n (δ / 2) hδ2
      refine ⟨h', hh', ?_⟩
      have e : ((⋃ i, f i).indicator fun _ => c) - h' =
          (((⋃ k < n, f k).indicator fun _ => c) - h') +
            ((⋃ i, f i) \ ⋃ k < n, f k).indicator fun _ => c := by
        funext y
        by_cases h2 : y ∈ ⋃ k < n, f k
        · have h3 : y ∈ ⋃ i, f i := by
            obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
          simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
            Set.indicator_of_notMem (fun h : y ∈ (⋃ i, f i) \ ⋃ k < n, f k => h.2 h2), add_zero]
        · by_cases h3 : y ∈ ⋃ i, f i
          · have h4 : y ∈ (⋃ i, f i) \ ⋃ k < n, f k := ⟨h3, h2⟩
            simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem h2,
              Set.indicator_of_mem h3, Set.indicator_of_mem h4]; ring
          · simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem h3,
              Set.indicator_of_notMem (fun h : y ∈ (⋃ i, f i) \ ⋃ k < n, f k => h3 h.1), add_zero]
      rw [e]
      exact (eLpNorm_add_le le_rfl).trans
        ((add_le_add h1 (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_eq (ENNReal.add_halves δ))
  have hg_copy := hg
  obtain ⟨g0, hg0m, hgg0⟩ := hg_copy
  have hg1_lp : MemLp g 1 ν :=
    memLp_top_of_bound (hg.mono Zinf.le) 1 (Eventually.of_forall fun y => by simpa using hg1 y)
      |>.mono_exponent le_top
  have hg0_lp : MemLp g0 1 (ν.trim Zinf.le) := by
    rw [memLp_iff, eLpNorm_trim Zinf.le hg0m]; exact hg1_lp.ae_eq hgg0
  have key := @MemLp.induction_dense Y ℝ Zinf.ms _ 1 (ν.trim Zinf.le) ENNReal.one_ne_top
    (fun h => Good h ∧ StronglyMeasurable[Zinf.ms] h)
    (by
      intro c s hs _ δ hδ
      obtain ⟨h', hh', hh'δ⟩ := hApp_set s hs c δ hδ
      have ⟨k, hk_m, _⟩ := hh'
      have hsm : StronglyMeasurable[Zinf.ms] h' := (hk_m.mono (le_iSup Zk k) le_rfl).stronglyMeasurable
      refine ⟨h', ?_, hh', hsm⟩
      rw [eLpNorm_trim Zinf.le (hsm.sub (stronglyMeasurable_const.indicator hs)), eLpNorm_sub_comm]
      exact hh'δ)
    (fun u v hu hv => ⟨hGood_add hu.1 hv.1, hu.2.add hv.2⟩) g0 hg0_lp
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨h', hh'δ, ⟨k, hk_m, hk_lp⟩, hsm⟩ := key
  rw [eLpNorm_trim Zinf.le (hg0m.sub hsm)] at hh'δ
  have heLp : eLpNorm (g - h') 1 ν ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_congr_ae ?_).trans_le hh'δ
    filter_upwards [hgg0] with y hy; simp only [Pi.sub_apply, hy]
  let g' : Y → ℝ := fun y => max (-1) (min 1 (h' y))
  have hg'm : Measurable[Zk k] g' :=
    measurable_const.max (measurable_const.min hk_m)
  have hg'1 : ∀ y, |g' y| ≤ 1 := fun y => by
    dsimp only [g']; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpt : ∀ y, |g y - g' y| ≤ |g y - h' y| := fun y => by
    have ⟨hgl, hgu⟩ := abs_le.mp (hg1 y)
    dsimp only [g']
    rcases le_total (h' y) (-1) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rcases le_total (h' y) 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hdiff_asm : AEStronglyMeasurable (g - h') ν :=
    (hg.mono Zinf.le).sub (hk_m.mono (hostKraFactor_le ν S k) le_rfl).aestronglyMeasurable
  have hint_gh : Integrable (fun y => |g y - h' y|) ν := by
    have hmem : MemLp (g - h') 1 ν := hg1_lp.sub hk_lp
    simpa [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem).norm
  have hint_gg' : ∫ y, |g y - g' y| ∂ν ≤ ∫ y, |g y - h' y| ∂ν :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint_gh
      (Eventually.of_forall hpt)
  have heq_int : ∫ y, |g y - h' y| ∂ν = (eLpNorm (g - h') 1 ν).toReal := by
    have h1 := integral_norm_eq_lintegral_enorm hdiff_asm
    rw [← eLpNorm_one_eq_lintegral_enorm hdiff_asm] at h1
    simpa [Real.norm_eq_abs, Pi.sub_apply] using h1
  refine ⟨k, g', hg'm, hg'1, ?_⟩
  calc ∫ y, |g y - g' y| ∂ν ≤ (eLpNorm (g - h') 1 ν).toReal := hint_gg'.trans_eq heq_int
    _ ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le heLp
    _ < ε := half_lt_self hε

private lemma c5a_cesaro_conv_of_approx (u : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℂ,
      (∃ L : ℂ, Tendsto (fun N => cesaro N v) atTop (𝓝 L)) ∧
      ∀ᶠ N : ℕ in atTop, ‖cesaro N u - cesaro N v‖ ≤ ε) :
    ∃ L : ℂ, Tendsto (fun N => cesaro N u) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨v, ⟨L, hL⟩, hv⟩ := h (ε / 5) (by positivity)
  obtain ⟨N₁, h1⟩ := Metric.tendsto_atTop.mp hL (ε / 5) (by positivity)
  obtain ⟨N₂, h2⟩ := eventually_atTop.mp hv
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a1 := h1 n (le_trans (le_max_left _ _) hn)
  have a2 := h1 (max N₁ N₂) (le_max_left _ _)
  have b1 := h2 n (le_trans (le_max_right _ _) hn)
  have b2 := h2 (max N₁ N₂) (le_max_right _ _)
  rw [dist_eq_norm] at a1 a2 ⊢
  generalize max N₁ N₂ = m at a2 b2 ⊢
  have e : cesaro n u - cesaro m u =
      ((cesaro n u - cesaro n v) + (cesaro n v - L)) -
        ((cesaro m u - cesaro m v) + (cesaro m v - L)) := by ring
  rw [e]
  have c1 := norm_sub_le ((cesaro n u - cesaro n v) + (cesaro n v - L))
    ((cesaro m u - cesaro m v) + (cesaro m v - L))
  have c2 := norm_add_le (cesaro n u - cesaro n v) (cesaro n v - L)
  have c3 := norm_add_le (cesaro m u - cesaro m v) (cesaro m v - L)
  linarith

private lemma c5a_norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have ha1 : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact c5a_real_prod_le_one _ _ (fun _ _ => norm_nonneg _) (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hbx1 : ‖b x‖ ≤ 1 := hb x (Finset.mem_insert_self x s)
    calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := add_le_add
            (mul_le_mul_of_nonneg_left ha1 (norm_nonneg _))
            (mul_le_mul hbx1 (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
              (fun i hi => hb i (Finset.mem_insert_of_mem hi))) (norm_nonneg _) zero_le_one)
      _ = ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

private lemma c5a_sim_zinf_real (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (b : Fin K → ℤ) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℝ)
    (hg : ∀ i, AEStronglyMeasurable[hostKraInfFactor ν S] (g i) ν)
    (hg1 : ∀ i y, |g i y| ≤ 1) :
    ∀ᵐ y ∂ν, ∀ u : ℤ → ℂ, IsNilsequence u → ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ))) atTop (𝓝 L) := by
  let MF : ℝ := max 1 ‖F‖
  have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_bd : ∀ w, ‖F w‖ ≤ MF := fun w => (F.norm_coe_le_norm w).trans (le_max_right _ _)
  have happrox : ∀ (m : ℕ) (i : Fin K),
      ∃ (k : ℕ) (ψ : Y → ℝ), Measurable ψ ∧ (∀ y, |ψ y| ≤ 1) ∧
        (∫ y, |g i y - ψ y| ∂ν) < ((4 : ℝ) ^ (m + 1))⁻¹ ∧
        ∀ᵐ y ∂ν, ∃ v : ℤ → ℂ, IsNilsequenceOfStep k v ∧
          ∀ n : ℕ, 1 ≤ n → ((ψ (intIter S (b i * n) y) : ℝ) : ℂ) = v n := by
    intro m i
    have hε : (0 : ℝ) < ((4 : ℝ) ^ (m + 1))⁻¹ / 2 := by positivity
    obtain ⟨k, g', hg'm, hg'1, hL1a⟩ := c5a_zinf_approx_zk ν S (g i) (hg i) (hg1 i) _ hε
    have htri : ∀ (ψ : Y → ℝ), Measurable ψ → (∀ y, |ψ y| ≤ 1) →
        (∫ y, |g' y - ψ y| ∂ν) < ((4 : ℝ) ^ (m + 1))⁻¹ / 2 →
        (∫ y, |g i y - ψ y| ∂ν) < ((4 : ℝ) ^ (m + 1))⁻¹ := by
      intro ψ hψm hψ1 hL1b
      have hi1 : Integrable (fun y => |g i y - g' y|) ν :=
        (integrable_const (2 : ℝ)).mono'
          (continuous_abs.comp_aestronglyMeasurable
            (((hg i).mono (hostKraInfFactor_le ν S)).sub (hg'm.mono (hostKraFactor_le ν S k) le_rfl).aestronglyMeasurable))
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (g i y) (g' y), hg1 i y, hg'1 y])
      have hi2 : Integrable (fun y => |g' y - ψ y|) ν :=
        (integrable_const (2 : ℝ)).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((hg'm.mono (hostKraFactor_le ν S k) le_rfl).aestronglyMeasurable.sub hψm.aestronglyMeasurable))
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (g' y) (ψ y), hg'1 y, hψ1 y])
      have hle : ∫ y, |g i y - ψ y| ∂ν ≤ ∫ y, (|g i y - g' y| + |g' y - ψ y|) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi1.add hi2)
          (Eventually.of_forall fun y => abs_sub_le (g i y) (g' y) (ψ y))
      rw [integral_add hi1 hi2] at hle; linarith
    by_cases hpos : 0 < b i
    · obtain ⟨ψ, hψm, hψ1, hL1b, hnil⟩ :=
        hPub.cfh11_nil_approx Y ν S hS k g' hg'm.aestronglyMeasurable hg'1 _ hε
      refine ⟨k, ψ, hψm, hψ1, htri ψ hψm hψ1 hL1b, ?_⟩
      filter_upwards [hnil] with y ⟨v, hv, hveq⟩
      refine ⟨fun n => v (b i * n), c5a_isNilsequenceOfStep_dilate hv (b i), fun n hn => ?_⟩
      obtain ⟨c, hc⟩ : ∃ c : ℕ, b i = (c : ℤ) ∧ 1 ≤ c := ⟨(b i).toNat, by omega, by omega⟩
      have hcn : b i * (n : ℤ) = ((c * n : ℕ) : ℤ) := by rw [hc.1]; push_cast; rfl
      rw [hcn, hveq (c * n) (by nlinarith [hc.2]), ← hcn]
    · have hneg : 0 < -b i := by have := hb0 i; omega
      have hg'symm := c5a_aestronglyMeasurable_symm_of_zk Y hPub ν S hS k g'
        hg'm.aestronglyMeasurable hg'1
      obtain ⟨ψ, hψm, hψ1, hL1b, hnil⟩ :=
        hPub.cfh11_nil_approx Y ν S.symm hS.symm k g' hg'symm hg'1 _ hε
      refine ⟨k, ψ, hψm, hψ1, htri ψ hψm hψ1 hL1b, ?_⟩
      filter_upwards [hnil] with y ⟨v, hv, hveq⟩
      refine ⟨fun n => v ((-b i) * n), c5a_isNilsequenceOfStep_dilate hv (-b i), fun n hn => ?_⟩
      obtain ⟨c, hc⟩ : ∃ c : ℕ, -b i = (c : ℤ) ∧ 1 ≤ c := ⟨(-b i).toNat, by omega, by omega⟩
      have hcn : (-b i) * (n : ℤ) = ((c * n : ℕ) : ℤ) := by rw [hc.1]; push_cast; rfl
      have hiter : intIter S (b i * (n : ℤ)) y = intIter S.symm ((c * n : ℕ) : ℤ) y := by
        rw [← hcn, c5a_intIter_symm_eq, neg_mul, neg_neg]
      rw [hiter, hveq (c * n) (by nlinarith [hc.2]), ← hcn]
  choose kk ψ hψm hψ1 hψL1 hψ_nil using happrox
  let err : ℕ → Fin K → Y → ℝ := fun m i y => |g i y - ψ m i y|
  have herr_int : ∀ m i, Integrable (err m i) ν := fun m i =>
    (integrable_const (2 : ℝ)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (((hg i).mono (hostKraInfFactor_le ν S)).sub (hψm m i).aestronglyMeasurable))
      (Eventually.of_forall fun y => by
        dsimp only [err]; rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (g i y) (ψ m i y), hg1 i y, hψ1 m i y])
  let Lerr : ℕ → Fin K → Y → ℝ := fun m i =>
    ν[err m i | MeasurableSpace.invariants (intIter S (b i) : Y → Y)]
  have hbirk : ∀ m i, ∀ᵐ y ∂ν,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y))
        atTop (𝓝 (Lerr m i y)) := by
    intro m i
    have hb := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
      (measurePreserving_intIterEquiv S hS (b i)) (intIterEquiv S (b i)).measurable (herr_int m i)
    filter_upwards [hb] with y hy
    refine hy.congr fun N => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiter : (intIterEquiv S (b i))^[n] y = intIter S (b i * (n : ℤ)) y := by
      change ((S.toEquiv ^ b i) ^ n) y = (S.toEquiv ^ (b i * (n : ℤ))) y
      rw [← zpow_natCast (S.toEquiv ^ b i) n, ← zpow_mul]
    rw [hiter]
  have hbc : ∀ i : Fin K, ∀ᵐ y ∂ν, ∀ᶠ m : ℕ in atTop, Lerr m i y ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
    intro i
    have hsum_ne_top : (∑' m : ℕ, ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i y}) ≠ ⊤ := by
      have hle_m : ∀ m : ℕ,
          ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i y} ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹) := by
        intro m
        have h0 : 0 ≤ᵐ[ν] Lerr m i := condExp_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg h0 (integrable_condExp (μ := ν))
          (((2 : ℝ) ^ (m + 1))⁻¹)
        rw [integral_condExp (invariants_le_ambient _)] at hmarkov
        have hreal : (ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i y}).toReal ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
          have h1 := hmarkov.trans (hψL1 m i).le
          have h4 : ((4 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ := by
            rw [← mul_inv, ← mul_pow]; norm_num
          rw [h4] at h1; exact le_of_mul_le_mul_left h1 (by positivity)
        calc ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i y}
            ≤ ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i y} :=
              measure_mono fun _ h => le_of_lt (show ((2 : ℝ) ^ (m + 1))⁻¹ < Lerr m i _ from h)
          _ = ENNReal.ofReal (ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ ≤ Lerr m i y}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
          _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹) := ENNReal.ofReal_le_ofReal hreal
      have hgeom : (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹)) ≠ ⊤ := by
        have hsumm : Summable (fun m : ℕ => ((2 : ℝ) ^ (m + 1))⁻¹) := by
          refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)).congr fun m => ?_
          rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum hle_m)
    filter_upwards [ae_eventually_notMem hsum_ne_top] with y hy
    filter_upwards [hy] with m hm; exact not_lt.mp hm
  have hall : ∀ᵐ y ∂ν,
      (∀ m i, ∃ v : ℤ → ℂ, IsNilsequenceOfStep (kk m i) v ∧
        ∀ n : ℕ, 1 ≤ n → ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ) = v n) ∧
      (∀ m i, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y))
        atTop (𝓝 (Lerr m i y))) ∧
      (∀ i, ∀ᶠ m : ℕ in atTop, Lerr m i y ≤ ((2 : ℝ) ^ (m + 1))⁻¹) :=
    (ae_all_iff.2 fun m => ae_all_iff.2 fun i => hψ_nil m i).and
      ((ae_all_iff.2 fun m => ae_all_iff.2 fun i => hbirk m i).and (ae_all_iff.2 hbc))
  filter_upwards [hall] with y ⟨hy_nil, hy_birk, hy_bc⟩ u ⟨q, hq⟩
  obtain ⟨Mu, hMu0, hMu⟩ := c5a_isNilsequenceOfStep_bdd hq
  refine c5a_cesaro_conv_of_approx _ fun δ hδ => ?_
  have hbc_all : ∀ᶠ m : ℕ in atTop, ∀ i : Fin K, Lerr m i y ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
    Filter.eventually_all.mpr hy_bc
  have hpow_small : ∀ᶠ m : ℕ in atTop,
      (Mu + 1) * MF * ((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) < δ := by
    have ht : Tendsto (fun m : ℕ => (Mu + 1) * MF * ((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹))
        atTop (𝓝 0) := by
      have h0 : (Mu + 1) * MF * ((K : ℝ) + 1) * 0 = 0 := by ring
      rw [← h0]; refine tendsto_const_nhds.mul ?_
      have h2 : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h2.congr fun m => ?_
      rw [pow_succ, one_div, inv_pow, mul_inv]; ring
    exact ht.eventually (gt_mem_nhds hδ)
  obtain ⟨m, hm_bc, hm_small⟩ := (hbc_all.and hpow_small).exists
  choose v hv_nil hv_eq using fun i => hy_nil m i
  let Q : ℕ := max q (Finset.univ.sup (kk m))
  have hw_nil : IsNilsequence (fun n => u n * ∏ i : Fin K, v i n) :=
    ⟨Q, c5a_isNilsequenceOfStep_mul
      (c5a_isNilsequenceOfStep_mono (le_max_left _ _) hq)
      (c5a_isNilsequenceOfStep_finset_prod Finset.univ v fun i _ =>
        c5a_isNilsequenceOfStep_mono ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) (hv_nil i))⟩
  obtain ⟨L, hL⟩ := c5a_propA hO F _ hw_nil
  refine ⟨fun n : ℕ => (u n * F (O.point n)) * ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ),
    ⟨L, ?_⟩, ?_⟩
  · let c₀ : ℂ := (u 0 * F (O.point 0)) * ∏ i : Fin K, ((ψ m i (intIter S (b i * (0 : ℕ)) y) : ℝ) : ℂ) -
      (u 0 * ∏ i : Fin K, v i 0) * F (O.point 0)
    have hc₀_tend : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * c₀) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h.mul_const c₀
    have hsum := hL.add hc₀_tend
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
    unfold cesaro; rw [← mul_add]; congr 1
    have hsplit_sum : ∀ fs : ℕ → ℂ, ∑ n ∈ Finset.range N, fs n =
        fs 0 + ∑ n ∈ (Finset.range N).erase 0, fs n := fun fs =>
      (Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega))).symm
    rw [hsplit_sum, hsplit_sum]
    have htail : ∑ n ∈ (Finset.range N).erase 0, (u n * ∏ i : Fin K, v i n) * F (O.point n) =
        ∑ n ∈ (Finset.range N).erase 0,
          (u n * F (O.point n)) * ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn)
      have hprod : ∏ i : Fin K, v i n = ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun i _ => (hv_eq i n hn1).symm
      rw [hprod]; ring
    rw [htail]; dsimp only [c₀]; simp only [Nat.cast_zero, mul_zero]; ring
  · have hbirk_all : ∀ᶠ N : ℕ in atTop, ∀ i : Fin K,
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y) <
          Lerr m i y + ((2 : ℝ) ^ (m + 1))⁻¹ := by
      rw [Filter.eventually_all]
      intro i
      exact (hy_birk m i).eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
    filter_upwards [hbirk_all] with N hN
    have hdiff : ‖cesaro N (fun n : ℕ => (u n * F (O.point n)) * ∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ)) -
        cesaro N (fun n : ℕ => (u n * F (O.point n)) * ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ))‖ ≤
        (Mu + 1) * MF * ∑ i : Fin K, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y) := by
      unfold cesaro
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, _‖
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(u n * F (O.point n)) *
              (∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ) -
               ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ))‖ := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
              exact Finset.sum_congr rfl fun n _ => by rw [← mul_sub]
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((Mu + 1) * MF * ∑ i : Fin K, err m i (intIter S (b i * n) y)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (inv_nonneg.mpr (Nat.cast_nonneg N))
              rw [norm_mul, norm_mul]
              have huF : ‖u n‖ * ‖F (O.point n)‖ ≤ (Mu + 1) * MF :=
                mul_le_mul (by linarith [hMu n]) (hF_bd _) (norm_nonneg _) (by linarith)
              have htp := c5a_norm_prod_sub_prod_le Finset.univ
                (fun i => ((g i (intIter S (b i * n) y) : ℝ) : ℂ))
                (fun i => ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ))
                (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 i _)
                (fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hψ1 m i _)
              have htp' : ‖∏ i : Fin K, ((g i (intIter S (b i * n) y) : ℝ) : ℂ) -
                  ∏ i : Fin K, ((ψ m i (intIter S (b i * n) y) : ℝ) : ℂ)‖ ≤
                  ∑ i : Fin K, err m i (intIter S (b i * n) y) :=
                htp.trans_eq (Finset.sum_congr rfl fun i _ => by
                  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
              exact mul_le_mul huF htp' (norm_nonneg _) (by positivity)
        _ = (Mu + 1) * MF * ∑ i : Fin K, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y) := by
              rw [← Finset.mul_sum, mul_left_comm ((N : ℝ)⁻¹), Finset.sum_comm, Finset.mul_sum]
    have hsum_le : ∑ i : Fin K, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y) ≤
        ((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) := by
      calc ∑ i : Fin K, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, err m i (intIter S (b i * n) y)
          ≤ ∑ _i : Fin K, (2 * ((2 : ℝ) ^ (m + 1))⁻¹) :=
            Finset.sum_le_sum fun i _ => by linarith [hN i, hm_bc i]
        _ = (K : ℝ) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) := by
            nlinarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ (m + 1))⁻¹ by positivity]
    calc _ ≤ (Mu + 1) * MF * (((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹)) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = (Mu + 1) * MF * ((K : ℝ) + 1) * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) := by ring
      _ ≤ δ := hm_small.le

/-- Part B of Lemma 5.2: `Z_∞(S)`-measurable tuples converge against all nilsequences at once. -/
private lemma c5a_sim_zinf (hPub : PublishedInputs) (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (K : ℕ) (_hK : 1 ≤ K) (b : Fin K → ℤ)
    (_hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ)
    (hg : ∀ i, AEStronglyMeasurable[hostKraInfFactor ν S] (g i) ν ∧ MemLp (g i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∀ u : ℤ → ℂ, IsNilsequence u → ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  have hrep : ∀ i : Fin K, ∃ (Mi : ℝ) (gi : Y → ℂ), 0 < Mi ∧
      AEStronglyMeasurable[hostKraInfFactor ν S] gi ν ∧ (∀ y, ‖gi y‖ ≤ 1) ∧
      (∀ᵐ y ∂ν, g i y = (Mi : ℂ) * gi y) := by
    intro i
    obtain ⟨g', M₀, _, hg'b, hgg'⟩ := c5a_rep (hg i).2
    let M := max 1 M₀
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let gi : Y → ℂ := fun y => ((M : ℂ)⁻¹) * g' y
    have hgi_eq : gi =ᵐ[ν] fun y => ((M : ℂ)⁻¹) * g i y :=
      hgg'.symm.mono fun y hy => by dsimp only [gi]; rw [hy]
    refine ⟨M, gi, hMpos, (aestronglyMeasurable_const.mul (hg i).1).congr hgi_eq.symm, fun y => ?_, ?_⟩
    · dsimp only [gi]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
      exact (inv_mul_le_iff₀ hMpos).mpr (((hg'b y).trans (le_max_right _ _)).trans (by linarith))
    · filter_upwards [hgg'] with y hy
      dsimp only [gi]; rw [hy, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne'), one_mul]
  choose M g1 hMpos hg1_zinf hg1b hgg1 using hrep
  let gpart : Bool → Fin K → Y → ℝ := fun b i y => if b then (g1 i y).im else (g1 i y).re
  have hpart_all : ∀ᵐ y ∂ν, ∀ ε : Fin K → Bool, ∀ u : ℤ → ℂ, IsNilsequence u →
      ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ)))
        atTop (𝓝 L) := by
    refine ae_all_iff.2 fun ε => c5a_sim_zinf_real hPub O hO F Y ν S hS K b hb0
      (fun i => gpart (ε i) i)
      (fun i => by dsimp only [gpart]; split_ifs
                   · exact Complex.continuous_im.comp_aestronglyMeasurable (hg1_zinf i)
                   · exact Complex.continuous_re.comp_aestronglyMeasurable (hg1_zinf i))
      (fun i y => by dsimp only [gpart]; split_ifs
                     · exact (Complex.abs_im_le_norm _).trans (hg1b i y)
                     · exact (Complex.abs_re_le_norm _).trans (hg1b i y))
  have horbit_eq : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ),
      g i (intIter S (b i * n) y) = (M i : ℂ) * g1 i (intIter S (b i * n) y) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
      (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae_eq_comp (hgg1 i)
  filter_upwards [hpart_all, horbit_eq] with y hy_conv hy_orb u hu
  choose Lε hLε using fun ε => hy_conv ε u hu
  let Cscale : ℂ := ∏ i : Fin K, (M i : ℂ)
  refine ⟨Cscale * ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) * Lε ε, ?_⟩
  have hsum_tend : Tendsto (fun N : ℕ =>
      Cscale * ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) *
        cesaro N (fun n : ℕ =>
          (u n * F (O.point n)) * ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ)))
      atTop (𝓝 (Cscale * ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) * Lε ε)) :=
    tendsto_const_nhds.mul (tendsto_finset_sum _ fun ε _ => tendsto_const_nhds.mul (hLε ε))
  refine hsum_tend.congr fun N => ?_
  unfold cesaro; rw [Finset.mul_sum]
  have hrew : ∀ ε : Fin K → Bool,
      Cscale * ((Complex.I ^ boolWeight ε) * ((N : ℂ)⁻¹ *
        ∑ n ∈ Finset.range N, (u n * F (O.point n)) *
          ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ))) =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        Cscale * (Complex.I ^ boolWeight ε) * ((u n * F (O.point n)) *
          ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ)) := fun ε => by
    rw [← mul_assoc, mul_left_comm _ ((N : ℂ)⁻¹), Finset.mul_sum]
  simp_rw [hrew, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hprod_eq : ∏ i : Fin K, g i (intIter S (b i * n) y) =
      Cscale * ∏ i : Fin K, g1 i (intIter S (b i * n) y) := by
    dsimp only [Cscale]; simp_rw [hy_orb]; exact Finset.prod_mul_distrib
  have hsplit_g : ∏ i : Fin K, g1 i (intIter S (b i * n) y) =
      ∑ ε : Fin K → Bool, (Complex.I ^ boolWeight ε) *
        ∏ i : Fin K, ((gpart (ε i) i (intIter S (b i * n) y) : ℝ) : ℂ) := by
    have hpt : ∀ i : Fin K, g1 i (intIter S (b i * n) y) =
        Complex.I * ((gpart true i (intIter S (b i * n) y) : ℝ) : ℂ) +
        ((gpart false i (intIter S (b i * n) y) : ℝ) : ℂ) := fun i => by
      dsimp only [gpart]; simp only [↓reduceIte, Bool.false_eq_true, mul_comm Complex.I, add_comm]
      exact (Complex.re_add_im _).symm
    simp_rw [hpt]; rw [Fintype.prod_add]
    refine Fintype.sum_equiv
      { toFun := fun T_set i => decide (i ∈ T_set)
        invFun := fun ε => Finset.univ.filter fun i => ε i = true
        left_inv := fun T_set => by ext i; simp
        right_inv := fun ε => by funext i; cases h : ε i <;> simp [h] } _ _ fun T_set => ?_
    dsimp only [Equiv.coe_fn_mk]
    have hbw : boolWeight (fun i => decide (i ∈ T_set)) = T_set.card := by
      unfold boolWeight; congr 1; ext i; simp
    rw [hbw, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]; congr 1
    rw [← Finset.prod_mul_prod_compl T_set (fun i => ((gpart (decide (i ∈ T_set)) i (intIter S (b i * n) y) : ℝ) : ℂ))]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · exact Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ T_set := Finset.mem_compl.mp hi; simp [hni]
  rw [hprod_eq, hsplit_g]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ => by ring

/-- **Lemma 5.2** (Simultaneous nilsequence convergence for a transferred block):
under the hypotheses of Theorem 5.1, there exists a Borel conull set `Y' ⊆ Y` on which
`E_{n < N} u_n F(O.point n) ∏_i g_i(S^{b_i n} y)` converges simultaneously for ALL nilsequences
`u`, and vanishes for ALL nilsequences `u` whenever `ν[g_j | Z_∞(S)] =ᵐ 0` for some `j`. -/
theorem lem_5_2_sim_nil
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
      (∀ y ∈ Y', ∀ u : ℤ → ℂ, IsNilsequence u →
        ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
          u n * (F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)))) atTop (𝓝 L)) ∧
      ((∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) →
        ∀ y ∈ Y', ∀ u : ℤ → ℂ, IsNilsequence u →
          Tendsto (fun N => cesaro N (fun n : ℕ =>
            u n * (F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)))) atTop (𝓝 0)) := by
  have h1 := c5a_split ν S b
    {w : ℕ → ℂ | ∃ u : ℤ → ℂ, IsNilsequence u ∧ w = fun n : ℕ => u n * F (O.point n)}
    ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩
    (fun h hh => by
      filter_upwards [c5a_sim_zinf hPub O hO F Y ν S hS K hK b hb hb0 h hh] with y hy
      rintro w ⟨u, hu, rfl⟩
      exact hy u hu)
    (fun h hh hj => by
      filter_upwards [c5a_sim_vanish hPub O hO F Y ν S hS K hK b hb hb0 h hh hj] with y hy
      rintro w ⟨u, hu, rfl⟩
      exact hy u hu)
    Finset.univ g hg (fun i hi => absurd (Finset.mem_univ i) hi)
  have h2 : ∀ᵐ y ∂ν, (∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) →
      ∀ u : ℤ → ℂ, IsNilsequence u → Tendsto (fun N => cesaro N (fun n : ℕ =>
        (u n * F (O.point n)) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
    by_cases hj : ∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0
    · filter_upwards [c5a_sim_vanish hPub O hO F Y ν S hS K hK b hb hb0 g hg hj] with y hy _
      exact hy
    · exact Eventually.of_forall fun y h => absurd h hj
  obtain ⟨Y', hY'm, hY'1, hY'⟩ := c5a_conull (h1.and h2)
  refine ⟨Y', hY'm, hY'1, fun y hy u hu => ?_, fun hj y hy u hu => ?_⟩
  · obtain ⟨L, hL⟩ := (hY' y hy).1 _ ⟨u, hu, rfl⟩
    refine ⟨L, hL.congr fun N => ?_⟩
    simp only [mul_assoc]
  · refine ((hY' y hy).2 hj u hu).congr fun N => ?_
    simp only [mul_assoc]

/-! ### Lemma 5.3: reduction to one progression and to the two properties -/

/-- Property (a) of `AdmissibleOrbit` along one progression. -/
def c5aPropA (O' : OrbitSpace) (d : ℕ) (t : ℤ) : Prop :=
  ∀ (F : C(O'.Space, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
    ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (O'.point (d * (n : ℤ) + t))))
      atTop (𝓝 L)

/-- The empirical law and property (c) of `AdmissibleOrbit` along one progression. -/
def c5aPropC (O' : OrbitSpace) (d : ℕ) (t : ℤ) : Prop :=
  let z : ℤ → O'.Space := fun n => O'.point (d * n + t)
  let Ud : O'.Space ≃ᵐ O'.Space := intIterEquiv O'.homeo.toMeasurableEquiv d
  ∃ (mW : Measure O'.Space) (_ : IsProbabilityMeasure mW),
    MeasurePreserving Ud mW mW ∧
    (∀ F : C(O'.Space, ℂ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F (z n))) atTop (𝓝 (∫ w, F w ∂mW))) ∧
    ∃ (D : ∀ i : Fin O'.r, SubSigma (O'.K i)),
      (∀ i : Fin O'.r,
        let μi : Measure (O'.K i) := mW.map (fun w => w i)
        haveI : IsProbabilityMeasure μi :=
          ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
        Ergodic (O'.coordStep i d) μi ∧
          IsDistalFactor μi (O'.coordStep i d) (D i) ∧
          IsRelativelyWeaklyMixing μi (O'.coordStep i d) (D i)) ∧
      (let DW : SubSigma O'.Space :=
         SubSigma.iSup fun i : Fin O'.r =>
           SubSigma.comap (fun w : O'.Space => w i) (measurable_pi_apply i) (D i)
       ∀ (ψ : O'.Space → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
       ∀ (φ : ∀ i : Fin O'.r, O'.K i → ℂ),
         (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : O'.Space => w i))) →
         ∫ w, ψ w * (∏ i : Fin O'.r, φ i (w i)) ∂mW =
         ∫ w, ψ w * (∏ i : Fin O'.r,
           ((mW.map (fun w' : O'.Space => w' i))[φ i | (D i).ms]) (w i)) ∂mW)

/-! ### Elementary product density & `appendOrbit` coordinate homeomorphism -/

def c5aCoordIso (C C' : OrbitCoord) (h : C = C') :
    @Homeomorph C.K C'.K C.metric.toUniformSpace.toTopologicalSpace
      C'.metric.toUniformSpace.toTopologicalSpace := by
  subst h; letI := C.metric; exact Homeomorph.refl C.K

def c5aAppendCoord (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (i : Fin (O.r + K)) : OrbitCoord :=
  if h : i.val < O.r then
    { K := O.K ⟨i.val, h⟩
      metric := O.metric ⟨i.val, h⟩
      compact := O.compact ⟨i.val, h⟩
      borel := O.borel ⟨i.val, h⟩
      borelEq := O.borelEq ⟨i.val, h⟩
      standard := O.standard ⟨i.val, h⟩
      U := O.U ⟨i.val, h⟩
      z₀ := O.z₀ ⟨i.val, h⟩ }
  else
    { K := Y
      U := homeoZPow S (b ⟨i.val - O.r, by omega⟩)
      z₀ := y }

def c5aLeftCoord (O : OrbitSpace) (i : Fin O.r) : OrbitCoord :=
  { K := O.K i
    metric := O.metric i
    compact := O.compact i
    borel := O.borel i
    borelEq := O.borelEq i
    standard := O.standard i
    U := O.U i
    z₀ := O.z₀ i }

def c5aRightCoord (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (j : Fin K) : OrbitCoord :=
  { K := Y
    U := homeoZPow S (b j)
    z₀ := y }

lemma c5aAppendCoord_left (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (i : Fin (O.r + K)) (h : i.val < O.r) :
    c5aAppendCoord O Y S b y i = c5aLeftCoord O ⟨i.val, h⟩ := by
  unfold c5aAppendCoord c5aLeftCoord; exact dif_pos h

lemma c5aAppendCoord_right (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (i : Fin (O.r + K)) (h : ¬ i.val < O.r) :
    c5aAppendCoord O Y S b y i = c5aRightCoord Y S b y ⟨i.val - O.r, by omega⟩ := by
  unfold c5aAppendCoord c5aRightCoord; exact dif_neg h

def c5aAppendCoordLeft (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (i : Fin (appendOrbit O Y S b y).r) (h : i.val < O.r) :
    (appendOrbit O Y S b y).K i ≃ₜ O.K ⟨i.val, h⟩ :=
  c5aCoordIso (c5aAppendCoord O Y S b y i) (c5aLeftCoord O ⟨i.val, h⟩)
    (c5aAppendCoord_left O Y S b y i h)

def c5aAppendCoordRight (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y)
    (i : Fin (appendOrbit O Y S b y).r) (h : ¬ i.val < O.r) :
    (appendOrbit O Y S b y).K i ≃ₜ Y :=
  c5aCoordIso (c5aAppendCoord O Y S b y i)
    (c5aRightCoord Y S b y ⟨i.val - O.r, by have := i.isLt; change i.val < O.r + K at this; omega⟩)
    (c5aAppendCoord_right O Y S b y i h)

private lemma c5aCoordIso_point (C C' : OrbitCoord) (h : C = C') (n : ℤ) :
    letI := C.metric; letI := C'.metric
    c5aCoordIso C C' h ((C.U.toEquiv ^ n) C.z₀) = (C'.U.toEquiv ^ n) C'.z₀ := by
  subst h; rfl

def c5aAppendHomeo (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) :
    (appendOrbit O Y S b y).Space ≃ₜ (O.Space × (Fin K → Y)) where
  toFun w :=
    (fun i : Fin O.r => c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt
       (w ⟨i.val, Nat.lt_add_right K i.isLt⟩),
     fun j : Fin K => c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
       (Nat.not_lt.mpr (Nat.le_add_right O.r j.val))
       (w ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩))
  invFun p i :=
    if h : i.val < O.r then
      (c5aAppendCoordLeft O Y S b y i h).symm (p.1 ⟨i.val, h⟩)
    else
      have hiK : i.val - O.r < K := by have := i.isLt; change i.val < O.r + K at this; omega
      (c5aAppendCoordRight O Y S b y i h).symm (p.2 ⟨i.val - O.r, hiK⟩)
  left_inv w := by
    funext i
    by_cases h : i.val < O.r
    · simp only [h, ↓reduceDIte]; exact (c5aAppendCoordLeft O Y S b y i h).symm_apply_apply (w i)
    · simp only [h, ↓reduceDIte]
      have hiK : i.val - O.r < K := by have := i.isLt; change i.val < O.r + K at this; omega
      have hcongr : ∀ (i₁ i₂ : Fin (appendOrbit O Y S b y).r) (h₁ : ¬ i₁.val < O.r) (h₂ : ¬ i₂.val < O.r),
          i₁ = i₂ → c5aAppendCoordRight O Y S b y i₁ h₁ (w i₁) = c5aAppendCoordRight O Y S b y i₂ h₂ (w i₂) := by
        rintro i₁ _ h₁ h₂ rfl; rfl
      have hi : (⟨O.r + (i.val - O.r), Nat.add_lt_add_left hiK O.r⟩ :
          Fin (appendOrbit O Y S b y).r) = i := Fin.ext (by dsimp only; omega)
      rw [hcongr _ _ _ h hi]
      exact (c5aAppendCoordRight O Y S b y i h).symm_apply_apply (w i)
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp only; simp only [i.isLt, ↓reduceDIte]
      exact (c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt).apply_symm_apply (p.1 i)
    · have hnot : ¬ (O.r + j.val < O.r) := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
      dsimp only; simp only [hnot, ↓reduceDIte]
      have hj : (⟨O.r + j.val - O.r, by omega⟩ : Fin K) = j := Fin.ext (Nat.add_sub_cancel_left O.r j.val)
      rw [hj]
      exact (c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot).apply_symm_apply (p.2 j)
  continuous_toFun :=
    Continuous.prodMk
      (continuous_pi fun i => (c5aAppendCoordLeft O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt).continuous.comp
        (continuous_apply _))
      (continuous_pi fun j => (c5aAppendCoordRight O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩
        (Nat.not_lt.mpr (Nat.le_add_right O.r j.val))).continuous.comp (continuous_apply _))
  continuous_invFun := continuous_pi fun i => by
    by_cases h : i.val < O.r
    · simp only [h, ↓reduceDIte]
      exact (c5aAppendCoordLeft O Y S b y i h).symm.continuous.comp
        ((continuous_apply (⟨i.val, h⟩ : Fin O.r)).comp continuous_fst)
    · have hiK : i.val - O.r < K := by have := i.isLt; change i.val < O.r + K at this; omega
      simp only [h, ↓reduceDIte]
      exact (c5aAppendCoordRight O Y S b y i h).symm.continuous.comp
        ((continuous_apply (⟨i.val - O.r, hiK⟩ : Fin K)).comp continuous_snd)

lemma c5aAppendHomeo_point_fst (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) (n : ℤ) :
    (c5aAppendHomeo O Y S b y ((appendOrbit O Y S b y).point n)).1 = O.point n := by
  funext i
  exact c5aCoordIso_point (c5aAppendCoord O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩)
    (c5aLeftCoord O i) (c5aAppendCoord_left O Y S b y ⟨i.val, Nat.lt_add_right K i.isLt⟩ i.isLt) n

lemma c5aAppendHomeo_point_snd (O : OrbitSpace)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (S : Y ≃ₜ Y) {K : ℕ} (b : Fin K → ℤ) (y : Y) (n : ℤ) (j : Fin K) :
    (c5aAppendHomeo O Y S b y ((appendOrbit O Y S b y).point n)).2 j =
      intIter S.toMeasurableEquiv (b j * n) y := by
  have hnot : ¬ (O.r + j.val < O.r) := Nat.not_lt.mpr (Nat.le_add_right O.r j.val)
  have h1 := c5aCoordIso_point (c5aAppendCoord O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩)
    (c5aRightCoord Y S b y ⟨O.r + j.val - O.r, by omega⟩)
    (c5aAppendCoord_right O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩ hnot) n
  have hj : (⟨O.r + j.val - O.r, by omega⟩ : Fin K) = j := Fin.ext (Nat.add_sub_cancel_left O.r j.val)
  change c5aCoordIso (c5aAppendCoord O Y S b y ⟨O.r + j.val, Nat.add_lt_add_left j.isLt O.r⟩)
    (c5aRightCoord Y S b y ⟨O.r + j.val - O.r, by omega⟩) _ _ = _
  refine h1.trans ?_
  change ((S.toEquiv ^ b ⟨O.r + j.val - O.r, by omega⟩) ^ n) y = (S.toEquiv ^ (b j * n)) y
  rw [hj, ← zpow_mul]

section C5aDensity

variable {W Y : Type} [MetricSpace W] [CompactSpace W] [MetricSpace Y] [CompactSpace Y] {K : ℕ}

noncomputable def c5aElem (f : C(W, ℂ)) (g : Fin K → C(Y, ℂ)) : C(W × (Fin K → Y), ℂ) :=
  f.comp ⟨fun q => q.1, continuous_fst⟩ *
    ∏ i : Fin K, (g i).comp ⟨fun q => q.2 i, (continuous_apply i).comp continuous_snd⟩

lemma c5aElem_apply (f : C(W, ℂ)) (g : Fin K → C(Y, ℂ)) (q : W × (Fin K → Y)) :
    c5aElem f g q = f q.1 * ∏ i : Fin K, g i (q.2 i) := by
  simp [c5aElem, ContinuousMap.prod_apply]

private lemma c5a_continuous_elem :
    Continuous (fun q : C(W, ℂ) × (Fin K → C(Y, ℂ)) => c5aElem q.1 q.2) := by
  unfold c5aElem
  refine ((ContinuousMap.continuous_precomp _).comp continuous_fst).mul ?_
  exact continuous_finsetProd _ fun i _ =>
    (ContinuousMap.continuous_precomp _).comp ((continuous_apply i).comp continuous_snd)

private def c5aElemSet (W Y : Type) [MetricSpace W] [CompactSpace W] [MetricSpace Y]
    [CompactSpace Y] (K : ℕ) : Set C(W × (Fin K → Y), ℂ) :=
  Set.range fun q : C(W, ℂ) × (Fin K → C(Y, ℂ)) => c5aElem q.1 q.2

private lemma c5aElem_one : c5aElem (1 : C(W, ℂ)) (fun _ : Fin K => (1 : C(Y, ℂ))) = 1 := by
  ext q; simp [c5aElem_apply]

private noncomputable def c5aElemAlg (W Y : Type) [MetricSpace W] [CompactSpace W] [MetricSpace Y]
    [CompactSpace Y] (K : ℕ) : StarSubalgebra ℂ C(W × (Fin K → Y), ℂ) where
  carrier := Submodule.span ℂ (c5aElemSet W Y K)
  mul_mem' := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul (SetLike.mem_coe.mp hx) (SetLike.mem_coe.mp hy)
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(p.1 * q.1, fun i => p.2 i * q.2 i), ?_⟩
    ext z; simp only [c5aElem_apply, ContinuousMap.mul_apply, Finset.prod_mul_distrib]; ring
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  algebraMap_mem' := by
    intro c
    have h1 : (1 : C(W × (Fin K → Y), ℂ)) ∈ Submodule.span ℂ (c5aElemSet W Y K) :=
      Submodule.subset_span ⟨(1, fun _ => 1), c5aElem_one⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c h1
  star_mem' := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ (c5aElemSet W Y K))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩
      refine Submodule.subset_span ⟨(star q.1, fun i => star (q.2 i)), ?_⟩
      ext z; simp [c5aElem_apply]
    · simp
    · intro x y _ _ h1 h2; rw [star_add]; exact Submodule.add_mem _ h1 h2
    · intro c x _ h1; rw [star_smul]; exact Submodule.smul_mem _ _ h1

noncomputable def c5aDistFun {X : Type} [MetricSpace X] (x : X) : C(X, ℂ) :=
  ⟨fun z => ((dist z x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩

lemma c5aDistFun_ne {X : Type} [MetricSpace X] {x x' : X} (h : x ≠ x') :
    c5aDistFun x' x ≠ c5aDistFun x' x' := by
  change ((dist x x' : ℝ) : ℂ) ≠ ((dist x' x' : ℝ) : ℂ)
  rw [dist_self]; exact_mod_cast (dist_pos.mpr h).ne'

private lemma c5aElemAlg_sep : (c5aElemAlg W Y K).SeparatesPoints := by
  classical
  rintro ⟨w, ξ⟩ ⟨w', ξ'⟩ hne
  by_cases hw : w = w'
  · have hξ : ξ ≠ ξ' := fun h => hne (by rw [hw, h])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
    refine ⟨_, ⟨c5aElem 1 (Function.update (fun _ => 1) i (c5aDistFun (ξ' i))),
      Submodule.subset_span ⟨(1, Function.update (fun _ => 1) i (c5aDistFun (ξ' i))), rfl⟩, rfl⟩, ?_⟩
    have key : ∀ q : W × (Fin K → Y),
        c5aElem (1 : C(W, ℂ)) (Function.update (fun _ => 1) i (c5aDistFun (ξ' i))) q =
          c5aDistFun (ξ' i) (q.2 i) := by
      intro q; rw [c5aElem_apply, Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Function.update_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    change c5aElem _ _ _ ≠ c5aElem _ _ _
    rw [key, key]; exact c5aDistFun_ne hi
  · refine ⟨_, ⟨c5aElem (c5aDistFun w') (fun _ => 1),
      Submodule.subset_span ⟨(c5aDistFun w', fun _ => 1), rfl⟩, rfl⟩, ?_⟩
    change c5aElem _ _ _ ≠ c5aElem _ _ _
    rw [c5aElem_apply, c5aElem_apply]; simpa using c5aDistFun_ne hw

private lemma c5a_mem_closure_elemAlg (Φ : C(W × (Fin K → Y), ℂ)) :
    Φ ∈ closure ((c5aElemAlg W Y K : StarSubalgebra ℂ C(W × (Fin K → Y), ℂ)) :
      Set C(W × (Fin K → Y), ℂ)) := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (c5aElemAlg W Y K) c5aElemAlg_sep
  have hmem : Φ ∈ (c5aElemAlg W Y K).topologicalClosure := by
    rw [htop]; exact StarSubalgebra.mem_top
  exact hmem

private def c5aNilWeight (a : ℕ → ℂ) : Prop :=
  ∀ u : ℤ → ℂ, IsNilsequence u → ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * a n)) atTop (𝓝 L)

private lemma c5aNilWeight_isClosed {X : Type} [TopologicalSpace X] [CompactSpace X] (p : ℕ → X) :
    IsClosed {Φ : C(X, ℂ) | c5aNilWeight (fun n => Φ (p n))} := by
  refine isClosed_of_closure_subset fun Φ hΦ u ⟨q, hq⟩ => ?_
  obtain ⟨Mu, hMu0, hMu⟩ := c5a_isNilsequenceOfStep_bdd hq
  refine c5a_cesaro_conv_of_approx _ fun ε hε => ?_
  obtain ⟨Ψ, hΨ, hd⟩ := Metric.mem_closure_iff.mp hΦ (ε / (Mu + 1)) (by positivity)
  refine ⟨fun n => u n * Ψ (p n), hΨ u ⟨q, hq⟩, Eventually.of_forall fun N => ?_⟩
  unfold cesaro
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hN : N = 0
  · simp [hN, hε.le]
  · calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (u n * Φ (p n) - u n * Ψ (p n))‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖u n * Φ (p n) - u n * Ψ (p n)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, ε := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (inv_nonneg.mpr (Nat.cast_nonneg N))
          rw [← mul_sub, norm_mul, ← dist_eq_norm]
          have hd' : dist (Φ (p n)) (Ψ (p n)) ≤ ε / (Mu + 1) :=
            (ContinuousMap.dist_apply_le_dist (p n)).trans hd.le
          calc ‖u n‖ * dist (Φ (p n)) (Ψ (p n))
              ≤ (Mu + 1) * (ε / (Mu + 1)) :=
                mul_le_mul (by linarith [hMu n]) hd' dist_nonneg (by positivity)
            _ = ε := mul_div_cancel₀ ε (by linarith)
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

private noncomputable def c5aNilSub {X : Type} [TopologicalSpace X] (p : ℕ → X) :
    Submodule ℂ C(X, ℂ) where
  carrier := {Φ : C(X, ℂ) | c5aNilWeight (fun n => Φ (p n))}
  zero_mem' := fun u _ => ⟨0, by simp [cesaro]⟩
  add_mem' := fun {x y} hx hy u hu => by
    obtain ⟨L₁, hL₁⟩ := hx u hu
    obtain ⟨L₂, hL₂⟩ := hy u hu
    refine ⟨L₁ + L₂, (hL₁.add hL₂).congr fun N => ?_⟩
    rw [← c5a_cesaro_add]; congr 1; funext n; simp [mul_add]
  smul_mem' := fun c {x} hx u hu => by
    obtain ⟨L, hL⟩ := hx u hu
    refine ⟨c * L, (hL.const_mul c).congr fun N => ?_⟩
    rw [← c5a_cesaro_const_mul]; congr 1; funext n; simp; ring

private lemma c5a_nilWeight_of_dense (p : ℕ → W × (Fin K → Y))
    (h : ∀ (k : ℕ) (s : Fin K → ℕ), c5aNilWeight (fun n =>
      TopologicalSpace.denseSeq C(W, ℂ) k (p n).1 *
        ∏ i : Fin K, TopologicalSpace.denseSeq C(Y, ℂ) (s i) ((p n).2 i)))
    (Φ : C(W × (Fin K → Y), ℂ)) : c5aNilWeight (fun n => Φ (p n)) := by
  have hcl := c5aNilWeight_isClosed p
  have hdr : DenseRange (Prod.map (TopologicalSpace.denseSeq C(W, ℂ))
      (fun (s : Fin K → ℕ) (i : Fin K) => TopologicalSpace.denseSeq C(Y, ℂ) (s i))) :=
    (TopologicalSpace.denseRange_denseSeq C(W, ℂ)).prodMap
      (DenseRange.piMap (f := fun _ : Fin K => TopologicalSpace.denseSeq C(Y, ℂ))
        fun _ => TopologicalSpace.denseRange_denseSeq C(Y, ℂ))
  have hel : ∀ q : C(W, ℂ) × (Fin K → C(Y, ℂ)), c5aNilWeight (fun n => c5aElem q.1 q.2 (p n)) := by
    refine isClosed_property hdr (hcl.preimage c5a_continuous_elem) ?_
    rintro ⟨k, s⟩; simpa [c5aElem_apply] using h k s
  have halg : ∀ Ψ ∈ c5aElemAlg W Y K, Ψ ∈ c5aNilSub p := by
    intro Ψ hΨ
    have h1 : c5aElemSet W Y K ⊆ (c5aNilSub p : Set C(W × (Fin K → Y), ℂ)) := by
      rintro _ ⟨q, rfl⟩; exact hel q
    exact (Submodule.span_le.mpr h1) hΨ
  exact hcl.closure_subset (closure_mono halg (c5a_mem_closure_elemAlg Φ))

end C5aDensity

/-- Closure of property (a) along one progression. -/
lemma c5a_closure_a (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y ≃ₜ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (d : ℕ) (hd : 0 < d) (t : ℤ) :
    ∀ᵐ y ∂ν, c5aPropA (appendOrbit O Y S b y) d t := by
  have hO' : AdmissibleOrbit (O.prog d t) := admissibleOrbit_prog O hO d hd t
  let c : Fin K → ℤ := fun i => (d : ℤ) * b i
  have hc_inj : Function.Injective c := fun i j hij =>
    hb (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') hij)
  have hc0 : ∀ i, c i ≠ 0 := fun i =>
    mul_ne_zero (Int.natCast_ne_zero.mpr hd.ne') (hb0 i)
  have hSme : MeasurePreserving S.toMeasurableEquiv ν ν := hS
  have hdense : ∀ᵐ y ∂ν, ∀ (k : ℕ) (s : Fin K → ℕ), ∀ u : ℤ → ℂ, IsNilsequence u →
      ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        u n * (TopologicalSpace.denseSeq C(O.Space, ℂ) k ((O.prog d t).point n) *
          ∏ i : Fin K, TopologicalSpace.denseSeq C(Y, ℂ) (s i)
            (intIter S.toMeasurableEquiv (b i * (d * (n : ℤ) + t)) y)))) atTop (𝓝 L) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun s => ?_
    let f₀ : C((O.prog d t).Space, ℂ) := TopologicalSpace.denseSeq C(O.Space, ℂ) k
    let g_s : Fin K → Y → ℂ := fun i z =>
      TopologicalSpace.denseSeq C(Y, ℂ) (s i) (intIter S.toMeasurableEquiv (b i * t) z)
    have hgs_mem : ∀ i, MemLp (g_s i) ⊤ ν := fun i => by
      refine memLp_top_of_bound ?_ ‖TopologicalSpace.denseSeq C(Y, ℂ) (s i)‖
        (Eventually.of_forall fun z => (TopologicalSpace.denseSeq C(Y, ℂ) (s i)).norm_coe_le_norm _)
      exact ((TopologicalSpace.denseSeq C(Y, ℂ) (s i)).continuous.measurable.comp
        (measurable_intIter S.toMeasurableEquiv _)).aestronglyMeasurable
    obtain ⟨Y', hY'm, hY'1, hY'conv, _⟩ :=
      lem_5_2_sim_nil hPub (O.prog d t) hO' f₀ Y ν S.toMeasurableEquiv hSme K hK c hc_inj hc0 g_s hgs_mem
    have haeY' : ∀ᵐ y ∂ν, y ∈ Y' := by
      rw [ae_iff, show {y | ¬ y ∈ Y'} = Y'ᶜ from rfl, measure_compl hY'm (measure_ne_top ν _),
        hY'1, measure_univ, tsub_self]
    filter_upwards [haeY'] with y hy u hu
    obtain ⟨L, hL⟩ := hY'conv y hy u hu
    refine ⟨L, hL.congr fun N => ?_⟩
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [g_s, c]; congr 1; congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← intIter_add]; congr 2; ring
  filter_upwards [hdense] with y hy F u hu
  let e := c5aAppendHomeo O Y S b y
  let Φ : C(O.Space × (Fin K → Y), ℂ) := F.comp ⟨e.symm, e.symm.continuous⟩
  let p : ℕ → O.Space × (Fin K → Y) := fun n => e ((appendOrbit O Y S b y).point (d * (n : ℤ) + t))
  have hp_fst : ∀ n : ℕ, (p n).1 = (O.prog d t).point n := fun n => by
    dsimp only [p, e]
    rw [c5aAppendHomeo_point_fst, OrbitSpace.prog_point]
  have hp_snd : ∀ (n : ℕ) (i : Fin K), (p n).2 i =
      intIter S.toMeasurableEquiv (b i * (d * (n : ℤ) + t)) y := fun n i =>
    c5aAppendHomeo_point_snd O Y S b y (d * (n : ℤ) + t) i
  have hΦ := c5a_nilWeight_of_dense p (fun k s => by
    intro v hv
    obtain ⟨L, hL⟩ := hy k s v hv
    refine ⟨L, hL.congr fun N => ?_⟩
    unfold cesaro; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp_rw [hp_fst, hp_snd]) Φ u hu
  obtain ⟨L, hL⟩ := hΦ
  refine ⟨L, hL.congr fun N => ?_⟩
  unfold cesaro; congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [Φ, p, ContinuousMap.comp_apply]
  congr 2; exact e.symm_apply_apply _

/-! ### Helpers for global non-ergodic Furstenberg--Zimmer dichotomy -/

def c5aIsCG {Y : Type*} [MeasurableSpace Y] (A : SubSigma Y) : Prop :=
  ∃ G : ℕ → Set Y, (∀ n, MeasurableSet (G n)) ∧ A.ms = MeasurableSpace.generateFrom (Set.range G)

lemma c5aIsCG_bot (Y : Type*) [MeasurableSpace Y] : c5aIsCG (SubSigma.bot Y) := by
  refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, le_antisymm bot_le ?_⟩
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, rfl⟩; exact @MeasurableSet.empty Y ⊥

lemma c5aIsCG_sup {Y : Type*} [MeasurableSpace Y] {A B : SubSigma Y}
    (hA : c5aIsCG A) (hB : c5aIsCG B) : c5aIsCG (A.sup B) := by
  obtain ⟨G₁, hG₁m, hG₁⟩ := hA
  obtain ⟨G₂, hG₂m, hG₂⟩ := hB
  let G : ℕ → Set Y := fun n => if n % 2 = 0 then G₁ (n / 2) else G₂ (n / 2)
  refine ⟨G, fun n => by dsimp only [G]; split_ifs; exact hG₁m _; exact hG₂m _, ?_⟩
  change A.ms ⊔ B.ms = MeasurableSpace.generateFrom (Set.range G)
  rw [hG₁, hG₂]
  refine le_antisymm (sup_le (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_))
    (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨k, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨2 * k, by simp [G]⟩
  · rintro _ ⟨k, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨2 * k + 1, by
      dsimp only [G]; rw [if_neg (by omega)]; congr 1; omega⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only [G]; split_ifs
    · exact @le_sup_left (MeasurableSpace Y) _ _ _ _ (MeasurableSpace.measurableSet_generateFrom ⟨n / 2, rfl⟩)
    · exact @le_sup_right (MeasurableSpace Y) _ _ _ _ (MeasurableSpace.measurableSet_generateFrom ⟨n / 2, rfl⟩)

lemma c5aIsCG_iSup {Y : Type*} [MeasurableSpace Y] {F : ℕ → SubSigma Y}
    (hF : ∀ n, c5aIsCG (F n)) : c5aIsCG (SubSigma.iSup F) := by
  choose G hGm hG using hF
  let G' : ℕ → Set Y := fun n => G (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨G', fun n => hGm _ _, ?_⟩
  change (⨆ k, (F k).ms) = MeasurableSpace.generateFrom (Set.range G')
  refine le_antisymm (iSup_le fun k => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [hG k]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨Nat.pair k m, by simp [G']⟩
  · rintro _ ⟨n, rfl⟩
    refine le_iSup (fun k => (F k).ms) (Nat.unpair n).1 _ ?_
    rw [hG]; exact MeasurableSpace.measurableSet_generateFrom ⟨(Nat.unpair n).2, rfl⟩

lemma c5aIsCG_comap_complex {Y : Type*} [MeasurableSpace Y] (f : Y → ℂ) (hf : Measurable f) :
    c5aIsCG ⟨MeasurableSpace.comap f inferInstance, hf.comap_le⟩ := by
  let G := MeasurableSpace.natGeneratingSequence ℂ
  refine ⟨fun n => f ⁻¹' G n, fun n => hf (MeasurableSpace.measurableSet_natGeneratingSequence n), ?_⟩
  dsimp only
  have hgen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom (Set.range G) :=
    (MeasurableSpace.generateFrom_natGeneratingSequence ℂ).symm
  conv_lhs => rw [hgen]
  rw [MeasurableSpace.comap_generateFrom]
  congr 1; ext s; simp [Set.mem_image, Set.mem_range]

lemma c5a_lp2_separable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 ν) := by
  haveI : SecondCountableTopology Y := inferInstance
  haveI : MeasurableSpace.CountablyGenerated Y := inferInstance
  obtain ⟨P₀, hP₀c, hP₀pi, hP₀m, hP₀gen⟩ :=
    CantorSzemeredi.Proof.ErgodicDecomp.exists_countable_piSystem Y
  let P : Set (Set Y) := insert Set.univ P₀
  have hPc : P.Countable := hP₀c.insert _
  have hPpi : IsPiSystem P := by
    intro s hs t ht hne
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · exact Or.inl (Set.univ_inter _)
    · rw [Set.univ_inter]; exact Or.inr ht
    · rw [Set.inter_univ]; exact Or.inr hs
    · exact Or.inr (hP₀pi s hs t ht hne)
  have hPm : ∀ s ∈ P, MeasurableSet s := by
    rintro s (rfl | hs); exact MeasurableSet.univ; exact hP₀m s hs
  have hPgen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hPm)
    rw [hP₀gen]; exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
  let coeff : Set ℂ := Set.range fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I
  have hcoeff_c : coeff.Countable := Set.countable_range _
  have hcoeff_dense : Dense coeff := by
    intro z; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
    refine ⟨((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I, ⟨(q₁, q₂), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hre_eq : (z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).re = z.re - (q₁ : ℝ) := by simp
    have him_eq : (z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).im = z.im - (q₂ : ℝ) := by simp
    have hre : |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).re| < ε / 2 := by
      rw [hre_eq, abs_of_pos (by linarith)]; linarith
    have him : |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).im| < ε / 2 := by
      rw [him_eq, abs_of_pos (by linarith)]; linarith
    calc ‖z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)‖
        ≤ |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).re| +
          |(z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < ε / 2 + ε / 2 := add_lt_add hre him
      _ = ε := add_halves ε
  let gens : Set (Lp ℂ 2 ν) :=
    {x | ∃ (c : ℂ) (s : Set Y) (hs : s ∈ P), c ∈ coeff ∧
      x = (memLp_indicator_const 2 (hPm s hs).nullMeasurableSet c (Or.inr (measure_ne_top ν s))).toLp _}
  have hgens_c : gens.Countable := by
    let f : (Σ _ : coeff, P) → Lp ℂ 2 ν := fun ⟨⟨c, _⟩, ⟨s, hs⟩⟩ =>
      (memLp_indicator_const 2 (hPm s hs).nullMeasurableSet c (Or.inr (measure_ne_top ν s))).toLp _
    haveI : Countable coeff := hcoeff_c.to_subtype
    haveI : Countable P := hPc.to_subtype
    refine (Set.countable_range f).mono ?_
    rintro x ⟨c, s, hs, hc, rfl⟩; exact ⟨⟨⟨c, hc⟩, ⟨s, hs⟩⟩, rfl⟩
  haveI : Countable gens := hgens_c.to_subtype
  let D : Set (Lp ℂ 2 ν) := Set.range fun L : List gens => (L.map Subtype.val).sum
  have hDc : D.Countable := Set.countable_range _
  have hD_add : ∀ {x y}, x ∈ D → y ∈ D → x + y ∈ D := by
    rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
    exact ⟨L₁ ++ L₂, by simp⟩
  have hD_zero : (0 : Lp ℂ 2 ν) ∈ D := ⟨[], by simp⟩
  have hD_sub : ∀ {x}, x ∈ gens → x ∈ D := fun {x} hx => ⟨[⟨x, hx⟩], by simp⟩
  have hD_cl_add : ∀ {x y}, x ∈ closure D → y ∈ closure D → x + y ∈ closure D := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢; intro ε hε
    obtain ⟨x', hx', hdx⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨y', hy', hdy⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨x' + y', hD_add hx' hy', ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have e : x + y - (x' + y') = (x - x') + (y - y') := by abel
    rw [e]; linarith [norm_add_le (x - x') (y - y')]
  have hD_ind_P : ∀ s (hs : s ∈ P), ∀ c : ℂ,
      (memLp_indicator_const 2 (hPm s hs).nullMeasurableSet c (Or.inr (measure_ne_top ν s))).toLp _ ∈ closure D := by
    intro s hs c
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨q, hqc, hdq⟩ := Metric.mem_closure_iff.mp (hcoeff_dense c) ε hε
    refine ⟨(memLp_indicator_const 2 (hPm s hs).nullMeasurableSet q (Or.inr (measure_ne_top ν s))).toLp _,
      hD_sub ⟨q, s, hs, hqc, rfl⟩, ?_⟩
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    have hle : eLpNorm (s.indicator (fun _ => c) - s.indicator (fun _ => q)) 2 ν ≤ ENNReal.ofReal (dist c q) := by
      have e : s.indicator (fun _ => c) - s.indicator (fun _ => q) = s.indicator (fun _ => c - q) := by
        funext y; by_cases hy : y ∈ s <;> simp [hy]
      rw [e]
      refine (eLpNorm_indicator_le _ (hPm s hs).nullMeasurableSet).trans ?_
      calc eLpNorm (fun _ : Y => c - q) 2 ν ≤ eLpNorm (fun _ : Y => c - q) ⊤ ν :=
            eLpNorm_le_eLpNorm_of_exponent_le le_top
        _ ≤ ENNReal.ofReal ‖c - q‖ := by
            rw [eLpNorm_exponent_top aestronglyMeasurable_const]
            exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ => le_rfl)
        _ = ENNReal.ofReal (dist c q) := by rw [dist_eq_norm]
    exact (ENNReal.toReal_le_of_le_ofReal dist_nonneg hle).trans_lt hdq
  have hD_ind_all : ∀ (s : Set Y) (hs : MeasurableSet s) (c : ℂ),
      (memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top ν s))).toLp _ ∈ closure D := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hPgen hPpi ?_ ?_ ?_ ?_ s hs
    · intro c
      have h0 : (memLp_indicator_const 2 MeasurableSet.empty.nullMeasurableSet c
          (Or.inr (measure_ne_top ν ∅))).toLp _ = (0 : Lp ℂ 2 ν) := by
        ext1
        filter_upwards [(memLp_indicator_const 2 MeasurableSet.empty.nullMeasurableSet c
          (Or.inr (measure_ne_top ν ∅))).coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with y h1 h2
        rw [h1, h2]; simp
      rw [h0]; exact subset_closure hD_zero
    · intro s hs c; exact hD_ind_P s hs c
    · intro t ht iht c
      have h1_mem := memLp_indicator_const 2 ht.compl.nullMeasurableSet c (Or.inr (measure_ne_top ν tᶜ))
      have h2_mem := memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet c (Or.inr (measure_ne_top ν Set.univ))
      have h3_mem := memLp_indicator_const 2 ht.nullMeasurableSet (-c) (Or.inr (measure_ne_top ν t))
      have heq : h1_mem.toLp _ = h2_mem.toLp _ + h3_mem.toLp _ := by
        ext1
        filter_upwards [h1_mem.coeFn_toLp, Lp.coeFn_add (h2_mem.toLp _) (h3_mem.toLp _),
          h2_mem.coeFn_toLp, h3_mem.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hy : y ∈ t <;> simp [hy]
      rw [heq]; exact hD_cl_add (hD_ind_P Set.univ (Set.mem_insert _ _) c) (iht (-c))
    · intro f hd hfm ihf c
      have hfin : ∀ n : ℕ, (memLp_indicator_const 2
          (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
          (Or.inr (measure_ne_top ν _))).toLp _ ∈ closure D := by
        intro n; induction n with
        | zero =>
          have h0m := memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < 0) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have h0 : h0m.toLp _ = (0 : Lp ℂ 2 ν) := by
            ext1; filter_upwards [h0m.coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with y h1 h2
            rw [h1, h2]; simp
          rw [h0]; exact subset_closure hD_zero
        | succ n ih =>
          have hdj : Disjoint (⋃ k < n, f k) (f n) :=
            Set.disjoint_iUnion₂_left.2 fun k hk => hd (Nat.ne_of_lt hk)
          have hm1 := memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n + 1) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have hm2 := memLp_indicator_const 2
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k < n) => hfm k).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have hm3 := memLp_indicator_const 2 (hfm n).nullMeasurableSet c
            (Or.inr (measure_ne_top ν _))
          have heq : hm1.toLp _ = hm2.toLp _ + hm3.toLp _ := by
            ext1
            filter_upwards [hm1.coeFn_toLp, Lp.coeFn_add (hm2.toLp _) (hm3.toLp _),
              hm2.coeFn_toLp, hm3.coeFn_toLp] with y h1 h2 h3 h4
            rw [h1, h2, Pi.add_apply, h3, h4]
            have hbi := congrFun (Set.indicator_union_of_disjoint hdj (fun _ => c)) y
            rw [← Set.biUnion_lt_succ] at hbi; exact hbi
          rw [heq]; exact hD_cl_add ih (ihf n c)
      rw [← closure_closure (s := D), Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hηs⟩ := exists_eLpNorm_indicator_le (μ := ν) (p := 2) ENNReal.ofNat_ne_top c
        (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
      have hRm : ∀ n : ℕ, MeasurableSet ((⋃ i, f i) \ ⋃ k < n, f k) := fun n =>
        (MeasurableSet.iUnion hfm).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hfm k)
      have hanti : Antitone fun n : ℕ => (⋃ i, f i) \ ⋃ k < n, f k := fun m n hmn =>
        Set.sdiff_subset_sdiff_right (Set.iUnion₂_subset fun k hk =>
          Set.subset_iUnion₂ (s := fun k (_ : k < n) => f k) k (lt_of_lt_of_le hk hmn))
      have hinter : ⋂ n : ℕ, ((⋃ i, f i) \ ⋃ k < n, f k) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => by
          have h1 := Set.mem_iInter.1 hy
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 0).1
          exact (h1 (i + 1)).2 (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i, hi⟩)
      have hlim : Tendsto (fun n : ℕ => ν ((⋃ i, f i) \ ⋃ k < n, f k)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hRm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top ν _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hη))).exists
      refine ⟨_, hfin n, ?_⟩
      rw [Lp.dist_edist, Lp.edist_toLp_toLp]
      have hsub : ((⋃ i, f i).indicator fun _ => c) - ((⋃ k < n, f k).indicator fun _ => c) =
          ((⋃ i, f i) \ ⋃ k < n, f k).indicator fun _ => c := by
        funext y
        by_cases h2 : y ∈ ⋃ k < n, f k
        · have h3 : y ∈ ⋃ i, f i := by
            obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.1 h2; exact Set.mem_iUnion.2 ⟨k, hk⟩
          simp [h2, h3]
        · by_cases h3 : y ∈ ⋃ i, f i
          · have h4 : y ∈ (⋃ i, f i) \ ⋃ k < n, f k := ⟨h3, h2⟩
            simp [h2, h3, h4]
          · simp [h2, h3, show y ∉ (⋃ i, f i) \ ⋃ k < n, f k from fun h => h3 h.1]
      rw [hsub]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hηs _ hn.le (hRm n).nullMeasurableSet)).trans_lt
        (half_lt_self hε)
  refine ⟨⟨D, hDc, fun x => ?_⟩⟩
  rw [← closure_closure (s := D), Metric.mem_closure_iff]
  intro ε hε
  have key := @MemLp.induction_dense Y ℂ _ _ 2 ν ENNReal.ofNat_ne_top
    (fun g => ∃ hg : MemLp g 2 ν, hg.toLp g ∈ closure D)
    (by
      intro c s hs _ δ _
      refine ⟨s.indicator fun _ => c, by simp,
        memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr (measure_ne_top ν s)), hD_ind_all s hs c⟩)
    (fun u v ⟨hu, huD⟩ ⟨hv, hvD⟩ => ⟨hu.add hv, by
      have heq : (hu.add hv).toLp (u + v) = hu.toLp u + hv.toLp v := by
        ext1
        filter_upwards [(hu.add hv).coeFn_toLp, Lp.coeFn_add (hu.toLp u) (hv.toLp v),
          hu.coeFn_toLp, hv.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      rw [heq]; exact hD_cl_add huD hvD⟩)
    (x : Y → ℂ) (Lp.memLp x) (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨g, hge, hg, hgD⟩ := key
  refine ⟨hg.toLp g, hgD, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hle : eLpNorm (⇑(x - hg.toLp g)) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_congr_ae ?_).trans_le hge
    filter_upwards [Lp.coeFn_sub x (hg.toLp g), hg.coeFn_toLp] with y h1 h2
    simp only [h1, Pi.sub_apply, h2]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle).trans_lt (half_lt_self hε)

lemma c5a_cg_subsigma {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y) :
    ∃ A₀ : SubSigma Y, A₀.ms ≤ A.ms ∧ c5aIsCG A₀ ∧
      (∀ f : Y → ℂ, AEStronglyMeasurable[A.ms] f ν → MemLp f 2 ν →
        AEStronglyMeasurable[A₀.ms] f ν) ∧
      (∀ (S : Y ≃ᵐ Y), A.ms = MeasurableSpace.invariants (S : Y → Y) → IsInvFactor S A₀) := by
  haveI : TopologicalSpace.SeparableSpace (Lp ℂ 2 ν) := c5a_lp2_separable ν
  let Sub : Set (Lp ℂ 2 ν) := {x | AEStronglyMeasurable[A.ms] (x : Y → ℂ) ν}
  haveI : Nonempty Sub := ⟨⟨0, aestronglyMeasurable_const.congr (Lp.coeFn_zero ℂ 2 ν).symm⟩⟩
  haveI : TopologicalSpace.SeparableSpace Sub := inferInstance
  let seq : ℕ → Sub := TopologicalSpace.denseSeq Sub
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq Sub
  let fn : ℕ → Y → ℂ := fun n => (seq n).2.mk (seq n).1
  have hfn_sm : ∀ n, StronglyMeasurable[A.ms] (fn n) := fun n => (seq n).2.stronglyMeasurable_mk
  have hfn_ae : ∀ n, ((seq n).1 : Y → ℂ) =ᵐ[ν] fn n := fun n => (seq n).2.ae_eq_mk
  let A₀ : SubSigma Y :=
    SubSigma.iSup fun n : ℕ => ⟨MeasurableSpace.comap (fn n) inferInstance,
      ((hfn_sm n).measurable.mono A.le le_rfl).comap_le⟩
  refine ⟨A₀, iSup_le fun n => (hfn_sm n).measurable.comap_le,
    c5aIsCG_iSup fun n => c5aIsCG_comap_complex (fn n) ((hfn_sm n).measurable.mono A.le le_rfl),
    ?_, ?_⟩
  · intro f hfA hf2
    let x : Sub := ⟨hf2.toLp f, hfA.congr hf2.coeFn_toLp.symm⟩
    have hx_mem : x ∈ closure (Set.range seq) := hdense x
    have hex : ∀ m : ℕ, ∃ k : ℕ, dist (seq k) x < ((4 : ℝ) ^ (m + 1))⁻¹ := fun m => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hx_mem (((4 : ℝ) ^ (m + 1))⁻¹) (by positivity)
      exact ⟨k, by rwa [dist_comm]⟩
    choose k hk using hex
    have hL2 : ∀ m : ℕ, ∫ y, ‖fn (k m) y - f y‖ ^ 2 ∂ν ≤ (((4 : ℝ) ^ (m + 1))⁻¹) ^ 2 := by
      intro m
      have hd : dist (seq (k m)).1 x.1 < ((4 : ℝ) ^ (m + 1))⁻¹ := hk m
      rw [dist_eq_norm, Lp.norm_def] at hd
      have heq : eLpNorm (fn (k m) - f) 2 ν = eLpNorm (⇑((seq (k m)).1 - x.1)) 2 ν := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (seq (k m)).1 x.1, hfn_ae (k m), hf2.coeFn_toLp] with y h1 h2 h3
        simp only [h1, Pi.sub_apply, x, h2, h3]
      have hasm : AEStronglyMeasurable (fn (k m) - f) ν :=
        ((hfn_sm (k m)).mono A.le).aestronglyMeasurable.sub hf2.aestronglyMeasurable
      change ∫ y, ‖(fn (k m) - f) y‖ ^ 2 ∂ν ≤ _
      rw [← c5a_toReal_eLpNorm_two_sq hasm, heq]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hd.le 2
    have hsum_ne_top : (∑' m : ℕ, ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < ‖fn (k m) y - f y‖}) ≠ ⊤ := by
      have hle_m : ∀ m : ℕ,
          ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < ‖fn (k m) y - f y‖} ≤
            ENNReal.ofReal (((4 : ℝ) ^ (m + 1))⁻¹) := by
        intro m
        have hint : Integrable (fun y => ‖fn (k m) y - f y‖ ^ 2) ν := by
          have hmem : MemLp (fn (k m) - f) 2 ν :=
            ((Lp.memLp (seq (k m)).1).ae_eq (hfn_ae (k m))).sub hf2
          exact hmem.norm.integrable_sq
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          hint ((((2 : ℝ) ^ (m + 1))⁻¹) ^ 2)
        have hsub : {y | ((2 : ℝ) ^ (m + 1))⁻¹ < ‖fn (k m) y - f y‖} ⊆
            {y | (((2 : ℝ) ^ (m + 1))⁻¹) ^ 2 ≤ ‖fn (k m) y - f y‖ ^ 2} := fun y hy => by
          have hy' : ((2 : ℝ) ^ (m + 1))⁻¹ < ‖fn (k m) y - f y‖ := hy
          exact pow_le_pow_left₀ (by positivity) hy'.le 2
        have hreal : (ν {y | (((2 : ℝ) ^ (m + 1))⁻¹) ^ 2 ≤ ‖fn (k m) y - f y‖ ^ 2}).toReal ≤
            ((4 : ℝ) ^ (m + 1))⁻¹ := by
          have h1 := hmarkov.trans (hL2 m)
          have h2 : ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ = ((4 : ℝ) ^ (m + 1))⁻¹ := by
            rw [← mul_inv, ← mul_pow]; norm_num
          have h4 : (((4 : ℝ) ^ (m + 1))⁻¹) ^ 2 = ((((2 : ℝ) ^ (m + 1))⁻¹) ^ 2) * ((4 : ℝ) ^ (m + 1))⁻¹ := by
            rw [sq, sq, h2]
          rw [h4] at h1
          exact le_of_mul_le_mul_left h1 (by positivity)
        calc ν {y | ((2 : ℝ) ^ (m + 1))⁻¹ < ‖fn (k m) y - f y‖}
            ≤ ν {y | (((2 : ℝ) ^ (m + 1))⁻¹) ^ 2 ≤ ‖fn (k m) y - f y‖ ^ 2} := measure_mono hsub
          _ = ENNReal.ofReal (ν {y | (((2 : ℝ) ^ (m + 1))⁻¹) ^ 2 ≤ ‖fn (k m) y - f y‖ ^ 2}).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
          _ ≤ ENNReal.ofReal (((4 : ℝ) ^ (m + 1))⁻¹) := ENNReal.ofReal_le_ofReal hreal
      have hgeom : (∑' m : ℕ, ENNReal.ofReal (((4 : ℝ) ^ (m + 1))⁻¹)) ≠ ⊤ := by
        have hsumm : Summable (fun m : ℕ => ((4 : ℝ) ^ (m + 1))⁻¹) := by
          refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)).congr fun m => ?_
          rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum hle_m)
    have hφ_ae : ∀ᵐ y ∂ν, Tendsto (fun m => fn (k m) y) atTop (𝓝 (f y)) := by
      filter_upwards [ae_eventually_notMem hsum_ne_top] with y hy
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h20 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (m + 1))⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
        rw [zero_mul] at h
        exact h.congr fun m => by rw [pow_succ, one_div, inv_pow, mul_inv]
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hy.and (h20.eventually (gt_mem_nhds hε)))
      refine ⟨M, fun m hm => ?_⟩
      rw [dist_eq_norm]
      have h1 : ‖fn (k m) y - f y‖ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := not_lt.mp (hM m hm).1
      exact h1.trans_lt (hM m hm).2
    have hm : ∀ m, Measurable[A₀.ms] (fn (k m)) := fun m =>
      (comap_measurable (fn (k m))).mono
        (le_iSup (fun n : ℕ => MeasurableSpace.comap (fn n) inferInstance) (k m)) le_rfl
    have hA₀_lim : ∃ g : Y → ℂ, StronglyMeasurable[A₀.ms] g ∧ f =ᵐ[ν] g := by
      letI : MeasurableSpace Y := A₀.ms
      let Sconv : Set Y := {y | ∃ L : ℂ, Tendsto (fun m => fn (k m) y) atTop (𝓝 L)}
      have hSconv_m : MeasurableSet Sconv :=
        StronglyMeasurable.measurableSet_exists_tendsto fun m => (hm m).stronglyMeasurable
      have hlim_m : Measurable (Sconv.indicator fun y => limUnder atTop fun m => fn (k m) y) := by
        refine measurable_of_tendsto_metrizable (fun m => (hm m).indicator hSconv_m)
          (tendsto_pi_nhds.mpr fun y => ?_)
        by_cases hy : y ∈ Sconv
        · obtain ⟨L, hL⟩ := hy
          have hmem : y ∈ Sconv := ⟨L, hL⟩
          have hL' : limUnder atTop (fun m => fn (k m) y) = L := hL.limUnder_eq
          rw [Set.indicator_of_mem hmem, hL']
          exact hL.congr fun m => (Set.indicator_of_mem hmem _).symm
        · rw [Set.indicator_of_notMem hy]
          exact tendsto_const_nhds.congr fun m => (Set.indicator_of_notMem hy _).symm
      refine ⟨Sconv.indicator fun y => limUnder atTop fun m => fn (k m) y, hlim_m.stronglyMeasurable, ?_⟩
      filter_upwards [hφ_ae] with y hy
      have hmem : y ∈ Sconv := ⟨f y, hy⟩
      rw [Set.indicator_of_mem hmem, hy.limUnder_eq]
    obtain ⟨g, hgm, hfg⟩ := hA₀_lim
    exact ⟨g, hgm, hfg⟩
  · intro S hAinv
    have hfn_inv : ∀ n y, fn n (S y) = fn n y := by
      intro n y
      have hset : MeasurableSet[A.ms] ((fn n) ⁻¹' {fn n y}) :=
        (hfn_sm n).measurable (measurableSet_singleton _)
      rw [hAinv] at hset
      have hmem : S y ∈ (fn n) ⁻¹' {fn n y} ↔ y ∈ (fn n) ⁻¹' {fn n y} := by
        change y ∈ S ⁻¹' ((fn n) ⁻¹' {fn n y}) ↔ y ∈ (fn n) ⁻¹' {fn n y}
        rw [hset.2]
      exact hmem.mpr rfl
    change MeasurableSpace.comap S (⨆ n : ℕ, MeasurableSpace.comap (fn n) inferInstance) =
      ⨆ n : ℕ, MeasurableSpace.comap (fn n) inferInstance
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun n => ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : fn n ∘ S = fn n := funext (hfn_inv n)
    rw [hcomp]

private lemma c5a_condExpKernel_map_S {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) :
    let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
    ∀ᵐ y ∂ν, κ (S y) = (κ y).map S := by
  intro κ
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  obtain ⟨P, hPc, hPpi, hPm, hPgen⟩ :=
    CantorSzemeredi.Proof.ErgodicDecomp.exists_countable_piSystem Y
  have hE : ∀ E ∈ P, ∀ᵐ y ∂ν, κ (S y) E = κ y (S ⁻¹' E) := by
    intro E hEP
    have hEm : MeasurableSet E := hPm E hEP
    have h1 : ∀ᵐ y ∂ν, (κ y E).toReal = (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) y := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) A.le
        ((integrable_const (1 : ℝ)).indicator hEm)] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) hEm]; simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have h1S : ∀ᵐ y ∂ν, (κ (S y) E).toReal = (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y) :=
      hS.quasiMeasurePreserving.ae_eq_comp h1
    have h2 : ∀ᵐ y ∂ν, (κ y (S ⁻¹' E)).toReal = (ν[(S ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.ms]) y := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) A.le
        ((integrable_const (1 : ℝ)).indicator (S.measurable hEm))] with y hy
      rw [hy, integral_indicator_const (1 : ℝ) (S.measurable hEm)]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    have hce_eq : (fun y => (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y)) =ᵐ[ν]
        ν[(S ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.ms] := by
      have hsm : StronglyMeasurable[A.ms] (fun y => (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y)) :=
        stronglyMeasurable_condExp.comp_measurable (c5a_inv_meas hA)
      refine ae_eq_condExp_of_forall_setIntegral_eq A.le
        ((integrable_const (1 : ℝ)).indicator (S.measurable hEm))
        (fun _ _ _ => (hS.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_
        hsm.aestronglyMeasurable
      intro F hF _
      have hFm : MeasurableSet F := A.le F hF
      have hSF : MeasurableSet[A.ms] (S.symm ⁻¹' F) := c5a_inv_meas_symm hA hF
      have hSFm : MeasurableSet (S.symm ⁻¹' F) := A.le _ hSF
      have hch : ∫ y in F, (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y) ∂ν =
          ∫ z in S.symm ⁻¹' F, (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) z ∂ν := by
        rw [← integral_indicator hFm, ← integral_indicator hSFm]
        have hcomp : F.indicator (fun y => (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y)) =
            (fun z => (S.symm ⁻¹' F).indicator (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) z) ∘ S := by
          funext y
          change F.indicator (fun y => (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y)) y =
            (S.symm ⁻¹' F).indicator (ν[E.indicator (fun _ => (1 : ℝ)) | A.ms]) (S y)
          by_cases hy : y ∈ F <;> simp [hy]
        rw [hcomp]; dsimp only [Function.comp_apply]
        exact hS.integral_comp S.measurableEmbedding _
      rw [hch, setIntegral_condExp A.le ((integrable_const (1 : ℝ)).indicator hEm) hSF,
        setIntegral_indicator hEm, setIntegral_indicator (S.measurable hEm),
        setIntegral_const, setIntegral_const]
      congr 1
      have hpre : F ∩ S ⁻¹' E = S ⁻¹' (S.symm ⁻¹' F ∩ E) := by
        ext y; simp [S.symm_apply_apply]
      simp only [Measure.real, hpre, hS.measure_preimage (hSFm.inter hEm).nullMeasurableSet]
    filter_upwards [h1S, h2, hce_eq] with y hy1 hy2 hy3
    haveI := hκ_markov.isProbabilityMeasure y
    haveI := hκ_markov.isProbabilityMeasure (S y)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by rw [hy1, hy2, hy3])
  have hall : ∀ᵐ y ∂ν, ∀ E ∈ P, κ (S y) E = κ y (S ⁻¹' E) :=
    (ae_ball_iff hPc).mpr hE
  filter_upwards [hall] with y hy
  haveI := hκ_markov.isProbabilityMeasure y
  haveI := hκ_markov.isProbabilityMeasure (S y)
  haveI : IsProbabilityMeasure ((κ y).map S) := isProb_map S.measurable
  refine ext_of_generate_finite P hPgen hPpi (fun E hEP => ?_) (by simp)
  rw [Measure.map_apply S.measurable (hPm E hEP)]
  exact hy E hEP

private lemma c5a_integral_zero_of_piSystem {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {P : Set (Set Y)}
    (hPgen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom P)
    (hPpi : IsPiSystem P) (_hPm : ∀ s ∈ P, MeasurableSet s) (huniv : Set.univ ∈ P)
    (φ : Y → ℂ) (hφ : Integrable φ μ) (h0 : ∀ s ∈ P, ∫ y in s, φ y ∂μ = 0) :
    φ =ᵐ[μ] 0 := by
  have hall : ∀ s, MeasurableSet s → ∫ y in s, φ y ∂μ = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hPgen hPpi (by simp) h0 ?_ ?_ s hs
    · intro t ht iht
      have hadd := integral_add_compl ht hφ
      rw [iht, zero_add] at hadd
      rw [hadd, ← setIntegral_univ, h0 Set.univ huniv]
    · intro f hd hfm ihf
      rw [integral_iUnion hfm hd hφ.integrableOn]
      simp [ihf]
  have h1 : (0 : Y → ℂ) =ᵐ[μ] μ[φ | inferInstance] :=
    ae_eq_condExp_of_forall_setIntegral_eq le_rfl hφ (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => by simp [hall s hs]) aestronglyMeasurable_zero
  have h2 : μ[φ | inferInstance] =ᵐ[μ] φ :=
    condExp_of_aestronglyMeasurable' le_rfl hφ.aestronglyMeasurable hφ
  exact h2.symm.trans h1.symm

lemma c5a_cfc_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (hT0 : 0 ≤ T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : E →L[ℂ] E,
      (∃ R : E →L[ℂ] E, S = T * R) ∧
      (∀ U : E →L[ℂ] E, U * T = T * U → U * S = S * U) ∧
      (∀ u : E, δ * ‖S u‖ ^ 2 ≤ (inner ℂ (S u) (T (S u))).re) ∧
      (δ < ‖T‖ → S ≠ 0) := by
  let S : E →L[ℂ] E := cfc (fun t : ℝ => max (t - δ) 0) T
  refine ⟨S, ?_⟩
  have hspec_nn : ∀ t ∈ spectrum ℝ T, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hT0 ht
  have hψ_cont : Continuous (fun t : ℝ => max (t - δ) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hφ_cont : Continuous (fun t : ℝ => max (1 - δ / max t δ) 0) :=
    (continuous_const.sub (continuous_const.div (continuous_id.max continuous_const)
      fun t => (lt_of_lt_of_le hδ (le_max_right t δ)).ne')).max continuous_const
  refine ⟨⟨cfc (fun t : ℝ => max (1 - δ / max t δ) 0) T, ?_⟩, ?_, ?_, ?_⟩
  · have hmul : T * cfc (fun t : ℝ => max (1 - δ / max t δ) 0) T =
        cfc (fun t : ℝ => t * max (1 - δ / max t δ) 0) T := by
      conv_lhs => enter [1]; rw [← cfc_id' ℝ T]
      exact (cfc_mul (R := ℝ) (a := T) (f := fun t : ℝ => t) (g := fun t : ℝ => max (1 - δ / max t δ) 0)
        continuousOn_id hφ_cont.continuousOn).symm
    rw [hmul]
    refine cfc_congr fun t ht => ?_
    have ht0 : 0 ≤ t := hspec_nn t ht
    by_cases htd : t ≤ δ
    · rw [max_eq_right htd, div_self hδ.ne', sub_self, max_self, mul_zero,
        max_eq_right (by linarith)]
    · have htd' : δ < t := lt_of_not_ge htd
      have htpos : 0 < t := hδ.trans htd'
      have hdiv : δ / t ≤ 1 := (div_le_one htpos).mpr htd'.le
      rw [max_eq_left htd'.le, max_eq_left (sub_nonneg.mpr hdiv),
        mul_sub, mul_one, mul_div_cancel₀ _ htpos.ne', max_eq_left (by linarith)]
  · intro U hUT
    have hcomp : IsCompact (spectrum ℝ T) := spectrum.isCompact T
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max 1 M
    have hsub : spectrum ℝ T ⊆ Set.Icc (-R) R := fun t ht => by
      have h1 : |t| ≤ M := by simpa [Metric.mem_closedBall, dist_eq_norm] using hM ht
      exact abs_le.mp (h1.trans (le_max_right 1 M))
    have hcfc_poly : ∀ p : Polynomial ℝ, cfc (fun t : ℝ => p.eval t) T = Polynomial.aeval T p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [Polynomial.eval_add, map_add]
        rw [cfc_add (R := ℝ) (a := T) (f := fun t => p.eval t) (g := fun t => q.eval t)
          p.continuous.continuousOn q.continuous.continuousOn, ihp, ihq]
      | monomial n a =>
        simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
        have h1 : cfc (fun t : ℝ => a * t ^ n) T = a • cfc (fun t : ℝ => t ^ n) T :=
          cfc_smul (R := ℝ) (a := T) a (fun t : ℝ => t ^ n) (continuous_pow n).continuousOn
        have h2 : cfc (fun t : ℝ => t ^ n) T = T ^ n := by
          clear h1
          induction n with
          | zero => simp only [pow_zero]; rw [cfc_const (1 : ℝ) T]; simp
          | succ n ih =>
            rw [pow_succ, ← ih]
            conv_rhs => enter [2]; rw [← cfc_id' ℝ T]
            rw [← cfc_mul (R := ℝ) (a := T) (f := fun t : ℝ => t ^ n) (g := fun t : ℝ => t)
              (continuous_pow n).continuousOn continuousOn_id]
            exact cfc_congr fun t _ => pow_succ t n
        rw [h1, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hcomm_poly : ∀ p : Polynomial ℝ, U * cfc (fun t : ℝ => p.eval t) T =
        cfc (fun t : ℝ => p.eval t) T * U := by
      intro p; rw [hcfc_poly p]
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, mul_add, add_mul, ihp, ihq]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul]
        congr 1
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hUT, ← mul_assoc]
    let K_int := Set.Icc (-R) R
    haveI : CompactSpace K_int := isCompact_iff_compactSpace.mp isCompact_Icc
    let polyAlg : Subalgebra ℝ C(K_int, ℝ) :=
      (Polynomial.aeval (⟨Subtype.val, continuous_subtype_val⟩ : C(K_int, ℝ))).range
    have hpoly_sep : polyAlg.SeparatesPoints := by
      intro x y hxy
      refine ⟨_, ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(K_int, ℝ)),
        ⟨Polynomial.X, by simp⟩, rfl⟩, Subtype.coe_ne_coe.mpr hxy⟩
    have hpoly_dense : polyAlg.topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hpoly_sep
    have hnorm0 : ∀ ε : ℝ, 0 < ε → ‖U * S - S * U‖ ≤ ε := by
      intro ε hε
      let η : ℝ := ε / (2 * ‖U‖ + 1)
      have hη : 0 < η := div_pos hε (by positivity)
      let ψK : C(K_int, ℝ) := ⟨fun x => max (x.1 - δ) 0, hψ_cont.comp continuous_subtype_val⟩
      have hmem : ψK ∈ closure (polyAlg : Set C(K_int, ℝ)) := by
        change ψK ∈ polyAlg.topologicalClosure; rw [hpoly_dense]; trivial
      obtain ⟨_, ⟨p, rfl⟩, hp_dist⟩ := Metric.mem_closure_iff.mp hmem η hη
      have hp : ∀ t ∈ Set.Icc (-R) R, |max (t - δ) 0 - p.eval t| ≤ η := by
        intro t ht
        have h1 := (ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : K_int)).trans hp_dist.le
        rw [dist_eq_norm, Real.norm_eq_abs] at h1
        have hev : ((Polynomial.aeval (⟨Subtype.val, continuous_subtype_val⟩ : C(K_int, ℝ))) p) ⟨t, ht⟩ =
            p.eval t := by
          induction p using Polynomial.induction_on' with
          | add a b iha ihb => simp [iha, ihb]
          | monomial n a => simp
        change |max (t - δ) 0 - ((Polynomial.aeval (⟨Subtype.val, continuous_subtype_val⟩ : C(K_int, ℝ))) p) ⟨t, ht⟩| ≤ η at h1
        rwa [hev] at h1
      have hdiff : ‖S - cfc (fun t : ℝ => p.eval t) T‖ ≤ η := by
        have heq : S - cfc (fun t : ℝ => p.eval t) T =
            cfc (fun t : ℝ => max (t - δ) 0 - p.eval t) T :=
          (cfc_sub (R := ℝ) (a := T) (f := fun t : ℝ => max (t - δ) 0)
            (g := fun t : ℝ => p.eval t) hψ_cont.continuousOn p.continuous.continuousOn).symm
        rw [heq]
        exact norm_cfc_le hη.le fun t ht => by simpa [Real.norm_eq_abs] using hp t (hsub ht)
      have heq2 : U * S - S * U =
          U * (S - cfc (fun t : ℝ => p.eval t) T) - (S - cfc (fun t : ℝ => p.eval t) T) * U := by
        rw [mul_sub, sub_mul, hcomm_poly p]; abel
      rw [heq2]
      calc ‖U * (S - cfc (fun t : ℝ => p.eval t) T) - (S - cfc (fun t : ℝ => p.eval t) T) * U‖
          ≤ ‖U * (S - cfc (fun t : ℝ => p.eval t) T)‖ +
            ‖(S - cfc (fun t : ℝ => p.eval t) T) * U‖ := norm_sub_le _ _
        _ ≤ ‖U‖ * ‖S - cfc (fun t : ℝ => p.eval t) T‖ +
            ‖S - cfc (fun t : ℝ => p.eval t) T‖ * ‖U‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖U‖ * η + η * ‖U‖ := by gcongr
        _ ≤ (2 * ‖U‖ + 1) * η := by nlinarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => by
      simpa using hnorm0 ε hε))
  · intro u
    let q : ℝ → ℝ := fun t => Real.sqrt ((t - δ) * (max (t - δ) 0) ^ 2)
    have hq_cont : Continuous q :=
      Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).mul (hψ_cont.pow 2))
    let Q : E →L[ℂ] E := cfc q T
    have hQ_sa : IsSelfAdjoint Q := cfc_predicate q T
    have hQ_sq : (T - (δ : ℂ) • (1 : E →L[ℂ] E)) * (S * S) = Q * Q := by
      have h1 : T - (δ : ℂ) • (1 : E →L[ℂ] E) = cfc (fun t : ℝ => t - δ) T := by
        rw [cfc_sub (R := ℝ) (a := T) (f := fun t : ℝ => t) (g := fun _ : ℝ => δ)
          continuousOn_id continuousOn_const, cfc_id' ℝ T, cfc_const δ T]
        simp [Algebra.algebraMap_eq_smul_one]
      have h2 : S * S = cfc (fun t : ℝ => max (t - δ) 0 * max (t - δ) 0) T :=
        (cfc_mul (R := ℝ) (a := T) (f := fun t : ℝ => max (t - δ) 0)
          (g := fun t : ℝ => max (t - δ) 0) hψ_cont.continuousOn hψ_cont.continuousOn).symm
      have h3 : cfc (fun t : ℝ => t - δ) T * cfc (fun t : ℝ => max (t - δ) 0 * max (t - δ) 0) T =
          cfc (fun t : ℝ => (t - δ) * (max (t - δ) 0 * max (t - δ) 0)) T :=
        (cfc_mul (R := ℝ) (a := T) (f := fun t : ℝ => t - δ)
          (g := fun t : ℝ => max (t - δ) 0 * max (t - δ) 0)
          (continuous_id.sub continuous_const).continuousOn
          (hψ_cont.mul hψ_cont).continuousOn).symm
      have h4 : Q * Q = cfc (fun t : ℝ => q t * q t) T :=
        (cfc_mul (R := ℝ) (a := T) (f := q) (g := q) hq_cont.continuousOn hq_cont.continuousOn).symm
      rw [h1, h2, h3, h4]
      refine cfc_congr fun t _ => ?_
      dsimp only [q]
      have hnn : 0 ≤ (t - δ) * (max (t - δ) 0) ^ 2 := by
        by_cases htd : t ≤ δ
        · rw [max_eq_right (by linarith)]; simp
        · exact mul_nonneg (by linarith [lt_of_not_ge htd]) (sq_nonneg _)
      rw [← sq, ← sq, Real.sq_sqrt hnn]
    have hS_sa : IsSelfAdjoint S := cfc_predicate _ T
    have hinner_eq : (inner ℂ (S u) (T (S u))).re - δ * ‖S u‖ ^ 2 = ‖Q u‖ ^ 2 := by
      have hLHS : inner ℂ (S u) (T (S u)) - (δ : ℂ) * inner ℂ (S u) (S u) =
          inner ℂ u (((T - (δ : ℂ) • (1 : E →L[ℂ] E)) * (S * S)) u) := by
        have hSadj : S.adjoint = S := hS_sa
        calc inner ℂ (S u) (T (S u)) - (δ : ℂ) * inner ℂ (S u) (S u)
            = inner ℂ (S u) ((T - (δ : ℂ) • (1 : E →L[ℂ] E)) (S u)) := by simp
          _ = inner ℂ u (S.adjoint ((T - (δ : ℂ) • (1 : E →L[ℂ] E)) (S u))) := by
              rw [ContinuousLinearMap.adjoint_inner_right]
          _ = inner ℂ u ((S * (T - (δ : ℂ) • (1 : E →L[ℂ] E)) * S) u) := by
              rw [hSadj]; rfl
          _ = inner ℂ u (((T - (δ : ℂ) • (1 : E →L[ℂ] E)) * (S * S)) u) := by
              have hcomm : S * (T - (δ : ℂ) • (1 : E →L[ℂ] E)) =
                  (T - (δ : ℂ) • (1 : E →L[ℂ] E)) * S := by
                have hST : T * S = S * T := by
                  conv_lhs => enter [1]; rw [← cfc_id' ℝ T]
                  conv_rhs => enter [2]; rw [← cfc_id' ℝ T]
                  rw [← cfc_mul (R := ℝ) (a := T) (f := fun t => t) (g := fun t => max (t - δ) 0)
                      continuousOn_id hψ_cont.continuousOn,
                    ← cfc_mul (R := ℝ) (a := T) (f := fun t => max (t - δ) 0) (g := fun t => t)
                      hψ_cont.continuousOn continuousOn_id]
                  exact cfc_congr fun t _ => mul_comm t _
                rw [mul_sub, sub_mul, hST]; simp
              rw [hcomm, mul_assoc]
      have hRHS : inner ℂ u ((Q * Q) u) = ((‖Q u‖ ^ 2 : ℝ) : ℂ) := by
        have hQadj : Q.adjoint = Q := hQ_sa
        calc inner ℂ u (Q (Q u)) = inner ℂ (Q.adjoint u) (Q u) := by
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ = inner ℂ (Q u) (Q u) := by rw [hQadj]
          _ = ((‖Q u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have hSnorm : inner ℂ (S u) (S u) = ((‖S u‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have heq : inner ℂ (S u) (T (S u)) - (δ : ℂ) * ((‖S u‖ ^ 2 : ℝ) : ℂ) =
          ((‖Q u‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hSnorm, hLHS, hQ_sq, hRHS]
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      exact hre
    linarith [sq_nonneg ‖Q u‖]
  · intro hδT hS0
    have hdiff : T - S = cfc (fun t : ℝ => t - max (t - δ) 0) T := by
      rw [cfc_sub (R := ℝ) (a := T) (f := fun t : ℝ => t) (g := fun t : ℝ => max (t - δ) 0)
        continuousOn_id hψ_cont.continuousOn, cfc_id' ℝ T]
    have hnorm : ‖T - S‖ ≤ δ := by
      rw [hdiff]
      refine norm_cfc_le hδ.le fun t ht => ?_
      have ht0 : 0 ≤ t := hspec_nn t ht
      rw [Real.norm_eq_abs]
      by_cases htd : t ≤ δ
      · rw [max_eq_right (by linarith), sub_zero, abs_of_nonneg ht0]; exact htd
      · have htd' : δ < t := lt_of_not_ge htd
        rw [max_eq_left (by linarith), sub_sub_cancel, abs_of_pos hδ]
    rw [hS0, sub_zero] at hnorm
    linarith

/-! ### Countably generated distal towers and fiberwise Hilbert--Schmidt operator `K_op` -/

inductive c5aCGDistalOver {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (S : Y ≃ᵐ Y) (A₀ : SubSigma Y) : SubSigma Y → Prop
  | base : IsInvFactor S A₀ → c5aIsCG A₀ → c5aCGDistalOver ν S A₀ A₀
  | compact {A B : SubSigma Y} :
      c5aCGDistalOver ν S A₀ A → IsCompactExtension ν S A B → c5aIsCG B →
        c5aCGDistalOver ν S A₀ B
  | limit {F : ℕ → SubSigma Y} :
      (∀ n, (F n).ms ≤ (F (n + 1)).ms) → (∀ n, c5aCGDistalOver ν S A₀ (F n)) →
        c5aCGDistalOver ν S A₀ (SubSigma.iSup F)

lemma c5aCGDistalOver_props {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ B : SubSigma Y} (h : c5aCGDistalOver ν S A₀ B) :
    IsInvFactor S B ∧ c5aIsCG B ∧ A₀.ms ≤ B.ms := by
  induction h with
  | base hinv hcg => exact ⟨hinv, hcg, le_rfl⟩
  | compact _ hcomp hcg ih => exact ⟨hcomp.2.1, hcg, ih.2.2.trans hcomp.2.2.1⟩
  | limit _ _ ih =>
    refine ⟨?_, c5aIsCG_iSup fun n => (ih n).2.1, le_iSup_of_le 0 (ih 0).2.2⟩
    change MeasurableSpace.comap S (⨆ n, _) = ⨆ n, _
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun n => (ih n).1

lemma c5a_relIndepSquare_mp_inv {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A) :
    MeasurePreserving (S.prodCongr S)
      (relIndepSquare ν A.ms A.le) (relIndepSquare ν A.ms A.le) := by
  let μsq := relIndepSquare ν A.ms A.le
  haveI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure ν A.ms A.le
  refine ⟨(S.prodCongr S).measurable, ?_⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (S.prodCongr S).measurable (hs.prod ht)]
  have hpre : (S.prodCongr S) ⁻¹' (s ×ˢ t) = (S ⁻¹' s) ×ˢ (S ⁻¹' t) := rfl
  rw [hpre]
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  have hrect : ∀ (E₁ E₂ : Set Y), MeasurableSet E₁ → MeasurableSet E₂ →
      μsq (E₁ ×ˢ E₂) = ∫⁻ y, κ y E₁ * κ y E₂ ∂ν := by
    intro E₁ E₂ hE₁ hE₂
    change ((κ ×ₖ κ) ∘ₘ (ν.trim A.le)) (E₁ ×ˢ E₂) = _
    rw [@Measure.bind_apply Y (Y × Y) A.ms (mY.prod mY) _ _ _ (hE₁.prod hE₂) (Kernel.aemeasurable _)]
    have hfun : (fun y => (κ ×ₖ κ) y (E₁ ×ˢ E₂)) = fun y => κ y E₁ * κ y E₂ := by
      funext y; haveI := hκ_markov.isProbabilityMeasure y
      rw [Kernel.prod_apply, Measure.prod_prod]
    rw [hfun]
    have hm : Measurable[A.ms] (fun y => κ y E₁ * κ y E₂) :=
      (Kernel.measurable_coe κ hE₁).mul (Kernel.measurable_coe κ hE₂)
    exact lintegral_trim A.le hm
  rw [hrect (S ⁻¹' s) (S ⁻¹' t) (S.measurable hs) (S.measurable ht), hrect s t hs ht]
  have hmapS := c5a_condExpKernel_map_S ν S hS A hA
  have h1 : ∫⁻ y, κ y (S ⁻¹' s) * κ y (S ⁻¹' t) ∂ν = ∫⁻ y, κ (S y) s * κ (S y) t ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hmapS] with y hy
    rw [hy, Measure.map_apply S.measurable hs, Measure.map_apply S.measurable ht]
  rw [h1]
  have hm_prod : Measurable (fun y => κ y s * κ y t) :=
    ((Kernel.measurable_coe κ hs).mono A.le le_rfl).mul ((Kernel.measurable_coe κ ht).mono A.le le_rfl)
  exact hS.lintegral_comp hm_prod

lemma c5a_condExpKernel_fiber_const {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    (c : Y → ℂ) (hc : Measurable[A.ms] c) :
    let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
    ∀ᵐ y ∂ν, ∀ᵐ y' ∂(κ' y), c y' = c y := by
  intro κ'
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  have hE : ∀ (q : ℚ × ℚ) (r : ℚ), ∀ᵐ y ∂ν, ∀ᵐ y' ∂(κ' y),
      (c y' ∈ Metric.ball (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) (r : ℝ) ↔
       c y ∈ Metric.ball (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) (r : ℝ)) := by
    intro q r
    let B : Set ℂ := Metric.ball (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) (r : ℝ)
    let E : Set Y := c ⁻¹' B
    have hE_A : MeasurableSet[A.ms] E := hc measurableSet_ball
    have hEm : MeasurableSet E := A.le E hE_A
    have hκE : ∀ᵐ y ∂ν, (κ y E).toReal = E.indicator (fun _ => (1 : ℝ)) y := by
      have h1 := condExp_ae_eq_integral_condExpKernel (μ := ν) A.le
        ((integrable_const (1 : ℝ)).indicator hEm)
      have h2 : ν[E.indicator (fun _ => (1 : ℝ)) | A.ms] = E.indicator (fun _ => (1 : ℝ)) :=
        condExp_of_stronglyMeasurable A.le (stronglyMeasurable_const.indicator hE_A)
          ((integrable_const (1 : ℝ)).indicator hEm)
      filter_upwards [h1] with y hy
      rw [← h2, hy, integral_indicator_const (1 : ℝ) hEm]
      simp only [Measure.real, smul_eq_mul, mul_one]; rfl
    filter_upwards [hκE] with y hy
    haveI := hκ_markov.isProbabilityMeasure y
    change ∀ᵐ y' ∂(κ y), (y' ∈ E ↔ y ∈ E)
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE] at hy
      have h1 : κ y E = 1 :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (by simpa using hy)
      have hcompl0 : κ y Eᶜ = 0 := by
        rw [measure_compl hEm (measure_ne_top _ _), h1, measure_univ, tsub_self]
      have hae : ∀ᵐ y' ∂(κ y), y' ∈ E := by rw [ae_iff]; exact hcompl0
      filter_upwards [hae] with y' hy'; exact ⟨fun _ => hyE, fun _ => hy'⟩
    · rw [Set.indicator_of_notMem hyE] at hy
      have h0 : κ y E = 0 :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using hy)
      have hae : ∀ᵐ y' ∂(κ y), y' ∉ E := by rw [ae_iff]; simpa using h0
      filter_upwards [hae] with y' hy'; exact ⟨fun h => absurd h hy', fun h => absurd h hyE⟩
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun r => hE q r] with y hy
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun r => hy q r] with y' hy'
  by_contra hne
  have hd : 0 < dist (c y) (c y') := dist_pos.mpr (Ne.symm hne)
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show (c y).re - dist (c y) (c y') / 8 < (c y).re by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show (c y).im - dist (c y) (c y') / 8 < (c y).im by linarith)
  obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show dist (c y) (c y') / 3 < dist (c y) (c y') / 2 by linarith)
  let qz : ℂ := ((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I
  have hcy_q : dist (c y) qz < dist (c y) (c y') / 3 := by
    rw [dist_eq_norm]
    have hre : |(c y - qz).re| < dist (c y) (c y') / 8 := by
      have e : (c y - qz).re = (c y).re - (q₁ : ℝ) := by simp [qz]
      rw [e, abs_of_pos (by linarith)]; linarith
    have him : |(c y - qz).im| < dist (c y) (c y') / 8 := by
      have e : (c y - qz).im = (c y).im - (q₂ : ℝ) := by simp [qz]
      rw [e, abs_of_pos (by linarith)]; linarith
    have hle := Complex.norm_le_abs_re_add_abs_im (c y - qz)
    linarith
  have hmem_y : c y ∈ Metric.ball qz (r : ℝ) := by
    rw [Metric.mem_ball]; exact hcy_q.trans hra
  have hmem_y' : c y' ∈ Metric.ball qz (r : ℝ) := (hy' (q₁, q₂) r).mpr hmem_y
  rw [Metric.mem_ball] at hmem_y'
  have htri := dist_triangle (c y) qz (c y')
  rw [dist_comm qz (c y')] at htri
  linarith

private lemma c5a_integral_κ' {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : Y → E) (hφ : Integrable φ ν) :
    let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
    ∫ y, (∫ y', φ y' ∂(κ' y)) ∂ν = ∫ y, φ y ∂ν := by
  intro κ'
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hce := condExp_ae_eq_integral_condExpKernel (μ := ν) A.le hφ
  have h1 : ∫ y, (∫ y', φ y' ∂(κ' y)) ∂ν = ∫ y, (ν[φ | A.ms]) y ∂ν :=
    integral_congr_ae (hce.symm.mono fun y hy => hy)
  rw [h1, integral_condExp A.le]

/-! ### Bounded kernel and Koopman / multiplication operators on `L²(ν)` -/

noncomputable def c5aKoopman {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).comp_measurePreserving hS).toLp ((f : Y → ℂ) ∘ S)
      map_add' := fun f g => by
        ext1
        filter_upwards [((Lp.memLp (f + g)).comp_measurePreserving hS).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).comp_measurePreserving hS).toLp _)
            (((Lp.memLp g).comp_measurePreserving hS).toLp _),
          ((Lp.memLp f).comp_measurePreserving hS).coeFn_toLp,
          ((Lp.memLp g).comp_measurePreserving hS).coeFn_toLp,
          hS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
      map_smul' := fun c f => by
        ext1
        filter_upwards [((Lp.memLp (c • f)).comp_measurePreserving hS).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).comp_measurePreserving hS).toLp ((f : Y → ℂ) ∘ S)),
          ((Lp.memLp f).comp_measurePreserving hS).coeFn_toLp,
          hS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with y h1 h2 h3 h4
        change (((Lp.memLp (c • f)).comp_measurePreserving hS).toLp ((⇑(c • f)) ∘ S)) y =
          (c • ((Lp.memLp f).comp_measurePreserving hS).toLp ((f : Y → ℂ) ∘ S)) y
        rw [h1, h2, Pi.smul_apply, h3]; exact h4 }
    1 (fun f => by
      change ‖((Lp.memLp f).comp_measurePreserving hS).toLp ((f : Y → ℂ) ∘ S)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm (⇑(((Lp.memLp f).comp_measurePreserving hS).toLp ((f : Y → ℂ) ∘ S))) 2 ν =
          eLpNorm ((f : Y → ℂ) ∘ S) 2 ν :=
        eLpNorm_congr_ae ((Lp.memLp f).comp_measurePreserving hS).coeFn_toLp
      rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hS])

lemma c5aKoopman_coeFn {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (f : Lp ℂ 2 ν) : (c5aKoopman ν S hS f : Y → ℂ) =ᵐ[ν] fun y => (f : Y → ℂ) (S y) :=
  ((Lp.memLp f).comp_measurePreserving hS).coeFn_toLp

lemma c5aKoopman_adjoint {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    (c5aKoopman ν S hS).adjoint = c5aKoopman ν S.symm (hS.symm S) := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  have h1 : ∫ y, inner ℂ ((c5aKoopman ν S hS f : Y → ℂ) y) ((g : Y → ℂ) y) ∂ν =
      ∫ y, inner ℂ ((f : Y → ℂ) (S y)) ((g : Y → ℂ) y) ∂ν :=
    integral_congr_ae ((c5aKoopman_coeFn ν S hS f).mono fun y hy => by dsimp only; rw [hy])
  have h2 : ∫ y, inner ℂ ((f : Y → ℂ) y) ((c5aKoopman ν S.symm (hS.symm S) g : Y → ℂ) y) ∂ν =
      ∫ y, inner ℂ ((f : Y → ℂ) y) ((g : Y → ℂ) (S.symm y)) ∂ν :=
    integral_congr_ae ((c5aKoopman_coeFn ν S.symm (hS.symm S) g).mono fun y hy => by dsimp only; rw [hy])
  rw [h1, h2]
  have hch : (fun y => inner ℂ ((f : Y → ℂ) (S y)) ((g : Y → ℂ) y)) =
      fun y => (fun z => inner ℂ ((f : Y → ℂ) z) ((g : Y → ℂ) (S.symm z))) (S y) := by
    funext y; simp [S.symm_apply_apply]
  rw [hch]
  exact hS.integral_comp S.measurableEmbedding (fun z => inner ℂ ((f : Y → ℂ) z) ((g : Y → ℂ) (S.symm z)))

noncomputable def c5aMulOp {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (c : Y → ℂ) (hc : Measurable c)
    (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  have hc_top : MemLp c ⊤ ν := memLp_top_of_bound hc.aestronglyMeasurable M (Eventually.of_forall hcb)
  have hmul : ∀ f : Lp ℂ 2 ν, MemLp (fun y => c y * (f : Y → ℂ) y) 2 ν := fun f =>
    hc_top.fun_mul (Lp.memLp f)
  LinearMap.mkContinuous
    { toFun := fun f => (hmul f).toLp (fun y => c y * (f : Y → ℂ) y)
      map_add' := fun f g => by
        ext1
        filter_upwards [(hmul (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmul f).toLp (fun y => c y * (f : Y → ℂ) y))
            ((hmul g).toLp (fun y => c y * (g : Y → ℂ) y)),
          (hmul f).coeFn_toLp, (hmul g).coeFn_toLp,
          Lp.coeFn_add f g] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        ext1
        filter_upwards [(hmul (a • f)).coeFn_toLp,
          Lp.coeFn_smul a ((hmul f).toLp (fun y => c y * (f : Y → ℂ) y)),
          (hmul f).coeFn_toLp, Lp.coeFn_smul a f] with y h1 h2 h3 h4
        change ((hmul (a • f)).toLp (fun y => c y * (⇑(a • f)) y)) y =
          (a • (hmul f).toLp (fun y => c y * (f : Y → ℂ) y)) y
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    M (fun f => by
      change ‖(hmul f).toLp (fun y => c y * (f : Y → ℂ) y)‖ ≤ M * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm (⇑((hmul f).toLp (fun y => c y * (f : Y → ℂ) y))) 2 ν =
          eLpNorm (fun y => c y * (f : Y → ℂ) y) 2 ν :=
        eLpNorm_congr_ae (hmul f).coeFn_toLp
      rw [h1]
      have hle_sq : (eLpNorm (fun y => c y * (f : Y → ℂ) y) 2 ν).toReal ^ 2 ≤
          (M * (eLpNorm (f : Y → ℂ) 2 ν).toReal) ^ 2 := by
        rw [c5a_toReal_eLpNorm_two_sq (hmul f).aestronglyMeasurable, mul_pow,
          c5a_toReal_eLpNorm_two_sq (Lp.aestronglyMeasurable f), ← integral_const_mul]
        refine integral_mono (hmul f).norm.integrable_sq ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)) fun y => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcb y) 2) (sq_nonneg _)
      have hsqrt := Real.le_sqrt_of_sq_le hle_sq
      rwa [Real.sqrt_sq (mul_nonneg hM ENNReal.toReal_nonneg)] at hsqrt)

lemma c5aMulOp_coeFn {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (c : Y → ℂ) (hc : Measurable c)
    (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M) (f : Lp ℂ 2 ν) :
    (c5aMulOp ν c hc M hM hcb f : Y → ℂ) =ᵐ[ν] fun y => c y * (f : Y → ℂ) y :=
  (show MemLp (fun y => c y * (f : Y → ℂ) y) 2 ν from
    (memLp_top_of_bound hc.aestronglyMeasurable M (Eventually.of_forall hcb)).fun_mul (Lp.memLp f)).coeFn_toLp

lemma c5aMulOp_adjoint {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (c : Y → ℂ) (hc : Measurable c)
    (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M) :
    (c5aMulOp ν c hc M hM hcb).adjoint =
      c5aMulOp ν (fun y => conj (c y)) (Complex.continuous_conj.measurable.comp hc) M hM
        (fun y => by simpa [Complex.norm_conj] using hcb y) := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [c5aMulOp_coeFn ν c hc M hM hcb f,
    c5aMulOp_coeFn ν (fun y => conj (c y)) (Complex.continuous_conj.measurable.comp hc) M hM
      (fun y => by simpa [Complex.norm_conj] using hcb y) g] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, starRingEnd_self_apply]; ring

lemma c5a_relIndepSquare_eq_compProd {Y : Type*} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (A : SubSigma Y) :
    let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
    relIndepSquare ν A.ms A.le = ν ⊗ₘ κ' := by
  intro κ'
  haveI : IsProbabilityMeasure (relIndepSquare ν A.ms A.le) :=
    relIndepSquare_isProbabilityMeasure ν A.ms A.le
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht]
  change ((κ ×ₖ κ) ∘ₘ (ν.trim A.le)) (s ×ˢ t) = _
  rw [@Measure.bind_apply Y (Y × Y) A.ms (mY.prod mY) _ _ _ (hs.prod ht) (Kernel.aemeasurable _)]
  have h1 : (fun y => (κ ×ₖ κ) y (s ×ˢ t)) = fun y => κ y s * κ y t := by
    funext y; haveI := hκ_markov.isProbabilityMeasure y
    rw [Kernel.prod_apply, Measure.prod_prod]
  have hm_st : Measurable[A.ms] (fun y => κ y s * κ y t) :=
    (Kernel.measurable_coe κ hs).mul (Kernel.measurable_coe κ ht)
  rw [h1, lintegral_trim A.le hm_st]
  have h2 : ∫⁻ y in s, κ' y t ∂ν = ∫⁻ y, s.indicator (fun z => κ z t) y ∂ν := by
    rw [← lintegral_indicator hs]; rfl
  rw [h2]
  have hκs_ae : ∀ᵐ y ∂ν, (κ y s).toReal = (ν[s.indicator (fun _ => (1 : ℝ)) | A.ms]) y := by
    filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := ν) A.le
      ((integrable_const (1 : ℝ)).indicator hs)] with y hy
    rw [hy, integral_indicator_const (1 : ℝ) hs]; simp only [Measure.real, smul_eq_mul, mul_one]; rfl
  have hsm_t : StronglyMeasurable[A.ms] (fun y => (κ y t).toReal) :=
    ((Kernel.measurable_coe κ ht).ennreal_toReal).stronglyMeasurable
  have hprod_eq : ∫ y, (κ y t).toReal * s.indicator (fun _ => (1 : ℝ)) y ∂ν =
      ∫ y, (κ y t).toReal * (ν[s.indicator (fun _ => (1 : ℝ)) | A.ms]) y ∂ν := by
    have hce := condExp_mul_of_stronglyMeasurable_left (μ := ν) hsm_t
      ((integrable_const (1 : ℝ)).mono'
        (((hsm_t.mono A.le).aestronglyMeasurable).mul (aestronglyMeasurable_const.indicator hs))
        (Eventually.of_forall fun y => by
          have := hκ_markov.isProbabilityMeasure y
          by_cases hy : y ∈ s
          · simp only [Pi.mul_apply, Set.indicator_of_mem hy, mul_one, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
            exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ y))).trans_eq ENNReal.toReal_one
          · simp [hy]))
      ((integrable_const (1 : ℝ)).indicator hs)
    have hmul_eq : (fun y => (κ y t).toReal * s.indicator (fun _ => (1 : ℝ)) y) =
        (fun y => (κ y t).toReal) * s.indicator (fun _ => (1 : ℝ)) := rfl
    rw [hmul_eq, ← integral_condExp A.le, integral_congr_ae hce]; rfl
  have hL : (∫⁻ y, s.indicator (fun z => κ z t) y ∂ν).toReal =
      ∫ y, (κ y t).toReal * s.indicator (fun _ => (1 : ℝ)) y ∂ν := by
    have hof : ∫⁻ y, s.indicator (fun z => κ z t) y ∂ν =
        ∫⁻ y, ENNReal.ofReal ((κ y t).toReal * s.indicator (fun _ => (1 : ℝ)) y) ∂ν := by
      refine lintegral_congr fun y => ?_
      have := hκ_markov.isProbabilityMeasure y
      by_cases hy : y ∈ s <;> simp [hy, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hasmL : AEStronglyMeasurable (fun y => (κ y t).toReal * s.indicator (fun _ => (1 : ℝ)) y) ν :=
      ((hsm_t.mono A.le).aestronglyMeasurable).mul (aestronglyMeasurable_const.indicator hs)
    rw [hof, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => by by_cases hy : y ∈ s <;> simp [hy]) hasmL]
  have hR : (∫⁻ y, κ y s * κ y t ∂ν).toReal =
      ∫ y, (κ y t).toReal * (ν[s.indicator (fun _ => (1 : ℝ)) | A.ms]) y ∂ν := by
    have hof : ∫⁻ y, κ y s * κ y t ∂ν = ∫⁻ y, ENNReal.ofReal ((κ y s).toReal * (κ y t).toReal) ∂ν := by
      refine lintegral_congr fun y => ?_
      have := hκ_markov.isProbabilityMeasure y
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hasmR : AEStronglyMeasurable (fun y => (κ y s).toReal * (κ y t).toReal) ν :=
      ((((Kernel.measurable_coe κ hs).mono A.le le_rfl).ennreal_toReal).mul
        (((Kernel.measurable_coe κ ht).mono A.le le_rfl).ennreal_toReal)).aestronglyMeasurable
    rw [hof, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hasmR]
    exact integral_congr_ae (hκs_ae.mono fun y hy => by dsimp only; rw [hy, mul_comm])
  have hfin1 : ∫⁻ y, s.indicator (fun z => κ z t) y ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp : (∫⁻ _y, (1 : ℝ≥0∞) ∂ν) ≠ ⊤) (lintegral_mono fun y => ?_)
    haveI := hκ_markov.isProbabilityMeasure y
    by_cases hy : y ∈ s <;> simp [hy, prob_le_one]
  have hfin2 : ∫⁻ y, κ y s * κ y t ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp : (∫⁻ _y, (1 : ℝ≥0∞) ∂ν) ≠ ⊤) (lintegral_mono fun y => ?_)
    haveI := hκ_markov.isProbabilityMeasure y
    exact mul_le_one' prob_le_one prob_le_one
  exact (ENNReal.toReal_eq_toReal_iff' hfin2 hfin1).mp (by rw [hL, hR, hprod_eq])

lemma c5a_nonrwm_kernel {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A)
    (hA_invs : ∀ f : Y → ℂ, MemLp f 2 ν → (f ∘ S) =ᵐ[ν] f → AEStronglyMeasurable[A.ms] f ν)
    (hnot : ¬ IsRelativelyWeaklyMixing ν S A) :
    let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
    ∃ H : Y × Y → ℂ, Measurable H ∧ (∀ p, ‖H p‖ ≤ 2) ∧
      (fun p => H (S p.1, S p.2)) =ᵐ[relIndepSquare ν A.ms A.le] H ∧
      (∀ᵐ y ∂ν, ∫ y', H (y, y') ∂(κ' y) = 0) ∧
      ∃ E₀ : Set Y, MeasurableSet E₀ ∧
        ¬ ((fun y => ∫ y' in E₀, H (y, y') ∂(κ' y)) =ᵐ[ν] 0) := by
  intro κ'
  let μsq := relIndepSquare ν A.ms A.le
  haveI : IsProbabilityMeasure μsq := relIndepSquare_isProbabilityMeasure ν A.ms A.le
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  haveI : IsMarkovKernel κ' := inferInstance
  have hexH0 : ∃ H₀ : Y × Y → ℂ, MemLp H₀ 2 μsq ∧
      (fun p => H₀ (S p.1, S p.2)) =ᵐ[μsq] H₀ ∧
      ¬ ∃ g : Y → ℂ, Measurable[A.ms] g ∧ H₀ =ᵐ[μsq] (fun p => g p.1) := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hA, hall⟩
  obtain ⟨H₀, hH₀2, hH₀inv, hH₀not⟩ := hexH0
  let H₀m : Y × Y → ℂ := hH₀2.aestronglyMeasurable.mk H₀
  have hH₀m_meas : Measurable H₀m := hH₀2.aestronglyMeasurable.measurable_mk
  have hH₀m_ae : H₀ =ᵐ[μsq] H₀m := hH₀2.aestronglyMeasurable.ae_eq_mk
  have hmp_sq := c5a_relIndepSquare_mp_inv ν S hS A hA
  have hH₀m_inv : (fun p => H₀m (S p.1, S p.2)) =ᵐ[μsq] H₀m := by
    have h1 := hmp_sq.quasiMeasurePreserving.ae_eq_comp hH₀m_ae
    filter_upwards [h1, hH₀inv, hH₀m_ae] with p hp1 hp2 hp3
    change H₀m (S p.1, S p.2) = H₀m p
    have hp1' : H₀ (S p.1, S p.2) = H₀m (S p.1, S p.2) := hp1
    rw [← hp1', hp2, hp3]
  have hexM : ∃ M : ℕ, ¬ ∃ g : Y → ℂ, Measurable[A.ms] g ∧
      (fun p => if ‖H₀m p‖ ≤ (M : ℝ) then H₀m p else 0) =ᵐ[μsq] (fun p => g p.1) := by
    by_contra hall
    push Not at hall
    choose g hgm hg_ae using hall
    have hae_all : ∀ᵐ p ∂μsq, ∀ M : ℕ,
        (if ‖H₀m p‖ ≤ (M : ℝ) then H₀m p else 0) = g M p.1 := ae_all_iff.2 hg_ae
    have hae_lim : ∀ᵐ p ∂μsq, Tendsto (fun M : ℕ => g M p.1) atTop (𝓝 (H₀m p)) := by
      filter_upwards [hae_all] with p hp
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖H₀m p‖
      filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
      rw [← hp M, if_pos (hM₀.trans (by exact_mod_cast hM))]
    have hg_lim : ∃ glim : Y → ℂ, Measurable[A.ms] glim ∧ H₀ =ᵐ[μsq] fun p => glim p.1 := by
      letI : MeasurableSpace Y := A.ms
      let Sconv : Set Y := {y | ∃ L : ℂ, Tendsto (fun M => g M y) atTop (𝓝 L)}
      have hSconv_m : MeasurableSet Sconv :=
        StronglyMeasurable.measurableSet_exists_tendsto fun M => (hgm M).stronglyMeasurable
      have hglim_m : Measurable (Sconv.indicator fun y => limUnder atTop fun M => g M y) := by
        refine measurable_of_tendsto_metrizable (fun M => (hgm M).indicator hSconv_m)
          (tendsto_pi_nhds.mpr fun y => ?_)
        by_cases hy : y ∈ Sconv
        · obtain ⟨L, hL⟩ := hy; have hmem : y ∈ Sconv := ⟨L, hL⟩
          rw [Set.indicator_of_mem hmem, hL.limUnder_eq]
          exact hL.congr fun M => (Set.indicator_of_mem hmem _).symm
        · rw [Set.indicator_of_notMem hy]
          exact tendsto_const_nhds.congr fun M => (Set.indicator_of_notMem hy _).symm
      refine ⟨Sconv.indicator fun y => limUnder atTop fun M => g M y, hglim_m, ?_⟩
      filter_upwards [hH₀m_ae, hae_lim] with p hp1 hp2
      have hmem : p.1 ∈ Sconv := ⟨H₀m p, hp2⟩
      rw [hp1, Set.indicator_of_mem hmem, hp2.limUnder_eq]
    exact hH₀not hg_lim
  obtain ⟨M, hMnot⟩ := hexM
  let H₁ : Y × Y → ℂ := fun p => (((M + 1 : ℕ) : ℂ)⁻¹) * (if ‖H₀m p‖ ≤ (M : ℝ) then H₀m p else 0)
  have hH₁m : Measurable H₁ :=
    measurable_const.mul (Measurable.ite (measurableSet_le hH₀m_meas.norm measurable_const) hH₀m_meas measurable_const)
  have hH₁b : ∀ p, ‖H₁ p‖ ≤ 1 := fun p => by
    dsimp only [H₁]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    split_ifs with hle
    · rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
      push_cast; linarith
    · simp
  have hH₁inv : (fun p => H₁ (S p.1, S p.2)) =ᵐ[μsq] H₁ := by
    filter_upwards [hH₀m_inv] with p hp
    dsimp only [H₁]; rw [hp]
  -- Fiberwise mean `hbar y = ∫ y', H₁ (y, y') ∂(κ' y)`
  let hbar : Y → ℂ := fun y => ∫ y', H₁ (y, y') ∂(κ' y)
  have hhbar_m : Measurable hbar :=
    ((show StronglyMeasurable (Function.uncurry fun y y' => H₁ (y, y')) from
      hH₁m.stronglyMeasurable).integral_kernel_prod_right (κ := κ')).measurable
  have hhbar_b : ∀ y, ‖hbar y‖ ≤ 1 := fun y => by
    dsimp only [hbar]
    haveI : IsProbabilityMeasure (κ' y) := inferInstance
    calc ‖∫ y', H₁ (y, y') ∂(κ' y)‖ ≤ ∫ y', ‖H₁ (y, y')‖ ∂(κ' y) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y', (1 : ℝ) ∂(κ' y) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const 1)
            (Eventually.of_forall fun y' => hH₁b (y, y'))
      _ = 1 := by simp
  have hhbar_inv : (hbar ∘ S) =ᵐ[ν] hbar := by
    have hmapS := c5a_condExpKernel_map_S ν S hS A hA
    have hH₁_fib : ∀ᵐ y ∂ν, ∀ᵐ y' ∂(κ' y), H₁ (S y, S y') = H₁ (y, y') := by
      let Bset : Set (Y × Y) := {p | H₁ (S p.1, S p.2) ≠ H₁ p}
      have h0 : relIndepSquare ν A.ms A.le Bset = 0 := ae_iff.mp hH₁inv
      have hBm : MeasurableSet Bset :=
        (measurableSet_eq_fun (hH₁m.comp (S.prodCongr S).measurable) hH₁m).compl
      rw [c5a_relIndepSquare_eq_compProd ν A, Measure.compProd_apply hBm] at h0
      have hzero := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBm)).mp h0
      filter_upwards [hzero] with y hy
      rw [ae_iff]; exact hy
    filter_upwards [hmapS, hH₁_fib] with y hyS hyfib
    change ∫ y', H₁ (S y, y') ∂(κ (S y)) = ∫ y', H₁ (y, y') ∂(κ y)
    have hm_Sy : Measurable (fun y' : Y => H₁ (S y, y')) := hH₁m.comp (measurable_const.prodMk measurable_id)
    rw [hyS, integral_map S.measurable.aemeasurable hm_Sy.aestronglyMeasurable]
    exact integral_congr_ae hyfib
  have hhbar_A : AEStronglyMeasurable[A.ms] hbar ν :=
    hA_invs hbar (memLp_top_of_bound hhbar_m.aestronglyMeasurable 1 (Eventually.of_forall hhbar_b) |>.mono_exponent le_top) hhbar_inv
  let hbarA : Y → ℂ := fun y => if ‖hhbar_A.mk hbar y‖ ≤ 1 then hhbar_A.mk hbar y else 0
  have hhbarA_m : Measurable[A.ms] hbarA := by
    letI : MeasurableSpace Y := A.ms
    exact Measurable.ite (measurableSet_le hhbar_A.stronglyMeasurable_mk.measurable.norm measurable_const)
      hhbar_A.stronglyMeasurable_mk.measurable measurable_const
  have hhbarA_b : ∀ y, ‖hbarA y‖ ≤ 1 := fun y => by dsimp only [hbarA]; split_ifs with h; exact h; simp
  have hhbarA_ae : hbar =ᵐ[ν] hbarA := by
    filter_upwards [hhbar_A.ae_eq_mk] with y hy
    dsimp only [hbarA]; rw [ite_eq_left_iff.mpr fun h => absurd (by rw [← hy]; exact hhbar_b y) h, hy]
  have hhbarA_inv : (hbarA ∘ S) =ᵐ[ν] hbarA := by
    have h1 := hS.quasiMeasurePreserving.ae_eq_comp hhbarA_ae
    filter_upwards [h1, hhbar_inv, hhbarA_ae] with y h1 h2 h3
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [← h1, h2, h3]
  let H : Y × Y → ℂ := fun p => H₁ p - hbarA p.1
  have hHm : Measurable H := hH₁m.sub ((hhbarA_m.mono A.le le_rfl).comp measurable_fst)
  have hHb : ∀ p, ‖H p‖ ≤ 2 := fun p =>
    (norm_sub_le _ _).trans (by linarith [hH₁b p, hhbarA_b p.1])
  have hHinv : (fun p => H (S p.1, S p.2)) =ᵐ[μsq] H := by
    have hfst : (fun p : Y × Y => hbarA (S p.1)) =ᵐ[μsq] fun p => hbarA p.1 := by
      have h0 : ν {y | hbarA (S y) ≠ hbarA y} = 0 := ae_iff.mp hhbarA_inv
      have hsm : MeasurableSet {y | hbarA (S y) ≠ hbarA y} :=
        (measurableSet_eq_fun ((hhbarA_m.mono A.le le_rfl).comp S.measurable) (hhbarA_m.mono A.le le_rfl)).compl
      rw [Filter.EventuallyEq, ae_iff]
      change μsq (Prod.fst ⁻¹' {y | hbarA (S y) ≠ hbarA y}) = 0
      rw [c5a_sq_fst ν A hsm, h0]
    filter_upwards [hH₁inv, hfst] with p hp1 hp2
    dsimp only [H]; rw [hp1, hp2]
  have hHmean : ∀ᵐ y ∂ν, ∫ y', H (y, y') ∂(κ' y) = 0 := by
    filter_upwards [hhbarA_ae] with y hy
    haveI : IsProbabilityMeasure (κ' y) := inferInstance
    dsimp only [H]
    have hint1 : Integrable (fun y' => H₁ (y, y')) (κ' y) :=
      (integrable_const (1 : ℝ)).mono' (hH₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y' => hH₁b (y, y'))
    rw [integral_sub hint1 (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    change hbar y - hbarA y = 0
    rw [hy, sub_self]
  -- Witness `E₀` with `∫ y' in E₀, H (y, y') ∂(κ' y) ≠ᵐ 0`
  have hHnot0 : ¬ (H =ᵐ[μsq] 0) := by
    intro h0
    apply hMnot
    refine ⟨fun y => ((M + 1 : ℕ) : ℂ) * hbarA y, measurable_const.mul hhbarA_m, ?_⟩
    filter_upwards [h0] with p hp
    have hsub : H₁ p = hbarA p.1 := sub_eq_zero.mp hp
    dsimp only [H₁] at hsub
    have hne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hmul := congrArg (fun z => ((M + 1 : ℕ) : ℂ) * z) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    exact hmul
  obtain ⟨P₀, hP₀c, hP₀pi, hP₀m, hP₀gen⟩ :=
    CantorSzemeredi.Proof.ErgodicDecomp.exists_countable_piSystem Y
  let P : Set (Set Y) := insert Set.univ P₀
  have hPc : P.Countable := hP₀c.insert _
  have hPpi : IsPiSystem P := by
    intro s hs t ht hne; rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · exact Or.inl (Set.univ_inter _)
    · rw [Set.univ_inter]; exact Or.inr ht
    · rw [Set.inter_univ]; exact Or.inr hs
    · exact Or.inr (hP₀pi s hs t ht hne)
  have hPm : ∀ s ∈ P, MeasurableSet s := by
    rintro s (rfl | hs); exact MeasurableSet.univ; exact hP₀m s hs
  have hPgen : mY = MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hPm)
    change (inferInstance : MeasurableSpace Y) ≤ MeasurableSpace.generateFrom P
    rw [hP₀gen]; exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
  have hexE : ∃ E₀ ∈ P, ¬ ((fun y => ∫ y' in E₀, H (y, y') ∂(κ' y)) =ᵐ[ν] 0) := by
    by_contra hall
    push Not at hall
    have hae_P : ∀ᵐ y ∂ν, ∀ E₀ ∈ P, ∫ y' in E₀, H (y, y') ∂(κ' y) = 0 := (ae_ball_iff hPc).mpr hall
    have hae_fib : ∀ᵐ y ∂ν, (fun y' => H (y, y')) =ᵐ[κ' y] 0 := by
      filter_upwards [hae_P] with y hy
      haveI : IsProbabilityMeasure (κ' y) := inferInstance
      exact c5a_integral_zero_of_piSystem (κ' y) hPgen hPpi hPm (Set.mem_insert _ _) _
        ((integrable_const (2 : ℝ)).mono' (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun y' => hHb (y, y'))) hy
    apply hHnot0
    rw [Filter.EventuallyEq, ae_iff]
    have hsetm : MeasurableSet {a : Y × Y | ¬H a = 0} :=
      (measurableSet_eq_fun hHm measurable_const).compl
    change relIndepSquare ν A.ms A.le {a | ¬H a = 0} = 0
    rw [c5a_relIndepSquare_eq_compProd ν A, Measure.compProd_apply hsetm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae_fib] with y hy
    exact ae_iff.mp hy
  obtain ⟨E₀, hE₀P, hE₀ne⟩ := hexE
  exact ⟨H, hHm, hHb, hHinv, hHmean, E₀, hPm E₀ hE₀P, hE₀ne⟩

lemma c5a_K_op_exists {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (A : SubSigma Y) (hA : IsInvFactor S A)
    (H : Y × Y → ℂ) (hHm : Measurable H) (hHb : ∀ p, ‖H p‖ ≤ 2)
    (hHinv : (fun p => H (S p.1, S p.2)) =ᵐ[relIndepSquare ν A.ms A.le] H)
    (hHmean : let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
              ∀ᵐ y ∂ν, ∫ y', H (y, y') ∂(κ' y) = 0)
    (E₀ : Set Y) (hE₀m : MeasurableSet E₀)
    (hE₀ne : let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
             ¬ ((fun y => ∫ y' in E₀, H (y, y') ∂(κ' y)) =ᵐ[ν] 0)) :
    let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
    ∃ K_op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      (∀ f : Lp ℂ 2 ν, (K_op f : Y → ℂ) =ᵐ[ν] fun y => ∫ y', H (y, y') * (f : Y → ℂ) y' ∂(κ' y)) ∧
      K_op ≠ 0 ∧
      c5aKoopman ν S hS * K_op = K_op * c5aKoopman ν S hS ∧
      c5aKoopman ν S.symm (hS.symm S) * K_op = K_op * c5aKoopman ν S.symm (hS.symm S) ∧
      (∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M),
        c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb * K_op =
          K_op * c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb) ∧
      (∀ (c : Y → ℂ) (hc : Measurable[A.ms] c) (M : ℝ) (hM : 0 ≤ M) (hcb : ∀ y, ‖c y‖ ≤ M),
        K_op ((memLp_top_of_bound (hc.mono A.le le_rfl).aestronglyMeasurable M (Eventually.of_forall hcb)
          |>.mono_exponent le_top).toLp c) = 0) := by
  dsimp only
  let κ' : Kernel Y Y := Kernel.comap (@condExpKernel Y mY _ ν _ A.ms) id (measurable_id'' A.le)
  haveI : IsMarkovKernel κ' := inferInstance
  let κ : @Kernel Y Y A.ms mY := @condExpKernel Y mY _ ν _ A.ms
  have hκ_markov : @IsMarkovKernel Y Y A.ms mY κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Y A.ms mY _ ν _
  have hsnd : (ν ⊗ₘ κ').map Prod.snd = ν := by
    change (ν ⊗ₘ κ').snd = ν
    rw [Measure.snd_compProd]
    refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    have h1 : ∫⁻ y, κ' y s ∂ν = ∫⁻ y, κ y s ∂(ν.trim A.le) :=
      (lintegral_trim A.le (Kernel.measurable_coe κ hs)).symm
    rw [h1, ← @Measure.bind_apply Y Y A.ms mY (ν.trim A.le) κ s hs (Kernel.aemeasurable _),
      @condExpKernel_comp_trim Y A.ms mY _ ν _ A.le]
  have hmp_snd : MeasurePreserving Prod.snd (ν ⊗ₘ κ') ν := ⟨measurable_snd, hsnd⟩
  have hfib_ae : ∀ {f g : Y → ℂ}, f =ᵐ[ν] g → ∀ᵐ y ∂ν, f =ᵐ[κ' y] g := by
    intro f g hfg
    have h1 : (fun p : Y × Y => f p.2) =ᵐ[ν ⊗ₘ κ'] fun p => g p.2 :=
      hmp_snd.quasiMeasurePreserving.ae_eq_comp hfg
    exact Measure.ae_ae_of_ae_compProd h1
  have hfib_int_norm : ∀ {f : Y → ℂ}, MemLp f 2 ν →
      (∀ᵐ y ∂ν, Integrable (fun y' => ‖f y'‖ ^ 2) (κ' y)) ∧
      (∀ᵐ y ∂ν, Integrable (fun y' => ‖f y'‖) (κ' y)) ∧
      (∀ᵐ y ∂ν, Integrable (fun y' => H (y, y') * f y') (κ' y)) ∧
      ∫ y, (∫ y', ‖f y'‖ ^ 2 ∂(κ' y)) ∂ν = ∫ y, ‖f y‖ ^ 2 ∂ν := by
    intro f hf2
    have hsq_int : Integrable (fun y => ‖f y‖ ^ 2) ν := hf2.norm.integrable_sq
    have hsq_cp : Integrable (fun p : Y × Y => ‖f p.2‖ ^ 2) (ν ⊗ₘ κ') :=
      hmp_snd.integrable_comp_of_integrable hsq_int
    have hf1_cp : Integrable (fun p : Y × Y => f p.2) (ν ⊗ₘ κ') :=
      hmp_snd.integrable_comp_of_integrable (hf2.integrable one_le_two)
    have hHf_cp : Integrable (fun p : Y × Y => H p * f p.2) (ν ⊗ₘ κ') := by
      refine (hf1_cp.norm.const_mul 2).mono'
        (hHm.aestronglyMeasurable.mul hf1_cp.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hHb p) (norm_nonneg _)
    refine ⟨(Measure.integrable_compProd_iff hsq_cp.aestronglyMeasurable).mp hsq_cp |>.1,
      (Measure.integrable_compProd_iff hf1_cp.norm.aestronglyMeasurable).mp hf1_cp.norm |>.1,
      (Measure.integrable_compProd_iff hHf_cp.aestronglyMeasurable).mp hHf_cp |>.1, ?_⟩
    have hmap_int : ∫ p, ‖f p.2‖ ^ 2 ∂(ν ⊗ₘ κ') = ∫ y, ‖f y‖ ^ 2 ∂((ν ⊗ₘ κ').map Prod.snd) :=
      (integral_map (μ := ν ⊗ₘ κ') measurable_snd.aemeasurable (f := fun y => ‖f y‖ ^ 2)
        (by rw [hsnd]; exact hf2.norm.aestronglyMeasurable.pow 2)).symm
    rw [← Measure.integral_compProd hsq_cp, hmap_int, hsnd]
  have hKfun_memLp : ∀ (f : Y → ℂ) (hf2 : MemLp f 2 ν),
      MemLp (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) 2 ν ∧
      (eLpNorm (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) 2 ν).toReal ≤
        2 * (eLpNorm f 2 ν).toReal := by
    intro f hf2
    let fm : Y → ℂ := hf2.aestronglyMeasurable.mk f
    have hfm_m : Measurable fm := hf2.aestronglyMeasurable.measurable_mk
    have hfm_ae : f =ᵐ[ν] fm := hf2.aestronglyMeasurable.ae_eq_mk
    have hKfm_m : Measurable (fun y => ∫ y', H (y, y') * fm y' ∂(κ' y)) :=
      ((show StronglyMeasurable (Function.uncurry fun y y' => H (y, y') * fm y') from
        (hHm.mul (hfm_m.comp measurable_snd)).stronglyMeasurable).integral_kernel_prod_right (κ := κ')).measurable
    have hKae : (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) =ᵐ[ν]
        fun y => ∫ y', H (y, y') * fm y' ∂(κ' y) := by
      filter_upwards [hfib_ae hfm_ae] with y hy
      exact integral_congr_ae (hy.mono fun y' hy' => by dsimp only; rw [hy'])
    have hK_asm : AEStronglyMeasurable (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) ν :=
      hKfm_m.aestronglyMeasurable.congr hKae.symm
    obtain ⟨hsq_fib, h1_fib, _, hsq_eq⟩ := hfib_int_norm hf2
    have hpt_sq : ∀ᵐ y ∂ν, ‖∫ y', H (y, y') * f y' ∂(κ' y)‖ ^ 2 ≤ 4 * ∫ y', ‖f y'‖ ^ 2 ∂(κ' y) := by
      filter_upwards [hsq_fib, h1_fib] with y hysq hy1
      haveI : IsProbabilityMeasure (κ' y) := inferInstance
      have h1 : ‖∫ y', H (y, y') * f y' ∂(κ' y)‖ ≤ 2 * ∫ y', ‖f y'‖ ∂(κ' y) := by
        calc ‖∫ y', H (y, y') * f y' ∂(κ' y)‖
            ≤ ∫ y', ‖H (y, y') * f y'‖ ∂(κ' y) := norm_integral_le_integral_norm _
          _ ≤ ∫ y', 2 * ‖f y'‖ ∂(κ' y) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hy1.const_mul 2) (Eventually.of_forall fun y' => by
                  dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hHb (y, y')) (norm_nonneg _))
          _ = 2 * ∫ y', ‖f y'‖ ∂(κ' y) := integral_const_mul _ _
      have hjens : (∫ y', ‖f y'‖ ∂(κ' y)) ^ 2 ≤ ∫ y', ‖f y'‖ ^ 2 ∂(κ' y) := by
        set c := ∫ y', ‖f y'‖ ∂(κ' y)
        have hnn : 0 ≤ ∫ y', (‖f y'‖ - c) ^ 2 ∂(κ' y) := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun y' => (‖f y'‖ - c) ^ 2) = fun y' => (‖f y'‖ ^ 2 - 2 * c * ‖f y'‖) + c ^ 2 := by
          funext y'; ring
        have h2c : Integrable (fun y' => 2 * c * ‖f y'‖) (κ' y) := hy1.const_mul (2 * c)
        have hsub_int : Integrable (fun y' => ‖f y'‖ ^ 2 - 2 * c * ‖f y'‖) (κ' y) := hysq.sub h2c
        rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
          integral_sub hysq h2c, integral_const_mul, integral_const] at hnn
        simp only [probReal_univ, smul_eq_mul, one_mul] at hnn
        nlinarith
      calc ‖∫ y', H (y, y') * f y' ∂(κ' y)‖ ^ 2
          ≤ (2 * ∫ y', ‖f y'‖ ∂(κ' y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * (∫ y', ‖f y'‖ ∂(κ' y)) ^ 2 := by ring
        _ ≤ 4 * ∫ y', ‖f y'‖ ^ 2 ∂(κ' y) := by linarith
    have hsq_outer_int : Integrable (fun y => 4 * ∫ y', ‖f y'‖ ^ 2 ∂(κ' y)) ν := by
      have hsq_cp : Integrable (fun p : Y × Y => ‖f p.2‖ ^ 2) (ν ⊗ₘ κ') :=
        hmp_snd.integrable_comp_of_integrable hf2.norm.integrable_sq
      exact (((Measure.integrable_compProd_iff hsq_cp.aestronglyMeasurable).mp hsq_cp).2.const_mul 4).congr
        (Eventually.of_forall fun y => by
          dsimp only; congr 1
          exact integral_congr_ae (Eventually.of_forall fun y' => by
            dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
    have hK_sq_int : Integrable (fun y => ‖∫ y', H (y, y') * f y' ∂(κ' y)‖ ^ 2) ν :=
      hsq_outer_int.mono' (hK_asm.norm.pow 2) (hpt_sq.mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy)
    have hK_memLp : MemLp (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hK_asm).mpr hK_sq_int
    refine ⟨hK_memLp, ?_⟩
    have hle_sq : (eLpNorm (fun y => ∫ y', H (y, y') * f y' ∂(κ' y)) 2 ν).toReal ^ 2 ≤
        (2 * (eLpNorm f 2 ν).toReal) ^ 2 := by
      rw [c5a_toReal_eLpNorm_two_sq hK_asm, mul_pow, c5a_toReal_eLpNorm_two_sq hf2.aestronglyMeasurable]
      calc ∫ y, ‖∫ y', H (y, y') * f y' ∂(κ' y)‖ ^ 2 ∂ν
          ≤ ∫ y, 4 * ∫ y', ‖f y'‖ ^ 2 ∂(κ' y) ∂ν := integral_mono_ae hK_sq_int hsq_outer_int hpt_sq
        _ = 4 * ∫ y, (∫ y', ‖f y'‖ ^ 2 ∂(κ' y)) ∂ν := integral_const_mul _ _
        _ = 2 ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂ν := by rw [hsq_eq]; ring
    have hsqrt := Real.le_sqrt_of_sq_le hle_sq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  let K_op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
    LinearMap.mkContinuous
      { toFun := fun f => (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _
        map_add' := fun f g => by
          ext1
          obtain ⟨_, _, hf_fib, _⟩ := hfib_int_norm (Lp.memLp f)
          obtain ⟨_, _, hg_fib, _⟩ := hfib_int_norm (Lp.memLp g)
          filter_upwards [(hKfun_memLp (⇑(f + g)) (Lp.memLp (f + g))).1.coeFn_toLp,
            Lp.coeFn_add ((hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _)
              ((hKfun_memLp (g : Y → ℂ) (Lp.memLp g)).1.toLp _),
            (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.coeFn_toLp,
            (hKfun_memLp (g : Y → ℂ) (Lp.memLp g)).1.coeFn_toLp,
            hfib_ae (Lp.coeFn_add f g), hf_fib, hg_fib] with y h1 h2 h3 h4 hadd hfi hgi
          rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add hfi hgi]
          exact integral_congr_ae (hadd.mono fun y' hy' => by dsimp only; rw [hy', Pi.add_apply, mul_add])
        map_smul' := fun a f => by
          ext1
          filter_upwards [(hKfun_memLp (⇑(a • f)) (Lp.memLp (a • f))).1.coeFn_toLp,
            Lp.coeFn_smul a ((hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _),
            (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.coeFn_toLp,
            hfib_ae (Lp.coeFn_smul a f)] with y h1 h2 h3 hsm
          change ((hKfun_memLp (⇑(a • f)) (Lp.memLp (a • f))).1.toLp _) y =
            (a • (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _) y
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae (hsm.mono fun y' hy' => by dsimp only; rw [hy', Pi.smul_apply, smul_eq_mul]; ring) }
      2 (fun f => by
        change ‖(hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _‖ ≤ 2 * ‖f‖
        rw [Lp.norm_def, Lp.norm_def]
        have h1 : eLpNorm (⇑((hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.toLp _)) 2 ν =
            eLpNorm (fun y => ∫ y', H (y, y') * (f : Y → ℂ) y' ∂(κ' y)) 2 ν :=
          eLpNorm_congr_ae (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.coeFn_toLp
        rw [h1]; exact (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).2)
  have hK_coe : ∀ f : Lp ℂ 2 ν,
      (K_op f : Y → ℂ) =ᵐ[ν] fun y => ∫ y', H (y, y') * (f : Y → ℂ) y' ∂(κ' y) :=
    fun f => (hKfun_memLp (f : Y → ℂ) (Lp.memLp f)).1.coeFn_toLp
  have hK_ne0 : K_op ≠ 0 := by
    intro h0
    let indE : Lp ℂ 2 ν := (memLp_indicator_const 2 hE₀m.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν E₀))).toLp _
    have hK0 : K_op indE = 0 := by rw [h0]; rfl
    apply hE₀ne
    filter_upwards [hK_coe indE,
      (show (K_op indE : Y → ℂ) =ᵐ[ν] 0 from by rw [hK0]; exact Lp.coeFn_zero ℂ 2 ν),
      hfib_ae ((memLp_indicator_const 2 hE₀m.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top ν E₀))).coeFn_toLp)]
      with y h1 h2 h3
    change ∫ y' in E₀, H (y, y') ∂(κ' y) = 0
    rw [← integral_indicator hE₀m]
    have heq : ∫ y', E₀.indicator (fun y' => H (y, y')) y' ∂(κ' y) =
        ∫ y', H (y, y') * (indE : Y → ℂ) y' ∂(κ' y) := by
      refine integral_congr_ae (h3.mono fun y' hy' => ?_)
      dsimp only [indE]; rw [hy']; by_cases hy'E : y' ∈ E₀ <;> simp [hy'E]
    rw [heq, ← h1]; exact h2
  have hH_fib : ∀ᵐ y ∂ν, ∀ᵐ y' ∂(κ' y), H (S y, S y') = H (y, y') := by
    have h0 : (ν ⊗ₘ κ') {p | H (S p.1, S p.2) ≠ H p} = 0 := by
      rw [← c5a_relIndepSquare_eq_compProd ν A]; exact ae_iff.mp hHinv
    have hBm : MeasurableSet {p : Y × Y | H (S p.1, S p.2) ≠ H p} :=
      (measurableSet_eq_fun (hHm.comp (S.prodCongr S).measurable) hHm).compl
    rw [Measure.compProd_apply hBm] at h0
    have hzero := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBm)).mp h0
    filter_upwards [hzero] with y hy; rw [ae_iff]; exact hy
  have hcomm_S : c5aKoopman ν S hS * K_op = K_op * c5aKoopman ν S hS := by
    refine ContinuousLinearMap.ext fun f => ?_
    ext1
    have hmapS := c5a_condExpKernel_map_S ν S hS A hA
    let fm : Y → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hfm_m : Measurable fm := (Lp.aestronglyMeasurable f).measurable_mk
    have hfm_ae : (f : Y → ℂ) =ᵐ[ν] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    filter_upwards [c5aKoopman_coeFn ν S hS (K_op f),
      hS.quasiMeasurePreserving.ae_eq_comp (hK_coe f),
      hK_coe (c5aKoopman ν S hS f), hfib_ae (c5aKoopman_coeFn ν S hS f),
      hS.quasiMeasurePreserving.ae_eq_comp (hfib_ae hfm_ae),
      hfib_ae (hS.quasiMeasurePreserving.ae_eq_comp hfm_ae), hmapS, hH_fib]
      with y h1 h2 h3 h4 hfm1 hfm2 h5 h6
    simp only [Function.comp_apply] at h2 hfm1
    change (c5aKoopman ν S hS (K_op f) : Y → ℂ) y = (K_op (c5aKoopman ν S hS f) : Y → ℂ) y
    rw [h1, h2, h3]
    change ∫ y', H (S y, y') * (f : Y → ℂ) y' ∂(κ (S y)) =
      ∫ y', H (y, y') * (c5aKoopman ν S hS f : Y → ℂ) y' ∂(κ' y)
    have hLHS : ∫ y', H (S y, y') * (f : Y → ℂ) y' ∂(κ (S y)) =
        ∫ y', H (S y, y') * fm y' ∂(κ (S y)) :=
      integral_congr_ae ((ae_iff.mpr hfm1).mono fun y' hy' => by dsimp only; rw [hy'])
    have hm_Sy : Measurable (fun y' : Y => H (S y, y') * fm y') :=
      (hHm.comp (measurable_const.prodMk measurable_id)).mul hfm_m
    rw [hLHS, h5, integral_map S.measurable.aemeasurable hm_Sy.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h4, hfm2, h6] with y' hy4 hyfm hy6
    simp only [Function.comp_apply] at hyfm
    rw [hy4, hyfm, hy6]
  have hcomm_Ssymm : c5aKoopman ν S.symm (hS.symm S) * K_op = K_op * c5aKoopman ν S.symm (hS.symm S) := by
    have hinv1 : c5aKoopman ν S.symm (hS.symm S) * c5aKoopman ν S hS = 1 := by
      refine ContinuousLinearMap.ext fun f => ?_; ext1
      filter_upwards [c5aKoopman_coeFn ν S.symm (hS.symm S) (c5aKoopman ν S hS f),
        (hS.symm S).quasiMeasurePreserving.ae_eq_comp (c5aKoopman_coeFn ν S hS f)] with y h1 h2
      simp only [Function.comp_apply] at h2
      change (c5aKoopman ν S.symm (hS.symm S) (c5aKoopman ν S hS f) : Y → ℂ) y = (f : Y → ℂ) y
      rw [h1, h2, S.apply_symm_apply]
    have hinv2 : c5aKoopman ν S hS * c5aKoopman ν S.symm (hS.symm S) = 1 := by
      refine ContinuousLinearMap.ext fun f => ?_; ext1
      filter_upwards [c5aKoopman_coeFn ν S hS (c5aKoopman ν S.symm (hS.symm S) f),
        hS.quasiMeasurePreserving.ae_eq_comp (c5aKoopman_coeFn ν S.symm (hS.symm S) f)] with y h1 h2
      simp only [Function.comp_apply] at h2
      change (c5aKoopman ν S hS (c5aKoopman ν S.symm (hS.symm S) f) : Y → ℂ) y = (f : Y → ℂ) y
      rw [h1, h2, S.symm_apply_apply]
    calc c5aKoopman ν S.symm (hS.symm S) * K_op
        = c5aKoopman ν S.symm (hS.symm S) * K_op * (c5aKoopman ν S hS * c5aKoopman ν S.symm (hS.symm S)) := by
          rw [hinv2, mul_one]
      _ = c5aKoopman ν S.symm (hS.symm S) * (K_op * c5aKoopman ν S hS) * c5aKoopman ν S.symm (hS.symm S) := by
          simp only [mul_assoc]
      _ = (c5aKoopman ν S.symm (hS.symm S) * c5aKoopman ν S hS) * K_op * c5aKoopman ν S.symm (hS.symm S) := by
          rw [← hcomm_S]; simp only [mul_assoc]
      _ = K_op * c5aKoopman ν S.symm (hS.symm S) := by rw [hinv1, one_mul]
  refine ⟨K_op, hK_coe, hK_ne0, hcomm_S, hcomm_Ssymm, ?_, ?_⟩
  · intro c hc M hM hcb
    refine ContinuousLinearMap.ext fun f => ?_; ext1
    filter_upwards [c5aMulOp_coeFn ν c (hc.mono A.le le_rfl) M hM hcb (K_op f),
      hK_coe f, hK_coe (c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb f),
      hfib_ae (c5aMulOp_coeFn ν c (hc.mono A.le le_rfl) M hM hcb f),
      c5a_condExpKernel_fiber_const ν A c hc] with y h1 h2 h3 h4 h5
    change (c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb (K_op f) : Y → ℂ) y =
      (K_op (c5aMulOp ν c (hc.mono A.le le_rfl) M hM hcb f) : Y → ℂ) y
    rw [h1, h2, h3, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h4, h5] with y' hy4 hy5
    rw [hy4, hy5]; ring
  · intro c hc M hM hcb
    ext1
    have hc2 : MemLp c 2 ν :=
      (memLp_top_of_bound (μ := ν) (hc.mono A.le le_rfl).aestronglyMeasurable M
        (Eventually.of_forall hcb)).mono_exponent le_top
    let cLp : Lp ℂ 2 ν := hc2.toLp c
    filter_upwards [hK_coe cLp, Lp.coeFn_zero ℂ 2 ν,
      hfib_ae hc2.coeFn_toLp,
      c5a_condExpKernel_fiber_const ν A c hc, hHmean] with y h1 h2 h3 h4 h5
    rw [h1, h2]
    have heq : ∫ y', H (y, y') * (cLp : Y → ℂ) y' ∂(κ' y) = (∫ y', H (y, y') ∂(κ' y)) * c y := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [h3, h4] with y' hy3 hy4
      rw [hy3, hy4]
    rw [heq, h5, zero_mul]; rfl

end ReturnTimes
