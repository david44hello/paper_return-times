-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact Metric Shift Coding and Two-Sided Natural Extension Descent

Provides the measure-theoretic coding and Rokhlin natural-extension descent machinery used in
the paper §§5.4 and 6.2:
1. `exists_compact_shift_coding_inv`: codes any countable family of bounded measurable observables
   on an arbitrary (possibly non-standard) invertible probability-preserving system `(X, μ, T)`
   into a compact metric two-sided shift `(K, ν, S)` (`S : K ≃ₜ K`) via a factor map `Φ : X → K`.
2. `exists_natural_extension_descent`: codes any countable family of bounded measurable observables
   on an arbitrary (possibly non-invertible, non-standard) probability-preserving system `(X, μ, T)`
   into a stationary compact metric two-sided natural extension `(K, ν, S)` (`S : K ≃ₜ K`) with
   a regular conditional probability descent from any Borel conull set `Ŷ ⊆ K` to a measurable
   conull set `X' ⊆ X` preserving all forward orbits `n ≥ 0`.
3. `uniformityPower_le_of_factor`: monotonicity of Host--Kra uniformity seminorms under any
   measure-preserving factor map between standard invertible systems (implying `Z_k`-orthogonality
   descends from any standard system to any standard factor!).
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexConjugate ENNReal

/-! ### Private helpers for `L^∞` bounds, truncation, and shift spaces -/

private lemma ae_norm_le_eLpNorm_toReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have hlt : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ := by
    rw [eLpNorm_exponent_top]
    exact hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← htop] at hx
  have h := ENNReal.toReal_mono hlt hx
  rwa [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _)] at h

private lemma eLpNorm_top_toReal_le_of_ae_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hfm : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    (eLpNorm f ⊤ μ).toReal ≤ C := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ := by
    rw [eLpNorm_exponent_top]
    exact hfm
  have hle : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
    rw [htop]
    refine essSup_le_of_ae_le (ENNReal.ofReal C) ?_
    filter_upwards [hb] with x hx
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal hx
  calc (eLpNorm f ⊤ μ).toReal
      ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = C := ENNReal.toReal_ofReal hC

private lemma exists_trunc_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : ℕ → X → ℂ) (hh : ∀ r, MemLp (h r) ⊤ μ) :
    ∃ g : ℕ → X → ℂ,
      (∀ r, Measurable (g r)) ∧
      (∀ r x, ‖g r x‖ ≤ (eLpNorm (h r) ⊤ μ).toReal) ∧
      (∀ r, g r =ᵐ[μ] h r) := by
  let M : ℕ → ℝ := fun r => (eLpNorm (h r) ⊤ μ).toReal
  let raw : ℕ → X → ℂ := fun r => (hh r).aestronglyMeasurable.mk (h r)
  have hraw_meas : ∀ r, Measurable (raw r) := fun r =>
    (hh r).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hraw_ae : ∀ r, h r =ᵐ[μ] raw r := fun r => (hh r).aestronglyMeasurable.ae_eq_mk
  let g : ℕ → X → ℂ := fun r x => if ‖raw r x‖ ≤ M r then raw r x else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro r
    exact Measurable.ite
      (measurableSet_le (continuous_norm.measurable.comp (hraw_meas r)) measurable_const)
      (hraw_meas r) measurable_const
  · intro r x
    dsimp only [g]
    split_ifs with hle
    · exact hle
    · rw [norm_zero]
      exact ENNReal.toReal_nonneg
  · intro r
    filter_upwards [hraw_ae r, ae_norm_le_eLpNorm_toReal (hh r)] with x hxeq hxb
    dsimp only [g, M]
    rw [← hxeq, if_pos hxb]

private abbrev ShiftFiber (M : ℕ → ℝ) : Type :=
  ∀ r : ℕ, Metric.closedBall (0 : ℂ) (M r)

private abbrev ShiftSpace (M : ℕ → ℝ) : Type :=
  ℤ → ShiftFiber M

private abbrev OneSidedShiftSpace (M : ℕ → ℝ) : Type :=
  ℕ → ShiftFiber M

private lemma measurePreserving_iterate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) : ∀ n : ℕ, MeasurePreserving (T^[n]) μ μ
  | 0 => MeasurePreserving.id μ
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (measurePreserving_iterate hT n).comp hT

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s m fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma probMeasure_eq_of_forall_integral_eq
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : ProbabilityMeasure E)
    (h : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂(μ₁ : Measure E) = ∫ x, f x ∂(μ₂ : Measure E)) :
    μ₁ = μ₂ := by
  have ht : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
      simpa [h f] using tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-! ### 1. Invertible compact metric shift coding -/

/-- **Invertible compact metric shift coding** (the paper §§5.5, 6.2):
given an arbitrary (possibly non-standard) invertible probability-preserving system `(X, μ, T)` and
a countable family of bounded complex observables `h : ℕ → X → ℂ` with `MemLp (h r) ⊤ μ`, there
exist a compact metric space `K` (`StandardBorelSpace K`), a homeomorphism `S : K ≃ₜ K`, an
`S`-invariant Borel probability measure `ν`, a measure-preserving factor map `Φ : X → K`
(`Φ ∘ T = S ∘ Φ`), and continuous functions `φ : ℕ → C(K, ℂ)` with `φ r ∘ Φ =ᵐ[μ] h r` and
`‖φ r ω‖ ≤ eLpNorm (h r) ⊤ μ` everywhere. -/
theorem exists_compact_shift_coding_inv
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (h : ℕ → X → ℂ) (hh : ∀ r, MemLp (h r) ⊤ μ) :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : StandardBorelSpace K)
      (ν : Measure K) (_ : IsProbabilityMeasure ν)
      (S : K ≃ₜ K),
      MeasurePreserving S ν ν ∧
      ∃ (Φ : X → K) (φ : ℕ → C(K, ℂ)),
        MeasurePreserving Φ μ ν ∧
        (∀ x, Φ (T x) = S (Φ x)) ∧
        (∀ r, ∀ᵐ x ∂μ, φ r (Φ x) = h r x) ∧
        (∀ r ω, ‖φ r ω‖ ≤ (eLpNorm (h r) ⊤ μ).toReal) := by
  let M : ℕ → ℝ := fun r => (eLpNorm (h r) ⊤ μ).toReal
  obtain ⟨g, hg_meas, hg_bound, hg_ae⟩ := exists_trunc_measurable h hh
  haveI : ∀ r : ℕ, CompactSpace (Metric.closedBall (0 : ℂ) (M r)) := fun r =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) (M r))
  haveI : ∀ r : ℕ, PolishSpace (Metric.closedBall (0 : ℂ) (M r)) := fun _ =>
    Metric.isClosed_closedBall.polishSpace
  let K : Type := ShiftSpace M
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  let S : K ≃ₜ K :=
    { toFun := fun ω n => ω (n + 1)
      invFun := fun ω n => ω (n - 1)
      left_inv := fun ω => by funext n; simp
      right_inv := fun ω => by funext n; simp
      continuous_toFun := continuous_pi fun n => continuous_apply (n + 1)
      continuous_invFun := continuous_pi fun n => continuous_apply (n - 1) }
  let Φ : X → K := fun x n r =>
    ⟨g r (intIter T n x), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hg_bound r _⟩
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun r => ?_
    exact ((hg_meas r).comp (measurable_intIter T n)).subtype_mk
  have hΦ_eq : ∀ x, Φ (T x) = S (Φ x) := by
    intro x
    funext n r
    apply Subtype.ext
    change g r (intIter T n (T x)) = g r (intIter T (n + 1) x)
    rw [← intIter_one T x, ← intIter_add]
  let ν : Measure K := μ.map Φ
  haveI : IsProbabilityMeasure ν := isProb_map hΦ_meas
  have hΦ_mp : MeasurePreserving Φ μ ν := ⟨hΦ_meas, rfl⟩
  have hS_mp : MeasurePreserving S ν ν := by
    refine ⟨S.continuous.measurable, ?_⟩
    change (μ.map Φ).map S = μ.map Φ
    rw [Measure.map_map S.continuous.measurable hΦ_meas]
    have hcomp : S ∘ Φ = Φ ∘ T := funext fun x => (hΦ_eq x).symm
    rw [hcomp, ← Measure.map_map hΦ_meas hT.measurable, hT.map_eq]
  let φ : ℕ → C(K, ℂ) := fun r =>
    ⟨fun ω => ((ω 0 r) : ℂ),
      continuous_subtype_val.comp ((continuous_apply r).comp (continuous_apply (0 : ℤ)))⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ν, inferInstance, S, hS_mp, Φ, φ, hΦ_mp, hΦ_eq, ?_, ?_⟩
  · intro r
    filter_upwards [hg_ae r] with x hx
    change g r (intIter T 0 x) = h r x
    rw [intIter_zero, hx]
  · intro r ω
    have hmem : ((ω 0 r) : ℂ) ∈ Metric.closedBall (0 : ℂ) (M r) := (ω 0 r).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem

/-! ### 2. Non-invertible compact shift coding & Rokhlin natural-extension descent -/

private lemma measure_compProd_fst_condKernel
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    ρ.fst.compProd ρ.condKernel = ρ :=
  (Measure.condKernel.instIsCondKernel ρ).disintegrate

/-- **Non-invertible compact shift coding & Rokhlin two-sided natural-extension descent**
(the paper §§5.4, 6.2):
given an arbitrary (possibly non-invertible, non-standard) probability-preserving system
`(X, μ, T)` and a countable family of bounded complex observables `h : ℕ → X → ℂ` with
`MemLp (h r) ⊤ μ`, there exist a compact metric two-sided shift `(K, ν, S)` (`S : K ≃ₜ K`),
continuous observables `φ : ℕ → C(K, ℂ)`, and a descent property: for ANY Borel conull set
`Ŷ ⊆ K` (`MeasurableSet Ŷ`, `ν Ŷ = 1`), there exists a measurable conull set `X' ⊆ X`
(`MeasurableSet X'`, `μ X' = 1`) such that every `x ∈ X'` admits a lift `ŷ ∈ Ŷ` matching all
forward orbits `φ r (S^n ŷ) = h r (T^[n] x)` for all `r, n : ℕ`. -/
theorem exists_natural_extension_descent
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (h : ℕ → X → ℂ) (hh : ∀ r, MemLp (h r) ⊤ μ) :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : StandardBorelSpace K)
      (ν : Measure K) (_ : IsProbabilityMeasure ν)
      (S : K ≃ₜ K),
      MeasurePreserving S ν ν ∧
      ∃ (φ : ℕ → C(K, ℂ)),
        (∀ r ω, ‖φ r ω‖ ≤ (eLpNorm (h r) ⊤ μ).toReal) ∧
        ∀ (Yhat : Set K), MeasurableSet Yhat → ν Yhat = 1 →
          ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
            ∀ x ∈ X', ∃ yhat ∈ Yhat,
              ∀ (r n : ℕ), φ r (intIter S.toMeasurableEquiv (n : ℤ) yhat) = h r (T^[n] x) := by
  let M : ℕ → ℝ := fun r => (eLpNorm (h r) ⊤ μ).toReal
  have hM_nonneg : ∀ r, 0 ≤ M r := fun _ => ENNReal.toReal_nonneg
  obtain ⟨g, hg_meas, hg_bound, hg_ae⟩ := exists_trunc_measurable h hh
  haveI : ∀ r : ℕ, CompactSpace (Metric.closedBall (0 : ℂ) (M r)) := fun r =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) (M r))
  haveI : ∀ r : ℕ, PolishSpace (Metric.closedBall (0 : ℂ) (M r)) := fun _ =>
    Metric.isClosed_closedBall.polishSpace
  haveI : ∀ r : ℕ, Nonempty (Metric.closedBall (0 : ℂ) (M r)) := fun r =>
    ⟨⟨0, by simp [M, hM_nonneg r]⟩⟩
  let K : Type := ShiftSpace M
  let Kp : Type := OneSidedShiftSpace M
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  letI : MetricSpace Kp := TopologicalSpace.metrizableSpaceMetric Kp
  -- Two-sided left shift `S : K ≃ₜ K`, one-sided shift `Sp : Kp → Kp`, and forward projection `πp`
  let S : K ≃ₜ K :=
    { toFun := fun ω n => ω (n + 1)
      invFun := fun ω n => ω (n - 1)
      left_inv := fun ω => by funext n; simp
      right_inv := fun ω => by funext n; simp
      continuous_toFun := continuous_pi fun n => continuous_apply (n + 1)
      continuous_invFun := continuous_pi fun n => continuous_apply (n - 1) }
  let Sp : Kp → Kp := fun ω n => ω (n + 1)
  have hSp_cont : Continuous Sp := continuous_pi fun n => continuous_apply (n + 1)
  have hSp_meas : Measurable Sp := hSp_cont.measurable
  let πp : K → Kp := fun ω n => ω (n : ℤ)
  have hπp_cont : Continuous πp := continuous_pi fun n => continuous_apply (n : ℤ)
  have hπp_meas : Measurable πp := hπp_cont.measurable
  -- One-sided coding map `Φp : X → Kp` and pushforward `νp`
  let Φp : X → Kp := fun x n r =>
    ⟨g r (T^[n] x), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hg_bound r _⟩
  have hΦp_meas : Measurable Φp := by
    refine measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun r => ?_
    exact ((hg_meas r).comp (hT.measurable.iterate n)).subtype_mk
  have hΦp_eq : ∀ x, Φp (T x) = Sp (Φp x) := by
    intro x
    funext n r
    apply Subtype.ext
    change g r (T^[n] (T x)) = g r (T^[n + 1] x)
    rw [← Function.iterate_succ_apply]
  let νp : Measure Kp := μ.map Φp
  haveI : IsProbabilityMeasure νp := isProb_map hΦp_meas
  have hSp_mp : MeasurePreserving Sp νp νp := by
    refine ⟨hSp_meas, ?_⟩
    change (μ.map Φp).map Sp = μ.map Φp
    rw [Measure.map_map hSp_meas hΦp_meas]
    have hcomp : Sp ∘ Φp = Φp ∘ T := funext fun x => (hΦp_eq x).symm
    rw [hcomp, ← Measure.map_map hΦp_meas hT.measurable, hT.map_eq]
  -- Krylov--Bogoliubov natural extension via shifted embeddings `ι k : Kp → K`
  let ι : ℕ → Kp → K := fun k ω n =>
    if 0 ≤ n + (k : ℤ) then ω (n + (k : ℤ)).toNat else ω 0
  have hι_cont : ∀ k, Continuous (ι k) := by
    intro k
    refine continuous_pi fun n => ?_
    dsimp only [ι]
    split_ifs
    · exact continuous_apply _
    · exact continuous_apply 0
  have hι_meas : ∀ k, Measurable (ι k) := fun k => (hι_cont k).measurable
  have hSp_iter : ∀ (k : ℕ) (ω : Kp) (j : ℕ), (Sp^[k] ω) j = ω (j + k) := by
    intro k
    induction k with
    | zero => intro ω j; simp
    | succ k ih =>
      intro ω j
      rw [Function.iterate_succ_apply']
      change (Sp^[k] ω) (j + 1) = ω (j + (k + 1))
      rw [ih]
      congr 1; omega
  have hπp_ι : ∀ k, πp ∘ ι k = Sp^[k] := by
    intro k
    funext ω j
    change ι k ω (j : ℤ) = (Sp^[k] ω) j
    dsimp only [ι]
    have hnn : (0 : ℤ) ≤ (j : ℤ) + (k : ℤ) := by positivity
    rw [if_pos hnn, hSp_iter]
    have hcast : ((j : ℤ) + (k : ℤ)).toNat = j + k := by
      rw [← Nat.cast_add, Int.toNat_natCast]
    rw [hcast]
  have hS_ι : ∀ k, (S : K → K) ∘ ι k = ι (k + 1) := by
    intro k
    funext ω n
    change ι k ω (n + 1) = ι (k + 1) ω n
    dsimp only [ι]
    have hadd : (n + 1) + (k : ℤ) = n + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hadd]
  let νk : ℕ → Measure K := fun k => νp.map (ι k)
  haveI : ∀ k, IsProbabilityMeasure (νk k) := fun k => isProb_map (hι_meas k)
  have hνk_proj : ∀ k, (νk k).map πp = νp := by
    intro k
    change (νp.map (ι k)).map πp = νp
    rw [Measure.map_map hπp_meas (hι_meas k), hπp_ι k, (measurePreserving_iterate hSp_mp k).map_eq]
  have hνk_shift : ∀ k, (νk k).map S = νk (k + 1) := by
    intro k
    change (νp.map (ι k)).map S = νp.map (ι (k + 1))
    rw [Measure.map_map S.continuous.measurable (hι_meas k), hS_ι k]
  let μavg : ℕ → Measure K := fun N =>
    (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (N + 1), νk k
  have hμavg_prob : ∀ N, IsProbabilityMeasure (μavg N) := by
    intro N
    constructor
    simp only [μavg, Measure.smul_apply, smul_eq_mul]
    rw [finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  have hμavg_proj : ∀ N, (μavg N).map πp = νp := by
    intro N
    ext A hA
    rw [Measure.map_apply hπp_meas hA]
    simp only [μavg, Measure.smul_apply, smul_eq_mul]
    rw [finset_sum_measure_apply]
    have hterm : ∀ k, νk k (πp ⁻¹' A) = νp A := by
      intro k
      rw [← Measure.map_apply hπp_meas hA, hνk_proj k]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  -- Telescoping bound on `∫ f ∘ S dμavg N - ∫ f dμavg N`
  have hdiff_tendsto : ∀ f : BoundedContinuousFunction K ℝ,
      Tendsto (fun N : ℕ => ∫ ω, f (S ω) ∂(μavg N) - ∫ ω, f ω ∂(μavg N)) atTop (𝓝 0) := by
    intro f
    have hint_f : ∀ k, Integrable (fun ω => f ω) (νk k) := fun k =>
      (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm ω)
    have hint_fS : ∀ k, Integrable (fun ω => f (S ω)) (νk k) := fun k =>
      (integrable_const ‖f‖).mono' (f.continuous.comp S.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm (S ω))
    have hEq : ∀ N : ℕ,
        ∫ ω, f (S ω) ∂(μavg N) - ∫ ω, f ω ∂(μavg N) =
          (((N : ℝ) + 1)⁻¹) * (∫ ω, f ω ∂(νk (N + 1)) - ∫ ω, f ω ∂(νk 0)) := by
      intro N
      have hto : ((((N + 1 : ℕ) : ℝ≥0∞)⁻¹)).toReal = ((N : ℝ) + 1)⁻¹ := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
      simp only [μavg, integral_smul_measure, smul_eq_mul, hto]
      rw [integral_finset_sum_measure _ _ (fun k _ => hint_fS k),
        integral_finset_sum_measure _ _ (fun k _ => hint_f k),
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      have hsh : ∀ k, ∫ ω, f (S ω) ∂(νk k) = ∫ ω, f ω ∂(νk (k + 1)) := by
        intro k
        rw [← hνk_shift k,
          integral_map S.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [hsh]
      exact Finset.sum_range_sub (fun k => ∫ ω, f ω ∂(νk k)) (N + 1)
    simp_rw [hEq]
    have hbd_int : ∀ k, ‖∫ ω, f ω ∂(νk k)‖ ≤ ‖f‖ := by
      intro k
      calc ‖∫ ω, f ω ∂(νk k)‖
          ≤ ∫ ω, ‖f ω‖ ∂(νk k) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, ‖f‖ ∂(νk k) :=
            integral_mono (hint_f k).norm (integrable_const _) (fun ω => f.norm_coe_le_norm ω)
        _ = ‖f‖ := by simp
    have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * (2 * ‖f‖)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [one_div] using h0
      simpa only [zero_mul] using hinv.mul_const (2 * ‖f‖)
    refine squeeze_zero_norm (fun N => ?_) hlim
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ ω, f ω ∂(νk (N + 1)) - ∫ ω, f ω ∂(νk 0)‖
        ≤ ‖∫ ω, f ω ∂(νk (N + 1))‖ + ‖∫ ω, f ω ∂(νk 0)‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbd_int _) (hbd_int _)
      _ = 2 * ‖f‖ := (two_mul _).symm
  -- Extract a weak-* cluster point `νp_lim` of `μavg` via Prokhorov on compact metric `K`
  let μs : ℕ → ProbabilityMeasure K := fun N => ⟨μavg N, hμavg_prob N⟩
  have htight :
      IsTightMeasureSet
        (((↑) : ProbabilityMeasure K → Measure K) '' (Set.univ : Set (ProbabilityMeasure K))) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ =>
      ⟨Set.univ, isCompact_univ, fun _ _ => by simp⟩
  have hcomp : IsCompact (closure (Set.univ : Set (ProbabilityMeasure K))) :=
    isCompact_closure_of_isTightMeasureSet htight
  rw [closure_univ] at hcomp
  obtain ⟨νlim, -, hνlim⟩ := hcomp (f := Filter.map μs atTop) (by simp)
  let l : Filter ℕ := atTop ⊓ Filter.comap μs (𝓝 νlim)
  have hl_ne : l.NeBot := by
    have hmap : Filter.map μs l = Filter.map μs atTop ⊓ 𝓝 νlim := Filter.push_pull μs atTop (𝓝 νlim)
    have hmap_ne : (Filter.map μs l).NeBot := by
      rw [hmap, inf_comm]
      exact hνlim
    exact Filter.NeBot.of_map hmap_ne
  have hl_tendsto : Tendsto μs l (𝓝 νlim) := tendsto_comap.mono_left inf_le_right
  have hl_le : l ≤ atTop := inf_le_left
  let ν : Measure K := (νlim : Measure K)
  haveI : IsProbabilityMeasure ν := νlim.prop
  -- Verify `S`-invariance `ν.map S = ν`
  have hS_inv : ν.map S = ν := by
    let νS : ProbabilityMeasure K := ⟨ν.map S, isProb_map S.continuous.measurable⟩
    have heq : νS = νlim := probMeasure_eq_of_forall_integral_eq νS νlim fun f => by
      let fS : BoundedContinuousFunction K ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun ω => f (S ω), f.continuous.comp S.continuous⟩ (2 * ‖f‖) fun x y => by
            calc dist (f (S x)) (f (S y))
                ≤ ‖f (S x)‖ + ‖f (S y)‖ := dist_le_norm_add_norm _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := (two_mul _).symm
      have h1 : Tendsto (fun N => ∫ ω, f ω ∂(μs N : Measure K)) l (𝓝 (∫ ω, f ω ∂ν)) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl_tendsto f
      have h2 : Tendsto (fun N => ∫ ω, f (S ω) ∂(μs N : Measure K)) l (𝓝 (∫ ω, f (S ω) ∂ν)) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl_tendsto fS
      have h3 : Tendsto (fun N => ∫ ω, f (S ω) ∂(μs N : Measure K) - ∫ ω, f ω ∂(μs N : Measure K))
          l (𝓝 0) :=
        (hdiff_tendsto f).mono_left hl_le
      have hsub : ∫ ω, f (S ω) ∂ν - ∫ ω, f ω ∂ν = 0 := tendsto_nhds_unique (h2.sub h1) h3
      have hmap_int : ∫ ω, f ω ∂(νS : Measure K) = ∫ ω, f (S ω) ∂ν :=
        integral_map S.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
      linarith
    exact congrArg (fun p : ProbabilityMeasure K => (p : Measure K)) heq
  have hS_mp : MeasurePreserving S ν ν := ⟨S.continuous.measurable, hS_inv⟩
  -- Verify forward marginal `ν.map πp = νp`
  have hν_proj : ν.map πp = νp := by
    let νπ : ProbabilityMeasure Kp := ⟨ν.map πp, isProb_map hπp_meas⟩
    let νp' : ProbabilityMeasure Kp := ⟨νp, inferInstance⟩
    have heq : νπ = νp' := probMeasure_eq_of_forall_integral_eq νπ νp' fun f => by
      let fπ : BoundedContinuousFunction K ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun ω => f (πp ω), f.continuous.comp hπp_cont⟩ (2 * ‖f‖) fun x y => by
            calc dist (f (πp x)) (f (πp y))
                ≤ ‖f (πp x)‖ + ‖f (πp y)‖ := dist_le_norm_add_norm _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := (two_mul _).symm
      have h1 : Tendsto (fun N => ∫ ω, f (πp ω) ∂(μs N : Measure K)) l (𝓝 (∫ ω, f (πp ω) ∂ν)) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl_tendsto fπ
      have hconst : ∀ N, ∫ ω, f (πp ω) ∂(μs N : Measure K) = ∫ y, f y ∂νp := by
        intro N
        change ∫ ω, f (πp ω) ∂(μavg N) = ∫ y, f y ∂νp
        rw [← hμavg_proj N, integral_map hπp_meas.aemeasurable f.continuous.aestronglyMeasurable]
      have h2 : Tendsto (fun N => ∫ ω, f (πp ω) ∂(μs N : Measure K)) l (𝓝 (∫ y, f y ∂νp)) := by
        simp_rw [hconst]
        exact tendsto_const_nhds
      have hmap_int : ∫ y, f y ∂(νπ : Measure Kp) = ∫ ω, f (πp ω) ∂ν :=
        integral_map hπp_meas.aemeasurable f.continuous.aestronglyMeasurable
      rw [hmap_int]
      exact tendsto_nhds_unique h1 h2
    exact congrArg (fun p : ProbabilityMeasure Kp => (p : Measure Kp)) heq
  -- Coordinate observables `φ r` and orbit action formula
  let φ : ℕ → C(K, ℂ) := fun r =>
    ⟨fun ω => ((ω 0 r) : ℂ),
      continuous_subtype_val.comp ((continuous_apply r).comp (continuous_apply (0 : ℤ)))⟩
  have hint_S : ∀ (n : ℕ) (ω : K) (m : ℤ),
      intIter S.toMeasurableEquiv (n : ℤ) ω m = ω (m + (n : ℤ)) := by
    intro n
    induction n with
    | zero => intro ω m; simp [intIter_zero]
    | succ n ih =>
      intro ω m
      have hcast : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by push_cast; ring
      calc intIter S.toMeasurableEquiv ((n + 1 : ℕ) : ℤ) ω m
          = intIter S.toMeasurableEquiv (1 + (n : ℤ)) ω m := by rw [hcast]
        _ = (S.toMeasurableEquiv (intIter S.toMeasurableEquiv (n : ℤ) ω)) m := by
            rw [intIter_add, intIter_one]
        _ = (S (intIter S.toMeasurableEquiv (n : ℤ) ω)) m := by simp
        _ = (intIter S.toMeasurableEquiv (n : ℤ) ω) (m + 1) := rfl
        _ = ω (m + 1 + (n : ℤ)) := ih ω (m + 1)
        _ = ω (m + ((n + 1 : ℕ) : ℤ)) := by congr 1; push_cast; ring
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ν, inferInstance, S, hS_mp, φ, ?_, ?_⟩
  · intro r ω
    have hmem : ((ω 0 r) : ℂ) ∈ Metric.closedBall (0 : ℂ) (M r) := (ω 0 r).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem
  · -- Regular conditional probability descent from `Yhat ⊆ K` to `X' ⊆ X`
    intro Yhat hYhat hνYhat
    let pairMap : K → Kp × K := fun ω => (πp ω, ω)
    have hpair_meas : Measurable pairMap := hπp_meas.prodMk measurable_id
    let ρ : Measure (Kp × K) := ν.map pairMap
    haveI : IsProbabilityMeasure ρ := isProb_map hpair_meas
    have hρ_fst : ρ.fst = νp := by
      change (ν.map pairMap).map Prod.fst = νp
      rw [Measure.map_map measurable_fst hpair_meas]
      exact hν_proj
    let E : Set (Kp × K) := {p : Kp × K | p.2 ∈ Yhat ∧ πp p.2 = p.1}
    have hE_meas : MeasurableSet E :=
      (hYhat.preimage measurable_snd).inter
        (isClosed_eq (hπp_cont.comp continuous_snd) continuous_fst).measurableSet
    have hρE : ρ E = 1 := by
      rw [Measure.map_apply hpair_meas hE_meas]
      have hpre : pairMap ⁻¹' E = Yhat := by
        ext ω
        simp [pairMap, E]
      rw [hpre, hνYhat]
    have hdis : ∫⁻ y, ρ.condKernel y (Prod.mk y ⁻¹' E) ∂νp = 1 := by
      rw [← hρ_fst, ← Measure.compProd_apply hE_meas, measure_compProd_fst_condKernel ρ, hρE]
    let q : Kp → ℝ≥0∞ := fun y => ρ.condKernel y (Prod.mk y ⁻¹' E)
    have hq_meas : Measurable q := Kernel.measurable_kernel_prodMk_left hE_meas
    have hq_le : ∀ y, q y ≤ 1 := fun y => prob_le_one
    let Yp : Set Kp := q ⁻¹' {1}
    have hYp_meas : MeasurableSet Yp := hq_meas (measurableSet_singleton 1)
    have hYp_prob : νp Yp = 1 := by
      have hdis_q : ∫⁻ y, q y ∂νp = 1 := hdis
      have hsub_zero : ∫⁻ y, (1 - q y) ∂νp = 0 := by
        rw [lintegral_sub hq_meas (by rw [hdis_q]; exact ENNReal.one_ne_top)
          (Filter.Eventually.of_forall hq_le)]
        simp [hdis_q]
      have hae_sub : (fun y => 1 - q y) =ᵐ[νp] 0 :=
        (lintegral_eq_zero_iff (measurable_const.sub hq_meas)).mp hsub_zero
      have hae_one : ∀ᵐ y ∂νp, y ∈ Yp := by
        filter_upwards [hae_sub] with y hy
        change q y = 1
        exact le_antisymm (hq_le y) (tsub_eq_zero_iff_le.mp hy)
      have hcompl : νp Ypᶜ = 0 := ae_iff.mp hae_one
      exact (prob_compl_eq_zero_iff hYp_meas).mp hcompl
    -- Collect the countable null set where `g r (T^[n] x) ≠ h r (T^[n] x)`
    have hnull_exists : ∀ r, ∃ N : Set X, {x | g r x ≠ h r x} ⊆ N ∧ MeasurableSet N ∧ μ N = 0 :=
      fun r => exists_measurable_superset_of_null (ae_iff.mp (hg_ae r))
    choose Nr hNr_sub hNr_meas hNr_null using hnull_exists
    let Nall : Set X := ⋃ (r : ℕ) (n : ℕ), (T^[n]) ⁻¹' Nr r
    have hNall_meas : MeasurableSet Nall :=
      MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
        (hT.measurable.iterate n) (hNr_meas r)
    have hNall_null : μ Nall = 0 :=
      measure_iUnion_null fun r => measure_iUnion_null fun n => by
        rw [(measurePreserving_iterate hT n).measure_preimage (hNr_meas r).nullMeasurableSet]
        exact hNr_null r
    let X' : Set X := (Φp ⁻¹' Yp) \ Nall
    refine ⟨X', (hΦp_meas hYp_meas).diff hNall_meas, ?_, ?_⟩
    · rw [measure_diff_null hNall_null, ← Measure.map_apply hΦp_meas hYp_meas]
      exact hYp_prob
    · intro x hx
      rcases hx with ⟨hxYp, hxN⟩
      have hq1 : ρ.condKernel (Φp x) (Prod.mk (Φp x) ⁻¹' E) = 1 := hxYp
      have hne : (Prod.mk (Φp x) ⁻¹' E).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hq1
        exact zero_ne_one hq1
      obtain ⟨yhat, hyhat⟩ := hne
      rcases hyhat with ⟨hyhat_in, hyhat_proj⟩
      refine ⟨yhat, hyhat_in, fun r n => ?_⟩
      change ((intIter S.toMeasurableEquiv (n : ℤ) yhat 0 r) : ℂ) = h r (T^[n] x)
      rw [hint_S n yhat 0, zero_add]
      have hcoord : yhat (n : ℤ) r = Φp x n r := by
        have := congrFun (congrFun hyhat_proj n) r
        exact this
      rw [hcoord]
      change g r (T^[n] x) = h r (T^[n] x)
      by_contra hneq
      apply hxN
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨n, hNr_sub r hneq⟩⟩

/-! ### 3. Factor monotonicity of Host--Kra uniformity seminorms -/

private lemma intIter_neg_one {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    intIter T (-1) x = T.symm x := by
  apply T.injective
  rw [T.apply_symm_apply, ← intIter_one T, ← intIter_add, add_neg_cancel, intIter_zero]

private lemma factor_intIter_comm {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    (T : X ≃ᵐ X) (S : K ≃ᵐ K) (Φ : X → K) (hΦeq : ∀ x, Φ (T x) = S (Φ x)) :
    ∀ (h : ℤ) (x : X), Φ (intIter T h x) = intIter S h (Φ x) := by
  have hΦsymm : ∀ x, Φ (T.symm x) = S.symm (Φ x) := by
    intro x
    apply S.injective
    rw [S.apply_symm_apply, ← hΦeq, T.apply_symm_apply]
  intro h
  refine Int.induction_on h ?_ ?_ ?_
  · intro x; simp [intIter_zero]
  · intro n ih x
    rw [intIter_add, intIter_add, intIter_one, intIter_one, ih, hΦeq]
  · intro n ih x
    rw [sub_eq_add_neg, intIter_add, intIter_add, intIter_neg_one, intIter_neg_one, ih, hΦsymm]

private lemma ae_norm_condExp_le {X : Type*} {m m0 : MeasurableSpace X}
    (hm : m ≤ m0) {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖(μ[f | m]) x‖ ≤ C := by
  let g : X → ℂ := μ[f | m]
  have hset : ∀ s, MeasurableSet[m] s → ‖∫ x in s, g x ∂μ‖ ≤ (μ s).toReal * C := by
    intro s hs
    rw [setIntegral_condExp hm hf hs]
    calc ‖∫ x in s, f x ∂μ‖
        ≤ ∫ x in s, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in s, C ∂μ :=
          integral_mono_ae hf.norm.integrableOn (integrable_const C).integrableOn
            (ae_restrict_of_ae hbound)
      _ = (μ s).toReal * C := by simp [setIntegral_const, Measure.real, smul_eq_mul]
  have hball_null : ∀ (z : ℂ) (ε : ℝ), 0 < ε → C + 2 * ε < ‖z‖ →
      μ (g ⁻¹' Metric.ball z ε) = 0 := by
    intro z ε hε hz
    let s : Set X := g ⁻¹' Metric.ball z ε
    have hs : MeasurableSet[m] s :=
      stronglyMeasurable_condExp.measurable Metric.isOpen_ball.measurableSet
    have hdiff_le : ‖∫ x in s, (g x - z) ∂μ‖ ≤ (μ s).toReal * ε := by
      calc ‖∫ x in s, (g x - z) ∂μ‖
          ≤ ∫ x in s, ‖g x - z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in s, ε ∂μ := by
            refine integral_mono_ae
              (integrable_condExp.sub (integrable_const z)).norm.integrableOn
              (integrable_const ε).integrableOn ?_
            filter_upwards [ae_restrict_mem (hm s hs)] with x hx
            exact le_of_lt (by simpa [s, Metric.mem_ball, dist_eq_norm] using hx)
        _ = (μ s).toReal * ε := by simp [setIntegral_const, Measure.real, smul_eq_mul]
    have hg_int : Integrable g μ := integrable_condExp
    have hgz_int : Integrable (fun x => g x - z) μ := hg_int.sub (integrable_const z)
    have hconst_eq : ∫ x in s, z ∂μ = (∫ x in s, g x ∂μ) - (∫ x in s, (g x - z) ∂μ) := by
      calc ∫ x in s, z ∂μ
          = ∫ x in s, (g x - (g x - z)) ∂μ := by congr 1; funext x; ring
        _ = (∫ x in s, g x ∂μ) - (∫ x in s, (g x - z) ∂μ) :=
            integral_sub hg_int.integrableOn hgz_int.integrableOn
    have hnorm_z : (μ s).toReal * ‖z‖ ≤ (μ s).toReal * (C + ε) := by
      calc (μ s).toReal * ‖z‖
          = ‖(μ s).toReal • z‖ := by
              rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        _ = ‖∫ x in s, z ∂μ‖ := by simp [setIntegral_const, Measure.real]
        _ = ‖(∫ x in s, g x ∂μ) - (∫ x in s, (g x - z) ∂μ)‖ := by rw [hconst_eq]
        _ ≤ ‖∫ x in s, g x ∂μ‖ + ‖∫ x in s, (g x - z) ∂μ‖ := norm_sub_le _ _
        _ ≤ (μ s).toReal * C + (μ s).toReal * ε := add_le_add (hset s hs) hdiff_le
        _ = (μ s).toReal * (C + ε) := by ring
    by_contra hne
    have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos hne (measure_ne_top μ s)
    have hle : ‖z‖ ≤ C + ε := le_of_mul_le_mul_left hnorm_z hpos
    linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  haveI : Countable D := hD_count.to_subtype
  have hcov : {x : X | ¬ ‖g x‖ ≤ C} ⊆
      ⋃ (z : D) (k : ℕ),
        if C + 2 * (1 / ((k : ℝ) + 1)) < ‖(z : ℂ)‖ then
          g ⁻¹' Metric.ball (z : ℂ) (1 / ((k : ℝ) + 1))
        else ∅ := by
    intro x hx
    have hgt : C < ‖g x‖ := not_le.mp hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (‖g x‖ - C) / 3 by linarith)
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨z, hz_ball, hzD⟩ :=
      hD_dense.inter_open_nonempty (Metric.ball (g x) ε) Metric.isOpen_ball
        ⟨g x, Metric.mem_ball_self hε⟩
    have hgx_ball : g x ∈ Metric.ball z ε := Metric.mem_ball_comm.mp hz_ball
    have hdist : ‖g x - z‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hgx_ball
    have hnorm_gx : ‖g x‖ ≤ ‖z‖ + ‖g x - z‖ := by
      simpa [sub_add_cancel] using norm_add_le z (g x - z)
    have hz_gt : C + 2 * ε < ‖z‖ := by linarith
    refine Set.mem_iUnion.mpr ⟨⟨z, hzD⟩, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
    rw [if_pos hz_gt]
    exact hgx_ball
  rw [ae_iff]
  refine measure_mono_null hcov ?_
  refine measure_iUnion_null fun z => measure_iUnion_null fun k => ?_
  split_ifs with hz
  · exact hball_null z (1 / ((k : ℝ) + 1)) (by positivity) hz
  · simp

private lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - ‖w‖ ^ 2 - 2 * ((z - w) * conj w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma eLpNorm_two_toReal_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h2 : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) := by
    rw [eLpNorm_eq_eLpNorm']
    all_goals first
      | (simp [eLpNorm', one_div]; done)
      | (exact hf.aestronglyMeasurable; done)
      | (positivity; done)
      | (norm_num; done)
  have hpow : ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ).toReal ^ ((2 : ℝ)⁻¹)) ^ 2 =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hpt : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = fun x => ENNReal.ofReal (‖f x‖ ^ 2) := by
    funext x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h2, ← ENNReal.toReal_rpow, hpow, hpt]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
    (hf.aestronglyMeasurable.norm.pow 2)).symm

private lemma exists_bdd_simple_approx {X : Type*} [m : MeasurableSpace X]
    {g : X → ℂ} (hg : StronglyMeasurable[m] g) {B : ℝ} (hB : 0 ≤ B) :
    ∃ t : ℕ → SimpleFunc X ℂ,
      (∀ n, StronglyMeasurable[m] (t n)) ∧
      (∀ n c, MeasurableSet[m] ((t n) ⁻¹' {c})) ∧
      (∀ n x, ‖t n x‖ ≤ B) ∧
      (∀ x, ‖g x‖ < B → Tendsto (fun n => t n x) atTop (𝓝 (g x))) := by
  rcases hg with ⟨s, hs⟩
  let trunc : ℂ → ℂ := fun z => if ‖z‖ ≤ B then z else 0
  refine ⟨fun n => (s n).map trunc, fun n => ((s n).map trunc).stronglyMeasurable,
    fun n c => ((s n).map trunc).measurableSet_fiber c, ?_, ?_⟩
  · intro n x
    have hmap : ((s n).map trunc) x = trunc (s n x) := by simp
    rw [hmap]
    dsimp only [trunc]
    split_ifs with hle
    · exact hle
    · rw [norm_zero]; exact hB
  · intro x hlt
    have hev : ∀ᶠ n in atTop, ((s n).map trunc) x = s n x := by
      filter_upwards [(hs x).norm.eventually (Iio_mem_nhds hlt)] with n hn
      have hmap : ((s n).map trunc) x = trunc (s n x) := by simp
      rw [hmap]
      dsimp only [trunc]
      exact if_pos (le_of_lt hn)
    exact (hs x).congr' (hev.mono fun _ h => h.symm)

private lemma simpleFunc_indicator_decomp {X : Type*} [m : MeasurableSpace X]
    (t : SimpleFunc X ℂ) (u : X → ℂ) :
    (fun x => u x * conj (t x)) =
      fun x => ∑ c ∈ t.range, (t ⁻¹' {c}).indicator (fun y => u y * conj c) x := by
  funext x
  rw [Finset.sum_eq_single (t x)]
  · simp
  · intro c _ hne
    simp [Set.indicator_of_notMem, hne.symm]
  · intro hnot
    exact absurd (t.mem_range_self x) hnot

private lemma integral_norm_sq_condExp_le {X : Type*} {m m0 : MeasurableSpace X}
    (hm : m ≤ m0) {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∫ x, ‖(μ[f | m]) x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let g : X → ℂ := μ[f | m]
  set C : ℝ := (eLpNorm f ⊤ μ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hf_int : Integrable f μ := hf.integrable le_top
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := ae_norm_le_eLpNorm_toReal hf
  have hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C := ae_norm_condExp_le hm hf_int hC hf_bdd
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_condExp.mono hm
  have hg_memLp : MemLp g ⊤ μ := memLp_top_of_bound hg_sm.aestronglyMeasurable C hg_bdd
  have hg_int : Integrable g μ := integrable_condExp
  -- Orthogonality `∫ (f - g) * conj g = 0` via bounded simple-function approximation of `g`
  obtain ⟨t, ht_sm, ht_fib, ht_bdd, ht_tendsto⟩ :=
    @exists_bdd_simple_approx X m g stronglyMeasurable_condExp (C + 1) (by linarith)
  have ht_orth : ∀ n : ℕ, ∫ x, (f x - g x) * conj (t n x) ∂μ = 0 := by
    intro n
    have hdecomp := @simpleFunc_indicator_decomp X m (t n) (fun x => f x - g x)
    rw [hdecomp, integral_finset_sum]
    · refine Finset.sum_eq_zero fun c _ => ?_
      have hA : MeasurableSet[m] ((t n) ⁻¹' {c}) := ht_fib n c
      have hse : ∫ y in (t n) ⁻¹' {c}, g y ∂μ = ∫ y in (t n) ⁻¹' {c}, f y ∂μ :=
        setIntegral_condExp hm hf_int hA
      rw [integral_indicator (hm _ hA), integral_mul_const,
        integral_sub hf_int.integrableOn hg_int.integrableOn, hse, sub_self, zero_mul]
    · intro c _
      have hA : MeasurableSet[m] ((t n) ⁻¹' {c}) := ht_fib n c
      have hfg_int : Integrable (fun y => f y - g y) μ := hf_int.sub hg_int
      exact (hfg_int.mul_const (conj c)).indicator (hm _ hA)
  have horth : ∫ x, (f x - g x) * conj (g x) ∂μ = 0 := by
    have hlim : Tendsto (fun n : ℕ => ∫ x, (f x - g x) * conj (t n x) ∂μ) atTop
        (𝓝 (∫ x, (f x - g x) * conj (g x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * C) * (C + 1)) ?_
        (integrable_const _) ?_ ?_
      · intro n
        exact (hf.aestronglyMeasurable.sub hg_sm.aestronglyMeasurable).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            ((ht_sm n).mono hm).aestronglyMeasurable)
      · intro n
        filter_upwards [hf_bdd, hg_bdd] with x hfx hgx
        rw [norm_mul, Complex.norm_conj]
        have hsub : ‖f x - g x‖ ≤ 2 * C := by
          calc ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add hfx hgx
            _ = 2 * C := (two_mul C).symm
        exact mul_le_mul hsub (ht_bdd n x) (norm_nonneg _) (by positivity)
      · filter_upwards [hg_bdd] with x hgx
        have hlt : ‖g x‖ < C + 1 := by linarith
        exact tendsto_const_nhds.mul
          (Complex.continuous_conj.continuousAt.tendsto.comp (ht_tendsto x hlt))
    simp_rw [ht_orth] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Expand `0 ≤ ∫ ‖f - g‖^2 = ∫ ‖f‖^2 - ∫ ‖g‖^2 - 2 Re ∫ (f - g) conj g`
  have hsq_f : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    refine (integrable_const (C ^ 2)).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hf_bdd] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hsq_g : Integrable (fun x => ‖g x‖ ^ 2) μ := by
    refine (integrable_const (C ^ 2)).mono' (hg_memLp.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hg_bdd] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hcross_int : Integrable (fun x => (f x - g x) * conj (g x)) μ := by
    refine (integrable_const (2 * C * C)).mono'
      ((hf.aestronglyMeasurable.sub hg_sm.aestronglyMeasurable).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hg_sm.aestronglyMeasurable)) ?_
    filter_upwards [hf_bdd, hg_bdd] with x hfx hgx
    rw [norm_mul, Complex.norm_conj]
    have hsub : ‖f x - g x‖ ≤ 2 * C := by
      calc ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add hfx hgx
        _ = 2 * C := (two_mul C).symm
    exact mul_le_mul hsub hgx (norm_nonneg _) (by positivity)
  have hre_int : Integrable (fun x => ((f x - g x) * conj (g x)).re) μ :=
    Complex.reCLM.integrable_comp hcross_int
  have hre_zero : ∫ x, ((f x - g x) * conj (g x)).re ∂μ = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hcross_int
    change ∫ x, ((f x - g x) * conj (g x)).re ∂μ = (∫ x, (f x - g x) * conj (g x) ∂μ).re at hcomm
    rw [hcomm, horth, Complex.zero_re]
  have hnonneg : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ x, ‖f x - g x‖ ^ 2 ∂μ =
      (∫ x, ‖f x‖ ^ 2 ∂μ) - (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hpt : (fun x => ‖f x - g x‖ ^ 2) =
        fun x => (‖f x‖ ^ 2 - ‖g x‖ ^ 2) - 2 * ((f x - g x) * conj (g x)).re := by
      funext x; exact complex_norm_sub_sq (f x) (g x)
    have hsq_sub : Integrable (fun x => ‖f x‖ ^ 2 - ‖g x‖ ^ 2) μ := hsq_f.sub hsq_g
    have hre2_int : Integrable (fun x => 2 * ((f x - g x) * conj (g x)).re) μ :=
      hre_int.const_mul 2
    rw [hpt, integral_sub hsq_sub hre2_int,
      integral_sub hsq_f hsq_g, integral_const_mul, hre_zero, mul_zero, sub_zero]
  linarith

private lemma memLp_diff_observable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (h : ℤ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    MemLp (fun x => f (intIter T h x) * conj (f x)) ⊤ μ ∧
    (eLpNorm (fun x => f (intIter T h x) * conj (f x)) ⊤ μ).toReal ≤
      ((eLpNorm f ⊤ μ).toReal) ^ 2 := by
  set M : ℝ := (eLpNorm f ⊤ μ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hshift : MemLp (f ∘ intIter T h) ⊤ μ :=
    hf.comp_measurePreserving (measurePreserving_intIter T hT h)
  have hshift_bdd : ∀ᵐ x ∂μ, ‖f (intIter T h x)‖ ≤ M :=
    (measurePreserving_intIter T hT h).quasiMeasurePreserving.ae (ae_norm_le_eLpNorm_toReal hf)
  have hprod_bdd : ∀ᵐ x ∂μ, ‖f (intIter T h x) * conj (f x)‖ ≤ M ^ 2 := by
    filter_upwards [hshift_bdd, ae_norm_le_eLpNorm_toReal hf] with x h1 h2
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) hM
  have hprod_aesm : AEStronglyMeasurable (fun x => f (intIter T h x) * conj (f x)) μ :=
    hshift.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact ⟨memLp_top_of_bound hprod_aesm (M ^ 2) hprod_bdd,
    eLpNorm_top_toReal_le_of_ae_norm_le hprod_aesm (sq_nonneg M) hprod_bdd⟩

private lemma uniformityPower_nonneg_and_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    ∀ (l : ℕ) (f : X → ℂ), MemLp f ⊤ μ →
      0 ≤ uniformityPower μ (intIter T) l f ∧
      uniformityPower μ (intIter T) l f ≤ ((eLpNorm f ⊤ μ).toReal) ^ (2 ^ l) := by
  intro l
  induction l with
  | zero =>
    intro f _
    simp only [uniformityPower, pow_zero, pow_one]
    exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
  | succ l ih =>
    cases l with
    | zero =>
      intro f hf
      simp only [uniformityPower, pow_one]
      refine ⟨sq_nonneg _, ?_⟩
      let mT : SubSigma X :=
        ⟨MeasurableSpace.invariants (intIter T 1 : X → X), invariants_le_ambient _⟩
      set M : ℝ := (eLpNorm f ⊤ μ).toReal
      have hg_bdd : ∀ᵐ x ∂μ, ‖(μ[f | mT.ms]) x‖ ≤ M :=
        ae_norm_condExp_le mT.le (hf.integrable le_top) ENNReal.toReal_nonneg
          (ae_norm_le_eLpNorm_toReal hf)
      have hg_memLp : MemLp (μ[f | mT.ms]) ⊤ μ :=
        memLp_top_of_bound (stronglyMeasurable_condExp.mono mT.le).aestronglyMeasurable M hg_bdd
      change (eLpNorm (μ[f | mT.ms]) 2 μ).toReal ^ 2 ≤ M ^ 2
      rw [eLpNorm_two_toReal_sq hg_memLp]
      calc ∫ x, ‖(μ[f | mT.ms]) x‖ ^ 2 ∂μ
          ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_norm_sq_condExp_le mT.le hf
        _ ≤ ∫ _x, M ^ 2 ∂μ := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine (integrable_const (M ^ 2)).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
              filter_upwards [ae_norm_le_eLpNorm_toReal hf] with x hx
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) hx 2
            · filter_upwards [ae_norm_le_eLpNorm_toReal hf] with x hx
              exact pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = M ^ 2 := by simp
    | succ l =>
      intro f hf
      set M : ℝ := (eLpNorm f ⊤ μ).toReal
      have hM : 0 ≤ M := ENNReal.toReal_nonneg
      let u : ℕ → ℝ := fun H =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower μ (intIter T) (l + 1) (fun x => f (intIter T h x) * conj (f x))) /
          (2 * (H : ℝ) + 1)
      have hterm : ∀ h : ℤ,
          0 ≤ uniformityPower μ (intIter T) (l + 1) (fun x => f (intIter T h x) * conj (f x)) ∧
          uniformityPower μ (intIter T) (l + 1) (fun x => f (intIter T h x) * conj (f x)) ≤
            M ^ (2 ^ (l + 2)) := by
        intro h
        obtain ⟨hΔ_mem, hΔ_le⟩ := memLp_diff_observable T hT h hf
        obtain ⟨h0, hup⟩ := ih (fun x => f (intIter T h x) * conj (f x)) hΔ_mem
        refine ⟨h0, ?_⟩
        calc uniformityPower μ (intIter T) (l + 1) (fun x => f (intIter T h x) * conj (f x))
            ≤ ((eLpNorm (fun x => f (intIter T h x) * conj (f x)) ⊤ μ).toReal) ^ (2 ^ (l + 1)) :=
              hup
          _ ≤ (M ^ 2) ^ (2 ^ (l + 1)) := pow_le_pow_left₀ ENNReal.toReal_nonneg hΔ_le _
          _ = M ^ (2 ^ (l + 2)) := by rw [← pow_mul, ← pow_succ']
      have hu_nonneg : ∀ H : ℕ, 0 ≤ u H := fun H =>
        div_nonneg (Finset.sum_nonneg fun h _ => (hterm h).1) (by positivity)
      have hu_le : ∀ H : ℕ, u H ≤ M ^ (2 ^ (l + 2)) := by
        intro H
        have hcard : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = 2 * (H : ℝ) + 1 := by
          rw [Int.card_Icc]
          have h1 : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, Int.toNat_natCast]
          push_cast; ring
        have hpos : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
        dsimp only [u]
        rw [div_le_iff₀ hpos]
        calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              uniformityPower μ (intIter T) (l + 1) (fun x => f (intIter T h x) * conj (f x))
            ≤ ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), M ^ (2 ^ (l + 2)) :=
              Finset.sum_le_sum fun h _ => (hterm h).2
          _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) * M ^ (2 ^ (l + 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = M ^ (2 ^ (l + 2)) * (2 * (H : ℝ) + 1) := by rw [hcard, mul_comm]
      have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
        ⟨M ^ (2 ^ (l + 2)), Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_le)⟩
      have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
        ⟨0, fun b hb => by
          rcases (Filter.eventually_map.mp hb).exists with ⟨H, hH⟩
          exact (hu_nonneg H).trans hH⟩
      change 0 ≤ limsup u atTop ∧ limsup u atTop ≤ M ^ (2 ^ (l + 2))
      refine ⟨?_, ?_⟩
      · exact Filter.le_limsup_of_le hu_bdd fun b hb => by
          rcases hb.exists with ⟨H, hH⟩
          exact (hu_nonneg H).trans hH
      · exact Filter.limsup_le_of_le hu_cobdd (Filter.Eventually.of_forall hu_le)

/-- **Factor monotonicity of Host--Kra uniformity seminorms**:
for any measure-preserving factor map `Φ : (X, μ, T) → (K, ν, S)` between invertible probability-
preserving systems and any bounded `φ : K → ℂ`,
`uniformityPower ν (intIter S) l φ ≤ uniformityPower μ (intIter T) l (φ ∘ Φ)` for all `l : ℕ`.
In particular, if `μ[φ ∘ Φ | Z_d(T)] =ᵐ 0` on a standard system, then `ν[φ | Z_d(S)] =ᵐ 0` on any
standard factor `K` (via `hPub.hk05_display42`). -/
theorem uniformityPower_le_of_factor
    {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure K) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (S : K ≃ᵐ K) (hS : MeasurePreserving S ν ν)
    (Φ : X → K) (hΦ : MeasurePreserving Φ μ ν) (hΦeq : ∀ x, Φ (T x) = S (Φ x))
    (l : ℕ) (φ : K → ℂ) (hφ : MemLp φ ⊤ ν) :
    uniformityPower ν (intIter S) l φ ≤ uniformityPower μ (intIter T) l (φ ∘ Φ) := by
  induction l generalizing φ with
  | zero =>
    simp only [uniformityPower]
    exact le_rfl
  | succ l ih =>
    cases l with
    | zero =>
      simp only [uniformityPower]
      let mS : SubSigma K :=
        ⟨MeasurableSpace.invariants (intIter S 1 : K → K), invariants_le_ambient _⟩
      let mT : SubSigma X :=
        ⟨MeasurableSpace.invariants (intIter T 1 : X → X), invariants_le_ambient _⟩
      let mΦ : SubSigma X := SubSigma.comap Φ hΦ.measurable mS
      have hmΦ_le_mT : mΦ.ms ≤ mT.ms := by
        intro A hA
        rcases hA with ⟨B, ⟨hB_meas, hB_inv⟩, rfl⟩
        refine ⟨hΦ.measurable hB_meas, ?_⟩
        ext x
        simpa only [Set.mem_preimage, intIter_one, hΦeq] using Set.ext_iff.mp hB_inv (Φ x)
      have hφΦ : MemLp (φ ∘ Φ) ⊤ μ := hφ.comp_measurePreserving hΦ
      have hce_pull : (ν[φ | mS.ms]) ∘ Φ =ᵐ[μ] μ[φ ∘ Φ | mΦ.ms] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq mΦ.le (hφΦ.integrable le_top) ?_ ?_ ?_
        · intro s _ _
          have h1 : Integrable (ν[φ | mS.ms]) ν := integrable_condExp
          exact (memLp_one_iff_integrable.mp
            ((memLp_one_iff_integrable.mpr h1).comp_measurePreserving hΦ)).integrableOn
        · intro s hs _
          rcases hs with ⟨B, hB, rfl⟩
          have hB0 : MeasurableSet B := mS.le B hB
          rw [← integral_indicator (hΦ.measurable hB0), ← integral_indicator (hΦ.measurable hB0)]
          have h1 : (Φ ⁻¹' B).indicator ((ν[φ | mS.ms]) ∘ Φ) =
              fun x => B.indicator (ν[φ | mS.ms]) (Φ x) := by
            funext x; by_cases hx : Φ x ∈ B <;> simp [Set.indicator, hx]
          have h2 : (Φ ⁻¹' B).indicator (φ ∘ Φ) = fun x => B.indicator φ (Φ x) := by
            funext x; by_cases hx : Φ x ∈ B <;> simp [Set.indicator, hx]
          rw [h1, h2]
          have hsm1 : AEStronglyMeasurable (B.indicator (ν[φ | mS.ms])) (μ.map Φ) := by
            rw [hΦ.map_eq]
            exact (stronglyMeasurable_condExp.mono mS.le).aestronglyMeasurable.indicator hB0
          have hsm2 : AEStronglyMeasurable (B.indicator φ) (μ.map Φ) := by
            rw [hΦ.map_eq]
            exact hφ.aestronglyMeasurable.indicator hB0
          rw [← integral_map hΦ.measurable.aemeasurable hsm1,
            ← integral_map hΦ.measurable.aemeasurable hsm2,
            hΦ.map_eq, integral_indicator hB0, integral_indicator hB0]
          exact setIntegral_condExp mS.le (hφ.integrable le_top) hB
        · have hsmS : StronglyMeasurable[mS.ms] (ν[φ | mS.ms]) := stronglyMeasurable_condExp
          have hΦm : @Measurable X K mΦ.ms mS.ms Φ := fun _ hs => ⟨_, hs, rfl⟩
          exact (hsmS.comp_measurable hΦm).aestronglyMeasurable
      have htower : μ[μ[φ ∘ Φ | mT.ms] | mΦ.ms] =ᵐ[μ] μ[φ ∘ Φ | mΦ.ms] :=
        condExp_condExp_of_le hmΦ_le_mT mT.le
      have hce_mT_memLp : MemLp (μ[φ ∘ Φ | mT.ms]) ⊤ μ :=
        memLp_top_of_bound (stronglyMeasurable_condExp.mono mT.le).aestronglyMeasurable
          (eLpNorm (φ ∘ Φ) ⊤ μ).toReal
          (ae_norm_condExp_le mT.le (hφΦ.integrable le_top) ENNReal.toReal_nonneg
            (ae_norm_le_eLpNorm_toReal hφΦ))
      have hce_mΦ_memLp : MemLp (μ[μ[φ ∘ Φ | mT.ms] | mΦ.ms]) ⊤ μ :=
        memLp_top_of_bound (stronglyMeasurable_condExp.mono mΦ.le).aestronglyMeasurable
          (eLpNorm (μ[φ ∘ Φ | mT.ms]) ⊤ μ).toReal
          (ae_norm_condExp_le mΦ.le (hce_mT_memLp.integrable le_top) ENNReal.toReal_nonneg
            (ae_norm_le_eLpNorm_toReal hce_mT_memLp))
      have hnorm_eq : eLpNorm (ν[φ | mS.ms]) 2 ν = eLpNorm (μ[μ[φ ∘ Φ | mT.ms] | mΦ.ms]) 2 μ := by
        rw [← eLpNorm_comp_measurePreserving
          (stronglyMeasurable_condExp.mono mS.le).aestronglyMeasurable hΦ]
        exact eLpNorm_congr_ae (hce_pull.trans htower.symm)
      change (eLpNorm (ν[φ | mS.ms]) 2 ν).toReal ^ 2 ≤ (eLpNorm (μ[φ ∘ Φ | mT.ms]) 2 μ).toReal ^ 2
      rw [hnorm_eq, eLpNorm_two_toReal_sq hce_mΦ_memLp, eLpNorm_two_toReal_sq hce_mT_memLp]
      exact integral_norm_sq_condExp_le mΦ.le hce_mT_memLp
    | succ l =>
      let u : ℕ → ℝ := fun H =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower ν (intIter S) (l + 1) (fun y => φ (intIter S h y) * conj (φ y))) /
          (2 * (H : ℝ) + 1)
      let v : ℕ → ℝ := fun H =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower μ (intIter T) (l + 1)
            (fun x => (φ ∘ Φ) (intIter T h x) * conj ((φ ∘ Φ) x))) /
          (2 * (H : ℝ) + 1)
      have huv : ∀ H : ℕ, u H ≤ v H := by
        intro H
        dsimp only [u, v]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum fun h _ => ?_
        have hΔφ : MemLp (fun y => φ (intIter S h y) * conj (φ y)) ⊤ ν :=
          (memLp_diff_observable S hS h hφ).1
        have hcomp :
            (fun y => φ (intIter S h y) * conj (φ y)) ∘ Φ =
              fun x => (φ ∘ Φ) (intIter T h x) * conj ((φ ∘ Φ) x) := by
          funext x
          simp only [Function.comp_apply, factor_intIter_comm T S Φ hΦeq h x]
        rw [← hcomp]
        exact ih (fun y => φ (intIter S h y) * conj (φ y)) hΔφ
      have hu_nonneg : ∀ H : ℕ, 0 ≤ u H := fun H =>
        div_nonneg (Finset.sum_nonneg fun h _ =>
          (uniformityPower_nonneg_and_le S hS (l + 1) _ (memLp_diff_observable S hS h hφ).1).1)
          (by positivity)
      have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
        ⟨0, fun b hb => by
          rcases (Filter.eventually_map.mp hb).exists with ⟨H, hH⟩
          exact (hu_nonneg H).trans hH⟩
      have hφΦ : MemLp (φ ∘ Φ) ⊤ μ := hφ.comp_measurePreserving hΦ
      set M : ℝ := (eLpNorm (φ ∘ Φ) ⊤ μ).toReal
      have hv_le : ∀ H : ℕ, v H ≤ M ^ (2 ^ (l + 2)) := by
        intro H
        have hcard : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = 2 * (H : ℝ) + 1 := by
          rw [Int.card_Icc]
          have h1 : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, Int.toNat_natCast]
          push_cast; ring
        have hpos : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
        dsimp only [v]
        rw [div_le_iff₀ hpos]
        calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              uniformityPower μ (intIter T) (l + 1)
                (fun x => (φ ∘ Φ) (intIter T h x) * conj ((φ ∘ Φ) x))
            ≤ ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), M ^ (2 ^ (l + 2)) := by
              refine Finset.sum_le_sum fun h _ => ?_
              obtain ⟨hΔ_mem, hΔ_le⟩ := memLp_diff_observable T hT h hφΦ
              calc uniformityPower μ (intIter T) (l + 1)
                    (fun x => (φ ∘ Φ) (intIter T h x) * conj ((φ ∘ Φ) x))
                  ≤ ((eLpNorm (fun x => (φ ∘ Φ) (intIter T h x) * conj ((φ ∘ Φ) x)) ⊤ μ).toReal) ^
                      (2 ^ (l + 1)) :=
                    (uniformityPower_nonneg_and_le T hT (l + 1) _ hΔ_mem).2
                _ ≤ (M ^ 2) ^ (2 ^ (l + 1)) := pow_le_pow_left₀ ENNReal.toReal_nonneg hΔ_le _
                _ = M ^ (2 ^ (l + 2)) := by rw [← pow_mul, ← pow_succ']
          _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) * M ^ (2 ^ (l + 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = M ^ (2 ^ (l + 2)) * (2 * (H : ℝ) + 1) := by rw [hcard, mul_comm]
      have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v :=
        ⟨M ^ (2 ^ (l + 2)), Filter.eventually_map.mpr (Filter.Eventually.of_forall hv_le)⟩
      change limsup u atTop ≤ limsup v atTop
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall huv) hu_cobdd hv_bdd

end ReturnTimes
