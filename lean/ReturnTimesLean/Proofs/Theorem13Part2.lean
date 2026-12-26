-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.MainObjects
public import ReturnTimesLean.Defs.Torus
public import ReturnTimesLean.Proofs.NilManifoldRealization
public import ReturnTimesLean.Proofs.IndependentChain
public import ReturnTimesLean.Proofs.SkewShiftHaar
public import ReturnTimesLean.Proofs.Uniformity
public import ReturnTimesLean.Proofs.Ergodic
public import ReturnTimesLean.Proofs.Torus
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Theorem 1.3(2) — Simultaneous optimality of Host–Kra orders at every stage

Statement and proof of Theorem 1.3(2) on the paper's real objects:
- non-circular cube-measure Host–Kra factors `Z_k(T)`;
- stage 1 explicitly realized as a skew shift `R_{d₁, α}` on `𝕋^{d₁}` with Haar measure `volume`;
- real Lie-group `q`-step nilmanifolds and nilsequences `IsNilsequenceOfStep q`;
- typed published input `HK05_CFH11_Display42` (`[CFH11, (10)]` / `[HK05, Lem. 4.3]`).

Note on quantifier order: this theorem proves the slightly stronger form in which later speed tuples
may even be chosen after the earlier systems and points (which immediately implies the printed
fixed-speed-tuple version). The paper's closing remark ("Thus no order `d_m` can be lowered for
even a single slot") is an immediate verbal consequence of the observables vanishing on `Z_{d_m-1}`
while their weighted product equals `1`.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory
open scoped ComplexConjugate

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private theorem continuous_skewShift (d : ℕ) (α : ℝ) : Continuous (skewShift d α) := by
  refine continuous_pi fun i => ?_
  by_cases hi : (i : ℕ) = 0
  · simp only [skewShift, hi, ↓reduceIte]
    exact (continuous_apply i).add continuous_const
  · simp only [skewShift, hi, ↓reduceIte]
    exact (continuous_apply i).add (continuous_apply _)

private noncomputable def skewShiftHomeo (d : ℕ) (α : ℝ) :
    (Fin d → UnitAddCircle) ≃ₜ (Fin d → UnitAddCircle) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (skewShift d α) (skew_shift_haar_proof d α).1)
    (continuous_skewShift d α)

private noncomputable def skewShiftEquiv (d : ℕ) (α : ℝ) :
    (Fin d → UnitAddCircle) ≃ᵐ (Fin d → UnitAddCircle) :=
  (skewShiftHomeo d α).toMeasurableEquiv

private theorem skewShiftEquiv_apply (d : ℕ) (α : ℝ) (x : Fin d → UnitAddCircle) :
    skewShiftEquiv d α x = skewShift d α x :=
  rfl

private theorem coe_skewShiftEquiv (d : ℕ) (α : ℝ) :
    (skewShiftEquiv d α : (Fin d → UnitAddCircle) → (Fin d → UnitAddCircle)) = skewShift d α :=
  funext fun _ => rfl

private noncomputable def skewProductEquiv (V : Finset ℕ) (β : ℕ → ℝ) :
    ((v : V) → Fin (v : ℕ) → UnitAddCircle) ≃ᵐ ((v : V) → Fin (v : ℕ) → UnitAddCircle) :=
  MeasurableEquiv.piCongrRight fun v => skewShiftEquiv (v : ℕ) (β v)

private theorem coe_skewProductEquiv (V : Finset ℕ) (β : ℕ → ℝ) :
    ⇑(skewProductEquiv V β) =
      fun (y : (v : V) → Fin (v : ℕ) → UnitAddCircle) (v : V) =>
        skewShift (v : ℕ) (β v) (y v) :=
  funext fun _ => funext fun _ => rfl

private theorem intIter_skewShiftEquiv (d : ℕ) (α : ℝ) (n : ℤ) (x : Fin d → UnitAddCircle) :
    intIter (skewShiftEquiv d α) n x = skewIter d α n x := by
  have h0 := (skew_shift_iterate_proof d α).1
  have hstep := (skew_shift_iterate_proof d α).2
  refine Int.induction_on n ?_ ?_ ?_
  · simp [intIter_zero, h0]
  · intro k ih
    have h1 : intIter (skewShiftEquiv d α) ((k : ℤ) + 1) x =
        skewShift d α (intIter (skewShiftEquiv d α) (k : ℤ) x) := by
      rw [add_comm (k : ℤ) 1, intIter_add, intIter_one, skewShiftEquiv_apply]
    rw [h1, ih, hstep]
  · intro k ih
    apply (skewShiftEquiv d α).injective
    have h1 : skewShiftEquiv d α (intIter (skewShiftEquiv d α) (-(k : ℤ) - 1) x) =
        intIter (skewShiftEquiv d α) (-(k : ℤ)) x := by
      rw [← intIter_one (skewShiftEquiv d α) (intIter _ _ _), ← intIter_add]
      exact congrArg (fun m => intIter (skewShiftEquiv d α) m x) (by omega)
    have h2 : skewShiftEquiv d α (skewIter d α (-(k : ℤ) - 1) x) =
        skewIter d α (-(k : ℤ)) x := by
      rw [skewShiftEquiv_apply, ← hstep (-(k : ℤ) - 1) x]
      exact congrArg (fun m => skewIter d α m x) (by omega)
    rw [h1, h2, ih]

private theorem intIter_skewProductEquiv (V : Finset ℕ) (β : ℕ → ℝ) (n : ℤ)
    (y : (v : V) → Fin (v : ℕ) → UnitAddCircle) (v : V) :
    intIter (skewProductEquiv V β) n y v = skewIter (v : ℕ) (β v) n (y v) := by
  rw [← intIter_skewShiftEquiv (v : ℕ) (β v) n (y v)]
  refine Int.induction_on n ?_ ?_ ?_
  · simp [intIter_zero]
  · intro k ih
    have h1 : intIter (skewProductEquiv V β) ((k : ℤ) + 1) y v =
        skewShiftEquiv (v : ℕ) (β v) (intIter (skewProductEquiv V β) (k : ℤ) y v) := by
      rw [add_comm (k : ℤ) 1, intIter_add, intIter_one]
      rfl
    have h2 : intIter (skewShiftEquiv (v : ℕ) (β v)) ((k : ℤ) + 1) (y v) =
        skewShiftEquiv (v : ℕ) (β v) (intIter (skewShiftEquiv (v : ℕ) (β v)) (k : ℤ) (y v)) := by
      rw [add_comm (k : ℤ) 1, intIter_add, intIter_one]
    rw [h1, h2, ih]
  · intro k ih
    apply (skewShiftEquiv (v : ℕ) (β v)).injective
    have h1 : skewShiftEquiv (v : ℕ) (β v)
          (intIter (skewProductEquiv V β) (-(k : ℤ) - 1) y v) =
        intIter (skewProductEquiv V β) (-(k : ℤ)) y v := by
      change (skewProductEquiv V β (intIter (skewProductEquiv V β) (-(k : ℤ) - 1) y)) v = _
      rw [← intIter_one (skewProductEquiv V β) (intIter _ _ _), ← intIter_add]
      exact congrArg (fun m => intIter (skewProductEquiv V β) m y v) (by omega)
    have h2 : skewShiftEquiv (v : ℕ) (β v)
          (intIter (skewShiftEquiv (v : ℕ) (β v)) (-(k : ℤ) - 1) (y v)) =
        intIter (skewShiftEquiv (v : ℕ) (β v)) (-(k : ℤ)) (y v) := by
      rw [← intIter_one (skewShiftEquiv (v : ℕ) (β v)) (intIter _ _ _), ← intIter_add]
      exact congrArg (fun m => intIter (skewShiftEquiv (v : ℕ) (β v)) m (y v)) (by omega)
    rw [h1, h2, ih]

private theorem measurePreserving_skewProductEquiv (V : Finset ℕ) (β : ℕ → ℝ) :
    MeasurePreserving (skewProductEquiv V β) volume volume := by
  rw [coe_skewProductEquiv]
  exact volume_preserving_pi fun (v : V) => (skew_shift_haar_proof (v : ℕ) (β v)).2

private theorem ratFree_singleton_of_irrational (d : ℕ) {α : ℝ} (hα : Irrational α) :
    ratFree (fun _ => α) (fun v => v ∈ ({d} : Finset ℕ)) := by
  intro t w c ht hw hact hsum
  let i₀ : t := ⟨ht.choose, ht.choose_spec⟩
  have huniq : ∀ i : t, i = i₀ := fun i =>
    Subtype.ext ((Finset.mem_singleton.mp (hact i)).trans (Finset.mem_singleton.mp (hact i₀)).symm)
  have hsingle : (∑ i : t, (w i : ℝ) * α) = (w i₀ : ℝ) * α :=
    Finset.sum_eq_single i₀ (fun i _ hi => absurd (huniq i) hi)
      (fun hi₀ => absurd (Finset.mem_univ i₀) hi₀)
  rw [hsingle] at hsum
  have hw0 : (w i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hw i₀)
  apply hα
  refine ⟨c / w i₀, ?_⟩
  rw [Rat.cast_div, ← hsum, mul_div_cancel_left₀ α hw0]

private theorem ergodic_skewShiftEquiv (d : ℕ) {α : ℝ} (hα : Irrational α) :
    Ergodic (skewShiftEquiv d α) volume := by
  let V : Finset ℕ := {d}
  let π : V → Type := fun v => Fin (v : ℕ) → UnitAddCircle
  let e : ((v : V) → π v) ≃ᵐ (Fin d → UnitAddCircle) := MeasurableEquiv.piUnique π
  have hmp : MeasurePreserving e volume volume := volume_preserving_piUnique π
  have hβ : ratFree (fun _ => α) (fun v => v ∈ V) := ratFree_singleton_of_irrational d hα
  have herg : Ergodic (skewProductEquiv V (fun _ => α)) volume := by
    rw [coe_skewProductEquiv]
    exact skew_product_ergodic_proof V (fun _ => α) hβ
  exact hmp.ergodic_of_ergodic_semiconj herg (skewShiftEquiv d α).measurable fun _ => rfl

private theorem uniformityPower_comp_equiv
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)
    (SY : ℤ → Y → Y) (SX : ℤ → X → X)
    (hcomm : ∀ h y, e (SY h y) = SX h (e y)) :
    ∀ (r : ℕ) (f : X → ℂ),
      uniformityPower ν SY r (f ∘ e) = uniformityPower μ SX r f
  | 0, _ => rfl
  | 1, f => by
    suffices h :
        eLpNorm (ν[f ∘ e | MeasurableSpace.invariants (SY 1)]) 2 ν =
          eLpNorm (μ[f | MeasurableSpace.invariants (SX 1)]) 2 μ by
      change (eLpNorm (ν[f ∘ e | MeasurableSpace.invariants (SY 1)]) 2 ν).toReal ^ 2 =
        (eLpNorm (μ[f | MeasurableSpace.invariants (SX 1)]) 2 μ).toReal ^ 2
      rw [h]
    by_cases hf : Integrable f μ
    · have hfe : Integrable (f ∘ e) ν :=
        (he.integrable_comp_emb e.measurableEmbedding).mpr hf
      have hg_int : Integrable ((μ[f | MeasurableSpace.invariants (SX 1)]) ∘ e) ν :=
        (he.integrable_comp_emb e.measurableEmbedding).mpr integrable_condExp
      have he_m :
          @Measurable Y X (MeasurableSpace.invariants (SY 1))
            (MeasurableSpace.invariants (SX 1)) e :=
        MeasurableSpace.measurable_invariants_of_semiconj e.measurable (hcomm 1)
      have hes_semi : Function.Semiconj e.symm (SX 1) (SY 1) := by
        intro x
        apply e.injective
        rw [hcomm 1, e.apply_symm_apply, e.apply_symm_apply]
      have hes_m :
          @Measurable X Y (MeasurableSpace.invariants (SX 1))
            (MeasurableSpace.invariants (SY 1)) e.symm :=
        MeasurableSpace.measurable_invariants_of_semiconj e.symm.measurable hes_semi
      have hsm : StronglyMeasurable[MeasurableSpace.invariants (SX 1)]
          (μ[f | MeasurableSpace.invariants (SX 1)]) :=
        stronglyMeasurable_condExp
      have h_ae :
          (μ[f | MeasurableSpace.invariants (SX 1)]) ∘ e =ᵐ[ν]
            ν[f ∘ e | MeasurableSpace.invariants (SY 1)] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le (SY 1))
          hfe (fun _ _ _ => hg_int.integrableOn) (fun s hs _ => ?_)
          (hsm.comp_measurable he_m).aestronglyMeasurable
        let t : Set X := e.symm ⁻¹' s
        have ht : MeasurableSet[MeasurableSpace.invariants (SX 1)] t := hes_m hs
        have hst : s = e ⁻¹' t := by
          ext y
          simp [t]
        rw [hst]
        change ∫ y in e ⁻¹' t, (μ[f | MeasurableSpace.invariants (SX 1)]) (e y) ∂ν =
          ∫ y in e ⁻¹' t, f (e y) ∂ν
        rw [he.setIntegral_preimage_emb e.measurableEmbedding
              (μ[f | MeasurableSpace.invariants (SX 1)]) t,
            he.setIntegral_preimage_emb e.measurableEmbedding f t,
            setIntegral_condExp (MeasurableSpace.invariants_le (SX 1)) hf ht]
      rw [← eLpNorm_congr_ae h_ae]
      exact eLpNorm_comp_measurePreserving integrable_condExp.aestronglyMeasurable he
    · have hfe : ¬Integrable (f ∘ e) ν := fun h =>
        hf ((he.integrable_comp_emb e.measurableEmbedding).mp h)
      rw [condExp_of_not_integrable hf, condExp_of_not_integrable hfe, eLpNorm_zero, eLpNorm_zero]
  | l + 2, f => by
    have hstep : ∀ h : ℤ,
        uniformityPower ν SY (l + 1) (fun y => (f ∘ e) (SY h y) * conj ((f ∘ e) y)) =
          uniformityPower μ SX (l + 1) (fun x => f (SX h x) * conj (f x)) := by
      intro h
      have hfun :
          (fun y => (f ∘ e) (SY h y) * conj ((f ∘ e) y)) =
            (fun x => f (SX h x) * conj (f x)) ∘ e := by
        funext y
        simp [Function.comp_apply, hcomm h y]
      rw [hfun]
      exact uniformityPower_comp_equiv e he SY SX hcomm (l + 1) _
    change Filter.limsup (fun H : ℕ =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower ν SY (l + 1) (fun y => (f ∘ e) (SY h y) * conj ((f ∘ e) y))) /
          (2 * (H : ℝ) + 1)) Filter.atTop =
      Filter.limsup (fun H : ℕ =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower μ SX (l + 1) (fun x => f (SX h x) * conj (f x))) /
          (2 * (H : ℝ) + 1)) Filter.atTop
    simp_rw [hstep]

private theorem measurable_lastCoord (d : ℕ) :
    Measurable (@lastCoord d) := by
  unfold lastCoord
  by_cases h : 0 < d
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

private theorem norm_fourier_apply (m : ℤ) (z : UnitAddCircle) :
    ‖fourier m z‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private noncomputable def blockChar (V : Finset ℕ) (m : ℕ → ℤ)
    (y : (v : V) → Fin (v : ℕ) → UnitAddCircle) : ℂ :=
  ∏ v : V, fourier (m (v : ℕ)) (lastCoord (y v))

private theorem measurable_blockChar (V : Finset ℕ) (m : ℕ → ℤ) :
    Measurable (blockChar V m) := by
  unfold blockChar
  refine Finset.univ.measurable_prod fun v _ => ?_
  exact (fourier (m (v : ℕ))).measurable.comp
    ((measurable_lastCoord (v : ℕ)).comp (measurable_pi_apply v))

private theorem norm_blockChar (V : Finset ℕ) (m : ℕ → ℤ)
    (y : (v : V) → Fin (v : ℕ) → UnitAddCircle) :
    ‖blockChar V m y‖ = 1 := by
  unfold blockChar
  rw [norm_prod]
  simp

private theorem uniformityPower_blockChar
    (V : Finset ℕ) (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V))
    (d : ℕ) (hd : 0 < d) (hVpos : ∀ v ∈ V, 0 < v) (hVle : ∀ v ∈ V, v ≤ d)
    (hdV : d ∈ V) (m : ℕ → ℤ) (hmd : m d ≠ 0) :
    uniformityPower volume (intIter (skewProductEquiv V β)) d (blockChar V m) = 0 := by
  let k : (v : V) → Fin (v : ℕ) → ℤ :=
    fun v i => if i.val + 1 = (v : ℕ) then m (v : ℕ) else 0
  have hS : intIter (skewProductEquiv V β) =
      fun (h : ℤ) (x : (v : V) → Fin (v : ℕ) → UnitAddCircle) (v : V) =>
        skewIter (v : ℕ) (β v) h (x v) := by
    funext h x v
    exact intIter_skewProductEquiv V β h x v
  have hf : blockChar V m =
      fun x : (v : V) → Fin (v : ℕ) → UnitAddCircle =>
        ∏ v : V, ∏ i : Fin (v : ℕ), fourier (k v i) (x v i) := by
    funext x
    unfold blockChar
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv : 0 < (v : ℕ) := hVpos (v : ℕ) v.2
    let itop : Fin (v : ℕ) := ⟨(v : ℕ) - 1, Nat.sub_lt hv Nat.one_pos⟩
    have hlast : lastCoord (x v) = x v itop := dite_eq_left hv
    have hprod : (∏ i : Fin (v : ℕ), fourier (k v i) (x v i)) =
        fourier (k v itop) (x v itop) := by
      refine Finset.prod_eq_single itop (fun i _ hi => ?_)
        (fun hitop => absurd (Finset.mem_univ itop) hitop)
      have hne : i.val + 1 ≠ (v : ℕ) := by
        intro heq
        apply hi
        ext
        dsimp only [itop]
        omega
      dsimp only [k]
      rw [ite_eq_right hne, fourier_zero]
    have hktop : k v itop = m (v : ℕ) := by
      dsimp only [k, itop]
      rw [ite_eq_left (by omega)]
    rw [hprod, hktop, hlast]
  have hmax : ∀ (v : V) (i : Fin (v : ℕ)), d ≤ i.val → k v i = 0 := by
    intro v i hdi
    have hvle : (v : ℕ) ≤ d := hVle (v : ℕ) v.2
    have hilt : i.val < (v : ℕ) := i.isLt
    omega
  have hocc : ∃ (v : V) (i : Fin (v : ℕ)), i.val + 1 = d ∧ k v i ≠ 0 := by
    let v₀ : V := ⟨d, hdV⟩
    let i₀ : Fin (v₀ : ℕ) := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    refine ⟨v₀, i₀, by dsimp only [i₀]; omega, ?_⟩
    have hk₀ : k v₀ i₀ = m d := by
      dsimp only [k, v₀, i₀]
      rw [ite_eq_left (by omega)]
    rw [hk₀]
    exact hmd
  rw [hS, hf]
  exact skew_character_uniformity_proof V β hβ d hd k hmax hocc

private theorem condExp_blockChar_ae_zero
    (hHK : HK05_CFH11_Display42)
    (V : Finset ℕ) (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V))
    (d : ℕ) (hd : 0 < d) (hVpos : ∀ v ∈ V, 0 < v) (hVle : ∀ v ∈ V, v ≤ d)
    (hdV : d ∈ V) (m : ℕ → ℤ) (hmd : m d ≠ 0) :
    (volume : Measure ((v : V) → Fin (v : ℕ) → UnitAddCircle))[blockChar V m |
      hostKraFactor (volume : Measure ((v : V) → Fin (v : ℕ) → UnitAddCircle))
        (skewProductEquiv V β) (d - 1)] =ᵐ[volume] 0 := by
  let X := (v : V) → Fin (v : ℕ) → UnitAddCircle
  have hmem : MemLp (blockChar V m) ⊤ (volume : Measure X) :=
    memLp_top_of_bound (measurable_blockChar V m).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => (norm_blockChar V m y).le)
  have hunif :
      uniformityPower (volume : Measure X) (intIter (skewProductEquiv V β))
        ((d - 1) + 1) (blockChar V m) = 0 := by
    rw [Nat.sub_add_cancel hd]
    exact uniformityPower_blockChar V β hβ d hd hVpos hVle hdV m hmd
  exact (hHK X (volume : Measure X) (skewProductEquiv V β)
    (measurePreserving_skewProductEquiv V β) (d - 1) (blockChar V m) hmem).mp hunif

private theorem condExp_singleChar_ae_zero
    (hHK : HK05_CFH11_Display42)
    (d : ℕ) (hd : 0 < d) {α : ℝ} (hα : Irrational α) (m : ℤ) (hm : m ≠ 0) :
    (volume : Measure (Fin d → UnitAddCircle))[fun x => fourier m (lastCoord x) |
      hostKraFactor (volume : Measure (Fin d → UnitAddCircle)) (skewShiftEquiv d α) (d - 1)]
      =ᵐ[volume] 0 := by
  let X := Fin d → UnitAddCircle
  let f : X → ℂ := fun x => fourier m (lastCoord x)
  have hf_meas : Measurable f := (fourier m).measurable.comp (measurable_lastCoord d)
  have hmem : MemLp f ⊤ (volume : Measure X) :=
    memLp_top_of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_fourier_apply m (lastCoord x)).le)
  let V : Finset ℕ := {d}
  let π : V → Type := fun v => Fin (v : ℕ) → UnitAddCircle
  let e : ((v : V) → π v) ≃ᵐ X := MeasurableEquiv.piUnique π
  have hmp_e : MeasurePreserving e volume volume := volume_preserving_piUnique π
  have hcomm : ∀ (h : ℤ) (y : (v : V) → π v),
      e (intIter (skewProductEquiv V (fun _ => α)) h y) =
        intIter (skewShiftEquiv d α) h (e y) := by
    intro h y
    change intIter (skewProductEquiv V (fun _ => α)) h y default =
      intIter (skewShiftEquiv d α) h (y default)
    rw [intIter_skewProductEquiv, intIter_skewShiftEquiv]
    rfl
  have hfe : f ∘ e = blockChar V (fun _ => m) := by
    funext y
    unfold blockChar
    rw [Fintype.prod_unique]
    rfl
  have hβ : ratFree (fun _ => α) (fun v => v ∈ V) := ratFree_singleton_of_irrational d hα
  have hVpos : ∀ v ∈ V, 0 < v := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact hd
  have hVle : ∀ v ∈ V, v ≤ d := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
  have hdV : d ∈ V := Finset.mem_singleton_self d
  have hunif :
      uniformityPower (volume : Measure X) (intIter (skewShiftEquiv d α)) ((d - 1) + 1) f = 0 := by
    rw [Nat.sub_add_cancel hd,
      ← uniformityPower_comp_equiv e hmp_e (intIter (skewProductEquiv V (fun _ => α)))
        (intIter (skewShiftEquiv d α)) hcomm d f,
      hfe]
    exact uniformityPower_blockChar V (fun _ => α) hβ d hd hVpos hVle hdV (fun _ => m) hm
  have hmp_T : MeasurePreserving (skewShiftEquiv d α) volume volume := by
    rw [coe_skewShiftEquiv]
    exact (skew_shift_haar_proof d α).2
  exact (hHK X (volume : Measure X) (skewShiftEquiv d α) hmp_T (d - 1) f hmem).mp hunif

private theorem independentChain_to_sharpnessChain
    (hHK : HK05_CFH11_Display42) (q : ℕ) (ns : List ℕ)
    (hns : ∀ J ∈ ns, 0 < J) (w : ℤ → ℂ) (h : IndependentChain q ns w) :
    SharpnessChain q ns w := by
  induction ns generalizing w with
  | nil =>
    rcases h with ⟨Q, hQ, hprod⟩
    obtain ⟨hnil, hzero⟩ := poly_phase_isNilsequenceOfStep q Q hQ
    exact ⟨fun n => e (Q.eval (n : ℝ)), hnil, hzero, hprod⟩
  | cons J tail ih =>
    intro a ha ha0
    have hJ : 0 < J := hns J (by simp)
    have htail : ∀ J' ∈ tail, 0 < J' := fun J' hJ' => hns J' (by simp [hJ'])
    obtain ⟨V, β, l, hV, hdV, hl, hβ, hae⟩ := h a ha ha0
    let d : ℕ := J + (q + tail.sum)
    have hd : 0 < d := by
      dsimp only [d]
      omega
    have hVpos : ∀ v ∈ V, 0 < v := fun v hv => by
      have := (hV v hv).1
      omega
    have hVle : ∀ v ∈ V, v ≤ d := fun v hv => (hV v hv).2
    let X : Type := (v : V) → Fin (v : ℕ) → UnitAddCircle
    let T : X ≃ᵐ X := skewProductEquiv V β
    have hT_mp : MeasurePreserving T volume volume := measurePreserving_skewProductEquiv V β
    have hT_erg : Ergodic T volume := by
      dsimp only [T]
      rw [coe_skewProductEquiv]
      exact skew_product_ergodic_proof V β hβ
    let f : Fin J → X → ℂ := fun j => blockChar V (fun v => l v j)
    refine ⟨X, inferInstance, inferInstance, (volume : Measure X), inferInstance, T,
      hT_mp, hT_erg, f, ?_, ?_, ?_, ?_⟩
    · intro j
      exact measurable_blockChar V (fun v => l v j)
    · intro j y
      exact norm_blockChar V (fun v => l v j) y
    · intro j
      exact condExp_blockChar_ae_zero hHK V β hβ d hd hVpos hVle hdV (fun v => l v j) (hl j)
    · filter_upwards [hae] with y hy
      have heq :
          (fun n : ℤ => w n * ∏ j : Fin J, f j (intIter T (a j * n) y)) =
            (fun n : ℤ => w n * ∏ j : Fin J, ∏ v : V,
              fourier (l (v : ℕ) j) (lastCoord (skewIter (v : ℕ) (β v) (a j * n) (y v)))) := by
        funext n
        refine congrArg (fun z => w n * z) (Finset.prod_congr rfl fun j _ => ?_)
        dsimp only [f, blockChar, T]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [intIter_skewProductEquiv]
      rw [heq]
      exact ih htail _ hy

/-- Theorem 1.3(2) (simultaneous optimality at every stage and every speed tuple):
for `M ≥ 2` (`rest ≠ []`), `q ≥ 0`, block sizes `J₁, J₂, …, J_M ≥ 1`, and any distinct nonzero
speed tuple `a₁ : Fin J₁ → ℤ` (with later speed tuples quantified inside `SharpnessChain`),
there exist an irrational skew shift `T₁ = R_{d₁, α}` on `(𝕋^{d₁}, volume)` (`d₁ = J₁ + q +
∑_{r≥2} J_r - 1`) and measurable unimodular observables `f₁,j` with `𝔼(f₁,j | Z_{d₁-1}(T₁)) = 0`
such that for almost every `x₁ ∈ 𝕋^{d₁}`, `SharpnessChain q rest` holds (producing ergodic
invertible standard systems `(X_m, μ_m, T_m)` and unimodular observables with
`𝔼_{μ_m}(f_{m,j} | Z_{d_m-1}(T_m)) = 0` at every stage `m ≥ 2`, and a `q`-step nilsequence `u_n` —
a unimodular constant when `q = 0` — with `u_n ∏_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1` for all
`n ∈ ℤ`). -/
theorem theorem_1_3_part2_proof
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
  dsimp only
  let d₁ : ℕ := J₁ + (q + rest.sum) - 1
  let X₁ : Type := Fin d₁ → UnitAddCircle
  have hsum_pos : 0 < rest.sum := by
    cases rest with
    | nil => exact absurd rfl hM
    | cons J _ =>
      have hJ : 0 < J := hrest J (by simp)
      simp only [List.sum_cons]
      omega
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    omega
  obtain ⟨k₁, hk₁, hchain⟩ :=
    independent_chain_proof q J₁ rest hJ₁ hM hrest a₁ ha₁ ha₁0
  let α : ℝ := Real.sqrt 2
  have hα : Irrational α := irrational_sqrt_two
  let T₁ : X₁ ≃ᵐ X₁ := skewShiftEquiv d₁ α
  have hT₁_mp : MeasurePreserving T₁ volume volume := by
    dsimp only [T₁]
    rw [coe_skewShiftEquiv]
    exact (skew_shift_haar_proof d₁ α).2
  have hT₁_erg : Ergodic T₁ volume := ergodic_skewShiftEquiv d₁ hα
  let f₁ : Fin J₁ → X₁ → ℂ := fun j x => fourier (k₁ j) (lastCoord x)
  refine ⟨T₁, α, hα, fun _ => rfl, hT₁_mp, hT₁_erg, f₁, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (fourier (k₁ j)).measurable.comp (measurable_lastCoord d₁)
  · intro j x
    exact norm_fourier_apply (k₁ j) (lastCoord x)
  · intro j
    exact condExp_singleChar_ae_zero hHK d₁ hd₁ hα (k₁ j) (hk₁ j)
  · filter_upwards [hchain α hα] with x₁ hx₁
    have heq :
        (fun n : ℤ => ∏ j : Fin J₁, f₁ j (intIter T₁ (a₁ j * n) x₁)) =
          (fun n : ℤ => ∏ j : Fin J₁,
            fourier (k₁ j) (lastCoord (skewIter d₁ α (a₁ j * n) x₁))) := by
      funext n
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [f₁, T₁]
      rw [intIter_skewShiftEquiv]
    rw [heq]
    exact independentChain_to_sharpnessChain hHK q rest hrest _ hx₁

end ReturnTimes
