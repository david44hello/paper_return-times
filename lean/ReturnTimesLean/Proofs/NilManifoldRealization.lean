-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.MainObjects
public import ReturnTimesLean.Defs.NilGroup
public import ReturnTimesLean.Defs.Torus
public import ReturnTimesLean.Defs.SkewPhase
public import ReturnTimesLean.Proofs.NilGroup
public import ReturnTimesLean.Proofs.SkewPhase
public import ReturnTimesLean.Proofs.Torus
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Compactness.Compact

/-!
# Nilmanifold realization of polynomial phases `e(Q(n))` (Section 6.1, end of proof of Theorem 6.2)

For `q ≥ 1`, endows the semidirect product `NilG q = ℝ^q ⋊_A ℤ` with its finite-dimensional real
Lie group structure (disconnected, locally `ℝ^q`), defines the discrete cocompact lattice
`NilGamma q = ℤ^q ⋊_A ℤ ≤ NilG q`, establishes the homeomorphism `NilG q ⧸ NilGamma q ≃ₜ 𝕋^q`
intertwining left translation by `((γ, 0, …, 0), 1)` with the skew shift `R_{q, γ}`, and deduces
that for every real polynomial `Q` of degree `≤ q`, the phase `n ↦ e(Q(n))` is a `q`-step
nilsequence (`IsNilsequenceOfStep q`, and a unimodular constant when `q = 0`).
-/

@[expose] public section

namespace ReturnTimes

open Polynomial Multiplicative Topology
open scoped Manifold ContDiff

/-! ### Helper lemmas for `e` and case `q = 0` -/

private theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private theorem poly_phase_zero (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n : ℤ, e (Q.eval (n : ℝ)) = c := by
  refine ⟨e (Q.coeff 0), norm_e (Q.coeff 0), fun n => ?_⟩
  have hQ' : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
  conv_lhs => rw [hQ', Polynomial.eval_C]

/-! ### Linear map and integer preservation for `skewAut` -/

private noncomputable def skewCLE (q : ℕ) : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { skewLinear q with
      map_smul' := fun c v => by
        funext i
        simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
          skewLinear_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private theorem skewCLE_apply (q : ℕ) (v : Fin q → ℝ) :
    (skewCLE q : (Fin q → ℝ) → (Fin q → ℝ)) v = skewLinear q v := rfl

private theorem skewCLE_symm_apply (q : ℕ) (v : Fin q → ℝ) :
    ((skewCLE q).symm : (Fin q → ℝ) → (Fin q → ℝ)) v = (skewLinear q).symm v := rfl

private theorem skewAut_apply_ofAdd (q : ℕ) (v : Fin q → ℝ) :
    toAdd (skewAut q (ofAdd v)) = skewLinear q v := rfl

private theorem skewAut_inv_apply_ofAdd (q : ℕ) (v : Fin q → ℝ) :
    toAdd ((skewAut q)⁻¹ (ofAdd v)) = (skewLinear q).symm v := rfl

private theorem skewAut_zpow_succ_ofAdd (q : ℕ) (k : ℤ) (v : Fin q → ℝ) :
    toAdd ((skewAut q ^ (k + 1)) (ofAdd v)) =
      skewLinear q (toAdd ((skewAut q ^ k) (ofAdd v))) := by
  have hk : k + 1 = 1 + k := by ring
  rw [hk, zpow_add, zpow_one, MulAut.mul_apply]
  rfl

private theorem skewAut_zpow_pred_ofAdd (q : ℕ) (k : ℤ) (v : Fin q → ℝ) :
    toAdd ((skewAut q ^ (k - 1)) (ofAdd v)) =
      (skewLinear q).symm (toAdd ((skewAut q ^ k) (ofAdd v))) := by
  have hk : k - 1 = (-1) + k := by ring
  rw [hk, zpow_add, zpow_neg_one, MulAut.mul_apply]
  rfl

private theorem skewAut_zpow_contDiff (q : ℕ) (k : ℤ) :
    ContDiff ℝ ∞ (fun v : Fin q → ℝ => toAdd ((skewAut q ^ k) (ofAdd v))) := by
  induction k using Int.induction_on with
  | zero =>
    exact contDiff_fun_id
  | succ n ih =>
    have hstep : (fun v : Fin q → ℝ => toAdd ((skewAut q ^ ((n : ℤ) + 1)) (ofAdd v))) =
        (skewCLE q : (Fin q → ℝ) → (Fin q → ℝ)) ∘
          (fun v : Fin q → ℝ => toAdd ((skewAut q ^ (n : ℤ)) (ofAdd v))) := by
      funext v
      exact skewAut_zpow_succ_ofAdd q (n : ℤ) v
    rw [hstep]
    exact (skewCLE q).contDiff.comp ih
  | pred n ih =>
    have hstep : (fun v : Fin q → ℝ => toAdd ((skewAut q ^ (-(n : ℤ) - 1)) (ofAdd v))) =
        ((skewCLE q).symm : (Fin q → ℝ) → (Fin q → ℝ)) ∘
          (fun v : Fin q → ℝ => toAdd ((skewAut q ^ (-(n : ℤ))) (ofAdd v))) := by
      funext v
      exact skewAut_zpow_pred_ofAdd q (-(n : ℤ)) v
    rw [hstep]
    exact (skewCLE q).symm.contDiff.comp ih

private def IsIntVec {q : ℕ} (v : Fin q → ℝ) : Prop :=
  ∀ i : Fin q, ∃ z : ℤ, v i = (z : ℝ)

private theorem isIntVec_zero (q : ℕ) : IsIntVec (0 : Fin q → ℝ) :=
  fun _ => ⟨0, by simp⟩

private theorem isIntVec_add {q : ℕ} {v w : Fin q → ℝ} (hv : IsIntVec v) (hw : IsIntVec w) :
    IsIntVec (v + w) := by
  intro i
  rcases hv i with ⟨z₁, hz₁⟩
  rcases hw i with ⟨z₂, hz₂⟩
  exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

private theorem isIntVec_neg {q : ℕ} {v : Fin q → ℝ} (hv : IsIntVec v) :
    IsIntVec (-v) := by
  intro i
  rcases hv i with ⟨z, hz⟩
  exact ⟨-z, by simp [hz]⟩

private theorem isIntVec_sub {q : ℕ} {v w : Fin q → ℝ} (hv : IsIntVec v) (hw : IsIntVec w) :
    IsIntVec (v - w) := by
  rw [sub_eq_add_neg]
  exact isIntVec_add hv (isIntVec_neg hw)

private theorem isIntVec_skewLinear {q : ℕ} {v : Fin q → ℝ} (hv : IsIntVec v) :
    IsIntVec (skewLinear q v) := by
  intro i
  rw [skewLinear_apply]
  split_ifs with h
  · rcases hv i with ⟨z, hz⟩
    exact ⟨z, by simp [hz]⟩
  · rcases hv i with ⟨z₁, hz₁⟩
    rcases hv ⟨i - 1, by have := i.isLt; omega⟩ with ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

private theorem isIntVec_skewLinear_symm {q : ℕ} {v : Fin q → ℝ} (hv : IsIntVec v) :
    IsIntVec ((skewLinear q).symm v) := by
  intro i
  rw [skewLinear_symm_apply]
  choose z hz using hv
  refine ⟨∑ r ∈ Finset.range (i + 1), (-1 : ℤ) ^ r * z ⟨i - r, by omega⟩, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < (i : ℕ) + 1 := Finset.mem_range.mp hr
  rw [hz ⟨i - r, by have := i.isLt; omega⟩]

private theorem isIntVec_skewAut_zpow {q : ℕ} (k : ℤ) {v : Fin q → ℝ} (hv : IsIntVec v) :
    IsIntVec (toAdd ((skewAut q ^ k) (ofAdd v))) := by
  induction k using Int.induction_on with
  | zero => simpa using hv
  | succ n ih =>
    rw [skewAut_zpow_succ_ofAdd]
    exact isIntVec_skewLinear ih
  | pred n ih =>
    rw [skewAut_zpow_pred_ofAdd]
    exact isIntVec_skewLinear_symm ih

private theorem isIntVec_skewAut_zpow_iff {q : ℕ} (k : ℤ) (v : Fin q → ℝ) :
    IsIntVec (toAdd ((skewAut q ^ k) (ofAdd v))) ↔ IsIntVec v := by
  refine ⟨fun h => ?_, isIntVec_skewAut_zpow k⟩
  have h' := isIntVec_skewAut_zpow (-k) h
  have hcancel : toAdd ((skewAut q ^ (-k)) (ofAdd (toAdd ((skewAut q ^ k) (ofAdd v))))) = v := by
    change toAdd (((skewAut q ^ (-k)) * (skewAut q ^ k)) (ofAdd v)) = v
    rw [← zpow_add, neg_add_cancel, zpow_zero, MulAut.one_apply]
    rfl
  rwa [hcancel] at h'

/-! ### Wrapper `NilGLie q` with Lie group structure -/

private structure NilGLie (q : ℕ) where
  val : NilG q

private def nilGLieEquiv (q : ℕ) : NilGLie q ≃ NilG q where
  toFun g := g.val
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (q : ℕ) : Group (NilGLie q) :=
  (nilGLieEquiv q).group

private noncomputable def nilGLieMulEquiv (q : ℕ) : NilGLie q ≃* NilG q :=
  (nilGLieEquiv q).mulEquiv

@[simp]
private theorem nilGLie_mul_val {q : ℕ} (a b : NilGLie q) : (a * b).val = a.val * b.val := rfl

@[simp]
private theorem nilGLie_one_val {q : ℕ} : (1 : NilGLie q).val = 1 := rfl

@[simp]
private theorem nilGLie_inv_val {q : ℕ} (a : NilGLie q) : (a⁻¹).val = a.val⁻¹ := rfl

@[simp]
private theorem nilGLie_zpow_val {q : ℕ} (a : NilGLie q) (n : ℤ) : (a ^ n).val = a.val ^ n :=
  map_zpow (nilGLieMulEquiv q) a n

private def nilGLieProdEquiv (q : ℕ) : NilGLie q ≃ (Fin q → ℝ) × ℤ where
  toFun g := (toAdd g.val.left, toAdd g.val.right)
  invFun p := ⟨⟨ofAdd p.1, ofAdd p.2⟩⟩
  left_inv g := by cases g with | mk g => cases g; rfl
  right_inv p := by cases p; rfl

private instance (q : ℕ) : TopologicalSpace (NilGLie q) :=
  TopologicalSpace.induced (nilGLieProdEquiv q) inferInstance

private def nilGLieHomeomorph (q : ℕ) : NilGLie q ≃ₜ (Fin q → ℝ) × ℤ :=
  Equiv.toHomeomorphOfIsInducing (nilGLieProdEquiv q) ⟨rfl⟩

private instance (q : ℕ) : T2Space (NilGLie q) :=
  (nilGLieHomeomorph q).symm.t2Space

private instance (q : ℕ) : SecondCountableTopology (NilGLie q) :=
  (nilGLieHomeomorph q).secondCountableTopology

/-! ### Charts and `LieGroup` instance on `NilGLie q` -/

private def sheetChart (q : ℕ) (k : ℤ) : OpenPartialHomeomorph (NilGLie q) (Fin q → ℝ) where
  toFun g := toAdd g.val.left
  invFun v := ⟨⟨ofAdd v, ofAdd k⟩⟩
  source := {g : NilGLie q | toAdd g.val.right = k}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨⟨l, r⟩⟩ (hr : toAdd r = k)
    have hr' : ofAdd k = r := by rw [← hr]; rfl
    simp [hr']
  right_inv' _ _ := rfl
  open_source := by
    have hcont : Continuous (fun g : NilGLie q => toAdd g.val.right) :=
      continuous_snd.comp (nilGLieHomeomorph q).continuous
    exact (isOpen_discrete ({k} : Set ℤ)).preimage hcont
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuous_fst.comp (nilGLieHomeomorph q).continuous).continuousOn
  continuousOn_invFun := by
    have hcont : Continuous (fun v : Fin q → ℝ => (⟨⟨ofAdd v, ofAdd k⟩⟩ : NilGLie q)) := by
      change Continuous (fun v : Fin q → ℝ => (nilGLieHomeomorph q).symm (v, k))
      exact (nilGLieHomeomorph q).symm.continuous.comp (Continuous.prodMk_left k)
    exact hcont.continuousOn

private noncomputable instance (q : ℕ) : ChartedSpace (Fin q → ℝ) (NilGLie q) where
  atlas := Set.range (sheetChart q)
  chartAt g := sheetChart q (toAdd g.val.right)
  mem_chart_source _ := rfl
  chart_mem_atlas g := ⟨toAdd g.val.right, rfl⟩

private theorem nilGLie_chartAt (q : ℕ) (g : NilGLie q) :
    chartAt (Fin q → ℝ) g = sheetChart q (toAdd g.val.right) := rfl

private theorem nilGLie_isManifold (q : ℕ) : IsManifold 𝓘(ℝ, Fin q → ℝ) ∞ (NilGLie q) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin q → ℝ) ∞ (NilGLie q) ?_
  rintro e e' ⟨k, rfl⟩ ⟨m, rfl⟩
  by_cases hkm : k = m
  · subst hkm
    refine contDiffOn_id.congr fun v hv => ?_
    rfl
  · have hemp : 𝓘(ℝ, Fin q → ℝ).symm ⁻¹' ((sheetChart q k).symm ≫ₕ sheetChart q m).source ∩
        Set.range 𝓘(ℝ, Fin q → ℝ) = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.trans_source,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨-, h2⟩ -
      exact hkm h2
    rw [hemp]
    exact contDiffOn_empty

private theorem nilGLie_contMDiff_mul (q : ℕ) :
    ContMDiff (𝓘(ℝ, Fin q → ℝ).prod 𝓘(ℝ, Fin q → ℝ)) 𝓘(ℝ, Fin q → ℝ) ∞
      (fun p : NilGLie q × NilGLie q => p.1 * p.2) := by
  intro p
  rw [contMDiffAt_iff]
  have hU : IsOpen {x : NilGLie q × NilGLie q |
      toAdd x.1.val.right = toAdd p.1.val.right ∧
      toAdd x.2.val.right = toAdd p.2.val.right} :=
    (sheetChart q (toAdd p.1.val.right)).open_source.prod
      (sheetChart q (toAdd p.2.val.right)).open_source
  have hpU : p ∈ {x : NilGLie q × NilGLie q |
      toAdd x.1.val.right = toAdd p.1.val.right ∧
      toAdd x.2.val.right = toAdd p.2.val.right} := ⟨rfl, rfl⟩
  let f_loc : NilGLie q × NilGLie q → NilGLie q := fun x =>
    (nilGLieHomeomorph q).symm
      (toAdd x.1.val.left +
        toAdd ((skewAut q ^ toAdd p.1.val.right) (ofAdd (toAdd x.2.val.left))),
       toAdd p.1.val.right + toAdd p.2.val.right)
  have hf_loc_cont : Continuous f_loc := by
    refine (nilGLieHomeomorph q).symm.continuous.comp (Continuous.prodMk ?_ continuous_const)
    refine Continuous.add ?_ ?_
    · exact continuous_fst.comp ((nilGLieHomeomorph q).continuous.comp continuous_fst)
    · exact (skewAut_zpow_contDiff q (toAdd p.1.val.right)).continuous.comp
        (continuous_fst.comp ((nilGLieHomeomorph q).continuous.comp continuous_snd))
  have heqU : ∀ x ∈ {x : NilGLie q × NilGLie q |
      toAdd x.1.val.right = toAdd p.1.val.right ∧
      toAdd x.2.val.right = toAdd p.2.val.right}, x.1 * x.2 = f_loc x := by
    rintro x ⟨hx1, hx2⟩
    apply (nilGLieHomeomorph q).injective
    rw [Homeomorph.apply_symm_apply]
    change (toAdd (x.1.val * x.2.val).left, toAdd (x.1.val * x.2.val).right) = _
    have hx1' : x.1.val = NilG.mk (toAdd x.1.val.left) (toAdd p.1.val.right) := by
      rw [← hx1]
      cases x.1.val
      rfl
    have hx2' : x.2.val = NilG.mk (toAdd x.2.val.left) (toAdd p.2.val.right) := by
      rw [← hx2]
      cases x.2.val
      rfl
    rw [hx1', hx2', nilG_mul_eq]
    rfl
  refine ⟨?_, ?_⟩
  · refine hf_loc_cont.continuousAt.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (hU.mem_nhds hpU) heqU
  · let F : (Fin q → ℝ) × (Fin q → ℝ) → Fin q → ℝ := fun vw =>
      vw.1 + toAdd ((skewAut q ^ toAdd p.1.val.right) (ofAdd vw.2))
    have hF : ContDiff ℝ ∞ F :=
      contDiff_fst.add ((skewAut_zpow_contDiff q (toAdd p.1.val.right)).comp contDiff_snd)
    have hF_eq : (extChartAt 𝓘(ℝ, Fin q → ℝ) (p.1 * p.2) ∘
        (fun x : NilGLie q × NilGLie q => x.1 * x.2) ∘
        (extChartAt (𝓘(ℝ, Fin q → ℝ).prod 𝓘(ℝ, Fin q → ℝ)) p).symm) = F := by
      funext vw
      change toAdd (((⟨⟨ofAdd vw.1, ofAdd (toAdd p.1.val.right)⟩⟩ : NilGLie q) *
        ⟨⟨ofAdd vw.2, ofAdd (toAdd p.2.val.right)⟩⟩).val).left = F vw
      change toAdd (NilG.mk vw.1 (toAdd p.1.val.right) *
        NilG.mk vw.2 (toAdd p.2.val.right)).left = F vw
      rw [nilG_mul_eq]
      rfl
    rw [hF_eq]
    exact hF.contDiffAt.contDiffWithinAt

private theorem nilGLie_contMDiff_inv (q : ℕ) :
    ContMDiff 𝓘(ℝ, Fin q → ℝ) 𝓘(ℝ, Fin q → ℝ) ∞ (fun g : NilGLie q => g⁻¹) := by
  intro p
  rw [contMDiffAt_iff]
  have hU : IsOpen {x : NilGLie q | toAdd x.val.right = toAdd p.val.right} :=
    (sheetChart q (toAdd p.val.right)).open_source
  have hpU : p ∈ {x : NilGLie q | toAdd x.val.right = toAdd p.val.right} := rfl
  let f_loc : NilGLie q → NilGLie q := fun x =>
    (nilGLieHomeomorph q).symm
      (toAdd ((skewAut q ^ (-toAdd p.val.right)) (ofAdd (-toAdd x.val.left))),
       -toAdd p.val.right)
  have hf_loc_cont : Continuous f_loc := by
    refine (nilGLieHomeomorph q).symm.continuous.comp (Continuous.prodMk ?_ continuous_const)
    exact (skewAut_zpow_contDiff q (-toAdd p.val.right)).continuous.comp
      ((continuous_fst.comp (nilGLieHomeomorph q).continuous).neg)
  have heqU : ∀ x ∈ {x : NilGLie q | toAdd x.val.right = toAdd p.val.right},
      x⁻¹ = f_loc x := by
    intro x hx
    apply (nilGLieHomeomorph q).injective
    rw [Homeomorph.apply_symm_apply]
    change (toAdd (x.val⁻¹).left, toAdd (x.val⁻¹).right) = _
    rw [SemidirectProduct.inv_left, SemidirectProduct.inv_right]
    have hxr : toAdd x.val.right = toAdd p.val.right := hx
    refine Prod.ext ?_ ?_
    · change toAdd ((skewAut q ^ (-toAdd x.val.right)) (ofAdd (-toAdd x.val.left))) = _
      rw [hxr]
    · change -toAdd x.val.right = -toAdd p.val.right
      rw [hxr]
  refine ⟨?_, ?_⟩
  · refine hf_loc_cont.continuousAt.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (hU.mem_nhds hpU) heqU
  · let F : (Fin q → ℝ) → Fin q → ℝ := fun v =>
      toAdd ((skewAut q ^ (-toAdd p.val.right)) (ofAdd (-v)))
    have hF : ContDiff ℝ ∞ F :=
      (skewAut_zpow_contDiff q (-toAdd p.val.right)).comp contDiff_neg
    have hF_eq : (extChartAt 𝓘(ℝ, Fin q → ℝ) p⁻¹ ∘
        (fun x : NilGLie q => x⁻¹) ∘
        (extChartAt 𝓘(ℝ, Fin q → ℝ) p).symm) = F := by
      funext v
      change toAdd (((⟨⟨ofAdd v, ofAdd (toAdd p.val.right)⟩⟩ : NilGLie q)⁻¹).val).left = F v
      rw [nilGLie_inv_val, SemidirectProduct.inv_left]
      rfl
    rw [hF_eq]
    exact hF.contDiffAt.contDiffWithinAt

private theorem nilGLie_lieGroup (q : ℕ) : LieGroup 𝓘(ℝ, Fin q → ℝ) ∞ (NilGLie q) := by
  have : IsManifold 𝓘(ℝ, Fin q → ℝ) ∞ (NilGLie q) := nilGLie_isManifold q
  exact { contMDiff_mul := nilGLie_contMDiff_mul q, contMDiff_inv := nilGLie_contMDiff_inv q }

private noncomputable instance (q : ℕ) : LieGroup 𝓘(ℝ, Fin q → ℝ) ∞ (NilGLie q) :=
  nilGLie_lieGroup q

private noncomputable instance (q : ℕ) : IsTopologicalGroup (NilGLie q) :=
  { continuous_mul := (nilGLie_contMDiff_mul q).continuous
    continuous_inv := (nilGLie_contMDiff_inv q).continuous }

private theorem nilGLie_lowerCentralSeries (q : ℕ) (hq : 1 ≤ q) :
    (⊤ : Subgroup (NilGLie q)).lowerCentralSeries q = ⊥ := by
  have h1 := Subgroup.map_lowerCentralSeries (⊤ : Subgroup (NilGLie q))
    (nilGLieMulEquiv q).toMonoidHom q
  have htop : Subgroup.map (nilGLieMulEquiv q).toMonoidHom ⊤ = ⊤ :=
    Subgroup.map_top_of_surjective _ (nilGLieMulEquiv q).surjective
  rw [htop, nilG_lowerCentralSeries_proof q hq] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ (nilGLieMulEquiv q).injective).mp h1

/-! ### Discrete cocompact lattice `NilGammaLie q` -/

private noncomputable def NilGammaLie (q : ℕ) : Subgroup (NilGLie q) where
  carrier := {g | IsIntVec (toAdd g.val.left)}
  one_mem' := isIntVec_zero q
  mul_mem' := by
    intro a b ha hb
    change IsIntVec (toAdd (a.val * b.val).left)
    rw [SemidirectProduct.mul_left, toAdd_mul]
    change IsIntVec (toAdd a.val.left + toAdd ((skewAut q ^ toAdd a.val.right) (ofAdd (toAdd b.val.left))))
    exact isIntVec_add ha (isIntVec_skewAut_zpow (toAdd a.val.right) hb)
  inv_mem' := by
    intro a ha
    change IsIntVec (toAdd (a.val⁻¹).left)
    rw [SemidirectProduct.inv_left]
    change IsIntVec (toAdd ((skewAut q ^ (-toAdd a.val.right)) (ofAdd (-toAdd a.val.left))))
    exact isIntVec_skewAut_zpow (-toAdd a.val.right) (isIntVec_neg ha)

private instance (q : ℕ) : DiscreteTopology (NilGammaLie q) := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  refine ⟨(nilGLieHomeomorph q) ⁻¹' (Metric.ball (0 : Fin q → ℝ) (1 / 2 : ℝ) ×ˢ ({0} : Set ℤ)),
    (Metric.isOpen_ball.prod (isOpen_discrete _)).preimage (nilGLieHomeomorph q).continuous, ?_⟩
  ext ⟨g, hg⟩
  simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_ball, Set.mem_singleton_iff,
    Subtype.ext_iff]
  constructor
  · rintro ⟨hball, hr⟩
    have hl : toAdd g.val.left = 0 := by
      funext i
      rcases hg i with ⟨z, hz⟩
      have hdist : |(z : ℝ)| < 1 / 2 := by
        have h1 : dist (toAdd g.val.left i) ((0 : Fin q → ℝ) i) ≤ dist (toAdd g.val.left) 0 :=
          dist_le_pi_dist (toAdd g.val.left) 0 i
        have h2 : dist (toAdd g.val.left i) 0 < 1 / 2 := lt_of_le_of_lt h1 hball
        simpa [hz, Real.dist_eq] using h2
      have hz0 : z = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne
        linarith
      simp [hz, hz0]
    apply (nilGLieProdEquiv q).injective
    exact Prod.ext hl hr
  · rintro rfl
    refine ⟨?_, rfl⟩
    change dist (0 : Fin q → ℝ) 0 < 1 / 2
    norm_num

private instance (q : ℕ) : CompactSpace (NilGLie q ⧸ NilGammaLie q) := by
  refine ⟨?_⟩
  let K : Set (Fin q → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let ι : (Fin q → ℝ) → NilGLie q ⧸ NilGammaLie q :=
    fun v => QuotientGroup.mk (⟨NilG.mk v 0⟩ : NilGLie q)
  have hι : Continuous ι :=
    continuous_quotient_mk'.comp <|
      (nilGLieHomeomorph q).symm.continuous.comp (Continuous.prodMk_left 0)
  have hsurj : Set.univ ⊆ ι '' K := by
    rintro x -
    rcases QuotientGroup.mk_surjective x with ⟨g, rfl⟩
    let v : Fin q → ℝ := fun i => Int.fract (toAdd g.val.left i)
    refine ⟨v, fun i _ => ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩, ?_⟩
    change QuotientGroup.mk (⟨NilG.mk v 0⟩ : NilGLie q) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    change IsIntVec (toAdd ((NilG.mk v 0)⁻¹ * g.val).left)
    rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right]
    have hr0 : (NilG.mk v 0).right = 1 := rfl
    rw [hr0, inv_one, map_one, MulAut.one_apply, toAdd_mul, toAdd_inv]
    intro i
    refine ⟨⌊toAdd g.val.left i⌋, ?_⟩
    change -(Int.fract (toAdd g.val.left i)) + toAdd g.val.left i = ↑⌊toAdd g.val.left i⌋
    have hf := Int.floor_add_fract (toAdd g.val.left i)
    linarith
  exact (hK.image hι).of_isClosed_subset isClosed_univ hsurj |> fun h => by simpa using h

/-! ### Torus projection and polynomial phase realization for `q ≥ 1` -/

private noncomputable def projTorus {q : ℕ} (g : NilGLie q) : Fin q → UnitAddCircle :=
  fun i => (toAdd g.val.left i : UnitAddCircle)

private theorem continuous_projTorus (q : ℕ) :
    Continuous (projTorus : NilGLie q → Fin q → UnitAddCircle) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun g : NilGLie q => toAdd g.val.left i) :=
    (continuous_apply i).comp (continuous_fst.comp (nilGLieHomeomorph q).continuous)
  exact continuous_quotient_mk'.comp h1

private theorem projTorus_eq_iff {q : ℕ} (g₁ g₂ : NilGLie q) :
    projTorus g₁ = projTorus g₂ ↔ g₁⁻¹ * g₂ ∈ NilGammaLie q := by
  have hleft : toAdd (g₁⁻¹ * g₂).val.left =
      toAdd ((skewAut q ^ (-toAdd g₁.val.right)) (ofAdd (toAdd g₂.val.left - toAdd g₁.val.left))) := by
    change toAdd (g₁.val⁻¹ * g₂.val).left = _
    rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right]
    change toAdd (((skewAut q ^ (-toAdd g₁.val.right)) g₁.val.left⁻¹) *
      ((skewAut q ^ (-toAdd g₁.val.right)) g₂.val.left)) = _
    rw [← map_mul]
    congr 2
    ext i
    change -toAdd g₁.val.left i + toAdd g₂.val.left i = toAdd g₂.val.left i - toAdd g₁.val.left i
    ring
  change projTorus g₁ = projTorus g₂ ↔ IsIntVec (toAdd (g₁⁻¹ * g₂).val.left)
  rw [hleft, isIntVec_skewAut_zpow_iff]
  constructor
  · intro h i
    have hi : (toAdd g₁.val.left i : UnitAddCircle) = (toAdd g₂.val.left i : UnitAddCircle) :=
      congr_fun h i
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
    rcases hi with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hz
    change toAdd g₂.val.left i - toAdd g₁.val.left i = ↑z
    linarith
  · intro h
    funext i
    rcases h i with ⟨z, hz⟩
    change (toAdd g₁.val.left i : UnitAddCircle) = (toAdd g₂.val.left i : UnitAddCircle)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨z, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    have hz' : toAdd g₂.val.left i - toAdd g₁.val.left i = ↑z := hz
    linarith

private noncomputable def shiftElem (q : ℕ) (γ : ℝ) : NilGLie q :=
  ⟨NilG.mk (fun i => if (i : ℕ) = 0 then γ else 0) 1⟩

private theorem projTorus_shiftElem_mul {q : ℕ} (γ : ℝ) (g : NilGLie q) :
    projTorus (shiftElem q γ * g) = skewShift q γ (projTorus g) := by
  funext i
  change (toAdd ((NilG.mk (fun j : Fin q => if (j : ℕ) = 0 then γ else 0) 1) * g.val).left i :
    UnitAddCircle) = _
  have hg : g.val = NilG.mk (toAdd g.val.left) (toAdd g.val.right) := by
    cases g with | mk g => cases g; rfl
  rw [hg, nilG_mul_eq]
  change (((if (i : ℕ) = 0 then γ else 0) +
    toAdd ((skewAut q ^ (1 : ℤ)) (ofAdd (toAdd g.val.left))) i : ℝ) : UnitAddCircle) = _
  rw [zpow_one, skewAut_apply_ofAdd, skewLinear_apply]
  unfold skewShift projTorus
  by_cases hi : (i : ℕ) = 0
  · simp [hi, add_comm]
  · simp [hi]

private theorem projTorus_shiftElem_zpow_mul {q : ℕ} (γ : ℝ) (x₀ : Fin q → ℝ) (n : ℤ) :
    projTorus ((shiftElem q γ) ^ n * ⟨NilG.mk x₀ 0⟩) =
      skewIter q γ n (fun i => (x₀ i : UnitAddCircle)) := by
  have hstep := (skew_shift_iterate_proof q γ).2
  have hzero := (skew_shift_iterate_proof q γ).1
  have hinj : Function.Injective (skewShift q γ) := by
    intro a b hab
    funext i
    have h1 : ∀ m : ℕ, (hm : m < q) → a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := congr_fun hab ⟨0, hm⟩
        simp only [skewShift, ↓reduceIte] at h0
        exact add_right_cancel h0
      | succ m ih =>
        intro hm
        have hm' : m < q := Nat.lt_of_succ_lt hm
        have hsucc := congr_fun hab ⟨m + 1, hm⟩
        simp only [skewShift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hsucc
        rw [ih hm'] at hsucc
        exact add_right_cancel hsucc
    exact h1 i.val i.isLt
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, one_mul, hzero]
    rfl
  | succ m ih =>
    have hm1 : (m : ℤ) + 1 = 1 + (m : ℤ) := by ring
    rw [hstep, ← ih, hm1, zpow_add, zpow_one, mul_assoc, projTorus_shiftElem_mul]
  | pred m ih =>
    apply hinj
    rw [← projTorus_shiftElem_mul, ← mul_assoc, ← zpow_one_add]
    have hadd : (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) := by ring
    rw [hadd, ih]
    have hsub : -(m : ℤ) = (-(m : ℤ) - 1) + 1 := by ring
    conv_lhs => rw [hsub, hstep]

private theorem continuous_leftMul_nilGZero {q : ℕ} (x₀ : Fin q → ℝ) :
    Continuous (fun g' : NilGLie q => (⟨NilG.mk x₀ 0⟩ : NilGLie q) * g') := by
  have heq : (fun g' : NilGLie q => (⟨NilG.mk x₀ 0⟩ : NilGLie q) * g') =
      fun g' => (nilGLieHomeomorph q).symm (x₀ + toAdd g'.val.left, toAdd g'.val.right) := by
    funext g'
    apply (nilGLieHomeomorph q).injective
    rw [Homeomorph.apply_symm_apply]
    change (toAdd ((NilG.mk x₀ 0) * g'.val).left, toAdd ((NilG.mk x₀ 0) * g'.val).right) = _
    have hg : g'.val = NilG.mk (toAdd g'.val.left) (toAdd g'.val.right) := by
      cases g' with | mk g' => cases g'; rfl
    rw [hg, nilG_mul_eq]
    simp [NilG.mk]
  rw [heq]
  refine (nilGLieHomeomorph q).symm.continuous.comp (Continuous.prodMk ?_ ?_)
  · exact (continuous_const.add (continuous_fst.comp (nilGLieHomeomorph q).continuous))
  · exact continuous_snd.comp (nilGLieHomeomorph q).continuous

private theorem poly_phase_basic_of_pos (q : ℕ) (hq : 1 ≤ q) (Q : Polynomial ℝ)
    (hQ : Q.natDegree ≤ q) :
    IsBasicNilsequence q (fun n : ℤ => e (Q.eval (n : ℝ))) := by
  refine ⟨hq, ?_⟩
  have hq0 : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  rcases skewPhase_realization_proof q Q hQ with ⟨γ, z, hzQ⟩
  let x₀ : Fin q → ℝ := fun i => z (q - 1 - (i : ℕ))
  have hx₀_phase : skewPhase q γ
      (fun r => if r < q then x₀ ⟨q - 1 - r,
        lt_of_le_of_lt (Nat.sub_le (q - 1) r) (Nat.sub_lt hq0 Nat.one_pos)⟩ else 0) = Q := by
    rw [← hzQ]
    unfold skewPhase
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq : r < q := Finset.mem_range.mp hr
    have hidx : q - 1 - (q - 1 - r) = r := by omega
    simp [hrq, x₀, hidx]
  have hlast := (skew_shift_last_coordinate_proof q hq0 γ x₀).2.2
  rw [hx₀_phase] at hlast
  let h₀ : NilGLie q := ⟨NilG.mk x₀ 0⟩
  let g_γ : NilGLie q := shiftElem q γ
  let g : NilGLie q := h₀⁻¹ * g_γ * h₀
  let F : NilGLie q → ℂ := fun g' => fourier 1 (lastCoord (projTorus (h₀ * g')))
  have hF_cont : Continuous F := by
    refine (fourier 1).continuous.comp ?_
    have hlast_cont : Continuous (lastCoord : (Fin q → UnitAddCircle) → UnitAddCircle) := by
      have hl : (lastCoord : (Fin q → UnitAddCircle) → UnitAddCircle) =
          fun x => x ⟨q - 1, Nat.sub_lt hq0 Nat.one_pos⟩ := by
        funext x
        simp [lastCoord, hq0]
      rw [hl]
      exact continuous_apply _
    exact hlast_cont.comp ((continuous_projTorus q).comp (continuous_leftMul_nilGZero x₀))
  have hF_rel : ∀ a b : NilGLie q, QuotientGroup.leftRel (NilGammaLie q) a b → F a = F b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hab' : (h₀ * a)⁻¹ * (h₀ * b) ∈ NilGammaLie q := by
      simpa [mul_inv_rev, mul_assoc] using hab
    have hproj : projTorus (h₀ * a) = projTorus (h₀ * b) :=
      (projTorus_eq_iff (h₀ * a) (h₀ * b)).mpr hab'
    simp only [F, hproj]
  let ψ : C(NilGLie q ⧸ NilGammaLie q, ℂ) :=
    ⟨Quotient.lift F hF_rel, hF_cont.quotient_lift hF_rel⟩
  let M : Nilrotation q :=
    { E := Fin q → ℝ
      G := NilGLie q
      step_le := nilGLie_lowerCentralSeries q hq
      Γ := NilGammaLie q
      g := g }
  have hψ_mk : ∀ x : NilGLie q, ψ (QuotientGroup.mk x) = F x := fun _ => rfl
  refine ⟨M, ψ, fun n => ?_⟩
  have hMg : M.g = g := rfl
  have hψ_app : ψ (QuotientGroup.mk (M.g ^ n)) = F (g ^ n) := by
    dsimp only [M]
    exact hψ_mk (g ^ n)
  rw [hψ_app]
  have hconj : h₀ * g ^ n = g_γ ^ n * h₀ := by
    have hgn : g ^ n = h₀⁻¹ * g_γ ^ n * h₀ := by
      have hc := @conj_zpow (NilGLie q) _ n (h₀⁻¹) g_γ
      simpa [g, mul_assoc] using hc
    rw [hgn]
    group
  have hF_eval : F (g ^ n) = fourier 1 ((Q.eval (n : ℝ) : ℝ) : UnitAddCircle) := by
    dsimp only [F]
    rw [hconj]
    dsimp only [g_γ, h₀]
    rw [projTorus_shiftElem_zpow_mul, hlast]
  rw [hF_eval, fourier_coe_apply]
  unfold e
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one]

/-- For every `q : ℕ` and every real polynomial `Q : ℝ[X]` of degree at most `q`, the complex
polynomial phase `n ↦ e(Q(n))` is a `q`-step nilsequence (`IsNilsequenceOfStep q`).
When `q = 0`, it is a unimodular constant. -/
theorem poly_phase_isNilsequenceOfStep (q : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ q) :
    IsNilsequenceOfStep q (fun n : ℤ => e (Q.eval (n : ℝ))) ∧
      (q = 0 → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n : ℤ, e (Q.eval (n : ℝ)) = c) := by
  by_cases hq0 : q = 0
  · subst hq0
    rcases poly_phase_zero Q hQ with ⟨c, hc1, hcn⟩
    refine ⟨?_, fun _ => ⟨c, hc1, hcn⟩⟩
    simp only [IsNilsequenceOfStep, ↓reduceIte]
    exact ⟨c, hcn⟩
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    refine ⟨?_, fun h => absurd h hq0⟩
    simp only [IsNilsequenceOfStep, hq0, ↓reduceIte]
    intro ε hε
    refine ⟨fun n : ℤ => e (Q.eval (n : ℝ)), poly_phase_basic_of_pos q hq1 Q hQ, fun n => ?_⟩
    simpa using hε

end ReturnTimes
