-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.IndependentChain
public import ReturnTimesLean.Proofs.GenericPhase
public import ReturnTimesLean.Proofs.Torus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Combining rational independence with cancellation for the same rotations. -/

public section

namespace ReturnTimes

open MeasureTheory Polynomial

private abbrev Tori (A : Finset ℕ) := (v : A) → Fin v.val → UnitAddCircle

private noncomputable def blockLift {d : ℕ} (x : Fin d → UnitAddCircle) : Fin d → ℝ :=
  fun r => (AddCircle.equivIoc 1 0 (x r.rev)).val

private def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)

private theorem blockLift_mp_proof (d : ℕ) :
    MeasurePreserving (@blockLift d) volume (volume.restrict (cube d)) := by
  have hm : MeasurePreserving (fun x : UnitAddCircle => (AddCircle.equivIoc 1 0 x).val)
      volume (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1 (a := 0))
  have hr : MeasurePreserving (fun (x : Fin d → UnitAddCircle) (r : Fin d) => x r.rev)
      volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin d => UnitAddCircle) Fin.revPerm
      using 1
    ext x i
    obtain ⟨j, rfl⟩ := Fin.rev_bijective.surjective i
    change x j.rev.rev = Equiv.piCongrLeft (fun _ : Fin d => UnitAddCircle)
      Fin.revPerm x (Fin.revPerm j)
    rw [Fin.rev_rev, Equiv.piCongrLeft_apply_apply]
  change MeasurePreserving _ _ ((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict _)
  rw [cube, Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ (fun _ : Fin d => hm)).comp hr

private noncomputable def liftPoints {A : Finset ℕ} (x : Tori A) : PhasePoints A :=
  fun v => blockLift (x v)

private theorem lift_ae_proof {A : Finset ℕ} {p : PhasePoints A → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ y : Tori A, p (liftPoints y) := by
  have hm : MeasurePreserving (@liftPoints A) volume
      (volume.restrict (Set.univ.pi fun v : A => cube v.val)) := by
    change MeasurePreserving _ _
      ((Measure.pi fun v : A => (volume : Measure (Fin v.val → ℝ))).restrict _)
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun v : A => blockLift_mp_proof v.val
  exact hm.quasiMeasurePreserving.ae (ae_restrict_of_ae h)

private theorem lift_coord_proof {A : Finset ℕ} (y : Tori A) (v : A)
    (hv : 0 < v.val) (α : ℝ) (n : ℤ) :
    lastCoord (skewIter v α n (y v)) =
      (((skewPhase v α (phasePoint (liftPoints y) v)).eval (n : ℝ) : ℝ) : UnitAddCircle) := by
  let x (i : Fin v.val) := (AddCircle.equivIoc 1 0 (y v i)).val
  have hx : (fun i => (x i : UnitAddCircle)) = y v := by
    funext i
    exact AddCircle.coe_equivIoc
  have he : phasePoint (liftPoints y) v =
      fun r => if r < v.val then x ⟨v.val - 1 - r, by omega⟩ else 0 := by
    funext r
    by_cases hr : r < v.val
    · simp [phasePoint, v.property, hr, liftPoints, blockLift, x, Fin.rev, Nat.sub_sub, add_comm 1]
    · simp [phasePoint, hr]
  rw [he]
  simpa only [hx] using (skew_shift_last_coordinate_proof v hv α x).2.2 n

private theorem residual_product_proof {A : Finset ℕ} {J : ℕ} (b : Fin J → ℤ)
    (k : ℕ → Fin J → ℤ) (Q : ℝ[X]) (β : ℕ → ℝ) (y : Tori A)
    (hA : ∀ v ∈ A, 0 < v) (n : ℤ) :
    e ((residualPhase b k A Q β (liftPoints y)).eval (n : ℝ)) =
      e (Q.eval (n : ℝ)) * ∏ i, ∏ v : A,
        fourier (k v i) (lastCoord (skewIter v (β v) (b i * n) (y v))) := by
  rw [residualPhase, eval_add, eval_finsetSum, ← Finset.sum_attach, e, e,
    Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lift_coord_proof y v (hA _ v.property), fourier_coe_apply, eval_mul, eval_comp,
    eval_C, eval_mul, eval_C, eval_X]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast,
    Int.cast_mul, mul_assoc]

private def Regular (s : ℕ) (Q : ℝ[X]) : Prop :=
  Q.natDegree ≤ s ∧ (0 < s → Q.coeff s ≠ 0) ∧
    ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0)

private theorem residual_regular_proof {A : Finset ℕ} {J : ℕ} (b : Fin J → ℤ)
    (k : ℕ → Fin J → ℤ) (Q : ℝ[X]) (β : ℕ → ℝ) (s : ℕ)
    (hA : ∀ v ∈ A, s < v)
    (hQ : ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0))
    (htop : ∃ v ∈ A, (∑ i, k v i * b i ^ s) ≠ 0)
    (hdeg : ∀ x, (residualPhase b k A Q β x).natDegree ≤ s) :
    ∀ᵐ y : Tori A, Regular s (residualPhase b k A Q β (liftPoints y)) := by
  refine lift_ae_proof (A := A) (p := fun x => Regular s (residualPhase b k A Q β x)) ?_
  filter_upwards [later_generic_proof b k Q β s hA hQ] with x hx
  refine ⟨hdeg x, fun hs => ratFree_nonzero_proof hx ⟨hs, le_rfl, Or.inr htop⟩, ?_⟩
  intro t w c ht hw ha
  refine hx t w c ht hw fun i => ?_
  obtain ⟨hpos, hne⟩ := ha i
  refine ⟨hpos, (le_natDegree_of_ne_zero hne).trans (hdeg x), ?_⟩
  by_contra! h
  apply hne
  rw [residual_coeff_proof, h.1, Finset.sum_eq_zero (fun v hv => by
    rw [h.2 v hv, Int.cast_zero, zero_mul]), add_zero]

private theorem independent_tail_proof (q : ℕ) (ns : List ℕ) (Q : ℝ[X])
    (hQ : Regular (q + ns.sum) Q) (hns : ∀ J ∈ ns, 0 < J) :
    IndependentChain q ns (fun n => e (Q.eval (n : ℝ))) := by
  induction ns generalizing Q with
  | nil =>
    rw [IndependentChain]
    refine ⟨-Q, by simpa using hQ.1, fun n => ?_⟩
    rw [eval_neg]
    simp only [e, Complex.ofReal_neg, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  | cons J ns ih =>
    rw [IndependentChain]
    intro b hinj hne
    let s := q + ns.sum
    let V := Q.support.filter (s < ·)
    have hJ := hns J List.mem_cons_self
    have he : q + (J :: ns).sum = J + s := by rw [List.sum_cons]; dsimp [s]; omega
    rw [he] at hQ
    have hm : J + s ∈ V := Finset.mem_filter.mpr
      ⟨mem_support_iff.mpr (hQ.2.1 (by omega)), by omega⟩
    have hbounds (v : ℕ) (hv : v ∈ V) : s < v ∧ v ≤ J + s :=
      ⟨(Finset.mem_filter.mp hv).2, (le_natDegree_of_ne_zero
        (mem_support_iff.mp (Finset.mem_filter.mp hv).1)).trans hQ.1⟩
    obtain ⟨k, hk, hd⟩ := adaptive_skew_proof b hinj hne s
    obtain ⟨β, hβ, hdrop⟩ := hd Q (hQ.1.trans_eq (add_comm _ _))
    have hrow (v : ℕ) (hv : v ∈ V) :=
      hk v (hbounds v hv).1 ((hbounds v hv).2.trans_eq (add_comm _ _))
    refine ⟨V, β, k, hbounds, hm, fun i => ((hrow _ hm).1 i).mpr (by omega),
      rotations_free_proof (fun v => ∑ i, k v i * b i ^ v) hQ.2.2
        (fun v hv => (hrow v hv).2.2.2) (fun v hv => (hβ v hv).1), ?_⟩
    have hs (v : ℕ) (hv : v ∈ V) := (hbounds v hv).1
    have hreg := residual_regular_proof b k Q β s hs hQ.2.2
      ⟨_, hm, (hrow _ hm).2.2.1⟩ (fun x => hdrop (phasePoint x))
    filter_upwards [hreg] with y hy
    have hpos (v : ℕ) (hv : v ∈ V) := (Nat.zero_le s).trans_lt (hs v hv)
    rw [← funext (residual_product_proof b k Q β y hpos)]
    exact ih _ hy (fun j hj => hns j (List.mem_cons_of_mem _ hj))

private theorem first_regular_proof {J : ℕ} (a k : Fin J → ℤ) (s d : ℕ)
    (hsd : s ≤ d) (α : ℝ) (hα : Irrational α)
    (hm : (∑ i, k i * a i ^ s) ≠ 0)
    (hdeg : ∀ z : ℕ → ℝ,
      (∑ i, C (k i : ℝ) * (skewPhase d α z).comp (C (a i : ℝ) * X)).natDegree ≤ s) :
    ∀ᵐ y : Tori {d},
      Regular s (residualPhase a (fun _ => k) {d} 0 (fun _ => α) (liftPoints y)) := by
  refine lift_ae_proof (A := {d}) (p := fun x =>
    Regular s (residualPhase a (fun _ => k) {d} 0 (fun _ => α) x)) ?_
  filter_upwards [first_generic_proof a k s d hsd α hα] with x hx
  have hd : (residualPhase a (fun _ => k) {d} 0 (fun _ => α) x).natDegree ≤ s := by
    rw [residualPhase, Finset.sum_singleton, zero_add]
    exact hdeg _
  refine ⟨hd, fun hs => ratFree_nonzero_proof hx ⟨hs, le_rfl, hm⟩, ?_⟩
  intro t w c ht hw ha
  refine hx t w c ht hw fun i => ?_
  obtain ⟨hpos, hne⟩ := ha i
  refine ⟨hpos, (le_natDegree_of_ne_zero hne).trans hd, ?_⟩
  intro he
  apply hne
  rw [residual_coeff_proof, Finset.sum_singleton, he, Int.cast_zero, zero_mul, coeff_zero,
    zero_add]

/-- The same choices give the product identity and rational independence
of the rotations at every stage, in the nested almost-everywhere order. -/
theorem independent_chain_proof (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J) (a : Fin J₁ → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) :
    ∃ k : Fin J₁ → ℤ, (∀ j, k j ≠ 0) ∧
      ∀ (α : ℝ), Irrational α →
        ∀ᵐ x : Fin (J₁ + (q + rest.sum) - 1) → UnitAddCircle,
          IndependentChain q rest (fun n => ∏ j : Fin J₁,
            fourier (k j) (lastCoord (skewIter (J₁ + (q + rest.sum) - 1) α (a j * n) x))) := by
  have hsum : 0 < rest.sum := by
    cases rest with
    | nil => contradiction
    | cons j js =>
      have := hrest j List.mem_cons_self
      rw [List.sum_cons]
      omega
  let s := q + rest.sum
  let d := J₁ + s - 1
  have hd : 0 < d := by dsimp only [d, s]; omega
  have he : d = s + J₁ - 1 := by dsimp only [d]; omega
  obtain ⟨k, hk, hm, hdrop⟩ := first_stage_proof a hJ₁ ha ha0 s
  refine ⟨k, hk, fun α hα => ?_⟩
  have hreg := first_regular_proof a k s d (by omega) α hα hm
    (fun z => (hdrop _ ((skewPhase_data_proof d α z).1.trans_eq he)).1)
  let _ : Unique (↥({d} : Finset ℕ)) :=
    ⟨⟨⟨d, Finset.mem_singleton_self _⟩⟩, fun v => Subtype.ext (Finset.mem_singleton.mp v.property)⟩
  let X (v : ↥({d} : Finset ℕ)) := Fin v.val → UnitAddCircle
  have hp : ∀ᵐ y : Tori {d}, IndependentChain q rest (fun n => ∏ j : Fin J₁,
      fourier (k j) (lastCoord (skewIter d α (a j * n) (MeasurableEquiv.piUnique X y)))) := by
    filter_upwards [hreg] with y hy
    have hpos : ∀ v ∈ ({d} : Finset ℕ), 0 < v := by simpa using hd
    have hprod := residual_product_proof a (fun _ => k) 0 (fun _ => α) y hpos
    have hid : ∀ n : ℤ,
        e ((residualPhase a (fun _ => k) {d} 0 (fun _ => α) (liftPoints y)).eval (n : ℝ)) =
          ∏ j, fourier (k j) (lastCoord (skewIter d α (a j * n) (MeasurableEquiv.piUnique X y))) := by
      intro n
      rw [hprod, eval_zero, show e 0 = 1 by simp [e], one_mul]
      exact Finset.prod_congr rfl fun j _ => Fintype.prod_unique _
    rw [← funext hid]
    exact independent_tail_proof q rest _ hy hrest
  have ht := (volume_preserving_piUnique X).symm.quasiMeasurePreserving.ae hp
  simp only [MeasurableEquiv.apply_symm_apply] at ht
  exact ht

end ReturnTimes
