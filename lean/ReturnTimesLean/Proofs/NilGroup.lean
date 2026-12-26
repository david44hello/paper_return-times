-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.NilGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.Abel

/-! Section 6.1, end of the proof of Theorem 6.2: `G = ℝ^q ⋊_A ℤ` has lower central series
`G_{j+1} ⊆ (A − I)^j ℝ^q × {0}` for `j ≥ 1`, hence `G_{q+1} = {(0,0)}` and its nilpotency step is
at most `q` (for `q ≥ 1`).

Mathlib indexing: `(⊤ : Subgroup G).lowerCentralSeries 0 = G`, so Mathlib's index `j` is the
paper's `G_{j+1}`. -/

@[expose] public section

namespace ReturnTimes

open Multiplicative commutatorElement

/-! ### The filtration `V_j` of `ℝ^q` -/

/-- `V_j`: vectors whose first `j` coordinates (paper indices `1, …, j`) vanish. -/
def vanishBelow (q j : ℕ) : AddSubgroup (Fin q → ℝ) where
  carrier := {u | ∀ i : Fin q, (i : ℕ) < j → u i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  neg_mem' := by
    intro a ha i hi
    simp [ha i hi]

theorem mem_vanishBelow {q j : ℕ} {u : Fin q → ℝ} :
    u ∈ vanishBelow q j ↔ ∀ i : Fin q, (i : ℕ) < j → u i = 0 :=
  Iff.rfl

theorem vanishBelow_succ_le (q j : ℕ) : vanishBelow q (j + 1) ≤ vanishBelow q j :=
  fun _ hu i hi => (mem_vanishBelow.mp hu) i (by omega)

theorem mem_vanishBelow_zero (q : ℕ) (u : Fin q → ℝ) : u ∈ vanishBelow q 0 :=
  mem_vanishBelow.mpr fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem skewLinear_apply (q : ℕ) (v : Fin q → ℝ) (i : Fin q) :
    skewLinear q v i = v i + if (i : ℕ) = 0 then 0 else v ⟨i - 1, by have := i.isLt; omega⟩ :=
  rfl

theorem skewLinear_symm_apply (q : ℕ) (v : Fin q → ℝ) (i : Fin q) :
    (skewLinear q).symm v i =
      ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ r * v ⟨i - r, by have := i.isLt; omega⟩ :=
  rfl

/-- `(A − I) V_j ⊆ V_{j+1}`. -/
theorem skewLinear_sub_mem {q j : ℕ} {u : Fin q → ℝ} (hu : u ∈ vanishBelow q j) :
    skewLinear q u - u ∈ vanishBelow q (j + 1) := by
  rw [mem_vanishBelow] at hu ⊢
  intro i hi
  rw [Pi.sub_apply, skewLinear_apply, add_sub_cancel_left]
  split_ifs with h0
  · rfl
  · exact hu _ (show (i : ℕ) - 1 < j by omega)

/-- `(A⁻¹ − I) V_j ⊆ V_{j+1}`. -/
theorem skewLinear_symm_sub_mem {q j : ℕ} {u : Fin q → ℝ} (hu : u ∈ vanishBelow q j) :
    (skewLinear q).symm u - u ∈ vanishBelow q (j + 1) := by
  rw [mem_vanishBelow] at hu ⊢
  intro i hi
  rw [Pi.sub_apply, skewLinear_symm_apply, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro r hr
    have := Finset.mem_range.mp hr
    exact mul_eq_zero_of_right _ (hu _ (show (i : ℕ) - (r + 1) < j by omega))

/-- `(A^k − I) V_j ⊆ V_{j+1}` for every integer `k`. -/
theorem skewAut_zpow_sub_mem {q : ℕ} (k : ℤ) :
    ∀ (j : ℕ) (x : Multiplicative (Fin q → ℝ)), toAdd x ∈ vanishBelow q j →
      toAdd ((skewAut q ^ k) x) - toAdd x ∈ vanishBelow q (j + 1) := by
  induction k with
  | zero =>
    intro j x _
    simp
  | succ n ih =>
    intro j x hx
    rw [zpow_add_one, MulAut.mul_apply]
    have hA := skewLinear_sub_mem hx
    have hAx : skewLinear q (toAdd x) ∈ vanishBelow q j := by
      have := add_mem (vanishBelow_succ_le q j hA) hx
      rwa [sub_add_cancel] at this
    have := add_mem (ih j (ofAdd (skewLinear q (toAdd x))) hAx) hA
    rwa [toAdd_ofAdd, sub_add_sub_cancel] at this
  | pred n ih =>
    intro j x hx
    rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_apply]
    have hA := skewLinear_symm_sub_mem hx
    have hAx : (skewLinear q).symm (toAdd x) ∈ vanishBelow q j := by
      have := add_mem (vanishBelow_succ_le q j hA) hx
      rwa [sub_add_cancel] at this
    have := add_mem (ih j (ofAdd ((skewLinear q).symm (toAdd x))) hAx) hA
    rwa [toAdd_ofAdd, sub_add_sub_cancel] at this

/-! ### `(A − I)^j ℝ^q = V_j` -/

theorem nilShift_eq (q : ℕ) (w : Fin q → ℝ) : nilShift q w = skewLinear q w - w :=
  rfl

theorem nilShift_apply (q : ℕ) (w : Fin q → ℝ) (i : Fin q) :
    nilShift q w i = if (i : ℕ) = 0 then 0 else w ⟨i - 1, by have := i.isLt; omega⟩ := by
  rw [nilShift_eq, Pi.sub_apply, skewLinear_apply, add_sub_cancel_left]

/-- `(A − I)^j ℝ^q ⊆ V_j`. -/
theorem nilShift_pow_mem (q j : ℕ) (u : Fin q → ℝ) : (nilShift q ^ j) u ∈ vanishBelow q j := by
  induction j with
  | zero => exact mem_vanishBelow_zero q _
  | succ j ih =>
    rw [pow_succ']
    show nilShift q ((nilShift q ^ j) u) ∈ vanishBelow q (j + 1)
    rw [nilShift_eq]
    exact skewLinear_sub_mem ih

/-- `V_j ⊆ (A − I)^j ℝ^q`. -/
theorem vanishBelow_le_range (q j : ℕ) : vanishBelow q j ≤ (nilShift q ^ j).range := by
  induction j with
  | zero =>
    intro u _
    exact AddMonoidHom.mem_range.mpr ⟨u, by rw [pow_zero]; rfl⟩
  | succ j ih =>
    intro u hu
    rw [mem_vanishBelow] at hu
    let w : Fin q → ℝ := fun i => if h : (i : ℕ) + 1 < q then u ⟨i + 1, h⟩ else 0
    have hw : w ∈ vanishBelow q j := by
      rw [mem_vanishBelow]
      intro i hi
      simp only [w]
      split_ifs with h
      · exact hu ⟨(i : ℕ) + 1, h⟩ (show (i : ℕ) + 1 < j + 1 by omega)
      · rfl
    obtain ⟨w', hw'⟩ := AddMonoidHom.mem_range.mp (ih hw)
    refine AddMonoidHom.mem_range.mpr ⟨w', ?_⟩
    rw [pow_succ']
    refine (congrArg (nilShift q) hw').trans ?_
    funext i
    have hi := i.isLt
    rw [nilShift_apply]
    split_ifs with h0
    · exact (hu i (by omega)).symm
    · simp only [w]
      rw [dite_eq_left (by omega)]
      congr 1
      exact Fin.ext (show (i : ℕ) - 1 + 1 = i by omega)

/-- `(A − I)^j ℝ^q = V_j`. -/
theorem range_nilShift_pow (q j : ℕ) : (nilShift q ^ j).range = vanishBelow q j := by
  refine le_antisymm (fun x hx => ?_) (vanishBelow_le_range q j)
  obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.mp hx
  exact nilShift_pow_mem q j u

/-- `(A − I)^q = 0` on `ℝ^q`. -/
theorem nilShift_pow_self (q : ℕ) : nilShift q ^ q = 0 := by
  refine AddMonoidHom.ext fun u => funext fun i => ?_
  show (nilShift q ^ q) u i = 0
  exact (mem_vanishBelow.mp (nilShift_pow_mem q q u)) i i.isLt

/-! ### Commutators in `G` -/

/-- In `N ⋊[φ] G` with `N`, `G` commutative:
`⁅(n, g), (n', g')⁆ = (n · φ_g n' · (φ_{g'} n)⁻¹ · n'⁻¹, 1)`. -/
theorem semidirect_commutator_left {N H : Type*} [CommGroup N] [CommGroup H]
    {φ : H →* MulAut N} (a b : N ⋊[φ] H) :
    (⁅a, b⁆).left = a.left * φ a.right b.left * (φ b.right a.left)⁻¹ * b.left⁻¹ := by
  have h2 : a.right * b.right * a.right⁻¹ = b.right := by
    rw [mul_comm a.right b.right, mul_inv_cancel_right]
  have h1 : ∀ x, φ (a.right * b.right) (φ a.right⁻¹ x) = φ b.right x := by
    intro x
    rw [← MulAut.mul_apply, ← map_mul, h2]
  have h3 : ∀ x, φ b.right (φ b.right⁻¹ x) = x := by
    intro x
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [commutatorElement_def]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  rw [h2, h1, h3, map_inv]

theorem semidirect_commutator_right {N H : Type*} [Group N] [CommGroup H]
    {φ : H →* MulAut N} (a b : N ⋊[φ] H) : (⁅a, b⁆).right = 1 := by
  rw [commutatorElement_def]
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  rw [mul_comm a.right b.right, mul_inv_cancel_right, mul_inv_cancel]

/-- `⁅(v, k), (w, m)⁆ = ((A^k − I) w − (A^m − I) v, 0)`. -/
theorem nilG_commutator_left {q : ℕ} (a b : NilG q) :
    toAdd (⁅a, b⁆).left =
      (toAdd ((skewAut q ^ toAdd a.right) b.left) - toAdd b.left) -
        (toAdd ((skewAut q ^ toAdd b.right) a.left) - toAdd a.left) := by
  rw [semidirect_commutator_left]
  simp only [toAdd_mul, toAdd_inv, skewAction, zpowersHom_apply]
  abel

/-! ### The lower central series -/

/-- `(A − I)^j ℝ^q × {0}`, described coordinatewise: `ℤ`-part `0`, first `j` coordinates `0`. -/
def lcsBound (q j : ℕ) : Subgroup (NilG q) where
  carrier := {g | g.right = 1 ∧ toAdd g.left ∈ vanishBelow q j}
  mul_mem' := by
    intro a b ha hb
    refine ⟨by rw [SemidirectProduct.mul_right, ha.1, hb.1, mul_one], ?_⟩
    rw [SemidirectProduct.mul_left, ha.1, map_one, MulAut.one_apply, toAdd_mul]
    exact add_mem ha.2 hb.2
  one_mem' := ⟨rfl, zero_mem _⟩
  inv_mem' := by
    intro a ha
    refine ⟨by rw [SemidirectProduct.inv_right, ha.1, inv_one], ?_⟩
    rw [SemidirectProduct.inv_left, ha.1, inv_one, map_one, MulAut.one_apply, toAdd_inv]
    exact neg_mem ha.2

theorem mem_lcsBound {q j : ℕ} {g : NilG q} :
    g ∈ lcsBound q j ↔ g.right = 1 ∧ toAdd g.left ∈ vanishBelow q j :=
  Iff.rfl

/-- Paper: `G_{j+1} ⊆ V_j × {0}` for `j ≥ 1` (Mathlib index `j` = paper `G_{j+1}`). -/
theorem nilG_lowerCentralSeries_le (q : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (⊤ : Subgroup (NilG q)).lowerCentralSeries j ≤ lcsBound q j := by
  induction j, hj using Nat.le_induction with
  | base =>
    show ⁅(⊤ : Subgroup (NilG q)).lowerCentralSeries 0, ⊤⁆ ≤ lcsBound q 1
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro a _ b _
    refine ⟨semidirect_commutator_right a b, ?_⟩
    rw [nilG_commutator_left]
    exact sub_mem (skewAut_zpow_sub_mem _ 0 _ (mem_vanishBelow_zero _ _))
      (skewAut_zpow_sub_mem _ 0 _ (mem_vanishBelow_zero _ _))
  | succ j _ ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a ha b _
    obtain ⟨ha1, ha2⟩ := mem_lcsBound.mp (ih ha)
    refine ⟨semidirect_commutator_right a b, ?_⟩
    rw [nilG_commutator_left, ha1, toAdd_one, zpow_zero, MulAut.one_apply, sub_self, zero_sub]
    exact neg_mem (skewAut_zpow_sub_mem _ j _ ha2)

/-- Paper (sharp form): for `j ≥ 1`, `G_{j+1} ⊆ (A − I)^j ℝ^q × {0}`
(Mathlib index `j` = paper `G_{j+1}`). -/
theorem nilG_lowerCentralSeries_sharp (q : ℕ) {j : ℕ} (hj : 1 ≤ j) {g : NilG q}
    (hg : g ∈ (⊤ : Subgroup (NilG q)).lowerCentralSeries j) :
    toAdd g.right = 0 ∧ toAdd g.left ∈ (nilShift q ^ j).range := by
  obtain ⟨h1, h2⟩ := mem_lcsBound.mp (nilG_lowerCentralSeries_le q hj hg)
  exact ⟨by rw [h1, toAdd_one], vanishBelow_le_range q j h2⟩

theorem lcsBound_eq_bot (q : ℕ) {j : ℕ} (hj : q ≤ j) : lcsBound q j = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨hg1, hg2⟩ := mem_lcsBound.mp hg
  rw [Subgroup.mem_bot]
  have h0 : toAdd g.left = 0 :=
    funext fun i => (mem_vanishBelow.mp hg2) i (by have := i.isLt; omega)
  exact SemidirectProduct.ext (toAdd_eq_zero.mp h0) hg1

/-- Paper: `G_{q+1} = {(0,0)}` (for `q ≥ 1`; Mathlib index `q`). -/
theorem nilG_lowerCentralSeries_proof (q : ℕ) (hq : 1 ≤ q) :
    (⊤ : Subgroup (NilG q)).lowerCentralSeries q = ⊥ :=
  eq_bot_iff.mpr ((nilG_lowerCentralSeries_le q hq).trans (lcsBound_eq_bot q le_rfl).le)

/-- `G` is nilpotent for every `q` (including `q = 0`, where `G ≅ ℤ`). -/
theorem nilG_isNilpotent (q : ℕ) : Group.IsNilpotent (NilG q) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨q + 1, eq_bot_iff.mpr ((nilG_lowerCentralSeries_le q (by omega)).trans
      (lcsBound_eq_bot q (by omega)).le)⟩

/-- Paper: the nilpotency step of `G` is at most `q` (for `q ≥ 1`). -/
theorem nilG_nilpotencyClass_le (q : ℕ) (hq : 1 ≤ q) : Group.nilpotencyClass (NilG q) ≤ q := by
  have := nilG_isNilpotent q
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (nilG_lowerCentralSeries_proof q hq)

/-- The hypothesis `1 ≤ q` is needed: for `q = 0`, `G ≅ ℤ` and Mathlib's
`lowerCentralSeries 0 = G ≠ ⊥`. -/
theorem nilG_zero_lowerCentralSeries_zero_ne_bot :
    (⊤ : Subgroup (NilG 0)).lowerCentralSeries 0 ≠ ⊥ := by
  rw [Subgroup.lowerCentralSeries_zero]
  intro h
  have hmem : (SemidirectProduct.inr (ofAdd (1 : ℤ)) : NilG 0) ∈ (⊤ : Subgroup (NilG 0)) :=
    Subgroup.mem_top _
  rw [h, Subgroup.mem_bot] at hmem
  have := congrArg (fun g : NilG 0 => toAdd g.right) hmem
  simp at this

end ReturnTimes
