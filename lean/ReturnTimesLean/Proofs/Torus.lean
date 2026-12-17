-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Torus
public import ReturnTimesLean.Proofs.SkewPhase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Skew-shift orbits and the identity on finite products of tori. -/

public section

namespace ReturnTimes

open Polynomial

/-- Pascal's identity steps the formula forward even for negative times. -/
theorem skew_shift_iterate_proof (d : ℕ) (α : ℝ) :
    (∀ x, skewIter d α 0 x = x) ∧
    ∀ (n : ℤ) (x : Fin d → UnitAddCircle), skewIter d α (n + 1) x =
      skewShift d α (skewIter d α n x) := by
  constructor
  · intro x
    funext i
    simp [skewIter, Ring.choose_zero_succ]
  · intro n x
    funext i
    rcases i with ⟨_ | k, hi⟩
    · simp [skewShift, skewIter, add_smul, add_assoc]
    · have step :
          (∑ r : Fin (k + 1), Ring.choose n r.val •
            x ⟨k + 1 - (r.val + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi⟩) =
            x ⟨k, by omega⟩ + (∑ r : Fin k, Ring.choose n (r.val + 1) •
              x ⟨k - (r.val + 1), by omega⟩) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Ring.choose_zero_right, one_smul, Fin.val_succ,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      simp only [skewShift, skewIter, Nat.succ_ne_zero, ite_false,
        Ring.choose_succ_succ, add_smul, Finset.sum_add_distrib]
      rw [step]
      simp only [Nat.succ_sub_one]
      abel

private theorem eval_binomial_proof (r : ℕ) (a : ℝ) (n : ℤ) :
    (C (a / (r.factorial : ℝ)) * descPochhammer ℝ r).eval (n : ℝ) =
      Ring.choose n r • a := by
  have hn : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [eval_mul, eval_C, ← descPochhammer_eval_cast ℝ, eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, div_mul_cancel₀ _ hn, zsmul_eq_mul, mul_comm]

theorem skew_shift_last_coordinate_proof (d : ℕ) (hd : 0 < d) (α : ℝ) (x : Fin d → ℝ) :
    (skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).natDegree ≤ d ∧
    (skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).coeff d =
      α / (d.factorial : ℝ) ∧
    ∀ n : ℤ, lastCoord (skewIter d α n (fun i => (x i : UnitAddCircle))) =
      (((skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).eval
        (n : ℝ) : ℝ) : UnitAddCircle) := by
  refine ⟨(skewPhase_data_proof _ _ _).1, (skewPhase_data_proof _ _ _).2, ?_⟩
  intro n
  cases d with
  | zero => omega
  | succ m =>
    rw [lastCoord, dite_eq_left hd, skewIter, skewPhase, eval_add, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
    simp only [eval_binomial_proof, Fin.val_zero, Ring.choose_zero_right, one_smul,
      Fin.val_succ, Nat.succ_sub_one, Nat.sub_zero]
    rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_add]
    congr 2
    simp

private theorem torus_lift_proof {d : ℕ} (hd : 0 < d) (α : ℝ)
    (x : Fin d → UnitAddCircle) :
    ∃ z : ℕ → ℝ, ∀ n : ℤ, lastCoord (skewIter d α n x) =
      (((skewPhase d α z).eval (n : ℝ) : ℝ) : UnitAddCircle) := by
  have h (i : Fin d) : ∃ a : ℝ, (a : UnitAddCircle) = x i :=
    QuotientAddGroup.mk_surjective (x i)
  choose y hy using h
  refine ⟨fun r => if r < d then y ⟨d - 1 - r, by omega⟩ else 0, ?_⟩
  simpa only [hy] using (skew_shift_last_coordinate_proof d hd α y).2.2

private theorem e_add_proof (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem e_sum_proof {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add_proof, ih]

private theorem orbit_product_proof {d J : ℕ} (a k : Fin J → ℤ) (α : ℝ)
    (x : Fin d → UnitAddCircle) (z : ℕ → ℝ)
    (hz : ∀ n : ℤ, lastCoord (skewIter d α n x) =
      (((skewPhase d α z).eval (n : ℝ) : ℝ) : UnitAddCircle)) (n : ℤ) :
    e ((∑ i, C (k i : ℝ) * (skewPhase d α z).comp (C (a i : ℝ) * X)).eval (n : ℝ)) =
      ∏ i, fourier (k i) (lastCoord (skewIter d α (a i * n) x)) := by
  rw [eval_finsetSum, e_sum_proof]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hz, fourier_coe_apply, eval_mul, eval_comp, eval_C, eval_mul, eval_C, eval_X, e]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast,
    Int.cast_mul, mul_assoc]

/-- For the identity alone we may include even the zero-coefficient
degrees. Their rotations vanish. This keeps the top block present for
every incoming phase, including the exceptional points. -/
private theorem full_block_proof {J : ℕ} (hJ : 0 < J) (b : Fin J → ℤ)
    (hinj : Function.Injective b) (hne : ∀ i, b i ≠ 0) (s : ℕ)
    (Q : ℝ[X]) (hQ : Q.natDegree ≤ J + s) :
    let V := Finset.Ioc s (J + s)
    ∃ (β : ℕ → ℝ) (k : ℕ → Fin J → ℤ), (∀ i, k (J + s) i ≠ 0) ∧
      ∀ z : V → ℕ → ℝ, (Q + ∑ v : V, ∑ i,
        C (k v i : ℝ) * (skewPhase v (β v) (z v)).comp (C (b i : ℝ) * X)).natDegree ≤ s := by
  let V := Finset.Ioc s (J + s)
  obtain ⟨k, hk, _⟩ := adaptive_stage_proof b hinj hne s
  let B (v : ℕ) (r : ℕ) := (↑(∑ i, k v i * b i ^ r) : ℝ)
  let β (v : ℕ) := (-Q.coeff v / B v v) * (v.factorial : ℝ)
  refine ⟨β, k, fun i => ((hk _ (by omega : s < J + s) (by omega)).1 i).mpr (by omega),
    fun z => natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro r hr
  rw [coeff_add, finsetSum_coeff]
  simp_rw [phase_coeff_proof]
  have hoff (v : V) (hvr : v.val ≠ r) :
      B v r * (skewPhase v (β v) (z v)).coeff r = 0 := by
    obtain ⟨hsv, hvj⟩ := Finset.mem_Ioc.mp v.property
    rcases lt_or_gt_of_ne hvr with h | h
    · rw [coeff_eq_zero_of_natDegree_lt ((skewPhase_data_proof v (β v) (z v)).1.trans_lt h),
        mul_zero]
    · unfold B
      rw [(hk v hsv (by omega)).2.1 r hr h, Int.cast_zero, zero_mul]
  by_cases h : r ≤ J + s
  · let v : V := ⟨r, Finset.mem_Ioc.mpr ⟨hr, h⟩⟩
    rw [Fintype.sum_eq_single v (fun w hw => hoff w (fun he => hw (Subtype.ext he)))]
    change Q.coeff r + B r r * (skewPhase r (β r) (z v)).coeff r = 0
    have hB : B r r ≠ 0 := Int.cast_ne_zero.mpr (hk r hr (by omega)).2.2.2
    have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [(skewPhase_data_proof _ _ _).2]
    dsimp only [β]
    rw [mul_div_cancel_right₀ _ hf, mul_div_cancel₀ _ hB, add_neg_cancel]
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (lt_of_not_ge h)),
      Finset.sum_eq_zero (fun v _ => hoff v (fun he => h (he ▸ (Finset.mem_Ioc.mp v.property).2))),
      add_zero]

/-- Every polynomial phase whose degree fits the remaining blocks closes. -/
theorem chain_closes_proof (q : ℕ) (ns : List ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ q + ns.sum) (hns : ∀ J ∈ ns, 0 < J) :
    ChainCloses q ns (fun n => e (Q.eval (n : ℝ))) := by
  induction ns generalizing Q with
  | nil =>
    rw [ChainCloses]
    refine ⟨-Q, by simpa using hQ, fun n => ?_⟩
    rw [eval_neg, ← e_add_proof, neg_add_cancel]
    simp [e]
  | cons J ns ih =>
    rw [ChainCloses]
    intro b hinj hne
    let s := q + ns.sum
    let V := Finset.Ioc s (J + s)
    have hJ := hns J List.mem_cons_self
    have hle : Q.natDegree ≤ J + s := by
      rw [List.sum_cons] at hQ
      dsimp only [s]
      omega
    obtain ⟨β, k, hk, hdrop⟩ := full_block_proof hJ b hinj hne s Q hle
    refine ⟨V, β, k, fun _ hv => Finset.mem_Ioc.mp hv, Finset.mem_Ioc.mpr
      ⟨by dsimp only [s]; omega, le_rfl⟩, hk, fun y => ?_⟩
    have hpos (v : V) : 0 < v.val := (Nat.zero_le s).trans_lt (Finset.mem_Ioc.mp v.property).1
    choose z hz using fun v : V => torus_lift_proof (hpos v) (β v) (y v)
    have hclose := ih _ (hdrop z) (fun j hj => hns j (List.mem_cons_of_mem _ hj))
    refine Eq.mp (congrArg (ChainCloses q ns) (funext fun n => ?_)) hclose
    rw [eval_add, e_add_proof, eval_finsetSum, e_sum_proof, Finset.prod_comm]
    congr 1
    exact Finset.prod_congr rfl fun v _ => orbit_product_proof b (k v) (β v) (y v) (z v) (hz v) n

/-- The first block leaves a phase of admissible degree for the chain.
No restrictions on the initial rotation or point are needed for the identity. -/
theorem thm_1_3_2_identity_proof (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J) (a : Fin J₁ → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) :
    ∃ k : Fin J₁ → ℤ, (∀ j, k j ≠ 0) ∧
      ∀ (α : ℝ) (x : Fin (J₁ + (q + rest.sum) - 1) → UnitAddCircle),
        ChainCloses q rest (fun n => ∏ j : Fin J₁,
          fourier (k j) (lastCoord (skewIter (J₁ + (q + rest.sum) - 1) α (a j * n) x))) := by
  have hsum : 0 < rest.sum := by
    cases rest with
    | nil => contradiction
    | cons j js =>
      have := hrest j List.mem_cons_self
      rw [List.sum_cons]
      omega
  let d := J₁ + (q + rest.sum) - 1
  have hd : 0 < d := by dsimp only [d]; omega
  obtain ⟨k, hk, _, hdrop⟩ := first_stage_proof a hJ₁ ha ha0 (q + rest.sum)
  refine ⟨k, hk, fun α x => ?_⟩
  obtain ⟨z, hz⟩ := torus_lift_proof hd α x
  have hdeg := (skewPhase_data_proof d α z).1
  have hd_eq : d = q + rest.sum + J₁ - 1 := by dsimp only [d]; omega
  have hQ := (hdrop (skewPhase d α z) (hdeg.trans_eq hd_eq)).1
  rw [← funext (orbit_product_proof a k α x z hz)]
  exact chain_closes_proof q rest _ hQ hrest

end ReturnTimes
