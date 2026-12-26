-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import ReturnTimesLean.Defs.Orders

/-! Section 6.2: the telescoping Hölder bound for Cesàro averages of products
(`holder_telescope` in `Paper/Statements.lean`). -/

@[expose] public section

namespace ReturnTimes

open Finset

/-! ### Elementary facts about real Cesàro averages -/

private lemma cesaro_mono {N : ℕ} {F G : ℕ → ℝ} (h : ∀ n, F n ≤ G n) :
    cesaro N F ≤ cesaro N G := by
  unfold cesaro
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => h n) (by positivity)

private lemma cesaro_nonneg {N : ℕ} {F : ℕ → ℝ} (h : ∀ n, 0 ≤ F n) : 0 ≤ cesaro N F := by
  unfold cesaro
  exact mul_nonneg (by positivity) (sum_nonneg fun n _ => h n)

private lemma cesaro_const_mul (N : ℕ) (c : ℝ) (F : ℕ → ℝ) :
    cesaro N (fun n => c * F n) = c * cesaro N F := by
  unfold cesaro
  rw [← mul_sum]
  ring

private lemma cesaro_add (N : ℕ) (F G : ℕ → ℝ) :
    cesaro N (fun n => F n + G n) = cesaro N F + cesaro N G := by
  unfold cesaro
  rw [sum_add_distrib]
  ring

private lemma cesaro_sum {κ : Type*} (N : ℕ) (S : Finset κ) (F : κ → ℕ → ℝ) :
    cesaro N (fun n => ∑ k ∈ S, F k n) = ∑ k ∈ S, cesaro N (F k) := by
  unfold cesaro
  rw [sum_comm, mul_sum]

private lemma cesaro_const {N : ℕ} (hN : 0 < N) (c : ℝ) : cesaro N (fun _ => c) = c := by
  unfold cesaro
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]

/-! ### Generalized Hölder for the normalized counting measure on `{0, …, N-1}` -/

/-- Weighted AM–GM with slack: if `w ≥ 0` and `∑ w ≤ 1`, then `∏ z^w ≤ ∑ w z + (1 - ∑ w)`. -/
private lemma amgm_slack {ι : Type*} [Fintype ι] (w z : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s ≤ 1) (hz : ∀ s, 0 ≤ z s) :
    ∏ s, z s ^ w s ≤ ∑ s, w s * z s + (1 - ∑ s, w s) := by
  have H := Real.geom_mean_le_arith_mean_weighted (s := (univ : Finset (Option ι)))
    (fun o => o.elim (1 - ∑ s, w s) w) (fun o => o.elim 1 z)
    (by
      intro o _
      cases o with
      | none => simpa using hw1
      | some s => exact hw s)
    (by rw [Fintype.sum_option]; simp)
    (by
      intro o _
      cases o with
      | none => simp
      | some s => exact hz s)
  rw [Fintype.prod_option, Fintype.sum_option] at H
  simp only [Option.elim, Real.one_rpow, one_mul, mul_one] at H
  linarith

/-- Generalized Hölder: for `a ≥ 0`, `p_s ≥ 1`, `∑ 1/p_s ≤ 1`,
`𝔼_{n<N} ∏_s a_s(n) ≤ ∏_s (𝔼_{n<N} a_s(n)^{p_s})^{1/p_s}`. -/
private lemma holder_cesaro {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N) (a : ι → ℕ → ℝ)
    (ha : ∀ s n, 0 ≤ a s n) (p : ι → ℝ) (hp : ∀ s, 1 ≤ p s) (hsum : ∑ s, 1 / p s ≤ 1) :
    cesaro N (fun n => ∏ s, a s n) ≤ ∏ s, (cesaro N (fun n => a s n ^ p s)) ^ (1 / p s) := by
  have hp0 : ∀ s, 0 < p s := fun s => lt_of_lt_of_le one_pos (hp s)
  have hA : ∀ s, 0 ≤ cesaro N (fun n => a s n ^ p s) :=
    fun s => cesaro_nonneg fun n => Real.rpow_nonneg (ha s n) _
  have hRHS : 0 ≤ ∏ s, (cesaro N (fun n => a s n ^ p s)) ^ (1 / p s) :=
    prod_nonneg fun s _ => Real.rpow_nonneg (hA s) _
  by_cases hz : ∃ s, cesaro N (fun n => a s n ^ p s) = 0
  · -- Some factor vanishes on `{0, …, N-1}`, so the left side is `0`.
    obtain ⟨s₀, hs₀⟩ := hz
    have hN' : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    unfold cesaro at hs₀
    have hsum0 := (mul_eq_zero.mp hs₀).resolve_left hN'
    have hzero : ∀ n ∈ range N, a s₀ n = 0 := by
      intro n hn
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun m _ => Real.rpow_nonneg (ha s₀ m) (p s₀))).mp hsum0 n hn
      exact ((Real.rpow_eq_zero_iff_of_nonneg (ha s₀ n)).mp h1).1
    have hlhs : cesaro N (fun n => ∏ s, a s n) = 0 := by
      unfold cesaro
      rw [sum_eq_zero fun n hn => prod_eq_zero (mem_univ s₀) (hzero n hn), mul_zero]
    rw [hlhs]
    exact hRHS
  · simp only [not_exists] at hz
    -- Normalize each factor: `b_s(n) := A_s⁻¹ a_s(n)^{p_s}` has Cesàro mean `1`.
    set A : ι → ℝ := fun s => cesaro N (fun n => a s n ^ p s) with hA_def
    have hApos : ∀ s, 0 < A s := fun s => lt_of_le_of_ne (hA s) (Ne.symm (hz s))
    set K : ℝ := ∏ s, A s ^ (1 / p s) with hK_def
    have hK : 0 ≤ K := prod_nonneg fun s _ => Real.rpow_nonneg (hA s) _
    have hpt : ∀ s n, a s n = A s ^ (1 / p s) * ((A s)⁻¹ * a s n ^ p s) ^ (1 / p s) := by
      intro s n
      rw [← Real.mul_rpow (hA s) (mul_nonneg (inv_nonneg.mpr (hA s))
          (Real.rpow_nonneg (ha s n) _)), mul_inv_cancel_left₀ (hApos s).ne', one_div,
        Real.rpow_rpow_inv (ha s n) (hp0 s).ne']
    have hprod : ∀ n, ∏ s, a s n = K * ∏ s, ((A s)⁻¹ * a s n ^ p s) ^ (1 / p s) := by
      intro n
      rw [hK_def, ← prod_mul_distrib]
      exact prod_congr rfl fun s _ => hpt s n
    have hamgm : ∀ n, ∏ s, ((A s)⁻¹ * a s n ^ p s) ^ (1 / p s) ≤
        ∑ s, 1 / p s * ((A s)⁻¹ * a s n ^ p s) + (1 - ∑ s, 1 / p s) := fun n =>
      amgm_slack (fun s => 1 / p s) (fun s => (A s)⁻¹ * a s n ^ p s)
        (fun s => (one_div_pos.mpr (hp0 s)).le) hsum
        (fun s => mul_nonneg (inv_nonneg.mpr (hA s)) (Real.rpow_nonneg (ha s n) _))
    have hb : ∀ s, cesaro N (fun n => (A s)⁻¹ * a s n ^ p s) = 1 := by
      intro s
      rw [cesaro_const_mul]
      exact inv_mul_cancel₀ (hApos s).ne'
    have hmean : cesaro N (fun n => ∑ s, 1 / p s * ((A s)⁻¹ * a s n ^ p s) +
        (1 - ∑ s, 1 / p s)) = 1 := by
      rw [cesaro_add N (fun n => ∑ s, 1 / p s * ((A s)⁻¹ * a s n ^ p s))
          (fun _ => 1 - ∑ s, 1 / p s),
        cesaro_sum N univ (fun s n => 1 / p s * ((A s)⁻¹ * a s n ^ p s)), cesaro_const hN]
      simp only [cesaro_const_mul, hb, mul_one]
      ring
    calc cesaro N (fun n => ∏ s, a s n)
        = cesaro N (fun n => K * ∏ s, ((A s)⁻¹ * a s n ^ p s) ^ (1 / p s)) := by
          simp only [hprod]
      _ = K * cesaro N (fun n => ∏ s, ((A s)⁻¹ * a s n ^ p s) ^ (1 / p s)) :=
          cesaro_const_mul N K _
      _ ≤ K * cesaro N (fun n => ∑ s, 1 / p s * ((A s)⁻¹ * a s n ^ p s) +
            (1 - ∑ s, 1 / p s)) :=
          mul_le_mul_of_nonneg_left (cesaro_mono hamgm) hK
      _ = K := by rw [hmean, mul_one]

/-- Hölder with one distinguished slot `s₀`. -/
private lemma holder_cesaro_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : 0 < N)
    (s₀ : ι) (X : ℕ → ℝ) (Y : ι → ℕ → ℝ) (hX : ∀ n, 0 ≤ X n) (hY : ∀ s n, 0 ≤ Y s n)
    (p : ι → ℝ) (hp : ∀ s, 1 ≤ p s) (hsum : ∑ s, 1 / p s ≤ 1) :
    cesaro N (fun n => X n * ∏ s ∈ univ.erase s₀, Y s n) ≤
      (cesaro N (fun n => X n ^ p s₀)) ^ (1 / p s₀) *
        ∏ s ∈ univ.erase s₀, (cesaro N (fun n => Y s n ^ p s)) ^ (1 / p s) := by
  have e1 : ∀ n, ∏ s, (if s = s₀ then X n else Y s n) = X n * ∏ s ∈ univ.erase s₀, Y s n := by
    intro n
    rw [← mul_prod_erase _ _ (mem_univ s₀)]
    congr 1
    · simp
    · exact prod_congr rfl fun s hs => by simp [ne_of_mem_erase hs]
  have e2 : ∏ s, (cesaro N (fun n => (if s = s₀ then X n else Y s n) ^ p s)) ^ (1 / p s) =
      (cesaro N (fun n => X n ^ p s₀)) ^ (1 / p s₀) *
        ∏ s ∈ univ.erase s₀, (cesaro N (fun n => Y s n ^ p s)) ^ (1 / p s) := by
    rw [← mul_prod_erase _ _ (mem_univ s₀)]
    congr 1
    · simp
    · exact prod_congr rfl fun s hs => by simp [ne_of_mem_erase hs]
  calc cesaro N (fun n => X n * ∏ s ∈ univ.erase s₀, Y s n)
      = cesaro N (fun n => ∏ s, (if s = s₀ then X n else Y s n)) := by simp only [e1]
    _ ≤ ∏ s, (cesaro N (fun n => (if s = s₀ then X n else Y s n) ^ p s)) ^ (1 / p s) :=
        holder_cesaro N hN (fun s n => if s = s₀ then X n else Y s n)
          (fun s n => by split_ifs <;> simp [hX, hY]) p hp hsum
    _ = _ := e2

/-! ### Telescoping -/

/-- `‖∏ f - ∏ g‖ ≤ ∑_{s₀} ‖f s₀ - g s₀‖ ∏_{s ≠ s₀} ‖f s‖` when `‖g s‖ ≤ ‖f s‖`. -/
private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℂ)
    (hgf : ∀ s, ‖g s‖ ≤ ‖f s‖) :
    ‖∏ s ∈ S, f s - ∏ s ∈ S, g s‖ ≤ ∑ s₀ ∈ S, ‖f s₀ - g s₀‖ * ∏ s ∈ S.erase s₀, ‖f s‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsplit : f a * ∏ s ∈ S, f s - g a * ∏ s ∈ S, g s =
        (f a - g a) * ∏ s ∈ S, f s + g a * (∏ s ∈ S, f s - ∏ s ∈ S, g s) := by ring
    have hrest : ∑ s₀ ∈ S, ‖f s₀ - g s₀‖ * ∏ s ∈ (insert a S).erase s₀, ‖f s‖ =
        ‖f a‖ * ∑ s₀ ∈ S, ‖f s₀ - g s₀‖ * ∏ s ∈ S.erase s₀, ‖f s‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun s₀ hs₀ => ?_
      have hne : a ≠ s₀ := fun h => ha (h ▸ hs₀)
      rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [hsplit, hrest]
    calc ‖(f a - g a) * ∏ s ∈ S, f s + g a * (∏ s ∈ S, f s - ∏ s ∈ S, g s)‖
        ≤ ‖(f a - g a) * ∏ s ∈ S, f s‖ + ‖g a * (∏ s ∈ S, f s - ∏ s ∈ S, g s)‖ :=
          norm_add_le _ _
      _ = ‖f a - g a‖ * ∏ s ∈ S, ‖f s‖ + ‖g a‖ * ‖∏ s ∈ S, f s - ∏ s ∈ S, g s‖ := by
          rw [norm_mul, norm_mul, norm_prod]
      _ ≤ ‖f a - g a‖ * ∏ s ∈ S, ‖f s‖ +
            ‖f a‖ * ∑ s₀ ∈ S, ‖f s₀ - g s₀‖ * ∏ s ∈ S.erase s₀, ‖f s‖ := by
          gcongr
          · exact hgf a

/-! ### The main estimate -/

theorem holder_telescope_proof {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (N : ℕ)
    (hN : 0 < N)
    (u : ℕ → ℂ) (U : ℝ) (hu : ∀ n, ‖u n‖ ≤ U)
    (f g : ι → ℕ → ℂ) (hgf : ∀ s n, ‖g s n‖ ≤ ‖f s n‖)
    (h : κ → ℕ → ℂ) (C : κ → ℝ) (hh : ∀ t n, ‖h t n‖ ≤ C t)
    (p : ι → ℝ) (hp : ∀ s, 1 ≤ p s) (hsum : ∑ s, 1 / p s ≤ 1) :
    ‖cesaro N (fun n => u n * (∏ s, f s n) * ∏ t, h t n) -
        cesaro N (fun n => u n * (∏ s, g s n) * ∏ t, h t n)‖ ≤
      U * (∏ t, C t) * ∑ s₀, (cesaro N (fun n => ‖f s₀ n - g s₀ n‖ ^ p s₀)) ^ (1 / p s₀) *
        ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) := by
  have hU : 0 ≤ U := (norm_nonneg _).trans (hu 0)
  have hC : 0 ≤ ∏ t, C t := prod_nonneg fun t _ => (norm_nonneg _).trans (hh t 0)
  -- Pointwise bound on the difference of the two summands.
  have hpt : ∀ n, ‖u n * (∏ s, f s n) * ∏ t, h t n - u n * (∏ s, g s n) * ∏ t, h t n‖ ≤
      U * (∏ t, C t) *
        ∑ s₀, ‖f s₀ n - g s₀ n‖ * ∏ s ∈ univ.erase s₀, ‖f s n‖ := by
    intro n
    have hT := norm_prod_sub_prod_le univ (fun s => f s n) (fun s => g s n) (fun s => hgf s n)
    have hH : ‖∏ t, h t n‖ ≤ ∏ t, C t := by
      rw [norm_prod]
      gcongr with t
      exact hh t n
    rw [show u n * (∏ s, f s n) * ∏ t, h t n - u n * (∏ s, g s n) * ∏ t, h t n =
        u n * ((∏ s, f s n) - ∏ s, g s n) * ∏ t, h t n by ring, norm_mul, norm_mul]
    calc ‖u n‖ * ‖(∏ s, f s n) - ∏ s, g s n‖ * ‖∏ t, h t n‖
        ≤ U * (∑ s₀, ‖f s₀ n - g s₀ n‖ * ∏ s ∈ univ.erase s₀, ‖f s n‖) * ∏ t, C t :=
          mul_le_mul (mul_le_mul (hu n) hT (norm_nonneg _) hU) hH (norm_nonneg _)
            (mul_nonneg hU (sum_nonneg fun _ _ =>
              mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)))
      _ = _ := by ring
  -- Average the pointwise bound.
  have hcmp : ‖cesaro N (fun n => u n * (∏ s, f s n) * ∏ t, h t n) -
        cesaro N (fun n => u n * (∏ s, g s n) * ∏ t, h t n)‖ ≤
      cesaro N (fun n => U * (∏ t, C t) *
        ∑ s₀, ‖f s₀ n - g s₀ n‖ * ∏ s ∈ univ.erase s₀, ‖f s n‖) := by
    unfold cesaro
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun n _ => hpt n))
      (by positivity)
  refine hcmp.trans ?_
  rw [cesaro_const_mul, cesaro_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s₀ _ => ?_) (mul_nonneg hU hC)
  exact holder_cesaro_erase N hN s₀ (fun n => ‖f s₀ n - g s₀ n‖) (fun s n => ‖f s n‖)
    (fun n => norm_nonneg _) (fun s n => norm_nonneg _) p hp hsum

end ReturnTimes
