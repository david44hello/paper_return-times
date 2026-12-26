-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Order.LiminfLimsup
public import ReturnTimesLean.Defs.Orders

/-!
# Complex Hilbert-space van der Corput inequalities (Sections 4.1 & 4.2)

Provides the two exact forms of the van der Corput inequality used in the paper:
1. `norm_block_avg_sq_eq`: for any sequence `u : ℕ → H` in a complex inner product space with `‖u n‖ ≤ 1`
   and any `H ≥ 1`,
   `limsup_{N→∞} ‖(1/N) ∑_{n<N} u n‖^2 ≤ limsup_{N→∞} (1/N) ∑_{n<N} ‖(1/H) ∑_{h<H} u (n+h)‖^2`.
2. `limsup_norm_avg_sq_le_block`: expanding the block square gives the standard van der Corput upper bound
   in terms of `1/H` plus `(2/H) ∑_{h=1}^{H-1} (1 - h/H) limsup_{N→∞} |(1/N) ∑_{n<N} ⟪u (n+h), u n⟫|`.
-/

@[expose] public section

namespace ReturnTimes

open Finset Filter Topology
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Shifting a sum over `range N` by `h` changes it by at most `2 * h` when `‖u n‖ ≤ 1`. -/
theorem norm_sum_range_shift_sub_le (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) (N h : ℕ) :
    ‖(∑ n ∈ range N, u (n + h)) - (∑ n ∈ range N, u n)‖ ≤ 2 * (h : ℝ) := by
  have hshift : ∑ n ∈ range N, u (n + h) = ∑ m ∈ Ico h (N + h), u m := by
    refine sum_bij (fun n _ => n + h) (fun n hn => ?_) (fun _ _ _ _ h' => Nat.add_right_cancel h')
      (fun m hm => ⟨m - h, ?_, Nat.sub_add_cancel (mem_Ico.mp hm).1⟩) (fun _ _ => rfl)
    · simp only [mem_range] at hn; exact mem_Ico.mpr ⟨Nat.le_add_left _ _, Nat.add_lt_add_right hn h⟩
    · simp only [mem_Ico] at hm; simp only [mem_range]; omega
  rw [hshift]
  have h1 : range N = Ico 0 N := (Nat.Ico_zero_eq_range N).symm
  rw [h1]
  by_cases hle : h ≤ N
  · have hA : ∑ m ∈ Ico h (N + h), u m = (∑ m ∈ Ico h N, u m) + ∑ m ∈ Ico N (N + h), u m := by
      rw [← sum_Ico_consecutive u hle (Nat.le_add_right N h)]
    have hB : ∑ m ∈ Ico 0 N, u m = (∑ m ∈ Ico 0 h, u m) + ∑ m ∈ Ico h N, u m := by
      rw [← sum_Ico_consecutive u (Nat.zero_le h) hle]
    rw [hA, hB, show (∑ m ∈ Ico h N, u m) + (∑ m ∈ Ico N (N + h), u m) -
        ((∑ m ∈ Ico 0 h, u m) + (∑ m ∈ Ico h N, u m)) =
        (∑ m ∈ Ico N (N + h), u m) - ∑ m ∈ Ico 0 h, u m by abel]
    calc ‖(∑ m ∈ Ico N (N + h), u m) - ∑ m ∈ Ico 0 h, u m‖
        ≤ ‖∑ m ∈ Ico N (N + h), u m‖ + ‖∑ m ∈ Ico 0 h, u m‖ := norm_sub_le _ _
      _ ≤ (∑ m ∈ Ico N (N + h), ‖u m‖) + ∑ m ∈ Ico 0 h, ‖u m‖ :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ _m ∈ Ico N (N + h), (1 : ℝ)) + ∑ _m ∈ Ico 0 h, (1 : ℝ) :=
          add_le_add (sum_le_sum fun m _ => hu m) (sum_le_sum fun m _ => hu m)
      _ = 2 * (h : ℝ) := by simp [Nat.card_Ico]; ring
  · have hlt : N ≤ h := le_of_not_ge hle
    calc ‖(∑ m ∈ Ico h (N + h), u m) - ∑ m ∈ Ico 0 N, u m‖
        ≤ ‖∑ m ∈ Ico h (N + h), u m‖ + ‖∑ m ∈ Ico 0 N, u m‖ := norm_sub_le _ _
      _ ≤ (∑ m ∈ Ico h (N + h), ‖u m‖) + ∑ m ∈ Ico 0 N, ‖u m‖ :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ _m ∈ Ico h (N + h), (1 : ℝ)) + ∑ _m ∈ Ico 0 N, (1 : ℝ) :=
          add_le_add (sum_le_sum fun m _ => hu m) (sum_le_sum fun m _ => hu m)
      _ = 2 * (N : ℝ) := by simp [Nat.card_Ico]; ring
      _ ≤ 2 * (h : ℝ) := by gcongr

/-- Finite-$N$ block average inequality: for `H ≥ 1`, `N ≥ 1`, and `‖u n‖ ≤ 1`,
`‖(1/N) ∑_{n<N} u n‖ ≤ ((1/N) ∑_{n<N} ‖(1/H) ∑_{h<H} u (n+h)‖^2)^(1/2) + 2 H / N`. -/
theorem norm_avg_le_block_avg (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) {H N : ℕ}
    (hH : 0 < H) (hN : 0 < N) :
    ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ≤
      ((N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖) +
        2 * (H : ℝ) / (N : ℝ) := by
  have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hswap : (H : ℂ)⁻¹ • ∑ h ∈ range H, ∑ n ∈ range N, u (n + h) =
      ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h)) := by
    rw [sum_comm, smul_sum]
  have hdiff : ((N : ℂ)⁻¹ • ∑ n ∈ range N, u n) -
      ((N : ℂ)⁻¹ • ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))) =
      ((N : ℂ)⁻¹ * (H : ℂ)⁻¹) • ∑ h ∈ range H,
        ((∑ n ∈ range N, u n) - (∑ n ∈ range N, u (n + h))) := by
    rw [← hswap, ← smul_sub, sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ H,
      smul_sub, smul_sub, ← mul_smul, ← mul_smul,
      show ((N : ℂ)⁻¹ * (H : ℂ)⁻¹) * (H : ℂ) = (N : ℂ)⁻¹ by
        rw [mul_assoc, inv_mul_cancel₀ hH0, mul_one]]
  have hnorm_diff : ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n) -
      ((N : ℂ)⁻¹ • ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h)))‖ ≤
      2 * (H : ℝ) / (N : ℝ) := by
    rw [hdiff, norm_smul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    have hsum : ‖∑ h ∈ range H, ((∑ n ∈ range N, u n) - (∑ n ∈ range N, u (n + h)))‖ ≤
        ∑ h ∈ range H, 2 * (H : ℝ) := by
      calc ‖∑ h ∈ range H, ((∑ n ∈ range N, u n) - (∑ n ∈ range N, u (n + h)))‖
          ≤ ∑ h ∈ range H, ‖(∑ n ∈ range N, u n) - (∑ n ∈ range N, u (n + h))‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ range H, 2 * (h : ℝ) := by
            refine sum_le_sum fun h _ => ?_
            rw [norm_sub_rev]
            exact norm_sum_range_shift_sub_le u hu N h
        _ ≤ ∑ _h ∈ range H, 2 * (H : ℝ) := by
            refine sum_le_sum fun h hh => ?_
            have : h ≤ H := (mem_range.mp hh).le
            gcongr
    have hH0' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    calc (N : ℝ)⁻¹ * (H : ℝ)⁻¹ *
          ‖∑ h ∈ range H, ((∑ n ∈ range N, u n) - (∑ n ∈ range N, u (n + h)))‖
        ≤ (N : ℝ)⁻¹ * (H : ℝ)⁻¹ * (∑ _h ∈ range H, 2 * (H : ℝ)) := by
          gcongr
      _ = 2 * (H : ℝ) / (N : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp [hH0', hN0]
  have htri := norm_le_insert' ((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)
    ((N : ℂ)⁻¹ • ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h)))
  have hmain : ‖(N : ℂ)⁻¹ • ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖ ≤
      (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h)‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  linarith [norm_sub_rev ((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)
    ((N : ℂ)⁻¹ • ∑ n ∈ range N, ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h)))]

/-- Finite-$N$ block-square inequality via Cauchy--Schwarz:
`((1/N) ∑_{n<N} a_n)^2 ≤ (1/N) ∑_{n<N} a_n^2`. -/
theorem sq_cesaro_le_cesaro_sq (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ((N : ℝ)⁻¹ * ∑ n ∈ range N, a n) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, (a n) ^ 2 := by
  have hcs : (∑ n ∈ range N, (1 : ℝ) * a n) ^ 2 ≤
      (∑ _n ∈ range N, (1 : ℝ) ^ 2) * ∑ n ∈ range N, (a n) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
  nlinarith

/-- Expansion of the squared norm of a block average into inner products. -/
theorem norm_block_avg_sq_eq (u : ℕ → E) {H : ℕ} (_hH : 0 < H) (n : ℕ) :
    (‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖ ^ 2 : ℝ) =
      ((((H : ℝ) ^ 2)⁻¹ : ℝ) * ∑ h ∈ range H, ∑ k ∈ range H, ⟪u (n + h), u (n + k)⟫_ℂ).re := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  have hinner : (‖∑ h ∈ range H, u (n + h)‖ ^ 2 : ℝ) =
      (∑ h ∈ range H, ∑ k ∈ range H, ⟪u (n + h), u (n + k)⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum]
    simp only [RCLike.re_to_complex, Complex.re_sum]
  rw [hinner, Complex.re_ofReal_mul]

/-- Asymptotic block van der Corput inequality in a complex inner product space:
for any `1`-bounded sequence `u : ℕ → E` and any `H ≥ 1`,
`limsup_{N→∞} ‖(1/N) ∑_{n<N} u n‖^2 ≤ limsup_{N→∞} (1/N) ∑_{n<N} ‖(1/H) ∑_{h<H} u (n+h)‖^2`. -/
theorem limsup_norm_avg_sq_le_block (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) {H : ℕ} (hH : 0 < H) :
    limsup (fun N : ℕ => ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2) atTop ≤
      limsup (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖ ^ 2) atTop := by
  have hblk_le : ∀ n : ℕ, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖ ≤ 1 := fun n => by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (H : ℝ)⁻¹ * ‖∑ h ∈ range H, u (n + h)‖
        ≤ (H : ℝ)⁻¹ * ∑ h ∈ range H, ‖u (n + h)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (H : ℝ)⁻¹ * ∑ _h ∈ range H, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => hu _) (by positivity)
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hH.ne')
  set B : ℕ → ℝ := fun N =>
    (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖ ^ 2
  set E_err : ℕ → ℝ := fun N => 4 * (H : ℝ) / (N : ℝ) + (2 * (H : ℝ) / (N : ℝ)) ^ 2
  have hpt : ∀ᶠ (N : ℕ) in atTop,
      ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2 ≤ B N + E_err N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := hN
    have h1 := norm_avg_le_block_avg u hu hH hNpos
    set A1 : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖
    have hA1_nn : 0 ≤ A1 := mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
    have hA1_le1 : A1 ≤ 1 := by
      calc A1 ≤ (N : ℝ)⁻¹ * ∑ _n ∈ range N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hblk_le n) (by positivity)
        _ = 1 := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne')
    have hcs := sq_cesaro_le_cesaro_sq (fun n => ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))‖) hNpos
    have hsq : ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2 ≤ (A1 + 2 * (H : ℝ) / (N : ℝ)) ^ 2 := by
      gcongr
    have hHN_nn : 0 ≤ 2 * (H : ℝ) / (N : ℝ) := by positivity
    calc ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2
        ≤ A1 ^ 2 + 2 * A1 * (2 * (H : ℝ) / (N : ℝ)) + (2 * (H : ℝ) / (N : ℝ)) ^ 2 := by linarith
      _ ≤ B N + 2 * 1 * (2 * (H : ℝ) / (N : ℝ)) + (2 * (H : ℝ) / (N : ℝ)) ^ 2 := by
          gcongr
      _ = B N + E_err N := by dsimp only [E_err]; ring
  have hB_bdd_up : IsBoundedUnder (· ≤ ·) atTop B := ⟨1, eventually_map.mpr <| by
    filter_upwards [eventually_ge_atTop 1] with N hN
    calc B N ≤ (N : ℝ)⁻¹ * ∑ _n ∈ range N, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
          have := hblk_le n
          nlinarith [norm_nonneg ((H : ℂ)⁻¹ • ∑ h ∈ range H, u (n + h))]
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')⟩
  have hB_bdd_lo : IsCoboundedUnder (· ≤ ·) atTop B :=
    isCoboundedUnder_le_of_le atTop (fun N =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  have hE_zero : Tendsto E_err atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 4 * (H : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (2 * (H : ℝ) / (N : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).pow 2
    simpa [E_err] using h1.add h2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hE_lt : ∀ᶠ N in atTop, E_err N < ε / 2 :=
    hE_zero.eventually (gt_mem_nhds (by linarith))
  have hB_lt : ∀ᶠ N in atTop, B N < limsup B atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hB_bdd_up
  have hle : limsup (fun N : ℕ => ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2) atTop ≤
      limsup B atTop + ε / 2 + ε / 2 := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun _ => sq_nonneg _)) ?_
    filter_upwards [hpt, hE_lt, hB_lt] with N h1 h2 h3
    linarith
  linarith

end ReturnTimes
