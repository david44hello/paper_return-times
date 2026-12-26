-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.VanDerCorput
public import ReturnTimesLean.Infra.ErgodicDecomposition

/-!
# Section 4.1 & Lemma 6.1 — Sharp `L^2` Uniformity Bounds, Target `Z_K`, and Modified Seminorms

Proves four completely self-contained results of the paper directly from `PublishedInputs` and
our postulate-free infrastructure (`Infra.VanDerCorput`, `Infra.ErgodicDecomposition`):
1. `prop_4_1_part1` (Proposition 4.1(1), eq. (4.3)): sharp double-copy `L^2` bound by
   `‖g_j‖_{U^K(S)}^2`.
2. `prop_4_1_part2` (Proposition 4.1(2), eq. (4.4)): sharp arbitrary-weight `L^2` bound by
   `‖g_j‖_{U^{K+1}(S)}`.
3. `cor_4_6_target_zk` (Corollary 4.6): universal target characteristic factor `Z_K(S)`.
4. `lem_6_1_mod_seminorm` (Lemma 6.1, eq. (6.1)): comparison of modified and ordinary seminorms
   `‖v‖_{U^m(T, c)}^{2^m} ≤ |c| ‖v‖_{U^m(T)}^{2^m}` for all `m ≥ 2` and `c ≠ 0`.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal

/-! ### Real sequences -/

private lemma rl_nonneg {u : ℕ → ℝ} (h : ∀ n, 0 ≤ u n) : 0 ≤ limsup u atTop := by
  rw [Filter.limsup_eq]
  refine Real.sInf_nonneg ?_
  intro a ha
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, u n ≤ a from ha).exists
  exact (h n).trans hn

private lemma rl_le {u : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ u n) (h : ∀ᶠ n in atTop, u n ≤ B) :
    limsup u atTop ≤ B := by
  rw [Filter.limsup_eq]
  refine csInf_le ⟨0, ?_⟩ h
  intro a ha
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, u n ≤ a from ha).exists
  exact (h0 n).trans hn

private lemma rl_lt {u : ℕ → ℝ} {B ε : ℝ} (h : ∀ n, u n ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, u n < limsup u atTop + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε)
    (isBoundedUnder_of_eventually_le (a := B) (Eventually.of_forall h))

private lemma rl_mul_mono {u v : ℕ → ℝ} {B C : ℝ} (hC : 0 < C) (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, v n ≤ B) (huv : ∀ n, u n ≤ C * v n) :
    limsup u atTop ≤ C * limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine rl_le hu ?_
  filter_upwards [rl_lt hv (div_pos hε hC)] with n hn
  calc u n ≤ C * v n := huv n
    _ ≤ C * (limsup v atTop + ε / C) := mul_le_mul_of_nonneg_left hn.le hC.le
    _ = C * limsup v atTop + ε := by
        have h : C * (ε / C) = ε := by field_simp
        rw [mul_add, h]

private lemma sum_Icc_symm (F : ℤ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc (-(N : ℤ)) (N : ℤ), F d
      = F 0 + ∑ j ∈ range N, (F ((j : ℤ) + 1) + F (-((j : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
        = insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Icc (-(N : ℤ)) (N : ℤ))) := by
      ext d
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    have h2 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [mem_Icc, mem_insert]
      omega
    have h3 : (-((N : ℤ) + 1)) ∉ Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [mem_Icc]
      omega
    rw [h1, sum_insert h2, sum_insert h3, ih, sum_range_succ]
    ring

private lemma sum_sub_eq (F : ℤ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ∑ k ∈ range N, F ((n : ℤ) - (k : ℤ))
      = ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), F d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun m : ℕ => ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), F d), ← ih, sum_Icc_symm,
      sum_range_succ]
    simp_rw [sum_range_succ _ N]
    rw [sum_add_distrib, sum_add_distrib]
    have e1 : ∑ k ∈ range N, F ((N : ℤ) - (k : ℤ)) = ∑ j ∈ range N, F ((j : ℤ) + 1) := by
      rw [← sum_range_reflect (fun j : ℕ => F ((j : ℤ) + 1)) N]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      congr 1
      omega
    have e2 : ∑ n ∈ range N, F ((n : ℤ) - (N : ℤ)) = ∑ j ∈ range N, F (-((j : ℤ) + 1)) := by
      rw [← sum_range_reflect (fun j : ℕ => F (-((j : ℤ) + 1))) N]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      congr 1
      omega
    rw [e1, e2, sub_self]
    ring

private lemma sum_mul_le (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (c : ℤ) (hc : c ≠ 0) (m : ℕ) :
    ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), a (c * d)
      ≤ ∑ k ∈ Icc (-((c.natAbs * m : ℕ) : ℤ)) ((c.natAbs * m : ℕ) : ℤ), a k := by
  have hinj : Set.InjOn (fun d : ℤ => c * d) (Icc (-(m : ℤ)) (m : ℤ) : Finset ℤ) :=
    fun x _ y _ h => mul_left_cancel₀ hc h
  rw [← sum_image (f := a) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ha k
  intro k hk
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hk
  rw [mem_Icc] at hd ⊢
  have h1 : |c * d| ≤ |c| * (m : ℤ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hd) (abs_nonneg c)
  have h2 : ((c.natAbs * m : ℕ) : ℤ) = |c| * (m : ℤ) := by
    rw [Nat.cast_mul, Int.natCast_natAbs]
  rw [h2]
  exact abs_le.1 h1

private lemma fejer_limsup (a : ℤ → ℝ) {B : ℝ} (ha : ∀ k, 0 ≤ a k) (haB : ∀ k, a k ≤ B)
    (c : ℤ) (hc : c ≠ 0) (A : ℝ)
    (hA : ∀ N : ℕ, 0 < N →
      A ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), a (c * d)) :
    A ≤ (c.natAbs : ℝ) * limsup (fun H : ℕ =>
      (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a h) / (2 * (H : ℝ) + 1)) atTop := by
  set u : ℕ → ℝ := fun H => (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a h) / (2 * (H : ℝ) + 1) with hu
  have hcard : ∀ H : ℕ, ((Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) = 2 * (H : ℝ) + 1 := by
    intro H
    have : (Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
      rw [Int.card_Icc]
      omega
    rw [this]
    norm_num
  have hB : 0 ≤ B := (ha 0).trans (haB 0)
  have hsumB : ∀ (f : ℤ → ℤ) (H : ℕ),
      ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a (f h) ≤ (2 * (H : ℝ) + 1) * B := by
    intro f H
    calc ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a (f h) ≤ ∑ _h ∈ Icc (-(H : ℤ)) (H : ℤ), B :=
          sum_le_sum fun h _ => haB _
      _ = (2 * (H : ℝ) + 1) * B := by rw [sum_const, nsmul_eq_mul, hcard]
  have hpos : ∀ H : ℕ, (0 : ℝ) < 2 * (H : ℝ) + 1 := fun H => by positivity
  have hu0 : ∀ H, 0 ≤ u H := fun H => div_nonneg (sum_nonneg fun h _ => ha h) (hpos H).le
  have huB : ∀ H, u H ≤ B := fun H => by
    rw [hu]
    exact (div_le_iff₀ (hpos H)).2 ((hsumB (fun h => h) H).trans_eq (mul_comm _ _))
  have hL : 0 ≤ limsup u atTop := rl_nonneg hu0
  set L := limsup u atTop with hLdef
  set q : ℝ := (c.natAbs : ℝ) with hq
  have hc' : 0 < c.natAbs := Int.natAbs_pos.2 hc
  have hq1 : 1 ≤ c.natAbs := hc'
  have hqpos : 0 < q := by
    rw [hq]
    exact_mod_cast hc'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / q := div_pos hε hqpos
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (rl_lt huB hε')
  rw [← hLdef] at hH₀
  set M : ℝ := L + ε / q with hM
  have hM0 : 0 < M := add_pos_of_nonneg_of_pos hL hε'
  set D : ℝ := (H₀ : ℝ) * ((2 * (H₀ : ℝ) + 1) * B) with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hterm : ∀ m : ℕ, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), a (c * d)
      ≤ (if m < H₀ then (2 * (H₀ : ℝ) + 1) * B else 0) + (2 * q * (m : ℝ) + 1) * M := by
    intro m
    by_cases hm : m < H₀
    · rw [if_pos hm]
      have h1 := hsumB (fun d => c * d) m
      have h2 : (m : ℝ) ≤ H₀ := by exact_mod_cast hm.le
      have h3 : (2 * (m : ℝ) + 1) * B ≤ (2 * (H₀ : ℝ) + 1) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hB
      have h4 : 0 ≤ (2 * q * (m : ℝ) + 1) * M := by positivity
      linarith
    · rw [if_neg hm, zero_add]
      refine (sum_mul_le a ha c hc m).trans ?_
      have h1 : H₀ ≤ c.natAbs * m :=
        (not_lt.1 hm).trans (Nat.le_mul_of_pos_left m hq1)
      have h2 : (∑ k ∈ Icc (-((c.natAbs * m : ℕ) : ℤ)) ((c.natAbs * m : ℕ) : ℤ), a k)
          / (2 * ((c.natAbs * m : ℕ) : ℝ) + 1) ≤ M := (hH₀ _ h1).le
      have h3 := (div_le_iff₀ (hpos (c.natAbs * m))).1 h2
      refine h3.trans_eq ?_
      rw [Nat.cast_mul, ← hq]
      ring
  have hsum : ∀ N : ℕ, ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), a (c * d)
      ≤ D + (q * (N : ℝ) ^ 2 + N) * M := by
    intro N
    have hs1 : ∑ m ∈ range N, (if m < H₀ then (2 * (H₀ : ℝ) + 1) * B else 0) ≤ D := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((range N).filter fun m => m < H₀) ⊆ range H₀ := by
        intro m hm
        exact mem_range.2 (mem_filter.1 hm).2
      have h := card_le_card this
      rw [card_range] at h
      exact_mod_cast h
    have hs2 : ∀ N : ℕ, ∑ m ∈ range N, (2 * q * (m : ℝ) + 1) * M ≤ (q * (N : ℝ) ^ 2 + N) * M := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]
        push_cast
        nlinarith [mul_pos hqpos hM0]
    calc ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), a (c * d)
        ≤ ∑ m ∈ range N, ((if m < H₀ then (2 * (H₀ : ℝ) + 1) * B else 0)
            + (2 * q * (m : ℝ) + 1) * M) := sum_le_sum fun m _ => hterm m
      _ ≤ D + (q * (N : ℝ) ^ 2 + N) * M := by
          rw [sum_add_distrib]
          exact add_le_add hs1 (hs2 N)
  have hfin : ∀ N : ℕ, 0 < N → A ≤ (D + M) * ((N : ℝ))⁻¹ + q * M := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hle : ((N : ℝ) ^ 2)⁻¹ * D ≤ D * (N : ℝ)⁻¹ := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hD0
      exact inv_anti₀ hN' (by nlinarith)
    calc A ≤ ((N : ℝ) ^ 2)⁻¹ * (D + (q * (N : ℝ) ^ 2 + N) * M) :=
          (hA N hN).trans (mul_le_mul_of_nonneg_left (hsum N) (by positivity))
      _ = ((N : ℝ) ^ 2)⁻¹ * D + M * (N : ℝ)⁻¹ + q * M := by
          field_simp <;> ring
      _ ≤ (D + M) * ((N : ℝ))⁻¹ + q * M := by
          rw [add_mul]
          linarith
  have hlim : Tendsto (fun N : ℕ => (D + M) * ((N : ℝ))⁻¹ + q * M) atTop (𝓝 (q * M)) := by
    have h := ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D + M)).add_const (q * M)
    simpa using h
  have hAle : A ≤ q * M :=
    ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun N hN => hfin N hN)
  refine hAle.trans_eq ?_
  have h : q * (ε / q) = ε := by field_simp
  rw [hM, mul_add, h]

/-- Symmetric averages of an even sequence from one-sided ones. -/
private lemma tendsto_symm_avg (p : ℤ → ℝ) (hp : ∀ h, p (-h) = p h) {Q : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, p (n : ℤ)) atTop (𝓝 Q)) :
    Tendsto (fun H : ℕ => (∑ d ∈ Icc (-(H : ℤ)) (H : ℤ), p d) / (2 * (H : ℝ) + 1))
      atTop (𝓝 Q) := by
  have h1 : Tendsto (fun H : ℕ => (((H + 1 : ℕ) : ℝ))⁻¹ * ∑ n ∈ range (H + 1), p (n : ℤ))
      atTop (𝓝 Q) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun H : ℕ => (2 * (H : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)
  have h3 : Tendsto (fun H : ℕ => (1 + (2 * (H : ℝ) + 1)⁻¹) *
      ((((H + 1 : ℕ) : ℝ))⁻¹ * ∑ n ∈ range (H + 1), p (n : ℤ)) - p 0 * (2 * (H : ℝ) + 1)⁻¹)
      atTop (𝓝 ((1 + 0) * Q - p 0 * 0)) :=
    ((h2.const_add 1).mul h1).sub (h2.const_mul (p 0))
  have h4 : (1 + 0) * Q - p 0 * 0 = Q := by ring
  rw [h4] at h3
  refine h3.congr fun H => ?_
  rw [sum_Icc_symm, sum_range_succ']
  simp_rw [hp, ← two_mul]
  rw [← mul_sum]
  have hz : ((0 : ℕ) : ℤ) = 0 := rfl
  have hc : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := fun n => by simp
  simp_rw [hc]
  try rw [hz]
  generalize ∑ n ∈ range H, p ((n : ℤ) + 1) = s
  have hH1 : ((H + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hH2 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hH1 ⊢
  field_simp <;> ring

/-! ### Bounded observables and shifts -/

section Aux

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma toReal_eLpNorm_two_sq {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have e2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf, e2]
  have h : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have e3 : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h, e3, Real.rpow_one]
  exact integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two ‖f x‖)

private lemma exists_ae_bound {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h := enorm_ae_le_eLpNormEssSup f μ
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  filter_upwards [h] with x hx
  have h1 := ENNReal.toReal_mono hf.eLpNorm_ne_top hx
  simpa using h1

private lemma asm_conj {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => conj (f x)) μ :=
  Complex.continuous_conj.comp_aestronglyMeasurable hf

private lemma asm_shift (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (k : ℤ) :
    AEStronglyMeasurable (fun x => f (intIter T k x)) μ :=
  hf.comp_measurePreserving (measurePreserving_intIter T hT k)

private lemma bdd_shift (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ} {M : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (k : ℤ) : ∀ᵐ x ∂μ, ‖f (intIter T k x)‖ ≤ M :=
  (measurePreserving_intIter T hT k).quasiMeasurePreserving.ae hb

/-- The multiplicative derivative `(f ∘ T^k) * conj f`. -/
private noncomputable def shp (T : X ≃ᵐ X) (k : ℤ) (f : X → ℂ) : X → ℂ :=
  fun x => f (intIter T k x) * conj (f x)

private lemma shp_asm (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (k : ℤ) : AEStronglyMeasurable (shp T k f) μ :=
  (asm_shift T hT hf k).mul (asm_conj hf)

private lemma shp_bdd (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ} {M : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (k : ℤ) : ∀ᵐ x ∂μ, ‖shp T k f x‖ ≤ M * M := by
  filter_upwards [bdd_shift T hT hb k, hb] with x h1 h2
  have h3 : ‖shp T k f x‖ = ‖f (intIter T k x)‖ * ‖f x‖ := by
    simp [shp]
  rw [h3]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

private lemma integral_shift (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (k : ℤ) (F : X → ℂ) :
    ∫ x, F (intIter T k x) ∂μ = ∫ x, F x ∂μ := by
  have h := (measurePreserving_intIterEquiv T hT k).integral_comp' F
  simpa only [intIterEquiv_apply] using h

private lemma intIter_iterate (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    (intIter T 1)^[n] x = intIter T (n : ℤ) x := by
  induction n with
  | zero => exact (intIter_zero T x).symm
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by
      push_cast
      ring
    rw [Function.iterate_succ_apply', ih, h, intIter_add]

/-- The derivative identity `f_h(T^a) conj f_h(T^b) = (f_{a-b}(T^h) conj f_{a-b}) ∘ T^b`. -/
private lemma integral_shp_swap (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (f : X → ℂ)
    (h a b : ℤ) :
    ∫ x, shp T h f (intIter T a x) * conj (shp T h f (intIter T b x)) ∂μ
      = ∫ x, shp T (a - b) f (intIter T h x) * conj (shp T (a - b) f x) ∂μ := by
  rw [← integral_shift T hT b
    (fun x => shp T (a - b) f (intIter T h x) * conj (shp T (a - b) f x))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : intIter T (a - b) (intIter T h (intIter T b x)) = intIter T h (intIter T a x) := by
    rw [← intIter_add, ← intIter_add, ← intIter_add]
    congr 1
    ring
  have e2 : intIter T (a - b) (intIter T b x) = intIter T a x := by
    rw [← intIter_add]
    congr 1
    ring
  simp only [shp, e1, e2, map_mul, Complex.conj_conj]
  ring

/-! ### Conditional expectations on invariant sets -/

variable [IsProbabilityMeasure μ]

private lemma condExp_comp_inv {R : X → X} (hR : MeasurePreserving R μ μ) {f : X → ℂ}
    (hf : Integrable f μ) :
    μ[fun x => f (R x) | MeasurableSpace.invariants R] =ᵐ[μ]
      μ[f | MeasurableSpace.invariants R] := by
  have hm := MeasurableSpace.invariants_le R
  have hf' : Integrable (fun x => f (R x)) μ := (hR.integrable_comp hf.aestronglyMeasurable).2 hf
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hs' := MeasurableSpace.measurableSet_invariants.1 hs
  have hfm : AEStronglyMeasurable f (Measure.map R μ) := by
    rw [hR.map_eq]
    exact hf.aestronglyMeasurable
  have h := setIntegral_map hs'.1 hfm hR.measurable.aemeasurable
  rw [hR.map_eq, hs'.2] at h
  rw [setIntegral_condExp hm hf' hs]
  exact h.symm

private lemma condExp_iter (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (c : ℤ) {f : X → ℂ}
    (hf : Integrable f μ) (n : ℕ) :
    μ[fun x => f (intIter T (c * (n : ℤ)) x) | MeasurableSpace.invariants (intIter T c)] =ᵐ[μ]
      μ[f | MeasurableSpace.invariants (intIter T c)] := by
  induction n with
  | zero =>
    have h : (fun x => f (intIter T (c * ((0 : ℕ) : ℤ)) x)) = f := by
      funext x
      rw [Nat.cast_zero, mul_zero, intIter_zero]
    rw [h]
  | succ n ih =>
    have h : (fun x => f (intIter T (c * ((n + 1 : ℕ) : ℤ)) x))
        = fun x => (fun y => f (intIter T (c * (n : ℤ)) y)) (intIter T c x) := by
      funext x
      have h1 : c * ((n + 1 : ℕ) : ℤ) = c * (n : ℤ) + c := by
        push_cast
        ring
      rw [h1, intIter_add]
    have hint : Integrable (fun y => f (intIter T (c * (n : ℤ)) y)) μ :=
      ((measurePreserving_intIter T hT (c * (n : ℤ))).integrable_comp
        hf.aestronglyMeasurable).2 hf
    rw [h]
    exact (condExp_comp_inv (measurePreserving_intIter T hT c) hint).trans ih

/-- Fejer-type bound for the invariant projection, valid for every length `N`. -/
private lemma condExp_sq_le (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (c : ℤ) {f : X → ℂ}
    {M : ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) {N : ℕ} (hN : 0 < N) :
    (eLpNorm (μ[f | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ n ∈ range N, ∑ k ∈ range N,
        (∫ x, f (intIter T (c * (n : ℤ)) x) * conj (f (intIter T (c * (k : ℤ)) x)) ∂μ).re := by
  have hN0 : (N : ℂ) ≠ 0 := by
    exact_mod_cast hN.ne'
  have hfi : Integrable f μ := Integrable.of_bound hf M hb
  let F : ℕ → X → ℂ := fun n x => f (intIter T (c * (n : ℤ)) x)
  have hFm : ∀ n, AEStronglyMeasurable (F n) μ := fun n => asm_shift T hT hf _
  have hFb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ M := fun n => bdd_shift T hT hb _
  have hFi : ∀ n, Integrable (F n) μ := fun n => Integrable.of_bound (hFm n) M (hFb n)
  have hF2 : ∀ n, MemLp (F n) 2 μ := fun n => MemLp.of_bound (hFm n) M (hFb n)
  let G : X → ℂ := (N : ℂ)⁻¹ • ∑ n ∈ range N, F n
  have hG2 : MemLp G 2 μ := (memLp_finsetSum' (range N) fun n _ => hF2 n).const_smul _
  have hGx : ∀ x, G x = (N : ℂ)⁻¹ * ∑ n ∈ range N, F n x := by
    intro x
    simp only [G, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h1 : μ[G | MeasurableSpace.invariants (intIter T c)] =ᵐ[μ]
      μ[f | MeasurableSpace.invariants (intIter T c)] := by
    refine (condExp_smul ((N : ℂ)⁻¹) (∑ n ∈ range N, F n) _).trans ?_
    have h2 := condExp_finsetSum (s := range N) (f := F) (fun n _ => hFi n)
      (MeasurableSpace.invariants (intIter T c))
    have h3 : ∀ᵐ x ∂μ, ∀ n : ℕ, (μ[F n | MeasurableSpace.invariants (intIter T c)]) x
        = (μ[f | MeasurableSpace.invariants (intIter T c)]) x :=
      ae_all_iff.2 fun n => condExp_iter T hT c hfi n
    filter_upwards [h2, h3] with x hx hx3
    have h10 : ∑ n ∈ range N, (μ[F n | MeasurableSpace.invariants (intIter T c)]) x
        = ∑ _n ∈ range N, (μ[f | MeasurableSpace.invariants (intIter T c)]) x :=
      Finset.sum_congr rfl fun n _ => hx3 n
    rw [Pi.smul_apply, hx, Finset.sum_apply, h10, sum_const,
      card_range, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  rw [← eLpNorm_congr_ae h1]
  have h4 : (eLpNorm (μ[G | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal
      ≤ (eLpNorm G 2 μ).toReal :=
    ENNReal.toReal_mono hG2.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm G one_le_two)
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2).trans (le_of_eq ?_)
  rw [toReal_eLpNorm_two_sq hG2.aestronglyMeasurable]
  have hpt : ∀ x, ((‖G x‖ ^ 2 : ℝ) : ℂ)
      = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ range N, ∑ k ∈ range N, F n x * conj (F k x) := by
    intro x
    have h5 : ((‖G x‖ ^ 2 : ℝ) : ℂ) = G x * conj (G x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h6 : conj (G x) = (N : ℂ)⁻¹ * ∑ k ∈ range N, conj (F k x) := by
      rw [hGx, map_mul, map_inv₀, map_natCast, map_sum]
    have h7 : ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ * (N : ℂ)⁻¹ := by
      push_cast
      rw [sq, mul_inv]
    rw [h5, h6, hGx, h7, mul_mul_mul_comm, sum_mul_sum]
  have hFF : ∀ n k, Integrable (fun x => F n x * conj (F k x)) μ := by
    intro n k
    refine Integrable.of_bound ((hFm n).mul (asm_conj (hFm k))) (M * M) ?_
    filter_upwards [hFb n, hFb k] with x hx hy
    have h8 : ‖F n x * conj (F k x)‖ = ‖F n x‖ * ‖F k x‖ := by simp
    rw [h8]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have hE : ((∫ x, ‖G x‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ range N, ∑ k ∈ range N,
          ∫ x, F n x * conj (F k x) ∂μ := by
    have h9 : ((∫ x, ‖G x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x, ((‖G x‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      (integral_ofReal (𝕜 := ℂ)).symm
    have h10 : ∫ x, ((‖G x‖ ^ 2 : ℝ) : ℂ) ∂μ = ∫ x, ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        ∑ n ∈ range N, ∑ k ∈ range N, F n x * conj (F k x) ∂μ :=
      integral_congr_ae (Eventually.of_forall hpt)
    rw [h9, h10, integral_const_mul,
      integral_finsetSum _ fun n _ => integrable_finsetSum _ fun k _ => hFF n k]
    congr 1
    exact Finset.sum_congr rfl fun n _ => integral_finsetSum _ fun k _ => hFF n k
  have hR := congrArg Complex.re hE
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hR
  rw [hR]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by
    first
      | exact Complex.re_sum _ _
      | exact Complex.re_sum _
/-! ### The mean ergodic theorem for the invariant σ-algebra -/

/-- An almost invariant function is measurable for the strictly invariant sets, up to a.e. -/
private lemma asm_invariants (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {p : X → ℂ}
    (hp : AEStronglyMeasurable p μ) (hinv : ∀ᵐ x ∂μ, p (intIter T 1 x) = p x) :
    AEStronglyMeasurable[MeasurableSpace.invariants (intIter T 1)] p μ := by
  let q : X → ℂ := hp.mk p
  have hq : Measurable q := hp.stronglyMeasurable_mk.measurable
  have hpq : ∀ᵐ x ∂μ, p x = q x := hp.ae_eq_mk
  have hq1 : ∀ᵐ x ∂μ, q (intIter T 1 x) = q x := by
    filter_upwards [hinv, hpq,
      (measurePreserving_intIter T hT 1).quasiMeasurePreserving.ae hpq] with x h1 h2 h3
    rw [← h3, h1, h2]
  have hall : ∀ n : ℤ, ∀ᵐ x ∂μ, q (intIter T n x) = q x := by
    intro n
    induction n using Int.induction_on with
    | zero => exact Eventually.of_forall fun x => by rw [intIter_zero]
    | succ i ih =>
      filter_upwards [hq1,
        (measurePreserving_intIter T hT 1).quasiMeasurePreserving.ae ih] with x h1 h2
      rw [intIter_add, h2, h1]
    | pred i ih =>
      filter_upwards [(measurePreserving_intIter T hT (-1)).quasiMeasurePreserving.ae ih,
        (measurePreserving_intIter T hT (-1)).quasiMeasurePreserving.ae hq1] with x h1 h2
      have h3 : intIter T 1 (intIter T (-1) x) = x := by
        rw [← intIter_add, add_neg_cancel, intIter_zero]
      rw [h3] at h2
      rw [sub_eq_add_neg, intIter_add, h1, ← h2]
  let Z : Set X := ⋂ n : ℤ, {x | q (intIter T n x) = q x}
  have hZm : MeasurableSet Z :=
    MeasurableSet.iInter fun n => measurableSet_eq_fun (hq.comp (measurable_intIter T n)) hq
  have hZmem : ∀ x, x ∈ Z ↔ ∀ n : ℤ, q (intIter T n x) = q x := fun x => Set.mem_iInter
  have hZinv : ∀ x, intIter T 1 x ∈ Z ↔ x ∈ Z := by
    intro x
    rw [hZmem, hZmem]
    constructor
    · intro h n
      have h1 := h (n - 1)
      have h2 := h (-1)
      rw [← intIter_add] at h1 h2
      rw [sub_add_cancel] at h1
      rw [neg_add_cancel, intIter_zero] at h2
      rw [h1, h2]
    · intro h n
      rw [← intIter_add, h (n + 1), h 1]
  have hr : (Z.indicator q) ∘ (intIter T 1) = Z.indicator q := by
    funext x
    show Z.indicator q (intIter T 1 x) = Z.indicator q x
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hZinv x).2 hx)]
      exact (hZmem x).1 hx 1
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((hZinv x).1 h)]
  have hrm : Measurable[MeasurableSpace.invariants (intIter T 1)] (Z.indicator q) :=
    MeasurableSpace.measurable_invariants_dom.2 ⟨hq.indicator hZm, fun s _ => by rw [hr]⟩
  refine ⟨Z.indicator q, hrm.stronglyMeasurable, ?_⟩
  filter_upwards [hpq, ae_all_iff.2 hall] with x h1 h2
  rw [Set.indicator_of_mem ((hZmem x).2 h2), h1]

private lemma inner_toLp_eq {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

/-- Correlations `Re ∫ g(T^h x) conj (g x)`. -/
private noncomputable def corr (μ : Measure X) (T : X ≃ᵐ X) (g : X → ℂ) (h : ℤ) : ℝ :=
  (∫ x, g (intIter T h x) * conj (g x) ∂μ).re

private lemma corr_neg (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (g : X → ℂ) (h : ℤ) :
    corr μ T g (-h) = corr μ T g h := by
  have h1 : ∫ x, g (intIter T (-h) x) * conj (g x) ∂μ
      = conj (∫ x, g (intIter T h x) * conj (g x) ∂μ) := by
    rw [← integral_shift T hT h (fun x => g (intIter T (-h) x) * conj (g x)), ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : intIter T (-h) (intIter T h x) = x := by
      rw [← intIter_add, neg_add_cancel, intIter_zero]
    simp only [e, map_mul, Complex.conj_conj]
    ring
  unfold corr
  rw [h1, Complex.conj_re]

private lemma tendsto_corr_avg (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {g : X → ℂ} {M : ℝ}
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, corr μ T g (n : ℤ)) atTop
      (𝓝 ((eLpNorm (μ[g | MeasurableSpace.invariants (intIter T 1)]) 2 μ).toReal ^ 2)) := by
  have hR : MeasurePreserving (intIter T 1) μ μ := measurePreserving_intIter T hT 1
  have hm := MeasurableSpace.invariants_le (intIter T 1)
  have hg2 : MemLp g 2 μ := MemLp.of_bound hg M hb
  have hgi : Integrable g μ := Integrable.of_bound hg M hb
  let G : Lp ℂ 2 μ := hg2.toLp g
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℂ (intIter T 1) hR).toContinuousLinearMap
  have hUf : (U : Lp ℂ 2 μ → Lp ℂ 2 μ) = Lp.compMeasurePreserving (intIter T 1) hR := rfl
  have hU1 : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hUn : ∀ n : ℕ, U^[n] G = (hg2.comp_measurePreserving (hR.iterate n)).toLp _ := by
    intro n
    rw [hUf, Lp.compMeasurePreserving_iterate hR n]
    rfl
  have hin : ∀ n : ℕ, (inner ℂ G (U^[n] G)).re = corr μ T g (n : ℤ) := by
    intro n
    rw [hUn n]
    refine (congrArg Complex.re
      (inner_toLp_eq hg2 (hg2.comp_measurePreserving (hR.iterate n)))).trans ?_
    refine congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [Function.comp_apply, intIter_iterate]
  let K := U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  let P : Lp ℂ 2 μ := (K.orthogonalProjectionOnto G : Lp ℂ 2 μ)
  have hconv : Tendsto (birkhoffAverage ℂ U _root_.id · G) atTop (𝓝 P) :=
    U.tendsto_birkhoffAverage_orthogonalProjection hU1 G
  have hPfix : U P = P := (K.orthogonalProjectionOnto G).2
  have hPinv : ∀ᵐ x ∂μ, (P : X → ℂ) (intIter T 1 x) = (P : X → ℂ) x := by
    have h1 : (U P : X → ℂ) =ᵐ[μ] (P : X → ℂ) ∘ (intIter T 1) :=
      Lp.coeFn_compMeasurePreserving P hR
    rw [hPfix] at h1
    exact h1.symm
  have hPi : Integrable (P : X → ℂ) μ := (Lp.memLp P).integrable one_le_two
  -- the projection is the conditional expectation
  have hPE : (P : X → ℂ) =ᵐ[μ] μ[g | MeasurableSpace.invariants (intIter T 1)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun s _ _ => hPi.integrableOn)
      (fun s hs _ => ?_) (asm_invariants T hT (Lp.aestronglyMeasurable P) hPinv)
    have hs' := MeasurableSpace.measurableSet_invariants.1 hs
    have hsx : ∀ x, intIter T 1 x ∈ s ↔ x ∈ s := fun x => Set.ext_iff.1 hs'.2 x
    let I : Lp ℂ 2 μ := indicatorConstLp 2 hs'.1 (measure_ne_top μ s) (1 : ℂ)
    have hI : U I = I := by
      apply Lp.ext
      have a1 : (U I : X → ℂ) =ᵐ[μ] (I : X → ℂ) ∘ (intIter T 1) :=
        Lp.coeFn_compMeasurePreserving I hR
      have a2 : (I : X → ℂ) =ᵐ[μ] s.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
      have a3 := hR.quasiMeasurePreserving.ae_eq_comp a2
      filter_upwards [a1, a2, a3] with x b1 b2 b3
      rw [b1, b3, b2, Function.comp_apply]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hsx x).2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((hsx x).1 h)]
    have hIK : I ∈ K := hI
    have h2 : inner ℂ I P = inner ℂ I G :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨I, hIK⟩ : K) G
    have k1 : inner ℂ I P = ∫ x in s, (P : X → ℂ) x ∂μ :=
      L2.inner_indicatorConstLp_one hs'.1 (measure_ne_top μ s) P
    have k2 : inner ℂ I G = ∫ x in s, (G : X → ℂ) x ∂μ :=
      L2.inner_indicatorConstLp_one hs'.1 (measure_ne_top μ s) G
    rw [k1, k2] at h2
    rw [h2]
    exact setIntegral_congr_ae hs'.1 (hg2.coeFn_toLp.mono fun x hx _ => hx)
  have hlimval : (inner ℂ G P).re
      = (eLpNorm (μ[g | MeasurableSpace.invariants (intIter T 1)]) 2 μ).toReal ^ 2 := by
    have h3 : inner ℂ (K.orthogonalProjectionOnto G) (K.orthogonalProjectionOnto G)
        = inner ℂ G P :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K.orthogonalProjectionOnto G) G
    have h4 : (inner ℂ P P).re = ‖P‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) P
    rw [← h3]
    refine Eq.trans h4 ?_
    rw [Lp.norm_def, eLpNorm_congr_ae hPE]
  have hinner : Tendsto (fun N : ℕ => (inner ℂ G (birkhoffAverage ℂ U _root_.id N G)).re) atTop
      (𝓝 (inner ℂ G P).re) :=
    (Complex.continuous_re.tendsto _).comp (((innerSL ℂ G).continuous.tendsto P).comp hconv)
  rw [hlimval] at hinner
  refine hinner.congr fun N => ?_
  have h5 : birkhoffAverage ℂ U _root_.id N G = (N : ℂ)⁻¹ • ∑ n ∈ range N, U^[n] G := rfl
  have h6 : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [h5, inner_smul_right, inner_sum, h6, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => hin n

/-! ### Basic bounds for the modified seminorm powers -/

private lemma upm_one (T : X ≃ᵐ X) (c : ℤ) (f : X → ℂ) :
    uniformityPowerMod μ T c 1 f =
      (eLpNorm (μ[f | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal ^ 2 := by
  first
    | rfl
    | simp only [uniformityPowerMod]

private lemma upm_succ (T : X ≃ᵐ X) (c : ℤ) (l : ℕ) (f : X → ℂ) :
    uniformityPowerMod μ T c (l + 2) f = limsup (fun H : ℕ =>
      (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), uniformityPowerMod μ T c (l + 1) (shp T h f)) /
        (2 * (H : ℝ) + 1)) atTop := by
  first
    | rfl
    | simp only [uniformityPowerMod, shp]

private lemma upm_nonneg (T : X ≃ᵐ X) (c : ℤ) (l : ℕ) :
    ∀ f : X → ℂ, 0 ≤ uniformityPowerMod μ T c (l + 1) f := by
  induction l with
  | zero =>
    intro f
    rw [zero_add, upm_one]
    exact sq_nonneg _
  | succ l ih =>
    intro f
    rw [upm_succ]
    exact rl_nonneg fun H => div_nonneg (sum_nonneg fun h _ => ih _) (by positivity)

private lemma upm_one_le (T : X ≃ᵐ X) (c : ℤ) {f : X → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    uniformityPowerMod μ T c 1 f ≤ M ^ 2 := by
  rw [upm_one]
  have h2 : MemLp f 2 μ := MemLp.of_bound hf M hb
  have h4 : (eLpNorm (μ[f | MeasurableSpace.invariants (intIter T c)]) 2 μ).toReal
      ≤ (eLpNorm f 2 μ).toReal :=
    ENNReal.toReal_mono h2.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm f one_le_two)
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2).trans ?_
  rw [toReal_eLpNorm_two_sq hf]
  calc ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ _x, M ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (integrable_const _) ?_
        filter_upwards [hb] with x hx
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = M ^ 2 := by simp

private lemma symm_avg_le {F : ℤ → ℝ} {B : ℝ} (hF : ∀ h, F h ≤ B) (H : ℕ) :
    (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), F h) / (2 * (H : ℝ) + 1) ≤ B := by
  have hc : (Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]
    omega
  rw [div_le_iff₀ (by positivity)]
  calc ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), F h ≤ ∑ _h ∈ Icc (-(H : ℤ)) (H : ℤ), B :=
        sum_le_sum fun h _ => hF h
    _ = B * (2 * (H : ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma upm_bdd (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (c : ℤ) (l : ℕ) :
    ∀ M : ℝ, ∃ B : ℝ, ∀ f : X → ℂ, AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ ≤ M) →
      uniformityPowerMod μ T c (l + 1) f ≤ B := by
  induction l with
  | zero =>
    intro M
    exact ⟨M ^ 2, fun f hf hb => upm_one_le T c hf hb⟩
  | succ l ih =>
    intro M
    obtain ⟨B, hB⟩ := ih (M * M)
    refine ⟨B, fun f hf hb => ?_⟩
    rw [upm_succ]
    refine rl_le (fun H => div_nonneg (sum_nonneg fun h _ => upm_nonneg T c l _) (by positivity))
      (Eventually.of_forall fun H => symm_avg_le (fun h => ?_) H)
    exact hB _ (shp_asm T hT hf h) (shp_bdd T hT hb h)

/-! ### The comparison of seminorms -/

private lemma rl_le_of_tendsto {u w : ℕ → ℝ} {L : ℝ} (hu : ∀ n, 0 ≤ u n) (huw : ∀ n, u n ≤ w n)
    (hw : Tendsto w atTop (𝓝 L)) : limsup u atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => rl_le hu ?_
  filter_upwards [hw.eventually (gt_mem_nhds (lt_add_of_pos_right L hε))] with n hn
  exact (huw n).trans (le_of_lt hn)

private lemma avg_exchange (φ : ℤ → ℤ → ℝ) (r : ℝ) (N H : ℕ) (c : ℤ) :
    (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
        r * ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), φ h (c * d)) / (2 * (H : ℝ) + 1)
      = r * ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ),
          (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), φ h (c * d)) / (2 * (H : ℝ) + 1) := by
  have h1 : ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ),
        φ h (c * d)
      = ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
        φ h (c * d) := by
    rw [sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_comm]
  rw [← mul_sum, h1, mul_div_assoc, sum_div]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_div]

private lemma upm_two_le (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (c : ℤ) (hc : c ≠ 0)
    {f : X → ℂ} {M : ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    uniformityPowerMod μ T c 2 f ≤ (c.natAbs : ℝ) * uniformityPowerMod μ T 1 2 f := by
  have hs : ∀ k, AEStronglyMeasurable (shp T k f) μ := shp_asm T hT hf
  have hsb : ∀ k, ∀ᵐ x ∂μ, ‖shp T k f x‖ ≤ M * M := shp_bdd T hT hb
  have h1 : uniformityPowerMod μ T 1 2 f = limsup (fun H : ℕ =>
      (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), uniformityPowerMod μ T 1 1 (shp T h f)) /
        (2 * (H : ℝ) + 1)) atTop := upm_succ T 1 0 f
  have h2 : uniformityPowerMod μ T c 2 f = limsup (fun H : ℕ =>
      (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), uniformityPowerMod μ T c 1 (shp T h f)) /
        (2 * (H : ℝ) + 1)) atTop := upm_succ T c 0 f
  rw [h1]
  refine fejer_limsup (fun k => uniformityPowerMod μ T 1 1 (shp T k f))
    (fun k => upm_nonneg T 1 0 _) (fun k => upm_one_le T 1 (hs k) (hsb k)) c hc _ ?_
  intro N hN
  rw [h2]
  -- correlations of the derivatives
  let φ : ℤ → ℤ → ℝ := fun h k => corr μ T (shp T k f) h
  have hle : ∀ h : ℤ, uniformityPowerMod μ T c 1 (shp T h f) ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ range N, ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ), φ h (c * d) := by
    intro h
    rw [upm_one]
    refine (condExp_sq_le T hT c (hs h) (hsb h) hN).trans (le_of_eq ?_)
    rw [← sum_sub_eq (fun d => φ h (c * d)) N]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    rw [integral_shp_swap T hT f h (c * (n : ℤ)) (c * (k : ℤ)), ← mul_sub]
    rfl
  have hφ : ∀ k : ℤ, Tendsto (fun H : ℕ =>
      (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), φ h k) / (2 * (H : ℝ) + 1)) atTop
      (𝓝 (uniformityPowerMod μ T 1 1 (shp T k f))) := by
    intro k
    rw [upm_one]
    exact tendsto_symm_avg (fun h => φ h k) (fun h => corr_neg T hT _ h)
      (tendsto_corr_avg T hT (hs k) (hsb k))
  refine rl_le_of_tendsto (w := fun H : ℕ => ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ range N,
      ∑ d ∈ Icc (-(m : ℤ)) (m : ℤ),
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), φ h (c * d)) / (2 * (H : ℝ) + 1)) ?_ ?_ ?_
  · exact fun H => div_nonneg (sum_nonneg fun h _ => upm_nonneg T c 0 _) (by positivity)
  · intro H
    rw [← avg_exchange φ (((N : ℝ) ^ 2)⁻¹) N H c]
    exact div_le_div_of_nonneg_right (sum_le_sum fun h _ => hle h) (by positivity)
  · refine Tendsto.const_mul _ ?_
    refine tendsto_finsetSum _ fun m _ => ?_
    exact tendsto_finsetSum _ fun d _ => hφ (c * d)

private lemma upm_le (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (c : ℤ) (hc : c ≠ 0) (l : ℕ) :
    ∀ (M : ℝ) (f : X → ℂ), AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ ≤ M) →
      uniformityPowerMod μ T c (l + 2) f ≤
        (c.natAbs : ℝ) * uniformityPowerMod μ T 1 (l + 2) f := by
  induction l with
  | zero =>
    intro M f hf hb
    exact upm_two_le T hT c hc hf hb
  | succ l ih =>
    intro M f hf hb
    have hC : (0 : ℝ) < (c.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 hc
    obtain ⟨B, hB⟩ := upm_bdd T hT 1 (l + 1) (M * M)
    rw [upm_succ T c (l + 1) f, upm_succ T 1 (l + 1) f]
    refine rl_mul_mono (B := B) hC ?_ ?_ ?_
    · exact fun H => div_nonneg (sum_nonneg fun h _ => upm_nonneg T c (l + 1) _) (by positivity)
    · exact fun H => symm_avg_le (fun h => hB _ (shp_asm T hT hf h) (shp_bdd T hT hb h)) H
    · intro H
      rw [← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun h _ => ?_) (by positivity)
      exact ih (M * M) _ (shp_asm T hT hf h) (shp_bdd T hT hb h)
/-! ### Cesaro averages of bounded sequences -/

private lemma norm_cesaro_le {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ) : ‖cesaro N u‖ ≤ 1 := by
  unfold cesaro
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : ‖∑ n ∈ range N, u n‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range N, ‖u n‖ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => hu n
        _ = N := by simp
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ range N, u n‖ ≤ (N : ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN'.le)
      _ = 1 := inv_mul_cancel₀ hN'.ne'

/-- If averages converge a.e., stay `1`-bounded and their `L²` norms have limsup `≤ 0`,
then the a.e. limit is `0`. -/
private lemma ae_tendsto_zero {A : ℕ → X → ℂ} (hA : ∀ N, AEStronglyMeasurable (A N) μ)
    (hA1 : ∀ N x, ‖A N x‖ ≤ 1)
    (hlim : limsup (fun N => (eLpNorm (A N) 2 μ).toReal) atTop ≤ 0)
    (hconv : ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N => A N x) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, Tendsto (fun N => A N x) atTop (𝓝 0) := by
  have hsq : ∀ N, (eLpNorm (A N) 2 μ).toReal ^ 2 = ∫ x, ‖A N x‖ ^ 2 ∂μ :=
    fun N => toReal_eLpNorm_two_sq (hA N)
  have hsqb : ∀ N, ∀ᵐ x ∂μ, ‖‖A N x‖ ^ 2‖ ≤ (1 : ℝ) := by
    intro N
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hA1 N x)
  have he1 : ∀ N, (eLpNorm (A N) 2 μ).toReal ≤ 1 := by
    intro N
    have h1 : (eLpNorm (A N) 2 μ).toReal ^ 2 ≤ 1 := by
      rw [hsq N]
      calc ∫ x, ‖A N x‖ ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x => ?_)
            exact pow_le_one₀ (norm_nonneg _) (hA1 N x)
        _ = 1 := by simp
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (A N) 2 μ)]
  have he0 : Tendsto (fun N => (eLpNorm (A N) 2 μ).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (rl_lt he1 hε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have := hN₀ N hN
    linarith
  have hint0 : Tendsto (fun N => ∫ x, ‖A N x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := he0.pow 2
    rw [zero_pow two_ne_zero] at h
    exact h.congr hsq
  let L : X → ℂ := fun x => limUnder atTop fun N => A N x
  have hL : ∀ᵐ x ∂μ, Tendsto (fun N => A N x) atTop (𝓝 (L x)) :=
    hconv.mono fun x hx => tendsto_nhds_limUnder hx
  have hLm : AEStronglyMeasurable L μ := aestronglyMeasurable_of_tendsto_ae atTop hA hL
  have hL2 : ∀ᵐ x ∂μ, Tendsto (fun N => ‖A N x‖ ^ 2) atTop (𝓝 (‖L x‖ ^ 2)) :=
    hL.mono fun x hx => hx.norm.pow 2
  have hint : Tendsto (fun N => ∫ x, ‖A N x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖L x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (hA N).norm.pow 2) (integrable_const _) hsqb hL2
  have hzero : ∫ x, ‖L x‖ ^ 2 ∂μ = 0 := tendsto_nhds_unique hint hint0
  have hLb : ∀ᵐ x ∂μ, ‖‖L x‖ ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards [hL] with x hx
    have h1 : ‖L x‖ ≤ 1 := le_of_tendsto hx.norm (Eventually.of_forall fun N => hA1 N x)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) h1
  have hLi : Integrable (fun x => ‖L x‖ ^ 2) μ := Integrable.of_bound (hLm.norm.pow 2) 1 hLb
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg ‖L x‖) hLi).1 hzero
  filter_upwards [hL, hae] with x hx h0
  have h1 : ‖L x‖ ^ 2 = 0 := h0
  have h2 : L x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  rwa [h2] at hx

end Aux

/-! ### More on real sequences and exponents -/

private lemma rl_sqrt {x z : ℕ → ℝ} {B L : ℝ} (hxz : ∀ n, x n ^ 2 ≤ z n) (hz : ∀ n, z n ≤ B)
    (hL : 0 ≤ L) (h : limsup z atTop ≤ L ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, x n ≤ L + ε := by
  filter_upwards [rl_lt hz (pow_pos hε 2)] with n hn
  have h1 : x n ^ 2 ≤ (L + ε) ^ 2 := by
    nlinarith [hxz n, mul_nonneg hL hε.le]
  refine not_lt.1 fun hcon => ?_
  have h2 := mul_self_lt_mul_self (add_nonneg hL hε.le) hcon
  nlinarith

private lemma rl_sum_le {ι : Type*} [Fintype ι] {u : ℕ → ℝ} {x : ι → ℕ → ℝ} {B T : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hx : ∀ σ n, x σ n ≤ B) (h : ∀ n, u n ≤ ∑ σ, x σ n)
    (hT : ∀ σ, limsup (x σ) atTop ≤ T) :
    limsup u atTop ≤ (Fintype.card ι : ℝ) * T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by linarith
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ((Fintype.card ι : ℝ) + 1) = ε :=
    ⟨ε / ((Fintype.card ι : ℝ) + 1), div_pos hε hc, div_mul_cancel₀ _ hc.ne'⟩
  refine rl_le hu ?_
  have hev : ∀ᶠ n in atTop, ∀ σ, x σ n < limsup (x σ) atTop + δ :=
    eventually_all.2 fun σ => rl_lt (hx σ) hδ
  filter_upwards [hev] with n hn
  calc u n ≤ ∑ σ, x σ n := h n
    _ ≤ ∑ _σ : ι, (T + δ) := sum_le_sum fun σ _ => by linarith [hn σ, hT σ]
    _ = (Fintype.card ι : ℝ) * (T + δ) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * T + ε := by nlinarith

private lemma avg_shift_le (c : ℕ → ℝ) (h0 : ∀ n, 0 ≤ c n) (h1 : ∀ n, c n ≤ 1) (h N : ℕ) :
    (N : ℝ)⁻¹ * ∑ n ∈ range N, c (n + h) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ range N, c n + (N : ℝ)⁻¹ * (h : ℝ) := by
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
  have e1 := Finset.sum_range_add c h N
  have e2 := Finset.sum_range_add c N h
  have e3 : ∑ x ∈ range h, c (N + x) ≤ (h : ℝ) := by
    calc ∑ x ∈ range h, c (N + x) ≤ ∑ _x ∈ range h, (1 : ℝ) := sum_le_sum fun x _ => h1 _
      _ = h := by simp
  have e4 : 0 ≤ ∑ x ∈ range h, c x := sum_nonneg fun x _ => h0 x
  have e5 : ∑ n ∈ range N, c (n + h) = ∑ x ∈ range N, c (h + x) :=
    Finset.sum_congr rfl fun n _ => by rw [Nat.add_comm]
  rw [Nat.add_comm h N] at e1
  rw [e5]
  linarith

private lemma avg_le_one {c : ℕ → ℝ} (h1 : ∀ n, c n ≤ 1) (N : ℕ) : cesaro N c ≤ 1 := by
  unfold cesaro
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ n ∈ range N, c n ≤ N := by
      calc ∑ n ∈ range N, c n ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => h1 n
        _ = N := by simp
    calc (N : ℝ)⁻¹ * ∑ n ∈ range N, c n ≤ (N : ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN'.le)
      _ = 1 := inv_mul_cancel₀ hN'.ne'

private lemma avg_nonneg' {c : ℕ → ℝ} (h0 : ∀ n, 0 ≤ c n) (N : ℕ) : 0 ≤ cesaro N c := by
  unfold cesaro
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (sum_nonneg fun n _ => h0 n)

private lemma cesaro_sq_le (c : ℕ → ℝ) (N : ℕ) :
    (cesaro N c) ^ 2 ≤ cesaro N (fun n => c n ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cesaro]
  · exact sq_cesaro_le_cesaro_sq c hN

private lemma avg_pow_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {H : ℕ} (hH : 0 < H) (P : ℕ) :
    ((H : ℝ)⁻¹ * ∑ n ∈ range H, f n) ^ P ≤ (H : ℝ)⁻¹ * ∑ n ∈ range H, f n ^ P := by
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hw : ∑ _n ∈ range H, (H : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hH']
  have h := Real.pow_arith_mean_le_arith_mean_pow (range H) (fun _ => (H : ℝ)⁻¹) f
    (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg H)) hw (fun n _ => hf n) P
  rw [mul_sum, mul_sum]
  exact h

private lemma avg2_pow_le (x : ℕ → ℕ → ℝ) (hx : ∀ i k, 0 ≤ x i k) {H : ℕ} (hH : 0 < H) (P : ℕ) :
    (((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, x i k) ^ P ≤
      ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, x i k ^ P := by
  have e : ∀ y : ℕ → ℕ → ℝ, ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, y i k
      = (H : ℝ)⁻¹ * ∑ i ∈ range H, ((H : ℝ)⁻¹ * ∑ k ∈ range H, y i k) := by
    intro y
    have e1 : ((H : ℝ) ^ 2)⁻¹ = (H : ℝ)⁻¹ * (H : ℝ)⁻¹ := by rw [sq, mul_inv]
    rw [e1, mul_assoc]
    congr 1
    exact mul_sum _ _ _
  have e2 := e fun i k => x i k ^ P
  rw [e x]
  refine le_trans ?_ (le_of_eq e2.symm)
  have hH0 : (0 : ℝ) ≤ (H : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg H)
  refine (avg_pow_le (fun i => (H : ℝ)⁻¹ * ∑ k ∈ range H, x i k) (fun i => ?_) hH P).trans ?_
  · exact mul_nonneg hH0 (sum_nonneg fun k _ => hx i k)
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => avg_pow_le (x i) (hx i) hH P) hH0

private lemma two_zpow_neg' (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (((2 ^ k : ℕ) : ℝ))⁻¹ := by
  rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma root_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a ^ ((2 : ℝ) ^ (-(k : ℤ)))) ^ (2 ^ k : ℕ) = a := by
  rw [two_zpow_neg']
  exact Real.rpow_inv_natCast_pow ha (pow_ne_zero k two_ne_zero)

private lemma pow_root {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a ^ (2 ^ k : ℕ)) ^ ((2 : ℝ) ^ (-(k : ℤ))) = a := by
  rw [two_zpow_neg']
  exact Real.pow_rpow_inv_natCast ha (pow_ne_zero k two_ne_zero)

private lemma two_zpow_nonneg (k : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
  zpow_nonneg zero_le_two _

/-- The van der Corput inequality with an abstract bound for the correlations. -/
private lemma vdc_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : ℕ → E)
    (hu : ∀ n, ‖u n‖ ≤ 1) {H : ℕ} (hH : 0 < H) (β : ℤ → ℝ)
    (h : ∀ i k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖
        ≤ β ((k : ℤ) - (i : ℤ)) + ε) :
    limsup (fun N : ℕ => ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ ^ 2) atTop ≤
      ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, β ((k : ℤ) - (i : ℤ)) := by
  refine (limsup_norm_avg_sq_le_block u hu hH).trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine rl_le (fun N => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (sum_nonneg fun n _ => sq_nonneg _)) ?_
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range H, ∀ k ∈ range H,
      (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖
        ≤ β ((k : ℤ) - (i : ℤ)) + ε :=
    (eventually_all_finset _).2 fun i _ => (eventually_all_finset _).2 fun k _ => h i k ε hε
  filter_upwards [hev] with N hN
  have hHne : (H : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hH.ne')
  have hH2 : (0 : ℝ) ≤ ((H : ℝ) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hblock : ∀ n : ℕ, ‖((H : ℂ)⁻¹ • ∑ i ∈ range H, u (n + i))‖ ^ 2 ≤
      ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H,
        ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖ := by
    intro n
    have e := norm_block_avg_sq_eq u hH n
    rw [Complex.re_ofReal_mul] at e
    refine e.le.trans (mul_le_mul_of_nonneg_left ?_ hH2)
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    exact sum_le_sum fun i _ => norm_sum_le _ _
  have hex : (N : ℝ)⁻¹ * ∑ n ∈ range N, (((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H,
        ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖)
      = ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H,
          ((N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hconst : ∑ i ∈ range H, ∑ k ∈ range H, (β ((k : ℤ) - (i : ℤ)) + ε)
      = ∑ i ∈ range H, ∑ k ∈ range H, β ((k : ℤ) - (i : ℤ)) + (H : ℝ) ^ 2 * ε := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  calc (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ i ∈ range H, u (n + i))‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, (((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H,
          ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hblock n) hN0
    _ = ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H,
          ((N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖) := hex
    _ ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, (β ((k : ℤ) - (i : ℤ)) + ε) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i hi => sum_le_sum fun k hk => hN i hi k hk) hH2
    _ = ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, β ((k : ℤ) - (i : ℤ)) + ε := by
        rw [hconst, mul_add, inv_mul_cancel_left₀ hHne]

section Aux2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma l2_le_one {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ 1) :
    (eLpNorm f 2 μ).toReal ≤ 1 := by
  have h1 : (eLpNorm f 2 μ).toReal ^ 2 ≤ 1 := by
    rw [toReal_eLpNorm_two_sq hf]
    calc ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          exact pow_le_one₀ (norm_nonneg _) (h x)
      _ = 1 := by simp
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)]

private lemma norm_int_le {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma norm_int_le_one {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) : ‖∫ x, f x ∂μ‖ ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall h)
  simpa using h1

private lemma shp_meas (T : X ≃ᵐ X) {f : X → ℂ} (hf : Measurable f) (k : ℤ) :
    Measurable (shp T k f) :=
  (hf.comp (measurable_intIter T k)).mul (Complex.continuous_conj.measurable.comp hf)

private lemma shp_le_one (T : X ≃ᵐ X) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (k : ℤ) (x : X) :
    ‖shp T k f x‖ ≤ 1 := by
  have h3 : ‖shp T k f x‖ = ‖f (intIter T k x)‖ * ‖f x‖ := by
    simp [shp]
  rw [h3]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

/-! ### Conjugation and scaling of the seminorm powers -/

private lemma corr_smul (T : X ≃ᵐ X) (f : X → ℂ) (c : ℂ) (h : ℤ) :
    corr μ T (fun x => c * f x) h = ‖c‖ ^ 2 * corr μ T f h := by
  have hc : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : ∫ x, (c * f (intIter T h x)) * conj (c * f x) ∂μ
      = ((‖c‖ ^ 2 : ℝ) : ℂ) * ∫ x, f (intIter T h x) * conj (f x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (c * f (intIter T h x)) * conj (c * f x)
      = ((‖c‖ ^ 2 : ℝ) : ℂ) * (f (intIter T h x) * conj (f x))
    rw [hc, map_mul]
    ring
  show (∫ x, (c * f (intIter T h x)) * conj (c * f x) ∂μ).re
    = ‖c‖ ^ 2 * (∫ x, f (intIter T h x) * conj (f x) ∂μ).re
  rw [h1, Complex.re_ofReal_mul]

private lemma corr_conj (T : X ≃ᵐ X) (f : X → ℂ) (h : ℤ) :
    corr μ T (fun x => conj (f x)) h = corr μ T f h := by
  have h1 : ∫ x, conj (f (intIter T h x)) * conj (conj (f x)) ∂μ
      = conj (∫ x, f (intIter T h x) * conj (f x) ∂μ) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show conj (f (intIter T h x)) * conj (conj (f x)) = conj (f (intIter T h x) * conj (f x))
    rw [map_mul]
  show (∫ x, conj (f (intIter T h x)) * conj (conj (f x)) ∂μ).re
    = (∫ x, f (intIter T h x) * conj (f x) ∂μ).re
  rw [h1, Complex.conj_re]

private lemma upm_one_smul (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (c : ℂ) :
    uniformityPowerMod μ T 1 1 (fun x => c * f x) = ‖c‖ ^ 2 * uniformityPowerMod μ T 1 1 f := by
  have h1 := tendsto_corr_avg T hT hf hb
  have hb' : ∀ᵐ x ∂μ, ‖c * f x‖ ≤ ‖c‖ * M := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have h2 := tendsto_corr_avg T hT (hf.const_mul c) hb'
  rw [upm_one, upm_one]
  refine tendsto_nhds_unique h2 ((h1.const_mul (‖c‖ ^ 2)).congr fun N => ?_)
  show ‖c‖ ^ 2 * ((N : ℝ)⁻¹ * ∑ n ∈ range N, corr μ T f (n : ℤ))
    = (N : ℝ)⁻¹ * ∑ n ∈ range N, corr μ T (fun x => c * f x) (n : ℤ)
  have h3 : ∑ n ∈ range N, corr μ T (fun x => c * f x) (n : ℤ)
      = ‖c‖ ^ 2 * ∑ n ∈ range N, corr μ T f (n : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => corr_smul T f c _
  rw [h3]
  ring

private lemma upm_one_conj (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {f : X → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    uniformityPowerMod μ T 1 1 (fun x => conj (f x)) = uniformityPowerMod μ T 1 1 f := by
  have h1 := tendsto_corr_avg T hT hf hb
  have hb' : ∀ᵐ x ∂μ, ‖conj (f x)‖ ≤ M := by
    filter_upwards [hb] with x hx
    rw [RCLike.norm_conj]
    exact hx
  have h2 := tendsto_corr_avg T hT (asm_conj hf) hb'
  rw [upm_one, upm_one]
  refine tendsto_nhds_unique h2 (h1.congr fun N => ?_)
  have h3 : ∑ n ∈ range N, corr μ T (fun x => conj (f x)) (n : ℤ)
      = ∑ n ∈ range N, corr μ T f (n : ℤ) :=
    Finset.sum_congr rfl fun n _ => corr_conj T f _
  rw [h3]

private lemma upm_conj (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (l : ℕ) :
    ∀ (M : ℝ) (f : X → ℂ), AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ ≤ M) →
      uniformityPowerMod μ T 1 (l + 1) (fun x => conj (f x))
        = uniformityPowerMod μ T 1 (l + 1) f := by
  induction l with
  | zero =>
    intro M f hf hb
    exact upm_one_conj T hT hf hb
  | succ l ih =>
    intro M f hf hb
    have h1 : ∀ h : ℤ, uniformityPowerMod μ T 1 (l + 1) (shp T h fun x => conj (f x))
        = uniformityPowerMod μ T 1 (l + 1) (shp T h f) := by
      intro h
      have h2 : (shp T h fun x => conj (f x)) = fun x => conj (shp T h f x) := by
        funext x
        simp only [shp, map_mul]
      rw [h2]
      exact ih (M * M) _ (shp_asm T hT hf h) (shp_bdd T hT hb h)
    rw [upm_succ T 1 l (fun x => conj (f x)), upm_succ T 1 l f]
    simp only [h1]

private lemma upm_smul_le (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (l : ℕ) :
    ∀ (M : ℝ) (f : X → ℂ) (c : ℂ), c ≠ 0 → AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ ≤ M) →
      uniformityPowerMod μ T 1 (l + 1) (fun x => c * f x)
        ≤ ‖c‖ ^ (2 ^ (l + 1) : ℕ) * uniformityPowerMod μ T 1 (l + 1) f := by
  induction l with
  | zero =>
    intro M f c _ hf hb
    have h := upm_one_smul T hT hf hb c
    have e : (2 ^ (0 + 1) : ℕ) = 2 := rfl
    rw [e]
    exact h.le
  | succ l ih =>
    intro M f c hc hf hb
    have hcpos : (0 : ℝ) < ‖c‖ ^ (2 ^ (l + 1 + 1) : ℕ) := pow_pos (norm_pos_iff.2 hc) _
    obtain ⟨B, hB⟩ := upm_bdd (μ := μ) T hT 1 l (M * M)
    rw [upm_succ T 1 l (fun x => c * f x), upm_succ T 1 l f]
    refine rl_mul_mono (B := B) hcpos ?_ ?_ ?_
    · exact fun H => div_nonneg (sum_nonneg fun h _ => upm_nonneg T 1 l _) (by positivity)
    · exact fun H => symm_avg_le (fun h => hB _ (shp_asm T hT hf h) (shp_bdd T hT hb h)) H
    · intro H
      rw [← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun h _ => ?_) (by positivity)
      have h2 : (shp T h fun x => c * f x) = fun x => (c * conj c) * shp T h f x := by
        funext x
        simp only [shp, map_mul]
        ring
      have hcc : c * conj c ≠ 0 := by
        intro h0
        have h4 : ‖c * conj c‖ = 0 := by rw [h0, norm_zero]
        rw [norm_mul, RCLike.norm_conj] at h4
        exact hc (norm_eq_zero.1 (mul_self_eq_zero.1 h4))
      have h5 : ‖c * conj c‖ ^ (2 ^ (l + 1) : ℕ) = ‖c‖ ^ (2 ^ (l + 1 + 1) : ℕ) := by
        rw [norm_mul, RCLike.norm_conj, ← sq, ← pow_mul]
        congr 1
        rw [pow_succ 2 (l + 1), Nat.mul_comm]
      have h6 := ih (M * M) (shp T h f) (c * conj c) hcc (shp_asm T hT hf h) (shp_bdd T hT hb h)
      rw [h5] at h6
      rw [h2]
      exact h6

end Aux2

/-! ### Proposition 4.1 -/

section Aux3

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ### The weighted averages in `L²` -/

/-- The `n`-th weighted product in Proposition 4.1(2). -/
private noncomputable def wprod (S : X ≃ᵐ X) {K : ℕ} (b : Fin K → ℤ) (w : ℕ → ℂ)
    (g : Fin K → X → ℂ) (n : ℕ) : X → ℂ :=
  fun y => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)

private lemma wprod_meas (S : X ≃ᵐ X) {K : ℕ} (b : Fin K → ℤ) (w : ℕ → ℂ)
    {g : Fin K → X → ℂ} (hg : ∀ i, Measurable (g i)) (n : ℕ) : Measurable (wprod S b w g n) := by
  have h : ∀ i : Fin K, Measurable fun y => g i (intIter S (b i * n) y) :=
    fun i => (hg i).comp (measurable_intIter S _)
  exact (Finset.measurable_fun_prod Finset.univ fun i _ => h i).const_mul (w n)

private lemma nprod_le_one {K : ℕ} {z : Fin K → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∏ i : Fin K, z i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hz i

private lemma wprod_le (S : X ≃ᵐ X) {K : ℕ} (b : Fin K → ℤ) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1)
    {g : Fin K → X → ℂ} (hg : ∀ i y, ‖g i y‖ ≤ 1) (n : ℕ) (y : X) :
    ‖wprod S b w g n y‖ ≤ 1 := by
  show ‖w n * ∏ i : Fin K, g i (intIter S (b i * n) y)‖ ≤ 1
  rw [norm_mul]
  exact mul_le_one₀ (hw n) (norm_nonneg _) (nprod_le_one fun i => hg i _)

private lemma wprod_inner (S : X ≃ᵐ X) {K : ℕ} (b : Fin K → ℤ) {w : ℕ → ℂ}
    (hw : ∀ n, ‖w n‖ ≤ 1) (g : Fin K → X → ℂ) (n i k : ℕ) :
    ‖∫ y, wprod S b w g (n + k) y * conj (wprod S b w g (n + i) y) ∂μ‖ ≤
      ‖∫ y, ∏ r : Fin K, shp S (b r * ((k : ℤ) - (i : ℤ))) (g r)
        (intIter S (b r * ((n + i : ℕ) : ℤ)) y) ∂μ‖ := by
  have h : ∀ y, wprod S b w g (n + k) y * conj (wprod S b w g (n + i) y)
      = (w (n + k) * conj (w (n + i))) * ∏ r : Fin K,
        shp S (b r * ((k : ℤ) - (i : ℤ))) (g r) (intIter S (b r * ((n + i : ℕ) : ℤ)) y) := by
    intro y
    have e : ∀ r : Fin K,
        shp S (b r * ((k : ℤ) - (i : ℤ))) (g r) (intIter S (b r * ((n + i : ℕ) : ℤ)) y)
          = g r (intIter S (b r * ((n + k : ℕ) : ℤ)) y)
            * conj (g r (intIter S (b r * ((n + i : ℕ) : ℤ)) y)) := by
      intro r
      have e1 : intIter S (b r * ((k : ℤ) - (i : ℤ))) (intIter S (b r * ((n + i : ℕ) : ℤ)) y)
          = intIter S (b r * ((n + k : ℕ) : ℤ)) y := by
        rw [← intIter_add]
        congr 1
        push_cast
        ring
      show g r (intIter S (b r * ((k : ℤ) - (i : ℤ))) (intIter S (b r * ((n + i : ℕ) : ℤ)) y))
        * conj (g r (intIter S (b r * ((n + i : ℕ) : ℤ)) y)) = _
      rw [e1]
    rw [Finset.prod_congr rfl fun r _ => e r, Finset.prod_mul_distrib]
    show (w (n + k) * ∏ r : Fin K, g r (intIter S (b r * ((n + k : ℕ) : ℤ)) y))
      * conj (w (n + i) * ∏ r : Fin K, g r (intIter S (b r * ((n + i : ℕ) : ℤ)) y)) = _
    rw [map_mul, map_prod]
    ring
  have h' : ∫ y, wprod S b w g (n + k) y * conj (wprod S b w g (n + i) y) ∂μ
      = ∫ y, (w (n + k) * conj (w (n + i))) * ∏ r : Fin K,
        shp S (b r * ((k : ℤ) - (i : ℤ))) (g r) (intIter S (b r * ((n + i : ℕ) : ℤ)) y) ∂μ :=
    integral_congr_ae (Eventually.of_forall h)
  rw [h', integral_const_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_one₀ (hw _) (norm_nonneg _) (hw _)

private lemma norm_avg_toLp {F : ℕ → X → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (N : ℕ) :
    ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, (hF n).toLp (F n))‖
      = (eLpNorm (fun x => cesaro N (fun n => F n x)) 2 μ).toReal := by
  have h1 := Lp.coeFn_smul ((N : ℂ)⁻¹) (∑ n ∈ range N, (hF n).toLp (F n))
  have h2 := Lp.coeFn_fun_finsetSum (range N) fun n => (hF n).toLp (F n)
  have h3 : ∀ᵐ x ∂μ, ∀ n, ((hF n).toLp (F n) : X → ℂ) x = F n x :=
    ae_all_iff.2 fun n => (hF n).coeFn_toLp
  have h4 : (((N : ℂ)⁻¹ • ∑ n ∈ range N, (hF n).toLp (F n) : Lp ℂ 2 μ) : X → ℂ)
      =ᵐ[μ] fun x => cesaro N (fun n => F n x) := by
    filter_upwards [h1, h2, h3] with x e1 e2 e3
    have e4 : ((∑ n ∈ range N, (hF n).toLp (F n) : Lp ℂ 2 μ) : X → ℂ) x
        = ∑ n ∈ range N, F n x := by
      refine Eq.trans e2 ?_
      exact Finset.sum_congr rfl fun n _ => e3 n
    show _ = (N : ℂ)⁻¹ * ∑ n ∈ range N, F n x
    rw [e1, Pi.smul_apply, e4, smul_eq_mul]
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae h4)

/-- Proposition 4.1(2) for one system, from the bound of Proposition 4.1(1) applied to the
multiplicative derivatives. -/
private lemma part2_core (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ) {l : ℕ}
    (b : Fin (l + 1) → ℤ) {C₁ : ℝ} (hC₁ : 0 < C₁) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (g : Fin (l + 1) → X → ℂ) (hg : ∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1)
    (j : Fin (l + 1)) (hbj : b j ≠ 0)
    (h1 : ∀ d : ℤ, limsup (fun N : ℕ => cesaro N (fun n : ℕ =>
        ‖∫ y, (∏ i : Fin (l + 1), shp S (b i * d) (g i) (intIter S (b i * n) y)) ∂μ‖ ^ 2)) atTop ≤
      C₁ * ((uniformityPowerMod μ S 1 (l + 1) (shp S (b j * d) (g j))) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))) ^ 2) :
    limsup (fun N : ℕ => (eLpNorm (fun y => cesaro N (fun n : ℕ =>
        w n * ∏ i : Fin (l + 1), g i (intIter S (b i * n) y))) 2 μ).toReal) atTop ≤
      ((√C₁ ^ (2 ^ (l + 1) : ℕ) * ((b j).natAbs : ℝ)) *
        uniformityPowerMod μ S 1 (l + 1 + 1) (g j)) ^ ((2 : ℝ) ^ (-((l + 1 + 1 : ℕ) : ℤ))) := by
  have hs : 0 < √C₁ := Real.sqrt_pos.2 hC₁
  have hs2 : √C₁ ^ 2 = C₁ := Real.sq_sqrt hC₁.le
  -- the seminorm powers of the derivatives
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ, a = fun m =>
    uniformityPowerMod μ S 1 (l + 1) (shp S m (g j)) := ⟨_, rfl⟩
  have ha' : ∀ m, a m = uniformityPowerMod μ S 1 (l + 1) (shp S m (g j)) := fun m => by rw [ha]
  have ha0 : ∀ m, 0 ≤ a m := fun m => by
    rw [ha' m]
    exact upm_nonneg S 1 l _
  obtain ⟨B, hB⟩ := upm_bdd (μ := μ) S hS 1 l 1
  have haB : ∀ m, a m ≤ B := fun m => by
    rw [ha' m]
    exact hB _ (shp_meas S (hg j).1 m).aestronglyMeasurable
      (Eventually.of_forall (shp_le_one S (hg j).2 m))
  let α : ℤ → ℝ := fun m => a m ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))
  have hα0 : ∀ m, 0 ≤ α m := fun m => Real.rpow_nonneg (ha0 m) _
  have hαP : ∀ m, α m ^ (2 ^ (l + 1) : ℕ) = a m := fun m => root_pow (ha0 m) (l + 1)
  -- the correlation integrals
  let c : ℤ → ℕ → ℝ := fun d n =>
    ‖∫ y, (∏ i : Fin (l + 1), shp S (b i * d) (g i) (intIter S (b i * n) y)) ∂μ‖
  have hc0 : ∀ d n, 0 ≤ c d n := fun d n => norm_nonneg _
  have hc1 : ∀ d n, c d n ≤ 1 := fun d n =>
    norm_int_le_one fun y => nprod_le_one fun i => shp_le_one S (hg i).2 _ _
  -- the vectors
  have hFm : ∀ n, Measurable (wprod S b w g n) := wprod_meas S b w fun i => (hg i).1
  have hFb : ∀ n y, ‖wprod S b w g n y‖ ≤ 1 := wprod_le S b hw fun i => (hg i).2
  have hF : ∀ n, MemLp (wprod S b w g n) 2 μ := fun n =>
    MemLp.of_bound (hFm n).aestronglyMeasurable 1 (Eventually.of_forall (hFb n))
  let u : ℕ → Lp ℂ 2 μ := fun n => (hF n).toLp (wprod S b w g n)
  have hu : ∀ n, ‖u n‖ ≤ 1 := fun n => by
    show ‖(hF n).toLp (wprod S b w g n)‖ ≤ 1
    rw [Lp.norm_toLp]
    exact l2_le_one (hFm n).aestronglyMeasurable (hFb n)
  let β : ℤ → ℝ := fun d => √C₁ * α (b j * d)
  have hβ0 : ∀ d, 0 ≤ β d := fun d => mul_nonneg hs.le (hα0 _)
  have hcorr : ∀ i k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖
        ≤ β ((k : ℤ) - (i : ℤ)) + ε := by
    intro i k ε hε
    have hlim : limsup (fun N : ℕ => cesaro N (fun n : ℕ => c ((k : ℤ) - (i : ℤ)) n ^ 2)) atTop
        ≤ β ((k : ℤ) - (i : ℤ)) ^ 2 := by
      show _ ≤ (√C₁ * α (b j * ((k : ℤ) - (i : ℤ)))) ^ 2
      rw [mul_pow, hs2]
      show _ ≤ C₁ * (a (b j * ((k : ℤ) - (i : ℤ))) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))) ^ 2
      rw [ha']
      exact h1 ((k : ℤ) - (i : ℤ))
    have a1 := rl_sqrt (x := fun N : ℕ => cesaro N (c ((k : ℤ) - (i : ℤ))))
      (fun N => cesaro_sq_le (c ((k : ℤ) - (i : ℤ))) N)
      (fun N => avg_le_one (fun n => pow_le_one₀ (hc0 _ n) (hc1 _ n)) N)
      (hβ0 _) hlim (half_pos hε)
    have a2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (i : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (i : ℝ)
      rw [zero_mul] at h
      exact h
    filter_upwards [a1, a2.eventually (gt_mem_nhds (half_pos hε))] with N n1 n2
    have n3 : ∀ n, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖ ≤ c ((k : ℤ) - (i : ℤ)) (n + i) := by
      intro n
      have e : (inner ℂ (u (n + i)) (u (n + k)) : ℂ)
          = ∫ y, wprod S b w g (n + k) y * conj (wprod S b w g (n + i) y) ∂μ :=
        inner_toLp_eq (hF (n + i)) (hF (n + k))
      rw [e]
      exact wprod_inner S b hw g n i k
    have n4 := avg_shift_le (c ((k : ℤ) - (i : ℤ))) (hc0 _) (hc1 _) i N
    have n5 : (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖(inner ℂ (u (n + i)) (u (n + k)) : ℂ)‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, c ((k : ℤ) - (i : ℤ)) (n + i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => n3 n) (inv_nonneg.2 (Nat.cast_nonneg N))
    have n6 : (N : ℝ)⁻¹ * ∑ n ∈ range N, c ((k : ℤ) - (i : ℤ)) n
        ≤ β ((k : ℤ) - (i : ℤ)) + ε / 2 := n1
    have n7 : (N : ℝ)⁻¹ * (i : ℝ) < ε / 2 := n2
    linarith
  -- norms of the averages
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun N : ℕ => (eLpNorm (fun y => cesaro N (fun n : ℕ =>
      w n * ∏ i : Fin (l + 1), g i (intIter S (b i * n) y))) 2 μ).toReal := ⟨_, rfl⟩
  have hqN : ∀ N : ℕ, ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, u n)‖ = q N := fun N => by
    rw [hq]
    exact norm_avg_toLp hF N
  have hq0 : ∀ N, 0 ≤ q N := fun N => by
    rw [← hqN N]
    exact norm_nonneg _
  have hq1 : ∀ N, q N ≤ 1 := fun N => by
    rw [hq]
    refine l2_le_one ?_ fun y => norm_cesaro_le (fun n => hFb n y) N
    exact ((Finset.measurable_fun_sum (range N) fun n _ => hFm n).const_mul
      ((N : ℂ)⁻¹)).aestronglyMeasurable
  rw [← hq]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = limsup (fun N : ℕ => q N ^ 2) atTop := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact rl_nonneg fun N => sq_nonneg _
  have hvdc : ∀ H : ℕ, 0 < H →
      t ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ i ∈ range H, ∑ k ∈ range H, β ((k : ℤ) - (i : ℤ)) := by
    intro H hH
    have h := vdc_core u hu hH β hcorr
    simp only [hqN] at h
    rw [ht]
    exact h
  -- the final bound for `t`
  have hsP : 0 < √C₁ ^ (2 ^ (l + 1) : ℕ) := pow_pos hs _
  have hfej : t ^ (2 ^ (l + 1) : ℕ) / √C₁ ^ (2 ^ (l + 1) : ℕ)
      ≤ ((b j).natAbs : ℝ) * limsup (fun H : ℕ =>
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a h) / (2 * (H : ℝ) + 1)) atTop := by
    refine fejer_limsup a ha0 haB (b j) hbj _ fun H hH => ?_
    rw [div_le_iff₀ hsP, ← sum_sub_eq (fun d => a (b j * d)) H]
    refine (pow_le_pow_left₀ ht0 (hvdc H hH) _).trans ?_
    refine (avg2_pow_le (fun i k : ℕ => β ((k : ℤ) - (i : ℤ))) (fun i k => hβ0 _) hH _).trans
      (le_of_eq ?_)
    have e : ∀ d : ℤ, β d ^ (2 ^ (l + 1) : ℕ) = a (b j * d) * √C₁ ^ (2 ^ (l + 1) : ℕ) := by
      intro d
      show (√C₁ * α (b j * d)) ^ (2 ^ (l + 1) : ℕ) = _
      rw [mul_pow, hαP, mul_comm]
    simp only [e]
    rw [Finset.sum_comm, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
  have hU : uniformityPowerMod μ S 1 (l + 1 + 1) (g j) = limsup (fun H : ℕ =>
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), a h) / (2 * (H : ℝ) + 1)) atTop := by
    rw [ha]
    exact upm_succ S 1 l (g j)
  rw [← hU, div_le_iff₀ hsP] at hfej
  -- from `t` to the limsup of the norms
  have hL0 : 0 ≤ limsup q atTop := rl_nonneg hq0
  have hLt : limsup q atTop ≤ √t := by
    refine le_of_forall_pos_le_add fun ε hε => rl_le hq0 ?_
    refine rl_sqrt (z := fun N => q N ^ 2) (B := 1) (fun N => le_rfl)
      (fun N => pow_le_one₀ (hq0 N) (hq1 N)) (Real.sqrt_nonneg t) ?_ hε
    exact ht.symm.le.trans (Real.sq_sqrt ht0).ge
  have hL2 : limsup q atTop ^ 2 ≤ t := by
    refine (pow_le_pow_left₀ hL0 hLt 2).trans ?_
    exact (Real.sq_sqrt ht0).le
  have hLP : limsup q atTop ^ (2 ^ (l + 1 + 1) : ℕ) ≤ (√C₁ ^ (2 ^ (l + 1) : ℕ) *
      ((b j).natAbs : ℝ)) * uniformityPowerMod μ S 1 (l + 1 + 1) (g j) := by
    have e : (2 ^ (l + 1 + 1) : ℕ) = 2 * 2 ^ (l + 1) := by
      rw [pow_succ 2 (l + 1), Nat.mul_comm]
    rw [e, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hL2 _).trans (hfej.trans (le_of_eq ?_))
    ring
  calc limsup q atTop
      = (limsup q atTop ^ (2 ^ (l + 1 + 1) : ℕ)) ^ ((2 : ℝ) ^ (-((l + 1 + 1 : ℕ) : ℤ))) :=
        (pow_root hL0 (l + 1 + 1)).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hL0 _) hLP (two_zpow_nonneg _)

end Aux3

/-- The case `K = 1` of Proposition 4.1(1). -/
private lemma part1_one (b : Fin 1 → ℤ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (g : Fin 1 → Y → ℂ), (∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1) →
        ∀ j : Fin 1,
          limsup (fun N : ℕ =>
            cesaro N (fun n : ℕ =>
              ‖∫ y, (∏ i : Fin 1, g i (intIter S (b i * n) y)) ∂ν‖ ^ 2)) atTop ≤
            C₁ * ((uniformityPower ν (intIter S) 1 (g j)) ^ ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) ^ 2 := by
  refine ⟨1, one_pos, ?_⟩
  intro Y _ _ ν _ S hS g hg j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hm := MeasurableSpace.invariants_le (intIter S 1)
  have hgm : AEStronglyMeasurable (g 0) ν := (hg 0).1.aestronglyMeasurable
  have hgb : ∀ᵐ y ∂ν, ‖g 0 y‖ ≤ 1 := Eventually.of_forall (hg 0).2
  set P : ℝ := uniformityPower ν (intIter S) 1 (g 0) with hP
  have hPeq : P = (eLpNorm (ν[g 0 | MeasurableSpace.invariants (intIter S 1)]) 2 ν).toReal ^ 2 := by
    rw [hP, ← uniformityPowerMod_one_eq, upm_one]
  have hP0 : 0 ≤ P := by
    rw [hPeq]
    exact sq_nonneg _
  have hroot : (P ^ ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) ^ 2 = P := by
    have e : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0, e, Real.rpow_one]
  rw [hroot, one_mul]
  -- the squared integral is at most `P`
  have hint : ‖∫ y, g 0 y ∂ν‖ ^ 2 ≤ P := by
    have hE2 : MemLp (ν[g 0 | MeasurableSpace.invariants (intIter S 1)]) 2 ν :=
      (MemLp.of_bound hgm 1 hgb).condExp one_le_two
    have h1 : ‖∫ y, g 0 y ∂ν‖
        ≤ (eLpNorm (ν[g 0 | MeasurableSpace.invariants (intIter S 1)]) 2 ν).toReal := by
      rw [← integral_condExp hm]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← lpNorm_one_eq_integral_norm hE2.aestronglyMeasurable, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hE2.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    rw [hPeq]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hterm : ∀ n : ℕ, ‖∫ y, (∏ i : Fin 1, g i (intIter S (b i * n) y)) ∂ν‖ ^ 2
      = ‖∫ y, g 0 y ∂ν‖ ^ 2 := by
    intro n
    rw [← integral_shift S hS (b 0 * n) (g 0)]
    simp
  simp only [hterm]
  have hces : ∀ N : ℕ, cesaro N (fun _ : ℕ => ‖∫ y, g 0 y ∂ν‖ ^ 2)
      = (N : ℝ)⁻¹ * (N * ‖∫ y, g 0 y ∂ν‖ ^ 2) := by
    intro N
    unfold cesaro
    rw [sum_const, card_range, nsmul_eq_mul]
  refine rl_le (fun N => ?_) (Eventually.of_forall fun N => ?_)
  · rw [hces]
    positivity
  · rw [hces]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hP0
    · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hN', one_mul]
      exact hint

section Aux4

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ### The double copy -/

/-- Real or imaginary part. -/
private def prt : Bool → ℂ → ℝ
  | false, z => z.re
  | true, z => z.im

private def kp : Bool → ℂ
  | false => 1
  | true => Complex.I

private def km : Bool → ℂ
  | false => 1
  | true => -Complex.I

private lemma prt_meas (a : Bool) : Measurable (prt a) := by
  cases a
  · exact Complex.measurable_re
  · exact Complex.measurable_im

private lemma prt_le (a : Bool) (z : ℂ) : |prt a z| ≤ ‖z‖ := by
  cases a
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private lemma kpm_norm (a : Bool × Bool) : ‖kp a.1 * km a.2‖ ≤ 1 := by
  rcases a with ⟨a, a'⟩
  cases a <;> cases a' <;> simp [kp, km]

private lemma mul_conj_expand (z z' : ℂ) :
    z * conj z' = ∑ a : Bool × Bool,
      (kp a.1 * km a.2) * ((prt a.1 z * prt a.2 z' : ℝ) : ℂ) := by
  have h1 : conj z' = (z'.re : ℂ) - z'.im * Complex.I := by
    apply Complex.ext <;> simp
  have h2 : z * conj z' = ((z.re : ℂ) + z.im * Complex.I) * ((z'.re : ℂ) - z'.im * Complex.I) := by
    rw [Complex.re_add_im, ← h1]
  rw [h2, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, kp, km, prt]
  push_cast
  ring

private lemma dbl_sq (Φ : X → ℂ) :
    ((‖∫ x, Φ x ∂μ‖ ^ 2 : ℝ) : ℂ) = ∫ p, Φ p.1 * conj (Φ p.2) ∂(μ.prod μ) := by
  have h : ∫ p, Φ p.1 * conj (Φ p.2) ∂(μ.prod μ) = (∫ x, Φ x ∂μ) * ∫ y, conj (Φ y) ∂μ :=
    integral_prod_mul (μ := μ) (ν := μ) Φ (fun y => conj (Φ y))
  rw [h, integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma intIter_prod (S : X ≃ᵐ X) (m : ℤ) : ∀ p : X × X,
    intIter (S.prodCongr S) m p = (intIter S m p.1, intIter S m p.2) := by
  have h1 : ∀ p : X × X,
      intIter (S.prodCongr S) 1 p = (intIter S 1 p.1, intIter S 1 p.2) := by
    intro p
    refine (intIter_one (S.prodCongr S) p).trans ?_
    exact Prod.ext (intIter_one S p.1).symm (intIter_one S p.2).symm
  have h2 : ∀ p : X × X,
      intIter (S.prodCongr S) (-1) p = (intIter S (-1) p.1, intIter S (-1) p.2) := by
    intro p
    have e : ∀ x : X, intIter S 1 (intIter S (-1) x) = x := fun x => by
      rw [← intIter_add, add_neg_cancel, intIter_zero]
    have h3 : intIter (S.prodCongr S) 1 (intIter S (-1) p.1, intIter S (-1) p.2) = p :=
      (h1 _).trans (Prod.ext (e p.1) (e p.2))
    have h4 := congrArg (intIter (S.prodCongr S) (-1)) h3
    rw [← intIter_add, neg_add_cancel, intIter_zero] at h4
    exact h4.symm
  have hstep : ∀ m r : ℤ,
      (∀ p : X × X, intIter (S.prodCongr S) m p = (intIter S m p.1, intIter S m p.2)) →
      (∀ p : X × X, intIter (S.prodCongr S) r p = (intIter S r p.1, intIter S r p.2)) →
      ∀ p : X × X,
        intIter (S.prodCongr S) (m + r) p = (intIter S (m + r) p.1, intIter S (m + r) p.2) := by
    intro m r hm hr p
    refine (intIter_add (S.prodCongr S) m r p).trans ?_
    refine (congrArg (intIter (S.prodCongr S) m) (hr p)).trans ((hm _).trans ?_)
    exact Prod.ext (intIter_add S m r p.1).symm (intIter_add S m r p.2).symm
  induction m using Int.induction_on with
  | zero =>
    intro p
    refine (intIter_zero (S.prodCongr S) p).trans ?_
    exact Prod.ext (intIter_zero S p.1).symm (intIter_zero S p.2).symm
  | succ i ih => exact hstep _ _ ih h1
  | pred i ih =>
    rw [sub_eq_add_neg]
    exact hstep _ _ ih h2

private lemma avg_bound {ι : Type*} [Fintype ι] {G : X → ℂ} (hG : Measurable G)
    (hG1 : ∀ x, ‖G x‖ ≤ 1) {κ : ι → ℂ} (hκ : ∀ σ, ‖κ σ‖ ≤ 1) {W : ι → ℕ → X → ℂ}
    (hW : ∀ σ n, Measurable (W σ n)) (hW1 : ∀ σ n x, ‖W σ n x‖ ≤ 1) {q : ℕ → ℝ}
    (hq : ∀ n, ((q n : ℝ) : ℂ) = ∫ x, G x * ∑ σ, κ σ * W σ n x ∂μ) (N : ℕ) :
    cesaro N q ≤ ∑ σ, (eLpNorm (fun x => cesaro N (fun n => W σ n x)) 2 μ).toReal := by
  have hA : ∀ σ, Measurable fun x => cesaro N (fun n => W σ n x) := fun σ =>
    (Finset.measurable_fun_sum (range N) fun n _ => hW σ n).const_mul ((N : ℂ)⁻¹)
  have hA1 : ∀ σ x, ‖cesaro N (fun n => W σ n x)‖ ≤ 1 :=
    fun σ x => norm_cesaro_le (fun n => hW1 σ n x) N
  have hGW : ∀ σ n, Integrable (fun x => G x * W σ n x) μ := fun σ n =>
    Integrable.of_bound (hG.mul (hW σ n)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_one₀ (hG1 x) (norm_nonneg _) (hW1 σ n x))
  have e1 : ∀ n, ((q n : ℝ) : ℂ) = ∑ σ, κ σ * ∫ x, G x * W σ n x ∂μ := by
    intro n
    have p : ∫ x, G x * ∑ σ, κ σ * W σ n x ∂μ = ∫ x, ∑ σ, κ σ * (G x * W σ n x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by
        show G x * ∑ σ, κ σ * W σ n x = ∑ σ, κ σ * (G x * W σ n x)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _)
    rw [hq n, p, integral_finsetSum _ fun σ _ => (hGW σ n).const_mul (κ σ)]
    exact Finset.sum_congr rfl fun σ _ => integral_const_mul _ _
  have e2 : ∀ σ, ∫ x, G x * cesaro N (fun n => W σ n x) ∂μ
      = (N : ℂ)⁻¹ * ∑ n ∈ range N, ∫ x, G x * W σ n x ∂μ := by
    intro σ
    rw [← integral_finsetSum _ fun n _ => hGW σ n, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show G x * ((N : ℂ)⁻¹ * ∑ n ∈ range N, W σ n x) = (N : ℂ)⁻¹ * ∑ n ∈ range N, G x * W σ n x
    rw [← Finset.mul_sum]
    ring
  have e3 : ((cesaro N q : ℝ) : ℂ)
      = ∑ σ, κ σ * ∫ x, G x * cesaro N (fun n => W σ n x) ∂μ := by
    have p : ((cesaro N q : ℝ) : ℂ) = (N : ℂ)⁻¹ * ∑ n ∈ range N, ((q n : ℝ) : ℂ) := by
      simp [cesaro]
    rw [p]
    simp only [e1, e2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have e4 : ∀ σ, ‖κ σ * ∫ x, G x * cesaro N (fun n => W σ n x) ∂μ‖
      ≤ (eLpNorm (fun x => cesaro N (fun n => W σ n x)) 2 μ).toReal := by
    intro σ
    have m1 : AEStronglyMeasurable (fun x => G x * cesaro N (fun n => W σ n x)) μ :=
      (hG.mul (hA σ)).aestronglyMeasurable
    have m2 : MemLp (fun x => cesaro N (fun n => W σ n x)) 2 μ :=
      MemLp.of_bound (hA σ).aestronglyMeasurable 1 (Eventually.of_forall (hA1 σ))
    have m3 : ∀ x, ‖G x * cesaro N (fun n => W σ n x)‖ ≤ ‖cesaro N (fun n => W σ n x)‖ := by
      intro x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hG1 x)
    have m4 : MemLp (fun x => G x * cesaro N (fun n => W σ n x)) 2 μ :=
      MemLp.of_bound m1 1 (Eventually.of_forall fun x => (m3 x).trans (hA1 σ x))
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hκ σ)).trans ((norm_int_le m4).trans ?_)
    exact ENNReal.toReal_mono m2.eLpNorm_ne_top (eLpNorm_mono m1 m3)
  calc cesaro N q ≤ ‖((cesaro N q : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]
        exact Real.le_norm_self _
    _ ≤ ∑ σ, ‖κ σ * ∫ x, G x * cesaro N (fun n => W σ n x) ∂μ‖ := by
        rw [e3]
        exact norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun σ _ => e4 σ

/-- The real tensor products in the expansion of the double copy. -/
private noncomputable def tns {k : ℕ} (g : Fin k → X → ℂ) (σ : Fin k → Bool × Bool)
    (i : Fin k) : X × X → ℝ :=
  fun p => prt (σ i).1 (g i p.1) * prt (σ i).2 (g i p.2)

private lemma tns_meas {k : ℕ} {g : Fin k → X → ℂ} (hg : ∀ i, Measurable (g i))
    (σ : Fin k → Bool × Bool) (i : Fin k) : Measurable (tns g σ i) :=
  (((prt_meas (σ i).1).comp (hg i)).comp measurable_fst).mul
    (((prt_meas (σ i).2).comp (hg i)).comp measurable_snd)

private lemma tns_le {k : ℕ} {g : Fin k → X → ℂ} (hg : ∀ i y, ‖g i y‖ ≤ 1)
    (σ : Fin k → Bool × Bool) (i : Fin k) (p : X × X) : |tns g σ i p| ≤ 1 := by
  show |prt (σ i).1 (g i p.1) * prt (σ i).2 (g i p.2)| ≤ 1
  rw [abs_mul]
  exact mul_le_one₀ ((prt_le _ _).trans (hg i _)) (abs_nonneg _) ((prt_le _ _).trans (hg i _))

/-- The squared integral of a multiple product, as an integral over the double copy. -/
private lemma double_copy (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ) {k : ℕ}
    (b : Fin (k + 1) → ℤ) (g : Fin (k + 1) → X → ℂ) (i₀ : Fin (k + 1)) (n : ℕ) :
    ((‖∫ y, (∏ i : Fin (k + 1), g i (intIter S (b i * n) y)) ∂μ‖ ^ 2 : ℝ) : ℂ)
      = ∫ p, (g i₀ p.1 * conj (g i₀ p.2)) * ∑ σ : Fin k → Bool × Bool,
          (∏ i : Fin k, (kp (σ i).1 * km (σ i).2)) *
          ∏ i : Fin k, ((tns (fun r => g (i₀.succAbove r)) σ i
            (intIter (S.prodCongr S) ((b (i₀.succAbove i) - b i₀) * n) p) : ℝ) : ℂ)
          ∂(μ.prod μ) := by
  let Φ : X → ℂ := fun y =>
    g i₀ y * ∏ i : Fin k, g (i₀.succAbove i) (intIter S ((b (i₀.succAbove i) - b i₀) * n) y)
  have h1 : ∫ y, (∏ i : Fin (k + 1), g i (intIter S (b i * n) y)) ∂μ = ∫ y, Φ y ∂μ := by
    rw [← integral_shift S hS (b i₀ * n) Φ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ∏ i : Fin (k + 1), g i (intIter S (b i * n) y)
      = g i₀ (intIter S (b i₀ * n) y) * ∏ i : Fin k, g (i₀.succAbove i)
        (intIter S ((b (i₀.succAbove i) - b i₀) * n) (intIter S (b i₀ * n) y))
    rw [Fin.prod_univ_succAbove _ i₀]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← intIter_add]
    congr 2
    ring
  rw [h1, dbl_sq]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show (g i₀ p.1 * ∏ i : Fin k, g (i₀.succAbove i)
        (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.1))
      * conj (g i₀ p.2 * ∏ i : Fin k, g (i₀.succAbove i)
        (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.2))
    = (g i₀ p.1 * conj (g i₀ p.2)) * ∑ σ : Fin k → Bool × Bool,
        (∏ i : Fin k, (kp (σ i).1 * km (σ i).2)) *
        ∏ i : Fin k, ((tns (fun r => g (i₀.succAbove r)) σ i
          (intIter (S.prodCongr S) ((b (i₀.succAbove i) - b i₀) * n) p) : ℝ) : ℂ)
  have h2 : (∏ i : Fin k, g (i₀.succAbove i) (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.1))
      * ∏ i : Fin k, conj (g (i₀.succAbove i)
          (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.2))
      = ∑ σ : Fin k → Bool × Bool, (∏ i : Fin k, (kp (σ i).1 * km (σ i).2)) *
        ∏ i : Fin k, ((tns (fun r => g (i₀.succAbove r)) σ i
          (intIter (S.prodCongr S) ((b (i₀.succAbove i) - b i₀) * n) p) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    have hz : ∀ z z' : Fin k → ℂ, ∏ i : Fin k, (z i * conj (z' i))
        = ∑ σ : Fin k → Bool × Bool, ∏ i : Fin k, ((kp (σ i).1 * km (σ i).2) *
          ((prt (σ i).1 (z i) * prt (σ i).2 (z' i) : ℝ) : ℂ)) := fun z z' =>
      (Finset.prod_congr rfl fun i _ => mul_conj_expand (z i) (z' i)).trans
        (Fintype.prod_sum fun (i : Fin k) (a : Bool × Bool) =>
          (kp a.1 * km a.2) * ((prt a.1 (z i) * prt a.2 (z' i) : ℝ) : ℂ))
    refine (hz (fun i => g (i₀.succAbove i) (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.1))
      (fun i => g (i₀.succAbove i)
        (intIter S ((b (i₀.succAbove i) - b i₀) * n) p.2))).trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [intIter_prod]
    rfl
  rw [← h2, map_mul, map_prod]
  ring

end Aux4

/-! ### Seminorms of real and imaginary parts -/

private lemma semi_comb (hPub : PublishedInputs) (Y : Type) [MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S ν ν) (l : ℕ) {g : Y → ℂ} (hg : Measurable g)
    (hb : ∀ y, ‖g y‖ ≤ 1) {α β : ℂ} (hα : ‖α‖ = 1 / 2) (hβ : ‖β‖ = 1 / 2) :
    (uniformityPower ν (intIter S) (l + 1) (fun y => α * g y + β * conj (g y))) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) ≤
      (uniformityPower ν (intIter S) (l + 1) g) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) := by
  have hgm : AEStronglyMeasurable g ν := hg.aestronglyMeasurable
  have hgb : ∀ᵐ y ∂ν, ‖g y‖ ≤ 1 := Eventually.of_forall hb
  have hcb : ∀ y, ‖conj (g y)‖ ≤ 1 := fun y => by
    rw [RCLike.norm_conj]
    exact hb y
  have hhalf : ∀ {γ z : ℂ}, ‖γ‖ = 1 / 2 → ‖z‖ ≤ 1 → ‖γ * z‖ ≤ 1 := by
    intro γ z h1 h2
    rw [norm_mul, h1]
    linarith
  have hne : ∀ {γ : ℂ}, ‖γ‖ = 1 / 2 → γ ≠ 0 := by
    intro γ h1 h2
    rw [h2, norm_zero] at h1
    norm_num at h1
  have hU0 : 0 ≤ uniformityPower ν (intIter S) (l + 1) g := by
    rw [← uniformityPowerMod_one_eq]
    exact upm_nonneg S 1 l _
  -- one scaled piece
  have hpiece : ∀ (γ : ℂ) (f : Y → ℂ), ‖γ‖ = 1 / 2 → AEStronglyMeasurable f ν →
      (∀ᵐ y ∂ν, ‖f y‖ ≤ 1) →
      uniformityPower ν (intIter S) (l + 1) f = uniformityPower ν (intIter S) (l + 1) g →
      (uniformityPower ν (intIter S) (l + 1) (fun y => γ * f y)) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) ≤
      1 / 2 * (uniformityPower ν (intIter S) (l + 1) g) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) := by
    intro γ f hγ hf hfb hfg
    have h1 := upm_smul_le S hS l 1 f γ (hne hγ) hf hfb
    rw [uniformityPowerMod_one_eq, uniformityPowerMod_one_eq, hfg] at h1
    have h0 : 0 ≤ uniformityPower ν (intIter S) (l + 1) (fun y => γ * f y) := by
      rw [← uniformityPowerMod_one_eq]
      exact upm_nonneg S 1 l _
    refine (Real.rpow_le_rpow h0 h1 (two_zpow_nonneg _)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg _) _) hU0, pow_root (norm_nonneg _) (l + 1), hγ]
  have hp1 := hpiece α g hα hgm hgb rfl
  have hp2 := hpiece β (fun y => conj (g y)) hβ (asm_conj hgm) (Eventually.of_forall hcb) (by
    have h := upm_conj S hS l 1 g hgm hgb
    rw [uniformityPowerMod_one_eq, uniformityPowerMod_one_eq] at h
    exact h)
  have m1 : MemLp (fun y => α * g y) ⊤ ν :=
    memLp_top_of_bound (hgm.const_mul α) 1 (Eventually.of_forall fun y => hhalf hα (hb y))
  have m2 : MemLp (fun y => β * conj (g y)) ⊤ ν :=
    memLp_top_of_bound ((asm_conj hgm).const_mul β) 1
      (Eventually.of_forall fun y => hhalf hβ (hcb y))
  have h : (uniformityPower ν (intIter S) (l + 1) (fun y => α * g y + β * conj (g y))) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) ≤
      (uniformityPower ν (intIter S) (l + 1) (fun y => α * g y)) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) +
      (uniformityPower ν (intIter S) (l + 1) (fun y => β * conj (g y))) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) :=
    hPub.cfh11_seminorm_subadd Y ν S hS (l + 1) (Nat.le_add_left 1 l) _ _ m1 m2
  linarith

private lemma semi_prt (hPub : PublishedInputs) (Y : Type) [MeasurableSpace Y]
    [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S ν ν) (l : ℕ) {g : Y → ℂ} (hg : Measurable g)
    (hb : ∀ y, ‖g y‖ ≤ 1) (a : Bool) :
    (uniformityPower ν (intIter S) (l + 1) (fun y => ((prt a (g y) : ℝ) : ℂ))) ^
        ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) ≤
      (uniformityPower ν (intIter S) (l + 1) g) ^ ((2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) := by
  cases a
  · have e : (fun y => ((prt false (g y) : ℝ) : ℂ))
        = fun y => (1 / 2 : ℂ) * g y + (1 / 2 : ℂ) * conj (g y) := by
      funext y
      show ((g y).re : ℂ) = _
      rw [Complex.re_eq_add_conj]
      ring
    rw [e]
    exact semi_comb hPub Y ν S hS l hg hb (by simp) (by simp)
  · have e : (fun y => ((prt true (g y) : ℝ) : ℂ))
        = fun y => (-Complex.I / 2) * g y + (Complex.I / 2) * conj (g y) := by
      funext y
      show ((g y).im : ℂ) = _
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [Complex.im_eq_sub_conj, div_eq_iff h2I]
      linear_combination (g y - conj (g y)) * Complex.I_mul_I
    rw [e]
    exact semi_comb hPub Y ν S hS l hg hb (by simp) (by simp)

/-! ### Proposition 4.1(1) for `K ≥ 2` -/

private lemma part1_at (hPub : PublishedInputs) {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℤ)
    (hb : Function.Injective b) (j : Fin (k + 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (g : Fin (k + 1) → Y → ℂ), (∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1) →
          limsup (fun N : ℕ =>
            cesaro N (fun n : ℕ =>
              ‖∫ y, (∏ i : Fin (k + 1), g i (intIter S (b i * n) y)) ∂ν‖ ^ 2)) atTop ≤
            C * ((uniformityPower ν (intIter S) (k + 1) (g j)) ^
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) ^ 2 := by
  haveI : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i₀, hi₀⟩ := exists_ne j
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hi₀.symm
  let b' : Fin k → ℤ := fun i => b (i₀.succAbove i) - b i₀
  have hb' : Function.Injective b' := fun x y h => by
    have h1 : b (i₀.succAbove x) - b i₀ = b (i₀.succAbove y) - b i₀ := h
    exact Fin.succAbove_right_injective (hb (sub_left_inj.1 h1))
  have hb'0 : ∀ i, b' i ≠ 0 := fun i =>
    sub_ne_zero.2 fun h => Fin.succAbove_ne i₀ i (hb h)
  obtain ⟨C₀, hC₀, hzk⟩ := hPub.zk18_lem_2_4 k hk b' hb' hb'0
  -- a positive modulus which is allowed for the index `j'`
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℕ, 1 ≤ c ∧ ((k = 1 ∧ (c : ℤ) = |b' j'|) ∨
      (2 ≤ k ∧ ∃ i₁ : Fin k, i₁ ≠ j' ∧ (c : ℤ) = |b' j' - b' i₁|)) := by
    rcases Nat.lt_or_ge 1 k with h | h
    · haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h
      obtain ⟨i₁, hi₁⟩ := exists_ne j'
      refine ⟨(b' j' - b' i₁).natAbs, Int.natAbs_pos.2 (sub_ne_zero.2 fun h2 => ?_),
        Or.inr ⟨h, i₁, hi₁, Int.natCast_natAbs _⟩⟩
      exact hi₁ (hb' h2).symm
    · exact ⟨(b' j').natAbs, Int.natAbs_pos.2 (hb'0 j'),
        Or.inl ⟨le_antisymm h hk, Int.natCast_natAbs _⟩⟩
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hθ : 0 < (c : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ))) := Real.rpow_pos_of_pos hcpos _
  have hcard : (0 : ℝ) < (Fintype.card (Fin k → Bool × Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card (Fin k → Bool × Bool) : ℝ) *
    (C₀ * (c : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ)))), mul_pos hcard (mul_pos hC₀ hθ), ?_⟩
  intro Y _ _ ν _ S hS g hg
  have hR : MeasurePreserving (S.prodCongr S) (ν.prod ν) (ν.prod ν) := hS.prod hS
  have hUg : 0 ≤ (uniformityPower ν (intIter S) (k + 1) (g j)) ^
      ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
    refine Real.rpow_nonneg ?_ _
    rw [← uniformityPowerMod_one_eq]
    exact upm_nonneg S 1 k _
  let g' : Fin k → Y → ℂ := fun r => g (i₀.succAbove r)
  have hg'm : ∀ i, Measurable (g' i) := fun i => (hg _).1
  have hg'1 : ∀ i y, ‖g' i y‖ ≤ 1 := fun i => (hg _).2
  let W : (Fin k → Bool × Bool) → ℕ → Y × Y → ℂ := fun σ n p =>
    ∏ i : Fin k, ((tns g' σ i (intIter (S.prodCongr S) (b' i * n) p) : ℝ) : ℂ)
  have hWm : ∀ σ n, Measurable (W σ n) := fun σ n =>
    Finset.measurable_fun_prod Finset.univ fun i _ =>
      Complex.measurable_ofReal.comp ((tns_meas hg'm σ i).comp (measurable_intIter _ _))
  have hW1 : ∀ σ n p, ‖W σ n p‖ ≤ 1 := fun σ n p => nprod_le_one fun i => by
    rw [Complex.norm_real]
    exact tns_le hg'1 σ i _
  let κ : (Fin k → Bool × Bool) → ℂ := fun σ => ∏ i : Fin k, (kp (σ i).1 * km (σ i).2)
  have hκ : ∀ σ, ‖κ σ‖ ≤ 1 := fun σ => nprod_le_one fun i => kpm_norm (σ i)
  have hGm : Measurable fun p : Y × Y => g i₀ p.1 * conj (g i₀ p.2) :=
    ((hg i₀).1.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp ((hg i₀).1.comp measurable_snd))
  have hG1 : ∀ p : Y × Y, ‖g i₀ p.1 * conj (g i₀ p.2)‖ ≤ 1 := fun p => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_one₀ ((hg i₀).2 _) (norm_nonneg _) ((hg i₀).2 _)
  let q : ℕ → ℝ := fun n =>
    ‖∫ y, (∏ i : Fin (k + 1), g i (intIter S (b i * n) y)) ∂ν‖ ^ 2
  have hq : ∀ n, ((q n : ℝ) : ℂ)
      = ∫ p, (g i₀ p.1 * conj (g i₀ p.2)) * ∑ σ, κ σ * W σ n p ∂(ν.prod ν) :=
    fun n => double_copy S hS b g i₀ n
  have hbound := avg_bound (μ := ν.prod ν) hGm hG1 hκ hWm hW1 hq
  -- the bound for one sign pattern
  have hone : ∀ σ : Fin k → Bool × Bool,
      limsup (fun N : ℕ => (eLpNorm (fun p => cesaro N (fun n => W σ n p)) 2 (ν.prod ν)).toReal)
        atTop ≤ (C₀ * (c : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ)))) *
          ((uniformityPower ν (intIter S) (k + 1) (g j)) ^
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) ^ 2 := by
    intro σ
    have s1 := hzk (Y × Y) (ν.prod ν) (S.prodCongr S) hR (tns g' σ)
      (fun i => ⟨tns_meas hg'm σ i, tns_le hg'1 σ i⟩) j' (c : ℤ) hc
    have hg'j : g' j' = g j := congrArg g hj'
    have s2 := hPub.zk18_lem_2_6 Y ν S hS k hk c hc1
      (fun y => prt (σ j').1 (g' j' y)) (fun y => prt (σ j').2 (g' j' y))
      ((prt_meas _).comp (hg'm j')) ((prt_meas _).comp (hg'm j'))
      (fun y => (prt_le _ _).trans (hg'1 j' y)) (fun y => (prt_le _ _).trans (hg'1 j' y))
    have s3 := semi_prt hPub Y ν S hS k (hg'm j') (hg'1 j') (σ j').1
    have s4 := semi_prt hPub Y ν S hS k (hg'm j') (hg'1 j') (σ j').2
    rw [hg'j] at s2 s3 s4
    have s5 : (uniformityPowerMod (ν.prod ν) (S.prodCongr S) (c : ℤ) k
        (fun p => ((tns g' σ j' p : ℝ) : ℂ))) ^ ((2 : ℝ) ^ (-(k : ℤ))) ≤
        (c : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ))) *
          ((uniformityPower ν (intIter S) (k + 1) (g j)) ^
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) ^ 2 := by
      have e : (fun p : Y × Y => ((tns g' σ j' p : ℝ) : ℂ))
          = fun p => ((prt (σ j').1 (g j p.1) * prt (σ j').2 (g j p.2) : ℝ) : ℂ) := by
        funext p
        show ((prt (σ j').1 (g' j' p.1) * prt (σ j').2 (g' j' p.2) : ℝ) : ℂ) = _
        rw [hg'j]
      rw [e]
      refine s2.trans ?_
      rw [mul_assoc, sq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul s3 s4 ?_ hUg) hθ.le
      refine Real.rpow_nonneg ?_ _
      rw [← uniformityPowerMod_one_eq]
      exact upm_nonneg S 1 k _
    refine le_trans s1 ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left s5 hC₀.le
  have hx1 : ∀ (σ : Fin k → Bool × Bool) (N : ℕ),
      (eLpNorm (fun p => cesaro N (fun n => W σ n p)) 2 (ν.prod ν)).toReal ≤ 1 := by
    intro σ N
    refine l2_le_one ?_ fun p => norm_cesaro_le (fun n => hW1 σ n p) N
    exact ((Finset.measurable_fun_sum (range N) fun n _ => hWm σ n).const_mul
      ((N : ℂ)⁻¹)).aestronglyMeasurable
  have hfin := rl_sum_le (u := fun N => cesaro N q)
    (x := fun σ N => (eLpNorm (fun p => cesaro N (fun n => W σ n p)) 2 (ν.prod ν)).toReal)
    (fun N => avg_nonneg' (fun n => sq_nonneg _) N) hx1 hbound hone
  refine le_trans hfin (le_of_eq ?_)
  ring

/-- The case `K ≥ 2` of Proposition 4.1(1): the double copy argument on `(Y × Y, S × S)`. -/
private lemma part1_two_le
    (hPub : PublishedInputs)
    (K : ℕ) (hK : 2 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (g : Fin K → Y → ℂ), (∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1) →
        ∀ j : Fin K,
          limsup (fun N : ℕ =>
            cesaro N (fun n : ℕ =>
              ‖∫ y, (∏ i : Fin K, g i (intIter S (b i * n) y)) ∂ν‖ ^ 2)) atTop ≤
            C₁ * ((uniformityPower ν (intIter S) K (g j)) ^ ((2 : ℝ) ^ (-(K : ℤ)))) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  choose C hC using fun j => part1_at hPub (k := k) (by omega) b hb j
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => (hC j).1) Finset.univ_nonempty, ?_⟩
  intro Y _ _ ν _ S hS g hg j
  refine ((hC j).2 Y ν S hS g hg).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => (hC i).1.le) (Finset.mem_univ j)) (sq_nonneg _)

/-- **Proposition 4.1(1)** (Sharp double-copy uniformity bound, eq. (4.3)):
for any standard invertible system `(Y, ν, S)`, `K ≥ 1`, distinct nonzero speeds `b_1, ..., b_K`,
and `1`-bounded observables `g_1, ..., g_K`, there exists `C₁ = C₁(b) > 0` such that for every `j`,
`limsup_N E_{n < N} |∫_Y ∏_i g_i(S^{b_i n} y) dν|^2 ≤ C₁ ‖g_j‖_{U^K(S)}^2`. -/
theorem prop_4_1_part1
    (hPub : PublishedInputs)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (g : Fin K → Y → ℂ), (∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1) →
        ∀ j : Fin K,
          limsup (fun N : ℕ =>
            cesaro N (fun n : ℕ =>
              ‖∫ y, (∏ i : Fin K, g i (intIter S (b i * n) y)) ∂ν‖ ^ 2)) atTop ≤
            C₁ * ((uniformityPower ν (intIter S) K (g j)) ^ ((2 : ℝ) ^ (-(K : ℤ)))) ^ 2 := by
  rcases Nat.lt_or_ge 1 K with h | h
  · exact part1_two_le hPub K h b hb hb0
  · obtain rfl : K = 1 := le_antisymm h hK
    exact part1_one b

/-- **Proposition 4.1(2)** (Sharp arbitrary-weight `L^2` uniformity bound, eq. (4.4)):
for any standard invertible system `(Y, ν, S)`, `K ≥ 1`, distinct nonzero speeds `b_1, ..., b_K`,
there exists `C₂ = C₂(b) > 0` such that for every `1`-bounded weight sequence `w : ℕ → ℂ`, every
`1`-bounded tuple `g_1, ..., g_K`, and every `j`,
`limsup_N ‖E_{n < N} w_n ∏_i (g_i ∘ S^{b_i n})‖_{L^2(ν)} ≤ C₂ ‖g_j‖_{U^{K+1}(S)}`. -/
theorem prop_4_1_part2
    (hPub : PublishedInputs)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y), MeasurePreserving S ν ν →
        ∀ (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) →
        ∀ (g : Fin K → Y → ℂ), (∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1) →
        ∀ j : Fin K,
          limsup (fun N : ℕ =>
            (eLpNorm (fun y =>
              cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y))) 2 ν).toReal)
            atTop ≤
            C₂ * (uniformityPower ν (intIter S) (K + 1) (g j)) ^
              ((2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := prop_4_1_part1 hPub K hK b hb hb0
  obtain ⟨l, rfl⟩ : ∃ l, K = l + 1 := ⟨K - 1, by omega⟩
  have hsP : 0 < √C₁ ^ (2 ^ (l + 1) : ℕ) := pow_pos (Real.sqrt_pos.2 hC₁) _
  have hsum : (0 : ℝ) ≤ ∑ i, ((b i).natAbs : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hD : 0 < √C₁ ^ (2 ^ (l + 1) : ℕ) * (1 + ∑ i, ((b i).natAbs : ℝ)) :=
    mul_pos hsP (by linarith)
  refine ⟨(√C₁ ^ (2 ^ (l + 1) : ℕ) * (1 + ∑ i, ((b i).natAbs : ℝ))) ^
    ((2 : ℝ) ^ (-((l + 1 + 1 : ℕ) : ℤ))), Real.rpow_pos_of_pos hD _, ?_⟩
  intro Y _ _ ν _ S hS w hw g hg j
  have h := part2_core S hS b hC₁ w hw g hg j (hb0 j) (fun d => by
    rw [uniformityPowerMod_one_eq]
    exact h1 Y ν S hS (fun i => shp S (b i * d) (g i))
      (fun i => ⟨shp_meas S (hg i).1 _, shp_le_one S (hg i).2 _⟩) j)
  have hU0 : 0 ≤ uniformityPower ν (intIter S) (l + 1 + 1) (g j) := by
    rw [← uniformityPowerMod_one_eq]
    exact upm_nonneg S 1 (l + 1) _
  rw [uniformityPowerMod_one_eq] at h
  refine h.trans ?_
  rw [← Real.mul_rpow hD.le hU0]
  have hbj : ((b j).natAbs : ℝ) ≤ 1 + ∑ i, ((b i).natAbs : ℝ) := by
    have h2 : ((b j).natAbs : ℝ) ≤ ∑ i, ((b i).natAbs : ℝ) :=
      Finset.single_le_sum (f := fun i => ((b i).natAbs : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    linarith
  refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg hsP.le (Nat.cast_nonneg _)) hU0) ?_
    (two_zpow_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbj hsP.le) hU0

/-- **Corollary 4.6** (Universal target characteristic factor `Z_K(S)`):
whenever `E_{n < N} w_n ∏_i g_i(S^{b_i n} y)` converges `ν`-a.e. for a bounded weight `w` and
bounded `g_i` with `E_ν(g_j | Z_K(S)) = 0` for some `j`, the limit equals `0` `ν`-a.e. -/
theorem cor_4_6_target_zk
    (hPub : PublishedInputs)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (w : ℕ → ℂ) (hw : ∃ M : ℝ, ∀ n, ‖w n‖ ≤ M)
    (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν)
    (hconv : ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 L))
    (j : Fin K) (hj : ν[g j | hostKraFactor ν S K] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := hw
  choose M hM0 hM using fun i => exists_ae_bound (hg i)
  -- normalised data
  let W' : ℝ := |W| + 1
  have hW'0 : 0 < W' := add_pos_of_nonneg_of_pos (abs_nonneg W) one_pos
  have hwW : ∀ n, ‖w n‖ ≤ W' := fun n =>
    (hW n).trans ((le_abs_self W).trans (le_add_of_nonneg_right zero_le_one))
  let D : Fin K → ℝ := fun i => M i + 1
  have hD0 : ∀ i, 0 < D i := fun i => add_pos_of_nonneg_of_pos (hM0 i) one_pos
  let r : Fin K → Y → ℂ := fun i => (hg i).aestronglyMeasurable.mk (g i)
  have hrm : ∀ i, Measurable (r i) := fun i =>
    (hg i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgr : ∀ i, ∀ᵐ y ∂ν, g i y = r i y := fun i => (hg i).aestronglyMeasurable.ae_eq_mk
  let w' : ℕ → ℂ := fun n => w n / ((W' : ℝ) : ℂ)
  have hw' : ∀ n, ‖w' n‖ ≤ 1 := by
    intro n
    have h1 : ‖w' n‖ = ‖w n‖ / W' := by
      show ‖w n / ((W' : ℝ) : ℂ)‖ = _
      rw [norm_div, Complex.norm_of_nonneg hW'0.le]
    rw [h1]
    exact (div_le_one hW'0).2 (hwW n)
  let g' : Fin K → Y → ℂ := fun i =>
    {y | ‖r i y‖ ≤ D i}.indicator fun y => r i y / ((D i : ℝ) : ℂ)
  have hg'm : ∀ i, Measurable (g' i) := fun i =>
    ((hrm i).div_const _).indicator (measurableSet_le (hrm i).norm measurable_const)
  have hg'1 : ∀ i y, ‖g' i y‖ ≤ 1 := by
    intro i y
    by_cases hy : y ∈ {y | ‖r i y‖ ≤ D i}
    · have h1 : g' i y = r i y / ((D i : ℝ) : ℂ) := Set.indicator_of_mem hy _
      rw [h1, norm_div, Complex.norm_of_nonneg (hD0 i).le]
      exact (div_le_one (hD0 i)).2 hy
    · have h1 : g' i y = 0 := Set.indicator_of_notMem hy _
      rw [h1, norm_zero]
      exact zero_le_one
  have hgg' : ∀ i, ∀ᵐ y ∂ν, g i y = ((D i : ℝ) : ℂ) * g' i y := by
    intro i
    filter_upwards [hgr i, hM i] with y h1 h2
    have hy : y ∈ {y | ‖r i y‖ ≤ D i} := by
      show ‖r i y‖ ≤ D i
      rw [← h1]
      exact h2.trans (le_add_of_nonneg_right zero_le_one)
    have h3 : g' i y = r i y / ((D i : ℝ) : ℂ) := Set.indicator_of_mem hy _
    have hne : ((D i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hD0 i).ne'
    rw [h3, h1, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  -- the averages are rescaled by one constant
  let A : ℕ → Y → ℂ := fun N y =>
    cesaro N (fun n : ℕ => w' n * ∏ i : Fin K, g' i (intIter S (b i * n) y))
  let Q : ℂ := ((W' : ℝ) : ℂ) * ∏ i : Fin K, ((D i : ℝ) : ℂ)
  have hQ : Q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hW'0.ne')
    (Finset.prod_ne_zero_iff.2 fun i _ => Complex.ofReal_ne_zero.2 (hD0 i).ne')
  have hAQ : ∀ᵐ y ∂ν, ∀ N : ℕ,
      cesaro N (fun n : ℕ => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)) = Q * A N y := by
    have h1 : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ), g i (intIter S (b i * n) y)
        = ((D i : ℝ) : ℂ) * g' i (intIter S (b i * n) y) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
        (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae (hgg' i)
    filter_upwards [h1] with y hy N
    have h2 : ∀ n : ℕ, w n * ∏ i : Fin K, g i (intIter S (b i * n) y)
        = Q * (w' n * ∏ i : Fin K, g' i (intIter S (b i * n) y)) := by
      intro n
      have h3 : w n = ((W' : ℝ) : ℂ) * w' n := by
        show w n = ((W' : ℝ) : ℂ) * (w n / ((W' : ℝ) : ℂ))
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hW'0.ne')]
      rw [Finset.prod_congr rfl fun i _ => hy i n, Finset.prod_mul_distrib, h3]
      show _ = (((W' : ℝ) : ℂ) * ∏ i : Fin K, ((D i : ℝ) : ℂ)) * _
      ring
    show cesaro N _ = Q * cesaro N _
    unfold cesaro
    rw [Finset.sum_congr rfl fun n _ => h2 n, ← mul_sum]
    ring
  -- measurability and size of the normalised averages
  have hterm : ∀ y (n : ℕ), ‖w' n * ∏ i : Fin K, g' i (intIter S (b i * n) y)‖ ≤ 1 := by
    intro y n
    rw [norm_mul, norm_prod]
    exact mul_le_one₀ (hw' n) (Finset.prod_nonneg fun i _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hg'1 i _)
  have hA1 : ∀ N y, ‖A N y‖ ≤ 1 := fun N y => norm_cesaro_le (hterm y) N
  have hAm : ∀ N, AEStronglyMeasurable (A N) ν := by
    intro N
    have h1 : ∀ (i : Fin K) (n : ℕ), Measurable fun y => g' i (intIter S (b i * n) y) :=
      fun i n => (hg'm i).comp (measurable_intIter S _)
    have h2 : Measurable fun y => (N : ℂ)⁻¹ * ∑ n ∈ range N,
        w' n * ∏ i : Fin K, g' i (intIter S (b i * n) y) :=
      (Finset.measurable_fun_sum (range N) fun n _ =>
        (Finset.measurable_fun_prod Finset.univ fun i _ => h1 i n).const_mul (w' n)).const_mul
          ((N : ℂ)⁻¹)
    exact h2.aestronglyMeasurable
  -- the seminorm of the normalised observable vanishes
  have hg'j : MemLp (g' j) ⊤ ν :=
    memLp_top_of_bound (hg'm j).aestronglyMeasurable 1 (Eventually.of_forall (hg'1 j))
  have hcond : ν[g' j | hostKraFactor ν S K] =ᵐ[ν] 0 := by
    have h1 : g' j =ᵐ[ν] ((D j : ℝ) : ℂ)⁻¹ • g j := by
      filter_upwards [hgg' j] with y hy
      rw [Pi.smul_apply, smul_eq_mul, hy, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hD0 j).ne'), one_mul]
    refine (condExp_congr_ae h1).trans ((condExp_smul _ _ _).trans ?_)
    filter_upwards [hj] with y hy
    rw [Pi.smul_apply, hy]
    simp
  have hU : uniformityPower ν (intIter S) (K + 1) (g' j) = 0 :=
    (hPub.hk05_display42 Y ν S hS K (g' j) hg'j).2 hcond
  obtain ⟨C₂, _, hC₂⟩ := prop_4_1_part2 hPub K hK b hb hb0
  have hlim := hC₂ Y ν S hS w' hw' g' (fun i => ⟨hg'm i, hg'1 i⟩) j
  have hexp : (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [hU, Real.zero_rpow hexp, mul_zero] at hlim
  have hAconv : ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => A N y) atTop (𝓝 L) := by
    filter_upwards [hconv, hAQ] with y ⟨L, hL⟩ hy
    refine ⟨Q⁻¹ * L, (hL.const_mul Q⁻¹).congr fun N => ?_⟩
    rw [hy N, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
  filter_upwards [ae_tendsto_zero hAm hA1 hlim hAconv, hAQ] with y h1 h2
  have h3 := h1.const_mul Q
  rw [mul_zero] at h3
  exact h3.congr fun N => (h2 N).symm

/-- **Lemma 6.1** (Comparison of modified and ordinary uniformity seminorms, eq. (6.1)):
for every (not necessarily ergodic) standard invertible system `(X, μ, T)`, every `m ≥ 2`,
every `c ≠ 0`, and every `v ∈ L^∞(μ)`,
`‖v‖_{U^m(T, c)}^{2^m} ≤ |c| ‖v‖_{U^m(T)}^{2^m}`. -/
theorem lem_6_1_mod_seminorm
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (m : ℕ) (hm : 2 ≤ m) (c : ℤ) (hc : c ≠ 0)
    (v : X → ℂ) (hv : MemLp v ⊤ μ) :
    uniformityPowerMod μ T c m v ≤ (|c| : ℝ) * uniformityPower μ (intIter T) m v := by
  obtain ⟨M, _, hM⟩ := exists_ae_bound hv
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have h := upm_le T hT c hc l M v hv.aestronglyMeasurable hM
  rw [uniformityPowerMod_one_eq] at h
  have hcabs : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcabs] at h
  exact h

end ReturnTimes
