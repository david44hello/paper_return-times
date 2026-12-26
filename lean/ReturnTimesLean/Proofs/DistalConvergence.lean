-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.Birkhoff
public import ReturnTimesLean.Infra.VanDerCorput
public import ReturnTimesLean.Proofs.Prop41
public import ReturnTimesLean.Proofs.DistalTowers

/-!
# Section 4.2 — Weighted Multilinear Convergence on Distal Targets

Proves Propositions 4.2, 4.3, 4.4 and Theorem 4.5 of the paper by structural induction along the
relativized distal tower `IsDistalOver ν S Z_∞ (SubSigma.top Y)` from Lemma A.2, using ONLY
Property (a) of the source orbit on the base progression (`d = 1, t = 0`).
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal InnerProductSpace Manifold

/-! ### Private helper lemmas: deterministic Cauchy transfer, Birkhoff & Beppo Levi -/

private theorem tendsto_of_approx_tendsto
    (A : ℕ → ℂ) (A_approx : ℕ → ℕ → ℂ) (L_approx : ℕ → ℂ)
    (err : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (hA_conv : ∀ r, Tendsto (A_approx r) atTop (𝓝 (L_approx r)))
    (herr_le : ∀ r N, ‖A N - A_approx r N‖ ≤ err r N)
    (herr_conv : ∀ r, Tendsto (err r) atTop (𝓝 (E r)))
    (hE_zero : Tendsto E atTop (𝓝 0)) :
    ∃ L : ℂ, Tendsto L_approx atTop (𝓝 L) ∧ Tendsto A atTop (𝓝 L) := by
  have hCauchy : CauchySeq L_approx := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hE_zero (ε / 8) (by positivity)
    refine ⟨R, fun r hr s hs => ?_⟩
    have hEr : E r < ε / 8 := by
      have := hR r hr
      rw [Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have hEs : E s < ε / 8 := by
      have := hR s hs
      rw [Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have ev1 : ∀ᶠ N in atTop, dist (A_approx r N) (L_approx r) < ε / 4 :=
      Metric.tendsto_nhds.mp (hA_conv r) (ε / 4) (by positivity)
    have ev2 : ∀ᶠ N in atTop, dist (A_approx s N) (L_approx s) < ε / 4 :=
      Metric.tendsto_nhds.mp (hA_conv s) (ε / 4) (by positivity)
    have ev3 : ∀ᶠ N in atTop, dist (err r N) (E r) < ε / 8 :=
      Metric.tendsto_nhds.mp (herr_conv r) (ε / 8) (by positivity)
    have ev4 : ∀ᶠ N in atTop, dist (err s N) (E s) < ε / 8 :=
      Metric.tendsto_nhds.mp (herr_conv s) (ε / 8) (by positivity)
    obtain ⟨N, h1, h2, h3, h4⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
    have herr_r : err r N < ε / 4 := by
      rw [Real.dist_eq] at h3
      linarith [(abs_lt.mp h3).2]
    have herr_s : err s N < ε / 4 := by
      rw [Real.dist_eq] at h4
      linarith [(abs_lt.mp h4).2]
    have hd1 : dist (L_approx r) (A_approx r N) < ε / 4 := by rwa [dist_comm]
    have hd2 : dist (A_approx r N) (A N) ≤ err r N := by
      rw [dist_comm, dist_eq_norm]; exact herr_le r N
    have hd3 : dist (A N) (A_approx s N) ≤ err s N := by
      rw [dist_eq_norm]; exact herr_le s N
    calc dist (L_approx r) (L_approx s)
      _ ≤ dist (L_approx r) (A N) + dist (A N) (L_approx s) := dist_triangle _ _ _
      _ ≤ (dist (L_approx r) (A_approx r N) + dist (A_approx r N) (A N)) +
            (dist (A N) (A_approx s N) + dist (A_approx s N) (L_approx s)) :=
          add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := by linarith
      _ = ε := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨L, hL, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have evL : ∀ᶠ r in atTop, dist (L_approx r) L < ε / 3 :=
    Metric.tendsto_nhds.mp hL (ε / 3) (by positivity)
  have evE : ∀ᶠ r in atTop, dist (E r) 0 < ε / 6 :=
    Metric.tendsto_nhds.mp hE_zero (ε / 6) (by positivity)
  obtain ⟨r, hrL, hrE⟩ := (evL.and evE).exists
  have hEr : E r < ε / 6 := by
    rw [Real.dist_eq, sub_zero] at hrE
    exact lt_of_le_of_lt (le_abs_self _) hrE
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hA_conv r) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (herr_conv r) (ε / 6) (by positivity)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hA1 := hN₁ N ((le_max_left _ _).trans hN)
  have hE1 := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq] at hE1
  have herrN : err r N < ε / 3 := by linarith [(abs_lt.mp hE1).2]
  have hdA : dist (A N) (A_approx r N) ≤ err r N := by
    rw [dist_eq_norm]; exact herr_le r N
  calc dist (A N) L
    _ ≤ dist (A N) (A_approx r N) + dist (A_approx r N) L := dist_triangle _ _ _
    _ ≤ dist (A N) (A_approx r N) + (dist (A_approx r N) (L_approx r) + dist (L_approx r) L) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private theorem tendsto_zero_of_approx_tendsto_zero
    (A : ℕ → ℂ) (A_approx : ℕ → ℕ → ℂ)
    (err : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (hA_conv : ∀ r, Tendsto (A_approx r) atTop (𝓝 0))
    (herr_le : ∀ r N, ‖A N - A_approx r N‖ ≤ err r N)
    (herr_conv : ∀ r, Tendsto (err r) atTop (𝓝 (E r)))
    (hE_zero : Tendsto E atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 0) := by
  obtain ⟨L, hL0, hLA⟩ := tendsto_of_approx_tendsto A A_approx (fun _ => 0) err E
    hA_conv herr_le herr_conv hE_zero
  rwa [tendsto_nhds_unique hL0 tendsto_const_nhds] at hLA

private theorem tendsto_zero_of_nonneg_limsup_le_zero
    {u : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ u n) (hC : ∀ n, u n ≤ C)
    (hlim : limsup u atTop ≤ 0) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : limsup u atTop < ε := lt_of_le_of_lt hlim hε
  filter_upwards [eventually_lt_of_limsup_lt hlt (isBoundedUnder_of ⟨C, hC⟩)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  exact hn

private theorem cesaro_tendsto_of_eq_from_one
    {a c : ℕ → ℂ} {L : ℂ} (heq : ∀ n : ℕ, 1 ≤ n → a n = c n)
    (hc : Tendsto (fun N => cesaro N c) atTop (𝓝 L)) :
    Tendsto (fun N => cesaro N a) atTop (𝓝 L) := by
  have htail : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * (a 0 - c 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ‖a 0 - c 0‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ‖a 0 - c 0‖
    refine hinv.congr fun N => ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hadd : Tendsto (fun N : ℕ => cesaro N c + (N : ℂ)⁻¹ * (a 0 - c 0)) atTop (𝓝 L) := by
    simpa only [add_zero] using hc.add htail
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsub : ∑ n ∈ range N, (a n - c n) = a 0 - c 0 := by
    refine sum_eq_single 0 (fun n _ hn0 => ?_) (fun h0 => absurd (mem_range.mpr hN) h0)
    rw [heq n (Nat.one_le_iff_ne_zero.mpr hn0), sub_self]
  have hsum : ∑ n ∈ range N, a n = (∑ n ∈ range N, c n) + (a 0 - c 0) := by
    calc ∑ n ∈ range N, a n
      _ = ∑ n ∈ range N, (c n + (a n - c n)) := sum_congr rfl fun _ _ => (add_sub_cancel _ _).symm
      _ = (∑ n ∈ range N, c n) + ∑ n ∈ range N, (a n - c n) := sum_add_distrib
      _ = (∑ n ∈ range N, c n) + (a 0 - c 0) := by rw [hsub]
  simp only [cesaro, hsum, mul_add]

private theorem norm_prod_sub_prod_le_sum
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖(∏ i ∈ s, u i) - (∏ i ∈ s, v i)‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hu_a : ‖u a‖ ≤ 1 := hu a (mem_insert_self a t)
    have hv_a : ‖v a‖ ≤ 1 := hv a (mem_insert_self a t)
    have hu_t : ∀ i ∈ t, ‖u i‖ ≤ 1 := fun i hi => hu i (mem_insert_of_mem hi)
    have hv_t : ∀ i ∈ t, ‖v i‖ ≤ 1 := fun i hi => hv i (mem_insert_of_mem hi)
    have hsplit : (∏ i ∈ insert a t, u i) - (∏ i ∈ insert a t, v i) =
        (u a - v a) * (∏ i ∈ t, u i) + v a * ((∏ i ∈ t, u i) - (∏ i ∈ t, v i)) := by
      rw [prod_insert ha, prod_insert ha]; ring
    have hprod_le : ‖∏ i ∈ t, u i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) hu_t
    rw [hsplit, sum_insert ha]
    calc ‖(u a - v a) * (∏ i ∈ t, u i) + v a * ((∏ i ∈ t, u i) - (∏ i ∈ t, v i))‖
      _ ≤ ‖(u a - v a) * (∏ i ∈ t, u i)‖ + ‖v a * ((∏ i ∈ t, u i) - (∏ i ∈ t, v i))‖ :=
          norm_add_le _ _
      _ = ‖u a - v a‖ * ‖∏ i ∈ t, u i‖ + ‖v a‖ * ‖(∏ i ∈ t, u i) - (∏ i ∈ t, v i)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖u a - v a‖ * 1 + 1 * ∑ i ∈ t, ‖u i - v i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
            (mul_le_mul hv_a (ih hu_t hv_t) (norm_nonneg _) zero_le_one)
      _ = ‖u a - v a‖ + ∑ i ∈ t, ‖u i - v i‖ := by ring

private theorem beppo_levi_ae_tendsto_zero
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (f : ℕ → Y → ℝ) (hf_int : ∀ r, Integrable (f r) ν)
    (hf_nn : ∀ r, 0 ≤ᵐ[ν] f r)
    (hf_sum : ∀ r, ∫ y, f r y ∂ν ≤ (1 / 2 : ℝ) ^ r) :
    ∀ᵐ y ∂ν, Tendsto (fun r => f r y) atTop (𝓝 0) := by
  have hae_nn : ∀ᵐ y ∂ν, ∀ r, 0 ≤ f r y := ae_all_iff.mpr hf_nn
  have hm : ∀ r, AEMeasurable (fun y => ENNReal.ofReal (f r y)) ν :=
    fun r => (hf_int r).1.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ y, (∑' r : ℕ, ENNReal.ofReal (f r y)) ∂ν < ⊤ := by
    rw [lintegral_tsum hm]
    have hgeom : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑' r : ℕ, ∫⁻ y, ENNReal.ofReal (f r y) ∂ν
      _ = ∑' r : ℕ, ENNReal.ofReal (∫ y, f r y ∂ν) := by
          congr 1; ext r
          exact (ofReal_integral_eq_lintegral_ofReal (hf_int r) (hf_nn r)).symm
      _ ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
          ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal (hf_sum r)
      _ = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ r) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ y ∂ν, (∑' r : ℕ, ENNReal.ofReal (f r y)) < ⊤ :=
    ae_lt_top' (AEMeasurable.ennreal_tsum hm) hlint.ne
  filter_upwards [hae_nn, hfin] with y hy_nn hy_fin
  have hsummable : Summable (fun r => f r y) := by
    refine summable_of_sum_le (c := (∑' r : ℕ, ENNReal.ofReal (f r y)).toReal) hy_nn fun F => ?_
    have hle : ENNReal.ofReal (∑ r ∈ F, f r y) ≤ ∑' r : ℕ, ENNReal.ofReal (f r y) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => hy_nn r]
      exact ENNReal.sum_le_tsum F
    have hsum_nn : 0 ≤ ∑ r ∈ F, f r y := sum_nonneg fun r _ => hy_nn r
    rw [← ENNReal.toReal_ofReal hsum_nn]
    exact ENNReal.toReal_mono hy_fin.ne hle
  exact hsummable.tendsto_atTop_zero

private theorem intIter_iterate_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (c : ℤ) (n : ℕ) (x : X) :
    (intIter T c)^[n] x = intIter T (c * (n : ℤ)) x := by
  induction n with
  | zero => simp [intIter_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← intIter_add]
    congr 1
    push_cast
    ring

private theorem birkhoff_error_ae_tendsto_zero
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) (c : ℤ)
    (h : ℕ → Y → ℝ) (hh_int : ∀ r, Integrable (h r) ν)
    (hh_nn : ∀ r, 0 ≤ᵐ[ν] h r)
    (hh_sum : ∀ r, ∫ y, h r y ∂ν ≤ (1 / 2 : ℝ) ^ r) :
    ∀ᵐ y ∂ν, ∃ E : ℕ → ℝ,
      (∀ r, Tendsto (fun N => cesaro N (fun n => h r (intIter S (c * n) y))) atTop (𝓝 (E r))) ∧
      Tendsto E atTop (𝓝 0) := by
  let Fc : SubSigma Y :=
    ⟨StatLean.TimeSeries.invariantSigma (intIter S c),
      StatLean.TimeSeries.invariantSigma_le (intIter S c)⟩
  have hBirk : ∀ r, ∀ᵐ y ∂ν,
      Tendsto (fun N => cesaro N (fun n => h r (intIter S (c * n) y)))
        atTop (𝓝 ((ν[h r | Fc.ms]) y)) := by
    intro r
    filter_upwards [StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
      (measurePreserving_intIter S hS c) (measurable_intIter S c) (hh_int r)] with y hy
    refine hy.congr fun N => ?_
    simp only [birkhoffAverage, birkhoffSum, cesaro, smul_eq_mul, intIter_iterate_eq]
  have hE_zero : ∀ᵐ y ∂ν, Tendsto (fun r => (ν[h r | Fc.ms]) y) atTop (𝓝 0) := by
    refine beppo_levi_ae_tendsto_zero (fun r => ν[h r | Fc.ms])
      (fun _ => integrable_condExp) (fun r => condExp_nonneg (hh_nn r)) fun r => ?_
    rw [integral_condExp Fc.le]
    exact hh_sum r
  filter_upwards [ae_all_iff.mpr hBirk, hE_zero] with y hy1 hy2
  exact ⟨fun r => (ν[h r | Fc.ms]) y, hy1, hy2⟩

private theorem ae_tendsto_of_L1_approx_one_bounded
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    {K : ℕ} (b : Fin K → ℤ)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (g : Fin K → Y → ℂ) (hg : ∀ i, Measurable (g i) ∧ ∀ y, ‖g i y‖ ≤ 1)
    (g_app : ℕ → Fin K → Y → ℂ) (hga : ∀ r i, Measurable (g_app r i) ∧ ∀ y, ‖g_app r i y‖ ≤ 1)
    (herr_L1 : ∀ r i, ∫ y, ‖g i y - g_app r i y‖ ∂ν ≤ (1 / 2 : ℝ) ^ r)
    (hconv : ∀ r, ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n => w n * ∏ i : Fin K, g_app r i (intIter S (b i * n) y)))
        atTop (𝓝 L)) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 L) := by
  have hBirk : ∀ i : Fin K, ∀ᵐ y ∂ν, ∃ E : ℕ → ℝ,
      (∀ r, Tendsto (fun N => cesaro N
        (fun n => ‖g i (intIter S (b i * n) y) - g_app r i (intIter S (b i * n) y)‖))
        atTop (𝓝 (E r))) ∧
      Tendsto E atTop (𝓝 0) := by
    intro i
    refine birkhoff_error_ae_tendsto_zero S hS (b i)
      (fun r y => ‖g i y - g_app r i y‖) (fun r => ?_)
      (fun _ => Eventually.of_forall fun _ => norm_nonneg _) (fun r => herr_L1 r i)
    refine (memLp_top_of_bound
      (((hg i).1.sub (hga r i).1).norm).aestronglyMeasurable 2
      (Eventually.of_forall fun y => ?_)).integrable (by simp)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖g i y - g_app r i y‖ ≤ ‖g i y‖ + ‖g_app r i y‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ((hg i).2 y) ((hga r i).2 y)
      _ = 2 := by norm_num
  filter_upwards [ae_all_iff.mpr hconv, ae_all_iff.mpr hBirk] with y hy_conv hy_err
  choose L_approx hL_approx using hy_conv
  choose E_i hEi_conv hEi_zero using hy_err
  let err : ℕ → ℕ → ℝ := fun r N =>
    ∑ i : Fin K, cesaro N
      (fun n => ‖g i (intIter S (b i * n) y) - g_app r i (intIter S (b i * n) y)‖)
  let E : ℕ → ℝ := fun r => ∑ i : Fin K, E_i i r
  have herr_le : ∀ r N,
      ‖cesaro N (fun n => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)) -
        cesaro N (fun n => w n * ∏ i : Fin K, g_app r i (intIter S (b i * n) y))‖ ≤ err r N := by
    intro r N
    by_cases hN : N = 0
    · subst hN; simp [cesaro, err]
    · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hdiff : cesaro N (fun n => w n * ∏ i : Fin K, g i (intIter S (b i * n) y)) -
          cesaro N (fun n => w n * ∏ i : Fin K, g_app r i (intIter S (b i * n) y)) =
          (N : ℂ)⁻¹ * ∑ n ∈ range N, w n *
            ((∏ i : Fin K, g i (intIter S (b i * n) y)) -
              (∏ i : Fin K, g_app r i (intIter S (b i * n) y))) := by
        simp only [cesaro, ← mul_sub, ← sum_sub_distrib]
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ range N, w n *
            ((∏ i : Fin K, g i (intIter S (b i * n) y)) -
              (∏ i : Fin K, g_app r i (intIter S (b i * n) y)))‖ ≤
          ∑ n ∈ range N, ∑ i : Fin K,
            ‖g i (intIter S (b i * n) y) - g_app r i (intIter S (b i * n) y)‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        rw [norm_mul]
        calc ‖w n‖ * ‖(∏ i : Fin K, g i (intIter S (b i * n) y)) -
                (∏ i : Fin K, g_app r i (intIter S (b i * n) y))‖
          _ ≤ 1 * ∑ i : Fin K,
                ‖g i (intIter S (b i * n) y) - g_app r i (intIter S (b i * n) y)‖ :=
              mul_le_mul (hw n)
                (norm_prod_sub_prod_le_sum univ _ _
                  (fun i _ => (hg i).2 _) (fun i _ => (hga r i).2 _))
                (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ range N, w n *
              ((∏ i : Fin K, g i (intIter S (b i * n) y)) -
                (∏ i : Fin K, g_app r i (intIter S (b i * n) y)))‖
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, ∑ i : Fin K,
              ‖g i (intIter S (b i * n) y) - g_app r i (intIter S (b i * n) y)‖ :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
        _ = err r N := by
            dsimp only [err, cesaro]
            rw [sum_comm, mul_sum]
  obtain ⟨L, _, hLA⟩ := tendsto_of_approx_tendsto _ _ L_approx err E hL_approx herr_le
    (fun r => tendsto_finset_sum _ fun i _ => hEi_conv i r)
    (by simpa only [sum_const_zero] using tendsto_finset_sum univ fun i _ => hEi_zero i)
  exact ⟨L, hLA⟩

private theorem clean_rescale_rep
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : SubSigma Y)
    (f : Y → ℂ) (hf : AEStronglyMeasurable[F.ms] f ν) (hmem : MemLp f ⊤ ν) :
    ∃ (C : ℝ) (f' : Y → ℂ),
      0 < C ∧ StronglyMeasurable[F.ms] f' ∧ (∀ y, ‖f' y‖ ≤ 1 / 2) ∧
      (f =ᵐ[ν] fun y => (C : ℂ) * f' y) := by
  let R : ℝ := lpNorm f ⊤ ν
  have hR0 : 0 ≤ R := lpNorm_nonneg
  let C : ℝ := 2 * (R + 1)
  have hC : 0 < C := by positivity
  let s : Set Y := {y | ‖hf.mk f y‖ ≤ R}
  have hs : MeasurableSet[F.ms] s := hf.stronglyMeasurable_mk.norm.measurable measurableSet_Iic
  let u : Y → ℂ := s.indicator (hf.mk f)
  have hu_sm : StronglyMeasurable[F.ms] u := hf.stronglyMeasurable_mk.indicator hs
  have hu_bdd : ∀ y, ‖u y‖ ≤ R := fun y => by
    by_cases hy : y ∈ s
    · dsimp only [u]; rw [Set.indicator_of_mem hy]; exact hy
    · simp [u, hy, hR0]
  have hu_ae : f =ᵐ[ν] u := by
    filter_upwards [hf.ae_eq_mk, ae_le_lpNorm_exponent_top hmem] with y hy1 hy2
    have hys : y ∈ s := by change ‖hf.mk f y‖ ≤ R; rwa [← hy1]
    simp [u, hys, hy1]
  let f' : Y → ℂ := fun y => ((C : ℂ)⁻¹) * u y
  refine ⟨C, f', hC, stronglyMeasurable_const.mul hu_sm, fun y => ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le]
    calc C⁻¹ * ‖u y‖ ≤ C⁻¹ * R := mul_le_mul_of_nonneg_left (hu_bdd y) (inv_nonneg.mpr hC.le)
      _ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hC]; linarith
  · have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
    filter_upwards [hu_ae] with y hy
    simp [f', hy, ← mul_assoc, mul_inv_cancel₀ hC0]

private theorem ae_tendsto_rescale
    (O : OrbitSpace)
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    {K : ℕ} (b : Fin K → ℤ)
    (G G' : C(O.Space, ℂ)) (CG : ℝ) (hG : ∀ w, G w = (CG : ℂ) * G' w)
    (g g' : Fin K → Y → ℂ) (C : Fin K → ℝ)
    (hg : ∀ i, g i =ᵐ[ν] fun y => (C i : ℂ) * g' i y)
    (hconv : ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n => G' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y)))
        atTop (𝓝 L)) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n => G (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        atTop (𝓝 L) := by
  have horb : ∀ᵐ y ∂ν, ∀ i : Fin K, ∀ n : ℕ,
      g i (intIter S (b i * n) y) = (C i : ℂ) * g' i (intIter S (b i * n) y) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro n
    exact (measurePreserving_intIter S hS (b i * n)).quasiMeasurePreserving.ae (hg i)
  filter_upwards [horb, hconv] with y hy ⟨L', hL'⟩
  let α : ℂ := (CG : ℂ) * ∏ i : Fin K, (C i : ℂ)
  refine ⟨α * L', (hL'.const_mul α).congr fun N => ?_⟩
  have hterm : ∀ n : ℕ,
      G (O.point n) * (∏ i : Fin K, g i (intIter S (b i * n) y)) =
        α * (G' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y)) := by
    intro n
    simp_rw [hG, hy _ n, prod_mul_distrib]
    dsimp only [α]
    ring
  simp only [cesaro, hterm, ← mul_sum]
  ring

/-! ### Private implementation of Proposition 4.4 (used in both Prop. 4.2 and Prop. 4.4) -/

private noncomputable def clampHalf (t : ℝ) : ℝ :=
  max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) t)

private theorem continuous_clampHalf : Continuous clampHalf :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem abs_clampHalf_le (t : ℝ) : |clampHalf t| ≤ 1 / 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampHalf_eq_self {t : ℝ} (ht : |t| ≤ 1 / 2) : clampHalf t = t := by
  rcases abs_le.mp ht with ⟨h1, h2⟩
  simp only [clampHalf, min_eq_right h2, max_eq_right h1]

private theorem limit_stage_aux
    (O : OrbitSpace)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (F_seq : ℕ → SubSigma Y) (hMono : ∀ n, (F_seq n).ms ≤ (F_seq (n + 1)).ms)
    (K : ℕ) (_hK : 1 ≤ K) (b : Fin K → ℤ) (_hb : Function.Injective b) (_hb0 : ∀ i, b i ≠ 0)
    (hIH : ∀ (m : ℕ) (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[(F_seq m).ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L)) :
    ∀ (G : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[(SubSigma.iSup F_seq).ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  intro G g hg
  let bcfG := BoundedContinuousFunction.mkOfCompact G
  let CG : ℝ := ‖bcfG‖ + 1
  have hCG : 0 < CG := by positivity
  let G' : C(O.Space, ℂ) := ⟨fun w => ((CG : ℂ)⁻¹) * G w, continuous_const.mul G.continuous⟩
  have hG'_bdd : ∀ w, ‖G' w‖ ≤ 1 := fun w => by
    change ‖((CG : ℂ)⁻¹) * G w‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hCG.le]
    have hw : ‖G w‖ ≤ ‖bcfG‖ := bcfG.norm_coe_le_norm w
    rw [inv_mul_le_iff₀ hCG]
    linarith
  have hG_eq : ∀ w, G w = (CG : ℂ) * G' w := fun w => by
    have hCG0 : (CG : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCG.ne'
    change G w = (CG : ℂ) * (((CG : ℂ)⁻¹) * G w)
    rw [← mul_assoc, mul_inv_cancel₀ hCG0, one_mul]
  choose C g' hC_pos hg'_sm hg'_bdd hg_eq using fun i =>
    clean_rescale_rep (SubSigma.iSup F_seq) (g i) (hg i).1 (hg i).2
  refine ae_tendsto_rescale O S hS b G G' CG hG_eq g g' C hg_eq ?_
  let ℱ : Filtration ℕ ‹MeasurableSpace Y› :=
    ⟨fun n => (F_seq n).ms, monotone_nat_of_le_succ hMono, fun n => (F_seq n).le⟩
  let g_re : Fin K → Y → ℝ := fun i y => (g' i y).re
  let g_im : Fin K → Y → ℝ := fun i y => (g' i y).im
  have hre_sm : ∀ i, StronglyMeasurable[⨆ n, ℱ n] (g_re i) :=
    fun i => Complex.continuous_re.comp_stronglyMeasurable (hg'_sm i)
  have him_sm : ∀ i, StronglyMeasurable[⨆ n, ℱ n] (g_im i) :=
    fun i => Complex.continuous_im.comp_stronglyMeasurable (hg'_sm i)
  have hre_bdd : ∀ i y, |g_re i y| ≤ 1 / 2 :=
    fun i y => (Complex.abs_re_le_norm _).trans (hg'_bdd i y)
  have him_bdd : ∀ i y, |g_im i y| ≤ 1 / 2 :=
    fun i y => (Complex.abs_im_le_norm _).trans (hg'_bdd i y)
  have hre_int : ∀ i, Integrable (g_re i) ν := fun i =>
    (memLp_top_of_bound ((hre_sm i).mono (SubSigma.iSup F_seq).le).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hre_bdd i y)).integrable
      (by simp)
  have him_int : ∀ i, Integrable (g_im i) ν := fun i =>
    (memLp_top_of_bound ((him_sm i).mono (SubSigma.iSup F_seq).le).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using him_bdd i y)).integrable
      (by simp)
  let h_seq : ℕ → Fin K → Y → ℂ := fun m i y =>
    ((clampHalf ((ν[g_re i | ℱ m]) y) : ℝ) : ℂ) +
      Complex.I * ((clampHalf ((ν[g_im i | ℱ m]) y) : ℝ) : ℂ)
  have hh_sm : ∀ m i, StronglyMeasurable[(F_seq m).ms] (h_seq m i) := fun m i =>
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      (continuous_clampHalf.comp_stronglyMeasurable stronglyMeasurable_condExp)).add
      (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
        (continuous_clampHalf.comp_stronglyMeasurable stronglyMeasurable_condExp)))
  have hh_bdd : ∀ m i y, ‖h_seq m i y‖ ≤ 1 := fun m i y => by
    calc ‖((clampHalf ((ν[g_re i | ℱ m]) y) : ℝ) : ℂ) +
            Complex.I * ((clampHalf ((ν[g_im i | ℱ m]) y) : ℝ) : ℂ)‖
      _ ≤ ‖((clampHalf ((ν[g_re i | ℱ m]) y) : ℝ) : ℂ)‖ +
            ‖Complex.I * ((clampHalf ((ν[g_im i | ℱ m]) y) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |clampHalf ((ν[g_re i | ℱ m]) y)| + |clampHalf ((ν[g_im i | ℱ m]) y)| := by
          simp [Complex.norm_real]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_clampHalf_le _) (abs_clampHalf_le _)
      _ = 1 := by norm_num
  have hh_L1 : ∀ i, Tendsto (fun m => ∫ y, ‖g' i y - h_seq m i y‖ ∂ν) atTop (𝓝 0) := by
    intro i
    have hae_lim : ∀ᵐ y ∂ν, Tendsto (fun m => ‖g' i y - h_seq m i y‖) atTop (𝓝 0) := by
      filter_upwards [(hre_int i).tendsto_ae_condExp (hre_sm i),
        (him_int i).tendsto_ae_condExp (him_sm i)] with y hy_re hy_im
      have h1 : Tendsto (fun m => clampHalf ((ν[g_re i | ℱ m]) y)) atTop (𝓝 (g_re i y)) := by
        simpa only [Function.comp_def, clampHalf_eq_self (hre_bdd i y)] using
          (continuous_clampHalf.tendsto _).comp hy_re
      have h2 : Tendsto (fun m => clampHalf ((ν[g_im i | ℱ m]) y)) atTop (𝓝 (g_im i y)) := by
        simpa only [Function.comp_def, clampHalf_eq_self (him_bdd i y)] using
          (continuous_clampHalf.tendsto _).comp hy_im
      have h3 : Tendsto (fun m => h_seq m i y) atTop (𝓝 (g' i y)) := by
        have hre_im : ((g_re i y : ℂ) + Complex.I * (g_im i y : ℂ)) = g' i y := by
          dsimp only [g_re, g_im]
          rw [mul_comm Complex.I, Complex.re_add_im]
        rw [← hre_im]
        exact ((Complex.continuous_ofReal.tendsto _).comp h1).add
          (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp h2))
      have h4 : Tendsto (fun m => g' i y - h_seq m i y) atTop (𝓝 (g' i y - g' i y)) :=
        tendsto_const_nhds.sub h3
      simpa only [sub_self, norm_zero] using h4.norm
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : Y => (2 : ℝ))
      (fun m => ((((hg'_sm i).mono (SubSigma.iSup F_seq).le).sub
        ((hh_sm m i).mono (F_seq m).le)).norm).aestronglyMeasurable)
      (integrable_const 2)
      (fun m => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.sub_apply]
        calc ‖g' i y - h_seq m i y‖ ≤ ‖g' i y‖ + ‖h_seq m i y‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add ((hg'_bdd i y).trans (by norm_num)) (hh_bdd m i y)
          _ = 2 := by norm_num)
      (by simpa only [Pi.sub_apply] using hae_lim)
    simpa only [Pi.sub_apply, integral_zero] using hdom
  have hex_m : ∀ r : ℕ, ∃ m : ℕ, ∀ i : Fin K, ∫ y, ‖g' i y - h_seq m i y‖ ∂ν ≤ (1 / 2 : ℝ) ^ r := by
    intro r
    have hev : ∀ᶠ m in atTop, ∀ i : Fin K, ∫ y, ‖g' i y - h_seq m i y‖ ∂ν ≤ (1 / 2 : ℝ) ^ r := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [Metric.tendsto_nhds.mp (hh_L1 i) ((1 / 2 : ℝ) ^ r) (by positivity)] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans hm.le
    exact hev.exists
  choose m_seq hm_seq using hex_m
  refine ae_tendsto_of_L1_approx_one_bounded S hS b (fun n => G' (O.point n))
    (fun n => hG'_bdd (O.point n)) g'
    (fun i => ⟨((hg'_sm i).mono (SubSigma.iSup F_seq).le).measurable,
      fun y => (hg'_bdd i y).trans (by norm_num)⟩)
    (fun r i => h_seq (m_seq r) i)
    (fun r i => ⟨((hh_sm (m_seq r) i).mono (F_seq (m_seq r)).le).measurable,
      hh_bdd (m_seq r) i⟩)
    hm_seq fun r => hIH (m_seq r) G' (fun i => h_seq (m_seq r) i) fun i =>
      ⟨(hh_sm (m_seq r) i).aestronglyMeasurable,
        memLp_top_of_bound ((hh_sm (m_seq r) i).mono (F_seq (m_seq r)).le).aestronglyMeasurable 1
          (Eventually.of_forall (hh_bdd (m_seq r) i))⟩

/-! ### Private helper lemmas for Proposition 4.2: nilsequence algebra & Host--Kra monotonicity -/

private theorem isNilsequenceOfStep_comp_mul {q : ℕ} {v : ℤ → ℂ}
    (hv : IsNilsequenceOfStep q v) (c : ℤ) :
    IsNilsequenceOfStep q (fun n => v (c * n)) := by
  by_cases hq : q = 0
  · simp only [IsNilsequenceOfStep, hq, ↓reduceIte] at hv ⊢
    rcases hv with ⟨z, hz⟩
    exact ⟨z, fun n => hz (c * n)⟩
  · simp only [IsNilsequenceOfStep, hq, ↓reduceIte] at hv ⊢
    intro ε hε
    obtain ⟨w, ⟨hq1, M, ψ, hw⟩, hvw⟩ := hv ε hε
    let M' : Nilrotation q := { M with g := M.g ^ c }
    refine ⟨fun n => w (c * n), ⟨hq1, M', ψ, fun n => ?_⟩, fun n => hvw (c * n)⟩
    dsimp only
    rw [hw (c * n)]
    change ψ (QuotientGroup.mk (M.g ^ (c * n))) = ψ (QuotientGroup.mk ((M.g ^ c) ^ n))
    rw [zpow_mul]

private theorem isBasicNilsequence_bdd {q : ℕ} {v : ℤ → ℂ} (hv : IsBasicNilsequence q v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℤ, ‖v n‖ ≤ B := by
  rcases hv with ⟨_, M, ψ, hψ⟩
  let bcf := BoundedContinuousFunction.mkOfCompact ψ
  refine ⟨‖bcf‖, norm_nonneg _, fun n => ?_⟩
  rw [hψ n]
  exact bcf.norm_coe_le_norm _

private theorem isNilsequenceOfStep_bdd {q : ℕ} {u : ℤ → ℂ} (hu : IsNilsequenceOfStep q u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℤ, ‖u n‖ ≤ B := by
  unfold IsNilsequenceOfStep at hu
  split_ifs at hu with hq
  · rcases hu with ⟨c, hc⟩
    exact ⟨‖c‖, norm_nonneg _, fun n => by rw [hc n]⟩
  · obtain ⟨v, hv, huv⟩ := hu 1 zero_lt_one
    obtain ⟨B, hB0, hBv⟩ := isBasicNilsequence_bdd hv
    refine ⟨B + 1, by positivity, fun n => ?_⟩
    calc ‖u n‖ = ‖(u n - v n) + v n‖ := by rw [sub_add_cancel]
      _ ≤ ‖u n - v n‖ + ‖v n‖ := norm_add_le _ _
      _ ≤ 1 + B := add_le_add (huv n).le (hBv n)
      _ = B + 1 := add_comm _ _

private noncomputable def nilrotationProd {q₁ q₂ : ℕ} (M₁ : Nilrotation q₁) (M₂ : Nilrotation q₂) :
    Nilrotation (max q₁ q₂) where
  E := M₁.E × M₂.E
  G := M₁.G × M₂.G
  charts := prodChartedSpace M₁.E M₁.G M₂.E M₂.G
  lie := by
    let cs : ChartedSpace (M₁.E × M₂.E) (M₁.G × M₂.G) :=
      prodChartedSpace M₁.E M₁.G M₂.E M₂.G
    letI : ChartedSpace (ModelProd M₁.E M₂.E) (M₁.G × M₂.G) := cs
    show @LieGroup ℝ _ (M₁.E × M₂.E) _ (M₁.E × M₂.E) _ _ 𝓘(ℝ, M₁.E × M₂.E)
      ((⊤ : ℕ∞) : WithTop ℕ∞) (M₁.G × M₂.G) _ _ cs
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  step_le := by
    rw [Subgroup.top_lowerCentralSeries_prod]
    have h1 : (⊤ : Subgroup M₁.G).lowerCentralSeries (max q₁ q₂) = ⊥ :=
      eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_left q₁ q₂)).trans
        M₁.step_le.le)
    have h2 : (⊤ : Subgroup M₂.G).lowerCentralSeries (max q₁ q₂) = ⊥ :=
      eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_right q₁ q₂)).trans
        M₂.step_le.le)
    rw [h1, h2]
    ext ⟨x, y⟩
    simp [Subgroup.mem_prod]
  Γ := M₁.Γ.prod M₂.Γ
  discrete := by
    let e : ↥M₁.Γ × ↥M₂.Γ ≃ₜ ↥(M₁.Γ.prod M₂.Γ) :=
      { toFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        invFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
    exact e.discreteTopology
  cocompact := by
    letI : IsTopologicalGroup M₁.G :=
      topologicalGroup_of_lieGroup 𝓘(ℝ, M₁.E) ((⊤ : ℕ∞) : WithTop ℕ∞)
    letI : IsTopologicalGroup M₂.G :=
      topologicalGroup_of_lieGroup 𝓘(ℝ, M₂.E) ((⊤ : ℕ∞) : WithTop ℕ∞)
    let e := (QuotientGroup.prodEquiv M₁.Γ M₂.Γ).symm
    have he_cont : Continuous e := by
      rw [← (IsOpenQuotientMap.prodMap
        (QuotientGroup.isOpenQuotientMap_mk (N := M₁.Γ))
        (QuotientGroup.isOpenQuotientMap_mk (N := M₂.Γ))).continuous_comp_iff]
      exact QuotientGroup.continuous_mk
    exact ⟨by rw [← Set.range_eq_univ.mpr e.surjective]; exact isCompact_range he_cont⟩
  g := (M₁.g, M₂.g)

private noncomputable def nilrotationProdProj {q₁ q₂ : ℕ}
    (M₁ : Nilrotation q₁) (M₂ : Nilrotation q₂) :
    C((M₁.G × M₂.G) ⧸ (M₁.Γ.prod M₂.Γ), (M₁.G ⧸ M₁.Γ) × (M₂.G ⧸ M₂.Γ)) := by
  letI : IsTopologicalGroup M₁.G :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, M₁.E) ((⊤ : ℕ∞) : WithTop ℕ∞)
  letI : IsTopologicalGroup M₂.G :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, M₂.E) ((⊤ : ℕ∞) : WithTop ℕ∞)
  refine ⟨QuotientGroup.prodEquiv M₁.Γ M₂.Γ, ?_⟩
  rw [← (QuotientGroup.isOpenQuotientMap_mk (N := M₁.Γ.prod M₂.Γ)).continuous_comp_iff]
  exact QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk

private theorem isNilsequence_const (c : ℂ) : IsNilsequence (fun _ => c) :=
  ⟨0, by simp [IsNilsequenceOfStep]⟩

private theorem isNilsequence_const_add (c : ℂ) {u : ℤ → ℂ} (hu : IsNilsequence u) :
    IsNilsequence (fun n => c + u n) := by
  rcases hu with ⟨q, hq_step⟩
  refine ⟨q, ?_⟩
  by_cases hq0 : q = 0
  · simp only [IsNilsequenceOfStep, hq0, ↓reduceIte] at hq_step ⊢
    rcases hq_step with ⟨z, hz⟩
    exact ⟨c + z, fun n => by rw [hz n]⟩
  · simp only [IsNilsequenceOfStep, hq0, ↓reduceIte] at hq_step ⊢
    intro ε hε
    obtain ⟨v, ⟨hq1, M, ψ, hv⟩, huv⟩ := hq_step ε hε
    refine ⟨fun n => c + v n,
      ⟨hq1, M, ⟨fun z => c + ψ z, continuous_const.add ψ.continuous⟩,
        fun n => by simp [hv n]⟩,
      fun n => by simpa only [add_sub_add_left_eq_sub] using huv n⟩

private theorem isNilsequence_const_mul (c : ℂ) {u : ℤ → ℂ} (hu : IsNilsequence u) :
    IsNilsequence (fun n => c * u n) := by
  rcases hu with ⟨q, hq_step⟩
  refine ⟨q, ?_⟩
  by_cases hq0 : q = 0
  · simp only [IsNilsequenceOfStep, hq0, ↓reduceIte] at hq_step ⊢
    rcases hq_step with ⟨z, hz⟩
    exact ⟨c * z, fun n => by rw [hz n]⟩
  · simp only [IsNilsequenceOfStep, hq0, ↓reduceIte] at hq_step ⊢
    intro ε hε
    obtain ⟨v, ⟨hq1, M, ψ, hv⟩, huv⟩ := hq_step (ε / (‖c‖ + 1)) (by positivity)
    refine ⟨fun n => c * v n,
      ⟨hq1, M, ⟨fun z => c * ψ z, continuous_const.mul ψ.continuous⟩,
        fun n => by simp [hv n]⟩,
      fun n => ?_⟩
    rw [← mul_sub, norm_mul]
    have hlt : ‖u n - v n‖ < ε / (‖c‖ + 1) := huv n
    calc ‖c‖ * ‖u n - v n‖ ≤ ‖c‖ * (ε / (‖c‖ + 1)) :=
          mul_le_mul_of_nonneg_left hlt.le (norm_nonneg c)
      _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one ‖c‖) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem isNilsequence_add {u₁ u₂ : ℤ → ℂ}
    (hu₁ : IsNilsequence u₁) (hu₂ : IsNilsequence u₂) :
    IsNilsequence (fun n => u₁ n + u₂ n) := by
  rcases hu₁ with ⟨q₁, h₁⟩
  by_cases hq₁ : q₁ = 0
  · subst hq₁
    rcases (by simpa [IsNilsequenceOfStep] using h₁ : ∃ c : ℂ, ∀ n, u₁ n = c) with ⟨c, hc⟩
    have heq : (fun n => u₁ n + u₂ n) = (fun n => c + u₂ n) := by funext n; rw [hc n]
    rw [heq]
    exact isNilsequence_const_add c hu₂
  · rcases hu₂ with ⟨q₂, h₂⟩
    by_cases hq₂ : q₂ = 0
    · subst hq₂
      rcases (by simpa [IsNilsequenceOfStep] using h₂ : ∃ c : ℂ, ∀ n, u₂ n = c) with ⟨c, hc⟩
      have hcomm : (fun n => u₁ n + u₂ n) = (fun n => c + u₁ n) := by
        funext n; rw [hc n, add_comm]
      rw [hcomm]
      exact isNilsequence_const_add c ⟨q₁, h₁⟩
    · have hq1_le : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr hq₁
      have hmax0 : max q₁ q₂ ≠ 0 := by omega
      refine ⟨max q₁ q₂, ?_⟩
      unfold IsNilsequenceOfStep
      rw [if_neg hmax0]
      unfold IsNilsequenceOfStep at h₁ h₂
      rw [if_neg hq₁] at h₁
      rw [if_neg hq₂] at h₂
      intro ε hε
      obtain ⟨v₁, ⟨_, M₁, ψ₁, hv₁⟩, huv₁⟩ := h₁ (ε / 2) (by positivity)
      obtain ⟨v₂, ⟨_, M₂, ψ₂, hv₂⟩, huv₂⟩ := h₂ (ε / 2) (by positivity)
      let π := nilrotationProdProj M₁ M₂
      let ψ : C((nilrotationProd M₁ M₂).G ⧸ (nilrotationProd M₁ M₂).Γ, ℂ) :=
        ⟨fun z => ψ₁ (π z).1 + ψ₂ (π z).2,
          (ψ₁.continuous.comp (continuous_fst.comp π.continuous)).add
            (ψ₂.continuous.comp (continuous_snd.comp π.continuous))⟩
      refine ⟨fun n => v₁ n + v₂ n,
        ⟨hq1_le.trans (le_max_left _ _), nilrotationProd M₁ M₂, ψ, fun n => ?_⟩,
        fun n => ?_⟩
      · dsimp only; rw [hv₁ n, hv₂ n]; rfl
      · calc ‖(u₁ n + u₂ n) - (v₁ n + v₂ n)‖
          _ = ‖(u₁ n - v₁ n) + (u₂ n - v₂ n)‖ := by ring_nf
          _ ≤ ‖u₁ n - v₁ n‖ + ‖u₂ n - v₂ n‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add (huv₁ n) (huv₂ n)
          _ = ε := add_halves ε

private theorem isNilsequence_mul {u₁ u₂ : ℤ → ℂ}
    (hu₁ : IsNilsequence u₁) (hu₂ : IsNilsequence u₂) :
    IsNilsequence (fun n => u₁ n * u₂ n) := by
  rcases hu₁ with ⟨q₁, h₁⟩
  by_cases hq₁ : q₁ = 0
  · subst hq₁
    rcases (by simpa [IsNilsequenceOfStep] using h₁ : ∃ c : ℂ, ∀ n, u₁ n = c) with ⟨c, hc⟩
    have heq : (fun n => u₁ n * u₂ n) = (fun n => c * u₂ n) := by funext n; rw [hc n]
    rw [heq]
    exact isNilsequence_const_mul c hu₂
  · rcases hu₂ with ⟨q₂, h₂⟩
    by_cases hq₂ : q₂ = 0
    · subst hq₂
      rcases (by simpa [IsNilsequenceOfStep] using h₂ : ∃ c : ℂ, ∀ n, u₂ n = c) with ⟨c, hc⟩
      have hcomm : (fun n => u₁ n * u₂ n) = (fun n => c * u₁ n) := by
        funext n; rw [hc n, mul_comm]
      rw [hcomm]
      exact isNilsequence_const_mul c ⟨q₁, h₁⟩
    · obtain ⟨B₁, hB₁0, hB₁⟩ := isNilsequenceOfStep_bdd h₁
      have hq1_le : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr hq₁
      have hmax0 : max q₁ q₂ ≠ 0 := by omega
      refine ⟨max q₁ q₂, ?_⟩
      unfold IsNilsequenceOfStep
      rw [if_neg hmax0]
      unfold IsNilsequenceOfStep at h₁ h₂
      rw [if_neg hq₁] at h₁
      rw [if_neg hq₂] at h₂
      intro ε hε
      obtain ⟨v₂, hv₂_basic, huv₂⟩ := h₂ (ε / (2 * (B₁ + 1))) (by positivity)
      obtain ⟨B₂, hB₂0, hB₂⟩ := isBasicNilsequence_bdd hv₂_basic
      obtain ⟨v₁, hv₁_basic, huv₁⟩ := h₁ (ε / (2 * (B₂ + 1))) (by positivity)
      rcases hv₁_basic with ⟨_, M₁, ψ₁, hv₁⟩
      rcases hv₂_basic with ⟨_, M₂, ψ₂, hv₂⟩
      let π := nilrotationProdProj M₁ M₂
      let ψ : C((nilrotationProd M₁ M₂).G ⧸ (nilrotationProd M₁ M₂).Γ, ℂ) :=
        ⟨fun z => ψ₁ (π z).1 * ψ₂ (π z).2,
          (ψ₁.continuous.comp (continuous_fst.comp π.continuous)).mul
            (ψ₂.continuous.comp (continuous_snd.comp π.continuous))⟩
      refine ⟨fun n => v₁ n * v₂ n,
        ⟨hq1_le.trans (le_max_left _ _), nilrotationProd M₁ M₂, ψ, fun n => ?_⟩,
        fun n => ?_⟩
      · dsimp only; rw [hv₁ n, hv₂ n]; rfl
      · have hsplit : u₁ n * u₂ n - v₁ n * v₂ n =
            u₁ n * (u₂ n - v₂ n) + (u₁ n - v₁ n) * v₂ n := by ring
        rw [hsplit]
        have hterm1 : ‖u₁ n * (u₂ n - v₂ n)‖ < ε / 2 := by
          rw [norm_mul]
          calc ‖u₁ n‖ * ‖u₂ n - v₂ n‖
            _ ≤ B₁ * (ε / (2 * (B₁ + 1))) :=
                mul_le_mul (hB₁ n) (huv₂ n).le (norm_nonneg _) hB₁0
            _ < (B₁ + 1) * (ε / (2 * (B₁ + 1))) :=
                mul_lt_mul_of_pos_right (lt_add_one B₁) (by positivity)
            _ = ε / 2 := by field_simp
        have hterm2 : ‖(u₁ n - v₁ n) * v₂ n‖ < ε / 2 := by
          rw [norm_mul]
          calc ‖u₁ n - v₁ n‖ * ‖v₂ n‖
            _ ≤ (ε / (2 * (B₂ + 1))) * B₂ :=
                mul_le_mul (huv₁ n).le (hB₂ n) (norm_nonneg _) (by positivity)
            _ < (ε / (2 * (B₂ + 1))) * (B₂ + 1) :=
                mul_lt_mul_of_pos_left (lt_add_one B₂) (by positivity)
            _ = ε / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt (by linarith)

private theorem isNilsequence_finset_prod {ι : Type*} (s : Finset ι) (u : ι → ℤ → ℂ)
    (hu : ∀ i ∈ s, IsNilsequence (u i)) :
    IsNilsequence (fun n => ∏ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty] using isNilsequence_const 1
  | insert a t ha ih =>
    simp_rw [prod_insert ha]
    exact isNilsequence_mul (hu a (mem_insert_self a t))
      (ih fun i hi => hu i (mem_insert_of_mem hi))

private noncomputable def hostKraSubSigma
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (k : ℕ) : SubSigma Y :=
  ⟨hostKraFactor ν S k, hostKraFactor_le ν S k⟩

private def nullExt {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (F : SubSigma Y) : SubSigma Y where
  ms :=
    { MeasurableSet' := fun A =>
        MeasurableSet A ∧ ∃ B, MeasurableSet[F.ms] B ∧ A =ᵐ[ν] B
      measurableSet_empty := ⟨MeasurableSet.empty, ∅, F.ms.measurableSet_empty, EventuallyEqSet.rfl⟩
      measurableSet_compl := fun _ ⟨hA, B, hB, h0⟩ =>
        ⟨hA.compl, Bᶜ, F.ms.measurableSet_compl B hB, h0.compl⟩
      measurableSet_iUnion := fun f hf => by
        refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
        choose B hB h0 using fun n => (hf n).2
        exact ⟨⋃ n, B n, F.ms.measurableSet_iUnion B hB,
          EventuallyEqSet.countable_iUnion h0⟩ }
  le := fun _ h => h.1

private theorem le_nullExt {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (F : SubSigma Y) : F.ms ≤ (nullExt ν F).ms :=
  fun A hA => ⟨F.le A hA, A, hA, EventuallyEqSet.rfl⟩

private theorem aestronglyMeasurable_of_nullExt
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (F : SubSigma Y) {f : Y → ℂ}
    (hf_meas : AEStronglyMeasurable[(nullExt ν F).ms] f ν) (hf_mem : MemLp f ⊤ ν) :
    AEStronglyMeasurable[F.ms] f ν := by
  have hf_int : Integrable f ν := hf_mem.integrable (by simp)
  have h1 : ν[f | F.ms] =ᵐ[ν] ν[f | (nullExt ν F).ms] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (g := ν[f | F.ms]) (nullExt ν F).le hf_int
      (fun _ _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      (stronglyMeasurable_condExp.mono (le_nullExt ν F)).aestronglyMeasurable
    rcases hs with ⟨_, B, hB, hsB⟩
    rw [setIntegral_congr_set hsB, setIntegral_condExp F.le hf_int hB,
      setIntegral_congr_set hsB.symm]
  have h2 : ν[f | (nullExt ν F).ms] =ᵐ[ν] f :=
    condExp_of_aestronglyMeasurable' (nullExt ν F).le hf_meas hf_int
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr (h1.trans h2)

private theorem condExp_mul_pullout_right
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : SubSigma Y)
    {f g : Y → ℂ} (hg : AEStronglyMeasurable[F.ms] g ν)
    (hfg : Integrable (fun y => f y * g y) ν) (hf : Integrable f ν) :
    ν[fun y => f y * g y | F.ms] =ᵐ[ν] fun y => (ν[f | F.ms]) y * g y :=
  condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hg hfg hf

private theorem nullExt_hostKraFactor_mono
    (hPub : PublishedInputs)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (k : ℕ) :
    (nullExt ν (hostKraSubSigma ν S k)).ms ≤ (nullExt ν (hostKraSubSigma ν S (k + 1))).ms := by
  rintro A ⟨hA_meas, A₀, hA₀, hAA₀⟩
  let f : Y → ℂ := A₀.indicator (fun _ => (1 : ℂ))
  have hf_sm : StronglyMeasurable[hostKraFactor ν S k] f :=
    stronglyMeasurable_const.indicator hA₀
  have hf_mem : MemLp f ⊤ ν :=
    memLp_top_of_bound ((hf_sm.mono (hostKraFactor_le ν S k)).aestronglyMeasurable) 1
      (Eventually.of_forall fun y => by by_cases hy : y ∈ A₀ <;> simp [f, hy])
  let g : Y → ℂ := ν[f | hostKraFactor ν S (k + 1)]
  have hg_sm : StronglyMeasurable[hostKraFactor ν S (k + 1)] g := stronglyMeasurable_condExp
  have hg_mem : MemLp g ⊤ ν := hf_mem.condExp (by simp)
  let h : Y → ℂ := f - g
  have hh_mem : MemLp h ⊤ ν := hf_mem.sub hg_mem
  have hf_int : Integrable f ν := hf_mem.integrable (by simp)
  have hg_int : Integrable g ν := hg_mem.integrable (by simp)
  have hh_int : Integrable h ν := hh_mem.integrable (by simp)
  have hh_cond_k1 : ν[h | hostKraFactor ν S (k + 1)] =ᵐ[ν] 0 := by
    have hsub := condExp_sub hf_int hg_int (hostKraFactor ν S (k + 1))
    have htower := condExp_condExp_of_le (le_rfl : hostKraFactor ν S (k + 1) ≤ _)
      (hostKraFactor_le ν S (k + 1)) (f := f) (μ := ν)
    filter_upwards [hsub, htower] with y hy1 hy2
    change (ν[f - g | hostKraFactor ν S (k + 1)]) y = 0
    rw [hy1, Pi.sub_apply, hy2, sub_self]
  have hu_k2 : uniformityPower ν (intIter S) (k + 2) h = 0 :=
    (hPub.hk05_display42 Y ν S hS (k + 1) h hh_mem).mpr hh_cond_k1
  have hu_k1_eq : intIter (intIterEquiv S 1) = intIter S := by
    funext m y
    simp [intIter, intIterEquiv, ← zpow_mul]
  have hu_k1 : uniformityPower ν (intIter S) (k + 1) h = 0 := by
    have hv := hPub.cfh11_power_vanish Y ν S hS (k + 1) (by omega) 1 one_ne_zero h hh_mem hu_k2
    rwa [hu_k1_eq] at hv
  have hh_cond_k : ν[h | hostKraFactor ν S k] =ᵐ[ν] 0 :=
    (hPub.hk05_display42 Y ν S hS k h hh_mem).mp hu_k1
  have hcf_mem : MemLp (fun y => conj (f y)) ⊤ ν := by
    refine memLp_top_of_bound
      ((Complex.continuous_conj.comp_stronglyMeasurable
        (hf_sm.mono (hostKraFactor_le ν S k))).aestronglyMeasurable) 1
      (Eventually.of_forall fun y => ?_)
    rw [RCLike.norm_conj]
    by_cases hy : y ∈ A₀ <;> simp [f, hy]
  have hcg_mem : MemLp (fun y => conj (g y)) ⊤ ν := by
    refine memLp_top_of_bound
      ((Complex.continuous_conj.comp_stronglyMeasurable
        (hg_sm.mono (hostKraFactor_le ν S (k + 1)))).aestronglyMeasurable)
      (lpNorm g ⊤ ν) ?_
    filter_upwards [ae_le_lpNorm_exponent_top hg_mem] with y hy
    rwa [RCLike.norm_conj]
  have hint_hf : Integrable (fun y => h y * conj (f y)) ν :=
    hh_int.mul_of_top_left hcf_mem
  have hint_hg : Integrable (fun y => h y * conj (g y)) ν :=
    hh_int.mul_of_top_left hcg_mem
  have hzero_f : ∫ y, h y * conj (f y) ∂ν = 0 := by
    rw [← integral_condExp (hostKraFactor_le ν S k)]
    have hp := condExp_mul_pullout_right (hostKraSubSigma ν S k)
      (Complex.continuous_conj.comp_stronglyMeasurable hf_sm).aestronglyMeasurable hint_hf hh_int
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp, hh_cond_k] with y hy1 hy2
    dsimp only [hostKraSubSigma] at hy1
    rw [hy1, hy2, Pi.zero_apply, zero_mul]
  have hzero_g : ∫ y, h y * conj (g y) ∂ν = 0 := by
    rw [← integral_condExp (hostKraFactor_le ν S (k + 1))]
    have hp := condExp_mul_pullout_right (hostKraSubSigma ν S (k + 1))
      (Complex.continuous_conj.comp_stronglyMeasurable hg_sm).aestronglyMeasurable hint_hg hh_int
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp, hh_cond_k1] with y hy1 hy2
    dsimp only [hostKraSubSigma] at hy1
    rw [hy1, hy2, Pi.zero_apply, zero_mul]
  have hint_hh : Integrable (fun y => h y * conj (h y)) ν := by
    have heq : (fun y => h y * conj (h y)) =
        (fun y => h y * conj (f y) - h y * conj (g y)) := by
      funext y; simp only [h, Pi.sub_apply, map_sub, mul_sub]
    rw [heq]
    exact hint_hf.sub hint_hg
  have hnorm_sq_int : ∫ y, ‖h y‖ ^ 2 ∂ν = 0 := by
    have hre_eq : (fun y => ‖h y‖ ^ 2) = fun y => (h y * conj (h y)).re := by
      funext y
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hre_comm : ∫ y, (h y * conj (h y)).re ∂ν = (∫ y, h y * conj (h y) ∂ν).re :=
      Complex.reCLM.integral_comp_comm hint_hh
    rw [hre_eq, hre_comm]
    have hsub_eq : (fun y => h y * conj (h y)) =
        (fun y => h y * conj (f y) - h y * conj (g y)) := by
      funext y; simp only [h, Pi.sub_apply, map_sub, mul_sub]
    rw [hsub_eq, integral_sub hint_hf hint_hg, hzero_f, hzero_g, sub_zero, Complex.zero_re]
  have hfg : f =ᵐ[ν] g := by
    have hre_int : Integrable (fun y => ‖h y‖ ^ 2) ν := by
      have hre_eq : (fun y => ‖h y‖ ^ 2) = fun y => (h y * conj (h y)).re := by
        funext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre_eq]
      exact Complex.reCLM.integrable_comp hint_hh
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hre_int).mp hnorm_sq_int
    filter_upwards [hae0] with y hy
    have h0 : h y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
    exact sub_eq_zero.mp h0
  let B : Set Y := (fun y => (g y).re) ⁻¹' Set.Ici (1 / 2 : ℝ)
  have hB_meas : MeasurableSet[hostKraFactor ν S (k + 1)] B :=
    (Complex.continuous_re.comp_stronglyMeasurable hg_sm).measurable measurableSet_Ici
  have hA₀B : A₀ =ᵐ[ν] B := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hfg] with y hy
    by_cases hmem : y ∈ A₀
    · simp [f, B, hmem, ← hy]; norm_num
    · simp [f, B, hmem, ← hy]
  exact ⟨hA_meas, B, hB_meas, hAA₀.trans hA₀B⟩

private theorem invariants_symm_eq {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) :
    MeasurableSpace.invariants (e.symm : α → α) = MeasurableSpace.invariants (e : α → α) := by
  ext s
  simp only [MeasurableSpace.measurableSet_invariants]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · calc (e : α → α) ⁻¹' s = (e : α → α) ⁻¹' ((e.symm : α → α) ⁻¹' s) := by rw [h]
      _ = s := by ext x; simp
  · calc (e.symm : α → α) ⁻¹' s = (e.symm : α → α) ⁻¹' ((e : α → α) ⁻¹' s) := by rw [h]
      _ = s := by ext x; simp

private theorem cubeMeasurePair_symm_eq
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    ∀ k : ℕ, cubeMeasurePair ν S.symm k = cubeMeasurePair ν S k
  | 0 => rfl
  | k + 1 => by
    apply Subtype.ext
    simp only [cubeMeasurePair, cubeMeasurePair_symm_eq ν S k]
    letI : IsProbabilityMeasure (cubeMeasurePair ν S k).1 := (cubeMeasurePair ν S k).2
    have hcs : (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)) =
        ((cubeShift S k).symm : (Cube k → Y) → (Cube k → Y)) := by
      funext c v; rfl
    have hinv : MeasurableSpace.invariants (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)) =
        MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)) := by
      rw [hcs, invariants_symm_eq (cubeShift S k)]
    let F₁ : SubSigma (Cube k → Y) :=
      ⟨MeasurableSpace.invariants (cubeShift S.symm k : (Cube k → Y) → (Cube k → Y)),
        invariants_le_ambient _⟩
    let F₂ : SubSigma (Cube k → Y) :=
      ⟨MeasurableSpace.invariants (cubeShift S k : (Cube k → Y) → (Cube k → Y)),
        invariants_le_ambient _⟩
    have hF_ext : ∀ (A₁ A₂ : SubSigma (Cube k → Y)), A₁.ms = A₂.ms → A₁ = A₂ := by
      rintro ⟨ms₁, le₁⟩ ⟨ms₂, le₂⟩ h; subst h; rfl
    have hF : F₁ = F₂ := hF_ext F₁ F₂ hinv
    have hsq : relIndepSquare (cubeMeasurePair ν S k).1 F₁.ms F₁.le =
        relIndepSquare (cubeMeasurePair ν S k).1 F₂.ms F₂.le := by
      rw [hF]
    exact congrArg (fun μ => μ.map (cubeSplitEquiv Y k)) hsq

private theorem hostKraFactor_symm_eq
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) :
    ∀ k : ℕ, hostKraFactor ν S.symm k = hostKraFactor ν S k
  | 0 => invariants_symm_eq S
  | k + 1 => by
    have hcm : cubeMeasure ν S.symm (k + 2) = cubeMeasure ν S (k + 2) :=
      congrArg Subtype.val (cubeMeasurePair_symm_eq ν S (k + 2))
    simp only [hostKraFactor, hcm]

private theorem intIter_symm_eq {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (m : ℤ) (x : X) :
    intIter T.symm m x = intIter T (-m) x := by
  change (T.symm.toEquiv ^ m) x = (T.toEquiv ^ (-m)) x
  have h : (T.symm.toEquiv : Equiv.Perm X) = (T.toEquiv : Equiv.Perm X)⁻¹ := rfl
  rw [h, inv_zpow']

private theorem prop_4_2_level_k
    (hPub : PublishedInputs)
    (O : OrbitSpace)
    (hA : ∀ (F : C(O.Space, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
      ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (O.point n))) atTop (𝓝 L))
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (K : ℕ) (_hK : 1 ≤ K) (b : Fin K → ℤ) (_hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (k : ℕ) (G : C(O.Space, ℂ))
    (h : Fin K → Y → ℂ)
    (hh : ∀ i, AEStronglyMeasurable[hostKraFactor ν S k] (h i) ν ∧ MemLp (h i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  let bcfG := BoundedContinuousFunction.mkOfCompact G
  let CG : ℝ := ‖bcfG‖ + 1
  have hCG : 0 < CG := by positivity
  let G' : C(O.Space, ℂ) := ⟨fun w => ((CG : ℂ)⁻¹) * G w, continuous_const.mul G.continuous⟩
  have hG'_bdd : ∀ w, ‖G' w‖ ≤ 1 := fun w => by
    change ‖((CG : ℂ)⁻¹) * G w‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hCG.le]
    have hw : ‖G w‖ ≤ ‖bcfG‖ := bcfG.norm_coe_le_norm w
    rw [inv_mul_le_iff₀ hCG]
    linarith
  have hG_eq : ∀ w, G w = (CG : ℂ) * G' w := fun w => by
    have hCG0 : (CG : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCG.ne'
    change G w = (CG : ℂ) * (((CG : ℂ)⁻¹) * G w)
    rw [← mul_assoc, mul_inv_cancel₀ hCG0, one_mul]
  choose C h' _hC_pos hh'_sm hh'_bdd hh_eq using fun i =>
    clean_rescale_rep (hostKraSubSigma ν S k) (h i) (hh i).1 (hh i).2
  refine ae_tendsto_rescale O S hS b G G' CG hG_eq h h' C hh_eq ?_
  have hex_approx : ∀ (r : ℕ) (i : Fin K), ∃ φ : Y → ℂ,
      Measurable φ ∧ (∀ y, ‖φ y‖ ≤ 1) ∧
      (∫ y, ‖h' i y - φ y‖ ∂ν) ≤ (1 / 2 : ℝ) ^ r ∧
      ∀ᵐ y ∂ν, ∃ u : ℤ → ℂ, IsNilsequence u ∧
        ∀ n : ℕ, 1 ≤ n → φ (intIter S (b i * n) y) = u n := by
    intro r i
    let Si : Y ≃ᵐ Y := if 0 < b i then S else S.symm
    have hSi_mp : MeasurePreserving Si ν ν := by
      dsimp only [Si]
      split_ifs
      · exact hS
      · exact hS.symm S
    have hhk_eq : hostKraFactor ν Si k = hostKraFactor ν S k := by
      dsimp only [Si]
      split_ifs
      · rfl
      · exact hostKraFactor_symm_eq ν S k
    let gre : Y → ℝ := fun y => 2 * (h' i y).re
    let gim : Y → ℝ := fun y => 2 * (h' i y).im
    have hgre_meas : AEStronglyMeasurable[hostKraFactor ν Si k] gre ν := by
      rw [hhk_eq]
      exact (stronglyMeasurable_const.mul
        (Complex.continuous_re.comp_stronglyMeasurable (hh'_sm i))).aestronglyMeasurable
    have hgim_meas : AEStronglyMeasurable[hostKraFactor ν Si k] gim ν := by
      rw [hhk_eq]
      exact (stronglyMeasurable_const.mul
        (Complex.continuous_im.comp_stronglyMeasurable (hh'_sm i))).aestronglyMeasurable
    have hgre_bdd : ∀ y, |gre y| ≤ 1 := fun y => by
      dsimp only [gre]
      rw [abs_mul, abs_of_pos zero_lt_two]
      have := (Complex.abs_re_le_norm _).trans (hh'_bdd i y)
      linarith
    have hgim_bdd : ∀ y, |gim y| ≤ 1 := fun y => by
      dsimp only [gim]
      rw [abs_mul, abs_of_pos zero_lt_two]
      have := (Complex.abs_im_le_norm _).trans (hh'_bdd i y)
      linarith
    obtain ⟨ψre, hψre_m, hψre_b, hψre_int, hψre_nil⟩ :=
      hPub.cfh11_nil_approx Y ν Si hSi_mp k gre hgre_meas hgre_bdd ((1 / 2 : ℝ) ^ r) (by positivity)
    obtain ⟨ψim, hψim_m, hψim_b, hψim_int, hψim_nil⟩ :=
      hPub.cfh11_nil_approx Y ν Si hSi_mp k gim hgim_meas hgim_bdd ((1 / 2 : ℝ) ^ r) (by positivity)
    let φ : Y → ℂ := fun y =>
      (((1 / 2 : ℝ) * ψre y : ℝ) : ℂ) + Complex.I * (((1 / 2 : ℝ) * ψim y : ℝ) : ℂ)
    have hφ_m : Measurable φ :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hψre_m)).add
        (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hψim_m)))
    have hφ_b : ∀ y, ‖φ y‖ ≤ 1 := fun y => by
      calc ‖(((1 / 2 : ℝ) * ψre y : ℝ) : ℂ) + Complex.I * (((1 / 2 : ℝ) * ψim y : ℝ) : ℂ)‖
        _ ≤ ‖(((1 / 2 : ℝ) * ψre y : ℝ) : ℂ)‖ +
              ‖Complex.I * (((1 / 2 : ℝ) * ψim y : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * |ψre y| + (1 / 2 : ℝ) * |ψim y| := by
            rw [norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hψre_b y) (by norm_num))
              (mul_le_mul_of_nonneg_left (hψim_b y) (by norm_num))
        _ = 1 := by norm_num
    have hφ_err : ∫ y, ‖h' i y - φ y‖ ∂ν ≤ (1 / 2 : ℝ) ^ r := by
      have hpt : ∀ y, ‖h' i y - φ y‖ ≤
          (1 / 2 : ℝ) * |gre y - ψre y| + (1 / 2 : ℝ) * |gim y - ψim y| := fun y => by
        have hdecomp : h' i y - φ y =
            ((((h' i y).re - (1 / 2 : ℝ) * ψre y : ℝ) : ℂ) +
              Complex.I * (((h' i y).im - (1 / 2 : ℝ) * ψim y : ℝ) : ℂ)) := by
          have hri : (((h' i y).re : ℂ) + Complex.I * ((h' i y).im : ℂ)) = h' i y := by
            rw [mul_comm Complex.I, Complex.re_add_im]
          dsimp only [φ]
          nth_rw 1 [← hri]
          push_cast
          ring
        rw [hdecomp]
        calc ‖((((h' i y).re - (1 / 2 : ℝ) * ψre y : ℝ) : ℂ) +
                Complex.I * (((h' i y).im - (1 / 2 : ℝ) * ψim y : ℝ) : ℂ))‖
          _ ≤ ‖(((h' i y).re - (1 / 2 : ℝ) * ψre y : ℝ) : ℂ)‖ +
                ‖Complex.I * (((h' i y).im - (1 / 2 : ℝ) * ψim y : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |(h' i y).re - (1 / 2 : ℝ) * ψre y| + |(h' i y).im - (1 / 2 : ℝ) * ψim y| := by
              rw [norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = (1 / 2 : ℝ) * |gre y - ψre y| + (1 / 2 : ℝ) * |gim y - ψim y| := by
              have h1 : (h' i y).re - (1 / 2 : ℝ) * ψre y = (1 / 2 : ℝ) * (gre y - ψre y) := by
                dsimp only [gre]; ring
              have h2 : (h' i y).im - (1 / 2 : ℝ) * ψim y = (1 / 2 : ℝ) * (gim y - ψim y) := by
                dsimp only [gim]; ring
              rw [h1, h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hint_lhs : Integrable (fun y => ‖h' i y - φ y‖) ν :=
        (memLp_top_of_bound
          ((((hh'_sm i).mono (hostKraFactor_le ν S k)).measurable.sub hφ_m).norm).aestronglyMeasurable
          2 (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            calc ‖h' i y - φ y‖ ≤ ‖h' i y‖ + ‖φ y‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add ((hh'_bdd i y).trans (by norm_num)) (hφ_b y)
              _ = 2 := by norm_num)).integrable (by simp)
      have hint_re : Integrable (fun y => |gre y - ψre y|) ν := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (memLp_top_of_bound
            (((hgre_meas.mono (hostKraFactor_le ν Si k)).sub hψre_m.aestronglyMeasurable).norm)
            2 (Eventually.of_forall fun y => by
              simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply]
              calc |gre y - ψre y| ≤ |gre y| + |ψre y| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (hgre_bdd y) (hψre_b y)
                _ = 2 := by norm_num)).integrable (by simp)
      have hint_im : Integrable (fun y => |gim y - ψim y|) ν := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (memLp_top_of_bound
            (((hgim_meas.mono (hostKraFactor_le ν Si k)).sub hψim_m.aestronglyMeasurable).norm)
            2 (Eventually.of_forall fun y => by
              simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply]
              calc |gim y - ψim y| ≤ |gim y| + |ψim y| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (hgim_bdd y) (hψim_b y)
                _ = 2 := by norm_num)).integrable (by simp)
      calc ∫ y, ‖h' i y - φ y‖ ∂ν
        _ ≤ ∫ y, ((1 / 2 : ℝ) * |gre y - ψre y| + (1 / 2 : ℝ) * |gim y - ψim y|) ∂ν :=
            integral_mono hint_lhs ((hint_re.const_mul _).add (hint_im.const_mul _)) hpt
        _ = (1 / 2 : ℝ) * (∫ y, |gre y - ψre y| ∂ν) +
              (1 / 2 : ℝ) * (∫ y, |gim y - ψim y| ∂ν) := by
            rw [integral_add (hint_re.const_mul _) (hint_im.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
            linarith [hψre_int, hψim_int]
        _ = (1 / 2 : ℝ) ^ r := by ring
    refine ⟨φ, hφ_m, hφ_b, hφ_err, ?_⟩
    filter_upwards [hψre_nil, hψim_nil] with y ⟨vre, hvre_nil, hvre_eq⟩ ⟨vim, hvim_nil, hvim_eq⟩
    let ci : ℕ := (b i).natAbs
    have hci_pos : 1 ≤ ci := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hb0 i))
    let u : ℤ → ℂ := fun n =>
      (1 / 2 : ℂ) * vre ((ci : ℤ) * n) + ((1 / 2 : ℂ) * Complex.I) * vim ((ci : ℤ) * n)
    have hu_nil : IsNilsequence u :=
      isNilsequence_add
        (isNilsequence_const_mul (1 / 2 : ℂ) ⟨k, isNilsequenceOfStep_comp_mul hvre_nil (ci : ℤ)⟩)
        (isNilsequence_const_mul ((1 / 2 : ℂ) * Complex.I)
          ⟨k, isNilsequenceOfStep_comp_mul hvim_nil (ci : ℤ)⟩)
    refine ⟨u, hu_nil, fun n hn => ?_⟩
    have hcn_pos : 1 ≤ ci * n := Nat.mul_pos hci_pos hn
    have horb_eq : intIter S (b i * (n : ℤ)) y = intIter Si ((ci * n : ℕ) : ℤ) y := by
      dsimp only [Si, ci]
      split_ifs with hbi
      · congr 1
        have habs : ((b i).natAbs : ℤ) = b i := Int.natAbs_of_nonneg hbi.le
        rw [Nat.cast_mul, habs]
      · rw [intIter_symm_eq]
        congr 1
        have hneg : b i < 0 := lt_of_le_of_ne (not_lt.mp hbi) (hb0 i)
        have habs : ((b i).natAbs : ℤ) = -b i := by
          rw [Int.natCast_natAbs, abs_of_neg hneg]
        rw [Nat.cast_mul, habs]
        ring
    rw [horb_eq]
    dsimp only [φ, u]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hvre_eq (ci * n) hcn_pos, hvim_eq (ci * n) hcn_pos,
      Nat.cast_mul]
    push_cast
    ring
  choose g_app hga_m hga_b hga_err hga_nil using hex_approx
  refine ae_tendsto_of_L1_approx_one_bounded S hS b (fun n => G' (O.point n))
    (fun n => hG'_bdd (O.point n)) h'
    (fun i => ⟨((hh'_sm i).mono (hostKraFactor_le ν S k)).measurable,
      fun y => (hh'_bdd i y).trans (by norm_num)⟩)
    g_app (fun r i => ⟨hga_m r i, hga_b r i⟩) hga_err fun r => ?_
  filter_upwards [ae_all_iff.mpr fun i => hga_nil r i] with y hy
  choose u_i hu_i_nil hu_i_eq using hy
  let u : ℤ → ℂ := fun n => ∏ i : Fin K, u_i i n
  have hu_nil : IsNilsequence u := isNilsequence_finset_prod univ u_i fun i _ => hu_i_nil i
  obtain ⟨L, hL⟩ := hA G' u hu_nil
  refine ⟨L, cesaro_tendsto_of_eq_from_one (fun n hn => ?_) hL⟩
  dsimp only [u]
  simp_rw [hu_i_eq _ n hn]
  ring

/-! ### Private helper lemmas for Proposition 4.3: compact extensions & tensor van der Corput -/

private theorem comap_intIter_eq {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y)
    (F : SubSigma Y) (hInv : IsInvFactor S F) :
    ∀ k : ℤ, MeasurableSpace.comap (intIter S k) F.ms = F.ms := by
  have hInv' : MeasurableSpace.comap S F.ms = F.ms := hInv
  have hInv_symm : MeasurableSpace.comap S.symm F.ms = F.ms := by
    calc MeasurableSpace.comap S.symm F.ms
      _ = (MeasurableSpace.comap S F.ms).comap S.symm := by rw [hInv']
      _ = MeasurableSpace.comap (S ∘ S.symm) F.ms := MeasurableSpace.comap_comp
      _ = F.ms := by rw [S.self_comp_symm, MeasurableSpace.comap_id]
  have hpos : ∀ n : ℕ, MeasurableSpace.comap (intIter S (n : ℤ)) F.ms = F.ms := by
    intro n
    induction n with
    | zero =>
      have h0 : intIter S 0 = id := funext (intIter_zero S)
      rw [Nat.cast_zero, h0, MeasurableSpace.comap_id]
    | succ n ih =>
      have hsucc : intIter S ((n + 1 : ℕ) : ℤ) = intIter S (n : ℤ) ∘ S := by
        funext y
        have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        rw [this, intIter_add, intIter_one]; rfl
      rw [hsucc, ← MeasurableSpace.comap_comp, ih, hInv']
  have hneg : ∀ n : ℕ, MeasurableSpace.comap (intIter S (-(n : ℤ))) F.ms = F.ms := by
    intro n
    induction n with
    | zero =>
      have h0 : intIter S 0 = id := funext (intIter_zero S)
      rw [Nat.cast_zero, neg_zero, h0, MeasurableSpace.comap_id]
    | succ n ih =>
      have hsucc : intIter S (-((n + 1 : ℕ) : ℤ)) = intIter S (-(n : ℤ)) ∘ S.symm := by
        funext y
        have h1 : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) + (-1) := by omega
        have h2 : intIter S (-1) y = S.symm y := by
          rw [← intIter_symm_eq S 1 y, intIter_one]
        rw [h1, intIter_add, h2]; rfl
      rw [hsucc, ← MeasurableSpace.comap_comp, ih, hInv_symm]
  intro k
  cases k with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n + 1)

private theorem measurable_intIter_sub {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y)
    (F : SubSigma Y) (hInv : IsInvFactor S F) (k : ℤ) :
    @Measurable Y Y F.ms F.ms (intIter S k) := by
  intro s hs
  change MeasurableSet[F.ms] ((intIter S k) ⁻¹' s)
  rw [← comap_intIter_eq S F hInv k]
  exact ⟨s, hs, rfl⟩

private theorem condExp_comp_invFactor
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (F : SubSigma Y) (hInv : IsInvFactor S F)
    (k : ℤ) (f : Y → ℂ) :
    ν[fun y => f (intIter S k y) | F.ms] =ᵐ[ν] fun y => (ν[f | F.ms]) (intIter S k y) := by
  let T : Y ≃ᵐ Y := intIterEquiv S k
  have hT_eq : (T : Y → Y) = intIter S k := funext (intIterEquiv_apply S k)
  have hT_mp : MeasurePreserving T ν ν := measurePreserving_intIterEquiv S hS k
  by_cases hf : Integrable f ν
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq
      (g := fun y => (ν[f | F.ms]) (intIter S k y)) F.le
      (by simpa only [Function.comp_def, ← hT_eq] using hT_mp.integrable_comp_of_integrable hf)
      (fun _ _ _ => (by
        have hi : Integrable (fun y => (ν[f | F.ms]) (T y)) ν :=
          hT_mp.integrable_comp_of_integrable integrable_condExp
        simpa only [hT_eq] using hi.integrableOn))
      (fun s hs _ => ?_)
      (stronglyMeasurable_condExp.comp_measurable
        (measurable_intIter_sub S F hInv k)).aestronglyMeasurable
    have hcomap : MeasurableSpace.comap T F.ms = F.ms := by
      rw [hT_eq]; exact comap_intIter_eq S F hInv k
    obtain ⟨s', hs', rfl⟩ : ∃ s', MeasurableSet[F.ms] s' ∧ T ⁻¹' s' = s := by
      rwa [← hcomap] at hs
    simp_rw [← hT_eq]
    rw [hT_mp.setIntegral_preimage_emb T.measurableEmbedding (ν[f | F.ms]) s',
      setIntegral_condExp F.le hf hs',
      ← hT_mp.setIntegral_preimage_emb T.measurableEmbedding f s']
  · have hnot : ¬ Integrable (fun y => f (intIter S k y)) ν := by
      simpa only [Function.comp_def, ← hT_eq] using
        mt (hT_mp.integrable_comp_emb T.measurableEmbedding).mp hf
    filter_upwards with y
    rw [condExp_of_not_integrable hnot, condExp_of_not_integrable hf, Pi.zero_apply, Pi.zero_apply]

private theorem uniformityPower_congr_ae
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    ∀ (l : ℕ) {f₁ f₂ : Y → ℂ}, f₁ =ᵐ[ν] f₂ →
      uniformityPower ν (intIter S) l f₁ = uniformityPower ν (intIter S) l f₂ := by
  intro l
  induction l with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    cases m with
    | zero =>
      intro _ _ hfg
      dsimp only [uniformityPower]
      rw [eLpNorm_congr_ae (condExp_congr_ae hfg)]
    | succ l =>
      intro f₁ f₂ hfg
      dsimp only [uniformityPower]
      congr 1; ext H; congr 1
      refine sum_congr rfl fun h _ => ih ?_
      filter_upwards [(measurePreserving_intIter S hS h).quasiMeasurePreserving.ae hfg, hfg]
        with x hx1 hx2
      rw [hx1, hx2]

private theorem uniformityPower_comp_intIter
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    ∀ (l : ℕ) (k : ℤ) (f : Y → ℂ),
      uniformityPower ν (intIter S) l (fun y => f (intIter S k y)) =
        uniformityPower ν (intIter S) l f
  | 0, _, _ => rfl
  | 1, k, f => by
    dsimp only [uniformityPower]
    let F₁ : SubSigma Y := ⟨MeasurableSpace.invariants (intIter S 1), invariants_le_ambient _⟩
    have hF₁_inv : IsInvFactor S F₁ := by
      unfold IsInvFactor
      have hS1 : intIter S 1 = (S : Y → Y) := funext (intIter_one S)
      ext s
      constructor
      · rintro ⟨t, ⟨ht_m, ht_inv⟩, rfl⟩
        rw [hS1] at ht_inv
        rw [ht_inv]
        exact ⟨ht_m, by rwa [hS1]⟩
      · rintro ⟨hs_m, hs_inv⟩
        refine ⟨s, ⟨hs_m, hs_inv⟩, ?_⟩
        rwa [← hS1]
    have hce := condExp_comp_invFactor S hS F₁ hF₁_inv k f
    have hcomp : (fun y => (ν[f | F₁.ms]) (intIter S k y)) =
        (ν[f | F₁.ms]) ∘ intIter S k := rfl
    rw [eLpNorm_congr_ae hce, hcomp,
      eLpNorm_comp_measurePreserving integrable_condExp.1 (measurePreserving_intIter S hS k)]
  | l + 2, k, f => by
    dsimp only [uniformityPower]
    congr 1; ext H; congr 1
    refine sum_congr rfl fun h _ => ?_
    have hcomm : (fun x => f (intIter S k (intIter S h x)) * conj (f (intIter S k x))) =
        (fun y => (fun x => f (intIter S h x) * conj (f x)) (intIter S k y)) := by
      funext x
      simp only [← intIter_add, add_comm k h]
    rw [hcomm]
    exact uniformityPower_comp_intIter S hS (l + 1) k (fun x => f (intIter S h x) * conj (f x))

private theorem uniformityPower_nonneg_le_one
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν) :
    ∀ (l : ℕ), 1 ≤ l → ∀ {f : Y → ℂ}, MemLp f ⊤ ν → (∀ᵐ y ∂ν, ‖f y‖ ≤ 1) →
      0 ≤ uniformityPower ν (intIter S) l f ∧ uniformityPower ν (intIter S) l f ≤ 1 := by
  intro l
  induction l with
  | zero => intro hl; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ f _ hf_bdd
      dsimp only [uniformityPower]
      refine ⟨sq_nonneg _, ?_⟩
      have hce_bdd : ∀ᵐ y ∂ν, ‖(ν[f | MeasurableSpace.invariants (intIter S 1)]) y‖ ≤ 1 :=
        ae_bdd_norm_condExp_of_ae_bdd_norm hf_bdd
      have hel : eLpNorm (ν[f | MeasurableSpace.invariants (intIter S 1)]) 2 ν ≤ 1 := by
        calc eLpNorm (ν[f | MeasurableSpace.invariants (intIter S 1)]) 2 ν
          _ ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
              eLpNorm_le_of_ae_bound integrable_condExp.1 hce_bdd
          _ = 1 := by simp [measure_univ]
      have htr : (eLpNorm (ν[f | MeasurableSpace.invariants (intIter S 1)]) 2 ν).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hel
      exact (sq_le_one_iff₀ ENNReal.toReal_nonneg).mpr htr
    | succ l =>
      intro _ f hf_mem hf_bdd
      dsimp only [uniformityPower]
      have hterm : ∀ h : ℤ,
          0 ≤ uniformityPower ν (intIter S) (l + 1) (fun x => f (intIter S h x) * conj (f x)) ∧
            uniformityPower ν (intIter S) (l + 1) (fun x => f (intIter S h x) * conj (f x)) ≤ 1 := by
        intro h
        have hshift_mem : MemLp (fun x => f (intIter S h x)) ⊤ ν :=
          hf_mem.comp_measurePreserving (measurePreserving_intIter S hS h)
        have hconj_mem : MemLp (fun x => conj (f x)) ⊤ ν := by
          refine memLp_top_of_bound
            (Complex.continuous_conj.comp_aestronglyMeasurable hf_mem.aestronglyMeasurable) 1 ?_
          filter_upwards [hf_bdd] with x hx
          rwa [RCLike.norm_conj]
        have hprod_mem : MemLp (fun x => f (intIter S h x) * conj (f x)) ⊤ ν := by
          refine memLp_top_of_bound
            (hshift_mem.aestronglyMeasurable.mul hconj_mem.aestronglyMeasurable) 1 ?_
          filter_upwards [(measurePreserving_intIter S hS h).quasiMeasurePreserving.ae hf_bdd, hf_bdd]
            with x hx1 hx2
          rw [norm_mul, RCLike.norm_conj]
          calc ‖f (intIter S h x)‖ * ‖f x‖ ≤ 1 * 1 := mul_le_mul hx1 hx2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        refine ih (by omega) hprod_mem ?_
        filter_upwards [(measurePreserving_intIter S hS h).quasiMeasurePreserving.ae hf_bdd, hf_bdd]
          with x hx1 hx2
        rw [norm_mul, RCLike.norm_conj]
        calc ‖f (intIter S h x)‖ * ‖f x‖ ≤ 1 * 1 := mul_le_mul hx1 hx2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      let avg : ℕ → ℝ := fun H =>
        (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          uniformityPower ν (intIter S) (l + 1) (fun x => f (intIter S h x) * conj (f x))) /
          (2 * (H : ℝ) + 1)
      have havg0 : ∀ H, 0 ≤ avg H := fun H =>
        div_nonneg (sum_nonneg fun h _ => (hterm h).1) (by positivity)
      have havg1 : ∀ H, avg H ≤ 1 := fun H => by
        dsimp only [avg]
        rw [div_le_one (by positivity)]
        have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
          rw [Int.card_Icc]; omega
        calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                uniformityPower ν (intIter S) (l + 1) (fun x => f (intIter S h x) * conj (f x))
          _ ≤ ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (1 : ℝ) :=
              sum_le_sum fun h _ => (hterm h).2
          _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) := by simp
          _ = 2 * (H : ℝ) + 1 := by
              rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      refine ⟨le_limsup_of_le (isBoundedUnder_of ⟨1, havg1⟩) fun b hb => ?_,
        limsup_le_of_le (isCoboundedUnder_le_of_le atTop havg0) (Eventually.of_forall havg1)⟩
      obtain ⟨H, hH⟩ := hb.exists
      exact (havg0 H).trans hH

private theorem finiteRankModule_intIter
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {S : Y ≃ᵐ Y}
    {A B : SubSigma Y} {M : Set (Y → ℂ)}
    (hM : IsFiniteRankModule ν S A B M) {f : Y → ℂ} (hf : f ∈ M) :
    ∀ k : ℤ, (fun y => f (intIter S k y)) ∈ M := by
  have hshift := hM.2.2.2.2.1
  have hpos : ∀ n : ℕ, (fun y => f (intIter S (n : ℤ) y)) ∈ M := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, intIter_zero] using hf
    | succ n ih =>
      have heq : (fun y => f (intIter S ((n + 1 : ℕ) : ℤ) y)) =
          (fun y => f (intIter S (n : ℤ) y)) ∘ S := by
        funext y
        have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        rw [this, intIter_add, intIter_one]; rfl
      rw [heq]
      exact (hshift _ ih).1
  have hneg : ∀ n : ℕ, (fun y => f (intIter S (-(n : ℤ)) y)) ∈ M := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, neg_zero, intIter_zero] using hf
    | succ n ih =>
      have heq : (fun y => f (intIter S (-((n + 1 : ℕ) : ℤ)) y)) =
          (fun y => f (intIter S (-(n : ℤ)) y)) ∘ S.symm := by
        funext y
        have h1 : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) + (-1) := by omega
        have h2 : intIter S (-1) y = S.symm y := by
          rw [← intIter_symm_eq S 1 y, intIter_one]
        rw [h1, intIter_add, h2]; rfl
      rw [heq]
      exact (hshift _ ih).2
  intro k
  cases k with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n + 1)

private theorem rpow_le_add_div {x α δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hα : 0 < α) (hδ : 0 < δ) :
    x ^ α ≤ δ ^ α + (1 / δ) * x := by
  by_cases hle : x ≤ δ
  · have h1 : x ^ α ≤ δ ^ α := Real.rpow_le_rpow hx0 hle hα.le
    have h2 : 0 ≤ (1 / δ) * x := by positivity
    linarith
  · push_neg at hle
    have h1 : x ^ α ≤ 1 := by
      calc x ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hx0 hx1 hα.le
        _ = 1 := Real.one_rpow α
    have h2 : 1 ≤ (1 / δ) * x := by
      calc (1 : ℝ) = (1 / δ) * δ := (one_div_mul_cancel hδ.ne').symm
        _ ≤ (1 / δ) * x := mul_le_mul_of_nonneg_left hle.le (by positivity)
    have h3 : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.le α
    linarith

private theorem orbitSpace_homeo_iterate_point (O : OrbitSpace) (n k : ℕ) :
    (O.homeo : O.Space → O.Space)^[k] (O.point n) = O.point ((n + k : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    change (O.U i).toEquiv (((O.U i).toEquiv ^ ((n + k : ℕ) : ℤ)) (O.z₀ i)) =
      ((O.U i).toEquiv ^ ((n + (k + 1) : ℕ) : ℤ)) (O.z₀ i)
    have hpow : ((n + (k + 1) : ℕ) : ℤ) = 1 + ((n + k : ℕ) : ℤ) := by omega
    rw [hpow, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private theorem condExp_mul_pullout_left
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : SubSigma Y)
    {f g : Y → ℂ} (hf : AEStronglyMeasurable[F.ms] f ν)
    (hfg : Integrable (fun y => f y * g y) ν) (hg : Integrable g ν) :
    ν[fun y => f y * g y | F.ms] =ᵐ[ν] fun y => f y * (ν[g | F.ms]) y :=
  condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfg hg

private theorem condExp_fun_sum
    {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : SubSigma Y)
    (s : Finset ι) {f : ι → Y → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[fun y => ∑ i ∈ s, f i y | F.ms] =ᵐ[ν] fun y => ∑ i ∈ s, (ν[f i | F.ms]) y := by
  have heq : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    funext y; rw [Finset.sum_apply]
  rw [heq]
  filter_upwards [condExp_finsetSum hf F.ms] with y hy
  rw [hy, Finset.sum_apply]

private theorem inner_smul_sum_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) (c : ℂ) (N : ℕ) (u : ℕ → E) :
    ⟪x, c • ∑ n ∈ range N, u n⟫_ℂ = c * ∑ n ∈ range N, ⟪x, u n⟫_ℂ := by
  rw [inner_smul_right, inner_sum]

private theorem prop_4_3_finite_rank
    (hPub : PublishedInputs)
    (O : OrbitSpace)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (A B : SubSigma Y) (hComp : IsCompactExtension ν S A B) (hZ : hostKraInfFactor ν S ≤ A.ms)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (hIH : ∀ (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[A.ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L))
    (F : C(O.Space, ℂ))
    (M : Fin K → Set (Y → ℂ)) (hM : ∀ i, IsFiniteRankModule ν S A B (M i))
    (g : Fin K → Y → ℂ) (hgM : ∀ i, g i ∈ M i) (hg_mem : ∀ i, MemLp (g i) ⊤ ν)
    (j : Fin K) (hj : ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) :
    ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
  have hS_mp : MeasurePreserving S ν ν := hS.toMeasurePreserving
  let bcfF := BoundedContinuousFunction.mkOfCompact F
  let CF : ℝ := ‖bcfF‖ + 1
  have hCF : 0 < CF := by positivity
  let F' : C(O.Space, ℂ) := ⟨fun w => ((CF : ℂ)⁻¹) * F w, continuous_const.mul F.continuous⟩
  have hF'_bdd : ∀ w, ‖F' w‖ ≤ 1 := fun w => by
    change ‖((CF : ℂ)⁻¹) * F w‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hCF.le]
    have hw : ‖F w‖ ≤ ‖bcfF‖ := bcfF.norm_coe_le_norm w
    rw [inv_mul_le_iff₀ hCF]
    linarith
  let C : Fin K → ℝ := fun i => lpNorm (g i) ⊤ ν + 1
  have hC : ∀ i, 0 < C i := fun i => by have := lpNorm_nonneg (f := g i) (p := ⊤) (μ := ν); positivity
  let g' : Fin K → Y → ℂ := fun i y => ((C i : ℂ)⁻¹) * g i y
  have hg'M : ∀ i, g' i ∈ M i := fun i =>
    (hM i).2.2.2.2.2.2.1 (fun _ => ((C i : ℂ)⁻¹)) (g i)
      (measurable_const : Measurable[A.ms] fun _ : Y => ((C i : ℂ)⁻¹))
      (memLp_top_of_bound aestronglyMeasurable_const ‖((C i : ℂ)⁻¹)‖
        (Eventually.of_forall fun _ => le_rfl))
      (hgM i)
  have hg'_mem : ∀ i, MemLp (g' i) ⊤ ν := fun i => by
    refine memLp_top_of_bound ((hg_mem i).aestronglyMeasurable.const_mul _) 1 ?_
    filter_upwards [ae_le_lpNorm_exponent_top (hg_mem i)] with y hy
    change ‖((C i : ℂ)⁻¹) * g i y‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hC i).le,
      inv_mul_le_iff₀ (hC i)]
    dsimp only [C]; linarith
  have hg'_bdd : ∀ i, ∀ᵐ y ∂ν, ‖g' i y‖ ≤ 1 := fun i => by
    filter_upwards [ae_le_lpNorm_exponent_top (hg_mem i)] with y hy
    change ‖((C i : ℂ)⁻¹) * g i y‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hC i).le,
      inv_mul_le_iff₀ (hC i)]
    dsimp only [C]; linarith
  have hg'j_orth : ν[g' j | hostKraInfFactor ν S] =ᵐ[ν] 0 := by
    have hsm : g' j = ((C j : ℂ)⁻¹) • g j := rfl
    rw [hsm]
    filter_upwards [condExp_smul ((C j : ℂ)⁻¹) (g j) (hostKraInfFactor ν S), hj] with y hy1 hy2
    rw [hy1, Pi.smul_apply, hy2, Pi.zero_apply, smul_zero]
  suffices hmain : ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))) atTop (𝓝 0) by
    filter_upwards [hmain] with y hy
    let α : ℂ := (CF : ℂ) * ∏ i : Fin K, (C i : ℂ)
    have hα0 : α * 0 = 0 := mul_zero α
    rw [← hα0]
    refine (hy.const_mul α).congr fun N => ?_
    have hCF0 : (CF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCF.ne'
    have hCi0 : ∀ i, (C i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hC i).ne'
    have hterm : ∀ n : ℕ,
        α * (F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y)) =
          F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y) := by
      intro n
      have hF_pt : (CF : ℂ) * F' (O.point n) = F (O.point n) := by
        change (CF : ℂ) * (((CF : ℂ)⁻¹) * F (O.point n)) = F (O.point n)
        rw [← mul_assoc, mul_inv_cancel₀ hCF0, one_mul]
      have hg_pt : ∀ i, (C i : ℂ) * g' i (intIter S (b i * n) y) = g i (intIter S (b i * n) y) := by
        intro i
        dsimp only [g']
        rw [← mul_assoc, mul_inv_cancel₀ (hCi0 i), one_mul]
      calc α * (F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))
        _ = ((CF : ℂ) * F' (O.point n)) *
              ((∏ i : Fin K, (C i : ℂ)) * ∏ i : Fin K, g' i (intIter S (b i * n) y)) := by
            dsimp only [α]; ring
        _ = F (O.point n) * ∏ i : Fin K, ((C i : ℂ) * g' i (intIter S (b i * n) y)) := by
            rw [hF_pt, ← prod_mul_distrib]
        _ = F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y) := by
            simp_rw [hg_pt]
    simp only [cesaro, ← hterm, ← mul_sum]
    ring
  choose d e he_meas he_orth he_sum _he_shift he_span using
    fun i => lem_A_3_part1 ν S hS A B (M i) (hM i)
  by_cases hzero_rank : ∃ i₀ : Fin K, d i₀ = 0
  · rcases hzero_rank with ⟨i₀, hi₀⟩
    have hg0 : g' i₀ =ᵐ[ν] 0 := by
      filter_upwards [he_span i₀ (g' i₀) (hg'M i₀)] with y hy
      rw [hy]
      haveI : IsEmpty (Fin (d i₀)) := ⟨fun r => by have := r.isLt; omega⟩
      simp
    have horb0 : ∀ᵐ y ∂ν, ∀ n : ℕ, g' i₀ (intIter S (b i₀ * n) y) = 0 := by
      rw [ae_all_iff]; intro n
      exact (measurePreserving_intIter S hS_mp (b i₀ * n)).quasiMeasurePreserving.ae hg0
    filter_upwards [horb0] with y hy
    refine tendsto_const_nhds.congr fun N => ?_
    have hsum0 : ∑ n ∈ range N,
        F' (O.point n) * (∏ i : Fin K, g' i (intIter S (b i * n) y)) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      rw [prod_eq_zero (mem_univ i₀) (hy n), mul_zero]
    simp [cesaro, hsum0]
  push_neg at hzero_rank
  let v : ∀ i : Fin K, ℕ → Y → Fin (d i) → ℂ := fun i n y r =>
    (ν[fun y' => g' i (intIter S (b i * n) y') * conj (e i r y') | A.ms]) y
  let φ_raw : Fin K → ℤ → Y → ℂ := fun i ℓ =>
    ν[fun y' => g' i (intIter S (b i * ℓ) y') * conj (g' i y') | A.ms]
  let φ : Fin K → ℤ → Y → ℂ := fun i ℓ =>
    Set.indicator {y | ‖φ_raw i ℓ y‖ ≤ 1} (φ_raw i ℓ)
  have hφ_sm : ∀ i ℓ, StronglyMeasurable[A.ms] (φ i ℓ) := fun i ℓ =>
    stronglyMeasurable_condExp.indicator
      (stronglyMeasurable_condExp.norm.measurable measurableSet_Iic)
  have hφ_bdd : ∀ i ℓ y, ‖φ i ℓ y‖ ≤ 1 := fun i ℓ y => by
    by_cases hy : y ∈ {z | ‖φ_raw i ℓ z‖ ≤ 1}
    · dsimp only [φ]; rw [Set.indicator_of_mem hy]; exact hy
    · simp [φ, hy]
  have hφ_ae : ∀ i ℓ, φ i ℓ =ᵐ[ν] φ_raw i ℓ := fun i ℓ => by
    have hraw_bdd : ∀ᵐ y ∂ν, ‖φ_raw i ℓ y‖ ≤ 1 := by
      refine ae_bdd_norm_condExp_of_ae_bdd_norm ?_
      filter_upwards [(measurePreserving_intIter S hS_mp (b i * ℓ)).quasiMeasurePreserving.ae
        (hg'_bdd i), hg'_bdd i] with y hy1 hy2
      rw [norm_mul, RCLike.norm_conj]
      calc ‖g' i (intIter S (b i * ℓ) y)‖ * ‖g' i y‖ ≤ 1 * 1 :=
            mul_le_mul hy1 hy2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    filter_upwards [hraw_bdd] with y hy
    have hmem_s : y ∈ {z | ‖φ_raw i ℓ z‖ ≤ 1} := hy
    simp [φ, hmem_s]
  have hexpand : ∀ (i : Fin K) (n : ℕ), ∀ᵐ y ∂ν,
      g' i (intIter S (b i * n) y) = ∑ r : Fin (d i), v i n y r * e i r y := fun i n =>
    he_span i _ (finiteRankModule_intIter (hM i) (hg'M i) (b i * n))
  have hdescent : ∀ (i : Fin K) (n₁ n₂ : ℕ), ∀ᵐ y ∂ν,
      ∑ r : Fin (d i), v i n₁ y r * conj (v i n₂ y r) =
        φ i ((n₁ : ℤ) - (n₂ : ℤ)) (intIter S (b i * n₂) y) := by
    intro i n₁ n₂
    let f₁ : Y → ℂ := fun y => g' i (intIter S (b i * n₁) y)
    let f₂ : Y → ℂ := fun y => g' i (intIter S (b i * n₂) y)
    have hf₁_mem : MemLp f₁ ⊤ ν :=
      (hg'_mem i).comp_measurePreserving (measurePreserving_intIter S hS_mp (b i * n₁))
    have hf₂_mem : MemLp f₂ ⊤ ν :=
      (hg'_mem i).comp_measurePreserving (measurePreserving_intIter S hS_mp (b i * n₂))
    have he_conj_mem : ∀ r, MemLp (fun y => conj (e i r y)) ⊤ ν := fun r => by
      refine memLp_top_of_bound
        (Complex.continuous_conj.comp_aestronglyMeasurable (he_meas i r).2.2.aestronglyMeasurable)
        (lpNorm (e i r) ⊤ ν) ?_
      filter_upwards [ae_le_lpNorm_exponent_top (he_meas i r).2.2] with y hy
      rwa [RCLike.norm_conj]
    have hv_mem : ∀ n r, MemLp (fun y => v i n y r) ⊤ ν := fun n r => by
      have hfn : MemLp (fun y => g' i (intIter S (b i * n) y)) ⊤ ν :=
        (hg'_mem i).comp_measurePreserving (measurePreserving_intIter S hS_mp (b i * n))
      have hprod : MemLp (fun y => g' i (intIter S (b i * n) y) * conj (e i r y)) ⊤ ν := by
        refine memLp_top_of_bound
          (hfn.aestronglyMeasurable.mul (he_conj_mem r).aestronglyMeasurable)
          (lpNorm (e i r) ⊤ ν) ?_
        filter_upwards [(measurePreserving_intIter S hS_mp (b i * n)).quasiMeasurePreserving.ae
          (hg'_bdd i), ae_le_lpNorm_exponent_top (he_meas i r).2.2] with y hy1 hy2
        rw [norm_mul, RCLike.norm_conj]
        calc ‖g' i (intIter S (b i * n) y)‖ * ‖e i r y‖ ≤ 1 * lpNorm (e i r) ⊤ ν :=
              mul_le_mul hy1 hy2 (norm_nonneg _) zero_le_one
          _ = lpNorm (e i r) ⊤ ν := one_mul _
      exact hprod.condExp (by simp)
    have hprod_expand : (fun y => f₁ y * conj (f₂ y)) =ᵐ[ν] fun y =>
        ∑ r : Fin (d i), ∑ s : Fin (d i),
          (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y)) := by
      filter_upwards [hexpand i n₁, hexpand i n₂] with y hy1 hy2
      dsimp only [f₁, f₂]
      rw [hy1, hy2, map_sum, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [map_mul]
      ring
    have hterm_int : ∀ r s : Fin (d i),
        Integrable (fun y => (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y))) ν := by
      intro r s
      have hc_mem : MemLp (fun y => v i n₁ y r * conj (v i n₂ y s)) ⊤ ν := by
        refine memLp_top_of_bound
          ((hv_mem n₁ r).aestronglyMeasurable.mul
            (Complex.continuous_conj.comp_aestronglyMeasurable (hv_mem n₂ s).aestronglyMeasurable))
          (lpNorm (fun y => v i n₁ y r) ⊤ ν * lpNorm (fun y => v i n₂ y s) ⊤ ν) ?_
        filter_upwards [ae_le_lpNorm_exponent_top (hv_mem n₁ r),
          ae_le_lpNorm_exponent_top (hv_mem n₂ s)] with y hy1 hy2
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul hy1 hy2 (norm_nonneg _) lpNorm_nonneg
      have he_mem : MemLp (fun y => e i r y * conj (e i s y)) ⊤ ν := by
        refine memLp_top_of_bound
          ((he_meas i r).2.2.aestronglyMeasurable.mul (he_conj_mem s).aestronglyMeasurable)
          (lpNorm (e i r) ⊤ ν * lpNorm (e i s) ⊤ ν) ?_
        filter_upwards [ae_le_lpNorm_exponent_top (he_meas i r).2.2,
          ae_le_lpNorm_exponent_top (he_meas i s).2.2] with y hy1 hy2
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul hy1 hy2 (norm_nonneg _) lpNorm_nonneg
      exact (hc_mem.integrable (by simp)).mul_of_top_left he_mem
    have hce_sum : ν[fun y => f₁ y * conj (f₂ y) | A.ms] =ᵐ[ν]
        fun y => ∑ r : Fin (d i), v i n₁ y r * conj (v i n₂ y r) := by
      have h1 := condExp_congr_ae (m := A.ms) hprod_expand
      have h2 := condExp_fun_sum A univ
        (f := fun r y => ∑ s : Fin (d i),
          (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y)))
        (fun r _ => integrable_finsetSum _ fun s _ => hterm_int r s)
      have h3 : ∀ r : Fin (d i),
          ν[fun y => ∑ s : Fin (d i),
            (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y)) | A.ms] =ᵐ[ν]
          fun y => v i n₁ y r * conj (v i n₂ y r) := by
        intro r
        have h3a := condExp_fun_sum A univ
          (f := fun s y => (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y)))
          (fun s _ => hterm_int r s)
        have h3b : ∀ s : Fin (d i),
            ν[fun y => (v i n₁ y r * conj (v i n₂ y s)) * (e i r y * conj (e i s y)) | A.ms] =ᵐ[ν]
            fun y => (v i n₁ y r * conj (v i n₂ y s)) * (if r = s then (1 : ℂ) else 0) := by
          intro s
          have hc_sm : StronglyMeasurable[A.ms] (fun y => v i n₁ y r * conj (v i n₂ y s)) :=
            stronglyMeasurable_condExp.mul
              (Complex.continuous_conj.comp_stronglyMeasurable stronglyMeasurable_condExp)
          have he_int : Integrable (fun y => e i r y * conj (e i s y)) ν :=
            ((he_meas i r).2.2.integrable (by simp)).mul_of_top_left (he_conj_mem s)
          have hp := condExp_mul_pullout_left A hc_sm.aestronglyMeasurable (hterm_int r s) he_int
          filter_upwards [hp, he_orth i r s] with y hy_p hy_o
          rw [hy_p, hy_o]
        filter_upwards [h3a, ae_all_iff.mpr h3b] with y hya hyb
        rw [hya]
        simp_rw [hyb]
        simp
      filter_upwards [h1, h2, ae_all_iff.mpr h3] with y hy1 hy2 hy3
      rw [hy1, hy2]
      exact sum_congr rfl fun r _ => hy3 r
    have hshift_id : (fun y => f₁ y * conj (f₂ y)) =
        fun y => (fun y' => g' i (intIter S (b i * ((n₁ : ℤ) - (n₂ : ℤ))) y') * conj (g' i y'))
          (intIter S (b i * n₂) y) := by
      funext y
      dsimp only [f₁, f₂]
      rw [← intIter_add]
      have harg : b i * ((n₁ : ℤ) - (n₂ : ℤ)) + b i * (n₂ : ℤ) = b i * (n₁ : ℤ) := by ring
      rw [harg]
    have hce_shift : ν[fun y => f₁ y * conj (f₂ y) | A.ms] =ᵐ[ν]
        fun y => φ i ((n₁ : ℤ) - (n₂ : ℤ)) (intIter S (b i * n₂) y) := by
      rw [hshift_id]
      have hc1 := condExp_comp_invFactor S hS_mp A hComp.1 (b i * n₂)
        (fun y' => g' i (intIter S (b i * ((n₁ : ℤ) - (n₂ : ℤ))) y') * conj (g' i y'))
      have hc2 := (measurePreserving_intIter S hS_mp (b i * n₂)).quasiMeasurePreserving.ae
        (hφ_ae i ((n₁ : ℤ) - (n₂ : ℤ)))
      filter_upwards [hc1, hc2] with y hy1 hy2
      dsimp only [φ_raw] at hy2
      rw [hy1, ← hy2]
    exact hce_sum.symm.trans hce_shift
  let Idx := ∀ i : Fin K, Fin (d i)
  let D : ℕ := ∏ i : Fin K, d i
  let V : Y → ℕ → EuclideanSpace ℂ Idx := fun y n =>
    WithLp.toLp 2 (fun α : Idx => F' (O.point n) * ∏ i : Fin K, v i n y (α i))
  let E_vec : Y → EuclideanSpace ℂ Idx := fun y =>
    WithLp.toLp 2 (fun α : Idx => ∏ i : Fin K, conj (e i (α i) y))
  let G_hk : ℕ → ℕ → C(O.Space, ℂ) := fun h k =>
    ⟨fun w => F' ((O.homeo : O.Space → O.Space)^[k] w) *
        conj (F' ((O.homeo : O.Space → O.Space)^[h] w)),
      (F'.continuous.comp (O.homeo.continuous.iterate k)).mul
        (Complex.continuous_conj.comp (F'.continuous.comp (O.homeo.continuous.iterate h)))⟩
  let A_seq : ℕ → ℕ → ℕ → Y → ℂ := fun h k N y =>
    cesaro N (fun n => G_hk h k (O.point n) *
      ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ)) (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y)))
  have hA_conv : ∀ h k : ℕ, ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => A_seq h k N y) atTop (𝓝 L) := by
    intro h k
    refine hIH (G_hk h k)
      (fun i z => φ i ((k : ℤ) - (h : ℤ)) (intIter S (b i * (h : ℤ)) z)) fun i => ?_
    have hsm : StronglyMeasurable[A.ms]
        (fun z => φ i ((k : ℤ) - (h : ℤ)) (intIter S (b i * (h : ℤ)) z)) :=
      (hφ_sm i ((k : ℤ) - (h : ℤ))).comp_measurable
        (measurable_intIter_sub S A hComp.1 (b i * (h : ℤ)))
    exact ⟨hsm.aestronglyMeasurable,
      memLp_top_of_bound (hsm.mono A.le).aestronglyMeasurable 1
        (Eventually.of_forall fun z => hφ_bdd i ((k : ℤ) - (h : ℤ)) _)⟩
  have hA_meas : ∀ h k N : ℕ, AEStronglyMeasurable (A_seq h k N) ν := by
    intro h k N
    dsimp only [A_seq, cesaro]
    refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun n _ => ?_)
    refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod _ fun i _ => ?_)
    exact ((((hφ_sm i ((k : ℤ) - (h : ℤ))).mono A.le).measurable.comp
      (measurable_intIter S (b i * (h : ℤ)))).comp
      (measurable_intIter S (b i * n))).aestronglyMeasurable
  choose L_fn hL_sm hL_tendsto using fun h k =>
    exists_stronglyMeasurable_limit_of_tendsto_ae (hA_meas h k) (hA_conv h k)
  have hA_bdd : ∀ h k N y, ‖A_seq h k N y‖ ≤ 1 := by
    intro h k N y
    by_cases hN : N = 0
    · subst hN; simp [A_seq, cesaro]
    · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      dsimp only [A_seq, cesaro]
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos, mul_one]
      calc ‖∑ n ∈ range N, G_hk h k (O.point n) *
              ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
                (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y))‖
        _ ≤ ∑ n ∈ range N, ‖G_hk h k (O.point n) *
              ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
                (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_prod]
            have hG1 : ‖G_hk h k (O.point n)‖ ≤ 1 := by
              dsimp only [G_hk]
              change ‖F' _ * conj (F' _)‖ ≤ 1
              rw [norm_mul, RCLike.norm_conj]
              calc ‖F' _‖ * ‖F' _‖ ≤ 1 * 1 :=
                    mul_le_mul (hF'_bdd _) (hF'_bdd _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have hP1 : ∏ i : Fin K, ‖φ i ((k : ℤ) - (h : ℤ))
                (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y))‖ ≤ 1 :=
              prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hφ_bdd _ _ _
            calc ‖G_hk h k (O.point n)‖ * ∏ i : Fin K, _ ≤ 1 * 1 :=
                  mul_le_mul hG1 hP1 (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (N : ℝ) := by simp
  have hL_bdd : ∀ h k, ∀ᵐ y ∂ν, ‖L_fn h k y‖ ≤ 1 := by
    intro h k
    filter_upwards [hL_tendsto h k] with y hy
    exact le_of_tendsto' hy.norm fun N => hA_bdd h k N y
  let B_H : ℕ → Y → ℝ := fun H y =>
    ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, ‖L_fn h k y‖
  have hB_int : ∀ H, Integrable (B_H H) ν := fun H => by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => ?_
    exact (memLp_top_of_bound ((hL_sm h k).norm.aestronglyMeasurable) 1
      (by filter_upwards [hL_bdd h k] with y hy; rwa [Real.norm_of_nonneg (norm_nonneg _)])).integrable
      (by simp)
  have hB_nn : ∀ H y, 0 ≤ B_H H y := fun H y =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  let W_seq : Y → ℕ → ℝ := fun y N => ‖((N : ℂ)⁻¹ • ∑ n ∈ range N, V y n)‖ ^ 2
  have hgood_ae : ∀ᵐ y ∂ν,
      (∀ i : Fin K, ∑ r : Fin (d i), ‖e i r y‖ ^ 2 = (d i : ℝ)) ∧
      (∀ (i : Fin K) (n : ℕ),
        g' i (intIter S (b i * n) y) = ∑ r : Fin (d i), v i n y r * e i r y) ∧
      (∀ (i : Fin K) (n₁ n₂ : ℕ),
        ∑ r : Fin (d i), v i n₁ y r * conj (v i n₂ y r) =
          φ i ((n₁ : ℤ) - (n₂ : ℤ)) (intIter S (b i * n₂) y)) ∧
      (∀ h k : ℕ, Tendsto (fun N => A_seq h k N y) atTop (𝓝 (L_fn h k y))) := by
    have h1 : ∀ᵐ y ∂ν, ∀ i : Fin K, ∑ r : Fin (d i), ‖e i r y‖ ^ 2 = (d i : ℝ) :=
      ae_all_iff.mpr he_sum
    have h2 : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ),
        g' i (intIter S (b i * n) y) = ∑ r : Fin (d i), v i n y r * e i r y :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => hexpand i n
    have h3 : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n₁ n₂ : ℕ),
        ∑ r : Fin (d i), v i n₁ y r * conj (v i n₂ y r) =
          φ i ((n₁ : ℤ) - (n₂ : ℤ)) (intIter S (b i * n₂) y) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun n₁ => ae_all_iff.mpr fun n₂ => hdescent i n₁ n₂
    have h4 : ∀ᵐ y ∂ν, ∀ h k : ℕ, Tendsto (fun N => A_seq h k N y) atTop (𝓝 (L_fn h k y)) :=
      ae_all_iff.mpr fun h => ae_all_iff.mpr fun k => hL_tendsto h k
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    exact ⟨hy1, hy2, hy3, hy4⟩
  have hpointwise_vdc : ∀ y,
      (∀ i : Fin K, ∑ r : Fin (d i), ‖e i r y‖ ^ 2 = (d i : ℝ)) →
      (∀ (i : Fin K) (n : ℕ),
        g' i (intIter S (b i * n) y) = ∑ r : Fin (d i), v i n y r * e i r y) →
      (∀ (i : Fin K) (n₁ n₂ : ℕ),
        ∑ r : Fin (d i), v i n₁ y r * conj (v i n₂ y r) =
          φ i ((n₁ : ℤ) - (n₂ : ℤ)) (intIter S (b i * n₂) y)) →
      (∀ h k : ℕ, Tendsto (fun N => A_seq h k N y) atTop (𝓝 (L_fn h k y))) →
      (∀ n, ‖V y n‖ ≤ 1) ∧
      (∀ N, ‖cesaro N (fun n : ℕ => F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))‖ ^ 2 ≤
        (D : ℝ) * W_seq y N) ∧
      (∀ H : ℕ, 1 ≤ H → limsup (W_seq y) atTop ≤ B_H H y) := by
    intro y hy_esum hy_exp hy_desc hy_lim
    have hv_norm : ∀ (i : Fin K) (n : ℕ), ∑ r : Fin (d i), ‖v i n y r‖ ^ 2 ≤ 1 := by
      intro i n
      have hd0 := congrArg Complex.re (hy_desc i n n)
      simp only [sub_self, Complex.re_sum] at hd0
      have hlhs : (∑ r : Fin (d i), (v i n y r * conj (v i n y r)).re) =
          ∑ r : Fin (d i), ‖v i n y r‖ ^ 2 := by
        refine sum_congr rfl fun r _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hlhs] at hd0
      rw [hd0]
      exact (Complex.re_le_norm _).trans (hφ_bdd i 0 _)
    have hV_bdd : ∀ n : ℕ, ‖V y n‖ ≤ 1 := by
      intro n
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      have hsum_pi : (∑ α : Idx, ‖V y n α‖ ^ 2) =
          ‖F' (O.point n)‖ ^ 2 * ∏ i : Fin K, (∑ r : Fin (d i), ‖v i n y r‖ ^ 2) := by
        calc ∑ α : Idx, ‖V y n α‖ ^ 2
          _ = ∑ α : Idx, ‖F' (O.point n)‖ ^ 2 * ∏ i : Fin K, ‖v i n y (α i)‖ ^ 2 := by
              refine sum_congr rfl fun α _ => ?_
              change ‖F' (O.point n) * ∏ i : Fin K, v i n y (α i)‖ ^ 2 = _
              rw [norm_mul, mul_pow, norm_prod, prod_pow]
          _ = ‖F' (O.point n)‖ ^ 2 * ∑ α : Idx, ∏ i : Fin K, ‖v i n y (α i)‖ ^ 2 := by
              rw [← mul_sum]
          _ = ‖F' (O.point n)‖ ^ 2 * ∏ i : Fin K, (∑ r : Fin (d i), ‖v i n y r‖ ^ 2) := by
              congr 1
              rw [prod_univ_sum, Fintype.piFinset_univ]
      rw [hsum_pi]
      have hF1 : ‖F' (O.point n)‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr (hF'_bdd _)
      have hP1 : ∏ i : Fin K, (∑ r : Fin (d i), ‖v i n y r‖ ^ 2) ≤ 1 :=
        prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun i _ => hv_norm i n
      calc ‖F' (O.point n)‖ ^ 2 * ∏ i : Fin K, (∑ r : Fin (d i), ‖v i n y r‖ ^ 2)
        _ ≤ 1 * 1 := mul_le_mul hF1 hP1
            (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hE_norm : ‖E_vec y‖ ^ 2 = (D : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ α : Idx, ‖E_vec y α‖ ^ 2
        _ = ∑ α : Idx, ∏ i : Fin K, ‖e i (α i) y‖ ^ 2 := by
            refine sum_congr rfl fun α _ => ?_
            change ‖∏ i : Fin K, conj (e i (α i) y)‖ ^ 2 = _
            rw [norm_prod, ← prod_pow]
            refine prod_congr rfl fun i _ => ?_
            rw [RCLike.norm_conj]
        _ = ∏ i : Fin K, (∑ r : Fin (d i), ‖e i r y‖ ^ 2) := by
            rw [prod_univ_sum, Fintype.piFinset_univ]
        _ = ∏ i : Fin K, (d i : ℝ) := prod_congr rfl fun i _ => hy_esum i
        _ = (D : ℝ) := by dsimp only [D]; rw [Nat.cast_prod]
    have hcs : ∀ N,
        ‖cesaro N (fun n : ℕ => F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))‖ ^ 2 ≤
          (D : ℝ) * W_seq y N := by
      intro N
      have hinner_n : ∀ n : ℕ,
          F' (O.point n) * (∏ i : Fin K, g' i (intIter S (b i * n) y)) =
            ⟪E_vec y, V y n⟫_ℂ := by
        intro n
        simp_rw [hy_exp _ n]
        rw [PiLp.inner_apply]
        calc F' (O.point n) * ∏ i : Fin K, (∑ r : Fin (d i), v i n y r * e i r y)
          _ = F' (O.point n) * ∑ α : Idx, ∏ i : Fin K, (v i n y (α i) * e i (α i) y) := by
              rw [prod_univ_sum, Fintype.piFinset_univ]
          _ = ∑ α : Idx, (F' (O.point n) * ∏ i : Fin K, v i n y (α i)) *
                conj (∏ i : Fin K, conj (e i (α i) y)) := by
              rw [mul_sum]
              refine sum_congr rfl fun α _ => ?_
              rw [map_prod]
              simp_rw [Complex.conj_conj]
              rw [prod_mul_distrib, ← mul_assoc]
          _ = ∑ α : Idx, ⟪E_vec y α, V y n α⟫_ℂ := by
              refine sum_congr rfl fun α _ => ?_
              exact (RCLike.inner_apply _ _).symm
      have hces_inner : cesaro N (fun n : ℕ => F' (O.point n) *
            ∏ i : Fin K, g' i (intIter S (b i * n) y)) =
          ⟪E_vec y, (N : ℂ)⁻¹ • ∑ n ∈ range N, V y n⟫_ℂ := by
        have hrhs : ⟪E_vec y, (N : ℂ)⁻¹ • ∑ n ∈ range N, V y n⟫_ℂ =
            (N : ℂ)⁻¹ * ∑ n ∈ range N, ⟪E_vec y, V y n⟫_ℂ :=
          inner_smul_sum_right (E_vec y) (N : ℂ)⁻¹ N (V y)
        dsimp only [cesaro]
        rw [hrhs]
        congr 1
        exact sum_congr rfl fun n _ => hinner_n n
      rw [hces_inner]
      calc ‖⟪E_vec y, (N : ℂ)⁻¹ • ∑ n ∈ range N, V y n⟫_ℂ‖ ^ 2
        _ ≤ (‖E_vec y‖ * ‖(N : ℂ)⁻¹ • ∑ n ∈ range N, V y n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖E_vec y‖ ^ 2 * W_seq y N := by dsimp only [W_seq]; ring
        _ = (D : ℝ) * W_seq y N := by rw [hE_norm]
    have hvdc_H : ∀ H : ℕ, 1 ≤ H → limsup (W_seq y) atTop ≤ B_H H y := by
      intro H hH
      have hH_pos : 0 < H := hH
      have hinner_hk : ∀ n h k : ℕ,
          ⟪V y (n + h), V y (n + k)⟫_ℂ =
            G_hk h k (O.point n) * ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
              (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y)) := by
        intro n h k
        rw [PiLp.inner_apply]
        have hpt_G : F' (O.point (n + k)) * conj (F' (O.point (n + h))) =
            G_hk h k (O.point n) := by
          dsimp only [G_hk]
          change _ = F' ((O.homeo : O.Space → O.Space)^[k] (O.point n)) *
            conj (F' ((O.homeo : O.Space → O.Space)^[h] (O.point n)))
          rw [orbitSpace_homeo_iterate_point, orbitSpace_homeo_iterate_point]
          simp only [Nat.cast_add]
        calc ∑ α : Idx, ⟪V y (n + h) α, V y (n + k) α⟫_ℂ
          _ = ∑ α : Idx, (F' (O.point (n + k)) * conj (F' (O.point (n + h)))) *
                ∏ i : Fin K, (v i (n + k) y (α i) * conj (v i (n + h) y (α i))) := by
              refine sum_congr rfl fun α _ => ?_
              rw [RCLike.inner_apply]
              change (F' (O.point (n + k)) * ∏ i : Fin K, v i (n + k) y (α i)) *
                conj (F' (O.point (n + h)) * ∏ i : Fin K, v i (n + h) y (α i)) = _
              rw [map_mul, map_prod, prod_mul_distrib]
              ring
          _ = (F' (O.point (n + k)) * conj (F' (O.point (n + h)))) *
                ∏ i : Fin K, (∑ r : Fin (d i), v i (n + k) y r * conj (v i (n + h) y r)) := by
              rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]
          _ = G_hk h k (O.point n) * ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
                (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y)) := by
              rw [hpt_G]
              congr 1
              refine prod_congr rfl fun i _ => ?_
              rw [hy_desc i (n + k) (n + h), ← intIter_add]
              have harg : b i * ((n + h : ℕ) : ℤ) = b i * (h : ℤ) + b i * (n : ℤ) := by
                push_cast; ring
              have hdiff : ((n + k : ℕ) : ℤ) - ((n + h : ℕ) : ℤ) = (k : ℤ) - (h : ℤ) := by
                push_cast; ring
              rw [harg, hdiff]
      have hblock_eq : ∀ N : ℕ,
          (N : ℝ)⁻¹ * (∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, V y (n + h))‖ ^ 2) =
            ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, (A_seq h k N y).re := by
        intro N
        have hn_eq : ∀ n : ℕ,
            ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, V y (n + h))‖ ^ 2 =
              ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H,
                (G_hk h k (O.point n) * ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
                  (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y))).re := by
          intro n
          rw [norm_block_avg_sq_eq (V y) hH_pos n]
          simp_rw [hinner_hk]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          simp_rw [Complex.re_sum]
        simp_rw [hn_eq, ← mul_sum]
        have hces_re : ∀ h k : ℕ,
            (A_seq h k N y).re = (N : ℝ)⁻¹ * ∑ n ∈ range N,
              (G_hk h k (O.point n) * ∏ i : Fin K, φ i ((k : ℤ) - (h : ℤ))
                (intIter S (b i * (h : ℤ)) (intIter S (b i * n) y))).re := by
          intro h k
          dsimp only [A_seq, cesaro]
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        simp_rw [hces_re]
        rw [← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
        congr 1
        conv_lhs => rw [sum_comm, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_comm, mul_sum]
      have hrhs_tendsto : Tendsto (fun N : ℕ =>
            (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, V y (n + h))‖ ^ 2)
          atTop (𝓝 (((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, (L_fn h k y).re)) := by
        simp_rw [hblock_eq]
        refine Tendsto.const_mul _ (tendsto_finset_sum _ fun h _ =>
          tendsto_finset_sum _ fun k _ => (Complex.continuous_re.tendsto _).comp (hy_lim h k))
      calc limsup (W_seq y) atTop
        _ ≤ limsup (fun N : ℕ =>
              (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖((H : ℂ)⁻¹ • ∑ h ∈ range H, V y (n + h))‖ ^ 2) atTop :=
            limsup_norm_avg_sq_le_block (V y) hV_bdd hH_pos
        _ = ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, (L_fn h k y).re :=
            hrhs_tendsto.limsup_eq
        _ ≤ B_H H y := by
            dsimp only [B_H]
            refine mul_le_mul_of_nonneg_left
              (sum_le_sum fun h _ => sum_le_sum fun k _ => Complex.re_le_norm _) (by positivity)
    exact ⟨hV_bdd, hcs, hvdc_H⟩
  obtain ⟨C₂, hC₂_pos, hProp41⟩ := prop_4_1_part2 hPub K hK b hb hb0
  let α_exp : ℝ := (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))
  have hα_pos : 0 < α_exp := zpow_pos zero_lt_two _
  let u : ℤ → ℝ := fun m =>
    uniformityPower ν (intIter S) (K + 1) (fun y => g' j (intIter S m y) * conj (g' j y))
  have hu_bounds : ∀ m : ℤ, 0 ≤ u m ∧ u m ≤ 1 := by
    intro m
    have hshift_mem : MemLp (fun y => g' j (intIter S m y)) ⊤ ν :=
      (hg'_mem j).comp_measurePreserving (measurePreserving_intIter S hS_mp m)
    have hconj_mem : MemLp (fun y => conj (g' j y)) ⊤ ν := by
      refine memLp_top_of_bound
        (Complex.continuous_conj.comp_aestronglyMeasurable (hg'_mem j).aestronglyMeasurable) 1 ?_
      filter_upwards [hg'_bdd j] with y hy
      rwa [RCLike.norm_conj]
    have hprod_bdd : ∀ᵐ y ∂ν, ‖g' j (intIter S m y) * conj (g' j y)‖ ≤ 1 := by
      filter_upwards [(measurePreserving_intIter S hS_mp m).quasiMeasurePreserving.ae (hg'_bdd j),
        hg'_bdd j] with y hy1 hy2
      rw [norm_mul, RCLike.norm_conj]
      calc ‖g' j (intIter S m y)‖ * ‖g' j y‖ ≤ 1 * 1 :=
            mul_le_mul hy1 hy2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hprod_mem : MemLp (fun y => g' j (intIter S m y) * conj (g' j y)) ⊤ ν :=
      memLp_top_of_bound
        (hshift_mem.aestronglyMeasurable.mul hconj_mem.aestronglyMeasurable) 1 hprod_bdd
    exact uniformityPower_nonneg_le_one S hS_mp (K + 1) (by omega) hprod_mem hprod_bdd
  have hL_int_bound : ∀ h k : ℕ,
      ∫ y, ‖L_fn h k y‖ ∂ν ≤ C₂ * (u (b j * ((k : ℤ) - (h : ℤ)))) ^ α_exp := by
    intro h k
    have hint_lim : Tendsto (fun N => ∫ y, ‖A_seq h k N y‖ ∂ν)
        atTop (𝓝 (∫ y, ‖L_fn h k y‖ ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ : Y => (1 : ℝ))
        (fun N => (hA_meas h k N).norm) (integrable_const 1)
        (fun N => Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA_bdd h k N y) ?_
      filter_upwards [hL_tendsto h k] with y hy
      exact hy.norm
    have hL1_le_L2 : ∀ N : ℕ,
        ∫ y, ‖A_seq h k N y‖ ∂ν ≤ (eLpNorm (A_seq h k N) 2 ν).toReal := by
      intro N
      rw [integral_norm_eq_lintegral_enorm (hA_meas h k N),
        ← eLpNorm_one_eq_lintegral_enorm (hA_meas h k N)]
      have h2_lt : eLpNorm (A_seq h k N) 2 ν ≤ 1 := by
        calc eLpNorm (A_seq h k N) 2 ν
          _ ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
              eLpNorm_le_of_ae_bound (hA_meas h k N) (Eventually.of_forall (hA_bdd h k N))
          _ = 1 := by simp [measure_univ]
      exact ENNReal.toReal_mono (lt_of_le_of_lt h2_lt ENNReal.one_lt_top).ne
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hL2_bdd : ∀ N : ℕ, (eLpNorm (A_seq h k N) 2 ν).toReal ≤ 1 := by
      intro N
      have h2_lt : eLpNorm (A_seq h k N) 2 ν ≤ 1 := by
        calc eLpNorm (A_seq h k N) 2 ν
          _ ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
              eLpNorm_le_of_ae_bound (hA_meas h k N) (Eventually.of_forall (hA_bdd h k N))
          _ = 1 := by simp [measure_univ]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h2_lt
    have hw_bdd : ∀ n : ℕ, ‖G_hk h k (O.point n)‖ ≤ 1 := by
      intro n
      change ‖F' _ * conj (F' _)‖ ≤ 1
      rw [norm_mul, RCLike.norm_conj]
      calc ‖F' _‖ * ‖F' _‖ ≤ 1 * 1 :=
            mul_le_mul (hF'_bdd _) (hF'_bdd _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hp41 := hProp41 Y ν S hS_mp (fun n => G_hk h k (O.point n)) hw_bdd
      (fun i z => φ i ((k : ℤ) - (h : ℤ)) (intIter S (b i * (h : ℤ)) z))
      (fun i => ⟨(((hφ_sm i ((k : ℤ) - (h : ℤ))).mono A.le).measurable.comp
        (measurable_intIter S (b i * (h : ℤ)))),
        fun z => hφ_bdd i ((k : ℤ) - (h : ℤ)) _⟩) j
    have hlimsup_le : ∫ y, ‖L_fn h k y‖ ∂ν ≤
        C₂ * (uniformityPower ν (intIter S) (K + 1)
          (fun z => φ j ((k : ℤ) - (h : ℤ)) (intIter S (b j * (h : ℤ)) z))) ^ α_exp := by
      rw [← hint_lim.limsup_eq]
      refine (limsup_le_limsup (Eventually.of_forall hL1_le_L2)
        (isCoboundedUnder_le_of_le atTop fun N => integral_nonneg fun _ => norm_nonneg _)
        (isBoundedUnder_of ⟨1, hL2_bdd⟩)).trans hp41
    let ℓ : ℤ := (k : ℤ) - (h : ℤ)
    let ψ : Y → ℂ := fun y' => g' j (intIter S (b j * ℓ) y') * conj (g' j y')
    have hψ_bdd : ∀ᵐ y' ∂ν, ‖ψ y'‖ ≤ 1 := by
      filter_upwards [(measurePreserving_intIter S hS_mp (b j * ℓ)).quasiMeasurePreserving.ae
        (hg'_bdd j), hg'_bdd j] with y' hy1 hy2
      dsimp only [ψ]
      rw [norm_mul, RCLike.norm_conj]
      calc ‖g' j (intIter S (b j * ℓ) y')‖ * ‖g' j y'‖ ≤ 1 * 1 :=
            mul_le_mul hy1 hy2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hψ_mem : MemLp ψ ⊤ ν := by
      have hs_mem : MemLp (fun y' => g' j (intIter S (b j * ℓ) y')) ⊤ ν :=
        (hg'_mem j).comp_measurePreserving (measurePreserving_intIter S hS_mp (b j * ℓ))
      have hc_mem : MemLp (fun y' => conj (g' j y')) ⊤ ν := by
        refine memLp_top_of_bound
          (Complex.continuous_conj.comp_aestronglyMeasurable (hg'_mem j).aestronglyMeasurable) 1 ?_
        filter_upwards [hg'_bdd j] with y' hy
        rwa [RCLike.norm_conj]
      exact memLp_top_of_bound
        (hs_mem.aestronglyMeasurable.mul hc_mem.aestronglyMeasurable) 1 hψ_bdd
    have hφ_raw_mem : MemLp (φ_raw j ℓ) ⊤ ν := hψ_mem.condExp (by simp)
    let neg_δ : Y → ℂ := φ_raw j ℓ - ψ
    have hneg_δ_mem : MemLp neg_δ ⊤ ν := hφ_raw_mem.sub hψ_mem
    have hneg_δ_cond : ν[neg_δ | hostKraFactor ν S K] =ᵐ[ν] 0 := by
      have hZK_le_A : hostKraFactor ν S K ≤ A.ms :=
        (le_iSup (hostKraFactor ν S) K).trans hZ
      have hsub := condExp_sub (hφ_raw_mem.integrable (by simp)) (hψ_mem.integrable (by simp))
        (hostKraFactor ν S K)
      have htower := condExp_condExp_of_le hZK_le_A A.le (f := ψ) (μ := ν)
      filter_upwards [hsub, htower] with y hy1 hy2
      change (ν[φ_raw j ℓ - ψ | hostKraFactor ν S K]) y = 0
      rw [hy1, Pi.sub_apply]
      dsimp only [φ_raw, ψ] at hy2 ⊢
      rw [hy2, sub_self]
    have hneg_δ_u0 : uniformityPower ν (intIter S) (K + 1) neg_δ = 0 :=
      (hPub.hk05_display42 Y ν S hS_mp K neg_δ hneg_δ_mem).mpr hneg_δ_cond
    have hφ_u_le : (uniformityPower ν (intIter S) (K + 1)
          (fun z => φ j ℓ (intIter S (b j * (h : ℤ)) z))) ^ α_exp ≤
        (u (b j * ℓ)) ^ α_exp := by
      rw [uniformityPower_comp_intIter S hS_mp (K + 1) (b j * (h : ℤ)) (φ j ℓ),
        uniformityPower_congr_ae S hS_mp (K + 1) (hφ_ae j ℓ)]
      have hadd_eq : φ_raw j ℓ = ψ + neg_δ := by
        funext y; simp only [neg_δ, Pi.add_apply, Pi.sub_apply]; ring
      rw [hadd_eq]
      have hsubadd := hPub.cfh11_seminorm_subadd Y ν S hS_mp (K + 1) (by omega) ψ neg_δ
        hψ_mem hneg_δ_mem
      rw [hneg_δ_u0, Real.zero_rpow hα_pos.ne', add_zero] at hsubadd
      exact hsubadd
    exact hlimsup_le.trans (mul_le_mul_of_nonneg_left hφ_u_le hC₂_pos.le)
  have hu_K2_zero : uniformityPower ν (intIter S) (K + 2) (g' j) = 0 := by
    have hZK1_le : hostKraFactor ν S (K + 1) ≤ hostKraInfFactor ν S :=
      le_iSup (hostKraFactor ν S) (K + 1)
    have hcond_K1 : ν[g' j | hostKraFactor ν S (K + 1)] =ᵐ[ν] 0 := by
      have htower := condExp_condExp_of_le hZK1_le (hostKraInfFactor_le ν S) (f := g' j) (μ := ν)
      have h0 := condExp_congr_ae (m := hostKraFactor ν S (K + 1)) hg'j_orth
      filter_upwards [htower, h0] with y hy1 hy2
      rw [← hy1, hy2, condExp_zero]
    exact (hPub.hk05_display42 Y ν S hS_mp (K + 1) (g' j) (hg'_mem j)).mpr hcond_K1
  let a_avg : ℕ → ℝ := fun M =>
    (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u m) / (2 * (M : ℝ) + 1)
  have ha_avg_nn : ∀ M, 0 ≤ a_avg M := fun M =>
    div_nonneg (sum_nonneg fun m _ => (hu_bounds m).1) (by positivity)
  have ha_avg_le1 : ∀ M, a_avg M ≤ 1 := fun M => by
    dsimp only [a_avg]
    rw [div_le_one (by positivity)]
    have hcard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    calc ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u m
      _ ≤ ∑ _m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) := sum_le_sum fun m _ => (hu_bounds m).2
      _ = ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by simp
      _ = 2 * (M : ℝ) + 1 := by
          rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have ha_avg_zero : Tendsto a_avg atTop (𝓝 0) :=
    tendsto_zero_of_nonneg_limsup_le_zero ha_avg_nn ha_avg_le1 hu_K2_zero.le
  let c : ℕ := (b j).natAbs
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hb0 j))
  have hB_int_est : ∀ (H : ℕ), 1 ≤ H → ∀ (δ : ℝ), 0 < δ →
      ∫ y, B_H H y ∂ν ≤ C₂ * (δ ^ α_exp + (1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))) := by
    intro H hH δ hδ
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hint_L : ∀ h k : ℕ, Integrable (fun y => ‖L_fn h k y‖) ν := fun h k =>
      (memLp_top_of_bound ((hL_sm h k).norm.aestronglyMeasurable) 1
        (by filter_upwards [hL_bdd h k] with y hy; rwa [Real.norm_of_nonneg (norm_nonneg _)])).integrable
        (by simp)
    have hB_eq : ∫ y, B_H H y ∂ν =
        ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, ∫ y, ‖L_fn h k y‖ ∂ν := by
      dsimp only [B_H]
      rw [integral_const_mul, integral_finsetSum _ fun h _ =>
        integrable_finsetSum _ fun k _ => hint_L h k]
      congr 1
      exact sum_congr rfl fun h _ => integral_finsetSum _ fun k _ => hint_L h k
    rw [hB_eq]
    have hrow : ∀ h ∈ range H,
        ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ))) ≤
          (2 * ((c * H : ℕ) : ℝ) + 1) * a_avg (c * H) := by
      intro h hh
      have hh_lt : h < H := mem_range.mp hh
      let fh : ℕ → ℤ := fun k => b j * ((k : ℤ) - (h : ℤ))
      have hfh_inj : Set.InjOn fh (range H) := by
        intro k₁ _ k₂ _ heq
        have hsub_eq := mul_left_cancel₀ (hb0 j) heq
        omega
      have hfh_sub : (range H).image fh ⊆ Finset.Icc (-((c * H : ℕ) : ℤ)) ((c * H : ℕ) : ℤ) := by
        intro m hm
        rcases mem_image.mp hm with ⟨k, hk, rfl⟩
        have hk_lt : k < H := mem_range.mp hk
        rw [Finset.mem_Icc, ← abs_le]
        dsimp only [fh]
        rw [abs_mul, Int.abs_eq_natAbs]
        have hdiff_abs : |(k : ℤ) - (h : ℤ)| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hdiff_abs (Nat.cast_nonneg c)
      calc ∑ k ∈ range H, u (fh k)
        _ = ∑ m ∈ (range H).image fh, u m := (sum_image hfh_inj).symm
        _ ≤ ∑ m ∈ Finset.Icc (-((c * H : ℕ) : ℤ)) ((c * H : ℕ) : ℤ), u m :=
            sum_le_sum_of_subset_of_nonneg hfh_sub fun m _ _ => (hu_bounds m).1
        _ = (2 * ((c * H : ℕ) : ℝ) + 1) * a_avg (c * H) := by
            dsimp only [a_avg]
            rw [mul_div_cancel₀ _ (by positivity)]
    have hdouble_u : ((H : ℝ) ^ 2)⁻¹ *
          (∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ)))) ≤
        (2 * (c : ℝ) + 1) * a_avg (c * H) := by
      have hsum_le : ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ))) ≤
          (H : ℝ) * ((2 * ((c * H : ℕ) : ℝ) + 1) * a_avg (c * H)) := by
        calc ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ)))
          _ ≤ ∑ _h ∈ range H, (2 * ((c * H : ℕ) : ℝ) + 1) * a_avg (c * H) :=
              sum_le_sum hrow
          _ = (H : ℝ) * ((2 * ((c * H : ℕ) : ℝ) + 1) * a_avg (c * H)) := by simp
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
      have hlin : 2 * ((c * H : ℕ) : ℝ) + 1 ≤ (2 * (c : ℝ) + 1) * (H : ℝ) := by
        rw [Nat.cast_mul, add_mul, one_mul, mul_assoc]
        linarith
      calc ((H : ℝ) ^ 2)⁻¹ * (∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ))))
        _ ≤ ((H : ℝ) ^ 2)⁻¹ * ((H : ℝ) * (((2 * (c : ℝ) + 1) * (H : ℝ)) * a_avg (c * H))) := by
            refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (ha_avg_nn _)) hH_pos.le
        _ = (2 * (c : ℝ) + 1) * a_avg (c * H) := by
            have hH2_ne : (H : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hH_pos.ne'
            calc ((H : ℝ) ^ 2)⁻¹ * ((H : ℝ) * (((2 * (c : ℝ) + 1) * (H : ℝ)) * a_avg (c * H)))
              _ = (((H : ℝ) ^ 2)⁻¹ * (H : ℝ) ^ 2) * ((2 * (c : ℝ) + 1) * a_avg (c * H)) := by ring
              _ = (2 * (c : ℝ) + 1) * a_avg (c * H) := by rw [inv_mul_cancel₀ hH2_ne, one_mul]
    calc ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H, ∫ y, ‖L_fn h k y‖ ∂ν
      _ ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H,
            C₂ * (u (b j * ((k : ℤ) - (h : ℤ)))) ^ α_exp :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => sum_le_sum fun k _ => hL_int_bound h k)
            (by positivity)
      _ = C₂ * (((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H,
            (u (b j * ((k : ℤ) - (h : ℤ)))) ^ α_exp) := by
          simp_rw [← mul_sum]; ring
      _ ≤ C₂ * (((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ range H, ∑ k ∈ range H,
            (δ ^ α_exp + (1 / δ) * u (b j * ((k : ℤ) - (h : ℤ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun h _ => sum_le_sum fun k _ =>
              rpow_le_add_div (hu_bounds _).1 (hu_bounds _).2 hα_pos hδ) (by positivity))
            hC₂_pos.le
      _ = C₂ * (δ ^ α_exp + (1 / δ) * (((H : ℝ) ^ 2)⁻¹ *
            ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ))))) := by
          congr 1
          simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
          have hH2_ne : (H : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hH_pos.ne'
          calc ((H : ℝ) ^ 2)⁻¹ * ((H : ℝ) * ((H : ℝ) * δ ^ α_exp) +
                (1 / δ) * ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ))))
            _ = (((H : ℝ) ^ 2)⁻¹ * (H : ℝ) ^ 2) * δ ^ α_exp +
                  (1 / δ) * (((H : ℝ) ^ 2)⁻¹ *
                    ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ)))) := by ring
            _ = δ ^ α_exp + (1 / δ) * (((H : ℝ) ^ 2)⁻¹ *
                  ∑ h ∈ range H, ∑ k ∈ range H, u (b j * ((k : ℤ) - (h : ℤ)))) := by
                rw [inv_mul_cancel₀ hH2_ne, one_mul]
      _ ≤ C₂ * (δ ^ α_exp + (1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdouble_u (by positivity))) hC₂_pos.le
  have hB_int_zero : Tendsto (fun H => ∫ y, B_H H y ∂ν) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrpow0 : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹) ^ α_exp) atTop (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ => x ^ α_exp) 0 :=
        Real.continuousAt_rpow_const 0 α_exp (Or.inr hα_pos.le)
      have hinv0 : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Real.zero_rpow hα_pos.ne'] using hc0.tendsto.comp hinv0
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_nhds.mp (hrpow0.const_mul C₂) (ε / 2) (by positivity)).exists
    let δ : ℝ := (((m₀ + 1 : ℕ) : ℝ)⁻¹)
    have hδ_pos : 0 < δ := by positivity
    have hδ_small : C₂ * δ ^ α_exp < ε / 2 := by
      rw [Real.dist_eq, mul_zero, sub_zero,
        abs_of_nonneg (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hδ_pos.le _))] at hm₀
      exact hm₀
    have hcH_atTop : Tendsto (fun H : ℕ => c * H) atTop atTop :=
      tendsto_atTop.mpr fun M => eventually_atTop.mpr
        ⟨M, fun H hH => hH.trans (Nat.le_mul_of_pos_left H hc_pos)⟩
    have htail0 : Tendsto (fun H : ℕ => C₂ * ((1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((ha_avg_zero.comp hcH_atTop).const_mul (2 * (c : ℝ) + 1)).const_mul (1 / δ) |>.const_mul C₂
    obtain ⟨H₀, hH₀⟩ := Metric.tendsto_atTop.mp htail0 (ε / 2) (by positivity)
    refine ⟨max 1 H₀, fun H hH => ?_⟩
    have hH1 : 1 ≤ H := (le_max_left 1 H₀).trans hH
    have hH_ge : H₀ ≤ H := (le_max_right 1 H₀).trans hH
    have htail_lt : C₂ * ((1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))) < ε / 2 := by
      have := hH₀ H hH_ge
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hI_nn : 0 ≤ ∫ y, B_H H y ∂ν := integral_nonneg (hB_nn H)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nn]
    calc ∫ y, B_H H y ∂ν
      _ ≤ C₂ * (δ ^ α_exp + (1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))) :=
          hB_int_est H hH1 δ hδ_pos
      _ = C₂ * δ ^ α_exp + C₂ * ((1 / δ) * ((2 * (c : ℝ) + 1) * a_avg (c * H))) := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hδ_small htail_lt
      _ = ε := add_halves ε
  have hex_Hseq : ∀ m : ℕ, ∃ H : ℕ, 1 ≤ H ∧ ∫ y, B_H H y ∂ν ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    obtain ⟨N_m, hN_m⟩ := Metric.tendsto_atTop.mp hB_int_zero ((1 / 2 : ℝ) ^ m) (by positivity)
    refine ⟨max 1 N_m, le_max_left 1 N_m, ?_⟩
    have := hN_m (max 1 N_m) (le_max_right 1 N_m)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  choose H_seq hH_seq1 hH_seq_int using hex_Hseq
  have hB_ae_zero : ∀ᵐ y ∂ν, Tendsto (fun m => B_H (H_seq m) y) atTop (𝓝 0) :=
    beppo_levi_ae_tendsto_zero (fun m => B_H (H_seq m)) (fun m => hB_int (H_seq m))
      (fun m => Eventually.of_forall (hB_nn (H_seq m))) hH_seq_int
  filter_upwards [hgood_ae, hB_ae_zero] with y ⟨hy1, hy2, hy3, hy4⟩ hyB
  obtain ⟨hV_bdd, hcs, hvdc_H⟩ := hpointwise_vdc y hy1 hy2 hy3 hy4
  have hW_le1 : ∀ N, W_seq y N ≤ 1 := by
    intro N
    by_cases hN : N = 0
    · subst hN; simp [W_seq]
    · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      dsimp only [W_seq]
      rw [sq_le_one_iff₀ (norm_nonneg _)]
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos, mul_one]
      calc ‖∑ n ∈ range N, V y n‖ ≤ ∑ n ∈ range N, ‖V y n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => hV_bdd n
        _ = (N : ℝ) := by simp
  have hW_limsup_le : limsup (W_seq y) atTop ≤ 0 :=
    ge_of_tendsto' hyB fun m => hvdc_H (H_seq m) (hH_seq1 m)
  have hW_zero : Tendsto (W_seq y) atTop (𝓝 0) :=
    tendsto_zero_of_nonneg_limsup_le_zero (fun _ => sq_nonneg _) hW_le1 hW_limsup_le
  have hDW_zero : Tendsto (fun N => (D : ℝ) * W_seq y N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hW_zero.const_mul (D : ℝ)
  have hsq_zero : Tendsto (fun N =>
      ‖cesaro N (fun n : ℕ => F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hcs hDW_zero
  have hnorm_zero : Tendsto (fun N =>
      ‖cesaro N (fun n : ℕ => F' (O.point n) * ∏ i : Fin K, g' i (intIter S (b i * n) y))‖)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

private theorem prop_4_3_part1
    (hPub : PublishedInputs)
    (O : OrbitSpace)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (A B : SubSigma Y) (hComp : IsCompactExtension ν S A B) (hZ : hostKraInfFactor ν S ≤ A.ms)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (hIH : ∀ (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[A.ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L)) :
    ∀ (F : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[B.ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      (∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) := by
  have hS_mp : MeasurePreserving S ν ν := hS.toMeasurePreserving
  suffices hInd : ∀ t : ℕ,
      ∀ (F : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
        (∀ i : Fin K, AEStronglyMeasurable[B.ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
        (∀ i : Fin K, t ≤ (i : ℕ) → ∃ M : Set (Y → ℂ), IsFiniteRankModule ν S A B M ∧ g i ∈ M) →
        (∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) →
        ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
          F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0) by
    intro F g hg hj
    exact hInd K F g hg (fun i hi => absurd hi (not_le_of_gt i.isLt)) hj
  intro t
  induction t with
  | zero =>
    intro F g hg hmod ⟨j, hj⟩
    choose M hM hgM using fun i => hmod i (Nat.zero_le _)
    exact prop_4_3_finite_rank hPub O Y ν S hS A B hComp hZ K hK b hb hb0 hIH F M hM g hgM
      (fun i => (hg i).2) j hj
  | succ t ih =>
    intro F g hg hmod ⟨j, hj⟩
    by_cases hlt : t < K
    · let s : Fin K := ⟨t, hlt⟩
      let bcfF := BoundedContinuousFunction.mkOfCompact F
      let C_other : ℝ := ‖bcfF‖ * ∏ i ∈ univ.erase s, lpNorm (g i) ⊤ ν
      have hC_other_nn : 0 ≤ C_other :=
        mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => lpNorm_nonneg)
      have hC1_pos : 0 < C_other + 1 := by linarith
      choose N_mod gs_app hN_mod hgs_in hgs_mem hgs_L2 hgs_orth using fun r : ℕ =>
        lem_A_3_part3 ν S hS A B hComp hZ (g s) (hg s).1 (hg s).2
          ((1 / 2 : ℝ) ^ r / (C_other + 1)) (div_pos (by positivity) hC1_pos)
      let g_app : ℕ → Fin K → Y → ℂ := fun r i => if i = s then gs_app r else g i
      have hconv_r : ∀ r : ℕ, ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
          F (O.point n) * ∏ i : Fin K, g_app r i (intIter S (b i * n) y))) atTop (𝓝 0) := by
        intro r
        refine ih F (g_app r) (fun i => ?_) (fun i hi => ?_) ⟨j, ?_⟩
        · dsimp only [g_app]
          split_ifs
          · exact ⟨((hN_mod r).2.2.2.1 _ (hgs_in r)).1, hgs_mem r⟩
          · exact hg i
        · dsimp only [g_app]
          split_ifs with his
          · exact ⟨N_mod r, hN_mod r, hgs_in r⟩
          · have hne : (i : ℕ) ≠ t := fun heq => his (Fin.ext heq)
            exact hmod i (by omega)
        · dsimp only [g_app]
          split_ifs with hjs
          · subst hjs; exact hgs_orth r hj
          · exact hj
      let h_err : ℕ → Y → ℝ := fun r y => (C_other + 1) * ‖g s y - gs_app r y‖
      have hh_err_int : ∀ r, Integrable (h_err r) ν := fun r =>
        ((((hg s).2.sub (hgs_mem r)).integrable (by simp)).norm).const_mul _
      have hh_err_sum : ∀ r, ∫ y, h_err r y ∂ν ≤ (1 / 2 : ℝ) ^ r := by
        intro r
        dsimp only [h_err]
        rw [integral_const_mul]
        have hdiff_mem : MemLp (g s - gs_app r) ⊤ ν := (hg s).2.sub (hgs_mem r)
        have hL1_le_L2 : ∫ y, ‖g s y - gs_app r y‖ ∂ν ≤ (eLpNorm (g s - gs_app r) 2 ν).toReal := by
          change ∫ y, ‖(g s - gs_app r) y‖ ∂ν ≤ _
          rw [integral_norm_eq_lintegral_enorm hdiff_mem.aestronglyMeasurable,
            ← eLpNorm_one_eq_lintegral_enorm hdiff_mem.aestronglyMeasurable]
          have h2_mem : MemLp (g s - gs_app r) 2 ν := hdiff_mem.mono_exponent (by simp)
          exact ENNReal.toReal_mono h2_mem.eLpNorm_lt_top.ne
            (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        calc (C_other + 1) * ∫ y, ‖g s y - gs_app r y‖ ∂ν
          _ ≤ (C_other + 1) * (eLpNorm (g s - gs_app r) 2 ν).toReal :=
              mul_le_mul_of_nonneg_left hL1_le_L2 hC1_pos.le
          _ ≤ (C_other + 1) * ((1 / 2 : ℝ) ^ r / (C_other + 1)) :=
              mul_le_mul_of_nonneg_left (hgs_L2 r).le hC1_pos.le
          _ = (1 / 2 : ℝ) ^ r := mul_div_cancel₀ _ hC1_pos.ne'
      have horb_bdd : ∀ᵐ y ∂ν, ∀ (i : Fin K) (n : ℕ),
          ‖g i (intIter S (b i * n) y)‖ ≤ lpNorm (g i) ⊤ ν := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro n
        exact (measurePreserving_intIter S hS_mp (b i * n)).quasiMeasurePreserving.ae
          (ae_le_lpNorm_exponent_top (hg i).2)
      filter_upwards [horb_bdd, ae_all_iff.mpr hconv_r,
        birkhoff_error_ae_tendsto_zero S hS_mp (b s) h_err hh_err_int
          (fun _ => Eventually.of_forall fun _ => mul_nonneg hC1_pos.le (norm_nonneg _)) hh_err_sum]
        with y hy_bdd hy_conv ⟨E, hE_conv, hE_zero⟩
      refine tendsto_zero_of_approx_tendsto_zero
        (fun N => cesaro N (fun n => F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)))
        (fun r N => cesaro N (fun n => F (O.point n) * ∏ i : Fin K, g_app r i (intIter S (b i * n) y)))
        (fun r N => cesaro N (fun n => h_err r (intIter S (b s * n) y)))
        E hy_conv (fun r N => ?_) hE_conv hE_zero
      by_cases hN : N = 0
      · subst hN; simp [cesaro]
      · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hdiff : cesaro N (fun n => F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y)) -
            cesaro N (fun n => F (O.point n) * ∏ i : Fin K, g_app r i (intIter S (b i * n) y)) =
            (N : ℂ)⁻¹ * ∑ n ∈ range N, F (O.point n) *
              ((∏ i : Fin K, g i (intIter S (b i * n) y)) -
                (∏ i : Fin K, g_app r i (intIter S (b i * n) y))) := by
          simp only [cesaro, ← mul_sub, ← sum_sub_distrib]
        rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
        dsimp only [cesaro]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_))
          (inv_nonneg.mpr hNpos.le)
        have hprod_diff : (∏ i : Fin K, g i (intIter S (b i * n) y)) -
              (∏ i : Fin K, g_app r i (intIter S (b i * n) y)) =
            (g s (intIter S (b s * n) y) - gs_app r (intIter S (b s * n) y)) *
              ∏ i ∈ univ.erase s, g i (intIter S (b i * n) y) := by
          rw [← mul_prod_erase univ (fun i => g i (intIter S (b i * n) y)) (mem_univ s),
            ← mul_prod_erase univ (fun i => g_app r i (intIter S (b i * n) y)) (mem_univ s)]
          have heq_other : ∏ i ∈ univ.erase s, g_app r i (intIter S (b i * n) y) =
              ∏ i ∈ univ.erase s, g i (intIter S (b i * n) y) := by
            refine prod_congr rfl fun i hi => ?_
            have hne : i ≠ s := ne_of_mem_erase hi
            simp [g_app, hne]
          have hgs : g_app r s (intIter S (b s * n) y) = gs_app r (intIter S (b s * n) y) := by
            simp [g_app]
          rw [heq_other, hgs, sub_mul]
        rw [hprod_diff, norm_mul, norm_mul, norm_prod]
        have hother_le : ‖F (O.point n)‖ *
            (∏ i ∈ univ.erase s, ‖g i (intIter S (b i * n) y)‖) ≤ C_other + 1 := by
          have h1 : ‖F (O.point n)‖ ≤ ‖bcfF‖ := bcfF.norm_coe_le_norm _
          have h2 : ∏ i ∈ univ.erase s, ‖g i (intIter S (b i * n) y)‖ ≤
              ∏ i ∈ univ.erase s, lpNorm (g i) ⊤ ν :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hy_bdd i n
          have h3 : ‖F (O.point n)‖ * ∏ i ∈ univ.erase s, ‖g i (intIter S (b i * n) y)‖ ≤ C_other :=
            mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
          linarith
        calc ‖F (O.point n)‖ * (‖g s (intIter S (b s * n) y) - gs_app r (intIter S (b s * n) y)‖ *
              ∏ i ∈ univ.erase s, ‖g i (intIter S (b i * n) y)‖)
          _ = (‖F (O.point n)‖ * ∏ i ∈ univ.erase s, ‖g i (intIter S (b i * n) y)‖) *
                ‖g s (intIter S (b s * n) y) - gs_app r (intIter S (b s * n) y)‖ := by ring
          _ ≤ h_err r (intIter S (b s * n) y) :=
              mul_le_mul_of_nonneg_right hother_le (norm_nonneg _)
    · exact ih F g hg (fun i hi => absurd (lt_of_lt_of_le i.isLt (not_lt.mp hlt)) (not_lt_of_ge hi))
        ⟨j, hj⟩

/-! ### Public declarations -/

/-- Property (a) of Definition 3.1 on the base progression (`d = 1, t = 0`): for every continuous
test `F ∈ C(O.Space, ℂ)` and every nilsequence `u`, the averages `E_{n < N} u_n F(z_n)` converge. -/
def BasePropA (O : OrbitSpace) : Prop :=
  ∀ (F : C(O.Space, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
    ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (O.point n))) atTop (𝓝 L)

/-- **Proposition 4.2** (Base stage `Z_∞`):
under `BasePropA O`, for any ergodic invertible standard system `(Y, ν, S)`, distinct nonzero
speeds `b_1, ..., b_K`, `F ∈ C(O.Space, ℂ)`, and `g_i ∈ L^∞(Z_∞(Y, S))`, the weighted averages
`E_{n < N} F(z_n) ∏_i g_i(S^{b_i n} y)` converge `ν`-a.e. -/
theorem prop_4_2_base_zinf
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hA : BasePropA O)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (F : C(O.Space, ℂ))
    (g : Fin K → Y → ℂ) (hg : ∀ i, AEStronglyMeasurable[hostKraInfFactor ν S] (g i) ν ∧ MemLp (g i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  let F_seq : ℕ → SubSigma Y := fun k => nullExt ν (hostKraSubSigma ν S k)
  have hMono : ∀ k, (F_seq k).ms ≤ (F_seq (k + 1)).ms :=
    fun k => nullExt_hostKraFactor_mono hPub ν S hS.toMeasurePreserving k
  have hZinf_le : hostKraInfFactor ν S ≤ (SubSigma.iSup F_seq).ms :=
    iSup_mono fun k => le_nullExt ν (hostKraSubSigma ν S k)
  refine limit_stage_aux O Y ν S hS.toMeasurePreserving F_seq hMono K hK b hb hb0
    (fun m G h hh => prop_4_2_level_k hPub O hA Y ν S hS.toMeasurePreserving K hK b hb hb0 m G h
      fun i => ⟨aestronglyMeasurable_of_nullExt ν (hostKraSubSigma ν S m) (hh i).1 (hh i).2,
        (hh i).2⟩)
    F g fun i => ⟨(hg i).1.mono hZinf_le, (hg i).2⟩

/-- **Proposition 4.3** (Compact-extension step via tensor van der Corput):
given a compact extension `B → A` with `Z_∞(S) ≤ A` where `A`-measurable weighted averages converge
a.e. for every `G ∈ C(O.Space, ℂ)`, then `B`-measurable weighted averages converge a.e. (and vanish
whenever some `g_j` is orthogonal to `Z_∞`). -/
theorem prop_4_3_compact_step
    (hPub : PublishedInputs)
    (O : OrbitSpace)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (A B : SubSigma Y) (hComp : IsCompactExtension ν S A B) (hZ : hostKraInfFactor ν S ≤ A.ms)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (hIH : ∀ (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[A.ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L)) :
    (∀ (F : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[B.ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      (∃ j : Fin K, ν[g j | hostKraInfFactor ν S] =ᵐ[ν] 0) →
      ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 0)) ∧
    (∀ (F : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[B.ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L)) := by
  have hPart1 := prop_4_3_part1 hPub O Y ν S hS A B hComp hZ K hK b hb hb0 hIH
  refine ⟨hPart1, fun F g hg => ?_⟩
  let g₀ : Fin K → Y → ℂ := fun i => ν[g i | hostKraInfFactor ν S]
  let g₁ : Fin K → Y → ℂ := fun i => g i - g₀ i
  have hg₀_A : ∀ i, AEStronglyMeasurable[A.ms] (g₀ i) ν ∧ MemLp (g₀ i) ⊤ ν := fun i =>
    ⟨(stronglyMeasurable_condExp.mono hZ).aestronglyMeasurable, (hg i).2.condExp (by simp)⟩
  have hg₀_B : ∀ i, AEStronglyMeasurable[B.ms] (g₀ i) ν ∧ MemLp (g₀ i) ⊤ ν := fun i =>
    ⟨(hg₀_A i).1.mono hComp.2.2.1, (hg₀_A i).2⟩
  have hg₁_B : ∀ i, AEStronglyMeasurable[B.ms] (g₁ i) ν ∧ MemLp (g₁ i) ⊤ ν := fun i =>
    ⟨(hg i).1.sub (hg₀_B i).1, (hg i).2.sub (hg₀_B i).2⟩
  have hg₁_orth : ∀ i, ν[g₁ i | hostKraInfFactor ν S] =ᵐ[ν] 0 := fun i => by
    have hsub := condExp_sub ((hg i).2.integrable (by simp)) ((hg₀_B i).2.integrable (by simp))
      (hostKraInfFactor ν S)
    have htower := condExp_condExp_of_le (le_rfl : hostKraInfFactor ν S ≤ _)
      (hostKraInfFactor_le ν S) (f := g i) (μ := ν)
    filter_upwards [hsub, htower] with y hy1 hy2
    change (ν[g i - g₀ i | hostKraInfFactor ν S]) y = 0
    rw [hy1, Pi.sub_apply]
    dsimp only [g₀]
    rw [hy2, sub_self]
  have hω_conv : ∀ ω : Fin K → Bool, ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K,
          (if ω i then g₁ i else g₀ i) (intIter S (b i * n) y))) atTop (𝓝 L) := by
    intro ω
    by_cases hω0 : ω = fun _ => false
    · subst hω0
      simpa only [Bool.false_eq_true, ↓reduceIte] using hIH F g₀ hg₀_A
    · obtain ⟨j, hj_ne⟩ := Function.ne_iff.mp hω0
      have hωj : ω j = true := by
        cases h : ω j
        · exact absurd h hj_ne
        · rfl
      have h0 := hPart1 F (fun i => if ω i then g₁ i else g₀ i)
        (fun i => by split_ifs <;> [exact hg₁_B i; exact hg₀_B i])
        ⟨j, by simp only [hωj, ↓reduceIte]; exact hg₁_orth j⟩
      filter_upwards [h0] with y hy
      exact ⟨0, hy⟩
  filter_upwards [ae_all_iff.mpr hω_conv] with y hy
  choose L_ω hL_ω using hy
  refine ⟨∑ ω : Fin K → Bool, L_ω ω,
    (tendsto_finset_sum univ fun ω _ => hL_ω ω).congr fun N => ?_⟩
  have hterm : ∀ n : ℕ,
      (∑ ω : Fin K → Bool, F (O.point n) * ∏ i : Fin K,
        (if ω i then g₁ i else g₀ i) (intIter S (b i * n) y)) =
      F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y) := by
    intro n
    rw [← mul_sum]
    congr 1
    have hg_sum : ∀ i : Fin K, g i (intIter S (b i * n) y) =
        ∑ β : Bool, (if β then g₁ i else g₀ i) (intIter S (b i * n) y) := by
      intro i
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, g₁, Pi.sub_apply, sub_add_cancel]
    simp_rw [hg_sum]
    rw [prod_univ_sum, Fintype.piFinset_univ]
  dsimp only [cesaro]
  simp_rw [← mul_sum, ← hterm]
  rw [sum_comm]

/-- **Proposition 4.4** (Limit ordinal stage):
convergence passes from a monotone sequence of factors `F n` to their join `⨆ n, F n`. -/
theorem prop_4_4_limit_stage
    (O : OrbitSpace)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S ν ν)
    (F_seq : ℕ → SubSigma Y) (hMono : ∀ n, (F_seq n).ms ≤ (F_seq (n + 1)).ms)
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (hIH : ∀ (m : ℕ) (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[(F_seq m).ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L)) :
    ∀ (G : C(O.Space, ℂ)) (g : Fin K → Y → ℂ),
      (∀ i, AEStronglyMeasurable[(SubSigma.iSup F_seq).ms] (g i) ν ∧ MemLp (g i) ⊤ ν) →
      ∀ᵐ y ∂ν, ∃ L : ℂ,
        Tendsto (fun N => cesaro N (fun n : ℕ =>
          G (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) :=
  limit_stage_aux O Y ν S hS F_seq hMono K hK b hb hb0 hIH

/-- **Theorem 4.5** (Weighted multilinear convergence on ergodic distal targets):
for any `BasePropA O` orbit, ergodic invertible distal standard system `(Y, ν, S)`, distinct
nonzero speeds `b_1, ..., b_K`, `F ∈ C(O.Space, ℂ)`, and `g_i ∈ L^∞(Y, ν)`, the weighted averages
converge `ν`-a.e. -/
theorem thm_4_5_distal_conv
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hA : BasePropA O)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (hS : Ergodic S ν)
    (hDistal : IsDistalFactor ν S (SubSigma.top Y))
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (F : C(O.Space, ℂ)) (g : Fin K → Y → ℂ) (hg : ∀ i, MemLp (g i) ⊤ ν) :
    ∀ᵐ y ∂ν, ∃ L : ℂ,
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, g i (intIter S (b i * n) y))) atTop (𝓝 L) := by
  -- Immediate 10-line structural induction on `lem_A_2_rel_tower` using Propositions 4.2, 4.3, 4.4!
  let Zinf : SubSigma Y := ⟨hostKraInfFactor ν S, hostKraInfFactor_le ν S⟩
  have hTower : IsDistalOver ν S Zinf (SubSigma.top Y) := lem_A_2_rel_tower ν S hS hDistal
  have hInd : ∀ B : SubSigma Y, IsDistalOver ν S Zinf B →
      Zinf.ms ≤ B.ms ∧
      ∀ (G : C(O.Space, ℂ)) (h : Fin K → Y → ℂ),
        (∀ i, AEStronglyMeasurable[B.ms] (h i) ν ∧ MemLp (h i) ⊤ ν) →
        ∀ᵐ y ∂ν, ∃ L : ℂ,
          Tendsto (fun N => cesaro N (fun n : ℕ =>
            G (O.point n) * ∏ i : Fin K, h i (intIter S (b i * n) y))) atTop (𝓝 L) := by
    intro B hB
    induction hB with
    | base _ =>
      exact ⟨le_rfl, fun G h hh => prop_4_2_base_zinf hPub O hA Y ν S hS K hK b hb hb0 G h hh⟩
    | @compact A B' _ hComp ih =>
      exact ⟨ih.1.trans hComp.2.2.1,
        (prop_4_3_compact_step hPub O Y ν S hS A B' hComp ih.1 K hK b hb hb0 ih.2).2⟩
    | @limit F_seq hMono _ ih =>
      refine ⟨(ih 0).1.trans (le_iSup (fun n => (F_seq n).ms) 0), ?_⟩
      exact prop_4_4_limit_stage O Y ν S hS.toMeasurePreserving F_seq hMono K hK b hb hb0
        (fun m => (ih m).2)
  exact (hInd (SubSigma.top Y) hTower).2 F g (fun i => ⟨(hg i).aestronglyMeasurable, hg i⟩)

end ReturnTimes
