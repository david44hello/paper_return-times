-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Proofs.WeightedDistalReductionBase

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal

/-! #### Section C: Resampling helpers and Proposition 3.6 -/

/-- Integral form of unconditional domination `A.hdom γ` for `[0, 1]`-valued `g`. -/
private theorem aux_hdom_integral (A : AuxSystem) (γ : Fin A.p)
    (E : Set (A.X 0)) (hE : MeasurableSet E)
    (g : A.X γ.succ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∫ y in A.x 0 ⁻¹' E, g (A.x γ.succ y) ∂A.m ≤
      A.C_Y * (A.μ 0 E).toReal * ∫ x, g x ∂(A.μ γ.succ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let S : ℕ → Set (A.X γ.succ) := fun k => {x | ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ g x}
  have hS_m : ∀ k, MeasurableSet (S k) := fun k => measurableSet_le measurable_const hg
  let gn : A.X γ.succ → ℝ := fun x =>
    ((m : ℝ)⁻¹) * ∑ k ∈ Finset.range m, (S k).indicator (fun _ => (1 : ℝ)) x
  have hgn_le : ∀ x, gn x ≤ g x := fun x => by
    dsimp only [gn]
    have hcard : (∑ k ∈ Finset.range m, (S k).indicator (fun _ => (1 : ℝ)) x) =
        (((Finset.range m).filter (fun k => x ∈ S k)).card : ℝ) := by
      rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    set c := ((Finset.range m).filter (fun k => x ∈ S k)).card
    by_cases hc : c = 0
    · simp [hc, hg0 x]
    · have hne : ((Finset.range m).filter (fun k => x ∈ S k)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ id hne
      have hc_le : c ≤ k₀ + 1 := by
        have hsub : (Finset.range m).filter (fun k => x ∈ S k) ⊆ Finset.range (k₀ + 1) :=
          fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax k hk))
        exact (Finset.card_le_card hsub).trans (by simp)
      have hk₀S : ((k₀ + 1 : ℕ) : ℝ) / (m : ℝ) ≤ g x := (Finset.mem_filter.mp hk₀).2
      have h1 : ((m : ℝ)⁻¹) * (c : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc_le) (by positivity)
      exact h1.trans hk₀S
  have hg_le_gn : ∀ x, g x ≤ gn x + 1 / (m : ℝ) := fun x => by
    dsimp only [gn]
    have hcard : (∑ k ∈ Finset.range m, (S k).indicator (fun _ => (1 : ℝ)) x) =
        (((Finset.range m).filter (fun k => x ∈ S k)).card : ℝ) := by
      rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    let fl : ℕ := Nat.floor ((m : ℝ) * g x)
    have hfl_le : fl ≤ m := by
      have : (m : ℝ) * g x ≤ (m : ℝ) := by nlinarith [hg1 x]
      exact Nat.floor_le_of_le (by exact_mod_cast this)
    have hsub : Finset.range fl ⊆ (Finset.range m).filter (fun k => x ∈ S k) := by
      intro k hk
      have hklt : k < fl := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hklt.trans_le hfl_le), ?_⟩
      change ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ g x
      rw [div_le_iff₀ hm_pos, mul_comm]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (fl : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hklt
      exact h1.trans (Nat.floor_le (mul_nonneg hm_pos.le (hg0 x)))
    have hfl_card : fl ≤ ((Finset.range m).filter (fun k => x ∈ S k)).card :=
      (by simp : fl = (Finset.range fl).card) ▸ Finset.card_le_card hsub
    have hlt : (m : ℝ) * g x < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : g x ≤ ((fl : ℝ) + 1) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
    have h3 : ((fl : ℝ) + 1) / (m : ℝ) ≤ ((m : ℝ)⁻¹) *
        (((Finset.range m).filter (fun k => x ∈ S k)).card : ℝ) + 1 / (m : ℝ) := by
      rw [add_div, div_eq_inv_mul]
      have : (fl : ℝ) ≤ (((Finset.range m).filter (fun k => x ∈ S k)).card : ℝ) := by
        exact_mod_cast hfl_card
      have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hm_pos.le)
      linarith
    exact h2.trans h3
  have hgn_m : Measurable gn :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (hS_m k))
  have hgn_b : ∀ x, |gn x| ≤ 1 := fun x => by
    have hnn : 0 ≤ gn x := mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    rw [abs_of_nonneg hnn]; exact (hgn_le x).trans (hg1 x)
  have hdom_gn : ∫ y in A.x 0 ⁻¹' E, gn (A.x γ.succ y) ∂A.m ≤
      A.C_Y * (A.μ 0 E).toReal * ∫ x, gn x ∂(A.μ γ.succ) := by
    have hL : ∫ y in A.x 0 ⁻¹' E, gn (A.x γ.succ y) ∂A.m =
        ((m : ℝ)⁻¹) * ∑ k ∈ Finset.range m,
          ∫ y in A.x 0 ⁻¹' E, (S k).indicator (fun _ => (1 : ℝ)) (A.x γ.succ y) ∂A.m := by
      dsimp only [gn]
      rw [integral_const_mul, integral_finset_sum]
      intro k _
      exact (wdr_integrable_of_abs_le A.m _ ((measurable_const.indicator (hS_m k)).comp (A.hx_mp γ.succ).measurable)
        1 fun y => by by_cases h : A.x γ.succ y ∈ S k <;> simp [h]).integrableOn
    have hR : ∫ x, gn x ∂(A.μ γ.succ) =
        ((m : ℝ)⁻¹) * ∑ k ∈ Finset.range m, ∫ x, (S k).indicator (fun _ => (1 : ℝ)) x ∂(A.μ γ.succ) := by
      dsimp only [gn]
      rw [integral_const_mul, integral_finset_sum]
      intro k _
      exact (integrable_const (1 : ℝ)).indicator (hS_m k)
    rw [hL, hR]
    have hR' : A.C_Y * (A.μ 0 E).toReal * (((m : ℝ)⁻¹) * ∑ k ∈ Finset.range m,
        ∫ x, (S k).indicator (fun _ => (1 : ℝ)) x ∂(A.μ γ.succ)) =
        ((m : ℝ)⁻¹) * ∑ k ∈ Finset.range m,
          A.C_Y * (A.μ 0 E).toReal * ∫ x, (S k).indicator (fun _ => (1 : ℝ)) x ∂(A.μ γ.succ) := by
      rw [← Finset.mul_sum]; ring
    rw [hR']
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr hm_pos.le)
    have h1 : ∫ y in A.x 0 ⁻¹' E, (S k).indicator (fun _ => (1 : ℝ)) (A.x γ.succ y) ∂A.m =
        (A.m (A.x 0 ⁻¹' E ∩ A.x γ.succ ⁻¹' S k)).toReal := by
      rw [← integral_indicator ((A.hx_mp 0).measurable hE)]
      have hind : (A.x 0 ⁻¹' E).indicator (fun y => (S k).indicator (fun _ => (1 : ℝ)) (A.x γ.succ y)) =
          (A.x 0 ⁻¹' E ∩ A.x γ.succ ⁻¹' S k).indicator (fun _ => (1 : ℝ)) := by
        ext y; by_cases h1 : A.x 0 y ∈ E <;> by_cases h2 : A.x γ.succ y ∈ S k <;> simp [h1, h2]
      rw [hind, integral_indicator (((A.hx_mp 0).measurable hE).inter ((A.hx_mp γ.succ).measurable (hS_m k))),
        setIntegral_const, smul_eq_mul, mul_one]; rfl
    have h2 : ∫ x, (S k).indicator (fun _ => (1 : ℝ)) x ∂(A.μ γ.succ) = (A.μ γ.succ (S k)).toReal := by
      rw [integral_indicator (hS_m k), setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [h1, h2]
    exact A.hdom γ E (S k) hE (hS_m k)
  have hstep1 : ∫ y in A.x 0 ⁻¹' E, g (A.x γ.succ y) ∂A.m ≤
      (∫ y in A.x 0 ⁻¹' E, gn (A.x γ.succ y) ∂A.m) + 1 / (m : ℝ) := by
    have hi1 : IntegrableOn (fun y => g (A.x γ.succ y)) (A.x 0 ⁻¹' E) A.m :=
      (wdr_integrable_of_abs_le A.m _ (hg.comp (A.hx_mp γ.succ).measurable) 1
        fun y => by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hg0 _)]; exact hg1 _).integrableOn
    have hi2 : IntegrableOn (fun y => gn (A.x γ.succ y)) (A.x 0 ⁻¹' E) A.m :=
      (wdr_integrable_of_abs_le A.m _ (hgn_m.comp (A.hx_mp γ.succ).measurable) 1
        fun y => hgn_b _).integrableOn
    have hle : ∫ y in A.x 0 ⁻¹' E, g (A.x γ.succ y) ∂A.m ≤
        ∫ y in A.x 0 ⁻¹' E, (gn (A.x γ.succ y) + 1 / (m : ℝ)) ∂A.m :=
      integral_mono hi1 (hi2.add (integrableOn_const (hs := measure_ne_top _ _)))
        fun y => hg_le_gn (A.x γ.succ y)
    rw [integral_add hi2 (integrableOn_const (hs := measure_ne_top _ _)), setIntegral_const,
      smul_eq_mul] at hle
    have hmle : A.m.real (A.x 0 ⁻¹' E) ≤ 1 := by
      change (A.m (A.x 0 ⁻¹' E)).toReal ≤ 1
      have : A.m (A.x 0 ⁻¹' E) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
    have h1m_nn : 0 ≤ 1 / (m : ℝ) := by positivity
    have hprod_le : A.m.real (A.x 0 ⁻¹' E) * (1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      nlinarith
    linarith
  have hstep2 : ∫ x, gn x ∂(A.μ γ.succ) ≤ ∫ x, g x ∂(A.μ γ.succ) :=
    integral_mono (wdr_integrable_of_abs_le _ _ hgn_m 1 hgn_b)
      (wdr_integrable_of_abs_le _ _ hg 1 fun x => by rw [abs_of_nonneg (hg0 x)]; exact hg1 x) hgn_le
  have hCY_nn : 0 ≤ A.C_Y * (A.μ 0 E).toReal := mul_nonneg A.hCY_pos.le ENNReal.toReal_nonneg
  have h1m_lt : 1 / (m : ℝ) < ε := by simpa [m] using hn
  linarith [mul_le_mul_of_nonneg_left hstep2 hCY_nn]

/-- Conditional independence of `x_γ` and `(x_η)_{η ≠ γ}` over `A.P` on an `AuxSystem`. -/
private theorem aux_condExp_x_other (A : AuxSystem) (γ : Fin A.p)
    (fγ : A.X γ.succ → ℝ) (hfγ : Measurable fγ) (hfγ1 : ∀ x, |fγ x| ≤ 1) :
    let G : SubSigma A.Y := A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
      SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))
    A.m[fun y => fγ (A.x γ.succ y) | G.ms] =ᵐ[A.m]
      fun y => ((A.μ γ.succ)[fγ | (A.D γ.succ).ms]) (A.x γ.succ y) := by
  intro G
  let cγ : A.X γ.succ → ℝ := fun x => max (-1) (min 1 (((A.μ γ.succ)[fγ | (A.D γ.succ).ms]) x))
  have hcγ_m : Measurable[(A.D γ.succ).ms] cγ :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcγ_ae : cγ =ᵐ[A.μ γ.succ] (A.μ γ.succ)[fγ | (A.D γ.succ).ms] := by
    filter_upwards [condExp_abs_le_ae (A.μ γ.succ) (A.D γ.succ) fγ hfγ 1 hfγ1] with x hx
    have hle := abs_le.mp hx
    simp [cγ, min_eq_right hle.2, max_eq_right hle.1]
  have hcγ_1 : ∀ x, |cγ x| ≤ 1 := fun x => abs_clamp_le _ _ zero_le_one
  have hf_int : Integrable (fun y => fγ (A.x γ.succ y)) A.m :=
    wdr_integrable_of_abs_le A.m _ (hfγ.comp (A.hx_mp γ.succ).measurable) 1 fun y => hfγ1 _
  have hc_int : Integrable (fun y => cγ (A.x γ.succ y)) A.m :=
    wdr_integrable_of_abs_le A.m _ ((hcγ_m.mono (A.D γ.succ).le le_rfl).comp (A.hx_mp γ.succ).measurable) 1
      fun y => hcγ_1 _
  have hc_P : Measurable[A.P.ms] (fun y => cγ (A.x γ.succ y)) :=
    (hcγ_m.comp (comap_measurable (A.x γ.succ))).mono (A.hD_le_P γ.succ) le_rfl
  let 𝒮 : Set (Set A.Y) := {u | ∃ (S₀ : Set A.Y) (B : ∀ η : {η : Fin A.p // η ≠ γ}, Set (A.X η.1.succ)),
    MeasurableSet[A.P.ms] S₀ ∧ (∀ η, MeasurableSet (B η)) ∧
    u = S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η}
  have h𝒮_pi : IsPiSystem 𝒮 := by
    rintro _ ⟨S₁, B₁, hS₁, hB₁, rfl⟩ _ ⟨S₂, B₂, hS₂, hB₂, rfl⟩ _
    refine ⟨S₁ ∩ S₂, fun η => B₁ η ∩ B₂ η, hS₁.inter hS₂, fun η => (hB₁ η).inter (hB₂ η), ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩; exact ⟨⟨a1, a2⟩, fun η => ⟨b1 η, b2 η⟩⟩
    · rintro ⟨⟨a1, a2⟩, b⟩; exact ⟨⟨a1, fun η => (b η).1⟩, ⟨a2, fun η => (b η).2⟩⟩
  have h𝒮_gen : G.ms = MeasurableSpace.generateFrom 𝒮 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le (fun S₀ hS₀ => MeasurableSpace.measurableSet_generateFrom
          ⟨S₀, fun _ => Set.univ, hS₀, fun _ => MeasurableSet.univ, by simp⟩)
        (iSup_le fun η => ?_)
      rintro _ ⟨B₀, hB₀, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, fun η' => if h : η' = η then h ▸ B₀ else Set.univ, MeasurableSet.univ,
          fun η' => by
            by_cases h : η' = η
            · subst h; simp only [↓reduceDIte]; exact hB₀
            · simp [h], ?_⟩
      ext y; simp only [Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
      constructor
      · intro hy η'
        by_cases h : η' = η
        · subst h; simpa using hy
        · simp [h]
      · intro h; simpa using h η
    · rintro _ ⟨S₀, B, hS₀, hB, rfl⟩
      refine (le_sup_left (a := A.P.ms) S₀ hS₀).inter (MeasurableSet.iInter fun η => ?_)
      exact (le_sup_right (a := A.P.ms)) _
        (le_iSup (fun η' : {η : Fin A.p // η ≠ γ} =>
          (SubSigma.comap (A.x η'.1.succ) (A.hx_mp _).measurable (SubSigma.top _)).ms) η _
          ⟨B η, hB η, rfl⟩)
  have hbasic : ∀ u ∈ 𝒮, ∫ y in u, fγ (A.x γ.succ y) ∂A.m = ∫ y in u, cγ (A.x γ.succ y) ∂A.m := by
    rintro _ ⟨S₀, B, hS₀, hB, rfl⟩
    have hS₀_amb : MeasurableSet S₀ := A.P.le _ hS₀
    have hu_amb : MeasurableSet (S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η) :=
      hS₀_amb.inter (MeasurableSet.iInter fun η => (A.hx_mp η.1.succ).measurable (hB η))
    let φ : ∀ η : Fin A.p, A.X η.succ → ℝ := fun η x =>
      if h : η = γ then fγ (cast (by rw [h]) x) else (B ⟨η, h⟩).indicator (fun _ => (1 : ℝ)) x
    let φ' : ∀ η : Fin A.p, A.X η.succ → ℝ := fun η x =>
      if h : η = γ then cγ (cast (by rw [h]) x) else (B ⟨η, h⟩).indicator (fun _ => (1 : ℝ)) x
    have hφ : ∀ η, Measurable (φ η) ∧ ∀ x, |φ η x| ≤ 1 := fun η => by
      by_cases h : η = γ
      · subst h; simpa [φ] using ⟨hfγ, hfγ1⟩
      · simp only [φ, h, ↓reduceDIte]
        exact ⟨measurable_const.indicator (hB ⟨η, h⟩),
          fun x => by by_cases hx : x ∈ B ⟨η, h⟩ <;> simp [hx]⟩
    have hφ' : ∀ η, Measurable (φ' η) ∧ ∀ x, |φ' η x| ≤ 1 := fun η => by
      by_cases h : η = γ
      · subst h; simpa [φ'] using ⟨hcγ_m.mono (A.D _).le le_rfl, hcγ_1⟩
      · simp only [φ', h, ↓reduceDIte]
        exact ⟨measurable_const.indicator (hB ⟨η, h⟩),
          fun x => by by_cases hx : x ∈ B ⟨η, h⟩ <;> simp [hx]⟩
    have hindL : (S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η).indicator
        (fun y => fγ (A.x γ.succ y)) =
        S₀.indicator (fun y => ∏ η : Fin A.p, φ η (A.x η.succ y)) := by
      ext y
      by_cases hy0 : y ∈ S₀
      · rw [Set.indicator_of_mem hy0]
        by_cases hyB : ∀ η : {η : Fin A.p // η ≠ γ}, A.x η.1.succ y ∈ B η
        · have hyu : y ∈ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
            ⟨hy0, Set.mem_iInter.mpr hyB⟩
          rw [Set.indicator_of_mem hyu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ)]
          have h1 : φ γ (A.x γ.succ y) = fγ (A.x γ.succ y) := by simp [φ]
          have h2 : ∏ η ∈ Finset.univ.erase γ, φ η (A.x η.succ y) = 1 :=
            Finset.prod_eq_one fun η hη => by
              have hne : η ≠ γ := (Finset.mem_erase.mp hη).1
              simp [φ, hne, hyB ⟨η, hne⟩]
          rw [h1, h2, mul_one]
        · push Not at hyB; obtain ⟨η₀, hη₀⟩ := hyB
          have hnot : y ∉ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
            fun h => hη₀ (Set.mem_iInter.mp h.2 η₀)
          rw [Set.indicator_of_notMem hnot]
          refine (Finset.prod_eq_zero (Finset.mem_univ η₀.1) ?_).symm
          simp [φ, η₀.2, hη₀]
      · have hnot : y ∉ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
          fun h => hy0 h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy0]
    have hindR : (S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η).indicator
        (fun y => cγ (A.x γ.succ y)) =
        S₀.indicator (fun y => ∏ η : Fin A.p, φ' η (A.x η.succ y)) := by
      ext y
      by_cases hy0 : y ∈ S₀
      · rw [Set.indicator_of_mem hy0]
        by_cases hyB : ∀ η : {η : Fin A.p // η ≠ γ}, A.x η.1.succ y ∈ B η
        · have hyu : y ∈ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
            ⟨hy0, Set.mem_iInter.mpr hyB⟩
          rw [Set.indicator_of_mem hyu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ)]
          have h1 : φ' γ (A.x γ.succ y) = cγ (A.x γ.succ y) := by simp [φ']
          have h2 : ∏ η ∈ Finset.univ.erase γ, φ' η (A.x η.succ y) = 1 :=
            Finset.prod_eq_one fun η hη => by
              have hne : η ≠ γ := (Finset.mem_erase.mp hη).1
              simp [φ', hne, hyB ⟨η, hne⟩]
          rw [h1, h2, mul_one]
        · push Not at hyB; obtain ⟨η₀, hη₀⟩ := hyB
          have hnot : y ∉ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
            fun h => hη₀ (Set.mem_iInter.mp h.2 η₀)
          rw [Set.indicator_of_notMem hnot]
          refine (Finset.prod_eq_zero (Finset.mem_univ η₀.1) ?_).symm
          simp [φ', η₀.2, hη₀]
      · have hnot : y ∉ S₀ ∩ ⋂ η : {η : Fin A.p // η ≠ γ}, (A.x η.1.succ) ⁻¹' B η :=
          fun h => hy0 h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy0]
    rw [← integral_indicator hu_amb, ← integral_indicator hu_amb, hindL, hindR,
      integral_indicator hS₀_amb, integral_indicator hS₀_amb]
    have hL_int : Integrable (fun y => ∏ η : Fin A.p, φ η (A.x η.succ y)) A.m :=
      wdr_integrable_of_abs_le A.m _
        (Finset.measurable_fun_prod _ fun η _ => (hφ η).1.comp (A.hx_mp η.succ).measurable) 1
        (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun η => φ η (A.x η.succ y)) 1 le_rfl (fun η => (hφ η).2 _)))
    have hR_int : Integrable (fun y => ∏ η : Fin A.p, φ' η (A.x η.succ y)) A.m :=
      wdr_integrable_of_abs_le A.m _
        (Finset.measurable_fun_prod _ fun η _ => (hφ' η).1.comp (A.hx_mp η.succ).measurable) 1
        (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun η => φ' η (A.x η.succ y)) 1 le_rfl (fun η => (hφ' η).2 _)))
    rw [← setIntegral_condExp A.P.le hL_int hS₀, ← setIntegral_condExp A.P.le hR_int hS₀]
    have h1 := A.hlaw1 (fun _ η => φ η) hφ
    have h2 := A.hlaw1 (fun _ η => φ' η) hφ'
    have hce_cγ : (A.μ γ.succ)[φ' γ | (A.D γ.succ).ms] =ᵐ[A.μ γ.succ]
        (A.μ γ.succ)[φ γ | (A.D γ.succ).ms] := by
      have hφγ : φ γ = fγ := funext fun x => by simp [φ]
      have hφ'γ : φ' γ = cγ := funext fun x => by simp [φ']
      rw [hφγ, hφ'γ, condExp_of_stronglyMeasurable (A.D γ.succ).le hcγ_m.stronglyMeasurable
        (wdr_integrable_of_abs_le _ _ (hcγ_m.mono (A.D γ.succ).le le_rfl) 1 hcγ_1)]
      exact hcγ_ae
    have hce_pull := (A.hx_mp γ.succ).quasiMeasurePreserving.ae_eq_comp hce_cγ
    refine setIntegral_congr_ae hS₀_amb ?_
    filter_upwards [h1, h2, hce_pull] with y hy1 hy2 hyγ _
    rw [hy1, hy2]
    refine Finset.prod_congr rfl fun η _ => ?_
    by_cases hη : η = γ
    · subst hη; exact hyγ.symm
    · have heq : φ η = φ' η := funext fun x => by simp [φ, φ', hη]
      rw [heq]
  have huniv : ∫ y, fγ (A.x γ.succ y) ∂A.m = ∫ y, cγ (A.x γ.succ y) ∂A.m := by
    have h := hbasic Set.univ ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
      fun _ => MeasurableSet.univ, by simp⟩
    simpa using h
  have hall : ∀ u : Set A.Y, MeasurableSet[G.ms] u →
      ∫ y in u, fγ (A.x γ.succ y) ∂A.m = ∫ y in u, cγ (A.x γ.succ y) ∂A.m := by
    intro u hu
    induction u, hu using MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi with
    | empty => simp
    | basic u hu => exact hbasic u hu
    | compl u hu ih =>
      have hu_amb : MeasurableSet u := G.le u hu
      have hL := integral_add_compl hu_amb hf_int
      have hR := integral_add_compl hu_amb hc_int
      rw [ih, huniv] at hL
      exact add_left_cancel (hL.trans hR.symm)
    | iUnion fn hdisj hfn ih =>
      have hfn_amb : ∀ n, MeasurableSet (fn n) := fun n => G.le _ (hfn n)
      rw [integral_iUnion hfn_amb hdisj hf_int.integrableOn,
        integral_iUnion hfn_amb hdisj hc_int.integrableOn]
      exact tsum_congr ih
  have hce_cγ := (ae_eq_condExp_of_forall_setIntegral_eq G.le hf_int
    (fun _ _ _ => hc_int.integrableOn) (fun u hu _ => (hall u hu).symm)
    (hc_P.mono (le_sup_left : A.P.ms ≤ G.ms) le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  exact hce_cγ.trans ((A.hx_mp γ.succ).quasiMeasurePreserving.ae_eq_comp hcγ_ae)

/-- Pure finite-sum i.i.d. resampling inequality: for probability weights `p` on a finite type `B`
and `h : B → [0, 1]`, `E[(h(b) - max_{k < r} h(c_k))_+] ≤ 1 / (r + 1)`. -/
private theorem finite_iid_max_gap {B : Type*} [Fintype B] [DecidableEq B]
    (r : ℕ) (hr : 1 ≤ r) (p : B → ℝ) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∑ b : B, p b = 1)
    (h : B → ℝ) (hh0 : ∀ b, 0 ≤ h b) (hh1 : ∀ b, h b ≤ 1) :
    ∑ b : B, ∑ c : Fin r → B, p b * (∏ k : Fin r, p (c k)) *
      max (h b - Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) (fun k => h (c k))) 0 ≤
      1 / ((r : ℝ) + 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hne_r : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  have hne_erase : ∀ i : Fin (r + 1), (Finset.univ.erase i : Finset (Fin (r + 1))).Nonempty := by
    intro i
    by_cases hi : i = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; rw [hi] at h; simp at h, Finset.mem_univ _⟩⟩
    · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
  let S : ℝ := ∑ b : B, ∑ c : Fin r → B, p b * (∏ k : Fin r, p (c k)) *
    max (h b - Finset.univ.sup' hne_r (fun k => h (c k))) 0
  change S ≤ 1 / ((r : ℝ) + 1)
  -- Reindex `(b, c)` to `d : Fin (r + 1) → B` via `Fin.cons`
  let eCons : B × (Fin r → B) ≃ (Fin (r + 1) → B) :=
    { toFun := fun ⟨b, c⟩ => Fin.cons b c
      invFun := fun d => (d 0, fun k => d k.succ)
      left_inv := fun ⟨b, c⟩ => by ext <;> simp
      right_inv := fun d => by ext j; refine Fin.cases (by simp) (fun k => by simp) j }
  have hS_d : S = ∑ d : Fin (r + 1) → B, (∏ j : Fin (r + 1), p (d j)) *
      max (h (d 0) - (Finset.univ.erase (0 : Fin (r + 1))).sup' (hne_erase 0) (fun j => h (d j))) 0 := by
    dsimp only [S]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eCons _ _ fun bc => ?_
    rcases bc with ⟨b, c⟩
    have hcons0 : eCons (b, c) 0 = b := by simp [eCons]
    have hconsS : ∀ k : Fin r, eCons (b, c) k.succ = c k := fun k => by simp [eCons]
    have hprod : ∏ j : Fin (r + 1), p (eCons (b, c) j) = p b * ∏ k : Fin r, p (c k) := by
      rw [Fin.prod_univ_succ]; simp [hcons0, hconsS]
    have hsup : (Finset.univ.erase (0 : Fin (r + 1))).sup' (hne_erase 0) (fun j => h (eCons (b, c) j)) =
        Finset.univ.sup' hne_r (fun k => h (c k)) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        rw [hconsS k]
        exact Finset.le_sup' (fun k => h (c k)) (Finset.mem_univ k)
      · refine Finset.sup'_le _ _ fun k _ => ?_
        rw [← hconsS k]
        exact Finset.le_sup' (fun j => h (eCons (b, c) j))
          (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩)
    rw [hprod, hcons0, hsup]
  -- By permutation symmetry, every index `i : Fin (r + 1)` gives the same sum `S`.
  have hS_i : ∀ i : Fin (r + 1), S = ∑ d : Fin (r + 1) → B, (∏ j : Fin (r + 1), p (d j)) *
      max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0 := by
    intro i
    rw [hS_d]
    let e : (Fin (r + 1) → B) ≃ (Fin (r + 1) → B) :=
      Equiv.piCongrLeft' (fun _ => B) (Equiv.swap (0 : Fin (r + 1)) i)
    refine Fintype.sum_equiv e _ _ fun d => ?_
    have he_apply : ∀ j : Fin (r + 1), e d j = d (Equiv.swap (0 : Fin (r + 1)) i j) := fun j => by
      simp [e, Equiv.piCongrLeft']
    have hprod : ∏ j : Fin (r + 1), p (d j) = ∏ j : Fin (r + 1), p (e d j) := by
      simp_rw [he_apply]
      exact (Equiv.prod_comp (Equiv.swap (0 : Fin (r + 1)) i) fun j => p (d j)).symm
    have h0 : e d i = d 0 := by rw [he_apply]; simp
    have hsup : (Finset.univ.erase (0 : Fin (r + 1))).sup' (hne_erase 0) (fun j => h (d j)) =
        (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (e d j)) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hmem : Equiv.swap (0 : Fin (r + 1)) i j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨by intro h; exact hj0 (by simpa using congrArg (Equiv.swap 0 i) h),
            Finset.mem_univ _⟩
        have hval : h (e d (Equiv.swap (0 : Fin (r + 1)) i j)) = h (d j) := by
          rw [he_apply, Equiv.swap_apply_self]
        rw [← hval]
        exact Finset.le_sup' (fun k => h (e d k)) hmem
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hmem : Equiv.swap (0 : Fin (r + 1)) i j ∈ Finset.univ.erase (0 : Fin (r + 1)) :=
          Finset.mem_erase.mpr ⟨by intro h; exact hji (by simpa using congrArg (Equiv.swap 0 i) h),
            Finset.mem_univ _⟩
        rw [he_apply]
        exact Finset.le_sup' (fun k => h (d k)) hmem
    rw [hprod, h0, hsup]
  -- Pointwise for each `d`, at most one coordinate strictly exceeds all others.
  have hpt : ∀ d : Fin (r + 1) → B,
      ∑ i : Fin (r + 1), max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0 ≤ 1 := by
    intro d
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (r + 1)))
      (fun i => h (d i)) ⟨0, Finset.mem_univ 0⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i₀ ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
      have hle : h (d i) ≤ (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j)) :=
        (hi₀_max i (Finset.mem_univ i)).trans
          (Finset.le_sup' (fun j => h (d j)) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
      exact max_eq_right (sub_nonpos.mpr hle)
    rw [hrest, add_zero]
    have hsup_nn : 0 ≤ (Finset.univ.erase i₀).sup' (hne_erase i₀) (fun j => h (d j)) := by
      obtain ⟨j₀, hj₀⟩ := hne_erase i₀
      exact (hh0 (d j₀)).trans (Finset.le_sup' (fun j => h (d j)) hj₀)
    exact max_le (by linarith [hh1 (d i₀)]) zero_le_one
  have hsum_all : ((r : ℝ) + 1) * S ≤ 1 := by
    have h1 : ((r : ℝ) + 1) * S = ∑ i : Fin (r + 1),
        ∑ d : Fin (r + 1) → B, (∏ j : Fin (r + 1), p (d j)) *
          max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0 := by
      simp_rw [← hS_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    rw [h1, Finset.sum_comm]
    calc ∑ d : Fin (r + 1) → B, ∑ i : Fin (r + 1), (∏ j : Fin (r + 1), p (d j)) *
            max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0
          = ∑ d : Fin (r + 1) → B, (∏ j : Fin (r + 1), p (d j)) *
              ∑ i : Fin (r + 1), max (h (d i) - (Finset.univ.erase i).sup' (hne_erase i) (fun j => h (d j))) 0 := by
            refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ d : Fin (r + 1) → B, (∏ j : Fin (r + 1), p (d j)) * 1 := by
            refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hpt d)
              (Finset.prod_nonneg fun j _ => hp0 _)
      _ = 1 := by
            simp_rw [mul_one]
            rw [← Fintype.prod_sum (fun (_ : Fin (r + 1)) (b : B) => p b)]
            simp [hp1]
  exact (le_div_iff₀ hr_pos).mpr (by linarith)

/-- Single-`N` resampling bound for Proposition 3.6 using finite grid discretization (no kernels!). -/
private theorem resampling_single_N (A : AuxSystem) (γ : Fin A.p)
    (N : ℕ) (hN : 1 ≤ N)
    (E : Set (A.X 0)) (hE : MeasurableSet E)
    (u : ℕ → A.X γ.succ → ℝ) (hu_m : ∀ n, Measurable (u n)) (hu1 : ∀ n x, |u n x| ≤ 1)
    (v : ℕ → A.Y → ℝ)
    (hv_m : ∀ n, Measurable[(A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
      SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))).ms] (v n))
    (hv1 : ∀ n y, |v n y| ≤ 1)
    (r : ℕ) (hr : 1 ≤ r)
    (CN : A.X γ.succ → ℝ) (hCN_m : Measurable[(A.D γ.succ).ms] CN)
    (hCN0 : ∀ x, 0 ≤ CN x) (hCN1 : ∀ x, CN x ≤ 1)
    (hCN_bd : ∀ (a : Fin r → Fin N → ℝ), (∀ k n, |a k n| ≤ 1) →
      ∀ᵐ x ∂(A.μ γ.succ),
        ((A.μ γ.succ)[fun x' => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
          (fun k => |(N : ℝ)⁻¹ * ∑ n : Fin N, a k n * u n.val x'|) | (A.D γ.succ).ms]) x ≤ CN x) :
    ∫ y in A.x 0 ⁻¹' E, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m ≤
      A.C_Y * (A.μ 0 E).toReal * (∫ x, CN x ∂(A.μ γ.succ)) + 1 / ((r : ℝ) + 1) := by
  let G : SubSigma A.Y := A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
    SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))
  have hne_r : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  let M : ℕ := m₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let gridVal : Fin (2 * M + 1) → ℝ := fun k => -1 + (k.val : ℝ) / (M : ℝ)
  have hgrid1 : ∀ k, |gridVal k| ≤ 1 := fun k => by
    dsimp only [gridVal]
    have hk : (k.val : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have h0 : 0 ≤ (k.val : ℝ) / (M : ℝ) := by positivity
    have h2 : (k.val : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  let roundGrid : ℝ → Fin (2 * M + 1) := fun t =>
    ⟨min (2 * M) (Int.toNat ⌊(t + 1) * (M : ℝ)⌋), by omega⟩
  have hround_err : ∀ t : ℝ, |t| ≤ 1 → |t - gridVal (roundGrid t)| ≤ 1 / (M : ℝ) := fun t ht => by
    have ht1 : 0 ≤ (t + 1) * (M : ℝ) := mul_nonneg (by linarith [(abs_le.mp ht).1]) hM_pos.le
    have ht2 : (t + 1) * (M : ℝ) ≤ 2 * (M : ℝ) := by nlinarith [(abs_le.mp ht).2]
    have hfl_nn : 0 ≤ ⌊(t + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr ht1
    have hfl_le : Int.toNat ⌊(t + 1) * (M : ℝ)⌋ ≤ 2 * M := by
      have hfl_lt : ⌊(t + 1) * (M : ℝ)⌋ ≤ (2 * M : ℤ) :=
        Int.floor_le_iff.mpr (by push_cast; linarith)
      omega
    have hval : (roundGrid t).val = Int.toNat ⌊(t + 1) * (M : ℝ)⌋ := min_eq_right hfl_le
    have hcast : ((roundGrid t).val : ℝ) = (⌊(t + 1) * (M : ℝ)⌋ : ℝ) := by
      rw [hval]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hlo : (⌊(t + 1) * (M : ℝ)⌋ : ℝ) ≤ (t + 1) * (M : ℝ) := Int.floor_le _
    have hhi : (t + 1) * (M : ℝ) < (⌊(t + 1) * (M : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [gridVal]; rw [hcast]
    have hdiff : t - (-1 + (⌊(t + 1) * (M : ℝ)⌋ : ℝ) / (M : ℝ)) =
        ((t + 1) * (M : ℝ) - (⌊(t + 1) * (M : ℝ)⌋ : ℝ)) / (M : ℝ) := by field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hM_pos, abs_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
  let B := Fin N → Fin (2 * M + 1)
  let β : A.Y → B := fun y n => roundGrid (v n.val y)
  have hβ_pre : ∀ b : B, MeasurableSet[G.ms] (β ⁻¹' {b}) := fun b => by
    have heq : β ⁻¹' {b} = ⋂ n : Fin N, {y | roundGrid (v n.val y) = b n} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq, β]
      exact ⟨fun h n => congrFun h n, fun h => funext h⟩
    rw [heq]
    refine MeasurableSet.iInter fun n => ?_
    have hrg_val : Measurable (fun t : ℝ => min (2 * M) (Int.toNat ⌊(t + 1) * (M : ℝ)⌋)) :=
      (measurable_of_countable (f := fun z : ℤ => min (2 * M) (Int.toNat z))).comp
        (Int.measurable_floor.comp ((measurable_id.add measurable_const).mul measurable_const))
    have hset : {y | roundGrid (v n.val y) = b n} =
        (fun y => v n.val y) ⁻¹' ((fun t : ℝ => min (2 * M) (Int.toNat ⌊(t + 1) * (M : ℝ)⌋)) ⁻¹' {(b n).val}) := by
      ext y; simp [roundGrid, Fin.ext_iff]
    rw [hset]
    exact hv_m n.val (hrg_val (measurableSet_singleton (b n).val))
  let p_b : B → A.Y → ℝ := fun b y =>
    max 0 (min 1 (A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] y))
  have hp_m : ∀ b, Measurable[A.P.ms] (p_b b) := fun b =>
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hp0 : ∀ b y, 0 ≤ p_b b y := fun b y => le_max_left _ _
  have hp1_le : ∀ b y, p_b b y ≤ 1 := fun b y => max_le zero_le_one (min_le_left _ _)
  have hp_ae : ∀ b, p_b b =ᵐ[A.m] A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] := fun b => by
    have h0 : (0 : A.Y → ℝ) ≤ᵐ[A.m] A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] :=
      condExp_nonneg (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
    have h1 := condExp_abs_le_ae A.m A.P ((β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator (G.le _ (hβ_pre b))) 1
      (fun y => by by_cases hy : y ∈ β ⁻¹' {b} <;> simp [hy])
    filter_upwards [h0, h1] with y hy0 hy1
    have hy0' : 0 ≤ A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] y := hy0
    have hy1' : A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] y ≤ 1 := (abs_le.mp hy1).2
    simp [p_b, min_eq_right hy1', max_eq_right hy0']
  have hp_sum : ∀ᵐ y ∂A.m, ∑ b : B, p_b b y = 1 := by
    have hsum_ind : (∑ b : B, (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ))) = fun _ => (1 : ℝ) := by
      funext y; rw [Finset.sum_apply]
      rw [Finset.sum_eq_single (β y)]
      · simp
      · intro b _ hne; simp [Set.indicator_of_notMem, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hce_sum := condExp_finset_sum (μ := A.m) (m := A.P.ms) (s := Finset.univ)
      (fun b _ => (integrable_const (1 : ℝ)).indicator (G.le _ (hβ_pre b)))
    rw [hsum_ind, condExp_const A.P.le (1 : ℝ)] at hce_sum
    filter_upwards [hce_sum, ae_all_iff.mpr hp_ae] with y hy_sum hy_p
    have : ∑ b : B, p_b b y = ∑ b : B, A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] y :=
      Finset.sum_congr rfl fun b _ => hy_p b
    rw [this]; simpa [Finset.sum_apply] using hy_sum.symm
  let H_b : B → A.X γ.succ → ℝ := fun b x =>
    |(N : ℝ)⁻¹ * ∑ n : Fin N, gridVal (b n) * u n.val x|
  have hH_m : ∀ b, Measurable (H_b b) := fun b =>
    (measurable_const.mul (Finset.measurable_fun_sum _ fun n _ => measurable_const.mul (hu_m n.val))).abs
  have hH0 : ∀ b x, 0 ≤ H_b b x := fun _ _ => abs_nonneg _
  have hH1 : ∀ b x, H_b b x ≤ 1 := fun b x => by
    dsimp only [H_b]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum : |∑ n : Fin N, gridVal (b n) * u n.val x| ≤ (N : ℝ) := by
      calc |∑ n : Fin N, gridVal (b n) * u n.val x|
            ≤ ∑ n : Fin N, |gridVal (b n) * u n.val x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              rw [abs_mul]; exact (mul_le_mul (hgrid1 _) (hu1 _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * |∑ n : Fin N, gridVal (b n) * u n.val x| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  let M_c : (Fin r → B) → A.X γ.succ → ℝ := fun c x =>
    Finset.univ.sup' hne_r (fun k => H_b (c k) x)
  have hM_m : ∀ c, Measurable (M_c c) := fun c => by
    have hfun : M_c c = (Finset.univ.sup' hne_r fun k => H_b (c k)) := by
      ext x; simp [M_c]
    rw [hfun]
    exact Finset.measurable_sup' hne_r fun k _ => hH_m (c k)
  have hM0 : ∀ c x, 0 ≤ M_c c x := fun c x =>
    (hH0 (c ⟨0, hr⟩) x).trans (Finset.le_sup' (fun k => H_b (c k) x) (Finset.mem_univ _))
  have hM1 : ∀ c x, M_c c x ≤ 1 := fun c x =>
    Finset.sup'_le _ _ fun k _ => hH1 (c k) x
  let W_c : (Fin r → B) → A.Y → ℝ := fun c y => ∏ k : Fin r, p_b (c k) y
  have hW_m : ∀ c, Measurable[A.P.ms] (W_c c) := fun c =>
    Finset.measurable_fun_prod _ fun k _ => hp_m (c k)
  have hW0 : ∀ c y, 0 ≤ W_c c y := fun c y => Finset.prod_nonneg fun k _ => hp0 _ _
  have hW1 : ∀ c y, W_c c y ≤ 1 := fun c y => by
    have := abs_prod_le_pow Finset.univ (fun k => p_b (c k) y) 1 le_rfl
      fun k => by rw [abs_of_nonneg (hp0 _ _)]; exact hp1_le _ _
    rw [abs_of_nonneg (hW0 c y)] at this; simpa using this
  have hW_sum : ∀ᵐ y ∂A.m, ∑ c : Fin r → B, W_c c y = 1 := by
    filter_upwards [hp_sum] with y hy
    dsimp only [W_c]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : B) => p_b b y)]
    simp [hy]
  -- Rounding error on the cesaro average
  have herr : ∀ y : A.Y,
      |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ≤ H_b (β y) (A.x γ.succ y) + 1 / (M : ℝ) := by
    intro y
    have hces : cesaro N (fun n => u n (A.x γ.succ y) * v n y) =
        (N : ℝ)⁻¹ * ∑ n : Fin N, v n.val y * u n.val (A.x γ.succ y) := by
      unfold cesaro
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun n => u n (A.x γ.succ y) * v n y)]
      exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    rw [hces]
    have hdiff : |(N : ℝ)⁻¹ * ∑ n : Fin N, v n.val y * u n.val (A.x γ.succ y) -
        (N : ℝ)⁻¹ * ∑ n : Fin N, gridVal (β y n) * u n.val (A.x γ.succ y)| ≤ 1 / (M : ℝ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc (N : ℝ)⁻¹ * |∑ n : Fin N, (v n.val y * u n.val (A.x γ.succ y) -
              gridVal (β y n) * u n.val (A.x γ.succ y))|
            ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, |v n.val y * u n.val (A.x γ.succ y) -
              gridVal (β y n) * u n.val (A.x γ.succ y)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (1 / (M : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (inv_nonneg.mpr hN_pos.le)
              rw [← sub_mul, abs_mul]
              exact (mul_le_mul (hround_err _ (hv1 n.val y)) (hu1 n.val _) (abs_nonneg _)
                (by positivity)).trans (by simp)
        _ = 1 / (M : ℝ) := by simp [hN_pos.ne']
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ)⁻¹ * ∑ n : Fin N, v n.val y * u n.val (A.x γ.succ y))
      ((N : ℝ)⁻¹ * ∑ n : Fin N, gridVal (β y n) * u n.val (A.x γ.succ y))
    linarith [hdiff, htri]
  -- Main decomposition for the discretized average:
  -- `1_E * H_b(β y, x_γ y) ≤ ∑_c W_c(y) * (1_E * M_c(x_γ y)) + ∑_c W_c(y) * max (H_b(β y, x_γ y) - M_c(x_γ y)) 0`
  have h1_bound : ∑ c : Fin r → B,
      ∫ y, W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) ∂A.m ≤
      A.C_Y * (A.μ 0 E).toReal * ∫ x, CN x ∂(A.μ γ.succ) := by
    have hterm : ∀ c : Fin r → B,
        ∫ y, W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) ∂A.m ≤
        ∫ y, W_c c y * (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y * CN (A.x γ.succ y)) ∂A.m := by
      intro c
      have hprod_int : Integrable (fun y => (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y *
          M_c c (A.x γ.succ y)) A.m :=
        wdr_integrable_of_abs_le A.m _ ((measurable_const.indicator ((A.hx_mp 0).measurable hE)).mul
          ((hM_m c).comp (A.hx_mp γ.succ).measurable)) 1 fun y => by
            rw [abs_mul, abs_of_nonneg (hM0 c _)]
            have h1 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases h : A.x 0 y ∈ E <;> simp [h]
            exact (mul_le_mul h1 (hM1 c _) (hM0 c _) zero_le_one).trans (by norm_num)
      have hWprod_int : Integrable (fun y => W_c c y *
          ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y))) A.m :=
        wdr_integrable_of_abs_le A.m _ (((hW_m c).mono A.P.le le_rfl).mul
          ((measurable_const.indicator ((A.hx_mp 0).measurable hE)).mul
            ((hM_m c).comp (A.hx_mp γ.succ).measurable))) 1 fun y => by
            have h1 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases h : A.x 0 y ∈ E <;> simp [h]
            have h2 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg (hM0 c _)]
              exact (mul_le_mul h1 (hM1 c _) (hM0 c _) zero_le_one).trans (by norm_num)
            rw [abs_mul, abs_of_nonneg (hW0 c y)]
            exact (mul_le_mul (hW1 c y) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hce_pull := condExp_mul_of_stronglyMeasurable_left (m := A.P.ms)
        (hW_m c).stronglyMeasurable hWprod_int hprod_int
      have hlaw0γ := A.hlaw0γ γ (E.indicator fun _ => (1 : ℝ)) (M_c c)
        (measurable_const.indicator hE) (fun x => by by_cases hx : x ∈ E <;> simp [hx])
        (hM_m c) (fun x => by rw [abs_of_nonneg (hM0 c x)]; exact hM1 c x)
      have hlaw0 := A.hlaw0 (E.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hE)
        (fun x => by by_cases hx : x ∈ E <;> simp [hx])
      have hCN_c := (A.hx_mp γ.succ).quasiMeasurePreserving.ae (p := fun x =>
        ((A.μ γ.succ)[M_c c | (A.D γ.succ).ms]) x ≤ CN x)
        (hCN_bd (fun k n => gridVal (c k n)) (fun k n => hgrid1 _))
      have hE_nn : (0 : A.Y → ℝ) ≤ᵐ[A.m] A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] :=
        condExp_nonneg (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
      have hE_pt : ∀ y, E.indicator (fun _ => (1 : ℝ)) (A.x 0 y) =
          (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y := fun y => by
        by_cases h : A.x 0 y ∈ E <;> simp [h]
      simp_rw [hE_pt] at hlaw0 hlaw0γ
      have hRHS_int : Integrable (fun y => W_c c y *
          (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y * CN (A.x γ.succ y))) A.m := by
        have h1 : MemLp (fun y => W_c c y * CN (A.x γ.succ y)) 2 A.m :=
          wdr_memLp_two_of_top (memLp_top_of_bound (((hW_m c).mono A.P.le le_rfl).mul
            ((hCN_m.mono (A.D γ.succ).le le_rfl).comp (A.hx_mp γ.succ).measurable)).aestronglyMeasurable
            1 (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 c y), abs_of_nonneg (hCN0 _)]
              exact (mul_le_mul (hW1 c y) (hCN1 _) (hCN0 _) zero_le_one).trans (by norm_num)))
        have h2 : MemLp (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms]) 2 A.m :=
          (wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator ((A.hx_mp 0).measurable hE)).aestronglyMeasurable
            1 (ae_of_all _ fun y => by by_cases h : A.x 0 y ∈ E <;> simp [h]))).condExp one_le_two
        exact (h1.integrable_mul h2).congr (ae_of_all _ fun y => by dsimp only [Pi.mul_apply]; ring)
      have hWmul_eq : (fun y => W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y))) =
          (W_c c) * (fun y => (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) := rfl
      rw [← integral_condExp A.P.le (f := fun y => W_c c y *
          ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y))),
        hWmul_eq, integral_congr_ae hce_pull]
      refine integral_mono_ae (integrable_condExp.congr hce_pull) hRHS_int ?_
      filter_upwards [hlaw0γ, hlaw0, hCN_c, hE_nn] with y hy0γ hy0 hyCN hyE
      change W_c c y * A.m[fun y' => (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y' *
          M_c c (A.x γ.succ y') | A.P.ms] y ≤ _
      rw [hy0γ, ← hy0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyCN hyE) (hW0 c y)
    calc ∑ c : Fin r → B, ∫ y, W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) ∂A.m
          ≤ ∑ c : Fin r → B, ∫ y, W_c c y *
              (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y * CN (A.x γ.succ y)) ∂A.m :=
            Finset.sum_le_sum fun c _ => hterm c
      _ = ∫ y, (∑ c : Fin r → B, W_c c y) *
              (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y * CN (A.x γ.succ y)) ∂A.m := by
            rw [← integral_finsetSum]
            · exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [Finset.sum_mul])
            · intro c _
              have h1 : MemLp (fun y => W_c c y * CN (A.x γ.succ y)) 2 A.m :=
                wdr_memLp_two_of_top (memLp_top_of_bound (((hW_m c).mono A.P.le le_rfl).mul
                  ((hCN_m.mono (A.D γ.succ).le le_rfl).comp (A.hx_mp γ.succ).measurable)).aestronglyMeasurable
                  1 (ae_of_all _ fun y => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 c y), abs_of_nonneg (hCN0 _)]
                    exact (mul_le_mul (hW1 c y) (hCN1 _) (hCN0 _) zero_le_one).trans (by norm_num)))
              have h2 : MemLp (A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms]) 2 A.m :=
                (wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator ((A.hx_mp 0).measurable hE)).aestronglyMeasurable
                  1 (ae_of_all _ fun y => by by_cases h : A.x 0 y ∈ E <;> simp [h]))).condExp one_le_two
              exact (h1.integrable_mul h2).congr (ae_of_all _ fun y => by dsimp only [Pi.mul_apply]; ring)
      _ = ∫ y, A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y * CN (A.x γ.succ y) ∂A.m := by
            refine integral_congr_ae (hW_sum.mono fun y hy => by dsimp only; rw [hy, one_mul])
      _ = ∫ y in A.x 0 ⁻¹' E, CN (A.x γ.succ y) ∂A.m := by
            have hCN_P : Measurable[A.P.ms] (fun y => CN (A.x γ.succ y)) :=
              (hCN_m.comp (comap_measurable (A.x γ.succ))).mono (A.hD_le_P γ.succ) le_rfl
            have hmul_int : Integrable ((fun y => CN (A.x γ.succ y)) *
                (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ))) A.m :=
              wdr_integrable_of_abs_le A.m _ ((hCN_P.mono A.P.le le_rfl).mul
                (measurable_const.indicator ((A.hx_mp 0).measurable hE))) 1 fun y => by
                dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (hCN0 _)]
                have h1 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
                  by_cases h : A.x 0 y ∈ E <;> simp [h]
                exact (mul_le_mul (hCN1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
            have hce := condExp_mul_of_stronglyMeasurable_left (m := A.P.ms)
              hCN_P.stronglyMeasurable hmul_int ((integrable_const (1 : ℝ)).indicator ((A.hx_mp 0).measurable hE))
            have hcomm : ∫ y, A.m[(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) | A.P.ms] y *
                CN (A.x γ.succ y) ∂A.m =
                ∫ y, ((fun y' => CN (A.x γ.succ y')) * (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ))) y ∂A.m := by
              rw [← integral_condExp A.P.le (f := (fun y' => CN (A.x γ.succ y')) *
                (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ))), integral_congr_ae hce]
              exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [Pi.mul_apply]; ring)
            rw [hcomm, ← integral_indicator ((A.hx_mp 0).measurable hE)]
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only [Pi.mul_apply]
            by_cases h : A.x 0 y ∈ E <;> simp [h]
      _ ≤ A.C_Y * (A.μ 0 E).toReal * ∫ x, CN x ∂(A.μ γ.succ) :=
            aux_hdom_integral A γ E hE CN (hCN_m.mono (A.D γ.succ).le le_rfl) hCN0 hCN1
  -- Second term bound via `aux_condExp_x_other` + `finite_iid_max_gap`!
  have h2_bound : ∑ c : Fin r → B,
      ∫ y, W_c c y * max (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 ∂A.m ≤
      1 / ((r : ℝ) + 1) := by
    have hsplit : ∀ c : Fin r → B,
        ∫ y, W_c c y * max (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 ∂A.m =
        ∑ b : B, ∫ y, W_c c y * ((β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y *
          max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) ∂A.m := by
      intro c
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [Finset.sum_eq_single (β y)]
        · simp
        · intro b _ hne; simp [Set.indicator_of_notMem, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _
        exact wdr_integrable_of_abs_le A.m _ (((hW_m c).mono A.P.le le_rfl).mul
          ((measurable_const.indicator (G.le _ (hβ_pre b))).mul
            ((((hH_m b).sub (hM_m c)).max measurable_const).comp (A.hx_mp γ.succ).measurable))) 1 fun y => by
            have hgap0 : 0 ≤ max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 := le_max_right _ _
            have hgap1 : max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 ≤ 1 :=
              max_le (by linarith [hH1 b (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one
            have hind : |(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases h : β y = b <;> simp [h]
            have h2 : |(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y *
                max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hgap0]
              exact (mul_le_mul hind hgap1 hgap0 zero_le_one).trans (by norm_num)
            rw [abs_mul, abs_of_nonneg (hW0 c y)]
            exact (mul_le_mul (hW1 c y) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hindep_bc : ∀ (b : B) (c : Fin r → B),
        ∫ y, W_c c y * ((β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y *
          max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) ∂A.m =
        ∫ y, p_b b y * W_c c y *
          ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m := by
      intro b c
      let gap : A.X γ.succ → ℝ := fun x => max (H_b b x - M_c c x) 0
      have hgap_m : Measurable gap := ((hH_m b).sub (hM_m c)).max measurable_const
      have hgap0 : ∀ x, 0 ≤ gap x := fun _ => le_max_right _ _
      have hgap1 : ∀ x, |gap x| ≤ 1 := fun x => by
        rw [abs_of_nonneg (hgap0 x)]; exact max_le (by linarith [hH1 b x, hM0 c x]) zero_le_one
      have hceG := aux_condExp_x_other A γ gap hgap_m hgap1
      have hW_ind_G : Measurable[G.ms] (fun y => W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) :=
        ((hW_m c).mono le_sup_left le_rfl).mul (measurable_const.indicator (hβ_pre b))
      have hstep1_int : Integrable ((fun y => W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) *
          (fun y => gap (A.x γ.succ y))) A.m :=
        wdr_integrable_of_abs_le A.m _ ((hW_ind_G.mono G.le le_rfl).mul
          (hgap_m.comp (A.hx_mp γ.succ).measurable)) 1 fun y => by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [abs_mul, abs_mul, abs_of_nonneg (hW0 c y)]
            have hind : |(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases h : β y = b <;> simp [h]
            exact (mul_le_mul ((mul_le_mul (hW1 c y) hind (abs_nonneg _) zero_le_one).trans (by norm_num))
              (hgap1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hce_mulG := condExp_mul_of_stronglyMeasurable_left (m := G.ms)
        hW_ind_G.stronglyMeasurable hstep1_int
        (wdr_integrable_of_abs_le A.m _ (hgap_m.comp (A.hx_mp γ.succ).measurable) 1 fun y => hgap1 _)
      have h1 : ∫ y, W_c c y * ((β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y * gap (A.x γ.succ y)) ∂A.m =
          ∫ y, (W_c c y * ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
            (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y ∂A.m := by
        have hassoc : (fun y => W_c c y * ((β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y * gap (A.x γ.succ y))) =
            (fun y => W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) * (fun y => gap (A.x γ.succ y)) :=
          funext fun y => by dsimp only [Pi.mul_apply]; ring
        rw [hassoc, ← integral_condExp G.le (f := (fun y => W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) *
            (fun y => gap (A.x γ.succ y))), integral_congr_ae hce_mulG]
        refine integral_congr_ae (hceG.mono fun y hy => ?_)
        change (W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) * A.m[fun y' => gap (A.x γ.succ y') | G.ms] y = _
        rw [hy]; ring
      rw [h1]
      have hce_gap_P : Measurable[A.P.ms] (fun y => W_c c y *
          ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) :=
        (hW_m c).mul ((stronglyMeasurable_condExp.measurable.comp (comap_measurable (A.x γ.succ))).mono
          (A.hD_le_P γ.succ) le_rfl)
      have hce_gap_int : Integrable ((fun y => W_c c y *
          ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
          (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ))) A.m := by
        have hgap2 : MemLp (fun y => ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) 2 A.m :=
          ((wdr_memLp_two_of_top (memLp_top_of_bound hgap_m.aestronglyMeasurable 1
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgap1 x))).condExp one_le_two).comp_measurePreserving
            (A.hx_mp γ.succ)
        have hother2 : MemLp (fun y => W_c c y * (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) 2 A.m :=
          wdr_memLp_two_of_top (memLp_top_of_bound (hW_ind_G.mono G.le le_rfl).aestronglyMeasurable 1
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 c y)]
              have hind : |(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
                by_cases h : β y = b <;> simp [h]
              exact (mul_le_mul (hW1 c y) hind (abs_nonneg _) zero_le_one).trans (by norm_num)))
        exact (hgap2.integrable_mul hother2).congr (ae_of_all _ fun y => by dsimp only [Pi.mul_apply]; ring)
      have hce_mulP := condExp_mul_of_stronglyMeasurable_left (m := A.P.ms)
        hce_gap_P.stronglyMeasurable hce_gap_int
        ((integrable_const (1 : ℝ)).indicator (G.le _ (hβ_pre b)))
      have hpi_eq : (fun y => (W_c c y * ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
          (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y) =
          (fun y => W_c c y * ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
            (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) := rfl
      rw [hpi_eq, ← integral_condExp A.P.le (f := (fun y => W_c c y *
          ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
          (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ))), integral_congr_ae hce_mulP]
      refine integral_congr_ae ((hp_ae b).mono fun y hy => ?_)
      change (W_c c y * ((A.μ γ.succ)[gap | (A.D γ.succ).ms]) (A.x γ.succ y)) *
        A.m[(β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | A.P.ms] y = _
      rw [← hy]; ring
    simp_rw [hsplit, hindep_bc]
    rw [Finset.sum_comm]
    -- Push sums into `A.m[· | A.P.ms]`!
    have hi_bc : ∀ (b : B) (c : Fin r → B),
        Integrable (fun y => p_b b y * W_c c y *
          ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y)) A.m := by
      intro b c
      have hgap2 : MemLp (fun y => ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms])
          (A.x γ.succ y)) 2 A.m :=
        ((wdr_memLp_two_of_top (memLp_top_of_bound (((hH_m b).sub (hM_m c)).max measurable_const).aestronglyMeasurable
          1 (ae_of_all _ fun x => by
            dsimp only [Pi.sub_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [hH1 b x, hM0 c x]) zero_le_one))).condExp one_le_two).comp_measurePreserving
          (A.hx_mp γ.succ)
      have hpW2 : MemLp (fun y => p_b b y * W_c c y) 2 A.m :=
        wdr_memLp_two_of_top (memLp_top_of_bound (((hp_m b).mul (hW_m c)).mono A.P.le le_rfl).aestronglyMeasurable
          1 (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 b y), abs_of_nonneg (hW0 c y)]
            exact (mul_le_mul (hp1_le b y) (hW1 c y) (hW0 c y) zero_le_one).trans (by norm_num)))
      exact hpW2.integrable_mul hgap2
    have h_inner_le : ∀ᵐ y ∂A.m,
        ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
          ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ≤
        1 / ((r : ℝ) + 1) := by
      -- Notice `∑ b, ∑ c, p_b b y * W_c c y * E[gap_{b,c}(x_γ) | P] = E[∑ b, ∑ c, p_b b y * W_c c y * gap_{b,c}(x_γ) | P]`!
      have hpull_each : ∀ (b : B) (c : Fin r → B),
          (fun y => p_b b y * W_c c y *
            ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y)) =ᵐ[A.m]
          A.m[fun y => p_b b y * W_c c y * max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] := by
        intro b c
        have hgap_int : Integrable (fun y => max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) A.m :=
          wdr_integrable_of_abs_le A.m _ ((((hH_m b).sub (hM_m c)).max measurable_const).comp (A.hx_mp γ.succ).measurable)
            1 fun y => by
              rw [abs_of_nonneg (le_max_right _ _)]
              exact max_le (by linarith [hH1 b (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one
        have hprod_int : Integrable (fun y => (p_b b y * W_c c y) *
            max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) A.m :=
          wdr_integrable_of_abs_le A.m _ ((((hp_m b).mul (hW_m c)).mono A.P.le le_rfl).mul
            ((((hH_m b).sub (hM_m c)).max measurable_const).comp (A.hx_mp γ.succ).measurable)) 1 fun y => by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp0 b y), abs_of_nonneg (hW0 c y),
                abs_of_nonneg (le_max_right _ _)]
              have h1 : p_b b y * W_c c y ≤ 1 :=
                (mul_le_mul (hp1_le b y) (hW1 c y) (hW0 c y) zero_le_one).trans (by norm_num)
              have h2 : max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 ≤ 1 :=
                max_le (by linarith [hH1 b (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one
              exact (mul_le_mul h1 h2 (le_max_right _ _) zero_le_one).trans (by norm_num)
        have hmul := condExp_mul_of_stronglyMeasurable_left (m := A.P.ms)
          ((hp_m b).mul (hW_m c)).stronglyMeasurable hprod_int hgap_int
        -- By `A.hlaw1` with all other coordinates = 1, `A.m[gap(x_γ) | A.P.ms] = ((A.μ γ.succ)[gap | D_γ])(x_γ)`.
        have hce_gap : A.m[fun y => max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] =ᵐ[A.m]
            fun y => ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) := by
          let φ : ∀ η : Fin A.p, A.X η.succ → ℝ := fun η x =>
            if h : η = γ then max (H_b b (cast (by rw [h]) x) - M_c c (cast (by rw [h]) x)) 0 else 1
          have hφ : ∀ η, Measurable (φ η) ∧ ∀ x, |φ η x| ≤ 1 := fun η => by
            by_cases h : η = γ
            · subst h; simp only [φ, ↓reduceDIte, cast_eq]
              exact ⟨((hH_m b).sub (hM_m c)).max measurable_const, fun x => by
                rw [abs_of_nonneg (le_max_right _ _)]
                exact max_le (by linarith [hH1 b x, hM0 c x]) zero_le_one⟩
            · simp only [φ, h, ↓reduceDIte]; exact ⟨measurable_const, fun _ => by simp⟩
          have h1 := A.hlaw1 (fun _ η => φ η) hφ
          have hL : (fun y => ∏ η : Fin A.p, φ η (A.x η.succ y)) =
              fun y => max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 := by
            funext y
            rw [Finset.prod_eq_single γ]
            · simp [φ]
            · intro η _ hne; simp [φ, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hR : (fun y => ∏ η : Fin A.p, ((A.μ η.succ)[φ η | (A.D η.succ).ms]) (A.x η.succ y)) =
              fun y => ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) := by
            funext y
            rw [Finset.prod_eq_single γ]
            · have hφγ : φ γ = fun x => max (H_b b x - M_c c x) 0 := funext fun x => by simp [φ]
              rw [hφγ]
            · intro η _ hne
              have hφη : φ η = fun _ => (1 : ℝ) := funext fun x => by simp [φ, hne]
              rw [hφη, condExp_const (A.D η.succ).le (1 : ℝ)]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hL, hR] at h1; exact h1
        filter_upwards [hmul, hce_gap] with y hym hyg
        change p_b b y * W_c c y * ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms])
          (A.x γ.succ y) = _
        rw [← hyg]; exact hym.symm
      have htot_ce : (fun y => ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
            ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y)) =ᵐ[A.m]
          A.m[fun y => ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
            max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] := by
        have hi : ∀ (b : B) (c : Fin r → B),
            Integrable (fun y => p_b b y * W_c c y *
              max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) A.m := fun b c =>
          wdr_integrable_of_abs_le A.m _ ((((hp_m b).mul (hW_m c)).mono A.P.le le_rfl).mul
            ((((hH_m b).sub (hM_m c)).max measurable_const).comp (A.hx_mp γ.succ).measurable)) 1 fun y => by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp0 b y), abs_of_nonneg (hW0 c y),
                abs_of_nonneg (le_max_right _ _)]
              exact (mul_le_mul ((mul_le_mul (hp1_le b y) (hW1 c y) (hW0 c y) zero_le_one).trans (by norm_num))
                (max_le (by linarith [hH1 b (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one)
                (le_max_right _ _) zero_le_one).trans (by norm_num)
        have hsum1 := condExp_finsetSum (μ := A.m) (m := A.P.ms) (s := (Finset.univ : Finset B))
          (fun b _ => integrable_finsetSum (Finset.univ : Finset (Fin r → B)) fun c _ => hi b c)
        have hsum2 : ∀ b : B,
            A.m[∑ c : Fin r → B, fun y => p_b b y * W_c c y *
              max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] =ᵐ[A.m]
            ∑ c : Fin r → B, A.m[fun y => p_b b y * W_c c y *
              max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] := fun b =>
          condExp_finsetSum (μ := A.m) (m := A.P.ms) (s := (Finset.univ : Finset (Fin r → B)))
            (fun c _ => hi b c)
        have hfun_eq : (fun y => ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
            max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) =
            ∑ b : B, fun y => ∑ c : Fin r → B, p_b b y * W_c c y *
              max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 := by
          funext y; simp [Finset.sum_apply]
        rw [hfun_eq]
        filter_upwards [hsum1, ae_all_iff.mpr hsum2,
          ae_all_iff.mpr fun b => ae_all_iff.mpr fun c => hpull_each b c] with y hy1 hy2 hyp
        rw [hy1, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hinner : (fun y' => ∑ c : Fin r → B, p_b b y' * W_c c y' *
            max (H_b b (A.x γ.succ y') - M_c c (A.x γ.succ y')) 0) =
            ∑ c : Fin r → B, fun y' => p_b b y' * W_c c y' *
              max (H_b b (A.x γ.succ y') - M_c c (A.x γ.succ y')) 0 := by
          funext y'; simp [Finset.sum_apply]
        rw [hinner, hy2 b, Finset.sum_apply]
        exact Finset.sum_congr rfl fun c _ => hyp b c
      have hce_mono : A.m[fun y => ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
            max (H_b b (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 | A.P.ms] ≤ᵐ[A.m]
          fun _ => 1 / ((r : ℝ) + 1) := by
        rw [← condExp_const (μ := A.m) A.P.le (1 / ((r : ℝ) + 1))]
        refine condExp_mono (integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun c _ =>
          wdr_integrable_of_abs_le A.m _ ((((hp_m b).mul (hW_m c)).mono A.P.le le_rfl).mul
            ((((hH_m b).sub (hM_m c)).max measurable_const).comp (A.hx_mp γ.succ).measurable)) 1 fun y => by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp0 b y), abs_of_nonneg (hW0 c y),
                abs_of_nonneg (le_max_right _ _)]
              exact (mul_le_mul ((mul_le_mul (hp1_le b y) (hW1 c y) (hW0 c y) zero_le_one).trans (by norm_num))
                (max_le (by linarith [hH1 b (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one)
                (le_max_right _ _) zero_le_one).trans (by norm_num))
          (integrable_const _) ?_
        filter_upwards [hp_sum] with y hy
        exact finite_iid_max_gap r hr (fun b => p_b b y) (fun b => hp0 b y) hy
          (fun b => H_b b (A.x γ.succ y)) (fun b => hH0 b _) (fun b => hH1 b _)
      filter_upwards [htot_ce, hce_mono] with y h1 h2
      rw [h1]; exact h2
    -- Integrate `h_inner_le` over `A.m`!
    have hsum_int : Integrable (fun y => ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
        ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y)) A.m :=
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hi_bc b c
    have h_le : ∫ y, ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
        ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m ≤
        1 / ((r : ℝ) + 1) := by
      calc _ ≤ ∫ _y, (1 / ((r : ℝ) + 1)) ∂A.m := integral_mono_ae hsum_int (integrable_const _) h_inner_le
        _ = 1 / ((r : ℝ) + 1) := by simp
    have h_eq : ∑ b : B, ∑ c : Fin r → B, ∫ y, p_b b y * W_c c y *
        ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m =
        ∫ y, ∑ b : B, ∑ c : Fin r → B, p_b b y * W_c c y *
          ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m := by
      have h1 : ∀ b : B, ∑ c : Fin r → B, ∫ y, p_b b y * W_c c y *
          ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m =
          ∫ y, ∑ c : Fin r → B, p_b b y * W_c c y *
            ((A.μ γ.succ)[fun x => max (H_b b x - M_c c x) 0 | (A.D γ.succ).ms]) (A.x γ.succ y) ∂A.m := fun b =>
        (integral_finsetSum _ fun c _ => hi_bc b c).symm
      simp_rw [h1]
      exact (integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hi_bc b c).symm
    linarith [h_eq, h_le]
  -- Combine `herr`, `h1_bound`, `h2_bound`!
  have hHb_m : Measurable (fun y => H_b (β y) (A.x γ.succ y)) := by
    have heq : (fun y => H_b (β y) (A.x γ.succ y)) =
        fun y => ∑ b : B, (β ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) y * H_b b (A.x γ.succ y) := by
      funext y; rw [Finset.sum_eq_single (β y)]
      · simp
      · intro b _ hne; simp [Set.indicator_of_notMem, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_fun_sum _ fun b _ =>
      (measurable_const.indicator (G.le _ (hβ_pre b))).mul ((hH_m b).comp (A.hx_mp γ.succ).measurable)
  have hLHS_le : ∫ y in A.x 0 ⁻¹' E, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m ≤
      (∫ y, (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * H_b (β y) (A.x γ.succ y) ∂A.m) + 1 / (M : ℝ) := by
    have hE_amb : MeasurableSet (A.x 0 ⁻¹' E) := (A.hx_mp 0).measurable hE
    have hi_ces : Integrable (fun y => |cesaro N (fun n => u n (A.x γ.succ y) * v n y)|) A.m :=
      wdr_integrable_of_abs_le A.m _ (measurable_cesaro_sel (fun n y => u n (A.x γ.succ y) * v n y)
        (fun n => ((hu_m n).comp (A.hx_mp γ.succ).measurable).mul ((hv_m n).mono G.le le_rfl))
        (fun _ => N) measurable_const).abs 1 fun y => by
          rw [abs_abs]; exact abs_cesaro_le N _ 1 zero_le_one fun n => by
            rw [abs_mul]; exact (mul_le_mul (hu1 n _) (hv1 n _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hi_Hb : Integrable (fun y => H_b (β y) (A.x γ.succ y)) A.m :=
      wdr_integrable_of_abs_le A.m _ hHb_m 1 fun y => by rw [abs_of_nonneg (hH0 _ _)]; exact hH1 _ _
    have h1 : ∫ y in A.x 0 ⁻¹' E, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m ≤
        ∫ y in A.x 0 ⁻¹' E, (H_b (β y) (A.x γ.succ y) + 1 / (M : ℝ)) ∂A.m :=
      integral_mono hi_ces.integrableOn (hi_Hb.integrableOn.add (integrableOn_const (hs := measure_ne_top _ _)))
        herr
    rw [integral_add hi_Hb.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ y in A.x 0 ⁻¹' E, H_b (β y) (A.x γ.succ y) ∂A.m =
        ∫ y, (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * H_b (β y) (A.x γ.succ y) ∂A.m := by
      rw [← integral_indicator hE_amb]
      exact integral_congr_ae (ae_of_all _ fun y => by by_cases h : A.x 0 y ∈ E <;> simp [h])
    have hmle : A.m.real (A.x 0 ⁻¹' E) ≤ 1 := by
      change (A.m (A.x 0 ⁻¹' E)).toReal ≤ 1
      have : A.m (A.x 0 ⁻¹' E) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
    have h1M_nn : 0 ≤ 1 / (M : ℝ) := by positivity
    have hprod_le : A.m.real (A.x 0 ⁻¹' E) * (1 / (M : ℝ)) ≤ 1 / (M : ℝ) := by nlinarith
    linarith
  have hdiscr_le : ∫ y, (A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * H_b (β y) (A.x γ.succ y) ∂A.m ≤
      (∑ c : Fin r → B, ∫ y, W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) ∂A.m) +
      (∑ c : Fin r → B, ∫ y, W_c c y * max (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 ∂A.m) := by
    have hi1 : ∀ c : Fin r → B, Integrable (fun y => W_c c y *
        ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y))) A.m := fun c =>
      wdr_integrable_of_abs_le A.m _ (((hW_m c).mono A.P.le le_rfl).mul
        ((measurable_const.indicator ((A.hx_mp 0).measurable hE)).mul
          ((hM_m c).comp (A.hx_mp γ.succ).measurable))) 1 fun y => by
        have h1 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
          by_cases h : A.x 0 y ∈ E <;> simp [h]
        have h2 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hM0 c _)]
          exact (mul_le_mul h1 (hM1 c _) (hM0 c _) zero_le_one).trans (by norm_num)
        rw [abs_mul, abs_of_nonneg (hW0 c y)]
        exact (mul_le_mul (hW1 c y) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hi2 : ∀ c : Fin r → B, Integrable (fun y => W_c c y *
        max (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0) A.m := fun c =>
      wdr_integrable_of_abs_le A.m _ (((hW_m c).mono A.P.le le_rfl).mul
        ((hHb_m.sub ((hM_m c).comp (A.hx_mp γ.succ).measurable)).max measurable_const)) 1 fun y => by
        rw [abs_mul, abs_of_nonneg (hW0 c y), abs_of_nonneg (le_max_right _ _)]
        exact (mul_le_mul (hW1 c y) (max_le (by linarith [hH1 (β y) (A.x γ.succ y), hM0 c (A.x γ.succ y)]) zero_le_one)
          (le_max_right _ _) zero_le_one).trans (by norm_num)
    rw [← integral_finset_sum _ fun c _ => hi1 c, ← integral_finset_sum _ fun c _ => hi2 c,
      ← integral_add (integrable_finset_sum _ fun c _ => hi1 c) (integrable_finset_sum _ fun c _ => hi2 c)]
    refine integral_mono_ae
      (wdr_integrable_of_abs_le A.m _ ((measurable_const.indicator ((A.hx_mp 0).measurable hE)).mul hHb_m) 1 fun y => by
        rw [abs_mul, abs_of_nonneg (hH0 _ _)]
        have h1 : |(A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
          by_cases h : A.x 0 y ∈ E <;> simp [h]
        exact (mul_le_mul h1 (hH1 _ _) (hH0 _ _) zero_le_one).trans (by norm_num))
      ((integrable_finset_sum _ fun c _ => hi1 c).add (integrable_finset_sum _ fun c _ => hi2 c)) ?_
    filter_upwards [hW_sum] with y hy
    have hpt : ∀ c : Fin r → B,
        W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * H_b (β y) (A.x γ.succ y)) ≤
        W_c c y * ((A.x 0 ⁻¹' E).indicator (fun _ => (1 : ℝ)) y * M_c c (A.x γ.succ y)) +
        W_c c y * max (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0 := fun c => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hW0 c y)
      by_cases h : A.x 0 y ∈ E
      · simp only [Set.mem_preimage, h, Set.indicator_of_mem, one_mul]
        linarith [le_max_left (H_b (β y) (A.x γ.succ y) - M_c c (A.x γ.succ y)) 0]
      · simp only [Set.mem_preimage, h, not_false_eq_true, Set.indicator_of_notMem, zero_mul, zero_add]
        exact le_max_right _ _
    have hsum_le := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
    rw [← Finset.sum_mul, hy, one_mul, Finset.sum_add_distrib] at hsum_le
    exact hsum_le
  have h1M_lt : 1 / (M : ℝ) < ε := by simpa [M] using hm₀
  linarith [hLHS_le, hdiscr_le, h1_bound, h2_bound]

/-- Summing `resampling_single_N` over all `N` along a good selector `L` forces the
selected Cesàro averages to vanish in `L^1(A.m)`. -/
private theorem resampling_good_selector_tendsto_zero
    (A : AuxSystem) (γ : Fin A.p)
    (L : ℕ → A.X 0 → ℕ) (hL : IsGoodSelector L) (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (u : ℕ → A.X γ.succ → ℝ) (hu_m : ∀ n, Measurable (u n)) (hu1 : ∀ n x, |u n x| ≤ 1)
    (v : ℕ → A.Y → ℝ)
    (hv_m : ∀ n, Measurable[(A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
      SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))).ms] (v n))
    (hv1 : ∀ n y, |v n y| ≤ 1)
    (CN : ℕ → A.X γ.succ → ℝ)
    (hCN : ∀ N, Measurable[(A.D γ.succ).ms] (CN N) ∧ ∀ x, 0 ≤ CN N x ∧ CN N x ≤ 1)
    (hCN_bd : ∀ (N : ℕ), 1 ≤ N →
      ∀ (a : Fin (Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2)) → Fin N → ℝ),
        (∀ k n, |a k n| ≤ 1) →
        ∀ᵐ x ∂(A.μ γ.succ),
          ((A.μ γ.succ)[fun x' => Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.ceil_pos.mpr (by positivity)⟩⟩)
            (fun k => |(N : ℝ)⁻¹ * ∑ n : Fin N, a k n * u n.val x'|) | (A.D γ.succ).ms]) x ≤ CN N x)
    (hCN_zero : Tendsto (fun N => ∫ x, CN N x ∂(A.μ γ.succ)) atTop (𝓝 0)) :
    Tendsto (fun ℓ => ∫ y, |cesaro (L (sub ℓ) (A.x 0 y)) (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m)
      atTop (𝓝 0) := by
  classical
  let G : SubSigma A.Y := A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
    SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))
  obtain ⟨B, hB⟩ := hL.2.2
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hrN_bound : ∀ (k N : ℕ), 2 ^ k ≤ N →
      1 / ((Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1) ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
    intro k N hNk
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hN_ge : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
    have hlogN : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log h2k_pos hN_ge
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith
    have h1log : ((k : ℝ) + 1) / 2 ≤ 1 + Real.log (N : ℝ) := by
      have : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hlog2]
      linarith
    have hsq : ((k : ℝ) + 1) ^ 2 / 4 ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ ((k : ℝ) + 1) / 2 := by positivity
      have := pow_le_pow_left₀ hnn h1log 2
      linarith [show (((k : ℝ) + 1) / 2) ^ 2 = ((k : ℝ) + 1) ^ 2 / 4 by ring]
    have hceil : ((k : ℝ) + 1) ^ 2 / 4 ≤ (Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1 := by
      linarith [Nat.le_ceil ((1 + Real.log (N : ℝ)) ^ 2)]
    have hpos1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < (Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hpos2 hpos1]
    linarith
  -- Summability of `k ↦ 4 * B / (k + 1)^2`
  have hsum_k : Summable (fun k : ℕ => (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
      ((summable_nat_add_iff 1).mpr h0).congr fun k => by push_cast; rfl
    exact (h1.mul_left (4 * (B : ℝ))).congr fun k => by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `K₀` so tail sum `∑_{k ≥ K₀} 4 * B / (k + 1)^2 < ε / 2`
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ,
      (∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2) < ε / 2 := by
    have htend := hsum_k.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K₀, hK₀⟩ := htend (ε / 2) (half_pos hε)
    refine ⟨K₀, ?_⟩
    have htail := hsum_k.sum_add_tsum_nat_add K₀
    have hdist := hK₀ K₀ le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    have heq : (∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2) =
        (∑' k : ℕ, (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) -
        ∑ k ∈ Finset.range K₀, (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2 := by
      have : (fun k : ℕ => (4 * (B : ℝ)) / (((k + K₀ : ℕ) : ℝ) + 1) ^ 2) =
          fun k : ℕ => (4 * (B : ℝ)) / (((k + K₀ : ℕ) + 1 : ℝ)) ^ 2 := by
        funext k; push_cast; rfl
      rw [← this]; linarith
    linarith
  -- Choose `N₀ ≥ 1` so `∀ N ≥ N₀, ∫ CN N < ε / (2 * A.C_Y)`
  rw [Metric.tendsto_atTop] at hCN_zero
  obtain ⟨N₀', hN₀'⟩ := hCN_zero (ε / (2 * A.C_Y)) (div_pos hε (mul_pos two_pos A.hCY_pos))
  let N₀ : ℕ := max 1 (max N₀' (2 ^ K₀))
  obtain ⟨ℓ₀, hℓ₀⟩ := hL.2.1 N₀
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  have hL_ge : ∀ x : A.X 0, N₀ ≤ L (sub ℓ) x := fun x => hℓ₀ (sub ℓ) (hℓ.trans hsub.le_apply) x
  have hint_nn : 0 ≤ ∫ y, |cesaro (L (sub ℓ) (A.x 0 y)) (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  -- Partition `A.Y` into `E N := {x | L (sub ℓ) x = N}`
  let E : ℕ → Set (A.X 0) := fun N => {x | L (sub ℓ) x = N}
  have hE_m : ∀ N, MeasurableSet (E N) := fun N => (hL.1 (sub ℓ)).1 (measurableSet_singleton N)
  have hE_disj : Pairwise (Function.onFun Disjoint fun N => A.x 0 ⁻¹' E N) := by
    intro N₁ N₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y h1 h2
    exact hne (h1.symm.trans h2)
  have hE_univ : (⋃ N : ℕ, A.x 0 ⁻¹' E N) = Set.univ := by
    ext y; simp [E]
  have hf_int : Integrable (fun y => |cesaro (L (sub ℓ) (A.x 0 y)) (fun n => u n (A.x γ.succ y) * v n y)|) A.m :=
    wdr_integrable_of_abs_le A.m _ (measurable_cesaro_sel (fun n y => u n (A.x γ.succ y) * v n y)
      (fun n => ((hu_m n).comp (A.hx_mp γ.succ).measurable).mul ((hv_m n).mono G.le le_rfl))
      (fun y => L (sub ℓ) (A.x 0 y)) ((hL.1 (sub ℓ)).1.comp (A.hx_mp 0).measurable)).abs 1 fun y => by
        rw [abs_abs]; exact abs_cesaro_le _ _ 1 zero_le_one fun n => by
          rw [abs_mul]; exact (mul_le_mul (hu1 n _) (hv1 n _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hsplit : ∫ y, |cesaro (L (sub ℓ) (A.x 0 y)) (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m =
      ∑' N : ℕ, ∫ y in A.x 0 ⁻¹' E N, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m := by
    have h1 := integral_iUnion (fun N => (A.hx_mp 0).measurable (hE_m N)) hE_disj hf_int.integrableOn
    rw [hE_univ, setIntegral_univ] at h1
    rw [h1]
    refine tsum_congr fun N => setIntegral_congr_fun ((A.hx_mp 0).measurable (hE_m N)) fun y hy => ?_
    have hyN : L (sub ℓ) (A.x 0 y) = N := hy
    rw [hyN]
  rw [hsplit]
  -- Bound each `N`-term: `0` if `E N = ∅`, else `≤ (ε / 2) * (A.μ 0 (E N)).toReal + 1 / (rN N + 1)`
  let term1 : ℕ → ℝ := fun N => (ε / 2) * (A.μ 0 (E N)).toReal
  let term2 : ℕ → ℝ := fun N =>
    if (E N).Nonempty then 1 / ((Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1) else 0
  have hpt_N : ∀ N : ℕ,
      ∫ y in A.x 0 ⁻¹' E N, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m ≤
        term1 N + term2 N := by
    intro N
    by_cases hne : (E N).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hN_ge : N₀ ≤ N := by rw [← hx₀]; exact hL_ge x₀
      have hN1 : 1 ≤ N := (le_max_left _ _).trans hN_ge
      have hN_N₀' : N₀' ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
      have hr1 : 1 ≤ Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) := Nat.ceil_pos.mpr (by positivity)
      have hres := resampling_single_N A γ N hN1 (E N) (hE_m N) u hu_m hu1 v hv_m hv1
        (Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2)) hr1 (CN N) (hCN N).1
        (fun x => ((hCN N).2 x).1) (fun x => ((hCN N).2 x).2) (hCN_bd N hN1)
      have hCN_lt : ∫ x, CN N x ∂(A.μ γ.succ) < ε / (2 * A.C_Y) := by
        have hd := hN₀' N hN_N₀'
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => ((hCN N).2 x).1)] at hd
        exact hd
      have h1 : A.C_Y * (A.μ 0 (E N)).toReal * ∫ x, CN N x ∂(A.μ γ.succ) ≤ term1 N := by
        dsimp only [term1]
        have hnn : 0 ≤ A.C_Y * (A.μ 0 (E N)).toReal := mul_nonneg A.hCY_pos.le ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left hCN_lt.le hnn
        have hcancel : A.C_Y * (A.μ 0 (E N)).toReal * (ε / (2 * A.C_Y)) =
            (ε / 2) * (A.μ 0 (E N)).toReal := by
          have hne0 : A.C_Y ≠ 0 := A.hCY_pos.ne'
          field_simp
        linarith
      have hne_E : (E N).Nonempty := ⟨x₀, hx₀⟩
      simp only [term2, hne_E, ↓reduceIte]
      linarith
    · have hemp : E N = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hemp, term1, term2]
  -- Summability and sums of `term1` and `term2`
  have hsum_meas : HasSum (fun N : ℕ => (A.μ 0 (E N)).toReal) 1 := by
    have hE_disj0 : Pairwise (Function.onFun Disjoint E) := fun N₁ N₂ hne =>
      Set.disjoint_left.mpr fun x h1 h2 => hne (h1.symm.trans h2)
    have hE_univ0 : (⋃ N : ℕ, E N) = Set.univ := by ext x; simp [E]
    have htsum_e : (∑' N : ℕ, A.μ 0 (E N)) = 1 := by
      rw [← measure_iUnion hE_disj0 hE_m, hE_univ0, measure_univ]
    have hne_top : ∀ N, A.μ 0 (E N) ≠ ⊤ := fun N => measure_ne_top _ _
    have hs : Summable (fun N : ℕ => (A.μ 0 (E N)).toReal) :=
      ENNReal.summable_toReal (by rw [htsum_e]; exact ENNReal.one_ne_top)
    rw [← ENNReal.toReal_one, ← htsum_e, ENNReal.tsum_toReal_eq hne_top]
    exact hs.hasSum
  have hsum_term1 : HasSum term1 (ε / 2) := by
    simpa [term1] using hsum_meas.mul_left (ε / 2)
  -- Bound `∑' N, term2 N` by dyadic bands `k ≥ K₀`!
  have hband_bound : ∀ k : ℕ,
      (∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), term2 N) ≤
        if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2 := by
    intro k
    by_cases hk : k < K₀
    · simp only [hk, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun N hN => ?_)
      have hNlt : N < 2 ^ K₀ := (Finset.mem_Ico.mp hN).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hk))
      have hnot : ¬ (E N).Nonempty := by
        rintro ⟨x₀, hx₀⟩
        have hge : 2 ^ K₀ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans
          (by rw [← hx₀]; exact hL_ge x₀)
        omega
      simp [term2, hnot]
    · simp only [hk, ↓reduceIte]
      let S_k : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun N => (E N).Nonempty)
      have hcard_le : S_k.card ≤ B := by
        have hset : (S_k : Set ℕ) = {N : ℕ | (∃ x, L (sub ℓ) x = N) ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1)} := by
          ext N; simp only [S_k, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Ico, E, Set.Nonempty]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        have hnc := hB (sub ℓ) k
        rw [← hset, Set.ncard_coe_finset] at hnc
        exact hnc
      have hsum_eq : ∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), term2 N =
          ∑ N ∈ S_k, 1 / ((Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1) := by
        dsimp only [S_k]
        rw [Finset.sum_filter]
      rw [hsum_eq]
      calc ∑ N ∈ S_k, 1 / ((Nat.ceil ((1 + Real.log (N : ℝ)) ^ 2) : ℝ) + 1)
            ≤ ∑ _N ∈ S_k, 4 / ((k : ℝ) + 1) ^ 2 :=
              Finset.sum_le_sum fun N hN => hrN_bound k N (Finset.mem_Ico.mp (Finset.mem_filter.mp hN).1).1
        _ = (S_k.card : ℝ) * (4 / ((k : ℝ) + 1) ^ 2) := by simp
        _ ≤ (B : ℝ) * (4 / ((k : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2 := by ring
  have hterm2_nn : ∀ N, 0 ≤ term2 N := fun N => by
    dsimp only [term2]; split_ifs <;> positivity
  have hterm2_zero : term2 0 = 0 := by
    have hnot : ¬ (E 0).Nonempty := by
      rintro ⟨x₀, hx₀⟩
      have hge : 1 ≤ 0 := (le_max_left _ _).trans (by rw [← hx₀]; exact hL_ge x₀)
      omega
    simp [term2, hnot]
  have hsum_term2_le : ∀ M : ℕ, ∑ N ∈ Finset.range (2 ^ M), term2 N ≤
      ∑ k ∈ Finset.range M, (if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) := by
    intro M
    induction M with
    | zero => simp [hterm2_zero]
    | succ M ih =>
      have hsplit_range : Finset.range (2 ^ (M + 1)) =
          Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
        ext N; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have hlt : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
        omega
      have hdisj : Disjoint (Finset.range (2 ^ M)) (Finset.Ico (2 ^ M) (2 ^ (M + 1))) :=
        Finset.disjoint_left.mpr fun N h1 h2 => by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hsplit_range, Finset.sum_union hdisj, Finset.sum_range_succ]
      linarith [ih, hband_bound M]
  have htail_sum : Summable (fun k : ℕ => if k < K₀ then (0 : ℝ) else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by
      by_cases hk : k < K₀
      · simp only [hk, ↓reduceIte]; positivity
      · simp only [hk, ↓reduceIte, le_rfl]) hsum_k
  have htail_eq : (∑' k : ℕ, if k < K₀ then (0 : ℝ) else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) =
      ∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2 := by
    rw [← htail_sum.sum_add_tsum_nat_add K₀]
    have h0 : ∑ k ∈ Finset.range K₀, (if k < K₀ then (0 : ℝ) else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.mp hk]
    rw [h0, zero_add]
    refine tsum_congr fun k => ?_
    have hge : ¬ k + K₀ < K₀ := by omega
    simp only [hge, ↓reduceIte]
  have hterm2_sum : Summable term2 := by
    refine summable_of_sum_range_le hterm2_nn (c := ∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2)
      fun n => ?_
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    calc ∑ N ∈ Finset.range n, term2 N
          ≤ ∑ N ∈ Finset.range (2 ^ n), term2 N :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) (fun _ _ _ => hterm2_nn _)
      _ ≤ ∑ k ∈ Finset.range n, (if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) :=
            hsum_term2_le n
      _ ≤ ∑' k : ℕ, (if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) :=
            htail_sum.sum_le_tsum (Finset.range n) (fun k _ => by split_ifs <;> positivity)
      _ = ∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2 := htail_eq
  have hterm2_tsum_le : (∑' N : ℕ, term2 N) ≤ ∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2 := by
    refine le_of_tendsto hterm2_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    calc ∑ N ∈ Finset.range n, term2 N
          ≤ ∑ N ∈ Finset.range (2 ^ n), term2 N :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) (fun _ _ _ => hterm2_nn _)
      _ ≤ ∑ k ∈ Finset.range n, (if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) :=
            hsum_term2_le n
      _ ≤ ∑' k : ℕ, (if k < K₀ then 0 else (4 * (B : ℝ)) / ((k : ℝ) + 1) ^ 2) :=
            htail_sum.sum_le_tsum (Finset.range n) (fun k _ => by split_ifs <;> positivity)
      _ = ∑' k : ℕ, (4 * (B : ℝ)) / ((k + K₀ : ℕ) + 1 : ℝ) ^ 2 := htail_eq
  have hlhs_sum : Summable (fun N : ℕ =>
      ∫ y in A.x 0 ⁻¹' E N, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m) :=
    Summable.of_nonneg_of_le (fun _ => setIntegral_nonneg ((A.hx_mp 0).measurable (hE_m _)) fun _ _ => abs_nonneg _)
      hpt_N (hsum_term1.summable.add hterm2_sum)
  calc ∑' N : ℕ, ∫ y in A.x 0 ⁻¹' E N, |cesaro N (fun n => u n (A.x γ.succ y) * v n y)| ∂A.m
        ≤ ∑' N : ℕ, (term1 N + term2 N) := hlhs_sum.tsum_le_tsum hpt_N (hsum_term1.summable.add hterm2_sum)
    _ = (∑' N : ℕ, term1 N) + ∑' N : ℕ, term2 N := hsum_term1.summable.tsum_add hterm2_sum
    _ = ε / 2 + ∑' N : ℕ, term2 N := by rw [hsum_term1.tsum_eq]
    _ < ε / 2 + ε / 2 := by linarith [hterm2_tsum_le, hK₀]
    _ = ε := add_halves ε

/-- Reduction of the conditional product identity on `J` to vanishing of centered correlations
with continuous `F ∈ C(O.Space, ℝ)` and `A.P`-measurable `Φ : Fin K → A.Y → ℝ`. -/
private theorem prop_3_6_condExp_of_centered
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (A : AuxSystem) {K : ℕ}
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (hW_ce : ∀ (F : O.Space → ℝ), Measurable F → (∀ w, |F w| ≤ 1) →
      lam[fun p => F p.1 | (selPstar O DWc A K).ms] =ᵐ[lam]
        fun p => (mW[F | (orbitDW O DWc).ms]) p.1)
    (J : Finset (Fin A.p × Fin K))
    (hIH : ∀ J' : Finset (Fin A.p × Fin K), J'.card < J.card →
      ∀ (F : O.Space → ℝ), Measurable F → (∀ w, |F w| ≤ 1) →
      ∀ (f : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ),
        (∀ α, Measurable (f α) ∧ ∀ x, |f α x| ≤ 1) →
        lam[fun p => F p.1 * ∏ α ∈ J', f α (A.x α.1.succ (p.2 α.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
          fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
            ∏ α ∈ J', ((A.μ α.1.succ)[f α | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)))
    (hcent : ∀ (F : C(O.Space, ℝ)), (∀ w, |F w| ≤ 1) →
      ∀ (Φ : Fin K → A.Y → ℝ), (∀ l, Measurable[A.P.ms] (Φ l) ∧ ∀ y, |Φ l y| ≤ 1) →
      ∀ (f : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ),
        (∀ α, Measurable (f α) ∧ ∀ x, |f α x| ≤ 1) →
        (∀ α ∈ J, (A.μ α.1.succ)[f α | (A.D α.1.succ).ms] =ᵐ[A.μ α.1.succ] 0) →
        ∫ p, F p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
          (∏ α ∈ J, f α (A.x α.1.succ (p.2 α.2))) ∂lam = 0)
    (F : O.Space → ℝ) (hF : Measurable F) (hF1 : ∀ w, |F w| ≤ 1)
    (f : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ)
    (hf : ∀ α, Measurable (f α) ∧ ∀ x, |f α x| ≤ 1) :
    lam[fun p => F p.1 * ∏ α ∈ J, f α (A.x α.1.succ (p.2 α.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
        ∏ α ∈ J, ((A.μ α.1.succ)[f α | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) := by
  let Ω := O.Space × (Fin K → A.Y)
  let DW := orbitDW O DWc
  let Pstar := selPstar O DWc A K
  have hmp_W : MeasurePreserving (Prod.fst : Ω → O.Space) lam mW := ⟨measurable_fst, hmW⟩
  -- Step 1: For centered `f` on `J`, `lam[F(p.1) * ∏_{α ∈ J} f α (x_α p) | Pstar] = 0` a.e.
  have hcent_ce : ∀ (F' : O.Space → ℝ), Measurable F' → (∀ w, |F' w| ≤ 1) →
      ∀ (g : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ),
        (∀ α, Measurable (g α) ∧ ∀ x, |g α x| ≤ 1) →
        (∀ α ∈ J, (A.μ α.1.succ)[g α | (A.D α.1.succ).ms] =ᵐ[A.μ α.1.succ] 0) →
        lam[fun p => F' p.1 * ∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)) | Pstar.ms] =ᵐ[lam] 0 := by
    intro F' hF' hF'1 g hg hg_cent
    let target : Ω → ℝ := fun p => F' p.1 * ∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))
    have ht_m : Measurable target :=
      (hF'.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun α _ =>
        (hg α).1.comp ((A.hx_mp α.1.succ).measurable.comp ((measurable_pi_apply α.2).comp measurable_snd)))
    have ht_1 : ∀ p, |target p| ≤ 1 := fun p => by
      dsimp only [target]; rw [abs_mul]
      have hp : |∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))| ≤ 1 := by
        simpa using (abs_prod_le_pow J (fun α => g α (A.x α.1.succ (p.2 α.2))) 1 le_rfl
          (fun α => (hg α).2 _))
      exact (mul_le_mul (hF'1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    have ht_int : Integrable target lam := wdr_integrable_of_abs_le lam target ht_m 1 ht_1
    let 𝒮 : Set (Set Ω) := {u | ∃ (SW : Set O.Space) (SP : Fin K → Set A.Y),
      MeasurableSet[DW.ms] SW ∧ (∀ l, MeasurableSet[A.P.ms] (SP l)) ∧
      u = Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l}
    have h𝒮_pi : IsPiSystem 𝒮 := by
      rintro _ ⟨SW₁, SP₁, hW₁, hP₁, rfl⟩ _ ⟨SW₂, SP₂, hW₂, hP₂, rfl⟩ _
      refine ⟨SW₁ ∩ SW₂, fun l => SP₁ l ∩ SP₂ l, hW₁.inter hW₂, fun l => (hP₁ l).inter (hP₂ l), ?_⟩
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨a1, a2⟩, fun l => ⟨b1 l, b2 l⟩⟩,
        fun ⟨⟨a1, a2⟩, b⟩ => ⟨⟨a1, fun l => (b l).1⟩, ⟨a2, fun l => (b l).2⟩⟩⟩
    have h𝒮_gen : Pstar.ms = MeasurableSpace.generateFrom 𝒮 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ (iSup_le fun l => ?_)
        · rintro _ ⟨SW, hSW, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨SW, fun _ => Set.univ, hSW, fun _ => MeasurableSet.univ, by simp⟩
        · rintro _ ⟨S₀, hS₀, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, fun l' => if h : l' = l then S₀ else Set.univ, MeasurableSet.univ,
              fun l' => by
                by_cases h : l' = l
                · simp only [h, ↓reduceIte]; exact hS₀
                · simp [h], ?_⟩
          ext p; simp only [Set.preimage_univ, Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
          refine ⟨fun h l' => ?_, fun h => by simpa using h l⟩
          by_cases hl : l' = l
          · subst hl; simpa using h
          · simp [hl]
      · rintro _ ⟨SW, SP, hSW, hSP, rfl⟩
        refine (le_sup_left (a := (SubSigma.comap Prod.fst measurable_fst DW).ms) _
          ⟨SW, hSW, rfl⟩).inter (MeasurableSet.iInter fun l => ?_)
        exact (le_sup_right (a := (SubSigma.comap Prod.fst measurable_fst DW).ms)) _
          (le_iSup (fun l' : Fin K => (SubSigma.comap (fun p : Ω => p.2 l')
            ((measurable_pi_apply l').comp measurable_snd) A.P).ms) l _ ⟨SP l, hSP l, rfl⟩)
    have hbasic : ∀ u ∈ 𝒮, ∫ p in u, target p ∂lam = 0 := by
      rintro _ ⟨SW, SP, hSW, hSP, rfl⟩
      have hSW_amb : MeasurableSet SW := DW.le _ hSW
      have hSP_amb : ∀ l, MeasurableSet (SP l) := fun l => A.P.le _ (hSP l)
      have hu_amb : MeasurableSet (Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l) :=
        (measurable_fst hSW_amb).inter (MeasurableSet.iInter fun l =>
          ((measurable_pi_apply l).comp measurable_snd) (hSP_amb l))
      let Fw : O.Space → ℝ := SW.indicator F'
      have hFw_m : Measurable Fw := hF'.indicator hSW_amb
      have hFw_1 : ∀ w, |Fw w| ≤ 1 := fun w => by
        dsimp only [Fw]; by_cases hw : w ∈ SW <;> simp [hw, hF'1]
      let Φ : Fin K → A.Y → ℝ := fun l => (SP l).indicator (fun _ => (1 : ℝ))
      have hΦ_m : ∀ l, Measurable[A.P.ms] (Φ l) ∧ ∀ y, |Φ l y| ≤ 1 := fun l =>
        ⟨measurable_const.indicator (hSP l), fun y => by by_cases hy : y ∈ SP l <;> simp [Φ, hy]⟩
      have hind_eq : (Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l).indicator target =
          fun p => Fw p.1 * (∏ l : Fin K, Φ l (p.2 l)) * (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) := by
        ext p
        by_cases hw : p.1 ∈ SW
        · by_cases hp : ∀ l : Fin K, p.2 l ∈ SP l
          · have hmem : p ∈ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
              ⟨hw, Set.mem_iInter.mpr hp⟩
            have hprod1 : ∏ l : Fin K, Φ l (p.2 l) = 1 :=
              Finset.prod_eq_one fun l _ => by simp [Φ, hp l]
            rw [Set.indicator_of_mem hmem, hprod1, mul_one]; simp [target, Fw, hw]
          · push Not at hp; obtain ⟨l₀, hl₀⟩ := hp
            have hnot : p ∉ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
              fun h => hl₀ (Set.mem_iInter.mp h.2 l₀)
            rw [Set.indicator_of_notMem hnot, Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [Φ, hl₀]),
              mul_zero, zero_mul]
        · have hnot : p ∉ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
            fun h => hw h.1
          rw [Set.indicator_of_notMem hnot]; simp [Fw, hw]
      rw [← integral_indicator hu_amb, hind_eq]
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨Fc, hFc_c, hFc_1, hFc_close⟩ := exists_continuous_close mW Fw hFw_m 1 zero_le_one hFw_1 ε hε
      have h0 := hcent ⟨Fc, hFc_c⟩ hFc_1 Φ hΦ_m g hg hg_cent
      rw [Real.dist_eq, sub_zero]
      have hprod_b : ∀ p : Ω, |(∏ l : Fin K, Φ l (p.2 l)) * (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))| ≤ 1 := by
        intro p; rw [abs_mul]
        have h1 : |∏ l : Fin K, Φ l (p.2 l)| ≤ 1 := by
          simpa using (abs_prod_le_pow Finset.univ (fun l => Φ l (p.2 l)) 1 le_rfl (fun l => (hΦ_m l).2 _))
        have h2 : |∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))| ≤ 1 := by
          simpa using (abs_prod_le_pow J (fun α => g α (A.x α.1.succ (p.2 α.2))) 1 le_rfl
            (fun α => (hg α).2 _))
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hΦ_prod_m : Measurable (fun p : Ω => ∏ l : Fin K, Φ l (p.2 l)) :=
        Finset.measurable_fun_prod _ fun l _ => ((hΦ_m l).1.mono A.P.le le_rfl).comp
          ((measurable_pi_apply l).comp measurable_snd)
      have hg_prod_m : Measurable (fun p : Ω => ∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) :=
        Finset.measurable_fun_prod _ fun α _ => (hg α).1.comp
          ((A.hx_mp α.1.succ).measurable.comp ((measurable_pi_apply α.2).comp measurable_snd))
      have hi1 : Integrable (fun p : Ω => Fw p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
          (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))) lam :=
        wdr_integrable_of_abs_le lam _ (((hFw_m.comp measurable_fst).mul hΦ_prod_m).mul hg_prod_m) 1 fun p => by
          rw [mul_assoc, abs_mul]
          exact (mul_le_mul (hFw_1 _) (hprod_b p) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hi2 : Integrable (fun p : Ω => Fc p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
          (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))) lam :=
        wdr_integrable_of_abs_le lam _ (((hFc_c.measurable.comp measurable_fst).mul hΦ_prod_m).mul hg_prod_m) 1 fun p => by
          rw [mul_assoc, abs_mul]
          exact (mul_le_mul (hFc_1 _) (hprod_b p) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have h0' : ∫ p : Ω, Fc p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
          (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) ∂lam = 0 := h0
      have hsub : ∫ p : Ω, Fw p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
            (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) ∂lam =
          ∫ p : Ω, (Fw p.1 - Fc p.1) * ((∏ l : Fin K, Φ l (p.2 l)) *
            (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))) ∂lam := by
        have : ∫ p : Ω, Fw p.1 * (∏ l : Fin K, Φ l (p.2 l)) * (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) ∂lam -
            ∫ p : Ω, Fc p.1 * (∏ l : Fin K, Φ l (p.2 l)) * (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))) ∂lam =
            ∫ p : Ω, (Fw p.1 - Fc p.1) * ((∏ l : Fin K, Φ l (p.2 l)) *
              (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))) ∂lam := by
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)
        linarith [h0']
      rw [hsub]
      calc |∫ p : Ω, (Fw p.1 - Fc p.1) * ((∏ l : Fin K, Φ l (p.2 l)) *
              (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2)))) ∂lam|
            ≤ ∫ p : Ω, |(Fw p.1 - Fc p.1) * ((∏ l : Fin K, Φ l (p.2 l)) *
                (∏ α ∈ J, g α (A.x α.1.succ (p.2 α.2))))| ∂lam := abs_integral_le_integral_abs
        _ ≤ ∫ p : Ω, |Fw p.1 - Fc p.1| ∂lam := by
              refine integral_mono ((hi1.sub hi2).congr (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)).abs
                (wdr_integrable_of_abs_le lam _ ((hFw_m.comp measurable_fst).sub
                  (hFc_c.measurable.comp measurable_fst)).abs 2 fun p => by
                    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hFw_1 p.1, hFc_1 p.1])) fun p => ?_
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hprod_b p)
        _ = ∫ w, |Fw w - Fc w| ∂mW :=
              mp_integral_comp hmp_W (fun w => |Fw w - Fc w|) (hFw_m.sub hFc_c.measurable).abs.aestronglyMeasurable
        _ ≤ ε := hFc_close
    have huniv : ∫ p, target p ∂lam = 0 := by
      have h := hbasic Set.univ ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
        fun _ => MeasurableSet.univ, by simp⟩
      simpa using h
    have hall : ∀ u : Set Ω, MeasurableSet[Pstar.ms] u → ∫ p in u, target p ∂lam = 0 := by
      intro u hu
      induction u, hu using MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi with
      | empty => simp
      | basic u hu => exact hbasic u hu
      | compl u hu ih =>
        have hL := integral_add_compl (Pstar.le u hu) ht_int
        linarith
      | iUnion fn hdisj hfn ih =>
        rw [integral_iUnion (fun n => Pstar.le _ (hfn n)) hdisj ht_int.integrableOn, tsum_congr ih, tsum_zero]
    exact (ae_eq_condExp_of_forall_setIntegral_eq Pstar.le ht_int
      (fun _ _ _ => integrableOn_zero) (fun u hu _ => by rw [integral_zero, hall u hu])
      aestronglyMeasurable_const).symm
  -- Step 2: Expand `f α = c α + 2 * g α` on `J` and apply `hcent_ce` (`S = J`), `hW_ce` (`S = ∅`), and `hIH` (`∅ ⊂ S ⊂ J`).
  let c : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ := fun α x =>
    max (-1) (min 1 (((A.μ α.1.succ)[f α | (A.D α.1.succ).ms]) x))
  let g : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ := fun α x => (1 / 2 : ℝ) * (f α x - c α x)
  have hc_m : ∀ α, Measurable[(A.D α.1.succ).ms] (c α) := fun α =>
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hc_1 : ∀ α x, |c α x| ≤ 1 := fun α x => abs_clamp_le _ _ zero_le_one
  have hc_ae : ∀ α, c α =ᵐ[A.μ α.1.succ] (A.μ α.1.succ)[f α | (A.D α.1.succ).ms] := fun α => by
    filter_upwards [condExp_abs_le_ae (A.μ α.1.succ) (A.D α.1.succ) (f α) (hf α).1 1 (hf α).2] with x hx
    have hle := abs_le.mp hx
    simp [c, min_eq_right hle.2, max_eq_right hle.1]
  have hg_m : ∀ α, Measurable (g α) ∧ ∀ x, |g α x| ≤ 1 := fun α =>
    ⟨measurable_const.mul ((hf α).1.sub ((hc_m α).mono (A.D α.1.succ).le le_rfl)), fun x => by
      dsimp only [g]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_sub (f α x) (c α x), (hf α).2 x, hc_1 α x]⟩
  have hg_cent : ∀ α, (A.μ α.1.succ)[g α | (A.D α.1.succ).ms] =ᵐ[A.μ α.1.succ] 0 := fun α => by
    have hi_f : Integrable (f α) (A.μ α.1.succ) := wdr_integrable_of_abs_le _ _ (hf α).1 1 (hf α).2
    have hi_c : Integrable (c α) (A.μ α.1.succ) :=
      wdr_integrable_of_abs_le _ _ ((hc_m α).mono (A.D α.1.succ).le le_rfl) 1 (hc_1 α)
    have hge : g α = (1 / 2 : ℝ) • (f α - c α) := funext fun x => by simp [g]
    rw [hge]
    have h1 := condExp_smul (1 / 2 : ℝ) (f α - c α) (A.D α.1.succ).ms (μ := A.μ α.1.succ)
    have h2 := condExp_sub hi_f hi_c (A.D α.1.succ).ms
    have h3 : (A.μ α.1.succ)[c α | (A.D α.1.succ).ms] = c α :=
      condExp_of_stronglyMeasurable (A.D α.1.succ).le (hc_m α).stronglyMeasurable hi_c
    filter_upwards [h1, h2, hc_ae α] with x hx1 hx2 hxc
    rw [hx1]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hx2]; dsimp only [Pi.sub_apply]
    rw [h3, hxc, sub_self, mul_zero]; rfl
  have hc_Pstar : ∀ α : Fin A.p × Fin K,
      Measurable[Pstar.ms] (fun p : Ω => c α (A.x α.1.succ (p.2 α.2))) := fun α => by
    have h1 : Measurable[(SubSigma.comap (fun p : Ω => p.2 α.2)
        ((measurable_pi_apply α.2).comp measurable_snd) A.P).ms]
        (fun p : Ω => c α (A.x α.1.succ (p.2 α.2))) :=
      ((hc_m α).comp (comap_measurable (A.x α.1.succ))).mono (A.hD_le_P α.1.succ) le_rfl
        |>.comp (comap_measurable (fun p : Ω => p.2 α.2))
    exact h1.mono ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
      ((measurable_pi_apply l).comp measurable_snd) A.P).ms) α.2).trans le_sup_right) le_rfl
  let term : Finset (Fin A.p × Fin K) → Ω → ℝ := fun S p =>
    (2 : ℝ) ^ S.card * (∏ α ∈ J \ S, c α (A.x α.1.succ (p.2 α.2))) *
      (F p.1 * ∏ α ∈ S, g α (A.x α.1.succ (p.2 α.2)))
  have hterm_int : ∀ S ∈ J.powerset, Integrable (term S) lam := fun S _ =>
    wdr_integrable_of_abs_le lam _
      ((measurable_const.mul (Finset.measurable_fun_prod _ fun α _ =>
        ((hc_Pstar α).mono Pstar.le le_rfl))).mul
        ((hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun α _ =>
          (hg_m α).1.comp ((A.hx_mp α.1.succ).measurable.comp
            ((measurable_pi_apply α.2).comp measurable_snd)))))
      ((2 : ℝ) ^ S.card) fun p => by
        dsimp only [term]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card)]
        have h1 : |∏ α ∈ J \ S, c α (A.x α.1.succ (p.2 α.2))| ≤ 1 := by
          simpa using (abs_prod_le_pow (J \ S) (fun α => c α (A.x α.1.succ (p.2 α.2))) 1 le_rfl (fun α => hc_1 α _))
        have h2 : |∏ α ∈ S, g α (A.x α.1.succ (p.2 α.2))| ≤ 1 := by
          simpa using (abs_prod_le_pow S (fun α => g α (A.x α.1.succ (p.2 α.2))) 1 le_rfl (fun α => (hg_m α).2 _))
        have h3 : |F p.1| * |∏ α ∈ S, g α (A.x α.1.succ (p.2 α.2))| ≤ 1 :=
          (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
        have h4 : (2 : ℝ) ^ S.card * |∏ α ∈ J \ S, c α (A.x α.1.succ (p.2 α.2))| ≤ (2 : ℝ) ^ S.card :=
          mul_le_of_le_one_right (by positivity) h1
        exact (mul_le_mul h4 h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans (by simp)
  have hexpand : (fun p : Ω => F p.1 * ∏ α ∈ J, f α (A.x α.1.succ (p.2 α.2))) =
      ∑ S ∈ J.powerset, term S := by
    funext p; rw [Finset.sum_apply]
    have hpt : ∀ α, f α (A.x α.1.succ (p.2 α.2)) = c α (A.x α.1.succ (p.2 α.2)) +
        (2 : ℝ) * g α (A.x α.1.succ (p.2 α.2)) := fun α => by dsimp only [g]; ring
    have hprod_eq : ∏ α ∈ J, f α (A.x α.1.succ (p.2 α.2)) =
        ∏ α ∈ J, ((2 : ℝ) * g α (A.x α.1.succ (p.2 α.2)) + c α (A.x α.1.succ (p.2 α.2))) :=
      Finset.prod_congr rfl fun α _ => by rw [hpt α]; ring
    rw [hprod_eq, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [term]
    rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
  have hterm_ce : ∀ S ∈ J.powerset,
      lam[term S | Pstar.ms] =ᵐ[lam]
        if S = ∅ then fun p => (mW[F | DW.ms]) p.1 * ∏ α ∈ J, c α (A.x α.1.succ (p.2 α.2)) else 0 := by
    intro S hS
    have hSsub : S ⊆ J := Finset.mem_powerset.mp hS
    let pref : Ω → ℝ := fun p => (2 : ℝ) ^ S.card * ∏ α ∈ J \ S, c α (A.x α.1.succ (p.2 α.2))
    let body : Ω → ℝ := fun p => F p.1 * ∏ α ∈ S, g α (A.x α.1.succ (p.2 α.2))
    have hpref_m : Measurable[Pstar.ms] pref :=
      measurable_const.mul (Finset.measurable_fun_prod _ fun α _ => hc_Pstar α)
    have hbody_int : Integrable body lam :=
      wdr_integrable_of_abs_le lam _ ((hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun α _ =>
        (hg_m α).1.comp ((A.hx_mp α.1.succ).measurable.comp ((measurable_pi_apply α.2).comp measurable_snd)))) 1 fun p => by
          dsimp only [body]; rw [abs_mul]
          have h2 : |∏ α ∈ S, g α (A.x α.1.succ (p.2 α.2))| ≤ 1 := by
            simpa using (abs_prod_le_pow S (fun α => g α (A.x α.1.succ (p.2 α.2))) 1 le_rfl (fun α => (hg_m α).2 _))
          exact (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hterm_eq : term S = pref * body := rfl
    have hmul := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms)
      hpref_m.stronglyMeasurable (hterm_int S hS) hbody_int
    rw [hterm_eq]
    by_cases hSe : S = ∅
    · subst hSe; simp only [↓reduceIte]
      have hbody_eq : (fun p : Ω => F p.1 * ∏ α ∈ (∅ : Finset (Fin A.p × Fin K)), g α (A.x α.1.succ (p.2 α.2))) =
          fun p => F p.1 := funext fun p => by simp
      have hpref_eq : ∀ p, pref p = ∏ α ∈ J, c α (A.x α.1.succ (p.2 α.2)) := fun p => by simp [pref]
      rw [hbody_eq] at hmul
      filter_upwards [hmul, hW_ce F hF hF1] with p hmp hWp
      have hmp' : lam[pref * body | Pstar.ms] p = pref p * lam[fun p' => F p'.1 | Pstar.ms] p := by
        simpa [body, hbody_eq] using hmp
      rw [hmp', hpref_eq p, hWp, mul_comm]
    · simp only [hSe, ↓reduceIte]
      have hbody_zero : lam[body | Pstar.ms] =ᵐ[lam] 0 := by
        by_cases hSJ : S = J
        · subst hSJ; exact hcent_ce F hF hF1 g hg_m (fun α _ => hg_cent α)
        · have hlt : S.card < J.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hSJ⟩)
          obtain ⟨α₀, hα₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          have hih := hIH S hlt F hF hF1 g hg_m
          have hmp_α₀ : MeasurePreserving (fun p : Ω => A.x α₀.1.succ (p.2 α₀.2)) lam (A.μ α₀.1.succ) :=
            (A.hx_mp α₀.1.succ).comp ⟨(measurable_pi_apply α₀.2).comp measurable_snd, hslot α₀.2⟩
          have h0_α₀ : ∀ᵐ p ∂lam, ((A.μ α₀.1.succ)[g α₀ | (A.D α₀.1.succ).ms]) (A.x α₀.1.succ (p.2 α₀.2)) = 0 :=
            hmp_α₀.quasiMeasurePreserving.ae (p := fun x => ((A.μ α₀.1.succ)[g α₀ | (A.D α₀.1.succ).ms]) x = 0)
              (hg_cent α₀)
          filter_upwards [hih, h0_α₀] with p hp h0p
          change lam[body | Pstar.ms] p = 0
          rw [hp, Finset.prod_eq_zero hα₀ h0p, mul_zero]
      filter_upwards [hmul, hbody_zero] with p hmp hbp
      rw [hmp]; dsimp only [Pi.mul_apply, Pi.zero_apply]; rw [hbp]; simp
  have hsum_ce := condExp_finsetSum (μ := lam) (m := Pstar.ms) (s := J.powerset) hterm_int
  have hterm_all : ∀ᵐ p ∂lam, ∀ S ∈ J.powerset,
      lam[term S | Pstar.ms] p =
        if S = ∅ then (mW[F | DW.ms]) p.1 * ∏ α ∈ J, c α (A.x α.1.succ (p.2 α.2)) else 0 := by
    have h1 : ∀ S : Finset (Fin A.p × Fin K), ∀ᵐ p ∂lam, S ∈ J.powerset →
        lam[term S | Pstar.ms] p =
          if S = ∅ then (mW[F | DW.ms]) p.1 * ∏ α ∈ J, c α (A.x α.1.succ (p.2 α.2)) else 0 := fun S => by
      by_cases hS : S ∈ J.powerset
      · filter_upwards [hterm_ce S hS] with p hp _
        by_cases hSe : S = ∅
        · simp only [hSe, ↓reduceIte] at hp ⊢; exact hp
        · simp only [hSe, ↓reduceIte] at hp ⊢; exact hp
      · exact ae_of_all _ fun _ h => absurd h hS
    exact ae_all_iff.mpr h1
  have hc_pull_all : ∀ᵐ p ∂lam, ∀ α ∈ J,
      c α (A.x α.1.succ (p.2 α.2)) = ((A.μ α.1.succ)[f α | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) := by
    refine ae_all_iff.mpr fun α => ?_
    have hmp_α : MeasurePreserving (fun p : Ω => A.x α.1.succ (p.2 α.2)) lam (A.μ α.1.succ) :=
      (A.hx_mp α.1.succ).comp ⟨(measurable_pi_apply α.2).comp measurable_snd, hslot α.2⟩
    exact (hmp_α.quasiMeasurePreserving.ae_eq_comp (hc_ae α)).mono fun p hp _ => hp
  rw [hexpand]
  filter_upwards [hsum_ce, hterm_all, hc_pull_all] with p hsp htp hcp
  rw [hsp, Finset.sum_apply]
  have hsum_eq : ∑ S ∈ J.powerset, lam[term S | Pstar.ms] p =
      (mW[F | DW.ms]) p.1 * ∏ α ∈ J, c α (A.x α.1.succ (p.2 α.2)) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin A.p × Fin K))]
    · simpa using htp ∅ (Finset.empty_mem_powerset J)
    · intro S hS hne; simpa [hne] using htp S hS
    · intro h; exact absurd (Finset.empty_mem_powerset J) h
  rw [hsum_eq]
  congr 1
  exact Finset.prod_congr rfl fun α hα => hcp α hα

/-- Condition (3.2) of `[GHWXZ26, Lem. 3.2]` verified from the minimality induction hypothesis. -/
private theorem prop_3_6_cond_32_of_ih
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (A : AuxSystem) {K : ℕ}
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (J_rem : Finset (Fin A.p × Fin K)) (α : Fin A.p × Fin K) (hα_not : α ∉ J_rem)
    (hIH_rem : ∀ (F : O.Space → ℝ), Measurable F → (∀ w, |F w| ≤ 1) →
      ∀ (f : ∀ τ : Fin A.p × Fin K, A.X τ.1.succ → ℝ),
        (∀ τ, Measurable (f τ) ∧ ∀ x, |f τ x| ≤ 1) →
        lam[fun p => F p.1 * ∏ τ ∈ J_rem, f τ (A.x τ.1.succ (p.2 τ.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
          fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
            ∏ τ ∈ J_rem, ((A.μ τ.1.succ)[f τ | (A.D τ.1.succ).ms]) (A.x τ.1.succ (p.2 τ.2)))
    (hIH_ins : ∀ (F : O.Space → ℝ), Measurable F → (∀ w, |F w| ≤ 1) →
      ∀ (f : ∀ τ : Fin A.p × Fin K, A.X τ.1.succ → ℝ),
        (∀ τ, Measurable (f τ) ∧ ∀ x, |f τ x| ≤ 1) →
        lam[fun p => F p.1 * ∏ τ ∈ insert α J_rem, f τ (A.x τ.1.succ (p.2 τ.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
          fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
            ∏ τ ∈ insert α J_rem, ((A.μ τ.1.succ)[f τ | (A.D τ.1.succ).ms]) (A.x τ.1.succ (p.2 τ.2)))
    (h : A.X α.1.succ → ℝ) (hh : Measurable h) (hh1 : ∀ x, |h x| ≤ 1) :
    let Ω := O.Space × (Fin K → A.Y)
    let C : SubSigma Ω :=
      ((selPstar O DWc A K).sup (SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space))).sup
        (SubSigma.iSup fun τ : {τ // τ ∈ J_rem} =>
          SubSigma.comap (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2))
            ((A.hx_mp τ.1.1.succ).measurable.comp ((measurable_pi_apply τ.1.2).comp measurable_snd))
            (SubSigma.top (A.X τ.1.1.succ)))
    lam[fun p : Ω => h (A.x α.1.succ (p.2 α.2)) | C.ms] =ᵐ[lam]
      fun p => ((A.μ α.1.succ)[h | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) := by
  intro Ω C
  let Pstar := selPstar O DWc A K
  let DW := orbitDW O DWc
  have hmp_α : MeasurePreserving (fun p : Ω => A.x α.1.succ (p.2 α.2)) lam (A.μ α.1.succ) :=
    (A.hx_mp α.1.succ).comp ⟨(measurable_pi_apply α.2).comp measurable_snd, hslot α.2⟩
  let ch : A.X α.1.succ → ℝ := fun x => max (-1) (min 1 (((A.μ α.1.succ)[h | (A.D α.1.succ).ms]) x))
  have hch_m : Measurable[(A.D α.1.succ).ms] ch :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hch_1 : ∀ x, |ch x| ≤ 1 := fun x => abs_clamp_le _ _ zero_le_one
  have hch_ae : ch =ᵐ[A.μ α.1.succ] (A.μ α.1.succ)[h | (A.D α.1.succ).ms] := by
    filter_upwards [condExp_abs_le_ae (A.μ α.1.succ) (A.D α.1.succ) h hh 1 hh1] with x hx
    have hle := abs_le.mp hx
    simp [ch, min_eq_right hle.2, max_eq_right hle.1]
  have hch_Pstar : Measurable[Pstar.ms] (fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) := by
    have h1 : Measurable[(SubSigma.comap (fun p : Ω => p.2 α.2)
        ((measurable_pi_apply α.2).comp measurable_snd) A.P).ms]
        (fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) :=
      (hch_m.comp (comap_measurable (A.x α.1.succ))).mono (A.hD_le_P α.1.succ) le_rfl
        |>.comp (comap_measurable (fun p : Ω => p.2 α.2))
    exact h1.mono ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
      ((measurable_pi_apply l).comp measurable_snd) A.P).ms) α.2).trans le_sup_right) le_rfl
  have hh_int : Integrable (fun p : Ω => h (A.x α.1.succ (p.2 α.2))) lam :=
    wdr_integrable_of_abs_le lam _ (hh.comp hmp_α.measurable) 1 fun p => hh1 _
  have hch_int : Integrable (fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) lam :=
    wdr_integrable_of_abs_le lam _ ((hch_m.mono (A.D α.1.succ).le le_rfl).comp hmp_α.measurable) 1 fun p => hch_1 _
  let 𝒮 : Set (Set Ω) := {u | ∃ (SP : Set Ω) (SW : Set O.Space)
    (B : ∀ τ : {τ // τ ∈ J_rem}, Set (A.X τ.1.1.succ)),
    MeasurableSet[Pstar.ms] SP ∧ MeasurableSet SW ∧ (∀ τ, MeasurableSet (B τ)) ∧
    u = SP ∩ Prod.fst ⁻¹' SW ∩ ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ}
  have h𝒮_pi : IsPiSystem 𝒮 := by
    rintro _ ⟨SP₁, SW₁, B₁, hP₁, hW₁, hB₁, rfl⟩ _ ⟨SP₂, SW₂, B₂, hP₂, hW₂, hB₂, rfl⟩ _
    refine ⟨SP₁ ∩ SP₂, SW₁ ∩ SW₂, fun τ => B₁ τ ∩ B₂ τ,
      hP₁.inter hP₂, hW₁.inter hW₂, fun τ => (hB₁ τ).inter (hB₂ τ), ?_⟩
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    exact ⟨fun ⟨⟨⟨a1, b1⟩, c1⟩, ⟨⟨a2, b2⟩, c2⟩⟩ => ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, fun τ => ⟨c1 τ, c2 τ⟩⟩,
      fun ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, c⟩ => ⟨⟨⟨a1, b1⟩, fun τ => (c τ).1⟩, ⟨⟨a2, b2⟩, fun τ => (c τ).2⟩⟩⟩
  have h𝒮_gen : C.ms = MeasurableSpace.generateFrom 𝒮 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le (sup_le ?_ ?_) (iSup_le fun τ => ?_)
      · intro SP hSP
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨SP, Set.univ, fun _ => Set.univ, hSP, MeasurableSet.univ, fun _ => MeasurableSet.univ, by simp⟩
      · rintro _ ⟨SW, hSW, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, SW, fun _ => Set.univ, MeasurableSet.univ, hSW, fun _ => MeasurableSet.univ, by simp⟩
      · rintro _ ⟨B₀, hB₀, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, Set.univ, fun τ' => if h : τ' = τ then h ▸ B₀ else Set.univ,
            MeasurableSet.univ, MeasurableSet.univ,
            fun τ' => by
              by_cases h : τ' = τ
              · subst h; simp only [↓reduceDIte]; exact hB₀
              · simp [h], ?_⟩
        ext p; simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
        refine ⟨fun h τ' => ?_, fun h => by simpa using h τ⟩
        by_cases hτ : τ' = τ
        · subst hτ; simpa using h
        · simp [hτ]
    · rintro _ ⟨SP, SW, B, hSP, hSW, hB, rfl⟩
      have hle1 : Pstar.ms ≤ C.ms := (le_sup_left : Pstar.ms ≤ (Pstar.sup _).ms).trans le_sup_left
      have hle2 : (SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space)).ms ≤ C.ms :=
        (le_sup_right : (SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space)).ms ≤ (Pstar.sup _).ms).trans
          le_sup_left
      refine ((hle1 SP hSP).inter (hle2 _ ⟨SW, hSW, rfl⟩)).inter (MeasurableSet.iInter fun τ => ?_)
      exact (le_sup_right (a := (Pstar.sup _).ms)) _
        (le_iSup (fun τ' : {τ // τ ∈ J_rem} => (SubSigma.comap (fun p : Ω => A.x τ'.1.1.succ (p.2 τ'.1.2))
          ((A.hx_mp τ'.1.1.succ).measurable.comp ((measurable_pi_apply τ'.1.2).comp measurable_snd))
          (SubSigma.top _)).ms) τ _ ⟨B τ, hB τ, rfl⟩)
  have hbasic : ∀ u ∈ 𝒮,
      ∫ p in u, h (A.x α.1.succ (p.2 α.2)) ∂lam = ∫ p in u, ch (A.x α.1.succ (p.2 α.2)) ∂lam := by
    rintro _ ⟨SP, SW, B, hSP, hSW, hB, rfl⟩
    have hSP_amb : MeasurableSet SP := Pstar.le _ hSP
    have hu_amb : MeasurableSet (SP ∩ Prod.fst ⁻¹' SW ∩
        ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ) :=
      (hSP_amb.inter (measurable_fst hSW)).inter (MeasurableSet.iInter fun τ =>
        ((A.hx_mp τ.1.1.succ).measurable.comp ((measurable_pi_apply τ.1.2).comp measurable_snd)) (hB τ))
    let fB : ∀ τ : Fin A.p × Fin K, A.X τ.1.succ → ℝ := fun τ x =>
      if hτ : τ ∈ J_rem then (B ⟨τ, hτ⟩).indicator (fun _ => (1 : ℝ)) x
      else if hτa : τ = α then h (cast (by rw [hτa]) x) else 1
    have hfB : ∀ τ, Measurable (fB τ) ∧ ∀ x, |fB τ x| ≤ 1 := fun τ => by
      by_cases hτ : τ ∈ J_rem
      · simp only [fB, hτ, ↓reduceDIte]
        exact ⟨measurable_const.indicator (hB ⟨τ, hτ⟩), fun x => by by_cases hx : x ∈ B ⟨τ, hτ⟩ <;> simp [hx]⟩
      · by_cases hτa : τ = α
        · subst hτa; simp only [fB, hτ, ↓reduceDIte, cast_eq]; exact ⟨hh, hh1⟩
        · simp only [fB, hτ, hτa, ↓reduceDIte]; exact ⟨measurable_const, fun _ => by simp⟩
    let Fw : O.Space → ℝ := SW.indicator (fun _ => (1 : ℝ))
    have hFw_m : Measurable Fw := measurable_const.indicator hSW
    have hFw_1 : ∀ w, |Fw w| ≤ 1 := fun w => by by_cases hw : w ∈ SW <;> simp [Fw, hw]
    have hindL : (SP ∩ Prod.fst ⁻¹' SW ∩
        ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ).indicator
        (fun p : Ω => h (A.x α.1.succ (p.2 α.2))) =
        SP.indicator (fun p : Ω => Fw p.1 * ∏ τ ∈ insert α J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))) := by
      ext p
      have hfB_α : fB α (A.x α.1.succ (p.2 α.2)) = h (A.x α.1.succ (p.2 α.2)) := by
        simp [fB, hα_not]
      by_cases hpP : p ∈ SP
      · rw [Set.indicator_of_mem hpP, Finset.prod_insert hα_not, hfB_α]
        by_cases hpW : p.1 ∈ SW
        · by_cases hpB : ∀ τ : {τ // τ ∈ J_rem}, A.x τ.1.1.succ (p.2 τ.1.2) ∈ B τ
          · have hmem : p ∈ SP ∩ Prod.fst ⁻¹' SW ∩
                ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
              ⟨⟨hpP, hpW⟩, Set.mem_iInter.mpr hpB⟩
            have hprod1 : ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2)) = 1 :=
              Finset.prod_eq_one fun τ hτ => by simp [fB, hτ, hpB ⟨τ, hτ⟩]
            rw [Set.indicator_of_mem hmem, hprod1, mul_one]; simp [Fw, hpW]
          · push Not at hpB; obtain ⟨τ₀, hτ₀⟩ := hpB
            have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
                ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
              fun h => hτ₀ (Set.mem_iInter.mp h.2 τ₀)
            rw [Set.indicator_of_notMem hnot,
              Finset.prod_eq_zero τ₀.2 (by simp [fB, τ₀.2, hτ₀]), mul_zero, mul_zero]
        · have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
              ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
            fun h => hpW h.1.2
          rw [Set.indicator_of_notMem hnot]; simp [Fw, hpW]
      · have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
            ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
          fun h => hpP h.1.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpP]
    have hindR : (SP ∩ Prod.fst ⁻¹' SW ∩
        ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ).indicator
        (fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) =
        SP.indicator (fun p : Ω => ch (A.x α.1.succ (p.2 α.2)) *
          (Fw p.1 * ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2)))) := by
      ext p
      by_cases hpP : p ∈ SP
      · rw [Set.indicator_of_mem hpP]
        by_cases hpW : p.1 ∈ SW
        · by_cases hpB : ∀ τ : {τ // τ ∈ J_rem}, A.x τ.1.1.succ (p.2 τ.1.2) ∈ B τ
          · have hmem : p ∈ SP ∩ Prod.fst ⁻¹' SW ∩
                ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
              ⟨⟨hpP, hpW⟩, Set.mem_iInter.mpr hpB⟩
            have hprod1 : ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2)) = 1 :=
              Finset.prod_eq_one fun τ hτ => by simp [fB, hτ, hpB ⟨τ, hτ⟩]
            rw [Set.indicator_of_mem hmem, hprod1, mul_one]; simp [Fw, hpW]
          · push Not at hpB; obtain ⟨τ₀, hτ₀⟩ := hpB
            have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
                ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
              fun h => hτ₀ (Set.mem_iInter.mp h.2 τ₀)
            rw [Set.indicator_of_notMem hnot,
              Finset.prod_eq_zero τ₀.2 (by simp [fB, τ₀.2, hτ₀]), mul_zero, mul_zero]
        · have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
              ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
            fun h => hpW h.1.2
          rw [Set.indicator_of_notMem hnot]; simp [Fw, hpW]
      · have hnot : p ∉ SP ∩ Prod.fst ⁻¹' SW ∩
            ⋂ τ : {τ // τ ∈ J_rem}, (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2)) ⁻¹' B τ :=
          fun h => hpP h.1.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpP]
    rw [← integral_indicator hu_amb, ← integral_indicator hu_amb, hindL, hindR,
      integral_indicator hSP_amb, integral_indicator hSP_amb]
    have hL_int : Integrable (fun p : Ω => Fw p.1 * ∏ τ ∈ insert α J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))) lam :=
      wdr_integrable_of_abs_le lam _ ((hFw_m.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun τ _ =>
        (hfB τ).1.comp ((A.hx_mp τ.1.succ).measurable.comp ((measurable_pi_apply τ.2).comp measurable_snd)))) 1 fun p => by
          rw [abs_mul]
          have h1 : |∏ τ ∈ insert α J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 := by
            simpa using (abs_prod_le_pow (insert α J_rem) (fun τ => fB τ (A.x τ.1.succ (p.2 τ.2))) 1 le_rfl (fun τ => (hfB τ).2 _))
          exact (mul_le_mul (hFw_1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hR0_int : Integrable (fun p : Ω => Fw p.1 * ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))) lam :=
      wdr_integrable_of_abs_le lam _ ((hFw_m.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun τ _ =>
        (hfB τ).1.comp ((A.hx_mp τ.1.succ).measurable.comp ((measurable_pi_apply τ.2).comp measurable_snd)))) 1 fun p => by
          rw [abs_mul]
          have h1 : |∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 := by
            simpa using (abs_prod_le_pow J_rem (fun τ => fB τ (A.x τ.1.succ (p.2 τ.2))) 1 le_rfl (fun τ => (hfB τ).2 _))
          exact (mul_le_mul (hFw_1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hR_int : Integrable ((fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) *
        (fun p : Ω => Fw p.1 * ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2)))) lam :=
      wdr_integrable_of_abs_le lam _ (((hch_Pstar.mono Pstar.le le_rfl).mul ((hFw_m.comp measurable_fst).mul
        (Finset.measurable_fun_prod _ fun τ _ => (hfB τ).1.comp ((A.hx_mp τ.1.succ).measurable.comp
          ((measurable_pi_apply τ.2).comp measurable_snd)))))) 1 fun p => by
          dsimp only [Pi.mul_apply]; rw [abs_mul, abs_mul]
          have h1 : |∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 := by
            simpa using (abs_prod_le_pow J_rem (fun τ => fB τ (A.x τ.1.succ (p.2 τ.2))) 1 le_rfl (fun τ => (hfB τ).2 _))
          have h2 : |Fw p.1| * |∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 :=
            (mul_le_mul (hFw_1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
          exact (mul_le_mul (hch_1 _) h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans (by norm_num)
    have hR_ce := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms) hch_Pstar.stronglyMeasurable hR_int hR0_int
    have h1 := hIH_ins Fw hFw_m hFw_1 fB hfB
    have h2 := hIH_rem Fw hFw_m hFw_1 fB hfB
    have hfB_α_eq : fB α = h := funext fun x => by simp [fB, hα_not]
    have hch_pull := hmp_α.quasiMeasurePreserving.ae_eq_comp hch_ae
    have hR_eq : (fun p : Ω => ch (A.x α.1.succ (p.2 α.2)) *
        (Fw p.1 * ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2)))) =
        (fun p : Ω => ch (A.x α.1.succ (p.2 α.2))) *
          (fun p : Ω => Fw p.1 * ∏ τ ∈ J_rem, fB τ (A.x τ.1.succ (p.2 τ.2))) := rfl
    rw [hR_eq, ← setIntegral_condExp Pstar.le hL_int hSP,
      ← setIntegral_condExp Pstar.le hR_int hSP]
    refine setIntegral_congr_ae hSP_amb ?_
    filter_upwards [h1, h2, hR_ce, hch_pull] with p hp1 hp2 hpR hpc _
    rw [hp1, hpR]; dsimp only [Pi.mul_apply]; rw [hp2, Finset.prod_insert hα_not, hfB_α_eq]
    have hpc' : ch (A.x α.1.succ (p.2 α.2)) = ((A.μ α.1.succ)[h | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) := hpc
    rw [hpc']; ring
  have huniv : ∫ p, h (A.x α.1.succ (p.2 α.2)) ∂lam = ∫ p, ch (A.x α.1.succ (p.2 α.2)) ∂lam := by
    have h0 := hbasic Set.univ ⟨Set.univ, Set.univ, fun _ => Set.univ,
      MeasurableSet.univ, MeasurableSet.univ, fun _ => MeasurableSet.univ, by simp⟩
    simpa using h0
  have hall : ∀ u : Set Ω, MeasurableSet[C.ms] u →
      ∫ p in u, h (A.x α.1.succ (p.2 α.2)) ∂lam = ∫ p in u, ch (A.x α.1.succ (p.2 α.2)) ∂lam := by
    intro u hu
    induction u, hu using MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi with
    | empty => simp
    | basic u hu => exact hbasic u hu
    | compl u hu ih =>
      have hL := integral_add_compl (C.le u hu) hh_int
      have hR := integral_add_compl (C.le u hu) hch_int
      rw [ih, huniv] at hL
      exact add_left_cancel (hL.trans hR.symm)
    | iUnion fn hdisj hfn ih =>
      rw [integral_iUnion (fun n => C.le _ (hfn n)) hdisj hh_int.integrableOn,
        integral_iUnion (fun n => C.le _ (hfn n)) hdisj hch_int.integrableOn]
      exact tsum_congr ih
  have hPstar_le_C : Pstar.ms ≤ C.ms := (le_sup_left : Pstar.ms ≤ (Pstar.sup _).ms).trans le_sup_left
  have hce_ch := (ae_eq_condExp_of_forall_setIntegral_eq C.le hh_int
    (fun _ _ _ => hch_int.integrableOn) (fun u hu _ => (hall u hu).symm)
    (hch_Pstar.mono hPstar_le_C le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  exact hce_ch.trans (hmp_α.quasiMeasurePreserving.ae_eq_comp hch_ae)

set_option maxHeartbeats 800000 in
/-- Core contradiction step of Proposition 3.6 when `J` meets two distinct slots `i ≠ j`. -/
private theorem prop_3_6_contradiction
    (hPub : PublishedInputs)
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (hDWc : ∀ r : Fin O.r,
      let μr := mW.map (fun w => w r)
      haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply r)
      Ergodic (O.coordStep r 1) μr ∧ IsDistalFactor μr (O.coordStep r 1) (DWc r) ∧
        IsRelativelyWeaklyMixing μr (O.coordStep r 1) (DWc r))
    (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (L : ℕ → A.X 0 → ℕ) (hL : IsGoodSelector L) (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hev : ∀ (F : C(O.Space, ℝ)) (H : Fin K → A.Y → ℝ),
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (L (sub ℓ) (A.x 0 y)) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter A.S (b i * n) y)) ∂A.m)
        atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
      Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
      Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
        ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
          ∂A.m)
    (J : Finset (Fin A.p × Fin K))
    (α β : Fin A.p × Fin K) (hα : α ∈ J) (hβ : β ∈ J) (hslot_ne : α.2 ≠ β.2)
    (hIH : ∀ J' : Finset (Fin A.p × Fin K), J'.card < J.card →
      ∀ (F : O.Space → ℝ), Measurable F → (∀ w, |F w| ≤ 1) →
      ∀ (f : ∀ τ : Fin A.p × Fin K, A.X τ.1.succ → ℝ),
        (∀ τ, Measurable (f τ) ∧ ∀ x, |f τ x| ≤ 1) →
        lam[fun p => F p.1 * ∏ τ ∈ J', f τ (A.x τ.1.succ (p.2 τ.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
          fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
            ∏ τ ∈ J', ((A.μ τ.1.succ)[f τ | (A.D τ.1.succ).ms]) (A.x τ.1.succ (p.2 τ.2)))
    (F : C(O.Space, ℝ)) (hF1 : ∀ w, |F w| ≤ 1)
    (Φ : Fin K → A.Y → ℝ) (hΦ : ∀ l, Measurable[A.P.ms] (Φ l) ∧ ∀ y, |Φ l y| ≤ 1)
    (f : ∀ τ : Fin A.p × Fin K, A.X τ.1.succ → ℝ)
    (hf : ∀ τ, Measurable (f τ) ∧ ∀ x, |f τ x| ≤ 1)
    (hf_cent : ∀ τ ∈ J, (A.μ τ.1.succ)[f τ | (A.D τ.1.succ).ms] =ᵐ[A.μ τ.1.succ] 0) :
    ∫ p, F p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
      (∏ τ ∈ J, f τ (A.x τ.1.succ (p.2 τ.2))) ∂lam = 0 := by
  by_contra hne0
  let Ω := O.Space × (Fin K → A.Y)
  let R := selectedShift O A.Y A.S b
  let Pstar := selPstar O DWc A K
  let γ := α.1; let i := α.2
  let δ := β.1; let j := β.2
  have hαβ : α ≠ β := fun h => hslot_ne (congrArg Prod.snd h)
  let π₁ : Ω → A.X γ.succ := fun p => A.x γ.succ (p.2 i)
  let π₂ : Ω → A.X δ.succ := fun p => A.x δ.succ (p.2 j)
  have hπ₁ : MeasurePreserving π₁ lam (A.μ γ.succ) :=
    (A.hx_mp γ.succ).comp ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
  have hπ₂ : MeasurePreserving π₂ lam (A.μ δ.succ) :=
    (A.hx_mp δ.succ).comp ⟨(measurable_pi_apply j).comp measurable_snd, hslot j⟩
  let T₁ : A.X γ.succ ≃ᵐ A.X γ.succ := intIterEquiv (A.T γ.succ) (A.q γ.succ * b i)
  let T₂ : A.X δ.succ ≃ᵐ A.X δ.succ := intIterEquiv (A.T δ.succ) (A.q δ.succ * b j)
  have hT₁_mp : MeasurePreserving T₁ (A.μ γ.succ) (A.μ γ.succ) :=
    measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _
  have hT₂_mp : MeasurePreserving T₂ (A.μ δ.succ) (A.μ δ.succ) :=
    measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _
  have hπ₁_eq : ∀ p, π₁ (R p) = T₁ (π₁ p) := fun p => aux_x_intIter A γ.succ (b i) (p.2 i)
  have hπ₂_eq : ∀ p, π₂ (R p) = T₂ (π₂ p) := fun p => aux_x_intIter A δ.succ (b j) (p.2 j)
  have hD₁_inv : IsInvFactor T₁ (A.D γ.succ) := isInvFactor_intIterEquiv (A.hD_max γ.succ).2.1 _
  have hD₂_rwm : IsRelativelyWeaklyMixing (A.μ δ.succ) T₂ (A.D δ.succ) :=
    (hPub.ghwxz26_rwm_power (A.X δ.succ) (A.μ δ.succ) (A.T δ.succ) (A.hT_erg δ.succ).toMeasurePreserving
      (A.D δ.succ) (A.hD_max δ.succ).2.1).1 (A.hD_max δ.succ).2 (A.q δ.succ * b j)
      (mul_ne_zero (A.hq δ.succ) (hb0 j))
  let J_rem := (J.erase α).erase β
  let C : SubSigma Ω :=
    (Pstar.sup (SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space))).sup
      (SubSigma.iSup fun τ : {τ // τ ∈ J_rem} =>
        SubSigma.comap (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2))
          ((A.hx_mp τ.1.1.succ).measurable.comp ((measurable_pi_apply τ.1.2).comp measurable_snd))
          (SubSigma.top (A.X τ.1.1.succ)))
  have hPstar_inv : IsInvFactor R Pstar :=
    isInvFactor_of_isDistalFactor (selPstar_isDistalFactor O mW hmW_mp DWc (fun r => (hDWc r).2.1)
      A b lam hR hmW hslot)
  have hC_inv : IsInvFactor R C :=
    wdr_isInvFactor_sup R (wdr_isInvFactor_sup R hPstar_inv
      (isInvFactor_comap Prod.fst measurable_fst (fun _ => rfl) (wdr_isInvFactor_top O.homeo.toMeasurableEquiv)))
      (wdr_isInvFactor_iSup R fun τ =>
        isInvFactor_comap (fun p : Ω => A.x τ.1.1.succ (p.2 τ.1.2))
          ((A.hx_mp τ.1.1.succ).measurable.comp ((measurable_pi_apply τ.1.2).comp measurable_snd))
          (fun p => aux_x_intIter A τ.1.1.succ (b τ.1.2) (p.2 τ.1.2))
          (wdr_isInvFactor_top (intIterEquiv (A.T τ.1.1.succ) (A.q τ.1.1.succ * b τ.1.2))))
  have hD₁_le_Pstar : (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ≤ Pstar.ms := by
    have h1 : (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms =
        MeasurableSpace.comap (fun p : Ω => p.2 i) (SubSigma.comap (A.x γ.succ) (A.hx_mp _).measurable (A.D _)).ms := by
      simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
    rw [h1]
    exact ((MeasurableSpace.comap_mono (A.hD_le_P γ.succ)).trans
      (le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) A.P).ms) i)).trans le_sup_right
  have hD₂_le_Pstar : (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms ≤ Pstar.ms := by
    have h1 : (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms =
        MeasurableSpace.comap (fun p : Ω => p.2 j) (SubSigma.comap (A.x δ.succ) (A.hx_mp _).measurable (A.D _)).ms := by
      simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
    rw [h1]
    exact ((MeasurableSpace.comap_mono (A.hD_le_P δ.succ)).trans
      (le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) A.P).ms) j)).trans le_sup_right
  have hD₁_le_C : (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ≤ C.ms :=
    (hD₁_le_Pstar.trans le_sup_left).trans le_sup_left
  have hD₂_le_C : (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms ≤ C.ms :=
    (hD₂_le_Pstar.trans le_sup_left).trans le_sup_left
  -- Condition (3.2) for `π₁` and `π₂` via `prop_3_6_cond_32_of_ih`
  have hJrem_lt : J_rem.card < J.card :=
    ((Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩)).trans
      (Finset.card_erase_lt_of_mem hα))
  have hins_α : insert α J_rem = J.erase β := by
    ext τ; simp only [J_rem, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, _, h3⟩)
      · exact ⟨hαβ, hα⟩
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hτα : τ = α
      · exact Or.inl hτα
      · exact Or.inr ⟨h1, hτα, h2⟩
  have hins_β : insert β J_rem = J.erase α := by
    ext τ; simp only [J_rem, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, h2, h3⟩)
      · exact ⟨hαβ.symm, hβ⟩
      · exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hτβ : τ = β
      · exact Or.inl hτβ
      · exact Or.inr ⟨hτβ, h1, h2⟩
  have hcond32_1 : ∀ h : A.X γ.succ → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      lam[h ∘ π₁ | C.ms] =ᵐ[lam] fun p => ((A.μ γ.succ)[h | (A.D γ.succ).ms]) (π₁ p) := fun h hh hh1 =>
    prop_3_6_cond_32_of_ih O mW DWc A lam hslot J_rem α (by simp [J_rem])
      (hIH J_rem hJrem_lt)
      (by rw [hins_α]; exact hIH (J.erase β) (Finset.card_erase_lt_of_mem hβ)) h hh hh1
  have hcond32_2 : ∀ h : A.X δ.succ → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      lam[h ∘ π₂ | C.ms] =ᵐ[lam] fun p => ((A.μ δ.succ)[h | (A.D δ.succ).ms]) (π₂ p) := fun h hh hh1 =>
    prop_3_6_cond_32_of_ih O mW DWc A lam hslot J_rem β (by simp [J_rem])
      (hIH J_rem hJrem_lt)
      (by rw [hins_β]; exact hIH (J.erase α) (Finset.card_erase_lt_of_mem hα)) h hh hh1
  -- Condition (3.3): two-slot product over `D₁ ⊔ D₂` (from `lem_3_5_part2`) + domination (from `lem_3_5_part3`)
  have hcond33_prod : ∀ (h₁ : A.X γ.succ → ℝ) (h₂ : A.X δ.succ → ℝ),
      Measurable h₁ → (∀ x, |h₁ x| ≤ 1) → Measurable h₂ → (∀ x, |h₂ x| ≤ 1) →
      lam[fun p => h₁ (π₁ p) * h₂ (π₂ p) |
        (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ⊔
          (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms] =ᵐ[lam]
        fun p => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p) *
          ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p) := by
    intro h₁ h₂ hh₁ hh₁1 hh₂ hh₂1
    have hD12_le : (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ⊔
        (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms ≤ Pstar.ms :=
      sup_le hD₁_le_Pstar hD₂_le_Pstar
    have hh₁_role : Measurable[(A.roleSigma true).ms] (fun y => h₁ (A.x γ.succ y)) :=
      (hh₁.comp (comap_measurable (A.x γ.succ))).mono
        ((le_iSup (fun η : Fin A.p => (SubSigma.comap (A.x η.succ) (A.hx_mp η.succ).measurable
          (SubSigma.top _)).ms) γ).trans le_sup_right) le_rfl
    have hh₂_role : Measurable[(A.roleSigma true).ms] (fun y => h₂ (A.x δ.succ y)) :=
      (hh₂.comp (comap_measurable (A.x δ.succ))).mono
        ((le_iSup (fun η : Fin A.p => (SubSigma.comap (A.x η.succ) (A.hx_mp η.succ).measurable
          (SubSigma.top _)).ms) δ).trans le_sup_right) le_rfl
    have h2slot := lem_3_5_part2 hPub O mW hmW_mp DWc hDWc A b hb hb0 lam hR hmW hslot htwo
      i j hslot_ne true true (fun y => h₁ (A.x γ.succ y)) hh₁_role 1 (fun y => hh₁1 _)
      (fun y => h₂ (A.x δ.succ y)) hh₂_role 1 (fun y => hh₂1 _)
    have h1_P : A.m[fun y => h₁ (A.x γ.succ y) | A.P.ms] =ᵐ[A.m]
        fun y => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (A.x γ.succ y) := by
      let φ : ∀ η : Fin A.p, A.X η.succ → ℝ := fun η x =>
        if h : η = γ then h₁ (cast (by rw [h]) x) else 1
      have hφ : ∀ η, Measurable (φ η) ∧ ∀ x, |φ η x| ≤ 1 := fun η => by
        by_cases h : η = γ
        · subst h; simp only [φ, ↓reduceDIte, cast_eq]; exact ⟨hh₁, hh₁1⟩
        · simp only [φ, h, ↓reduceDIte]; exact ⟨measurable_const, fun _ => by simp⟩
      have hhl := A.hlaw1 (fun _ η => φ η) hφ
      have hL : (fun y => ∏ η : Fin A.p, φ η (A.x η.succ y)) = fun y => h₁ (A.x γ.succ y) := by
        funext y
        rw [Finset.prod_eq_single γ]
        · simp [φ]
        · intro η _ hne; simp [φ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR' : (fun y => ∏ η : Fin A.p, ((A.μ η.succ)[φ η | (A.D η.succ).ms]) (A.x η.succ y)) =
          fun y => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (A.x γ.succ y) := by
        funext y; rw [Finset.prod_eq_single γ]
        · have : φ γ = h₁ := funext fun x => by simp [φ]
          rw [this]
        · intro η _ hne
          have : φ η = fun _ => (1 : ℝ) := funext fun x => by simp [φ, hne]
          rw [this, condExp_const (A.D η.succ).le (1 : ℝ)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR'] at hhl; exact hhl
    have h2_P : A.m[fun y => h₂ (A.x δ.succ y) | A.P.ms] =ᵐ[A.m]
        fun y => ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (A.x δ.succ y) := by
      let φ : ∀ η : Fin A.p, A.X η.succ → ℝ := fun η x =>
        if h : η = δ then h₂ (cast (by rw [h]) x) else 1
      have hφ : ∀ η, Measurable (φ η) ∧ ∀ x, |φ η x| ≤ 1 := fun η => by
        by_cases h : η = δ
        · subst h; simp only [φ, ↓reduceDIte, cast_eq]; exact ⟨hh₂, hh₂1⟩
        · simp only [φ, h, ↓reduceDIte]; exact ⟨measurable_const, fun _ => by simp⟩
      have hhl := A.hlaw1 (fun _ η => φ η) hφ
      have hL : (fun y => ∏ η : Fin A.p, φ η (A.x η.succ y)) = fun y => h₂ (A.x δ.succ y) := by
        funext y
        rw [Finset.prod_eq_single δ]
        · simp [φ]
        · intro η _ hne; simp [φ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR' : (fun y => ∏ η : Fin A.p, ((A.μ η.succ)[φ η | (A.D η.succ).ms]) (A.x η.succ y)) =
          fun y => ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (A.x δ.succ y) := by
        funext y; rw [Finset.prod_eq_single δ]
        · have : φ δ = h₂ := funext fun x => by simp [φ]
          rw [this]
        · intro η _ hne
          have : φ η = fun _ => (1 : ℝ) := funext fun x => by simp [φ, hne]
          rw [this, condExp_const (A.D η.succ).le (1 : ℝ)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR'] at hhl; exact hhl
    have hPstar_eq : lam[fun p : Ω => h₁ (π₁ p) * h₂ (π₂ p) | Pstar.ms] =ᵐ[lam]
        fun p => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p) *
          ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p) := by
      have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
        ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
      have hmp_j : MeasurePreserving (fun p : Ω => p.2 j) lam A.m :=
        ⟨(measurable_pi_apply j).comp measurable_snd, hslot j⟩
      filter_upwards [h2slot, hmp_i.quasiMeasurePreserving.ae_eq_comp h1_P,
        hmp_j.quasiMeasurePreserving.ae_eq_comp h2_P] with p hp h1p h2p
      have h1p' : A.m[fun y => h₁ (A.x γ.succ y) | A.P.ms] (p.2 i) =
          ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p) := h1p
      have h2p' : A.m[fun y => h₂ (A.x δ.succ y) | A.P.ms] (p.2 j) =
          ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p) := h2p
      rw [hp, h1p', h2p']
    have hrhs_m : StronglyMeasurable[(SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ⊔
        (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms]
        (fun p : Ω => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p) *
          ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p)) :=
      ((stronglyMeasurable_condExp.measurable.comp (comap_measurable π₁)).mono le_sup_left le_rfl).mul
        ((stronglyMeasurable_condExp.measurable.comp (comap_measurable π₂)).mono le_sup_right le_rfl)
        |>.stronglyMeasurable
    have hrhs_int : Integrable (fun p : Ω => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p) *
        ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p)) lam := by
      have hm1 : MemLp (fun p => ((A.μ γ.succ)[h₁ | (A.D γ.succ).ms]) (π₁ p)) 2 lam :=
        ((wdr_memLp_two_of_top (memLp_top_of_bound hh₁.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh₁1 x))).condExp one_le_two).comp_measurePreserving hπ₁
      have hm2 : MemLp (fun p => ((A.μ δ.succ)[h₂ | (A.D δ.succ).ms]) (π₂ p)) 2 lam :=
        ((wdr_memLp_two_of_top (memLp_top_of_bound hh₂.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh₂1 x))).condExp one_le_two).comp_measurePreserving hπ₂
      exact hm1.integrable_mul hm2
    have htower := condExp_condExp_of_le hD12_le Pstar.le (μ := lam) (f := fun p => h₁ (π₁ p) * h₂ (π₂ p))
    have hproj := condExp_congr_ae (m := (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms ⊔
      (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).ms) hPstar_eq
    have hsm_eq := condExp_of_stronglyMeasurable (sup_le (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).le
      (SubSigma.comap π₂ hπ₂.measurable (A.D δ.succ)).le) hrhs_m hrhs_int
    exact (htower.symm.trans hproj).trans (EventuallyEq.of_eq hsm_eq)
  have hcond33_dom : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A₁ : Set (A.X γ.succ)) (A₂ : Set (A.X δ.succ)),
      MeasurableSet A₁ → MeasurableSet A₂ →
      (lam (π₁ ⁻¹' A₁ ∩ π₂ ⁻¹' A₂)).toReal ≤ C₀ * (A.μ γ.succ A₁).toReal * (A.μ δ.succ A₂).toReal := by
    have hc_ne : A.q δ.succ * (b j - b i) ≠ 0 :=
      mul_ne_zero (A.hq δ.succ) (sub_ne_zero.mpr fun h => hslot_ne (hb h).symm)
    refine ⟨(|A.q δ.succ * (b j - b i)| : ℝ), by exact_mod_cast abs_pos.mpr hc_ne, fun A₁ A₂ hA₁ hA₂ => ?_⟩
    exact lem_3_5_part3 hPub O A b hb lam htwo γ.succ δ.succ i j hslot_ne A₁ A₂ hA₁ hA₂
  -- Define `G` and extract `KG = E_lam(G | π₁)`
  let G : Ω → ℝ := fun p =>
    F p.1 * (∏ l : Fin K, Φ l (p.2 l)) * ∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (p.2 τ.2))
  have hG_C2 : Measurable[(SubSigma.comap π₂ hπ₂.measurable (SubSigma.top (A.X δ.succ))).ms ⊔ C.ms] G := by
    have hF_m : Measurable[(SubSigma.comap π₂ hπ₂.measurable (SubSigma.top (A.X δ.succ))).ms ⊔ C.ms]
        (fun p : Ω => F p.1) :=
      (F.continuous.measurable.comp (comap_measurable Prod.fst)).mono
        ((le_sup_right.trans le_sup_left).trans le_sup_right) le_rfl
    have hΦ_m : Measurable[(SubSigma.comap π₂ hπ₂.measurable (SubSigma.top (A.X δ.succ))).ms ⊔ C.ms]
        (fun p : Ω => ∏ l : Fin K, Φ l (p.2 l)) := by
      refine Finset.measurable_fun_prod _ fun l _ => ?_
      exact ((hΦ l).1.comp (comap_measurable (fun p : Ω => p.2 l))).mono
        ((((le_iSup (fun l' : Fin K => (SubSigma.comap (fun p : Ω => p.2 l')
          ((measurable_pi_apply l').comp measurable_snd) A.P).ms) l).trans le_sup_right).trans
          le_sup_left).trans le_sup_left |>.trans le_sup_right) le_rfl
    have hf_m : Measurable[(SubSigma.comap π₂ hπ₂.measurable (SubSigma.top (A.X δ.succ))).ms ⊔ C.ms]
        (fun p : Ω => ∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (p.2 τ.2))) := by
      refine Finset.measurable_fun_prod _ fun τ hτ => ?_
      by_cases hτβ : τ = β
      · exact ((hf τ).1.comp (comap_measurable (fun p : Ω => A.x τ.1.succ (p.2 τ.2)))).mono
          (by rw [hτβ]; exact le_sup_left) le_rfl
      · have hmem : τ ∈ J_rem := Finset.mem_erase.mpr ⟨hτβ, hτ⟩
        exact ((hf τ).1.comp (comap_measurable (fun p : Ω => A.x τ.1.succ (p.2 τ.2)))).mono
          (((le_iSup (fun τ' : {τ // τ ∈ J_rem} =>
            (SubSigma.comap (fun p : Ω => A.x τ'.1.1.succ (p.2 τ'.1.2))
              ((A.hx_mp τ'.1.1.succ).measurable.comp ((measurable_pi_apply τ'.1.2).comp measurable_snd))
              (SubSigma.top _)).ms) ⟨τ, hmem⟩).trans le_sup_right).trans le_sup_right) le_rfl
    exact (hF_m.mul hΦ_m).mul hf_m
  have hG_amb : Measurable G := hG_C2.mono (sup_le (SubSigma.comap π₂ hπ₂.measurable (SubSigma.top _)).le C.le) le_rfl
  have hG_1 : ∀ p, |G p| ≤ 1 := fun p => by
    dsimp only [G]; rw [abs_mul, abs_mul]
    have h1 : |∏ l : Fin K, Φ l (p.2 l)| ≤ 1 := by
      simpa using (abs_prod_le_pow Finset.univ (fun l => Φ l (p.2 l)) 1 le_rfl (fun l => (hΦ l).2 _))
    have h2 : |∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 := by
      simpa using (abs_prod_le_pow (J.erase α) (fun τ => f τ (A.x τ.1.succ (p.2 τ.2))) 1 le_rfl (fun τ => (hf τ).2 _))
    exact (mul_le_mul ((mul_le_mul (hF1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)) h2
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hG_ceD₁ : lam[G | (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms] =ᵐ[lam] 0 := by
    have hG_Pstar : lam[G | Pstar.ms] =ᵐ[lam] 0 := by
      let pref : Ω → ℝ := fun p => ∏ l : Fin K, Φ l (p.2 l)
      let body : Ω → ℝ := fun p => F p.1 * ∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (p.2 τ.2))
      have hpref_m : Measurable[Pstar.ms] pref :=
        Finset.measurable_fun_prod _ fun l _ =>
          ((hΦ l).1.comp (comap_measurable (fun p : Ω => p.2 l))).mono
            ((le_iSup (fun l' : Fin K => (SubSigma.comap (fun p : Ω => p.2 l')
              ((measurable_pi_apply l').comp measurable_snd) A.P).ms) l).trans le_sup_right) le_rfl
      have hbody_int : Integrable body lam :=
        wdr_integrable_of_abs_le lam _ ((F.continuous.measurable.comp measurable_fst).mul
          (Finset.measurable_fun_prod _ fun τ _ => (hf τ).1.comp
            ((A.hx_mp τ.1.succ).measurable.comp ((measurable_pi_apply τ.2).comp measurable_snd)))) 1 fun p => by
          dsimp only [body]; rw [abs_mul]
          have h2 : |∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (p.2 τ.2))| ≤ 1 := by
            simpa using (abs_prod_le_pow (J.erase α) (fun τ => f τ (A.x τ.1.succ (p.2 τ.2))) 1 le_rfl (fun τ => (hf τ).2 _))
          exact (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hG_eq : G = pref * body := funext fun p => by dsimp only [G, pref, body, Pi.mul_apply]; ring
      have hmul := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms) hpref_m.stronglyMeasurable
        (by rw [← hG_eq]; exact wdr_integrable_of_abs_le lam G hG_amb 1 hG_1) hbody_int
      have hih := hIH (J.erase α) (Finset.card_erase_lt_of_mem hα) F F.continuous.measurable hF1 f hf
      have hβ_mem : β ∈ J.erase α := Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩
      have h0_β := hπ₂.quasiMeasurePreserving.ae (p := fun x => ((A.μ δ.succ)[f β | (A.D δ.succ).ms]) x = 0)
        (hf_cent β hβ)
      rw [hG_eq]
      filter_upwards [hmul, hih, h0_β] with p hmp hip h0p
      have h0p' : ((A.μ β.1.succ)[f β | (A.D β.1.succ).ms]) (A.x β.1.succ (p.2 β.2)) = 0 := h0p
      rw [hmp]; dsimp only [Pi.mul_apply]; rw [hip, Finset.prod_eq_zero hβ_mem h0p', mul_zero, mul_zero]; rfl
    have htower := condExp_condExp_of_le hD₁_le_Pstar Pstar.le (μ := lam) (f := G)
    have hproj := condExp_congr_ae (m := (SubSigma.comap π₁ hπ₁.measurable (A.D γ.succ)).ms) hG_Pstar
    exact (htower.symm.trans hproj).trans (EventuallyEq.of_eq condExp_zero)
  obtain ⟨KG, hKG_m, hKG_1, hKG_eq⟩ := exists_condExp_pushforward π₁ hπ₁ G hG_amb hG_1
  obtain ⟨IsJoiningRegular, hLem32, hProp41⟩ := hPub.ghwxz26_lem_3_2_prop_4_1
  have hKG_reg : IsJoiningRegular (A.X γ.succ) (A.μ γ.succ) T₁ (A.D γ.succ) KG :=
    hLem32 Ω (A.X γ.succ) (A.X δ.succ) lam (A.μ γ.succ) (A.μ δ.succ) R T₁ T₂
      hR hT₁_mp hT₂_mp (A.D γ.succ) (A.D δ.succ) hD₁_inv hD₂_rwm
      π₁ π₂ hπ₁ hπ₁_eq hπ₂ hπ₂_eq C hC_inv hD₁_le_C hD₂_le_C
      hcond32_1 hcond32_2 hcond33_prod hcond33_dom G KG hG_C2 hG_1 hG_ceD₁ hKG_m hKG_1 hKG_eq
  -- Show `∫ p, KG (π₁ p) * G p ∂lam = ∫ x, KG x * KG x ∂(A.μ γ.succ) > 0`
  have hKG_pos : 0 < ∫ p, KG (π₁ p) * G p ∂lam := by
    rw [hKG_eq KG hKG_m hKG_1]
    have hnn : 0 ≤ ∫ x, KG x * KG x ∂(A.μ γ.succ) := integral_nonneg fun x => mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hne0 ?_
    have hKG_zero : KG =ᵐ[A.μ γ.succ] 0 := by
      have hsq := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (KG x))
        (wdr_integrable_of_abs_le _ _ (hKG_m.mul hKG_m) 1 fun x => by
          rw [abs_mul]; exact (mul_le_mul (hKG_1 x) (hKG_1 x) (abs_nonneg _) zero_le_one).trans (by norm_num))).mp h0.symm
      filter_upwards [hsq] with x hx
      exact mul_self_eq_zero.mp hx
    have hcorr : ∫ p, F p.1 * (∏ l : Fin K, Φ l (p.2 l)) *
        (∏ τ ∈ J, f τ (A.x τ.1.succ (p.2 τ.2))) ∂lam = ∫ p, f α (π₁ p) * G p ∂lam := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [G, π₁]
      rw [← Finset.mul_prod_erase J _ hα]; ring
    rw [hcorr, hKG_eq (f α) (hf α).1 (hf α).2]
    have hz : (fun x => f α x * KG x) =ᵐ[A.μ γ.succ] 0 := hKG_zero.mono fun x hx => by simp [hx]
    rw [integral_congr_ae hz]; simp
  -- Apply `hProp41` to `KG` and auxiliary speeds `c_r = q_γ * b_l` for `(γ, l) ∈ J \ {α}`
  let sList : Finset (Fin K) := (Finset.univ.erase i).filter (fun l => (γ, l) ∈ J)
  let s : ℕ := sList.card
  let eS : Fin s ≃ {l : Fin K // l ∈ sList} := sList.equivFin.symm
  let c_spd : Fin s → ℤ := fun r => A.q γ.succ * b (eS r).1
  have hc_inj : Function.Injective c_spd := fun r₁ r₂ h => by
    have h1 : b (eS r₁).1 = b (eS r₂).1 := mul_left_cancel₀ (A.hq γ.succ) h
    exact eS.injective (Subtype.ext (hb h1))
  have hc_ne : ∀ r, c_spd r ≠ 0 ∧ c_spd r ≠ A.q γ.succ * b i := fun r => by
    refine ⟨mul_ne_zero (A.hq γ.succ) (hb0 _), fun h => ?_⟩
    have h1 : (eS r).1 = i := hb (mul_left_cancel₀ (A.hq γ.succ) h)
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (eS r).2).1).1 h1
  let f_s : Fin s → A.X γ.succ → ℝ := fun r => f (γ, (eS r).1)
  have hf_s : ∀ r, Measurable (f_s r) ∧ ∀ x, |f_s r x| ≤ 1 := fun r => hf _
  obtain ⟨CN, hCN, hCN_bd, hCN_zero⟩ := hProp41 (A.X γ.succ) (A.μ γ.succ) (A.T γ.succ)
    (A.hT_erg γ.succ) (A.D γ.succ) (A.hD_max γ.succ) (A.q γ.succ * b i)
    (mul_ne_zero (A.hq γ.succ) (hb0 i)) KG hKG_m hKG_1 hKG_reg s c_spd hc_inj hc_ne f_s hf_s
  -- Define `u n x` and `v n y` matching `hev` and `resampling_good_selector_tendsto_zero`
  let u : ℕ → A.X γ.succ → ℝ := fun n x =>
    KG (intIter (A.T γ.succ) (A.q γ.succ * b i * n) x) *
      ∏ r : Fin s, f_s r (intIter (A.T γ.succ) (c_spd r * n) x)
  let J_other := (J.erase α).filter (fun τ => τ.1 ≠ γ)
  let v : ℕ → A.Y → ℝ := fun n y =>
    F (O.point n) * (∏ l : Fin K, Φ l (intIter A.S (b l * n) y)) *
      ∏ τ ∈ J_other, f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))
  have hu_m : ∀ n, Measurable (u n) := fun n =>
    (hKG_m.comp (measurable_intIter _ _)).mul
      (Finset.measurable_fun_prod _ fun r _ => (hf_s r).1.comp (measurable_intIter _ _))
  have hu1 : ∀ n x, |u n x| ≤ 1 := fun n x => by
    dsimp only [u]; rw [abs_mul]
    have h2 : |∏ r : Fin s, f_s r (intIter (A.T γ.succ) (c_spd r * n) x)| ≤ 1 := by
      simpa using (abs_prod_le_pow Finset.univ (fun r => f_s r (intIter (A.T γ.succ) (c_spd r * n) x))
        1 le_rfl (fun r => (hf_s r).2 _))
    exact (mul_le_mul (hKG_1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
  let G_other : SubSigma A.Y := A.P.sup (SubSigma.iSup fun η : {η : Fin A.p // η ≠ γ} =>
    SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top (A.X η.1.succ)))
  have hv_m : ∀ n, Measurable[G_other.ms] (v n) := fun n => by
    refine (measurable_const.mul (Finset.measurable_fun_prod _ fun l _ => ?_)).mul
      (Finset.measurable_fun_prod _ fun τ hτ => ?_)
    · exact ((hΦ l).1.comp (measurable_of_isInvFactor
        (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) (b l * n)))).mono
        le_sup_left le_rfl
    · have hne : τ.1 ≠ γ := (Finset.mem_filter.mp hτ).2
      have hrew : (fun y => f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))) =
          fun y => f τ (intIter (A.T τ.1.succ) (A.q τ.1.succ * (b τ.2 * n)) (A.x τ.1.succ y)) :=
        funext fun y => congrArg (f τ) (aux_x_intIter A τ.1.succ (b τ.2 * n) y)
      rw [hrew]
      exact (((hf τ).1.comp (measurable_intIter _ _)).comp (comap_measurable (A.x τ.1.succ))).mono
        ((le_iSup (fun η : {η : Fin A.p // η ≠ γ} =>
          (SubSigma.comap (A.x η.1.succ) (A.hx_mp η.1.succ).measurable (SubSigma.top _)).ms)
          ⟨τ.1, hne⟩).trans le_sup_right) le_rfl
  have hv1 : ∀ n y, |v n y| ≤ 1 := fun n y => by
    dsimp only [v]; rw [abs_mul, abs_mul]
    have h1 : |∏ l : Fin K, Φ l (intIter A.S (b l * n) y)| ≤ 1 := by
      simpa using (abs_prod_le_pow Finset.univ (fun l => Φ l (intIter A.S (b l * n) y)) 1 le_rfl (fun l => (hΦ l).2 _))
    have h2 : |∏ τ ∈ J_other, f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))| ≤ 1 := by
      simpa using (abs_prod_le_pow J_other (fun τ => f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))) 1 le_rfl (fun τ => (hf τ).2 _))
    exact (mul_le_mul ((mul_le_mul (hF1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)) h2
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hvanish := resampling_good_selector_tendsto_zero A γ L hL sub hsub u hu_m hu1 v hv_m hv1
    CN hCN hCN_bd hCN_zero
  -- Meanwhile `hev` evaluates the signed integrals to `∫ p, KG (π₁ p) * G p ∂lam > 0`!
  let H : Fin K → A.Y → ℝ := fun l y =>
    Φ l y * (if l = i then KG (A.x γ.succ y) else 1) *
      ∏ τ ∈ (J.erase α).filter (fun τ => τ.2 = l), f τ (A.x τ.1.succ y)
  have hH : ∀ l, Measurable (H l) ∧ ∃ M : ℝ, ∀ y, |H l y| ≤ M := fun l => by
    refine ⟨(((hΦ l).1.mono A.P.le le_rfl).mul ?_).mul
      (Finset.measurable_fun_prod _ fun τ _ => (hf τ).1.comp (A.hx_mp τ.1.succ).measurable), 1, fun y => ?_⟩
    · by_cases hl : l = i
      · simp only [hl, ↓reduceIte]; exact hKG_m.comp (A.hx_mp γ.succ).measurable
      · simp only [hl, ↓reduceIte]; exact measurable_const
    · dsimp only [H]; rw [abs_mul, abs_mul]
      have hmid : |if l = i then KG (A.x γ.succ y) else 1| ≤ 1 := by
        by_cases hl : l = i <;> simp [hl, hKG_1]
      have hpr : |∏ τ ∈ (J.erase α).filter (fun τ => τ.2 = l), f τ (A.x τ.1.succ y)| ≤ 1 := by
        simpa using (abs_prod_le_pow ((J.erase α).filter (fun τ => τ.2 = l))
          (fun τ => f τ (A.x τ.1.succ y)) 1 le_rfl (fun τ => (hf τ).2 _))
      exact (mul_le_mul ((mul_le_mul ((hΦ l).2 _) hmid (abs_nonneg _) zero_le_one).trans (by norm_num))
        hpr (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hev_ap := hev F H hH
  -- Check pointwise product identity for both `p ∈ Ω` and `(n, y)`
  have hprod_fib : ∀ (y : Fin K → A.Y),
      (∏ l : Fin K, H l (y l)) =
        (∏ l : Fin K, Φ l (y l)) * KG (A.x γ.succ (y i)) *
          ∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (y τ.2)) := fun y => by
    dsimp only [H]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hKG_prod : (∏ l : Fin K, if l = i then KG (A.x γ.succ (y l)) else 1) = KG (A.x γ.succ (y i)) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro l _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJ_prod : (∏ l : Fin K, ∏ τ ∈ (J.erase α).filter (fun τ => τ.2 = l), f τ (A.x τ.1.succ (y l))) =
        ∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (y τ.2)) := by
      have h1 : ∀ l : Fin K, ∏ τ ∈ (J.erase α).filter (fun τ => τ.2 = l), f τ (A.x τ.1.succ (y l)) =
          ∏ τ ∈ (J.erase α).filter (fun τ => τ.2 = l), f τ (A.x τ.1.succ (y τ.2)) := fun l =>
        Finset.prod_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]
      simp_rw [h1]
      exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hKG_prod, hJ_prod]
  have hlim_eq : ∫ p, F p.1 * ∏ l : Fin K, H l (p.2 l) ∂lam = ∫ p, KG (π₁ p) * G p ∂lam :=
    integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [hprod_fib p.2]; dsimp only [G, π₁]; ring)
  have hterm_eq : ∀ (n : ℕ) (y : A.Y),
      F (O.point n) * ∏ l : Fin K, H l (intIter A.S (b l * n) y) = u n (A.x γ.succ y) * v n y := by
    intro n y
    rw [hprod_fib (fun l => intIter A.S (b l * n) y)]
    -- Split `J.erase α` into `τ.1 = γ` (matches `sList`) and `τ.1 ≠ γ` (`J_other`)
    have hsplit_J : (∏ τ ∈ J.erase α, f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))) =
        (∏ r : Fin s, f_s r (intIter (A.T γ.succ) (c_spd r * n) (A.x γ.succ y))) *
        (∏ τ ∈ J_other, f τ (A.x τ.1.succ (intIter A.S (b τ.2 * n) y))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (J.erase α) (fun τ => τ.1 = γ)]
      congr 1
      refine Finset.prod_bij (fun τ hτ => eS.symm ⟨τ.2, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by
            have h1 := Finset.mem_filter.mp hτ
            have h2 := (Finset.mem_erase.mp h1.1).1
            exact h2 (Prod.ext h1.2 h), Finset.mem_univ _⟩,
            by rw [← (Finset.mem_filter.mp hτ).2]; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hτ).1).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun τ₁ hτ₁ τ₂ hτ₂ h => by
          have hsnd := congrArg Subtype.val (eS.symm.injective h)
          exact Prod.ext ((Finset.mem_filter.mp hτ₁).2.trans (Finset.mem_filter.mp hτ₂).2.symm) hsnd)
        (fun r _ => ⟨(γ, (eS r).1), Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (eS r).2).1).1 (congrArg Prod.snd h),
            (Finset.mem_filter.mp (eS r).2).2⟩, rfl⟩, by simp⟩)
        (fun τ hτ => by
          have h1 : τ.1 = γ := (Finset.mem_filter.mp hτ).2
          dsimp only [f_s, c_spd]
          cases τ with | mk γ' l =>
            dsimp only at h1 ⊢; subst h1
            have hl : (eS (eS.symm ⟨l, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨fun h => by
                  have h1 := Finset.mem_filter.mp hτ
                  have h2 := (Finset.mem_erase.mp h1.1).1
                  exact h2 (Prod.ext h1.2 h), Finset.mem_univ _⟩,
                  by rw [← (Finset.mem_filter.mp hτ).2]; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hτ).1).2⟩⟩)).1 = l :=
              congrArg Subtype.val (eS.apply_symm_apply _)
            rw [hl, aux_x_intIter A γ.succ (b l * n) y, mul_assoc])
    rw [hsplit_J, aux_x_intIter A γ.succ (b i * n) y, ← mul_assoc (A.q γ.succ) (b i)]
    dsimp only [u, v]; ring
  -- Conclude `∫ p, KG (π₁ p) * G p ∂lam = 0`, contradicting `hKG_pos`!
  have hlim_zero : Tendsto (fun ℓ => ∫ y, cesaro (L (sub ℓ) (A.x 0 y))
      (fun n => F (O.point n) * ∏ l : Fin K, H l (intIter A.S (b l * n) y)) ∂A.m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun ℓ => ?_) hvanish
    rw [Real.norm_eq_abs]
    have heq_ℓ : (fun y => cesaro (L (sub ℓ) (A.x 0 y))
        (fun n => F (O.point n) * ∏ l : Fin K, H l (intIter A.S (b l * n) y))) =
        fun y => cesaro (L (sub ℓ) (A.x 0 y)) (fun n => u n (A.x γ.succ y) * v n y) := by
      funext y; congr 1; funext n; exact hterm_eq n y
    rw [heq_ℓ]
    exact abs_integral_le_integral_abs
  have hzero : ∫ p, KG (π₁ p) * G p ∂lam = 0 := by
    rw [← hlim_eq]
    exact tendsto_nhds_unique hev_ap hlim_zero
  linarith

/-- **Proposition 3.6**: Joint conditional independence of `W` and all additional coordinates
given `P^*` under every selected law `lam`. -/
private theorem prop_3_6_add_indep
    (hPub : PublishedInputs)
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (hDWc : ∀ r : Fin O.r,
      let μr := mW.map (fun w => w r)
      haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply r)
      Ergodic (O.coordStep r 1) μr ∧ IsDistalFactor μr (O.coordStep r 1) (DWc r) ∧
        IsRelativelyWeaklyMixing μr (O.coordStep r 1) (DWc r))
    (hDW_cond : ∀ (ψ : O.Space → ℂ), Measurable[(orbitDW O DWc).ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ r : Fin O.r, O.K r → ℂ),
        (∀ r, Measurable (φ r) ∧ MemLp (φ r) ⊤ (mW.map (fun w : O.Space => w r))) →
        ∫ w, ψ w * (∏ r : Fin O.r, φ r (w r)) ∂mW =
        ∫ w, ψ w * (∏ r : Fin O.r,
          ((mW.map (fun w' : O.Space => w' r))[φ r | (DWc r).ms]) (w r)) ∂mW)
    (A : AuxSystem) {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (L : ℕ → A.X 0 → ℕ) (hL : IsGoodSelector L) (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hev : ∀ (F : C(O.Space, ℝ)) (H : Fin K → A.Y → ℝ),
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (L (sub ℓ) (A.x 0 y)) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter A.S (b i * n) y)) ∂A.m)
        atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (hWslot : ∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
      Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m))
    (htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
      Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
      Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
        ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
          ∂A.m)
    (J : Finset (Fin A.p × Fin K))
    (F : O.Space → ℝ) (hF : Measurable F) (hF1 : ∀ w, |F w| ≤ 1)
    (f : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ)
    (hf : ∀ α, Measurable (f α) ∧ ∀ x, |f α x| ≤ 1) :
    lam[fun p => F p.1 * ∏ α ∈ J, f α (A.x α.1.succ (p.2 α.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => (mW[F | (orbitDW O DWc).ms]) p.1 *
        ∏ α ∈ J, ((A.μ α.1.succ)[f α | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) := by
  have hW_ce : ∀ (F' : O.Space → ℝ), Measurable F' → (∀ w, |F' w| ≤ 1) →
      lam[fun p => F' p.1 | (selPstar O DWc A K).ms] =ᵐ[lam]
        fun p => (mW[F' | (orbitDW O DWc).ms]) p.1 := fun F' hF' hF'1 => by
    have h1 := lem_3_5_part1 hPub O mW hmW_mp DWc hDWc hDW_cond A b hb0 lam hR hmW hslot hWslot
      ⟨0, hK⟩ false F' hF' 1 hF'1 (fun _ => 1) measurable_const 1 (fun _ => by simp)
    simpa [condExp_const A.P.le (1 : ℝ)] using h1
  -- Strong induction on `n = J.card`
  suffices hInd : ∀ n : ℕ, ∀ J' : Finset (Fin A.p × Fin K), J'.card = n →
      ∀ (F' : O.Space → ℝ), Measurable F' → (∀ w, |F' w| ≤ 1) →
      ∀ (f' : ∀ α : Fin A.p × Fin K, A.X α.1.succ → ℝ),
        (∀ α, Measurable (f' α) ∧ ∀ x, |f' α x| ≤ 1) →
        lam[fun p => F' p.1 * ∏ α ∈ J', f' α (A.x α.1.succ (p.2 α.2)) | (selPstar O DWc A K).ms] =ᵐ[lam]
          fun p => (mW[F' | (orbitDW O DWc).ms]) p.1 *
            ∏ α ∈ J', ((A.μ α.1.succ)[f' α | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2)) from
    hInd J.card J rfl F hF hF1 f hf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J' hcard F' hF' hF'1 f' hf'
    by_cases htwo_slots : ∃ α ∈ J', ∃ β ∈ J', α.2 ≠ β.2
    · obtain ⟨α, hα, β, hβ, hslot_ne⟩ := htwo_slots
      refine prop_3_6_condExp_of_centered O mW DWc A lam hmW hslot hW_ce J'
        (fun J'' hlt => ih J''.card (hcard ▸ hlt) J'' rfl)
        (fun Fc hFc1 Φ hΦ g hg hg_cent =>
          prop_3_6_contradiction hPub O mW hmW_mp DWc hDWc A b hb hb0 L hL sub hsub lam hR hev
            hmW hslot htwo J' α β hα hβ hslot_ne (fun J'' hlt => ih J''.card (hcard ▸ hlt) J'' rfl)
            Fc hFc1 Φ hΦ g hg hg_cent)
        F' hF' hF'1 f' hf'
    · -- All elements of `J'` share at most one slot `i₀`: follows directly from `lem_3_5_part1` + `A.hlaw1`!
      push Not at htwo_slots
      by_cases hJemp : J' = ∅
      · subst hJemp; simpa using hW_ce F' hF' hF'1
      · obtain ⟨α₀, hα₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJemp
        let i₀ : Fin K := α₀.2
        have hall_i₀ : ∀ α ∈ J', α.2 = i₀ := fun α hα => htwo_slots α hα α₀ hα₀
        let φ : ∀ γ : Fin A.p, A.X γ.succ → ℝ := fun γ x =>
          if (γ, i₀) ∈ J' then f' (γ, i₀) x else 1
        have hφ : ∀ γ, Measurable (φ γ) ∧ ∀ x, |φ γ x| ≤ 1 := fun γ => by
          by_cases h : (γ, i₀) ∈ J'
          · simp only [φ, h, ↓reduceIte]; exact hf' (γ, i₀)
          · simp only [φ, h, ↓reduceIte]; exact ⟨measurable_const, fun _ => by simp⟩
        let H : A.Y → ℝ := fun y => ∏ γ : Fin A.p, φ γ (A.x γ.succ y)
        have hH_role : Measurable[(A.roleSigma true).ms] H :=
          Finset.measurable_fun_prod _ fun γ _ =>
            ((hφ γ).1.comp (comap_measurable (A.x γ.succ))).mono
              ((le_iSup (fun η : Fin A.p => (SubSigma.comap (A.x η.succ) (A.hx_mp η.succ).measurable
                (SubSigma.top _)).ms) γ).trans le_sup_right) le_rfl
        have hH1 : ∀ y, |H y| ≤ 1 := fun y => by
          simpa [H] using (abs_prod_le_pow Finset.univ (fun γ => φ γ (A.x γ.succ y)) 1 le_rfl (fun γ => (hφ γ).2 _))
        have hprod_eq : ∀ p : O.Space × (Fin K → A.Y),
            (∏ α ∈ J', f' α (A.x α.1.succ (p.2 α.2))) = H (p.2 i₀) := fun p => by
          dsimp only [H, φ]
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          refine Finset.prod_bij (fun α _ => α.1)
            (fun α hα => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hall_i₀ α hα]; exact hα⟩)
            (fun α₁ hα₁ α₂ hα₂ h => Prod.ext h ((hall_i₀ α₁ hα₁).trans (hall_i₀ α₂ hα₂).symm))
            (fun γ hγ => ⟨(γ, i₀), (Finset.mem_filter.mp hγ).2, rfl⟩)
            (fun α hα => by rw [← hall_i₀ α hα])
        have h1 := lem_3_5_part1 hPub O mW hmW_mp DWc hDWc hDW_cond A b hb0 lam hR hmW hslot hWslot
          i₀ true F' hF' 1 hF'1 H hH_role 1 hH1
        have h2 := A.hlaw1 (fun _ γ => φ γ) hφ
        have hmp_i₀ : MeasurePreserving (fun p : O.Space × (Fin K → A.Y) => p.2 i₀) lam A.m :=
          ⟨(measurable_pi_apply i₀).comp measurable_snd, hslot i₀⟩
        have hfun : (fun p : O.Space × (Fin K → A.Y) => F' p.1 * ∏ α ∈ J', f' α (A.x α.1.succ (p.2 α.2))) =
            fun p => F' p.1 * H (p.2 i₀) := funext fun p => by rw [hprod_eq p]
        rw [hfun]
        filter_upwards [h1, hmp_i₀.quasiMeasurePreserving.ae_eq_comp h2] with p hp1 hp2
        have hp2' : A.m[H | A.P.ms] (p.2 i₀) =
            ∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) := hp2
        rw [hp1, hp2']
        congr 1
        symm
        have hrhs : (∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀))) =
            ∏ γ ∈ Finset.univ.filter (fun γ : Fin A.p => (γ, i₀) ∈ J'),
              ((A.μ γ.succ)[f' (γ, i₀) | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun γ : Fin A.p => (γ, i₀) ∈ J')]
          have hnot1 : ∏ γ ∈ Finset.univ.filter (fun γ : Fin A.p => (γ, i₀) ∉ J'),
              ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) = 1 :=
            Finset.prod_eq_one fun γ hγ => by
              have hnot : (γ, i₀) ∉ J' := (Finset.mem_filter.mp hγ).2
              have hφ1 : φ γ = fun _ => (1 : ℝ) := funext fun x => by simp [φ, hnot]
              rw [hφ1, condExp_const (A.D γ.succ).le (1 : ℝ)]
          rw [hnot1, mul_one]
          refine Finset.prod_congr rfl fun γ hγ => by
            have hmem : (γ, i₀) ∈ J' := (Finset.mem_filter.mp hγ).2
            have hφm : φ γ = f' (γ, i₀) := funext fun x => by simp [φ, hmem]
            rw [hφm]
        rw [hrhs]
        refine Finset.prod_bij (fun α _ => α.1)
          (fun α hα => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hall_i₀ α hα]; exact hα⟩)
          (fun α₁ hα₁ α₂ hα₂ h => Prod.ext h ((hall_i₀ α₁ hα₁).trans (hall_i₀ α₂ hα₂).symm))
          (fun γ hγ => ⟨(γ, i₀), (Finset.mem_filter.mp hγ).2, rfl⟩)
          (fun α hα => by rw [← hall_i₀ α hα])

/-! #### Section D: Extremal correlations, residue-averaged square, and Theorem 3.2 -/

/-- Step-function `L^1`-approximation of any `[0, 1]`-valued measurable function by a finite
linear combination of indicators (in an arbitrary sub-σ-algebra `m'`). -/
private theorem exists_indicator_combo_close {Y : Type} [mY : MeasurableSpace Y]
    (m' : SubSigma Y) (h : Y → ℝ) (hh : Measurable[m'.ms] h) (hh1 : ∀ y, |h y| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (S : Fin n → Set Y),
      (∀ k, MeasurableSet[m'.ms] (S k)) ∧
      ∀ y, |h y - ∑ k : Fin n, c k * (S k).indicator (fun _ => (1 : ℝ)) y| ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (half_pos hε)
  let M : ℕ := m₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Write `h y = -1 + 2 * ((h y + 1) / 2)` where `g y := (h y + 1) / 2 ∈ [0, 1]`
  let g : Y → ℝ := fun y => (h y + 1) / 2
  have hg_m : Measurable[m'.ms] g := (hh.add measurable_const).div_const 2
  have hg0 : ∀ y, 0 ≤ g y := fun y => by dsimp only [g]; linarith [(abs_le.mp (hh1 y)).1]
  have hg1 : ∀ y, g y ≤ 1 := fun y => by dsimp only [g]; linarith [(abs_le.mp (hh1 y)).2]
  let A : Fin M → Set Y := fun k => {y | ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ g y}
  have hA_m : ∀ k : Fin M, MeasurableSet[m'.ms] (A k) := fun k =>
    hg_m (measurableSet_Ici : MeasurableSet (Set.Ici (((k.val + 1 : ℕ) : ℝ) / (M : ℝ))))
  -- Use `M + 1` terms: term `0` is `-1 * univ.indicator 1`, terms `k.succ` are `(2 / M) * (A k).indicator 1`
  refine ⟨M + 1, Fin.cons (-1 : ℝ) (fun _ => 2 / (M : ℝ)),
    Fin.cons Set.univ A,
    Fin.cases MeasurableSet.univ hA_m, fun y => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Set.indicator_univ, mul_one]
  rw [← Finset.mul_sum]
  have hcard : (∑ k : Fin M, (A k).indicator (fun _ => (1 : ℝ)) y) =
      ((Finset.univ.filter (fun k : Fin M => y ∈ A k)).card : ℝ) := by
    rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  set c := (Finset.univ.filter (fun k : Fin M => y ∈ A k)).card
  have hc_le : (c : ℝ) / (M : ℝ) ≤ g y := by
    by_cases hc : c = 0
    · simp [hc, hg0 y]
    · have hne : (Finset.univ.filter (fun k : Fin M => y ∈ A k)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
      obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ (fun k : Fin M => k.val) hne
      have hsub : Finset.univ.filter (fun k : Fin M => y ∈ A k) ⊆
          Finset.univ.filter (fun k : Fin M => k.val ≤ k₀.val) :=
        fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax k hk⟩
      have hcard_le : c ≤ k₀.val + 1 := by
        have h1 : (Finset.univ.filter (fun k : Fin M => k.val ≤ k₀.val)).card ≤ k₀.val + 1 := by
          have hinj : (Finset.univ.filter (fun k : Fin M => k.val ≤ k₀.val)).image Fin.val ⊆
              Finset.range (k₀.val + 1) := by
            intro x hx
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hinj).trans (by simp)
        exact (Finset.card_le_card hsub).trans h1
      have hk₀A : ((k₀.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ g y := (Finset.mem_filter.mp hk₀).2
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hM_pos.le).trans hk₀A
  have hg_le : g y ≤ (c : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
    let fl : ℕ := Nat.floor ((M : ℝ) * g y)
    have hfl_le : fl ≤ M := by
      have : (M : ℝ) * g y ≤ (M : ℝ) := by nlinarith [hg1 y]
      exact Nat.floor_le_of_le (by exact_mod_cast this)
    have hsub : (Finset.univ.filter (fun k : Fin M => k.val < fl)) ⊆
        Finset.univ.filter (fun k : Fin M => y ∈ A k) := by
      intro k hk
      have hklt : k.val < fl := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ g y
      rw [div_le_iff₀ hM_pos, mul_comm]
      have h1 : ((k.val + 1 : ℕ) : ℝ) ≤ (fl : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hklt
      exact h1.trans (Nat.floor_le (mul_nonneg hM_pos.le (hg0 y)))
    have hfl_card : fl ≤ c := by
      have heq : (Finset.univ.filter (fun k : Fin M => k.val < fl)).card = fl := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        have him : (Finset.univ.filter (fun k : Fin M => k.val < fl)).image Fin.val = Finset.range fl := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨k, hk, hkn⟩ => hkn ▸ hk, fun hn => ⟨⟨n, hn.trans_le hfl_le⟩, hn, rfl⟩⟩
        rw [him, Finset.card_range]
      rw [← heq]; exact Finset.card_le_card hsub
    have hlt : (M : ℝ) * g y < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : g y ≤ ((fl : ℝ) + 1) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
    have h2 : ((fl : ℝ) + 1) / (M : ℝ) ≤ (c : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      rw [add_div]
      have hfl_r : (fl : ℝ) ≤ (c : ℝ) := by exact_mod_cast hfl_card
      linarith [div_le_div_of_nonneg_right hfl_r hM_pos.le]
    exact h1.trans h2
  have h1M_lt : 1 / (M : ℝ) < ε / 2 := by simpa [M] using hm₀
  have hdiff : h y - (-1 + 2 / (M : ℝ) * (c : ℝ)) = 2 * (g y - (c : ℝ) / (M : ℝ)) := by
    dsimp only [g]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
  linarith

/-- One-slot π-system lift: if `E[Ψ * ∏_γ φ_γ(x_γ(y_{i₀})) | P^*] = Ψ_ce * ∏_γ E[φ_γ | D_γ](x_γ(y_{i₀}))`
for all `1`-bounded `φ_γ`, then `E[Ψ * h(y_{i₀}) | P^*] = Ψ_ce * E[h | P](y_{i₀})` for all `1`-bounded
`A.roleSigma true`-measurable `h`. -/
private theorem lift_one_slot_add
    (O : OrbitSpace) (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (A : AuxSystem) {K : ℕ}
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (i₀ : Fin K)
    (Ψ Ψ_ce : O.Space × (Fin K → A.Y) → ℝ)
    (hΨ_m : Measurable Ψ) (hΨ_1 : ∀ p, |Ψ p| ≤ 1)
    (hΨce_m : Measurable[(selPstar O DWc A K).ms] Ψ_ce) (hΨce_1 : ∀ p, |Ψ_ce p| ≤ 1)
    (hcoord : ∀ (φ : ∀ γ : Fin A.p, A.X γ.succ → ℝ),
      (∀ γ, Measurable (φ γ) ∧ ∀ x, |φ γ x| ≤ 1) →
      lam[fun p => Ψ p * ∏ γ : Fin A.p, φ γ (A.x γ.succ (p.2 i₀)) | (selPstar O DWc A K).ms] =ᵐ[lam]
        fun p => Ψ_ce p * ∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)))
    (h : A.Y → ℝ) (hh : Measurable[(A.roleSigma true).ms] h) (hh1 : ∀ y, |h y| ≤ 1) :
    lam[fun p => Ψ p * h (p.2 i₀) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) := by
  let Ω := O.Space × (Fin K → A.Y)
  let Pstar := selPstar O DWc A K
  have hmp_i₀ : MeasurePreserving (fun p : Ω => p.2 i₀) lam A.m :=
    ⟨(measurable_pi_apply i₀).comp measurable_snd, hslot i₀⟩
  -- Step 1: Prove the set-integral identity on every `SP ∈ Pstar.ms` for indicator `h = u.indicator 1`, `u ∈ (A.roleSigma true).ms`.
  have hind : ∀ u : Set A.Y, MeasurableSet[(A.roleSigma true).ms] u →
      ∀ SP : Set Ω, MeasurableSet[Pstar.ms] SP →
        ∫ p in SP, Ψ p * u.indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam =
          ∫ p in SP, Ψ_ce p * (A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam := by
    let 𝒮 : Set (Set A.Y) := {u | ∃ (S₀ : Set A.Y) (B : ∀ γ : Fin A.p, Set (A.X γ.succ)),
      MeasurableSet[A.P.ms] S₀ ∧ (∀ γ, MeasurableSet (B γ)) ∧
      u = S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ}
    have h𝒮_pi : IsPiSystem 𝒮 := by
      rintro _ ⟨S₁, B₁, hS₁, hB₁, rfl⟩ _ ⟨S₂, B₂, hS₂, hB₂, rfl⟩ _
      refine ⟨S₁ ∩ S₂, fun γ => B₁ γ ∩ B₂ γ, hS₁.inter hS₂, fun γ => (hB₁ γ).inter (hB₂ γ), ?_⟩
      ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨a1, a2⟩, fun γ => ⟨b1 γ, b2 γ⟩⟩,
        fun ⟨⟨a1, a2⟩, b⟩ => ⟨⟨a1, fun γ => (b γ).1⟩, ⟨a2, fun γ => (b γ).2⟩⟩⟩
    have h𝒮_gen : (A.roleSigma true).ms = MeasurableSpace.generateFrom 𝒮 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le (fun S₀ hS₀ => MeasurableSpace.measurableSet_generateFrom
            ⟨S₀, fun _ => Set.univ, hS₀, fun _ => MeasurableSet.univ, by simp⟩)
          (iSup_le fun γ => ?_)
        rintro _ ⟨B₀, hB₀, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, fun γ' => if h : γ' = γ then h ▸ B₀ else Set.univ, MeasurableSet.univ,
            fun γ' => by
              by_cases h : γ' = γ
              · subst h; simp only [↓reduceDIte]; exact hB₀
              · simp [h], ?_⟩
        ext y; simp only [Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
        refine ⟨fun hy γ' => ?_, fun h => by simpa using h γ⟩
        by_cases h : γ' = γ
        · subst h; simpa using hy
        · simp [h]
      · rintro _ ⟨S₀, B, hS₀, hB, rfl⟩
        refine (le_sup_left (a := A.P.ms) S₀ hS₀).inter (MeasurableSet.iInter fun γ => ?_)
        exact (le_sup_right (a := A.P.ms)) _
          (le_iSup (fun γ' : Fin A.p => (SubSigma.comap (A.x γ'.succ) (A.hx_mp γ'.succ).measurable
            (SubSigma.top _)).ms) γ _ ⟨B γ, hB γ, rfl⟩)
    intro u hu SP hSP
    have hSP_amb : MeasurableSet SP := Pstar.le _ hSP
    have huniv : ∫ p in SP, Ψ p ∂lam = ∫ p in SP, Ψ_ce p ∂lam := by
      have h1 := hcoord (fun _ _ => 1) (fun _ => ⟨measurable_const, fun _ => by simp⟩)
      have hi : Integrable Ψ lam := wdr_integrable_of_abs_le lam Ψ hΨ_m 1 hΨ_1
      rw [← setIntegral_condExp Pstar.le hi hSP]
      refine setIntegral_congr_ae hSP_amb ?_
      filter_upwards [h1] with p hp _
      have hconst1 : ∀ γ : Fin A.p, ((A.μ γ.succ)[fun _ => (1 : ℝ) | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) = 1 :=
        fun γ => by rw [condExp_const (A.D γ.succ).le (1 : ℝ)]
      simp only [Finset.prod_const_one, mul_one, hconst1] at hp
      exact hp
    induction u, hu using MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi with
    | empty => simp [Set.indicator_empty]
    | basic u hu =>
      rcases hu with ⟨S₀, B, hS₀, hB, rfl⟩
      have hS₀_amb : MeasurableSet S₀ := A.P.le _ hS₀
      have hSP_S₀ : MeasurableSet[Pstar.ms] (SP ∩ (fun p : Ω => p.2 i₀) ⁻¹' S₀) :=
        hSP.inter (((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
          ((measurable_pi_apply l).comp measurable_snd) A.P).ms) i₀).trans le_sup_right) _ ⟨S₀, hS₀, rfl⟩)
      let φ : ∀ γ : Fin A.p, A.X γ.succ → ℝ := fun γ => (B γ).indicator (fun _ => (1 : ℝ))
      have hφ : ∀ γ, Measurable (φ γ) ∧ ∀ x, |φ γ x| ≤ 1 := fun γ =>
        ⟨measurable_const.indicator (hB γ), fun x => by by_cases hx : x ∈ B γ <;> simp [φ, hx]⟩
      have hu_eq : (S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ).indicator (fun _ => (1 : ℝ)) =
          S₀.indicator (fun y => ∏ γ : Fin A.p, φ γ (A.x γ.succ y)) := by
        ext y
        by_cases hy0 : y ∈ S₀
        · rw [Set.indicator_of_mem hy0]
          by_cases hyB : ∀ γ : Fin A.p, A.x γ.succ y ∈ B γ
          · have hm : y ∈ S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ := ⟨hy0, Set.mem_iInter.mpr hyB⟩
            rw [Set.indicator_of_mem hm, Finset.prod_eq_one fun γ _ => by simp [φ, hyB γ]]
          · push Not at hyB; obtain ⟨γ₀, hγ₀⟩ := hyB
            have hn : y ∉ S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ := fun h => hγ₀ (Set.mem_iInter.mp h.2 γ₀)
            rw [Set.indicator_of_notMem hn, Finset.prod_eq_zero (Finset.mem_univ γ₀) (by simp [φ, hγ₀])]
        · have hn : y ∉ S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ := fun h => hy0 h.1
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hy0]
      have hL_eq : ∫ p in SP, Ψ p * (S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam =
          ∫ p in SP ∩ (fun p : Ω => p.2 i₀) ⁻¹' S₀, Ψ p * ∏ γ : Fin A.p, φ γ (A.x γ.succ (p.2 i₀)) ∂lam := by
        rw [← integral_indicator hSP_amb, ← integral_indicator (Pstar.le _ hSP_S₀)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        rw [hu_eq]
        by_cases hp1 : p ∈ SP <;> by_cases hp2 : p.2 i₀ ∈ S₀ <;> simp [hp1, hp2]
      have hce_u : A.m[(S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ).indicator (fun _ => (1 : ℝ)) | A.P.ms] =ᵐ[A.m]
          S₀.indicator (fun y => ∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ y)) := by
        have hprod_int : Integrable (fun y => ∏ γ : Fin A.p, φ γ (A.x γ.succ y)) A.m :=
          wdr_integrable_of_abs_le A.m _ (Finset.measurable_fun_prod _ fun γ _ => (hφ γ).1.comp (A.hx_mp γ.succ).measurable) 1
            (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun γ => φ γ (A.x γ.succ y)) 1 le_rfl (fun γ => (hφ γ).2 _)))
        rw [hu_eq]
        filter_upwards [condExp_indicator hprod_int hS₀, A.hlaw1 (fun _ γ => φ γ) hφ] with y hy1 hy2
        rw [hy1]; by_cases hy : y ∈ S₀ <;> simp [hy, hy2]
      have hR_eq : ∫ p in SP, Ψ_ce p * (A.m[(S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam =
          ∫ p in SP ∩ (fun p : Ω => p.2 i₀) ⁻¹' S₀,
            Ψ_ce p * ∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) ∂lam := by
        rw [setIntegral_congr_ae hSP_amb ((hmp_i₀.quasiMeasurePreserving.ae_eq_comp hce_u).mono fun p hp _ => by
          have hp' : A.m[(S₀ ∩ ⋂ γ : Fin A.p, A.x γ.succ ⁻¹' B γ).indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) =
              S₀.indicator (fun y => ∏ γ : Fin A.p, ((A.μ γ.succ)[φ γ | (A.D γ.succ).ms]) (A.x γ.succ y)) (p.2 i₀) := hp
          rw [hp'])]
        rw [← integral_indicator hSP_amb, ← integral_indicator (Pstar.le _ hSP_S₀)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases hp1 : p ∈ SP
        · by_cases hp2 : p.2 i₀ ∈ S₀ <;> simp [hp1, hp2]
        · simp [hp1]
      rw [hL_eq, hR_eq]
      have hi : Integrable (fun p : Ω => Ψ p * ∏ γ : Fin A.p, φ γ (A.x γ.succ (p.2 i₀))) lam :=
        wdr_integrable_of_abs_le lam _ (hΨ_m.mul (Finset.measurable_fun_prod _ fun γ _ =>
          (hφ γ).1.comp ((A.hx_mp γ.succ).measurable.comp ((measurable_pi_apply i₀).comp measurable_snd)))) 1 fun p => by
            rw [abs_mul]
            have hp : |∏ γ : Fin A.p, φ γ (A.x γ.succ (p.2 i₀))| ≤ 1 := by
              simpa using (abs_prod_le_pow Finset.univ (fun γ => φ γ (A.x γ.succ (p.2 i₀))) 1 le_rfl (fun γ => (hφ γ).2 _))
            exact (mul_le_mul (hΨ_1 p) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [← setIntegral_condExp Pstar.le hi hSP_S₀]
      exact setIntegral_congr_ae (Pstar.le _ hSP_S₀) ((hcoord φ hφ).mono fun p hp _ => hp)
    | compl u hu ih =>
      have hu_amb : MeasurableSet u := (A.roleSigma true).le u hu
      have hcomp_ind : uᶜ.indicator (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) - u.indicator (fun _ => (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ u <;> simp [hy]
      have hce_comp : A.m[uᶜ.indicator (fun _ => (1 : ℝ)) | A.P.ms] =ᵐ[A.m]
          fun y => 1 - A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms] y := by
        rw [hcomp_ind]
        filter_upwards [condExp_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hu_amb) A.P.ms] with y hy
        rw [hy]; dsimp only [Pi.sub_apply]; rw [condExp_const A.P.le (1 : ℝ)]
      have hL : ∫ p in SP, Ψ p * uᶜ.indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam =
          (∫ p in SP, Ψ p ∂lam) - ∫ p in SP, Ψ p * u.indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam := by
        have hi_u : Integrable (fun p : Ω => Ψ p * u.indicator (fun _ => (1 : ℝ)) (p.2 i₀)) lam :=
          wdr_integrable_of_abs_le lam _ (hΨ_m.mul ((measurable_const.indicator hu_amb).comp hmp_i₀.measurable)) 1
            fun p => by rw [abs_mul]; by_cases h : p.2 i₀ ∈ u <;> simp [h, hΨ_1]
        rw [← integral_sub (wdr_integrable_of_abs_le lam Ψ hΨ_m 1 hΨ_1).integrableOn hi_u.integrableOn]
        refine setIntegral_congr_fun hSP_amb fun p _ => ?_
        rw [hcomp_ind]; dsimp only [Pi.sub_apply]; ring
      have hR : ∫ p in SP, Ψ_ce p * (A.m[uᶜ.indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam =
          (∫ p in SP, Ψ_ce p ∂lam) - ∫ p in SP, Ψ_ce p * (A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam := by
        rw [setIntegral_congr_ae hSP_amb ((hmp_i₀.quasiMeasurePreserving.ae_eq_comp hce_comp).mono fun p hp _ => by
          have hp' : A.m[uᶜ.indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) =
              1 - A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) := hp
          rw [hp'])]
        have hi2 : Integrable (fun p : Ω => Ψ_ce p * (A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam := by
          have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
            1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
          have hm2 : MemLp (fun p : Ω => (A.m[u.indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) 2 lam :=
            ((wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator hu_amb).aestronglyMeasurable
              1 (ae_of_all _ fun y => by by_cases hy : y ∈ u <;> simp [hy]))).condExp one_le_two).comp_measurePreserving hmp_i₀
          exact hm1.integrable_mul hm2
        rw [← integral_sub (wdr_integrable_of_abs_le lam Ψ_ce (hΨce_m.mono Pstar.le le_rfl) 1 hΨce_1).integrableOn hi2.integrableOn]
        exact setIntegral_congr_fun hSP_amb fun p _ => by ring
      rw [hL, hR, huniv, ih]
    | iUnion fn hdisj hfn ih =>
      have hfn_amb : ∀ n, MeasurableSet (fn n) := fun n => (A.roleSigma true).le _ (hfn n)
      have hbi_ind : ∀ (N : ℕ) (y : A.Y),
          (∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℝ)) y) =
            (⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) y := fun N y => by
        by_cases h : y ∈ ⋃ k ∈ Finset.range N, fn k
        · rw [Set.indicator_of_mem h]
          obtain ⟨k₀, hk₀, hyk₀⟩ := Set.mem_iUnion₂.mp h
          rw [Finset.sum_eq_single k₀]
          · simp [hyk₀]
          · intro k _ hne; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hyk₀)]
          · intro hc; exact absurd hk₀ hc
        · rw [Set.indicator_of_notMem h]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hnk : y ∉ fn k := fun hy => h (Set.mem_iUnion₂.mpr ⟨k, hk, hy⟩)
          simp [hnk]
      -- Use DCT on partial sums `∑_{k < N} (fn k).indicator 1 → (⋃ n, fn n).indicator 1`
      have hL_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
          ∫ p in SP, Ψ p * (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam) atTop
          (𝓝 (∫ p in SP, Ψ p * (⋃ n, fn n).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam)) := by
        have hsum_eq : ∀ N : ℕ, (∑ k ∈ Finset.range N,
            ∫ p in SP, Ψ p * (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam) =
            ∫ p in SP, Ψ p * (∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀)) ∂lam := fun N => by
          have hi_k : ∀ k ∈ Finset.range N, Integrable (fun p : Ω => Ψ p * (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀)) lam :=
            fun k _ => wdr_integrable_of_abs_le lam _ (hΨ_m.mul ((measurable_const.indicator (hfn_amb k)).comp hmp_i₀.measurable)) 1
              fun p => by rw [abs_mul]; by_cases h : p.2 i₀ ∈ fn k <;> simp [h, hΨ_1]
          rw [← integral_finsetSum _ fun k hk => (hi_k k hk).integrableOn]
          exact setIntegral_congr_fun hSP_amb fun p _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hsum_eq]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun N => (hΨ_m.mul (Finset.measurable_fun_sum _ fun k _ =>
            (measurable_const.indicator (hfn_amb k)).comp hmp_i₀.measurable)).aestronglyMeasurable)
          (integrableOn_const (hs := measure_ne_top _ _)) (fun N => ae_of_all _ fun p => ?_)
          (ae_of_all _ fun p => ?_)
        · rw [Real.norm_eq_abs, abs_mul, hbi_ind N (p.2 i₀)]
          have hsum1 : |(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀)| ≤ 1 := by
            by_cases h : p.2 i₀ ∈ ⋃ k ∈ Finset.range N, fn k
            · rw [Set.indicator_of_mem h]; norm_num
            · rw [Set.indicator_of_notMem h]; norm_num
          exact (mul_le_mul (hΨ_1 p) hsum1 (abs_nonneg _) zero_le_one).trans (by norm_num)
        · by_cases hu : p.2 i₀ ∈ ⋃ n, fn n
          · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hu
            rw [Set.indicator_of_mem hu]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (n₀ + 1)] with N hN
            have h1 : ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) = 1 := by
              rw [Finset.sum_eq_single n₀]
              · simp [hn₀]
              · intro k _ hne; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hn₀)]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            rw [h1]
          · rw [Set.indicator_of_notMem hu, mul_zero]
            have h0 : ∀ N, ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) = 0 := fun N =>
              Finset.sum_eq_zero fun k _ => by
                have hk : p.2 i₀ ∉ fn k := fun h => hu (Set.mem_iUnion.mpr ⟨k, h⟩)
                simp [hk]
            simp [h0]
      have hR_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
          ∫ p in SP, Ψ_ce p * (A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam) atTop
          (𝓝 (∫ p in SP, Ψ_ce p * (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam)) := by
        have hhi : ∀ k, Integrable (fun p : Ω => Ψ_ce p * (A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam := fun k => by
          have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
            1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
          have hm2 : MemLp (fun p : Ω => (A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) 2 lam :=
            ((wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator (hfn_amb k)).aestronglyMeasurable
              1 (ae_of_all _ fun y => by by_cases hy : y ∈ fn k <;> simp [hy]))).condExp one_le_two).comp_measurePreserving hmp_i₀
          exact hm1.integrable_mul hm2
        have hsum_ce : ∀ N : ℕ, (∑ k ∈ Finset.range N,
            ∫ p in SP, Ψ_ce p * (A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam) =
            ∫ p in SP, Ψ_ce p * (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam := by
          intro N
          rw [← integral_finsetSum _ fun k _ => (hhi k).integrableOn]
          have hceN := condExp_finsetSum (μ := A.m) (m := A.P.ms) (s := Finset.range N)
            (fun k _ => (integrable_const (1 : ℝ)).indicator (hfn_amb k))
          have hbi : (∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℝ))) =
              (⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) := by
            funext y; rw [Finset.sum_apply]; exact hbi_ind N y
          rw [hbi] at hceN
          refine setIntegral_congr_ae hSP_amb ((hmp_i₀.quasiMeasurePreserving.ae_eq_comp hceN).mono fun p hp _ => ?_)
          have hp' : A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) =
              ∑ k ∈ Finset.range N, A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) := by
            simpa [Finset.sum_apply] using hp
          rw [hp', Finset.mul_sum]
        simp_rw [hsum_ce]
        -- Since `|Ψ_ce| ≤ 1`, error is `≤ ∫ |E[1_{⋃_{n ≥ N} fn n} | P]| ∂A.m = A.m(⋃_{n ≥ N} fn n) → 0`!
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hmeas_lim : Tendsto (fun N : ℕ => (A.m (⋃ k ∈ Finset.range N, fn k)).toReal) atTop
            (𝓝 (A.m (⋃ n, fn n)).toReal) := by
          have h1 : Tendsto (fun N : ℕ => A.m (⋃ k ∈ Finset.range N, fn k)) atTop (𝓝 (A.m (⋃ n, fn n))) := by
            have hmono : Monotone (fun N : ℕ => ⋃ k ∈ Finset.range N, fn k) := fun a b hab =>
              Set.biUnion_subset_biUnion_left (Finset.range_mono hab)
            have hun : (⋃ N : ℕ, ⋃ k ∈ Finset.range N, fn k) = ⋃ n, fn n := by
              ext y; simp only [Set.mem_iUnion, Finset.mem_range]
              exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k + 1, k, Nat.lt_succ_self k, hk⟩⟩
            rw [← hun]; exact tendsto_measure_iUnion_atTop hmono
          exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
        rw [Metric.tendsto_atTop] at hmeas_lim
        obtain ⟨N₀, hN₀⟩ := hmeas_lim ε hε
        refine ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq]
        have hsub_m : MeasurableSet (⋃ k ∈ Finset.range N, fn k) :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hfn_amb k
        have hsub_le : (⋃ k ∈ Finset.range N, fn k) ⊆ ⋃ n, fn n :=
          Set.iUnion₂_subset fun k _ => Set.subset_iUnion fn k
        have hce_le : A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms] ≤ᵐ[A.m]
            A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms] :=
          condExp_mono ((integrable_const (1 : ℝ)).indicator hsub_m)
            ((integrable_const (1 : ℝ)).indicator (MeasurableSet.iUnion hfn_amb))
            (ae_of_all _ fun y => Set.indicator_le_indicator_of_subset hsub_le (fun _ => zero_le_one) y)
        have hiA : Integrable (fun p : Ω => Ψ_ce p * (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam := by
          have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
            1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
          have hm2 : MemLp (fun p : Ω => (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) 2 lam :=
            ((wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator hsub_m).aestronglyMeasurable
              1 (ae_of_all _ fun y => by
                by_cases hy : y ∈ ⋃ k ∈ Finset.range N, fn k
                · rw [Set.indicator_of_mem hy]; norm_num
                · rw [Set.indicator_of_notMem hy]; norm_num))).condExp one_le_two).comp_measurePreserving hmp_i₀
          exact hm1.integrable_mul hm2
        have hiB : Integrable (fun p : Ω => Ψ_ce p * (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam := by
          have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
            1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
          have hm2 : MemLp (fun p : Ω => (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) 2 lam :=
            ((wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator (MeasurableSet.iUnion hfn_amb)).aestronglyMeasurable
              1 (ae_of_all _ fun y => by
                by_cases hy : y ∈ ⋃ n, fn n
                · rw [Set.indicator_of_mem hy]; norm_num
                · rw [Set.indicator_of_notMem hy]; norm_num))).condExp one_le_two).comp_measurePreserving hmp_i₀
          exact hm1.integrable_mul hm2
        have hdiff_le : |∫ p in SP, Ψ_ce p * (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam -
            ∫ p in SP, Ψ_ce p * (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam| ≤
            (A.m (⋃ n, fn n)).toReal - (A.m (⋃ k ∈ Finset.range N, fn k)).toReal := by
          rw [← integral_sub hiA.integrableOn hiB.integrableOn]
          calc |∫ p in SP, (Ψ_ce p * (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                  Ψ_ce p * (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) ∂lam|
                ≤ ∫ p in SP, |Ψ_ce p * (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                  Ψ_ce p * (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)| ∂lam :=
                  abs_integral_le_integral_abs
            _ ≤ ∫ p, ((A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                  (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) ∂lam := by
                  have hsub_int : Integrable (fun p : Ω =>
                      (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                      (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam :=
                    (hmp_i₀.integrable_comp_of_integrable integrable_condExp).sub
                      (hmp_i₀.integrable_comp_of_integrable integrable_condExp)
                  calc _ ≤ ∫ p in SP, ((A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                          (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) ∂lam := by
                        refine integral_mono_ae (hiA.sub hiB).integrableOn.abs hsub_int.integrableOn ?_
                        filter_upwards [ae_restrict_of_ae (hmp_i₀.quasiMeasurePreserving.ae
                            (p := fun y => A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms] y ≤
                              A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms] y) hce_le)] with p hle
                        rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
                        exact mul_le_of_le_one_left (sub_nonneg.mpr hle) (hΨce_1 p)
                    _ ≤ ∫ p, ((A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) -
                          (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) ∂lam := by
                        refine setIntegral_le_integral hsub_int ?_
                        filter_upwards [hmp_i₀.quasiMeasurePreserving.ae
                          (p := fun y => A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms] y ≤
                            A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms] y) hce_le] with p hle
                        exact sub_nonneg.mpr hle
            _ = (A.m (⋃ n, fn n)).toReal - (A.m (⋃ k ∈ Finset.range N, fn k)).toReal := by
                  have hci1 : Integrable (fun p : Ω => (A.m[(⋃ n, fn n).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam :=
                    hmp_i₀.integrable_comp_of_integrable integrable_condExp
                  have hci2 : Integrable (fun p : Ω => (A.m[(⋃ k ∈ Finset.range N, fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) lam :=
                    hmp_i₀.integrable_comp_of_integrable integrable_condExp
                  rw [integral_sub hci1 hci2,
                    mp_integral_comp hmp_i₀ _ (stronglyMeasurable_condExp.mono A.P.le).aestronglyMeasurable,
                    mp_integral_comp hmp_i₀ _ (stronglyMeasurable_condExp.mono A.P.le).aestronglyMeasurable,
                    integral_condExp A.P.le, integral_condExp A.P.le,
                    integral_indicator (MeasurableSet.iUnion hfn_amb), integral_indicator hsub_m,
                    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]; rfl
        have hd := hN₀ N hN
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_le)))] at hd
        linarith
      have hseq_eq : ∀ N : ℕ, (∑ k ∈ Finset.range N, ∫ p in SP, Ψ p * (fn k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam) =
          ∑ k ∈ Finset.range N, ∫ p in SP, Ψ_ce p * (A.m[(fn k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam :=
        fun N => Finset.sum_congr rfl fun k _ => ih k
      exact tendsto_nhds_unique (hL_lim.congr hseq_eq) hR_lim
  -- Step 2: Approximate `h` uniformly to within `ε` by a finite indicator combo!
  have hh_amb : Measurable h := hh.mono (A.roleSigma true).le le_rfl
  have hi_L : Integrable (fun p : Ω => Ψ p * h (p.2 i₀)) lam :=
    wdr_integrable_of_abs_le lam _ (hΨ_m.mul (hh_amb.comp hmp_i₀.measurable)) 1 fun p => by
      rw [abs_mul]; exact (mul_le_mul (hΨ_1 p) (hh1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hi_R : Integrable (fun p : Ω => Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀)) lam := by
    have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
    have hm2 : MemLp (fun p : Ω => (A.m[h | A.P.ms]) (p.2 i₀)) 2 lam :=
      ((wdr_memLp_two_of_top (memLp_top_of_bound hh_amb.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hh1 y))).condExp one_le_two).comp_measurePreserving hmp_i₀
    exact hm1.integrable_mul hm2
  have hR_m : Measurable[Pstar.ms] (fun p : Ω => Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀)) :=
    hΨce_m.mul ((stronglyMeasurable_condExp.measurable.comp (comap_measurable (fun p : Ω => p.2 i₀))).mono
      ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) A.P).ms) i₀).trans le_sup_right) le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq Pstar.le hi_L (fun _ _ _ => hi_R.integrableOn)
    (fun SP hSP _ => ?_) hR_m.stronglyMeasurable.aestronglyMeasurable).symm
  symm
  have hSP_amb : MeasurableSet SP := Pstar.le _ hSP
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, c, S, hS, hclose⟩ := exists_indicator_combo_close (A.roleSigma true) h hh hh1 (ε / 2) (half_pos hε)
  let h_app : A.Y → ℝ := fun y => ∑ k : Fin n, c k * (S k).indicator (fun _ => (1 : ℝ)) y
  have hS_amb : ∀ k, MeasurableSet (S k) := fun k => (A.roleSigma true).le _ (hS k)
  have hh_app_m : Measurable h_app :=
    Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (measurable_const.indicator (hS_amb k))
  have hh_app_b : ∀ y, |h_app y| ≤ 1 + ε / 2 := fun y => by
    linarith [abs_sub_abs_le_abs_sub (h_app y) (h y), abs_sub_comm (h_app y) (h y), hclose y, hh1 y]
  have heq_app : ∫ p in SP, Ψ p * h_app (p.2 i₀) ∂lam =
      ∫ p in SP, Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀) ∂lam := by
    have hL : ∫ p in SP, Ψ p * h_app (p.2 i₀) ∂lam =
        ∑ k : Fin n, c k * ∫ p in SP, Ψ p * (S k).indicator (fun _ => (1 : ℝ)) (p.2 i₀) ∂lam := by
      have h1 : (fun p : Ω => Ψ p * h_app (p.2 i₀)) =
          fun p => ∑ k : Fin n, c k * (Ψ p * (S k).indicator (fun _ => (1 : ℝ)) (p.2 i₀)) := by
        funext p; dsimp only [h_app]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have hi_k : ∀ k : Fin n, Integrable (fun p : Ω => c k * (Ψ p * (S k).indicator (fun _ => (1 : ℝ)) (p.2 i₀))) lam := fun k =>
        (wdr_integrable_of_abs_le lam _ (hΨ_m.mul ((measurable_const.indicator (hS_amb k)).comp hmp_i₀.measurable)) 1
          fun p => by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]; by_cases h : p.2 i₀ ∈ S k <;> simp [h, hΨ_1]).const_mul (c k)
      rw [h1, integral_finsetSum _ fun k _ => (hi_k k).integrableOn]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hce_app : A.m[h_app | A.P.ms] =ᵐ[A.m]
        fun y => ∑ k : Fin n, c k * A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms] y := by
      have hf_eq : h_app = ∑ k : Fin n, c k • (S k).indicator (fun _ => (1 : ℝ)) := by
        funext y; simp [h_app, Finset.sum_apply, smul_eq_mul]
      rw [hf_eq]
      have h1 := condExp_finsetSum (μ := A.m) (m := A.P.ms) (s := Finset.univ)
        (fun k _ => ((integrable_const (1 : ℝ)).indicator (hS_amb k)).smul (c k))
      have h2 : ∀ k : Fin n, A.m[c k • (S k).indicator (fun _ => (1 : ℝ)) | A.P.ms] =ᵐ[A.m]
          c k • A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms] := fun k => condExp_smul (c k) _ _
      filter_upwards [h1, ae_all_iff.mpr h2] with y hy1 hy2
      rw [hy1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simpa [smul_eq_mul] using hy2 k
    have hR : ∫ p in SP, Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀) ∂lam =
        ∑ k : Fin n, c k * ∫ p in SP, Ψ_ce p * (A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀) ∂lam := by
      rw [setIntegral_congr_ae hSP_amb ((hmp_i₀.quasiMeasurePreserving.ae_eq_comp hce_app).mono fun p hp _ => by
        have hp' : A.m[h_app | A.P.ms] (p.2 i₀) = ∑ k : Fin n, c k * A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀) := hp
        rw [hp', Finset.mul_sum])]
      have hhi : ∀ k : Fin n, Integrable (fun p : Ω => Ψ_ce p * (c k * A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms] (p.2 i₀))) lam := fun k => by
        have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
          1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
        have hm2 : MemLp (fun p : Ω => (A.m[(S k).indicator (fun _ => (1 : ℝ)) | A.P.ms]) (p.2 i₀)) 2 lam :=
          ((wdr_memLp_two_of_top (memLp_top_of_bound (measurable_const.indicator (hS_amb k)).aestronglyMeasurable
            1 (ae_of_all _ fun y => by by_cases hy : y ∈ S k <;> simp [hy]))).condExp one_le_two).comp_measurePreserving hmp_i₀
        exact ((hm1.integrable_mul hm2).const_mul (c k)).congr (ae_of_all _ fun p => by dsimp only [Pi.mul_apply]; ring)
      rw [integral_finsetSum _ fun k _ => (hhi k).integrableOn]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hSP_amb fun p _ => by ring
    rw [hL, hR]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) (hind (S k) (hS k) SP hSP)
  have hi_Lapp : Integrable (fun p : Ω => Ψ p * h_app (p.2 i₀)) lam :=
    wdr_integrable_of_abs_le lam _ (hΨ_m.mul (hh_app_m.comp hmp_i₀.measurable)) (1 + ε / 2) fun p => by
      rw [abs_mul]; exact (mul_le_mul (hΨ_1 p) (hh_app_b _) (abs_nonneg _) zero_le_one).trans (by linarith)
  have hi_Rapp : Integrable (fun p : Ω => Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀)) lam := by
    have hm1 : MemLp Ψ_ce 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hΨce_m.mono Pstar.le le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΨce_1 p))
    have hm2 : MemLp (fun p : Ω => (A.m[h_app | A.P.ms]) (p.2 i₀)) 2 lam :=
      ((wdr_memLp_two_of_top (memLp_top_of_bound hh_app_m.aestronglyMeasurable (1 + ε / 2)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hh_app_b y))).condExp one_le_two).comp_measurePreserving hmp_i₀
    exact hm1.integrable_mul hm2
  have herrL : |∫ p in SP, Ψ p * h (p.2 i₀) ∂lam - ∫ p in SP, Ψ p * h_app (p.2 i₀) ∂lam| ≤ ε / 2 := by
    rw [← integral_sub hi_L.integrableOn hi_Lapp.integrableOn]
    calc |∫ p in SP, (Ψ p * h (p.2 i₀) - Ψ p * h_app (p.2 i₀)) ∂lam|
          ≤ ∫ p in SP, |Ψ p * h (p.2 i₀) - Ψ p * h_app (p.2 i₀)| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ _p in SP, (ε / 2) ∂lam :=
            integral_mono (hi_L.sub hi_Lapp).integrableOn.abs (integrableOn_const (hs := measure_ne_top _ _))
              fun p => by
                dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul]
                exact (mul_le_mul (hΨ_1 p) (hclose (p.2 i₀)) (abs_nonneg _) zero_le_one).trans (by linarith)
      _ ≤ ε / 2 := by
            rw [setIntegral_const, smul_eq_mul]
            have hmle : lam.real SP ≤ 1 := by
              change (lam SP).toReal ≤ 1
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
            nlinarith
  have herrR : |∫ p in SP, Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) ∂lam -
      ∫ p in SP, Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀) ∂lam| ≤ ε / 2 := by
    have hce_sub : ∀ᵐ y ∂A.m, |A.m[h | A.P.ms] y - A.m[h_app | A.P.ms] y| ≤ ε / 2 := by
      have h1 := condExp_sub (wdr_integrable_of_abs_le A.m h hh_amb 1 hh1)
        (wdr_integrable_of_abs_le A.m h_app hh_app_m (1 + ε / 2) hh_app_b) A.P.ms
      have h2 := condExp_abs_le_ae A.m A.P (h - h_app) (hh_amb.sub hh_app_m) (ε / 2) hclose
      filter_upwards [h1, h2] with y hy1 hy2
      rw [← Pi.sub_apply, ← hy1]; exact hy2
    rw [← integral_sub hi_R.integrableOn hi_Rapp.integrableOn]
    calc |∫ p in SP, (Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) - Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀)) ∂lam|
          ≤ ∫ p in SP, |Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) - Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀)| ∂lam :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _p in SP, (ε / 2) ∂lam := by
            refine integral_mono_ae (hi_R.sub hi_Rapp).integrableOn.abs (integrableOn_const (hs := measure_ne_top _ _)) ?_
            filter_upwards [ae_restrict_of_ae (hmp_i₀.quasiMeasurePreserving.ae
              (p := fun y => |A.m[h | A.P.ms] y - A.m[h_app | A.P.ms] y| ≤ ε / 2) hce_sub)] with p hp
            rw [← mul_sub, abs_mul]
            exact (mul_le_mul (hΨce_1 p) hp (abs_nonneg _) zero_le_one).trans (by linarith)
      _ ≤ ε / 2 := by
            rw [setIntegral_const, smul_eq_mul]
            have hmle : lam.real SP ≤ 1 := by
              change (lam SP).toReal ≤ 1
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
            nlinarith
  rw [Real.dist_eq]
  have htri : ∫ p in SP, Ψ p * h (p.2 i₀) ∂lam - ∫ p in SP, Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) ∂lam =
      (∫ p in SP, Ψ p * h (p.2 i₀) ∂lam - ∫ p in SP, Ψ p * h_app (p.2 i₀) ∂lam) -
      (∫ p in SP, Ψ_ce p * (A.m[h | A.P.ms]) (p.2 i₀) ∂lam -
        ∫ p in SP, Ψ_ce p * (A.m[h_app | A.P.ms]) (p.2 i₀) ∂lam) := by
    rw [heq_app]; ring
  rw [htri]
  exact (abs_sub _ _).trans (by linarith)

/-- Lifting Proposition 3.6 from coordinate products to arbitrary `1`-bounded `(A.roleSigma true)`-measurable
slot tests `H i : A.Y → ℝ` (`i ∈ S`). -/
private theorem prop_3_6_role_slots
    (hPub : PublishedInputs)
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (hDWc : ∀ r : Fin O.r,
      let μr := mW.map (fun w => w r)
      haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply r)
      Ergodic (O.coordStep r 1) μr ∧ IsDistalFactor μr (O.coordStep r 1) (DWc r) ∧
        IsRelativelyWeaklyMixing μr (O.coordStep r 1) (DWc r))
    (hDW_cond : ∀ (ψ : O.Space → ℂ), Measurable[(orbitDW O DWc).ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ r : Fin O.r, O.K r → ℂ),
        (∀ r, Measurable (φ r) ∧ MemLp (φ r) ⊤ (mW.map (fun w : O.Space => w r))) →
        ∫ w, ψ w * (∏ r : Fin O.r, φ r (w r)) ∂mW =
        ∫ w, ψ w * (∏ r : Fin O.r,
          ((mW.map (fun w' : O.Space => w' r))[φ r | (DWc r).ms]) (w r)) ∂mW)
    (A : AuxSystem) {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (L : ℕ → A.X 0 → ℕ) (hL : IsGoodSelector L) (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hev : ∀ (F : C(O.Space, ℝ)) (H : Fin K → A.Y → ℝ),
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (L (sub ℓ) (A.x 0 y)) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter A.S (b i * n) y)) ∂A.m)
        atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (hWslot : ∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
      Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m))
    (htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
      Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
      Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
        ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
          ∂A.m)
    (S : Finset (Fin K))
    (F : O.Space → ℝ) (hF : Measurable F) (hF1 : ∀ w, |F w| ≤ 1)
    (H : Fin K → A.Y → ℝ) (hH : ∀ i ∈ S, Measurable[(A.roleSigma true).ms] (H i) ∧ ∀ y, |H i y| ≤ 1) :
    lam[fun p => F p.1 * ∏ i ∈ S, H i (p.2 i) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => (mW[F | (orbitDW O DWc).ms]) p.1 * ∏ i ∈ S, (A.m[H i | A.P.ms]) (p.2 i) := by
  classical
  let Ω := O.Space × (Fin K → A.Y)
  let Pstar := selPstar O DWc A K
  let DW := orbitDW O DWc
  -- Prove stronger invariant: `S` slots have arbitrary `H i`, and remaining slots `T` (disjoint from `S`) have coordinate products `∏ γ, φ i γ (x_γ)`!
  suffices hGen : ∀ (S T : Finset (Fin K)), Disjoint S T →
      ∀ (H : Fin K → A.Y → ℝ), (∀ i ∈ S, Measurable[(A.roleSigma true).ms] (H i) ∧ ∀ y, |H i y| ≤ 1) →
      ∀ (φ : ∀ (i : Fin K) (γ : Fin A.p), A.X γ.succ → ℝ),
        (∀ i γ, Measurable (φ i γ) ∧ ∀ x, |φ i γ x| ≤ 1) →
        lam[fun p : Ω => F p.1 * (∏ i ∈ S, H i (p.2 i)) *
            ∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i)) | Pstar.ms] =ᵐ[lam]
          fun p => (mW[F | DW.ms]) p.1 * (∏ i ∈ S, (A.m[H i | A.P.ms]) (p.2 i)) *
            ∏ i ∈ T, ∏ γ : Fin A.p, ((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) by
    simpa using hGen S ∅ (Finset.disjoint_empty_right S) H hH (fun _ _ _ => 1)
      (fun _ _ => ⟨measurable_const, fun _ => by simp⟩)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T _ H _ φ hφ
    let J : Finset (Fin A.p × Fin K) := Finset.univ ×ˢ T
    have h1 := prop_3_6_add_indep hPub O mW hmW_mp DWc hDWc hDW_cond A hK b hb hb0 L hL sub hsub
      lam hR hev hmW hslot hWslot htwo J F hF hF1 (fun α => φ α.2 α.1) (fun α => hφ α.2 α.1)
    have hprod_eq : ∀ p : Ω, (∏ α ∈ J, φ α.2 α.1 (A.x α.1.succ (p.2 α.2))) =
        ∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i)) := fun p => by
      dsimp only [J]; rw [Finset.prod_product_right]
    have hrhs_eq : ∀ p : Ω, (∏ α ∈ J, ((A.μ α.1.succ)[φ α.2 α.1 | (A.D α.1.succ).ms]) (A.x α.1.succ (p.2 α.2))) =
        ∏ i ∈ T, ∏ γ : Fin A.p, ((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) := fun p => by
      dsimp only [J]; rw [Finset.prod_product_right]
    simpa [hprod_eq, hrhs_eq] using h1
  | @insert i₀ S hi₀ ih =>
    intro T hdisj H hH φ hφ
    have hi₀_T : i₀ ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i₀ S)
    have hdisj' : Disjoint S (insert i₀ T) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hi₀, Finset.disjoint_of_subset_left (Finset.subset_insert i₀ S) hdisj⟩
    -- Clamp `mW[F | DW]` and `A.m[H i | P]` to `[-1, 1]` to feed into `lift_one_slot_add`
    let cF : O.Space → ℝ := fun w => max (-1) (min 1 (mW[F | DW.ms] w))
    let cH : Fin K → A.Y → ℝ := fun i y => max (-1) (min 1 (A.m[H i | A.P.ms] y))
    let cφ : ∀ (i : Fin K) (γ : Fin A.p), A.X γ.succ → ℝ := fun i γ x =>
      max (-1) (min 1 (((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) x))
    let Ψ : Ω → ℝ := fun p => F p.1 * (∏ i ∈ S, H i (p.2 i)) *
      ∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i))
    let Ψ_ce : Ω → ℝ := fun p => cF p.1 * (∏ i ∈ S, cH i (p.2 i)) *
      ∏ i ∈ T, ∏ γ : Fin A.p, cφ i γ (A.x γ.succ (p.2 i))
    have hΨ_m : Measurable Ψ :=
      ((hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i hi =>
        ((hH i (Finset.mem_insert_of_mem hi)).1.mono (A.roleSigma true).le le_rfl).comp
          ((measurable_pi_apply i).comp measurable_snd))).mul
      (Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun γ _ =>
        (hφ i γ).1.comp ((A.hx_mp γ.succ).measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
    have hΨ_1 : ∀ p, |Ψ p| ≤ 1 := fun p => by
      dsimp only [Ψ]; rw [abs_mul, abs_mul]
      have h1 : |∏ i ∈ S, H i (p.2 i)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ i ∈ S, |H i (p.2 i)| ≤ ∏ _i ∈ S, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (hH i (Finset.mem_insert_of_mem hi)).2 _
          _ = 1 := by simp
      have h2 : |∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i))| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ i ∈ T, |∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i))| ≤ ∏ _i ∈ T, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                simpa using (abs_prod_le_pow Finset.univ (fun γ => φ i γ (A.x γ.succ (p.2 i))) 1 le_rfl (fun γ => (hφ i γ).2 _))
          _ = 1 := by simp
      exact (mul_le_mul ((mul_le_mul (hF1 _) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)) h2
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hΨce_m : Measurable[Pstar.ms] Ψ_ce := by
      have hmF : Measurable[Pstar.ms] (fun p : Ω => cF p.1) :=
        ((measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).comp
          (comap_measurable Prod.fst)).mono le_sup_left le_rfl
      have hmH : Measurable[Pstar.ms] (fun p : Ω => ∏ i ∈ S, cH i (p.2 i)) :=
        Finset.measurable_fun_prod _ fun i _ =>
          ((measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).comp
            (comap_measurable (fun p : Ω => p.2 i))).mono
            ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
              ((measurable_pi_apply l).comp measurable_snd) A.P).ms) i).trans le_sup_right) le_rfl
      have hmφ : Measurable[Pstar.ms] (fun p : Ω => ∏ i ∈ T, ∏ γ : Fin A.p, cφ i γ (A.x γ.succ (p.2 i))) :=
        Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun γ _ =>
          ((((measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).comp
            (comap_measurable (A.x γ.succ))).mono (A.hD_le_P γ.succ) le_rfl).comp
            (comap_measurable (fun p : Ω => p.2 i))).mono
            ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
              ((measurable_pi_apply l).comp measurable_snd) A.P).ms) i).trans le_sup_right) le_rfl
      exact (hmF.mul hmH).mul hmφ
    have hΨce_1 : ∀ p, |Ψ_ce p| ≤ 1 := fun p => by
      dsimp only [Ψ_ce]; rw [abs_mul, abs_mul]
      have h0 : |cF p.1| ≤ 1 := abs_clamp_le _ _ zero_le_one
      have h1 : |∏ i ∈ S, cH i (p.2 i)| ≤ 1 := by
        simpa using (abs_prod_le_pow S (fun i => cH i (p.2 i)) 1 le_rfl (fun i => abs_clamp_le _ _ zero_le_one))
      have h2 : |∏ i ∈ T, ∏ γ : Fin A.p, cφ i γ (A.x γ.succ (p.2 i))| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ i ∈ T, |∏ γ : Fin A.p, cφ i γ (A.x γ.succ (p.2 i))| ≤ ∏ _i ∈ T, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                simpa using (abs_prod_le_pow Finset.univ (fun γ => cφ i γ (A.x γ.succ (p.2 i))) 1 le_rfl
                  (fun γ => abs_clamp_le _ _ zero_le_one))
          _ = 1 := by simp
      exact (mul_le_mul ((mul_le_mul h0 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)) h2
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hΨce_ae : Ψ_ce =ᵐ[lam] fun p => (mW[F | DW.ms]) p.1 * (∏ i ∈ S, (A.m[H i | A.P.ms]) (p.2 i)) *
        ∏ i ∈ T, ∏ γ : Fin A.p, ((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) := by
      have hmp_W : MeasurePreserving (Prod.fst : Ω → O.Space) lam mW := ⟨measurable_fst, hmW⟩
      have hFae0 : cF =ᵐ[mW] mW[F | DW.ms] := by
        filter_upwards [condExp_abs_le_ae mW DW F hF 1 hF1] with w hw
        have hle := abs_le.mp hw; simp [cF, min_eq_right hle.2, max_eq_right hle.1]
      have hFae : (fun p : Ω => cF p.1) =ᵐ[lam] fun p => (mW[F | DW.ms]) p.1 :=
        hmp_W.quasiMeasurePreserving.ae_eq_comp hFae0
      have hHae : ∀ᵐ p ∂lam, ∀ i ∈ S, cH i (p.2 i) = (A.m[H i | A.P.ms]) (p.2 i) := by
        refine ae_all_iff.mpr fun i => ?_
        by_cases hi : i ∈ S
        · have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
            ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
          have hHae0 : cH i =ᵐ[A.m] A.m[H i | A.P.ms] := by
            filter_upwards [condExp_abs_le_ae A.m A.P (H i)
              ((hH i (Finset.mem_insert_of_mem hi)).1.mono (A.roleSigma true).le le_rfl) 1
              (hH i (Finset.mem_insert_of_mem hi)).2] with y hy
            have hle := abs_le.mp hy; simp [cH, min_eq_right hle.2, max_eq_right hle.1]
          exact (hmp_i.quasiMeasurePreserving.ae_eq_comp hHae0).mono fun p hp _ => hp
        · exact ae_of_all _ fun _ h => absurd h hi
      have hφae : ∀ᵐ p ∂lam, ∀ i ∈ T, ∀ γ : Fin A.p,
          cφ i γ (A.x γ.succ (p.2 i)) = ((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) := by
        refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun γ => ?_
        have hmp_iγ : MeasurePreserving (fun p : Ω => A.x γ.succ (p.2 i)) lam (A.μ γ.succ) :=
          (A.hx_mp γ.succ).comp ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
        have hφae0 : cφ i γ =ᵐ[A.μ γ.succ] (A.μ γ.succ)[φ i γ | (A.D γ.succ).ms] := by
          filter_upwards [condExp_abs_le_ae (A.μ γ.succ) (A.D γ.succ) (φ i γ) (hφ i γ).1 1 (hφ i γ).2] with x hx
          have hle := abs_le.mp hx; simp [cφ, min_eq_right hle.2, max_eq_right hle.1]
        exact hmp_iγ.quasiMeasurePreserving.ae_eq_comp hφae0
      filter_upwards [hFae, hHae, hφae] with p hpF hpH hpφ
      dsimp only [Ψ_ce]
      have hpF' : cF p.1 = mW[F | DW.ms] p.1 := hpF
      rw [hpF', Finset.prod_congr rfl hpH,
        Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun γ _ => hpφ i hi γ]
    have hcoord : ∀ (ψ : ∀ γ : Fin A.p, A.X γ.succ → ℝ),
        (∀ γ, Measurable (ψ γ) ∧ ∀ x, |ψ γ x| ≤ 1) →
        lam[fun p => Ψ p * ∏ γ : Fin A.p, ψ γ (A.x γ.succ (p.2 i₀)) | Pstar.ms] =ᵐ[lam]
          fun p => Ψ_ce p * ∏ γ : Fin A.p, ((A.μ γ.succ)[ψ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) := by
      intro ψ hψ
      let φ' : ∀ (i : Fin K) (γ : Fin A.p), A.X γ.succ → ℝ := fun i γ x =>
        if i = i₀ then ψ γ x else φ i γ x
      have hφ' : ∀ i γ, Measurable (φ' i γ) ∧ ∀ x, |φ' i γ x| ≤ 1 := fun i γ => by
        by_cases h : i = i₀
        · simp only [φ', h, ↓reduceIte]; exact hψ γ
        · simp only [φ', h, ↓reduceIte]; exact hφ i γ
      have hih := ih (insert i₀ T) hdisj' H (fun i hi => hH i (Finset.mem_insert_of_mem hi)) φ' hφ'
      have hL : (fun p : Ω => Ψ p * ∏ γ : Fin A.p, ψ γ (A.x γ.succ (p.2 i₀))) =
          fun p => F p.1 * (∏ i ∈ S, H i (p.2 i)) *
            ∏ i ∈ insert i₀ T, ∏ γ : Fin A.p, φ' i γ (A.x γ.succ (p.2 i)) := by
        funext p; dsimp only [Ψ]
        rw [Finset.prod_insert hi₀_T]
        have h1 : ∏ γ : Fin A.p, φ' i₀ γ (A.x γ.succ (p.2 i₀)) = ∏ γ : Fin A.p, ψ γ (A.x γ.succ (p.2 i₀)) :=
          Finset.prod_congr rfl fun γ _ => by simp [φ']
        have h2 : ∏ i ∈ T, ∏ γ : Fin A.p, φ' i γ (A.x γ.succ (p.2 i)) =
            ∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i)) :=
          Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun γ _ => by
            have hne : i ≠ i₀ := fun h => hi₀_T (h ▸ hi)
            simp [φ', hne]
        rw [h1, h2]; ring
      rw [hL]
      filter_upwards [hih, hΨce_ae] with p hp hpΨ
      rw [hp, Finset.prod_insert hi₀_T]
      have h1 : ∏ γ : Fin A.p, ((A.μ γ.succ)[φ' i₀ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) =
          ∏ γ : Fin A.p, ((A.μ γ.succ)[ψ γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i₀)) :=
        Finset.prod_congr rfl fun γ _ => by
          have : φ' i₀ γ = ψ γ := funext fun x => by simp [φ']
          rw [this]
      have h2 : ∏ i ∈ T, ∏ γ : Fin A.p, ((A.μ γ.succ)[φ' i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) =
          ∏ i ∈ T, ∏ γ : Fin A.p, ((A.μ γ.succ)[φ i γ | (A.D γ.succ).ms]) (A.x γ.succ (p.2 i)) :=
        Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun γ _ => by
          have hne : i ≠ i₀ := fun h => hi₀_T (h ▸ hi)
          have : φ' i γ = φ i γ := funext fun x => by simp [φ', hne]
          rw [this]
      rw [h1, h2, hpΨ]; ring
    have hlift := lift_one_slot_add O DWc A lam hslot i₀ Ψ Ψ_ce hΨ_m hΨ_1 hΨce_m hΨce_1 hcoord
      (H i₀) (hH i₀ (Finset.mem_insert_self i₀ S)).1 (hH i₀ (Finset.mem_insert_self i₀ S)).2
    have hL_fin : (fun p : Ω => F p.1 * (∏ i ∈ insert i₀ S, H i (p.2 i)) *
        ∏ i ∈ T, ∏ γ : Fin A.p, φ i γ (A.x γ.succ (p.2 i))) =
        fun p => Ψ p * H i₀ (p.2 i₀) := by
      funext p; dsimp only [Ψ]; rw [Finset.prod_insert hi₀]; ring
    rw [hL_fin]
    filter_upwards [hlift, hΨce_ae] with p hp hpΨ
    rw [hp, hpΨ, Finset.prod_insert hi₀]; ring

/-- Bundled data of a selected law over a progression `(d, t)` of `O_base` and an `AuxSystem`. -/
private structure SelLawData (O_base : OrbitSpace) (K : ℕ) (b : Fin K → ℤ) where
  d : ℕ
  hd : 0 < d
  t : ℤ
  A : AuxSystem
  L : ℕ → A.X 0 → ℕ
  hL : IsGoodSelector L
  lam : Measure ((O_base.prog d t).Space × (Fin K → A.Y))
  [prob : IsProbabilityMeasure lam]
  sub : ℕ → ℕ
  hsub : StrictMono sub
  hR : MeasurePreserving (selectedShift (O_base.prog d t) A.Y A.S b) lam lam
  hev : ∀ (F : C((O_base.prog d t).Space, ℝ)) (H : Fin K → A.Y → ℝ),
    (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
    Tendsto (fun ℓ => ∫ y, cesaro (L (sub ℓ) (A.x 0 y)) (fun n : ℕ =>
      F ((O_base.prog d t).point n) * ∏ i : Fin K, H i (intIter A.S (b i * n) y)) ∂A.m)
      atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam))
  hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m
  hWslot : ∀ (F : C((O_base.prog d t).Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
    Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
    ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m)
  htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
    Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
    Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
    ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
      ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y ∂A.m

attribute [instance] SelLawData.prob

/-- Helper extracting the `d = 1, t = 0` admissible source data for any progression `O_base.prog d t`. -/
private theorem selLaw_orbit_data (O_base : OrbitSpace) (hO : AdmissibleOrbit O_base)
    {K : ℕ} {b : Fin K → ℤ} (S : SelLawData O_base K b) :
    let O' := O_base.prog S.d S.t
    ∃ (mW : Measure O'.Space) (_ : IsProbabilityMeasure mW),
      MeasurePreserving O'.homeo.toMeasurableEquiv mW mW ∧
      S.lam.map Prod.fst = mW ∧
      ∃ (DWc : ∀ r : Fin O'.r, SubSigma (O'.K r)),
        (∀ r : Fin O'.r,
          let μr := mW.map (fun w => w r)
          haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply r)
          Ergodic (O'.coordStep r 1) μr ∧ IsDistalFactor μr (O'.coordStep r 1) (DWc r) ∧
            IsRelativelyWeaklyMixing μr (O'.coordStep r 1) (DWc r)) ∧
        (∀ (ψ : O'.Space → ℂ), Measurable[(orbitDW O' DWc).ms] ψ → MemLp ψ ⊤ mW →
          ∀ (φ : ∀ r : Fin O'.r, O'.K r → ℂ),
            (∀ r, Measurable (φ r) ∧ MemLp (φ r) ⊤ (mW.map (fun w : O'.Space => w r))) →
            ∫ w, ψ w * (∏ r : Fin O'.r, φ r (w r)) ∂mW =
            ∫ w, ψ w * (∏ r : Fin O'.r,
              ((mW.map (fun w' : O'.Space => w' r))[φ r | (DWc r).ms]) (w r)) ∂mW) := by
  intro O'
  have hO' : AdmissibleOrbit O' := admissibleOrbit_prog O_base hO S.d S.hd S.t
  obtain ⟨_, mW, hmWp, hUd_mp, hmW_lim, _, DWc, hDWc, hDW_cond⟩ := hO' 1 zero_lt_one 0
  have hU1 : intIterEquiv O'.homeo.toMeasurableEquiv ((1 : ℕ) : ℤ) = O'.homeo.toMeasurableEquiv := by
    ext w i; exact congrFun (intIter_one O'.homeo.toMeasurableEquiv w) i
  rw [hU1] at hUd_mp
  have hmW_eq : S.lam.map Prod.fst = mW := by
    have hsm : ∀ ℓ, Measurable fun y => S.L (S.sub ℓ) (S.A.x 0 y) := fun ℓ =>
      (S.hL.1 (S.sub ℓ)).1.comp (S.A.hx_mp 0).measurable
    have hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ S.L (S.sub ℓ) (S.A.x 0 y) := fun N => by
      obtain ⟨ℓ₀, h⟩ := S.hL.2.1 N
      exact ⟨ℓ₀, fun ℓ hℓ y => h (S.sub ℓ) (hℓ.trans S.hsub.le_apply) _⟩
    exact selected_W_marginal O' hO' S.A.m S.A.S b _ hsm hsel S.lam S.hev mW hmW_lim
  exact ⟨mW, hmWp, hUd_mp, hmW_eq, DWc, hDWc, hDW_cond⟩

/-- Existence of a nonzero correlation (3.8) with `k ≥ 1` centered slots and `r` additional-role slots. -/
private def HasCorr (O_base : OrbitSpace) (K : ℕ) (b : Fin K → ℤ) (k r : ℕ) : Prop :=
  1 ≤ k ∧ ∃ (S : SelLawData O_base K b) (J : Finset (Fin K)) (e : Fin K → Bool)
    (F : C((O_base.prog S.d S.t).Space, ℝ)) (Fi : Fin K → S.A.Y → ℝ),
    J.card = k ∧ (J.filter fun i => e i = true).card = r ∧
    (∀ w, |F w| ≤ 1) ∧
    (∀ i, (∀ y, |Fi i y| ≤ 1) ∧
      if i ∈ J then Measurable[(S.A.roleSigma (e i)).ms] (Fi i) ∧ S.A.m[Fi i | S.A.P.ms] =ᵐ[S.A.m] 0
      else Measurable[S.A.P.ms] (Fi i)) ∧
    ∫ p, F p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam ≠ 0

/-- No correlation with `k = 1` centered slot exists (by Lemma 3.5(1)). -/
private theorem hasCorr_not_k_eq_one (hPub : PublishedInputs) (O_base : OrbitSpace)
    (hO : AdmissibleOrbit O_base) {K : ℕ} (b : Fin K → ℤ) (hb0 : ∀ i, b i ≠ 0) (r : ℕ) :
    ¬ HasCorr O_base K b 1 r := by
  rintro ⟨_, S, J, e, F, Fi, hJk, _, hF1, hFi, hne0⟩
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hJk
  obtain ⟨mW, _, hmW_mp, hmW_eq, DWc, hDWc, hDW_cond⟩ := selLaw_orbit_data O_base hO S
  let O' := O_base.prog S.d S.t
  let Ω := O'.Space × (Fin K → S.A.Y)
  let Pstar := selPstar O' DWc S.A K
  have hi₀_info := hFi i₀
  simp only [Finset.mem_singleton, ↓reduceIte] at hi₀_info
  have h1 := lem_3_5_part1 hPub O' mW hmW_mp DWc hDWc hDW_cond S.A b hb0 S.lam S.hR
    hmW_eq S.hslot S.hWslot i₀ (e i₀) F F.continuous.measurable 1 hF1 (Fi i₀) hi₀_info.2.1 1 hi₀_info.1
  let pref : Ω → ℝ := fun p => ∏ i ∈ Finset.univ.erase i₀, Fi i (p.2 i)
  have hpref_m : Measurable[Pstar.ms] pref := by
    refine Finset.measurable_fun_prod _ fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hi_info := hFi i
    simp only [Finset.mem_singleton, hne, ↓reduceIte] at hi_info
    exact (hi_info.2.comp (comap_measurable (fun p : Ω => p.2 i))).mono
      ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i).trans le_sup_right) le_rfl
  have hprod_pt : ∀ p : Ω, F p.1 * ∏ i : Fin K, Fi i (p.2 i) =
      (pref * fun p : Ω => F p.1 * Fi i₀ (p.2 i₀)) p := fun p => by
    dsimp only [pref, Pi.mul_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Fi i (p.2 i)) (Finset.mem_univ i₀)]; ring
  have hbody_int : Integrable (fun p : Ω => F p.1 * Fi i₀ (p.2 i₀)) S.lam :=
    wdr_integrable_of_abs_le S.lam _ ((F.continuous.measurable.comp measurable_fst).mul
      ((hi₀_info.2.1.mono (S.A.roleSigma (e i₀)).le le_rfl).comp ((measurable_pi_apply i₀).comp measurable_snd))) 1
      fun p => by rw [abs_mul]; exact (mul_le_mul (hF1 _) (hi₀_info.1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have htot_int : Integrable (pref * fun p : Ω => F p.1 * Fi i₀ (p.2 i₀)) S.lam :=
    wdr_integrable_of_abs_le S.lam _ ((hpref_m.mono Pstar.le le_rfl).mul ((F.continuous.measurable.comp measurable_fst).mul
      ((hi₀_info.2.1.mono (S.A.roleSigma (e i₀)).le le_rfl).comp ((measurable_pi_apply i₀).comp measurable_snd)))) 1
      fun p => by
        have h1 : |pref p| ≤ 1 := by
          simpa [pref] using (abs_prod_le_pow (Finset.univ.erase i₀) (fun i => Fi i (p.2 i)) 1 le_rfl (fun i => (hFi i).1 _))
        have h2 : |F p.1 * Fi i₀ (p.2 i₀)| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul (hF1 _) (hi₀_info.1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hce := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms) hpref_m.stronglyMeasurable htot_int hbody_int
  have hmp_i₀ : MeasurePreserving (fun p : Ω => p.2 i₀) S.lam S.A.m :=
    ⟨(measurable_pi_apply i₀).comp measurable_snd, S.hslot i₀⟩
  have h0_i₀ := hmp_i₀.quasiMeasurePreserving.ae (p := fun y => S.A.m[Fi i₀ | S.A.P.ms] y = 0) hi₀_info.2.2
  have hzero : ∫ p, F p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam = 0 := by
    simp_rw [hprod_pt]
    change ∫ p, (pref * fun p : Ω => F p.1 * Fi i₀ (p.2 i₀)) p ∂S.lam = 0
    rw [← integral_condExp Pstar.le, integral_congr_ae hce]
    have hz : (pref * S.lam[fun p => F p.1 * Fi i₀ (p.2 i₀) | Pstar.ms]) =ᵐ[S.lam] 0 := by
      filter_upwards [h1, h0_i₀] with p hp h0p
      dsimp only [Pi.mul_apply, Pi.zero_apply]
      have h0p' : S.A.m[Fi i₀ | S.A.P.ms] (p.2 i₀) = 0 := h0p
      rw [hp, h0p', mul_zero, mul_zero]
    rw [integral_congr_ae hz]; simp
  exact hne0 hzero

/-- No correlation with `r = k` (all centered slots in role `true`) exists (by Proposition 3.6). -/
private theorem hasCorr_not_r_eq_k (hPub : PublishedInputs) (O_base : OrbitSpace)
    (hO : AdmissibleOrbit O_base) {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0) (k : ℕ) :
    ¬ HasCorr O_base K b k k := by
  rintro ⟨hk1, S, J, e, F, Fi, hJk, hJr, hF1, hFi, hne0⟩
  obtain ⟨mW, _, hmW_mp, hmW_eq, DWc, hDWc, hDW_cond⟩ := selLaw_orbit_data O_base hO S
  let O' := O_base.prog S.d S.t
  let Ω := O'.Space × (Fin K → S.A.Y)
  let Pstar := selPstar O' DWc S.A K
  have hall_true : ∀ i ∈ J, e i = true := by
    have heq : J.filter (fun i => e i = true) = J :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ J) (by omega)
    intro i hi
    have hi' : i ∈ J.filter (fun i => e i = true) := by rwa [heq]
    exact (Finset.mem_filter.mp hi').2
  have hH_role : ∀ i ∈ J, Measurable[(S.A.roleSigma true).ms] (Fi i) ∧ ∀ y, |Fi i y| ≤ 1 := fun i hi => by
    have h1 := hFi i
    rw [if_pos hi, hall_true i hi] at h1
    exact ⟨h1.2.1, h1.1⟩
  have hprop := prop_3_6_role_slots hPub O' mW hmW_mp DWc hDWc hDW_cond S.A hK b hb hb0
    S.L S.hL S.sub S.hsub S.lam S.hR S.hev hmW_eq S.hslot S.hWslot S.htwo J F F.continuous.measurable
    hF1 Fi hH_role
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  let pref : Ω → ℝ := fun p => ∏ i ∈ Finset.univ \ J, Fi i (p.2 i)
  have hpref_m : Measurable[Pstar.ms] pref := by
    refine Finset.measurable_fun_prod _ fun i hi => ?_
    have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
    have h1 := hFi i; simp only [hni, ↓reduceIte] at h1
    exact (h1.2.comp (comap_measurable (fun p : Ω => p.2 i))).mono
      ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i).trans le_sup_right) le_rfl
  have hprod_pt : ∀ p : Ω, F p.1 * ∏ i : Fin K, Fi i (p.2 i) =
      (pref * fun p : Ω => F p.1 * ∏ i ∈ J, Fi i (p.2 i)) p := fun p => by
    dsimp only [pref, Pi.mul_apply]
    have hsplit : (∏ i : Fin K, Fi i (p.2 i)) =
        (∏ i ∈ Finset.univ \ J, Fi i (p.2 i)) * (∏ i ∈ J, Fi i (p.2 i)) := by
      rw [mul_comm, ← Finset.prod_mul_prod_compl J (fun i => Fi i (p.2 i))]
      congr 1
    rw [hsplit]; ring
  have hbody_int : Integrable (fun p : Ω => F p.1 * ∏ i ∈ J, Fi i (p.2 i)) S.lam :=
    wdr_integrable_of_abs_le S.lam _ ((F.continuous.measurable.comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun i hi =>
        ((hH_role i hi).1.mono (S.A.roleSigma true).le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd))) 1
      fun p => by
        rw [abs_mul]
        have hp : |∏ i ∈ J, Fi i (p.2 i)| ≤ 1 := by
          simpa using (abs_prod_le_pow J (fun i => Fi i (p.2 i)) 1 le_rfl (fun i => (hFi i).1 _))
        exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
  have htot_int : Integrable (pref * fun p : Ω => F p.1 * ∏ i ∈ J, Fi i (p.2 i)) S.lam :=
    wdr_integrable_of_abs_le S.lam _ ((hpref_m.mono Pstar.le le_rfl).mul ((F.continuous.measurable.comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun i hi =>
        ((hH_role i hi).1.mono (S.A.roleSigma true).le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)))) 1
      fun p => by
        have hp1 : |pref p| ≤ 1 := by
          simpa [pref] using (abs_prod_le_pow (Finset.univ \ J) (fun i => Fi i (p.2 i)) 1 le_rfl (fun i => (hFi i).1 _))
        have hp2 : |F p.1 * ∏ i ∈ J, Fi i (p.2 i)| ≤ 1 := by
          rw [abs_mul]
          have h2 : |∏ i ∈ J, Fi i (p.2 i)| ≤ 1 := by
            simpa using (abs_prod_le_pow J (fun i => Fi i (p.2 i)) 1 le_rfl (fun i => (hFi i).1 _))
          exact (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact (mul_le_mul hp1 hp2 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hce := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms) hpref_m.stronglyMeasurable htot_int hbody_int
  have hmp_i₀ : MeasurePreserving (fun p : Ω => p.2 i₀) S.lam S.A.m :=
    ⟨(measurable_pi_apply i₀).comp measurable_snd, S.hslot i₀⟩
  have hi₀_cent : S.A.m[Fi i₀ | S.A.P.ms] =ᵐ[S.A.m] 0 := by
    have h1 := hFi i₀; simp only [hi₀, ↓reduceIte] at h1; exact h1.2.2
  have h0_i₀ := hmp_i₀.quasiMeasurePreserving.ae (p := fun y => S.A.m[Fi i₀ | S.A.P.ms] y = 0) hi₀_cent
  have hzero : ∫ p, F p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam = 0 := by
    simp_rw [hprod_pt]
    change ∫ p, (pref * fun p : Ω => F p.1 * ∏ i ∈ J, Fi i (p.2 i)) p ∂S.lam = 0
    rw [← integral_condExp Pstar.le, integral_congr_ae hce]
    have hz : (pref * S.lam[fun p => F p.1 * ∏ i ∈ J, Fi i (p.2 i) | Pstar.ms]) =ᵐ[S.lam] 0 := by
      filter_upwards [hprop, h0_i₀] with p hp h0p
      dsimp only [Pi.mul_apply, Pi.zero_apply]
      have h0p' : S.A.m[Fi i₀ | S.A.P.ms] (p.2 i₀) = 0 := h0p
      rw [hp, Finset.prod_eq_zero hi₀ h0p', mul_zero, mul_zero]
    rw [integral_congr_ae hz]; simp
  exact hne0 hzero

/-- Extremal conditional independence (eq. (3.10)): if no correlation exists with `< k` centered
slots or with `k` centered slots and `> r` additional-role slots, then every `(A_set, e')` strictly
better than `(k, r)` satisfies the conditional product law given `P^*`. -/
private theorem ext_indep_of_extremal (hPub : PublishedInputs) (O_base : OrbitSpace)
    (hO : AdmissibleOrbit O_base) {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ) (hb0 : ∀ i, b i ≠ 0)
    (k r : ℕ)
    (hmin_k : ∀ k' < k, ∀ r', ¬ HasCorr O_base K b k' r')
    (hmax_r : ∀ r' > r, ¬ HasCorr O_base K b k r')
    (S : SelLawData O_base K b)
    (mW : Measure (O_base.prog S.d S.t).Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving (O_base.prog S.d S.t).homeo.toMeasurableEquiv mW mW)
    (hmW_eq : S.lam.map Prod.fst = mW)
    (DWc : ∀ j : Fin (O_base.prog S.d S.t).r, SubSigma ((O_base.prog S.d S.t).K j))
    (hDWc : ∀ j : Fin (O_base.prog S.d S.t).r,
      let μr := mW.map (fun w => w j)
      haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply j)
      Ergodic ((O_base.prog S.d S.t).coordStep j 1) μr ∧
        IsDistalFactor μr ((O_base.prog S.d S.t).coordStep j 1) (DWc j) ∧
        IsRelativelyWeaklyMixing μr ((O_base.prog S.d S.t).coordStep j 1) (DWc j))
    (hDW_cond : ∀ (ψ : (O_base.prog S.d S.t).Space → ℂ),
      Measurable[(orbitDW (O_base.prog S.d S.t) DWc).ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ j : Fin (O_base.prog S.d S.t).r, (O_base.prog S.d S.t).K j → ℂ),
        (∀ j, Measurable (φ j) ∧ MemLp (φ j) ⊤ (mW.map (fun w => w j))) →
        ∫ w, ψ w * (∏ j, φ j (w j)) ∂mW =
        ∫ w, ψ w * (∏ j, ((mW.map (fun w' => w' j))[φ j | (DWc j).ms]) (w j)) ∂mW)
    (A_set : Finset (Fin K)) (e' : Fin K → Bool)
    (hbetter : A_set.card < k ∨ (A_set.card = k ∧ r < (A_set.filter fun i => e' i = true).card))
    (F : (O_base.prog S.d S.t).Space → ℝ) (hF : Measurable F) (hF1 : ∀ w, |F w| ≤ 1)
    (H : Fin K → S.A.Y → ℝ)
    (hH : ∀ i ∈ A_set, Measurable[(S.A.roleSigma (e' i)).ms] (H i) ∧ ∀ y, |H i y| ≤ 1) :
    S.lam[fun p => F p.1 * ∏ i ∈ A_set, H i (p.2 i) | (selPstar (O_base.prog S.d S.t) DWc S.A K).ms] =ᵐ[S.lam]
      fun p => (mW[F | (orbitDW (O_base.prog S.d S.t) DWc).ms]) p.1 *
        ∏ i ∈ A_set, (S.A.m[H i | S.A.P.ms]) (p.2 i) := by
  classical
  let O' := O_base.prog S.d S.t
  let Ω := O'.Space × (Fin K → S.A.Y)
  let DW := orbitDW O' DWc
  let Pstar := selPstar O' DWc S.A K
  have hmp_W : MeasurePreserving (Prod.fst : Ω → O'.Space) S.lam mW := ⟨measurable_fst, hmW_eq⟩
  have hW_ce : S.lam[fun p : Ω => F p.1 | Pstar.ms] =ᵐ[S.lam] fun p => (mW[F | DW.ms]) p.1 := by
    have h1 := lem_3_5_part1 hPub O' mW hmW_mp DWc hDWc hDW_cond S.A b hb0 S.lam S.hR
      hmW_eq S.hslot S.hWslot ⟨0, hK⟩ false F hF 1 hF1 (fun _ => 1) measurable_const 1 (fun _ => by simp)
    simpa [condExp_const S.A.P.le (1 : ℝ)] using h1
  -- Expand `H i = c i + 2 * g i` for `i ∈ A_set`, where `c i = clamp_1(E[H i | P])` and `g i` is centered!
  let c : Fin K → S.A.Y → ℝ := fun i y =>
    if i ∈ A_set then max (-1) (min 1 (S.A.m[H i | S.A.P.ms] y)) else 1
  let g : Fin K → S.A.Y → ℝ := fun i y =>
    if i ∈ A_set then (1 / 2 : ℝ) * (H i y - c i y) else 0
  have hc_m : ∀ i, Measurable[S.A.P.ms] (c i) := fun i => by
    by_cases hi : i ∈ A_set
    · simp only [c, hi, ↓reduceIte]
      exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
    · simp only [c, hi, ↓reduceIte]; exact measurable_const
  have hc_1 : ∀ i y, |c i y| ≤ 1 := fun i y => by
    by_cases hi : i ∈ A_set
    · simp only [c, hi, ↓reduceIte]; exact abs_clamp_le _ _ zero_le_one
    · simp [c, hi]
  have hc_ae : ∀ i ∈ A_set, c i =ᵐ[S.A.m] S.A.m[H i | S.A.P.ms] := fun i hi => by
    filter_upwards [condExp_abs_le_ae S.A.m S.A.P (H i)
      ((hH i hi).1.mono (S.A.roleSigma (e' i)).le le_rfl) 1 (hH i hi).2] with y hy
    have hle := abs_le.mp hy
    simp [c, hi, min_eq_right hle.2, max_eq_right hle.1]
  have hg_role : ∀ i ∈ A_set, Measurable[(S.A.roleSigma (e' i)).ms] (g i) ∧ ∀ y, |g i y| ≤ 1 := fun i hi => by
    have hP_le : S.A.P.ms ≤ (S.A.roleSigma (e' i)).ms := by cases e' i <;> exact le_sup_left
    refine ⟨?_, fun y => ?_⟩
    · simp only [g, hi, ↓reduceIte]
      exact measurable_const.mul ((hH i hi).1.sub ((hc_m i).mono hP_le le_rfl))
    · simp only [g, hi, ↓reduceIte]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_sub (H i y) (c i y), (hH i hi).2 y, hc_1 i y]
  have hg_cent : ∀ i ∈ A_set, S.A.m[g i | S.A.P.ms] =ᵐ[S.A.m] 0 := fun i hi => by
    have hiH : Integrable (H i) S.A.m :=
      wdr_integrable_of_abs_le S.A.m (H i) ((hH i hi).1.mono (S.A.roleSigma (e' i)).le le_rfl) 1 (hH i hi).2
    have hic : Integrable (c i) S.A.m := wdr_integrable_of_abs_le S.A.m (c i) ((hc_m i).mono S.A.P.le le_rfl) 1 (hc_1 i)
    have hge : g i = (1 / 2 : ℝ) • (H i - c i) := funext fun y => by simp [g, hi]
    rw [hge]
    have h1 := condExp_smul (1 / 2 : ℝ) (H i - c i) S.A.P.ms (μ := S.A.m)
    have h2 := condExp_sub hiH hic S.A.P.ms
    have h3 : S.A.m[c i | S.A.P.ms] = c i := condExp_of_stronglyMeasurable S.A.P.le (hc_m i).stronglyMeasurable hic
    filter_upwards [h1, h2, hc_ae i hi] with y hy1 hy2 hyc
    rw [hy1]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hy2]; dsimp only [Pi.sub_apply]
    rw [h3, hyc, sub_self, mul_zero]; rfl
  -- Any nonempty `J' ⊆ A_set` has `lam[F(W) * ∏_{i ∈ J'} g i (p.2 i) | Pstar] = 0` by `hmin_k`/`hmax_r`!
  have hnonempty_zero : ∀ J' ∈ A_set.powerset, J' ≠ ∅ →
      S.lam[fun p : Ω => F p.1 * ∏ i ∈ J', g i (p.2 i) | Pstar.ms] =ᵐ[S.lam] 0 := by
    intro J' hJ'p hJ'ne
    have hJ'sub : J' ⊆ A_set := Finset.mem_powerset.mp hJ'p
    have hJ'1 : 1 ≤ J'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ'ne)
    have hno_corr : ¬ HasCorr O_base K b J'.card (J'.filter fun i => e' i = true).card := by
      rcases hbetter with hlt | ⟨heq, hgt⟩
      · exact hmin_k J'.card ((Finset.card_le_card hJ'sub).trans_lt hlt) _
      · by_cases hEq : J' = A_set
        · subst hEq; rw [heq]; exact hmax_r _ hgt
        · have hlt' : J'.card < k := heq ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ'sub, hEq⟩)
          exact hmin_k J'.card hlt' _
    let target : Ω → ℝ := fun p => F p.1 * ∏ i ∈ J', g i (p.2 i)
    have ht_m : Measurable target :=
      (hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i hi =>
        ((hg_role i (hJ'sub hi)).1.mono (S.A.roleSigma (e' i)).le le_rfl).comp
          ((measurable_pi_apply i).comp measurable_snd))
    have ht_1 : ∀ p, |target p| ≤ 1 := fun p => by
      dsimp only [target]; rw [abs_mul]
      have hp : |∏ i ∈ J', g i (p.2 i)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ i ∈ J', |g i (p.2 i)| ≤ ∏ _i ∈ J', (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (hg_role i (hJ'sub hi)).2 _
          _ = 1 := by simp
      exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    have ht_int : Integrable target S.lam := wdr_integrable_of_abs_le S.lam target ht_m 1 ht_1
    let 𝒮 : Set (Set Ω) := {u | ∃ (SW : Set O'.Space) (SP : Fin K → Set S.A.Y),
      MeasurableSet[DW.ms] SW ∧ (∀ l, MeasurableSet[S.A.P.ms] (SP l)) ∧
      u = Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l}
    have h𝒮_pi : IsPiSystem 𝒮 := by
      rintro _ ⟨SW₁, SP₁, hW₁, hP₁, rfl⟩ _ ⟨SW₂, SP₂, hW₂, hP₂, rfl⟩ _
      refine ⟨SW₁ ∩ SW₂, fun l => SP₁ l ∩ SP₂ l, hW₁.inter hW₂, fun l => (hP₁ l).inter (hP₂ l), ?_⟩
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ⟨⟨a1, a2⟩, fun l => ⟨b1 l, b2 l⟩⟩,
        fun ⟨⟨a1, a2⟩, b⟩ => ⟨⟨a1, fun l => (b l).1⟩, ⟨a2, fun l => (b l).2⟩⟩⟩
    have h𝒮_gen : Pstar.ms = MeasurableSpace.generateFrom 𝒮 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ (iSup_le fun l => ?_)
        · rintro _ ⟨SW, hSW, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨SW, fun _ => Set.univ, hSW, fun _ => MeasurableSet.univ, by simp⟩
        · rintro _ ⟨S₀, hS₀, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, fun l' => if h : l' = l then S₀ else Set.univ, MeasurableSet.univ,
              fun l' => by
                by_cases h : l' = l
                · simp only [h, ↓reduceIte]; exact hS₀
                · simp [h], ?_⟩
          ext p; simp only [Set.preimage_univ, Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
          refine ⟨fun h l' => ?_, fun h => by simpa using h l⟩
          by_cases hl : l' = l
          · subst hl; simpa using h
          · simp [hl]
      · rintro _ ⟨SW, SP, hSW, hSP, rfl⟩
        refine (le_sup_left (a := (SubSigma.comap Prod.fst measurable_fst DW).ms) _
          ⟨SW, hSW, rfl⟩).inter (MeasurableSet.iInter fun l => ?_)
        exact (le_sup_right (a := (SubSigma.comap Prod.fst measurable_fst DW).ms)) _
          (le_iSup (fun l' : Fin K => (SubSigma.comap (fun p : Ω => p.2 l')
            ((measurable_pi_apply l').comp measurable_snd) S.A.P).ms) l _ ⟨SP l, hSP l, rfl⟩)
    have hbasic : ∀ u ∈ 𝒮, ∫ p in u, target p ∂S.lam = 0 := by
      rintro _ ⟨SW, SP, hSW, hSP, rfl⟩
      have hSW_amb : MeasurableSet SW := DW.le _ hSW
      have hSP_amb : ∀ l, MeasurableSet (SP l) := fun l => S.A.P.le _ (hSP l)
      have hu_amb : MeasurableSet (Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l) :=
        (measurable_fst hSW_amb).inter (MeasurableSet.iInter fun l =>
          ((measurable_pi_apply l).comp measurable_snd) (hSP_amb l))
      let Fw : O'.Space → ℝ := SW.indicator F
      have hFw_m : Measurable Fw := hF.indicator hSW_amb
      have hFw_1 : ∀ w, |Fw w| ≤ 1 := fun w => by dsimp only [Fw]; by_cases hw : w ∈ SW <;> simp [hw, hF1]
      let Fi : Fin K → S.A.Y → ℝ := fun i y =>
        if i ∈ J' then (SP i).indicator (g i) y else (SP i).indicator (fun _ => (1 : ℝ)) y
      have hFi_spec : ∀ i, (∀ y, |Fi i y| ≤ 1) ∧
          if i ∈ J' then Measurable[(S.A.roleSigma (e' i)).ms] (Fi i) ∧ S.A.m[Fi i | S.A.P.ms] =ᵐ[S.A.m] 0
          else Measurable[S.A.P.ms] (Fi i) := fun i => by
        by_cases hi : i ∈ J'
        · simp only [Fi, hi, ↓reduceIte]
          have hP_le : S.A.P.ms ≤ (S.A.roleSigma (e' i)).ms := by cases e' i <;> exact le_sup_left
          refine ⟨fun y => by by_cases hy : y ∈ SP i <;> simp [hy, (hg_role i (hJ'sub hi)).2],
            (hg_role i (hJ'sub hi)).1.indicator (hP_le _ (hSP i)), ?_⟩
          have hi_g : Integrable (g i) S.A.m :=
            wdr_integrable_of_abs_le S.A.m (g i) ((hg_role i (hJ'sub hi)).1.mono (S.A.roleSigma (e' i)).le le_rfl)
              1 (hg_role i (hJ'sub hi)).2
          filter_upwards [condExp_indicator hi_g (hSP i), hg_cent i (hJ'sub hi)] with y hy1 hy2
          rw [hy1]; by_cases hy : y ∈ SP i <;> simp [hy, hy2]
        · simp only [Fi, hi, ↓reduceIte]
          exact ⟨fun y => by by_cases hy : y ∈ SP i <;> simp [hy], measurable_const.indicator (hSP i)⟩
      have hind_eq : (Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l).indicator target =
          fun p => Fw p.1 * ∏ i : Fin K, Fi i (p.2 i) := by
        ext p
        by_cases hw : p.1 ∈ SW
        · by_cases hp : ∀ l : Fin K, p.2 l ∈ SP l
          · have hmem : p ∈ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
              ⟨hw, Set.mem_iInter.mpr hp⟩
            rw [Set.indicator_of_mem hmem]
            have hprod : (∏ i : Fin K, Fi i (p.2 i)) = ∏ i ∈ J', g i (p.2 i) := by
              rw [← Finset.prod_mul_prod_compl J' (fun i => Fi i (p.2 i))]
              have h1 : ∏ i ∈ J', Fi i (p.2 i) = ∏ i ∈ J', g i (p.2 i) :=
                Finset.prod_congr rfl fun i hi => by simp [Fi, hi, hp i]
              have h2 : ∏ i ∈ J'ᶜ, Fi i (p.2 i) = 1 :=
                Finset.prod_eq_one fun i hi => by simp [Fi, Finset.mem_compl.mp hi, hp i]
              rw [h1, h2, mul_one]
            simp [target, Fw, hw, hprod]
          · push Not at hp; obtain ⟨l₀, hl₀⟩ := hp
            have hnot : p ∉ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
              fun h => hl₀ (Set.mem_iInter.mp h.2 l₀)
            rw [Set.indicator_of_notMem hnot,
              Finset.prod_eq_zero (Finset.mem_univ l₀) (by dsimp only [Fi]; split_ifs <;> simp [hl₀]),
              mul_zero]
        · have hnot : p ∉ Prod.fst ⁻¹' SW ∩ ⋂ l : Fin K, (fun p : Ω => p.2 l) ⁻¹' SP l :=
            fun h => hw h.1
          rw [Set.indicator_of_notMem hnot]; simp [Fw, hw]
      rw [← integral_indicator hu_amb, hind_eq]
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨Fc, hFc_c, hFc_1, hFc_close⟩ := exists_continuous_close mW Fw hFw_m 1 zero_le_one hFw_1 ε hε
      have h0 : ∫ p : Ω, Fc p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam = 0 := by
        by_contra hne
        exact hno_corr ⟨hJ'1, S, J', e', ⟨Fc, hFc_c⟩, Fi, rfl, rfl, hFc_1, hFi_spec, hne⟩
      have hFi_prod_m : Measurable (fun p : Ω => ∏ i : Fin K, Fi i (p.2 i)) :=
        Finset.measurable_fun_prod _ fun i _ => by
          by_cases hi : i ∈ J'
          · have h1 := (hFi_spec i).2; simp only [hi, ↓reduceIte] at h1
            exact (h1.1.mono (S.A.roleSigma (e' i)).le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)
          · have h1 := (hFi_spec i).2; simp only [hi, ↓reduceIte] at h1
            exact (h1.mono S.A.P.le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)
      have hFi_prod_1 : ∀ p : Ω, |∏ i : Fin K, Fi i (p.2 i)| ≤ 1 := fun p => by
        simpa using (abs_prod_le_pow Finset.univ (fun i => Fi i (p.2 i)) 1 le_rfl (fun i => (hFi_spec i).1 _))
      have hi1 : Integrable (fun p : Ω => Fw p.1 * ∏ i : Fin K, Fi i (p.2 i)) S.lam :=
        wdr_integrable_of_abs_le S.lam _ ((hFw_m.comp measurable_fst).mul hFi_prod_m) 1 fun p => by
          rw [abs_mul]; exact (mul_le_mul (hFw_1 _) (hFi_prod_1 p) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hi2 : Integrable (fun p : Ω => Fc p.1 * ∏ i : Fin K, Fi i (p.2 i)) S.lam :=
        wdr_integrable_of_abs_le S.lam _ ((hFc_c.measurable.comp measurable_fst).mul hFi_prod_m) 1 fun p => by
          rw [abs_mul]; exact (mul_le_mul (hFc_1 _) (hFi_prod_1 p) (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [Real.dist_eq, sub_zero]
      have hsub : ∫ p : Ω, Fw p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam =
          ∫ p : Ω, (Fw p.1 - Fc p.1) * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam := by
        have h1 : (∫ p : Ω, Fw p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam) -
            (∫ p : Ω, Fc p.1 * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam) =
            ∫ p : Ω, (Fw p.1 - Fc p.1) * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam := by
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)
        linarith [h0]
      rw [hsub]
      calc |∫ p : Ω, (Fw p.1 - Fc p.1) * ∏ i : Fin K, Fi i (p.2 i) ∂S.lam|
            ≤ ∫ p : Ω, |(Fw p.1 - Fc p.1) * ∏ i : Fin K, Fi i (p.2 i)| ∂S.lam := abs_integral_le_integral_abs
        _ ≤ ∫ p : Ω, |Fw p.1 - Fc p.1| ∂S.lam := by
              refine integral_mono ((hi1.sub hi2).congr (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)).abs
                (wdr_integrable_of_abs_le S.lam _ ((hFw_m.comp measurable_fst).sub
                  (hFc_c.measurable.comp measurable_fst)).abs 2 fun p => by
                    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hFw_1 p.1, hFc_1 p.1])) fun p => ?_
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hFi_prod_1 p)
        _ = ∫ w, |Fw w - Fc w| ∂mW :=
              mp_integral_comp hmp_W (fun w => |Fw w - Fc w|) (hFw_m.sub hFc_c.measurable).abs.aestronglyMeasurable
        _ ≤ ε := hFc_close
    have huniv : ∫ p, target p ∂S.lam = 0 := by
      have h := hbasic Set.univ ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
        fun _ => MeasurableSet.univ, by simp⟩
      simpa using h
    have hall : ∀ u : Set Ω, MeasurableSet[Pstar.ms] u → ∫ p in u, target p ∂S.lam = 0 := by
      intro u hu
      induction u, hu using MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi with
      | empty => simp
      | basic u hu => exact hbasic u hu
      | compl u hu ih =>
        have hL := integral_add_compl (Pstar.le u hu) ht_int
        linarith
      | iUnion fn hdisj hfn ih =>
        rw [integral_iUnion (fun n => Pstar.le _ (hfn n)) hdisj ht_int.integrableOn, tsum_congr ih, tsum_zero]
    exact (ae_eq_condExp_of_forall_setIntegral_eq Pstar.le ht_int
      (fun _ _ _ => integrableOn_zero) (fun u hu _ => by rw [integral_zero, hall u hu])
      aestronglyMeasurable_const).symm
  -- Combine expansion over `J' ∈ A_set.powerset`!
  let term : Finset (Fin K) → Ω → ℝ := fun J' p =>
    (2 : ℝ) ^ J'.card * (∏ i ∈ A_set \ J', c i (p.2 i)) * (F p.1 * ∏ i ∈ J', g i (p.2 i))
  have hc_Pstar : ∀ i : Fin K, Measurable[Pstar.ms] (fun p : Ω => c i (p.2 i)) := fun i =>
    ((hc_m i).comp (comap_measurable (fun p : Ω => p.2 i))).mono
      ((le_iSup (fun l : Fin K => (SubSigma.comap (fun p : Ω => p.2 l)
        ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i).trans le_sup_right) le_rfl
  have hterm_int : ∀ J' ∈ A_set.powerset, Integrable (term J') S.lam := fun J' hJ'p => by
    have hJ'sub : J' ⊆ A_set := Finset.mem_powerset.mp hJ'p
    refine wdr_integrable_of_abs_le S.lam _
      ((measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => (hc_Pstar i).mono Pstar.le le_rfl)).mul
        ((hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i hi =>
          ((hg_role i (hJ'sub hi)).1.mono (S.A.roleSigma (e' i)).le le_rfl).comp
            ((measurable_pi_apply i).comp measurable_snd))))
      ((2 : ℝ) ^ J'.card) fun p => ?_
    dsimp only [term]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ J'.card)]
    have h1 : |∏ i ∈ A_set \ J', c i (p.2 i)| ≤ 1 := by
      simpa using (abs_prod_le_pow (A_set \ J') (fun i => c i (p.2 i)) 1 le_rfl (fun i => hc_1 i _))
    have h2 : |∏ i ∈ J', g i (p.2 i)| ≤ 1 := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ J', |g i (p.2 i)| ≤ ∏ _i ∈ J', (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (hg_role i (hJ'sub hi)).2 _
        _ = 1 := by simp
    have h3 : |F p.1| * |∏ i ∈ J', g i (p.2 i)| ≤ 1 :=
      (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul (mul_le_of_le_one_right (by positivity) h1) h3
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans (by simp)
  have hexpand : (fun p : Ω => F p.1 * ∏ i ∈ A_set, H i (p.2 i)) = ∑ J' ∈ A_set.powerset, term J' := by
    funext p; rw [Finset.sum_apply]
    have hprod_eq : ∏ i ∈ A_set, H i (p.2 i) = ∏ i ∈ A_set, ((2 : ℝ) * g i (p.2 i) + c i (p.2 i)) :=
      Finset.prod_congr rfl fun i hi => by dsimp only [g]; simp only [hi, ↓reduceIte]; ring
    rw [hprod_eq, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' _ => ?_
    dsimp only [term]; rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
  have hterm_ce : ∀ J' ∈ A_set.powerset,
      S.lam[term J' | Pstar.ms] =ᵐ[S.lam]
        if J' = ∅ then fun p => (mW[F | DW.ms]) p.1 * ∏ i ∈ A_set, c i (p.2 i) else 0 := by
    intro J' hJ'p
    have hJ'sub : J' ⊆ A_set := Finset.mem_powerset.mp hJ'p
    let pref : Ω → ℝ := fun p => (2 : ℝ) ^ J'.card * ∏ i ∈ A_set \ J', c i (p.2 i)
    let body : Ω → ℝ := fun p => F p.1 * ∏ i ∈ J', g i (p.2 i)
    have hpref_m : Measurable[Pstar.ms] pref :=
      measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => hc_Pstar i)
    have hbody_int : Integrable body S.lam :=
      wdr_integrable_of_abs_le S.lam _ ((hF.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i hi =>
        ((hg_role i (hJ'sub hi)).1.mono (S.A.roleSigma (e' i)).le le_rfl).comp
          ((measurable_pi_apply i).comp measurable_snd))) 1 fun p => by
        dsimp only [body]; rw [abs_mul]
        have h2 : |∏ i ∈ J', g i (p.2 i)| ≤ 1 := by
          rw [Finset.abs_prod]
          calc ∏ i ∈ J', |g i (p.2 i)| ≤ ∏ _i ∈ J', (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (hg_role i (hJ'sub hi)).2 _
            _ = 1 := by simp
        exact (mul_le_mul (hF1 _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hmul := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms)
      hpref_m.stronglyMeasurable (hterm_int J' hJ'p) hbody_int
    change S.lam[pref * body | Pstar.ms] =ᵐ[S.lam] _
    by_cases hJe : J' = ∅
    · subst hJe; simp only [↓reduceIte]
      have hbody_eq : (fun p : Ω => F p.1 * ∏ i ∈ (∅ : Finset (Fin K)), g i (p.2 i)) = fun p => F p.1 :=
        funext fun p => by simp
      have hbody_eq2 : body = fun p : Ω => F p.1 := hbody_eq
      have hpref_eq : ∀ p, pref p = ∏ i ∈ A_set, c i (p.2 i) := fun p => by simp [pref]
      rw [hbody_eq] at hmul
      rw [hbody_eq2]
      filter_upwards [hmul, hW_ce] with p hmp hWp
      have hmp' : S.lam[pref * fun p' => F p'.1 | Pstar.ms] p = pref p * S.lam[fun p' => F p'.1 | Pstar.ms] p := hmp
      rw [hmp', hpref_eq p, hWp, mul_comm]
    · simp only [hJe, ↓reduceIte]
      filter_upwards [hmul, hnonempty_zero J' hJ'p hJe] with p hmp h0p
      rw [hmp]; dsimp only [Pi.mul_apply, Pi.zero_apply]; rw [h0p]; simp
  have hsum_ce := condExp_finsetSum (μ := S.lam) (m := Pstar.ms) (s := A_set.powerset) hterm_int
  have hterm_all : ∀ᵐ p ∂S.lam, ∀ J' ∈ A_set.powerset,
      S.lam[term J' | Pstar.ms] p =
        if J' = ∅ then (mW[F | DW.ms]) p.1 * ∏ i ∈ A_set, c i (p.2 i) else 0 := by
    refine ae_all_iff.mpr fun J' => ?_
    by_cases hJ' : J' ∈ A_set.powerset
    · filter_upwards [hterm_ce J' hJ'] with p hp _
      by_cases hJe : J' = ∅
      · subst hJe; exact hp
      · simp only [hJe, ↓reduceIte] at hp ⊢; exact hp
    · exact ae_of_all _ fun _ h => absurd h hJ'
  have hc_pull_all : ∀ᵐ p ∂S.lam, ∀ i ∈ A_set, c i (p.2 i) = (S.A.m[H i | S.A.P.ms]) (p.2 i) := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ A_set
    · have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) S.lam S.A.m :=
        ⟨(measurable_pi_apply i).comp measurable_snd, S.hslot i⟩
      exact (hmp_i.quasiMeasurePreserving.ae_eq_comp (hc_ae i hi)).mono fun p hp _ => hp
    · exact ae_of_all _ fun _ h => absurd h hi
  rw [hexpand]
  filter_upwards [hsum_ce, hterm_all, hc_pull_all] with p hsp htp hcp
  rw [hsp, Finset.sum_apply]
  have hsum_eq : ∑ J' ∈ A_set.powerset, S.lam[term J' | Pstar.ms] p =
      (mW[F | DW.ms]) p.1 * ∏ i ∈ A_set, c i (p.2 i) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin K))]
    · simpa using htp ∅ (Finset.empty_mem_powerset A_set)
    · intro J' hJ' hne; simpa [hne] using htp J' hJ'
    · intro h; exact absurd (Finset.empty_mem_powerset A_set) h
  rw [hsum_eq]
  congr 1
  exact Finset.prod_congr rfl fun i hi => hcp i hi

private theorem intIter_selectedShift (O : OrbitSpace) (Y : Type) [MeasurableSpace Y]
    (S : Y ≃ᵐ Y) {K : ℕ} (b : Fin K → ℤ) (k : ℤ) (z : O.Space × (Fin K → Y)) :
    intIter (selectedShift O Y S b) k z =
      (intIter O.homeo.toMeasurableEquiv k z.1, fun i => intIter S (b i * k) (z.2 i)) := by
  induction k using Int.induction_on generalizing z with
  | zero =>
    ext1
    · exact intIter_zero O.homeo.toMeasurableEquiv z.1
    · funext i; simp [intIter_zero]
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, intIter_add, intIter_one, ih]
    ext1
    · change O.homeo.toMeasurableEquiv (intIter O.homeo.toMeasurableEquiv n z.1) = _
      rw [← intIter_one O.homeo.toMeasurableEquiv, ← intIter_add]
    · funext i
      change intIter S (b i) (intIter S (b i * (n : ℤ)) (z.2 i)) = _
      rw [← intIter_add]; congr 1; ring
  | pred n ih =>
    have hsymm : ∀ w : O.Space × (Fin K → Y),
        (selectedShift O Y S b).symm w =
          (O.homeo.toMeasurableEquiv.symm w.1, fun i => intIter S (-b i) (w.2 i)) := fun w => by
      ext1
      · rfl
      · funext i
        change ((intIterEquiv S (b i)).symm (w.2 i)) = intIter S (-b i) (w.2 i)
        change ((S.toEquiv ^ b i)⁻¹ : Equiv.Perm Y) (w.2 i) = (S.toEquiv ^ (-b i)) (w.2 i)
        rw [zpow_neg]
    rw [show (-(n : ℤ) - 1) = (-1 : ℤ) + (-(n : ℤ)) by ring, intIter_add, ih]
    have hm1 : ∀ w, intIter (selectedShift O Y S b) (-1) w = (selectedShift O Y S b).symm w :=
      fun w => by simp [intIter, zpow_neg_one]
    rw [hm1, hsymm]
    ext1
    · have hm1' : O.homeo.toMeasurableEquiv.symm (intIter O.homeo.toMeasurableEquiv (-(n : ℤ)) z.1) =
          intIter O.homeo.toMeasurableEquiv (-1) (intIter O.homeo.toMeasurableEquiv (-(n : ℤ)) z.1) := by
        simp [intIter, zpow_neg_one]
      rw [hm1', ← intIter_add]
    · funext i
      dsimp only
      rw [← intIter_add]; congr 1; ring

private theorem aux_roleSigma_intIter_measurable (A : AuxSystem) (e : Bool) (c : ℤ) :
    Measurable[(A.roleSigma e).ms, (A.roleSigma e).ms] (intIterEquiv A.S c) := by
  have hP_inv : IsInvFactor (intIterEquiv A.S c) A.P :=
    isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) c
  rw [aux_roleSigma_eq_iSup]
  change Measurable[(A.P.ms ⊔ ⨆ s : A.roleIdx e, MeasurableSpace.comap (A.x (A.roleγ e s)) inferInstance),
      (A.P.ms ⊔ ⨆ s : A.roleIdx e, MeasurableSpace.comap (A.x (A.roleγ e s)) inferInstance)]
    (intIterEquiv A.S c)
  rw [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le ?_ (iSup_le fun s => ?_)
  · exact le_trans (le_of_eq hP_inv) le_sup_left
  · rw [MeasurableSpace.comap_comp]
    have hcomp : A.x (A.roleγ e s) ∘ intIterEquiv A.S c =
        intIterEquiv (A.T (A.roleγ e s)) (A.q (A.roleγ e s) * c) ∘ A.x (A.roleγ e s) :=
      funext fun y => aux_x_intIter A (A.roleγ e s) c y
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact le_trans (MeasurableSpace.comap_mono (measurable_intIter _ _).comap_le)
      ((le_iSup (fun s' : A.roleIdx e => MeasurableSpace.comap (A.x (A.roleγ e s')) inferInstance) s).trans
        le_sup_right)

private theorem cesaro_mul_residues (B N : ℕ) (hB : 0 < B) (a : ℕ → ℝ) :
    (B : ℝ)⁻¹ * ∑ t : Fin B, cesaro N (fun n => a (B * n + t.val)) = cesaro (B * N) a := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cesaro]
  · unfold cesaro
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv_rev, ← Nat.cast_mul, mul_comm N B]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p : Fin B × ℕ => B * p.2 + p.1.val)
      (fun u : ℕ => (⟨u % B, Nat.mod_lt u hB⟩, u / B)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨t, n⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
      have ht : t.val < B := t.isLt
      nlinarith
    · intro u hu
      simp only [Finset.mem_range, Finset.mem_product, Finset.mem_univ, true_and] at hu ⊢
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by rwa [mul_comm])
    · rintro ⟨t, n⟩ _
      ext
      · dsimp only
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      · dsimp only
        rw [Nat.mul_add_div hB, Nat.div_eq_of_lt t.isLt, add_zero]
    · intro u _
      exact Nat.div_add_mod u B

private theorem abs_cesaro_sub_cesaro_le (N₁ N₂ : ℕ) (h1 : 1 ≤ N₁) (h12 : N₁ ≤ N₂)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    |cesaro N₁ a - cesaro N₂ a| ≤ 2 * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
  unfold cesaro
  have hN1_pos : (0 : ℝ) < N₁ := by exact_mod_cast (by omega : 0 < N₁)
  have hN2_pos : (0 : ℝ) < N₂ := by exact_mod_cast (by omega : 0 < N₂)
  have hN1_le : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast h12
  have hsplit : ∑ u ∈ Finset.range N₂, a u =
      (∑ u ∈ Finset.range N₁, a u) + ∑ u ∈ Finset.Ico N₁ N₂, a u :=
    (Finset.sum_range_add_sum_Ico a h12).symm
  rw [hsplit, mul_add]
  have hdiff : (N₁ : ℝ)⁻¹ * ∑ u ∈ Finset.range N₁, a u -
      ((N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.range N₁, a u + (N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.Ico N₁ N₂, a u) =
      ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ u ∈ Finset.range N₁, a u -
      (N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.Ico N₁ N₂, a u := by ring
  rw [hdiff]
  have hA : |((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ u ∈ Finset.range N₁, a u| ≤
      ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
    have hnn : 0 ≤ (N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹ := sub_nonneg.mpr (inv_anti₀ hN1_pos hN1_le)
    rw [abs_mul, abs_of_nonneg hnn]
    have hs1 : |∑ u ∈ Finset.range N₁, a u| ≤ (N₁ : ℝ) := by
      calc |∑ u ∈ Finset.range N₁, a u| ≤ ∑ u ∈ Finset.range N₁, |a u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Finset.range N₁, (1 : ℝ) := Finset.sum_le_sum fun u _ => ha u
        _ = (N₁ : ℝ) := by simp
    calc ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * |∑ u ∈ Finset.range N₁, a u|
          ≤ ((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * (N₁ : ℝ) := mul_le_mul_of_nonneg_left hs1 hnn
      _ = ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
            rw [Nat.cast_sub h12]; field_simp [hN1_pos.ne', hN2_pos.ne']
  have hB : |(N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.Ico N₁ N₂, a u| ≤ ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN2_pos)]
    have hs2 : |∑ u ∈ Finset.Ico N₁ N₂, a u| ≤ ((N₂ - N₁ : ℕ) : ℝ) := by
      calc |∑ u ∈ Finset.Ico N₁ N₂, a u| ≤ ∑ u ∈ Finset.Ico N₁ N₂, |a u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Finset.Ico N₁ N₂, (1 : ℝ) := Finset.sum_le_sum fun u _ => ha u
        _ = ((N₂ - N₁ : ℕ) : ℝ) := by simp
    calc (N₂ : ℝ)⁻¹ * |∑ u ∈ Finset.Ico N₁ N₂, a u|
          ≤ (N₂ : ℝ)⁻¹ * ((N₂ - N₁ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hs2 (inv_pos.mpr hN2_pos).le
      _ = ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by rw [div_eq_inv_mul]
  calc |((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ u ∈ Finset.range N₁, a u -
        (N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.Ico N₁ N₂, a u|
        ≤ |((N₁ : ℝ)⁻¹ - (N₂ : ℝ)⁻¹) * ∑ u ∈ Finset.range N₁, a u| +
          |(N₂ : ℝ)⁻¹ * ∑ u ∈ Finset.Ico N₁ N₂, a u| := abs_sub _ _
    _ ≤ ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) + ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := add_le_add hA hB
    _ = 2 * ((N₂ - N₁ : ℕ) : ℝ) / (N₂ : ℝ) := by ring

set_option maxHeartbeats 1200000 in
/-- **Extremal step (Section 3.3, eqs. (3.11)–(3.12))**:
given an extremizer `(k, r)` with `2 ≤ k`, `r < k`, minimal `k`, and maximal `r`,
the residue-averaged square construction produces a correlation with `k` centered slots
and `r + 1` additional roles, contradicting maximality of `r`. -/
private theorem hasCorr_step_r_succ
    (hPub : PublishedInputs) (O_base : OrbitSpace) (hO : AdmissibleOrbit O_base)
    {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (k r : ℕ) (hk2 : 2 ≤ k) (hrk : r < k)
    (hmin_k : ∀ k' < k, ∀ r', ¬ HasCorr O_base K b k' r')
    (hmax_r : ∀ r' > r, ¬ HasCorr O_base K b k r')
    (hcorr : HasCorr O_base K b k r) : False := by
  classical
  rcases hcorr with ⟨hk1, S, J, e, F, Fi, hJk, hJr, hF1, hFi, hne0⟩
  obtain ⟨mW, _, hmW_mp, hmW_eq, DWc, hDWc, hDW_cond⟩ := selLaw_orbit_data O_base hO S
  let O' := O_base.prog S.d S.t
  let Z := O'.Space × (Fin K → S.A.Y)
  let DW := orbitDW O' DWc
  let Pstar := selPstar O' DWc S.A K
  let R_raw := selectedShift O' S.A.Y S.A.S b
  -- Step 1: Choose `i_b ∈ J` with `e i_b = false` and set `B = |b i_b| ≥ 1`, `ε = sgn(b i_b)`.
  have hib_ex : ∃ i_b ∈ J, e i_b = false := by
    by_contra hall
    push Not at hall
    have heq : J.filter (fun i => e i = true) = J := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi; cases h : e i with
      | true => rfl
      | false => exact absurd h (hall i hi)
    rw [heq, hJk] at hJr; omega
  obtain ⟨i_b, hi_b_J, he_ib⟩ := hib_ex
  let B : ℕ := (b i_b).natAbs
  have hB_pos : 0 < B := Int.natAbs_pos.mpr (hb0 i_b)
  let ε : ℤ := if 0 < b i_b then 1 else -1
  have hε_ne : ε ≠ 0 := by dsimp only [ε]; split_ifs <;> decide
  have hε_sq : ε * ε = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hεB : ε * (B : ℤ) = b i_b := by
    dsimp only [ε, B]
    by_cases hpos : 0 < b i_b
    · rw [if_pos hpos, one_mul, Int.natAbs_of_nonneg hpos.le]
    · rw [if_neg hpos]
      have hneg : b i_b ≤ 0 := not_lt.mp hpos
      have h1 : ((b i_b).natAbs : ℤ) = -b i_b := Int.ofNat_natAbs_of_nonpos hneg
      linarith
  have hεb : ε * b i_b = (B : ℤ) := by
    calc ε * b i_b = ε * (ε * (B : ℤ)) := by rw [hεB]
      _ = (ε * ε) * (B : ℤ) := by ring
      _ = (B : ℤ) := by rw [hε_sq, one_mul]
  let R : Z ≃ᵐ Z := intIterEquiv R_raw ε
  have hR_mp : MeasurePreserving R S.lam S.lam := measurePreserving_intIterEquiv R_raw S.hR ε
  have hPstar_dist_raw : IsDistalFactor S.lam R_raw Pstar :=
    selPstar_isDistalFactor O' mW hmW_mp DWc (fun j => (hDWc j).2.1) S.A b S.lam S.hR hmW_eq S.hslot
  have hPstar_dist : IsDistalFactor S.lam R Pstar := isDistalOver_intIterEquiv hPstar_dist_raw ε
  have hmp_W : MeasurePreserving (Prod.fst : Z → O'.Space) S.lam mW := ⟨measurable_fst, hmW_eq⟩
  have hmp_slot : ∀ i : Fin K, MeasurePreserving (fun z : Z => z.2 i) S.lam S.A.m := fun i =>
    ⟨(measurable_pi_apply i).comp measurable_snd, S.hslot i⟩
  -- Step 2: Construct the new heterogeneous `AuxSystem` `A_Z` (eq. (3.11)).
  let Idx : Type := Fin S.A.p ⊕ (Σ j : {j : Fin K // j ∈ J.erase i_b}, S.A.roleIdx (e j.1)) ⊕ Fin O'.r
  let pZ : ℕ := Fintype.card Idx
  let eIdx : Fin pZ ≃ Idx := (Fintype.equivFin Idx).symm
  let μW : ∀ rw : Fin O'.r, Measure (O'.K rw) := fun rw => mW.map (fun w => w rw)
  haveI : ∀ rw : Fin O'.r, IsProbabilityMeasure (μW rw) := fun rw => isProb_map (measurable_pi_apply rw)
  let Xidx : Idx → Type := fun idx => match idx with
    | Sum.inl γ => S.A.X γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.X (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => O'.K rw
  let mXidx : ∀ idx, MeasurableSpace (Xidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.mX γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.mX (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => O'.borel rw
  let stdXidx : ∀ idx, @StandardBorelSpace (Xidx idx) (mXidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.stdX γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.stdX (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => O'.standard rw
  let μidx : ∀ idx, @Measure (Xidx idx) (mXidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.μ γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.μ (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => μW rw
  let probXidx : ∀ idx, @IsProbabilityMeasure (Xidx idx) (mXidx idx) (μidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.probX γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.probX (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => inferInstance
  let Tidx : ∀ idx, @MeasurableEquiv (Xidx idx) (Xidx idx) (mXidx idx) (mXidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.T γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.T (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => O'.coordStep rw 1
  let hTidx_erg : ∀ idx, @Ergodic (Xidx idx) (mXidx idx) (Tidx idx) (μidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.hT_erg γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.hT_erg (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => (hDWc rw).1
  let Didx : ∀ idx, @SubSigma (Xidx idx) (mXidx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.D γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.D (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => DWc rw
  let hDidx_max : ∀ idx, @IsMaximalDistalFactor (Xidx idx) (mXidx idx) (stdXidx idx)
      (μidx idx) (probXidx idx) (Tidx idx) (Didx idx) := fun idx => match idx with
    | Sum.inl γ => S.A.hD_max γ.succ
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.hD_max (S.A.roleγ (e j.1) s)
    | Sum.inr (Sum.inr rw) => ⟨(hDWc rw).2.1, (hDWc rw).2.2⟩
  let qidx : Idx → ℤ := fun idx => match idx with
    | Sum.inl γ => S.A.q γ.succ * (b i_b * ε)
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.q (S.A.roleγ (e j.1) s) * (b j.1 * ε)
    | Sum.inr (Sum.inr _) => ε
  have hqidx : ∀ idx, qidx idx ≠ 0 := fun idx => match idx with
    | Sum.inl γ => mul_ne_zero (S.A.hq γ.succ) (mul_ne_zero (hb0 i_b) hε_ne)
    | Sum.inr (Sum.inl ⟨j, s⟩) => mul_ne_zero (S.A.hq (S.A.roleγ (e j.1) s)) (mul_ne_zero (hb0 j.1) hε_ne)
    | Sum.inr (Sum.inr _) => hε_ne
  let xidx : ∀ idx, Z → Xidx idx := fun idx z => match idx with
    | Sum.inl γ => S.A.x γ.succ (z.2 i_b)
    | Sum.inr (Sum.inl ⟨j, s⟩) => S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)
    | Sum.inr (Sum.inr rw) => z.1 rw
  let hxidx_mp : ∀ idx, @MeasurePreserving Z (Xidx idx) _ (mXidx idx) (xidx idx) S.lam (μidx idx) :=
    fun idx => match idx with
      | Sum.inl γ => (S.A.hx_mp γ.succ).comp (hmp_slot i_b)
      | Sum.inr (Sum.inl ⟨j, s⟩) => (S.A.hx_mp (S.A.roleγ (e j.1) s)).comp (hmp_slot j.1)
      | Sum.inr (Sum.inr rw) => MeasurePreserving.comp ⟨measurable_pi_apply rw, rfl⟩ hmp_W
  have hxidx_eq : ∀ idx (z : Z), xidx idx (R z) = intIter (Tidx idx) (qidx idx) (xidx idx z) := by
    intro idx z
    have hRz : R z = (intIter O'.homeo.toMeasurableEquiv ε z.1, fun i => intIter S.A.S (b i * ε) (z.2 i)) :=
      intIter_selectedShift O' S.A.Y S.A.S b ε z
    match idx with
    | Sum.inl γ =>
      dsimp only [xidx, Tidx, qidx]; rw [hRz]; exact aux_x_intIter S.A γ.succ (b i_b * ε) (z.2 i_b)
    | Sum.inr (Sum.inl ⟨j, s⟩) =>
      dsimp only [xidx, Tidx, qidx]; rw [hRz]
      exact aux_x_intIter S.A (S.A.roleγ (e j.1) s) (b j.1 * ε) (z.2 j.1)
    | Sum.inr (Sum.inr rw) =>
      dsimp only [xidx, Tidx, qidx]; rw [hRz]
      change (intIter O'.homeo.toMeasurableEquiv ε z.1) rw = intIter (O'.coordStep rw 1) ε (z.1 rw)
      have h1 : (intIter O'.homeo.toMeasurableEquiv ε z.1) rw = ((O'.U rw).toEquiv ^ ε) (z.1 rw) :=
        homeo_zpow_apply O' ε z.1 rw
      have h2 : intIter (O'.coordStep rw 1) ε (z.1 rw) = ((O'.U rw).toEquiv ^ ε) (z.1 rw) := by
        change (((O'.U rw).toEquiv ^ (1 : ℤ)) ^ ε) (z.1 rw) = _
        rw [← zpow_mul, one_mul]
      rw [h1, h2]
  have hDidx_le : ∀ idx, (@SubSigma.comap Z (Xidx idx) _ (mXidx idx) (xidx idx)
      (hxidx_mp idx).measurable (Didx idx)).ms ≤ Pstar.ms := fun idx => match idx with
    | Sum.inl γ => by
        change MeasurableSpace.comap (fun z : Z => S.A.x γ.succ (z.2 i_b)) (S.A.D γ.succ).ms ≤ Pstar.ms
        rw [show (fun z : Z => S.A.x γ.succ (z.2 i_b)) = S.A.x γ.succ ∘ (fun z : Z => z.2 i_b) from rfl,
          ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (S.A.hD_le_P γ.succ)).trans
          ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
            ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right)
    | Sum.inr (Sum.inl ⟨j, s⟩) => by
        change MeasurableSpace.comap (fun z : Z => S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1))
          (S.A.D (S.A.roleγ (e j.1) s)).ms ≤ Pstar.ms
        rw [show (fun z : Z => S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) =
          S.A.x (S.A.roleγ (e j.1) s) ∘ (fun z : Z => z.2 j.1) from rfl, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (S.A.hD_le_P (S.A.roleγ (e j.1) s))).trans
          ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
            ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) j.1).trans le_sup_right)
    | Sum.inr (Sum.inr rw) => by
        change MeasurableSpace.comap (fun z : Z => z.1 rw) (DWc rw).ms ≤ Pstar.ms
        rw [show (fun z : Z => z.1 rw) = (fun w : O'.Space => w rw) ∘ Prod.fst from rfl,
          ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono
          (le_iSup (fun r' : Fin O'.r => (SubSigma.comap (fun w : O'.Space => w r')
            (measurable_pi_apply r') (DWc r')).ms) rw)).trans le_sup_left
  -- Assemble `Fin (pZ + 1)` fields via pattern matching so `0` and `α.succ` reduce definitionally.
  let XZ : Fin (pZ + 1) → Type := fun i => match i with
    | ⟨0, _⟩ => S.A.X 0
    | ⟨n + 1, h⟩ => Xidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let mXZ : ∀ i, MeasurableSpace (XZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.mX 0
    | ⟨n + 1, h⟩ => mXidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let stdXZ : ∀ i, @StandardBorelSpace (XZ i) (mXZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.stdX 0
    | ⟨n + 1, h⟩ => stdXidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let μZ : ∀ i, @Measure (XZ i) (mXZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.μ 0
    | ⟨n + 1, h⟩ => μidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let probXZ : ∀ i, @IsProbabilityMeasure (XZ i) (mXZ i) (μZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.probX 0
    | ⟨n + 1, h⟩ => probXidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let TZ : ∀ i, @MeasurableEquiv (XZ i) (XZ i) (mXZ i) (mXZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.T 0
    | ⟨n + 1, h⟩ => Tidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let hTZ_erg : ∀ i, @Ergodic (XZ i) (mXZ i) (TZ i) (μZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.hT_erg 0
    | ⟨n + 1, h⟩ => hTidx_erg (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let DZ : ∀ i, @SubSigma (XZ i) (mXZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.D 0
    | ⟨n + 1, h⟩ => Didx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let hDZ_max : ∀ i, @IsMaximalDistalFactor (XZ i) (mXZ i) (stdXZ i)
      (μZ i) (probXZ i) (TZ i) (DZ i) := fun i => match i with
    | ⟨0, _⟩ => S.A.hD_max 0
    | ⟨n + 1, h⟩ => hDidx_max (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let qZ : Fin (pZ + 1) → ℤ := fun i => match i with
    | ⟨0, _⟩ => S.A.q 0 * (b i_b * ε)
    | ⟨n + 1, h⟩ => qidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  have hqZ : ∀ i, qZ i ≠ 0 := fun i => match i with
    | ⟨0, _⟩ => mul_ne_zero (S.A.hq 0) (mul_ne_zero (hb0 i_b) hε_ne)
    | ⟨n + 1, h⟩ => hqidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  let xZ : ∀ i, Z → XZ i := fun i z => match i with
    | ⟨0, _⟩ => S.A.x 0 (z.2 i_b)
    | ⟨n + 1, h⟩ => xidx (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩) z
  let hxZ_mp : ∀ i, @MeasurePreserving Z (XZ i) _ (mXZ i) (xZ i) S.lam (μZ i) := fun i => match i with
    | ⟨0, _⟩ => (S.A.hx_mp 0).comp (hmp_slot i_b)
    | ⟨n + 1, h⟩ => hxidx_mp (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  have hxZ_eq : ∀ i z, xZ i (R z) = intIter (TZ i) (qZ i) (xZ i z) := fun i z => match i with
    | ⟨0, _⟩ => by
        dsimp only [xZ, TZ, qZ, R]
        change S.A.x 0 ((intIter R_raw ε z).2 i_b) = _
        rw [intIter_selectedShift O' S.A.Y S.A.S b ε z]
        exact aux_x_intIter S.A 0 (b i_b * ε) (z.2 i_b)
    | ⟨n + 1, h⟩ => hxidx_eq (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩) z
  have hDZ_le : ∀ i, (@SubSigma.comap Z (XZ i) _ (mXZ i) (xZ i)
      (hxZ_mp i).measurable (DZ i)).ms ≤ Pstar.ms := fun i => match i with
    | ⟨0, _⟩ => by
        change MeasurableSpace.comap (fun z : Z => S.A.x 0 (z.2 i_b)) (S.A.D 0).ms ≤ Pstar.ms
        rw [show (fun z : Z => S.A.x 0 (z.2 i_b)) = S.A.x 0 ∘ (fun z : Z => z.2 i_b) from rfl,
          ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (S.A.hD_le_P 0)).trans
          ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
            ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right)
    | ⟨n + 1, h⟩ => hDidx_le (eIdx ⟨n, Nat.lt_of_succ_lt_succ h⟩)
  -- Law 1 of `A_Z` (`hlaw0`): via Lemma 3.5(1) + `S.A.hlaw0`.
  have hZ_law0 : ∀ f : S.A.X 0 → ℝ, Measurable f → (∀ u, |f u| ≤ 1) →
      S.lam[fun z : Z => f (S.A.x 0 (z.2 i_b)) | Pstar.ms] =ᵐ[S.lam]
        fun z => ((S.A.μ 0)[f | (S.A.D 0).ms]) (S.A.x 0 (z.2 i_b)) := by
    intro f hf hf1
    have hH_m : Measurable[(S.A.roleSigma false).ms] (fun y => f (S.A.x 0 y)) :=
      (hf.comp (comap_measurable (S.A.x 0))).mono le_sup_right le_rfl
    have h1 := lem_3_5_part1 hPub O' mW hmW_mp DWc hDWc hDW_cond S.A b hb0 S.lam S.hR
      hmW_eq S.hslot S.hWslot i_b false (fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by simp)
      (fun y => f (S.A.x 0 y)) hH_m 1 (fun y => hf1 _)
    have h2 := (hmp_slot i_b).quasiMeasurePreserving.ae_eq_comp (S.A.hlaw0 f hf hf1)
    filter_upwards [h1, h2] with z hz1 hz2
    have h1W : (mW[fun _ => (1 : ℝ) | DW.ms]) z.1 = 1 := by rw [condExp_const DW.le (1 : ℝ)]
    have hz1' : S.lam[fun p : Z => (1 : ℝ) * f (S.A.x 0 (p.2 i_b)) | Pstar.ms] z =
        (mW[fun _ => (1 : ℝ) | DW.ms]) z.1 * (S.A.m[fun y => f (S.A.x 0 y) | S.A.P.ms]) (z.2 i_b) := hz1
    simp only [one_mul, h1W] at hz1'
    exact hz1'.trans hz2
  -- Law 2 of `A_Z` (`hlaw1`): via `ext_indep_of_extremal` on `(J, update e i_b true)` + `orbit_condExp_prod_real` + `aux_hlaw_role`.
  have hZ_law1 : ∀ f : Fin pZ → (α : Fin pZ) → XZ α.succ → ℝ,
      (∀ α, @Measurable (XZ α.succ) ℝ (mXZ α.succ) _ (f α α) ∧ ∀ u, |f α α u| ≤ 1) →
      S.lam[fun z : Z => ∏ α : Fin pZ, f α α (xZ α.succ z) | Pstar.ms] =ᵐ[S.lam]
        fun z => ∏ α : Fin pZ, (letI := mXZ α.succ; (μZ α.succ)[f α α | (DZ α.succ).ms]) (xZ α.succ z) := by
    intro f hf
    -- Extract typed functions for each of the 3 index blocks without dependent casts.
    have h_inl : ∀ γ : Fin S.A.p, ∃ g : S.A.X γ.succ → ℝ,
        Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
        (∀ z : Z, g (S.A.x γ.succ (z.2 i_b)) = f (eIdx.symm (Sum.inl γ)) (eIdx.symm (Sum.inl γ))
          (xZ (eIdx.symm (Sum.inl γ)).succ z)) ∧
        (∀ z : Z, ((S.A.μ γ.succ)[g | (S.A.D γ.succ).ms]) (S.A.x γ.succ (z.2 i_b)) =
          (letI := mXZ (eIdx.symm (Sum.inl γ)).succ
           (μZ (eIdx.symm (Sum.inl γ)).succ)[f (eIdx.symm (Sum.inl γ)) (eIdx.symm (Sum.inl γ)) |
            (DZ (eIdx.symm (Sum.inl γ)).succ).ms]) (xZ (eIdx.symm (Sum.inl γ)).succ z)) := fun γ => by
      refine (fun (idx : Idx) (hidx : idx = Sum.inl γ) (g0 : Xidx idx → ℝ)
          (hg0 : @Measurable (Xidx idx) ℝ (mXidx idx) _ g0 ∧ ∀ u, |g0 u| ≤ 1) =>
            (?_ : ∃ g : S.A.X γ.succ → ℝ, Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
              (∀ z : Z, g (S.A.x γ.succ (z.2 i_b)) = g0 (xidx idx z)) ∧
              (∀ z : Z, ((S.A.μ γ.succ)[g | (S.A.D γ.succ).ms]) (S.A.x γ.succ (z.2 i_b)) =
                (letI := mXidx idx; (μidx idx)[g0 | (Didx idx).ms]) (xidx idx z))))
        (eIdx (eIdx.symm (Sum.inl γ))) (eIdx.apply_symm_apply _)
        (f (eIdx.symm (Sum.inl γ)) (eIdx.symm (Sum.inl γ))) (hf (eIdx.symm (Sum.inl γ)))
      subst hidx; exact ⟨g0, hg0.1, hg0.2, fun _ => rfl, fun _ => rfl⟩
    choose g_inl hg_inl_m hg_inl_1 hg_inl_val hg_inl_ce using h_inl
    have h_mid : ∀ (j : {j : Fin K // j ∈ J.erase i_b}) (s : S.A.roleIdx (e j.1)),
        ∃ g : S.A.X (S.A.roleγ (e j.1) s) → ℝ,
          Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
          (∀ z : Z, g (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) =
            f (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))) (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩)))
              (xZ (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))).succ z)) ∧
          (∀ z : Z, ((S.A.μ (S.A.roleγ (e j.1) s))[g | (S.A.D (S.A.roleγ (e j.1) s)).ms])
              (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) =
            (letI := mXZ (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))).succ
             (μZ (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))).succ)[f (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))) (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))) |
               (DZ (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))).succ).ms])
              (xZ (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))).succ z)) := fun j s => by
      refine (fun (idx : Idx) (hidx : idx = Sum.inr (Sum.inl ⟨j, s⟩)) (g0 : Xidx idx → ℝ)
          (hg0 : @Measurable (Xidx idx) ℝ (mXidx idx) _ g0 ∧ ∀ u, |g0 u| ≤ 1) =>
            (?_ : ∃ g : S.A.X (S.A.roleγ (e j.1) s) → ℝ, Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
              (∀ z : Z, g (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) = g0 (xidx idx z)) ∧
              (∀ z : Z, ((S.A.μ (S.A.roleγ (e j.1) s))[g | (S.A.D (S.A.roleγ (e j.1) s)).ms])
                  (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) =
                (letI := mXidx idx; (μidx idx)[g0 | (Didx idx).ms]) (xidx idx z))))
        (eIdx (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩)))) (eIdx.apply_symm_apply _)
        (f (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))) (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))))
        (hf (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩))))
      subst hidx; exact ⟨g0, hg0.1, hg0.2, fun _ => rfl, fun _ => rfl⟩
    choose g_mid hg_mid_m hg_mid_1 hg_mid_val hg_mid_ce using h_mid
    have h_W : ∀ rw : Fin O'.r, ∃ g : O'.K rw → ℝ,
        Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
        (∀ z : Z, g (z.1 rw) = f (eIdx.symm (Sum.inr (Sum.inr rw))) (eIdx.symm (Sum.inr (Sum.inr rw)))
          (xZ (eIdx.symm (Sum.inr (Sum.inr rw))).succ z)) ∧
        (∀ z : Z, ((μW rw)[g | (DWc rw).ms]) (z.1 rw) =
          (letI := mXZ (eIdx.symm (Sum.inr (Sum.inr rw))).succ
           (μZ (eIdx.symm (Sum.inr (Sum.inr rw))).succ)[f (eIdx.symm (Sum.inr (Sum.inr rw))) (eIdx.symm (Sum.inr (Sum.inr rw))) |
             (DZ (eIdx.symm (Sum.inr (Sum.inr rw))).succ).ms])
            (xZ (eIdx.symm (Sum.inr (Sum.inr rw))).succ z)) := fun rw => by
      refine (fun (idx : Idx) (hidx : idx = Sum.inr (Sum.inr rw)) (g0 : Xidx idx → ℝ)
          (hg0 : @Measurable (Xidx idx) ℝ (mXidx idx) _ g0 ∧ ∀ u, |g0 u| ≤ 1) =>
            (?_ : ∃ g : O'.K rw → ℝ, Measurable g ∧ (∀ u, |g u| ≤ 1) ∧
              (∀ z : Z, g (z.1 rw) = g0 (xidx idx z)) ∧
              (∀ z : Z, ((μW rw)[g | (DWc rw).ms]) (z.1 rw) =
                (letI := mXidx idx; (μidx idx)[g0 | (Didx idx).ms]) (xidx idx z))))
        (eIdx (eIdx.symm (Sum.inr (Sum.inr rw)))) (eIdx.apply_symm_apply _)
        (f (eIdx.symm (Sum.inr (Sum.inr rw))) (eIdx.symm (Sum.inr (Sum.inr rw))))
        (hf (eIdx.symm (Sum.inr (Sum.inr rw))))
      subst hidx; exact ⟨g0, hg0.1, hg0.2, fun _ => rfl, fun _ => rfl⟩
    choose g_W hg_W_m hg_W_1 hg_W_val hg_W_ce using h_W
    let FW : O'.Space → ℝ := fun w => ∏ rw : Fin O'.r, g_W rw (w rw)
    let e' : Fin K → Bool := Function.update e i_b true
    let Hslot : Fin K → S.A.Y → ℝ := fun j y =>
      if hjb : j = i_b then ∏ γ : Fin S.A.p, g_inl γ (S.A.x γ.succ y)
      else if hj : j ∈ J.erase i_b then ∏ s : S.A.roleIdx (e j), g_mid ⟨j, hj⟩ s (S.A.x (S.A.roleγ (e j) s) y)
      else 1
    have hFW_m : Measurable FW :=
      Finset.measurable_fun_prod _ fun rw _ => (hg_W_m rw).comp (measurable_pi_apply rw)
    have hFW_1 : ∀ w, |FW w| ≤ 1 := fun w => by
      simpa [FW] using (abs_prod_le_pow Finset.univ (fun rw => g_W rw (w rw)) 1 le_rfl (fun rw => hg_W_1 rw _))
    have hHslot : ∀ j ∈ J, Measurable[(S.A.roleSigma (e' j)).ms] (Hslot j) ∧ ∀ y, |Hslot j y| ≤ 1 := by
      intro j hj
      by_cases hjb : j = i_b
      · rw [hjb]
        have he'b : e' i_b = true := Function.update_self i_b true e
        rw [he'b]
        simp only [Hslot, ↓reduceDIte]
        refine ⟨Finset.measurable_fun_prod _ fun γ _ =>
          ((hg_inl_m γ).comp (comap_measurable (S.A.x γ.succ))).mono
            ((le_iSup (fun γ' : Fin S.A.p => (SubSigma.comap (S.A.x γ'.succ)
              (S.A.hx_mp γ'.succ).measurable (SubSigma.top _)).ms) γ).trans le_sup_right) le_rfl,
          fun y => by simpa using (abs_prod_le_pow Finset.univ (fun γ => g_inl γ (S.A.x γ.succ y)) 1
            le_rfl (fun γ => hg_inl_1 γ _))⟩
      · have hj' : j ∈ J.erase i_b := Finset.mem_erase.mpr ⟨hjb, hj⟩
        have he'j : e' j = e j := Function.update_of_ne hjb true e
        rw [he'j]
        simp only [Hslot, hjb, hj', ↓reduceDIte]
        refine ⟨?_, fun y => by simpa using (abs_prod_le_pow Finset.univ
          (fun s => g_mid ⟨j, hj'⟩ s (S.A.x (S.A.roleγ (e j) s) y)) 1 le_rfl (fun s => hg_mid_1 ⟨j, hj'⟩ s _))⟩
        rw [aux_roleSigma_eq_iSup]
        exact Finset.measurable_fun_prod _ fun s _ =>
          ((hg_mid_m ⟨j, hj'⟩ s).comp (comap_measurable (S.A.x (S.A.roleγ (e j) s)))).mono
            ((le_iSup (fun s' : S.A.roleIdx (e j) => (SubSigma.comap (S.A.x (S.A.roleγ (e j) s'))
              (S.A.hx_mp _).measurable (SubSigma.top _)).ms) s).trans le_sup_right) le_rfl
    have he'_card : (J.filter fun j => e' j = true).card = r + 1 := by
      have hset : J.filter (fun j => e' j = true) = insert i_b (J.filter fun j => e j = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hjb : j = i_b
        · subst hjb; simp [e', hi_b_J]
        · simp [e', hjb]
      have hni : i_b ∉ J.filter (fun j => e j = true) := by simp [he_ib]
      rw [hset, Finset.card_insert_of_notMem hni, hJr]
    have hext := ext_indep_of_extremal hPub O_base hO hK b hb0 k r hmin_k hmax_r S mW hmW_mp hmW_eq
      DWc hDWc hDW_cond J e' (Or.inr ⟨hJk, by omega⟩) FW hFW_m hFW_1 Hslot hHslot
    have hprod_split : ∀ (z : Z), (∏ α : Fin pZ, f α α (xZ α.succ z)) =
        FW z.1 * ∏ j ∈ J, Hslot j (z.2 j) := fun z => by
      let F_val : Fin pZ → ℝ := fun α => f α α (xZ α.succ z)
      have h1 : (∏ α : Fin pZ, F_val α) = ∏ α : Fin pZ, F_val (eIdx.symm (eIdx α)) :=
        Finset.prod_congr rfl fun α _ => by rw [Equiv.symm_apply_apply]
      change (∏ α : Fin pZ, F_val α) = _
      rw [h1, Equiv.prod_comp eIdx (fun idx : Idx => F_val (eIdx.symm idx)),
        Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
      have hA : (∏ γ : Fin S.A.p, F_val (eIdx.symm (Sum.inl γ))) = Hslot i_b (z.2 i_b) := by
        simp only [Hslot, ↓reduceDIte]
        exact Finset.prod_congr rfl fun γ _ => (hg_inl_val γ z).symm
      have hB : (∏ j : {j : Fin K // j ∈ J.erase i_b}, ∏ s : S.A.roleIdx (e j.1),
          F_val (eIdx.symm (Sum.inr (Sum.inl ⟨j, s⟩)))) = ∏ j ∈ J.erase i_b, Hslot j (z.2 j) := by
        rw [← Finset.prod_coe_sort (J.erase i_b) (fun j => Hslot j (z.2 j))]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : j.1 ≠ i_b := (Finset.mem_erase.mp j.2).1
        dsimp only [Hslot]; rw [dif_neg hne, dif_pos j.2]
        exact Finset.prod_congr rfl fun s _ => (hg_mid_val j s z).symm
      have hC : (∏ rw : Fin O'.r, F_val (eIdx.symm (Sum.inr (Sum.inr rw)))) = FW z.1 :=
        Finset.prod_congr rfl fun rw _ => (hg_W_val rw z).symm
      rw [hA, hB, hC, ← Finset.mul_prod_erase J (fun j => Hslot j (z.2 j)) hi_b_J]; ring
    have hce_FW := hmp_W.quasiMeasurePreserving.ae_eq_comp
      (orbit_condExp_prod_real O' mW DWc hDW_cond g_W (fun rw => ⟨hg_W_m rw, hg_W_1 rw⟩))
    have hce_ib : (fun z : Z => (S.A.m[Hslot i_b | S.A.P.ms]) (z.2 i_b)) =ᵐ[S.lam]
        fun z => ∏ γ : Fin S.A.p, ((S.A.μ γ.succ)[g_inl γ | (S.A.D γ.succ).ms]) (S.A.x γ.succ (z.2 i_b)) := by
      have hH_eq : Hslot i_b = fun y => ∏ γ : Fin S.A.p, g_inl γ (S.A.x γ.succ y) :=
        funext fun y => by simp [Hslot]
      rw [hH_eq]
      exact (hmp_slot i_b).quasiMeasurePreserving.ae_eq_comp
        (S.A.hlaw1 (fun _ γ => g_inl γ) (fun γ => ⟨hg_inl_m γ, hg_inl_1 γ⟩))
    have hce_mid : ∀ᵐ z ∂S.lam, ∀ j : {j : Fin K // j ∈ J.erase i_b},
        (S.A.m[Hslot j.1 | S.A.P.ms]) (z.2 j.1) =
          ∏ s : S.A.roleIdx (e j.1), ((S.A.μ (S.A.roleγ (e j.1) s))[g_mid j s | (S.A.D (S.A.roleγ (e j.1) s)).ms])
            (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) := by
      refine ae_all_iff.mpr fun j => ?_
      have hne : j.1 ≠ i_b := (Finset.mem_erase.mp j.2).1
      have hH_eq : Hslot j.1 = fun y => ∏ s : S.A.roleIdx (e j.1), g_mid j s (S.A.x (S.A.roleγ (e j.1) s) y) :=
        funext fun y => by dsimp only [Hslot]; rw [dif_neg hne, dif_pos j.2]
      rw [hH_eq]
      exact (hmp_slot j.1).quasiMeasurePreserving.ae_eq_comp
        (aux_hlaw_role S.A (e j.1) (g_mid j) (fun s => ⟨hg_mid_m j s, hg_mid_1 j s⟩))
    have hL_eq : (fun z : Z => ∏ α : Fin pZ, f α α (xZ α.succ z)) =
        fun z => FW z.1 * ∏ j ∈ J, Hslot j (z.2 j) := funext hprod_split
    rw [hL_eq]
    filter_upwards [hext, hce_FW, hce_ib, hce_mid] with z hz hWz hibz hmidz
    rw [hz, ← Finset.mul_prod_erase J (fun j => (S.A.m[Hslot j | S.A.P.ms]) (z.2 j)) hi_b_J]
    have hWz' : (mW[FW | DW.ms]) z.1 = ∏ rw : Fin O'.r, ((μW rw)[g_W rw | (DWc rw).ms]) (z.1 rw) := hWz
    have hibz' : (S.A.m[Hslot i_b | S.A.P.ms]) (z.2 i_b) =
        ∏ γ : Fin S.A.p, ((S.A.μ γ.succ)[g_inl γ | (S.A.D γ.succ).ms]) (S.A.x γ.succ (z.2 i_b)) := hibz
    rw [hWz', hibz']
    have hmid_prod : (∏ j ∈ J.erase i_b, (S.A.m[Hslot j | S.A.P.ms]) (z.2 j)) =
        ∏ j : {j : Fin K // j ∈ J.erase i_b}, ∏ s : S.A.roleIdx (e j.1),
          ((S.A.μ (S.A.roleγ (e j.1) s))[g_mid j s | (S.A.D (S.A.roleγ (e j.1) s)).ms])
            (S.A.x (S.A.roleγ (e j.1) s) (z.2 j.1)) := by
      rw [← Finset.prod_coe_sort (J.erase i_b) (fun j => (S.A.m[Hslot j | S.A.P.ms]) (z.2 j))]
      exact Finset.prod_congr rfl fun j _ => hmidz j
    rw [hmid_prod]
    symm
    let F_ce : Fin pZ → ℝ := fun α => (letI := mXZ α.succ; (μZ α.succ)[f α α | (DZ α.succ).ms]) (xZ α.succ z)
    change (∏ α : Fin pZ, F_ce α) = _
    have hR1 : (∏ α : Fin pZ, F_ce α) = ∏ α : Fin pZ, F_ce (eIdx.symm (eIdx α)) :=
      Finset.prod_congr rfl fun α _ => by rw [Equiv.symm_apply_apply]
    rw [hR1, Equiv.prod_comp eIdx (fun idx : Idx => F_ce (eIdx.symm idx)),
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
    rw [Finset.prod_congr rfl fun γ _ => (hg_inl_ce γ z).symm,
      Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun s _ => (hg_mid_ce j s z).symm,
      Finset.prod_congr rfl fun rw _ => (hg_W_ce rw z).symm]
    ring
  -- Law 3 of `A_Z` (`hlaw0γ`): split by `eIdx α` into 3 cases (at `i_b`, off `i_b`, on `O'.Space`).
  have hZ_law0γ : ∀ (α : Fin pZ) (f₀ : S.A.X 0 → ℝ) (fγ : XZ α.succ → ℝ),
      Measurable f₀ → (∀ u, |f₀ u| ≤ 1) →
      @Measurable (XZ α.succ) ℝ (mXZ α.succ) _ fγ → (∀ u, |fγ u| ≤ 1) →
      S.lam[fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * fγ (xZ α.succ z) | Pstar.ms] =ᵐ[S.lam]
        fun z => ((S.A.μ 0)[f₀ | (S.A.D 0).ms]) (S.A.x 0 (z.2 i_b)) *
          (letI := mXZ α.succ; (μZ α.succ)[fγ | (DZ α.succ).ms]) (xZ α.succ z) := by
    intro α f₀ fγ hf₀ hf₀1 hfγ hfγ1
    refine (fun (idx : Idx) (g : Xidx idx → ℝ) (hg : @Measurable (Xidx idx) ℝ (mXidx idx) _ g)
        (hg1 : ∀ u, |g u| ≤ 1) => (?_ :
          S.lam[fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * g (xidx idx z) | Pstar.ms] =ᵐ[S.lam]
            fun z => ((S.A.μ 0)[f₀ | (S.A.D 0).ms]) (S.A.x 0 (z.2 i_b)) *
              (letI := mXidx idx; (μidx idx)[g | (Didx idx).ms]) (xidx idx z)))
      (eIdx α) fγ hfγ hfγ1
    match idx with
    | Sum.inl γ =>
      -- At `i_b`: RWM of `(x_0, x_{γ.succ})` over `P_{i_b}` enlarged to `Pstar` via `ghwxz26_rwm_disjoint`.
      let D_ib : SubSigma Z := SubSigma.comap (fun z : Z => z.2 i_b) (hmp_slot i_b).measurable S.A.P
      have hDib_inv : IsInvFactor R_raw D_ib :=
        isInvFactor_comap (fun z : Z => z.2 i_b) (hmp_slot i_b).measurable (fun _ => rfl)
          (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor S.A.hP_distal) (b i_b))
      have hDib_le : D_ib.ms ≤ Pstar.ms :=
        (le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
          ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right
      let idxB : Bool → Fin (S.A.p + 1) := fun c => if c then γ.succ else 0
      let X2 : Bool → Type := fun c => S.A.X (idxB c)
      let μ2 : ∀ c, Measure (X2 c) := fun c => S.A.μ (idxB c)
      let T2 : ∀ c, X2 c ≃ᵐ X2 c := fun c => intIterEquiv (S.A.T (idxB c)) (S.A.q (idxB c) * b i_b)
      let D2 : ∀ c, SubSigma (X2 c) := fun c => S.A.D (idxB c)
      let π2 : ∀ c, Z → X2 c := fun c z => S.A.x (idxB c) (z.2 i_b)
      have hπ2_mp : ∀ c, MeasurePreserving (π2 c) S.lam (μ2 c) := fun c =>
        (S.A.hx_mp (idxB c)).comp (hmp_slot i_b)
      have hπ2_eq : ∀ c z, π2 c (R_raw z) = T2 c (π2 c z) := fun c z => by
        dsimp only [π2, T2]
        exact aux_x_intIter S.A (idxB c) (b i_b) (z.2 i_b)
      have hT2_mp : ∀ c, MeasurePreserving (T2 c) (μ2 c) (μ2 c) := fun c =>
        measurePreserving_intIterEquiv _ (S.A.hT_erg (idxB c)).toMeasurePreserving _
      have hT2_rwm : ∀ c, IsRelativelyWeaklyMixing (μ2 c) (T2 c) (D2 c) := fun c =>
        (hPub.ghwxz26_rwm_power (X2 c) (μ2 c) (S.A.T (idxB c)) (S.A.hT_erg (idxB c)).toMeasurePreserving
          (D2 c) (isInvFactor_of_isDistalFactor (S.A.hD_max (idxB c)).1)).1
          (S.A.hD_max (idxB c)).2 (S.A.q (idxB c) * b i_b) (mul_ne_zero (S.A.hq (idxB c)) (hb0 i_b))
      have hD2_le : ∀ c, (SubSigma.comap (π2 c) (hπ2_mp c).measurable (D2 c)).ms ≤ D_ib.ms := fun c => by
        change MeasurableSpace.comap (S.A.x (idxB c) ∘ fun z : Z => z.2 i_b) (S.A.D (idxB c)).ms ≤ D_ib.ms
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (S.A.hD_le_P (idxB c))
      have hprod_real : ∀ (φ : ∀ c : Bool, X2 c → ℝ),
          (∀ c, Measurable (φ c) ∧ ∀ u, |φ c u| ≤ 1) →
          S.lam[fun z : Z => ∏ c : Bool, φ c (π2 c z) | D_ib.ms] =ᵐ[S.lam]
            fun z => ∏ c : Bool, ((μ2 c)[φ c | (D2 c).ms]) (π2 c z) := by
        intro φ hφ
        have hL : (fun z : Z => ∏ c : Bool, φ c (π2 c z)) =
            fun z => (fun y => φ false (S.A.x 0 y) * φ true (S.A.x γ.succ y)) (z.2 i_b) :=
          funext fun z => by simp [Fintype.prod_bool, π2, idxB, mul_comm]
        have hi : Integrable (fun y => φ false (S.A.x 0 y) * φ true (S.A.x γ.succ y)) S.A.m :=
          wdr_integrable_of_abs_le S.A.m _ (((hφ false).1.comp (S.A.hx_mp 0).measurable).mul
            ((hφ true).1.comp (S.A.hx_mp γ.succ).measurable)) 1 fun y => by
              rw [abs_mul]; exact (mul_le_mul ((hφ false).2 _) ((hφ true).2 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
        rw [hL]
        filter_upwards [condExp_comap_mp (hmp_slot i_b) S.A.P _ hi,
          (hmp_slot i_b).quasiMeasurePreserving.ae_eq_comp
            (S.A.hlaw0γ γ (φ false) (φ true) (hφ false).1 (hφ false).2 (hφ true).1 (hφ true).2)] with z hz1 hz2
        have hz2' : S.A.m[fun y => φ false (S.A.x 0 y) * φ true (S.A.x γ.succ y) | S.A.P.ms] (z.2 i_b) =
            ((S.A.μ 0)[φ false | (S.A.D 0).ms]) (S.A.x 0 (z.2 i_b)) *
              ((S.A.μ γ.succ)[φ true | (S.A.D γ.succ).ms]) (S.A.x γ.succ (z.2 i_b)) := hz2
        rw [hz1, hz2']; simp [π2, idxB, μ2, D2, mul_comm]
      have hprod_c := condExp_prod_complex_of_real S.lam D_ib X2 μ2 D2 π2 hπ2_mp hprod_real
      let F_ib : SubSigma Z := D_ib.sup (SubSigma.iSup fun c : Bool =>
        SubSigma.comap (π2 c) (hπ2_mp c).measurable (SubSigma.top (X2 c)))
      have hFib_inv : IsInvFactor R_raw F_ib :=
        wdr_isInvFactor_sup R_raw hDib_inv (wdr_isInvFactor_iSup R_raw fun c =>
          isInvFactor_comap (π2 c) (hπ2_mp c).measurable (hπ2_eq c) (wdr_isInvFactor_top (T2 c)))
      have hrwm := rwm_of_cond_prod hPub S.lam R_raw S.hR D_ib hDib_inv X2 μ2 T2 hT2_mp D2 hT2_rwm
        π2 hπ2_mp hπ2_eq hD2_le hprod_c
      have hdist_over : IsDistalOver S.lam R_raw D_ib Pstar :=
        isDistalOver_of_le_distal S.hR hDib_inv hDib_le hPstar_dist_raw
      let Hc : Z → ℂ := fun z => ((f₀ (S.A.x 0 (z.2 i_b)) * g (S.A.x γ.succ (z.2 i_b)) : ℝ) : ℂ)
      have hHc_m : Measurable[F_ib.ms] Hc := by
        have hm0 : Measurable[F_ib.ms] (fun z : Z => f₀ (S.A.x 0 (z.2 i_b))) :=
          (hf₀.comp (comap_measurable (π2 false))).mono
            ((le_iSup (fun c : Bool => (SubSigma.comap (π2 c) (hπ2_mp c).measurable (SubSigma.top (X2 c))).ms) false).trans
              le_sup_right) le_rfl
        have hm1 : Measurable[F_ib.ms] (fun z : Z => g (S.A.x γ.succ (z.2 i_b))) :=
          (hg.comp (comap_measurable (π2 true))).mono
            ((le_iSup (fun c : Bool => (SubSigma.comap (π2 c) (hπ2_mp c).measurable (SubSigma.top (X2 c))).ms) true).trans
              le_sup_right) le_rfl
        exact Complex.continuous_ofReal.measurable.comp (hm0.mul hm1)
      have hHc_top : MemLp Hc ⊤ S.lam := memLp_top_of_bound (hHc_m.mono F_ib.le le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun z => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hf₀1 _) (hg1 _) (abs_nonneg _) zero_le_one).trans (by norm_num))
      have hdisj := hPub.ghwxz26_rwm_disjoint Z S.lam R_raw S.hR F_ib D_ib Pstar hFib_inv hDib_inv
        (isInvFactor_of_isDistalFactor hPstar_dist_raw) le_sup_left hDib_le hrwm hdist_over Hc
        hHc_m.stronglyMeasurable.aestronglyMeasurable hHc_top
      have hH_int : Integrable (fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * g (S.A.x γ.succ (z.2 i_b))) S.lam :=
        wdr_integrable_of_abs_le S.lam _ ((hf₀.comp (hπ2_mp false).measurable).mul (hg.comp (hπ2_mp true).measurable)) 1
          fun z => by rw [abs_mul]; exact (mul_le_mul (hf₀1 _) (hg1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hH_real_disj : S.lam[fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * g (S.A.x γ.succ (z.2 i_b)) | Pstar.ms] =ᵐ[S.lam]
          S.lam[fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * g (S.A.x γ.succ (z.2 i_b)) | D_ib.ms] := by
        filter_upwards [hdisj, condExp_ofReal_eq S.lam Pstar _ hH_int,
          condExp_ofReal_eq S.lam D_ib _ hH_int] with z hz h1 h2
        exact Complex.ofReal_injective (by rw [← h1, ← h2]; exact hz)
      let φ2 : ∀ c : Bool, X2 c → ℝ := fun c => match c with | false => f₀ | true => g
      have hbase := hprod_real φ2 (fun c => match c with | false => ⟨hf₀, hf₀1⟩ | true => ⟨hg, hg1⟩)
      filter_upwards [hH_real_disj, hbase] with z hz1 hz2
      have hprod_eq : (fun z : Z => ∏ c : Bool, φ2 c (π2 c z)) =
          fun z => f₀ (S.A.x 0 (z.2 i_b)) * g (S.A.x γ.succ (z.2 i_b)) :=
        funext fun z => by simp [φ2, π2, idxB, mul_comm]
      rw [hprod_eq] at hz2
      rw [hz1, hz2]
      simp only [Fintype.prod_bool, φ2, π2, idxB, μ2, D2, μidx, Didx, xidx, cond_true, cond_false]
      exact mul_comm _ _
    | Sum.inr (Sum.inl ⟨j, s⟩) =>
      -- Off `i_b`: Lemma 3.5(2) + `S.A.hlaw0` + `aux_hlaw_role`.
      have hij : i_b ≠ j.1 := (Finset.mem_erase.mp j.2).1.symm
      have hHi_m : Measurable[(S.A.roleSigma false).ms] (fun y => f₀ (S.A.x 0 y)) :=
        (hf₀.comp (comap_measurable (S.A.x 0))).mono le_sup_right le_rfl
      have hHj_m : Measurable[(S.A.roleSigma (e j.1)).ms] (fun y => g (S.A.x (S.A.roleγ (e j.1) s) y)) := by
        rw [aux_roleSigma_eq_iSup]
        exact (hg.comp (comap_measurable (S.A.x (S.A.roleγ (e j.1) s)))).mono
          ((le_iSup (fun s' : S.A.roleIdx (e j.1) => (SubSigma.comap (S.A.x (S.A.roleγ (e j.1) s'))
            (S.A.hx_mp _).measurable (SubSigma.top _)).ms) s).trans le_sup_right) le_rfl
      have h2 := lem_3_5_part2 hPub O' mW hmW_mp DWc hDWc S.A b hb hb0 S.lam S.hR hmW_eq S.hslot S.htwo
        i_b j.1 hij false (e j.1) (fun y => f₀ (S.A.x 0 y)) hHi_m 1 (fun y => hf₀1 _)
        (fun y => g (S.A.x (S.A.roleγ (e j.1) s) y)) hHj_m 1 (fun y => hg1 _)
      have h0 := (hmp_slot i_b).quasiMeasurePreserving.ae_eq_comp (S.A.hlaw0 f₀ hf₀ hf₀1)
      have hj_ce : S.A.m[fun y => g (S.A.x (S.A.roleγ (e j.1) s) y) | S.A.P.ms] =ᵐ[S.A.m]
          fun y => ((S.A.μ (S.A.roleγ (e j.1) s))[g | (S.A.D (S.A.roleγ (e j.1) s)).ms])
            (S.A.x (S.A.roleγ (e j.1) s) y) := by
        let φs : ∀ s' : S.A.roleIdx (e j.1), S.A.X (S.A.roleγ (e j.1) s') → ℝ := fun s' u =>
          if h : s' = s then g (h ▸ u) else 1
        have hφs : ∀ s', Measurable (φs s') ∧ ∀ u, |φs s' u| ≤ 1 := fun s' => by
          by_cases h : s' = s
          · subst h; simpa [φs] using ⟨hg, hg1⟩
          · simp [φs, h]
        have hL : (fun y => ∏ s' : S.A.roleIdx (e j.1), φs s' (S.A.x (S.A.roleγ (e j.1) s') y)) =
            fun y => g (S.A.x (S.A.roleγ (e j.1) s) y) := funext fun y => by
          rw [Finset.prod_eq_single s]
          · simp [φs]
          · intro s' _ hne; simp [φs, hne]
          · intro h; exact absurd (Finset.mem_univ s) h
        have hr := aux_hlaw_role S.A (e j.1) φs hφs
        rw [hL] at hr
        filter_upwards [hr] with y hy
        rw [hy, Finset.prod_eq_single s]
        · have heq : φs s = g := funext fun u => by simp [φs]
          rw [heq]
        · intro s' _ hne
          have h1 : φs s' = fun _ => (1 : ℝ) := funext fun u => by simp [φs, hne]
          rw [h1, condExp_const (S.A.D _).le (1 : ℝ)]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hj_pull := (hmp_slot j.1).quasiMeasurePreserving.ae_eq_comp hj_ce
      filter_upwards [h2, h0, hj_pull] with z hz2 hz0 hzj
      dsimp only [Function.comp_apply] at hz0 hzj
      rw [hz2, hz0, hzj]
    | Sum.inr (Sum.inr rw) =>
      -- On `O'.Space`: Lemma 3.5(1) + `orbit_condExp_prod_real` + `S.A.hlaw0`.
      have hHi_m : Measurable[(S.A.roleSigma false).ms] (fun y => f₀ (S.A.x 0 y)) :=
        (hf₀.comp (comap_measurable (S.A.x 0))).mono le_sup_right le_rfl
      have h1 := lem_3_5_part1 hPub O' mW hmW_mp DWc hDWc hDW_cond S.A b hb0 S.lam S.hR
        hmW_eq S.hslot S.hWslot i_b false (fun w : O'.Space => g (w rw))
        (hg.comp (measurable_pi_apply rw)) 1 (fun w => hg1 _)
        (fun y => f₀ (S.A.x 0 y)) hHi_m 1 (fun y => hf₀1 _)
      have hW_ce : mW[fun w : O'.Space => g (w rw) | DW.ms] =ᵐ[mW]
          fun w => ((μW rw)[g | (DWc rw).ms]) (w rw) := by
        let φw : ∀ r' : Fin O'.r, O'.K r' → ℝ := fun r' u => if h : r' = rw then g (h ▸ u) else 1
        have hφw : ∀ r', Measurable (φw r') ∧ ∀ u, |φw r' u| ≤ 1 := fun r' => by
          by_cases h : r' = rw
          · subst h; simpa [φw] using ⟨hg, hg1⟩
          · simp [φw, h]
        have hL : (fun w : O'.Space => ∏ r' : Fin O'.r, φw r' (w r')) = fun w => g (w rw) := funext fun w => by
          rw [Finset.prod_eq_single rw]
          · simp [φw]
          · intro r' _ hne; simp [φw, hne]
          · intro h; exact absurd (Finset.mem_univ rw) h
        have hr := orbit_condExp_prod_real O' mW DWc hDW_cond φw hφw
        rw [hL] at hr
        filter_upwards [hr] with w hw
        rw [hw, Finset.prod_eq_single rw]
        · have heq : φw rw = g := funext fun u => by simp [φw]
          rw [heq]
        · intro r' _ hne
          have h1 : φw r' = fun _ => (1 : ℝ) := funext fun u => by simp [φw, hne]
          rw [h1, condExp_const (DWc r').le (1 : ℝ)]
        · intro h; exact absurd (Finset.mem_univ rw) h
      have hW_pull := hmp_W.quasiMeasurePreserving.ae_eq_comp hW_ce
      have h0 := (hmp_slot i_b).quasiMeasurePreserving.ae_eq_comp (S.A.hlaw0 f₀ hf₀ hf₀1)
      have hcomm : (fun z : Z => f₀ (S.A.x 0 (z.2 i_b)) * g (z.1 rw)) =
          fun z => g (z.1 rw) * f₀ (S.A.x 0 (z.2 i_b)) := funext fun z => mul_comm _ _
      rw [hcomm]
      filter_upwards [h1, hW_pull, h0] with z hz1 hzW hz0
      dsimp only [Function.comp_apply] at hzW hz0
      rw [hz1, hzW, hz0, mul_comm]
  -- Law 4 of `A_Z` (`hdom`): `C_Z` dominates `S.A.C_Y`, `1`, and all `|S.A.q δ * (b j - b i_b)|`.
  let C_Z : ℝ := max S.A.C_Y (max 1 (∑ j : Fin K, ∑ δ : Fin (S.A.p + 1), (|S.A.q δ * (b j - b i_b)| : ℝ)))
  have hCZ_pos : 0 < C_Z := lt_of_lt_of_le S.A.hCY_pos (le_max_left _ _)
  have hZ_dom : ∀ (α : Fin pZ) (A₀ : Set (S.A.X 0)) (Aγ : Set (XZ α.succ)),
      MeasurableSet A₀ → @MeasurableSet (XZ α.succ) (mXZ α.succ) Aγ →
      (S.lam ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (xZ α.succ) ⁻¹' Aγ)).toReal ≤
        C_Z * (S.A.μ 0 A₀).toReal * (μZ α.succ Aγ).toReal := by
    intro α A₀ Aγ hA₀ hAγ
    refine (fun (idx : Idx) (A' : Set (Xidx idx)) (hA' : @MeasurableSet (Xidx idx) (mXidx idx) A') => (?_ :
        (S.lam ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (xidx idx) ⁻¹' A')).toReal ≤
          C_Z * (S.A.μ 0 A₀).toReal * (μidx idx A').toReal))
      (eIdx α) Aγ hAγ
    match idx with
    | Sum.inl γ =>
      have hset : (fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (fun z : Z => S.A.x γ.succ (z.2 i_b)) ⁻¹' A' =
          (fun z : Z => z.2 i_b) ⁻¹' (S.A.x 0 ⁻¹' A₀ ∩ S.A.x γ.succ ⁻¹' A') := rfl
      have hm_set : MeasurableSet (S.A.x 0 ⁻¹' A₀ ∩ S.A.x γ.succ ⁻¹' A') :=
        ((S.A.hx_mp 0).measurable hA₀).inter ((S.A.hx_mp γ.succ).measurable hA')
      change (S.lam ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (fun z : Z => S.A.x γ.succ (z.2 i_b)) ⁻¹' A')).toReal ≤ _
      rw [hset, (hmp_slot i_b).measure_preimage hm_set.nullMeasurableSet]
      exact (S.A.hdom γ A₀ A' hA₀ hA').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg)
    | Sum.inr (Sum.inl ⟨j, s⟩) =>
      have hij : i_b ≠ j.1 := (Finset.mem_erase.mp j.2).1.symm
      have h3 := lem_3_5_part3 hPub O' S.A b hb S.lam S.htwo 0 (S.A.roleγ (e j.1) s) i_b j.1 hij A₀ A' hA₀ hA'
      have hC_le : (|S.A.q (S.A.roleγ (e j.1) s) * (b j.1 - b i_b)| : ℝ) ≤ C_Z := by
        have h1 : (|S.A.q (S.A.roleγ (e j.1) s) * (b j.1 - b i_b)| : ℝ) ≤
            ∑ δ : Fin (S.A.p + 1), (|S.A.q δ * (b j.1 - b i_b)| : ℝ) :=
          Finset.single_le_sum (f := fun δ : Fin (S.A.p + 1) => (|S.A.q δ * (b j.1 - b i_b)| : ℝ))
            (fun _ _ => by exact_mod_cast abs_nonneg _) (Finset.mem_univ _)
        have h2 : ∑ δ : Fin (S.A.p + 1), (|S.A.q δ * (b j.1 - b i_b)| : ℝ) ≤
            ∑ j' : Fin K, ∑ δ : Fin (S.A.p + 1), (|S.A.q δ * (b j' - b i_b)| : ℝ) :=
          Finset.single_le_sum (f := fun j' : Fin K => ∑ δ : Fin (S.A.p + 1), (|S.A.q δ * (b j' - b i_b)| : ℝ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j.1)
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)
    | Sum.inr (Sum.inr rw) =>
      have hsm : MeasurableSet ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (fun z : Z => z.1 rw) ⁻¹' A') :=
        (((S.A.hx_mp 0).measurable.comp (hmp_slot i_b).measurable) hA₀).inter
          (((measurable_pi_apply rw).comp measurable_fst) hA')
      have hLHS : (S.lam ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (fun z : Z => z.1 rw) ⁻¹' A')).toReal =
          ∫ z : Z, (A'.indicator (fun _ => (1 : ℝ)) (z.1 rw)) *
            (A₀.indicator (fun _ => (1 : ℝ)) (S.A.x 0 (z.2 i_b))) ∂S.lam := by
        have hind : (fun z : Z => (A'.indicator (fun _ => (1 : ℝ)) (z.1 rw)) *
            (A₀.indicator (fun _ => (1 : ℝ)) (S.A.x 0 (z.2 i_b)))) =
            ((fun z : Z => S.A.x 0 (z.2 i_b)) ⁻¹' A₀ ∩ (fun z : Z => z.1 rw) ⁻¹' A').indicator (fun _ => (1 : ℝ)) := by
          ext z; by_cases h1 : S.A.x 0 (z.2 i_b) ∈ A₀ <;> by_cases h2 : z.1 rw ∈ A' <;> simp [h1, h2]
        rw [hind, integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [hLHS, selected_W_slot_mul S.A.m S.lam mW hmW_eq S.hslot S.hWslot i_b
        (fun w : O'.Space => A'.indicator (fun _ => (1 : ℝ)) (w rw))
        ((measurable_const.indicator hA').comp (measurable_pi_apply rw)) 1
        (fun w => by by_cases h : w rw ∈ A' <;> simp [h])
        (fun y => A₀.indicator (fun _ => (1 : ℝ)) (S.A.x 0 y))
        ((measurable_const.indicator hA₀).comp (S.A.hx_mp 0).measurable) 1
        (fun y => by by_cases h : S.A.x 0 y ∈ A₀ <;> simp [h])]
      have hI1 : ∫ w : O'.Space, A'.indicator (fun _ => (1 : ℝ)) (w rw) ∂mW = (μW rw A').toReal := by
        rw [mp_integral_comp (⟨measurable_pi_apply rw, rfl⟩ : MeasurePreserving (fun w : O'.Space => w rw) mW (μW rw))
          _ (measurable_const.indicator hA').aestronglyMeasurable,
          integral_indicator hA', setIntegral_const, smul_eq_mul, mul_one]; rfl
      have hI2 : ∫ y : S.A.Y, A₀.indicator (fun _ => (1 : ℝ)) (S.A.x 0 y) ∂S.A.m = (S.A.μ 0 A₀).toReal := by
        rw [mp_integral_comp (S.A.hx_mp 0) _ (measurable_const.indicator hA₀).aestronglyMeasurable,
          integral_indicator hA₀, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [hI1, hI2, mul_comm]
      have h1le : (1 : ℝ) ≤ C_Z := (le_max_left _ _).trans (le_max_right _ _)
      have hnn : 0 ≤ (S.A.μ 0 A₀).toReal * (μW rw A').toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      nlinarith
  let A_Z : AuxSystem :=
    { Y := Z
      m := S.lam
      S := R
      hS := hR_mp
      P := Pstar
      hP_distal := hPstar_dist
      p := pZ
      X := XZ
      mX := mXZ
      stdX := stdXZ
      μ := μZ
      probX := probXZ
      T := TZ
      hT_erg := hTZ_erg
      D := DZ
      hD_max := hDZ_max
      q := qZ
      hq := hqZ
      x := xZ
      hx_mp := hxZ_mp
      hx_eq := hxZ_eq
      hD_le_P := hDZ_le
      hlaw0 := hZ_law0
      hlaw1 := hZ_law1
      hlaw0γ := hZ_law0γ
      C_Y := C_Z
      hCY_pos := hCZ_pos
      hdom := hZ_dom }
  -- Step 3: Define `Q`, `Q_t` (`t : Fin B`), and `g = E[Q | z.2 i_b]`, verifying `(A_Z.roleSigma true)`-measurability and centering.
  let Q : Z → ℝ := fun z => F z.1 * ∏ j ∈ Finset.univ.erase i_b, Fi j (z.2 j)
  have hQ_1 : ∀ z : Z, |Q z| ≤ 1 := fun z => by
    dsimp only [Q]; rw [abs_mul]
    have hp : |∏ j ∈ Finset.univ.erase i_b, Fi j (z.2 j)| ≤ 1 := by
      simpa using (abs_prod_le_pow (Finset.univ.erase i_b) (fun j => Fi j (z.2 j)) 1 le_rfl (fun j => (hFi j).1 _))
    exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hQ_role : Measurable[(A_Z.roleSigma true).ms] Q := by
    -- Helper: every `idx : Idx` gives a `(A_Z.roleSigma true).ms`-measurable map `xidx idx`.
    have hxidx_le : ∀ idx : Idx, @Measurable Z (Xidx idx) (A_Z.roleSigma true).ms (mXidx idx) (xidx idx) := by
      intro idx
      let α := eIdx.symm idx
      have hα_eq : eIdx α = idx := eIdx.apply_symm_apply idx
      have hα := le_iSup (fun α' : Fin pZ => (@SubSigma.comap Z (XZ α'.succ) _ (mXZ α'.succ) (xZ α'.succ)
        (hxZ_mp α'.succ).measurable (@SubSigma.top (XZ α'.succ) (mXZ α'.succ))).ms) α
      have hm_α : @Measurable Z (Xidx (eIdx α)) (A_Z.roleSigma true).ms (mXidx (eIdx α)) (xidx (eIdx α)) :=
        (comap_measurable (xZ α.succ)).mono (hα.trans le_sup_right) le_rfl
      exact hα_eq ▸ hm_α
    have hF_m : Measurable[(A_Z.roleSigma true).ms] (fun z : Z => F z.1) := by
      have hfst : Measurable[(A_Z.roleSigma true).ms] (Prod.fst : Z → O'.Space) := by
        rw [measurable_iff_comap_le]
        change MeasurableSpace.comap (Prod.fst : Z → ∀ rw : Fin O'.r, O'.K rw)
          (⨆ rw : Fin O'.r, MeasurableSpace.comap (fun w : ∀ rw : Fin O'.r, O'.K rw => w rw) (O'.borel rw)) ≤ _
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun rw => ?_
        rw [MeasurableSpace.comap_comp]
        exact (hxidx_le (Sum.inr (Sum.inr rw))).comap_le
      exact F.continuous.measurable.comp hfst
    refine hF_m.mul (Finset.measurable_fun_prod _ fun j hj => ?_)
    have hne : j ≠ i_b := (Finset.mem_erase.mp hj).1
    by_cases hjJ : j ∈ J
    · have hj_er : j ∈ J.erase i_b := Finset.mem_erase.mpr ⟨hne, hjJ⟩
      have h1 := (hFi j).2; simp only [hjJ, ↓reduceIte] at h1
      have hslot_le : Measurable[(A_Z.roleSigma true).ms, (S.A.roleSigma (e j)).ms] (fun z : Z => z.2 j) := by
        rw [measurable_iff_comap_le, aux_roleSigma_eq_iSup S.A (e j)]
        change MeasurableSpace.comap (fun z : Z => z.2 j)
          (S.A.P.ms ⊔ ⨆ s : S.A.roleIdx (e j), MeasurableSpace.comap (S.A.x (S.A.roleγ (e j) s)) inferInstance) ≤ _
        rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
        refine sup_le ?_ (iSup_le fun s => ?_)
        · exact ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
            ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) j).trans le_sup_right).trans le_sup_left
        · rw [MeasurableSpace.comap_comp]
          exact (hxidx_le (Sum.inr (Sum.inl ⟨⟨j, hj_er⟩, s⟩))).comap_le
      exact h1.1.comp hslot_le
    · have h1 := (hFi j).2; simp only [hjJ, ↓reduceIte] at h1
      exact (h1.comp (comap_measurable (fun z : Z => z.2 j))).mono
        (((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
          ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) j).trans le_sup_right).trans le_sup_left) le_rfl
  have hQ_m : Measurable Q := hQ_role.mono (A_Z.roleSigma true).le le_rfl
  have hQ_cent : S.lam[Q | Pstar.ms] =ᵐ[S.lam] 0 := by
    let J' := J.erase i_b
    have hJ'card : J'.card = k - 1 := by rw [Finset.card_erase_of_mem hi_b_J, hJk]
    have hJ'lt : J'.card < k := by omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < J'.card)
    have hH_J' : ∀ j ∈ J', Measurable[(S.A.roleSigma (e j)).ms] (Fi j) ∧ ∀ y, |Fi j y| ≤ 1 := fun j hj => by
      have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
      have h1 := hFi j; simp only [hjJ, ↓reduceIte] at h1
      exact ⟨h1.2.1, h1.1⟩
    have hext := ext_indep_of_extremal hPub O_base hO hK b hb0 k r hmin_k hmax_r S mW hmW_mp hmW_eq
      DWc hDWc hDW_cond J' e (Or.inl hJ'lt) F F.continuous.measurable hF1 Fi hH_J'
    let pref : Z → ℝ := fun z => ∏ j ∈ (Finset.univ.erase i_b) \ J', Fi j (z.2 j)
    have hpref_m : Measurable[Pstar.ms] pref := by
      refine Finset.measurable_fun_prod _ fun j hj => ?_
      have hne : j ≠ i_b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
      have hni : j ∉ J := fun hJ => (Finset.mem_sdiff.mp hj).2 (Finset.mem_erase.mpr ⟨hne, hJ⟩)
      have h1 := (hFi j).2; simp only [hni, ↓reduceIte] at h1
      exact (h1.comp (comap_measurable (fun z : Z => z.2 j))).mono
        ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
          ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) j).trans le_sup_right) le_rfl
    have hQ_fac : Q = pref * fun z : Z => F z.1 * ∏ j ∈ J', Fi j (z.2 j) := by
      funext z; dsimp only [Q, pref, Pi.mul_apply]
      have hsub : J' ⊆ Finset.univ.erase i_b := Finset.erase_subset_erase i_b (Finset.subset_univ J)
      rw [← Finset.prod_sdiff hsub]; ring
    have hbody_int : Integrable (fun z : Z => F z.1 * ∏ j ∈ J', Fi j (z.2 j)) S.lam :=
      wdr_integrable_of_abs_le S.lam _ ((F.continuous.measurable.comp measurable_fst).mul
        (Finset.measurable_fun_prod _ fun j hj =>
          ((hH_J' j hj).1.mono (S.A.roleSigma (e j)).le le_rfl).comp (hmp_slot j).measurable)) 1 fun z => by
        rw [abs_mul]
        have hp : |∏ j ∈ J', Fi j (z.2 j)| ≤ 1 := by
          simpa using (abs_prod_le_pow J' (fun j => Fi j (z.2 j)) 1 le_rfl (fun j => (hFi j).1 _))
        exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hQ_int : Integrable Q S.lam := wdr_integrable_of_abs_le S.lam Q hQ_m 1 hQ_1
    have hmul := condExp_mul_of_stronglyMeasurable_left (m := Pstar.ms) hpref_m.stronglyMeasurable
      (hQ_fac ▸ hQ_int) hbody_int
    have hj₁_cent : S.A.m[Fi j₁ | S.A.P.ms] =ᵐ[S.A.m] 0 := by
      have hj₁J : j₁ ∈ J := Finset.mem_of_mem_erase hj₁
      have h1 := (hFi j₁).2; simp only [hj₁J, ↓reduceIte] at h1; exact h1.2
    have h0_j₁ := (hmp_slot j₁).quasiMeasurePreserving.ae (p := fun y => S.A.m[Fi j₁ | S.A.P.ms] y = 0) hj₁_cent
    rw [hQ_fac]
    filter_upwards [hmul, hext, h0_j₁] with z hmz hez h0z
    have h0z' : S.A.m[Fi j₁ | S.A.P.ms] (z.2 j₁) = 0 := h0z
    rw [hmz]; dsimp only [Pi.mul_apply, Pi.zero_apply]
    rw [hez, Finset.prod_eq_zero hj₁ h0z', mul_zero, mul_zero]
  let Q_t : Fin B → Z → ℝ := fun t z => Q (intIter R_raw (t.val : ℤ) z)
  have hQt_1 : ∀ t z, |Q_t t z| ≤ 1 := fun t z => hQ_1 _
  have hQt_role : ∀ t : Fin B, Measurable[(A_Z.roleSigma true).ms] (Q_t t) := fun t => by
    have heq : intIter R_raw (t.val : ℤ) = (intIterEquiv R (ε * (t.val : ℤ)) : Z → Z) := funext fun z => by
      change intIter R_raw (t.val : ℤ) z = intIter (intIterEquiv R_raw ε) (ε * (t.val : ℤ)) z
      rw [← intIter_mul_apply, ← mul_assoc, hε_sq, one_mul]
    exact hQ_role.comp (by rw [heq]; exact aux_roleSigma_intIter_measurable A_Z true (ε * (t.val : ℤ)))
  have hQt_cent : ∀ t : Fin B, S.lam[Q_t t | Pstar.ms] =ᵐ[S.lam] 0 := fun t => by
    have hRt_mp : MeasurePreserving (intIterEquiv R_raw (t.val : ℤ)) S.lam S.lam :=
      measurePreserving_intIterEquiv R_raw S.hR (t.val : ℤ)
    have hP_inv : IsInvFactor (intIterEquiv R_raw (t.val : ℤ)) Pstar :=
      isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor hPstar_dist_raw) (t.val : ℤ)
    have hc := condExp_comp_equiv_inv hRt_mp hP_inv Q (wdr_integrable_of_abs_le S.lam Q hQ_m 1 hQ_1)
    have h0 := hRt_mp.quasiMeasurePreserving.ae (p := fun z => S.lam[Q | Pstar.ms] z = 0) hQ_cent
    filter_upwards [hc, h0] with z hcz h0z
    exact hcz.trans h0z
  -- Extract `g : S.A.Y → ℝ` representing `E[Q | z.2 i_b]` and show `∫ g^2 > 0`.
  obtain ⟨g, hg_m, hg_1, hg_prop⟩ := exists_condExp_pushforward (fun z : Z => z.2 i_b) (hmp_slot i_b) Q hQ_m hQ_1
  have hg2_pos : 0 < ∫ y, g y * g y ∂S.A.m := by
    have hnn : 0 ≤ ∫ y, g y * g y ∂S.A.m := integral_nonneg fun y => mul_self_nonneg (g y)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hi_g2 : Integrable (fun y => g y * g y) S.A.m :=
      wdr_integrable_of_abs_le S.A.m _ (hg_m.mul hg_m) 1 fun y => by
        rw [abs_mul]; exact (mul_le_mul (hg_1 y) (hg_1 y) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hg0 : g =ᵐ[S.A.m] 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (g y)) hi_g2).mp h0.symm
      filter_upwards [hae] with y hy
      exact mul_self_eq_zero.mp hy
    have hFi_ib_m : Measurable (Fi i_b) := by
      have h1 := (hFi i_b).2; simp only [hi_b_J, ↓reduceIte] at h1
      exact h1.1.mono (S.A.roleSigma (e i_b)).le le_rfl
    have hcorr_eq : ∫ z : Z, F z.1 * ∏ i : Fin K, Fi i (z.2 i) ∂S.lam = ∫ y, Fi i_b y * g y ∂S.A.m := by
      rw [← hg_prop (Fi i_b) hFi_ib_m (hFi i_b).1]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [Q]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Fi i (z.2 i)) (Finset.mem_univ i_b)]; ring
    have hzero : ∫ y, Fi i_b y * g y ∂S.A.m = 0 := by
      have hz : (fun y => Fi i_b y * g y) =ᵐ[S.A.m] 0 := by
        filter_upwards [hg0] with y hy; simp [hy]
      rw [integral_congr_ae hz]; simp
    exact hne0 (hcorr_eq.trans hzero)
  -- Step 4: Scaled good selector `M ℓ x = max 1 (S.L (S.sub ℓ) x / B)` and common subsequence for all `t : Fin B`.
  let M : ℕ → S.A.X 0 → ℕ := fun ℓ x => max 1 (S.L (S.sub ℓ) x / B)
  have hM_good : IsGoodSelector M := by
    refine ⟨fun ℓ => ⟨?_, fun x => le_max_left 1 _⟩, ?_, ?_⟩
    · exact (measurable_from_top (f := fun n : ℕ => max 1 (n / B))).comp (S.hL.1 (S.sub ℓ)).1
    · intro N₀
      obtain ⟨ℓ₀, hℓ₀⟩ := S.hL.2.1 (N₀ * B)
      refine ⟨ℓ₀, fun ℓ hℓ x => ?_⟩
      have h1 : N₀ * B ≤ S.L (S.sub ℓ) x := hℓ₀ (S.sub ℓ) (hℓ.trans S.hsub.le_apply) x
      exact ((Nat.le_div_iff_mul_le hB_pos).mpr h1).trans (le_max_right 1 _)
    · obtain ⟨C_L, hCL⟩ := S.hL.2.2
      refine ⟨2 * C_L + 1, fun ℓ k => ?_⟩
      let b_log := Nat.log 2 B
      have hB_lo : 2 ^ b_log ≤ B := Nat.pow_log_le_self 2 hB_pos.ne'
      have hB_hi : B < 2 ^ (b_log + 1) := Nat.lt_pow_succ_log_self (by decide) B
      let T1 : Set ℕ := {N' : ℕ | (∃ x, S.L (S.sub ℓ) x = N') ∧ 2 ^ (k + b_log) ≤ N' ∧ N' < 2 ^ (k + b_log + 1)}
      let T2 : Set ℕ := {N' : ℕ | (∃ x, S.L (S.sub ℓ) x = N') ∧ 2 ^ (k + b_log + 1) ≤ N' ∧ N' < 2 ^ (k + b_log + 2)}
      have hT1_fin : T1.Finite := (Set.finite_lt_nat (2 ^ (k + b_log + 1))).subset fun _ h => h.2.2
      have hT2_fin : T2.Finite := (Set.finite_lt_nat (2 ^ (k + b_log + 2))).subset fun _ h => h.2.2
      have hsub_set : {N : ℕ | (∃ x, M ℓ x = N) ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1)} ⊆
          ({1} : Set ℕ) ∪ ((fun N' => N' / B) '' (T1 ∪ T2)) := by
        rintro N ⟨⟨x, hx⟩, hlo, hhi⟩
        by_cases hN1 : N = 1
        · exact Or.inl hN1
        · right
          have hN2 : 2 ≤ N := by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            omega
          have hdiv : S.L (S.sub ℓ) x / B = N := by
            dsimp only [M] at hx
            rcases le_total 1 (S.L (S.sub ℓ) x / B) with h | h
            · rw [max_eq_right h] at hx; exact hx
            · rw [max_eq_left h] at hx; omega
          refine ⟨S.L (S.sub ℓ) x, ?_, hdiv⟩
          have hlo' : 2 ^ (k + b_log) ≤ S.L (S.sub ℓ) x := by
            have h1 : B * N ≤ S.L (S.sub ℓ) x := by
              rw [← hdiv]; exact Nat.mul_div_le _ _
            calc 2 ^ (k + b_log) = 2 ^ k * 2 ^ b_log := Nat.pow_add 2 k b_log
              _ ≤ N * B := Nat.mul_le_mul hlo hB_lo
              _ = B * N := mul_comm N B
              _ ≤ S.L (S.sub ℓ) x := h1
          have hhi' : S.L (S.sub ℓ) x < 2 ^ (k + b_log + 2) := by
            have h1 : S.L (S.sub ℓ) x < B * (N + 1) := by
              have hmod := Nat.mod_lt (S.L (S.sub ℓ) x) hB_pos
              have hdm := Nat.div_add_mod (S.L (S.sub ℓ) x) B
              rw [hdiv] at hdm; nlinarith
            have h2 : N + 1 ≤ 2 ^ (k + 1) := hhi
            have h3 : B * (N + 1) < 2 ^ (b_log + 1) * 2 ^ (k + 1) :=
              Nat.mul_lt_mul_of_lt_of_le' hB_hi h2 (Nat.pos_of_ne_zero (by positivity))
            have h4 : 2 ^ (b_log + 1) * 2 ^ (k + 1) = 2 ^ (k + b_log + 2) := by
              rw [← Nat.pow_add]; congr 1; omega
            omega
          by_cases hmid : S.L (S.sub ℓ) x < 2 ^ (k + b_log + 1)
          · exact Or.inl ⟨⟨x, rfl⟩, hlo', hmid⟩
          · exact Or.inr ⟨⟨x, rfl⟩, not_lt.mp hmid, hhi'⟩
      have hfin_rhs : (({1} : Set ℕ) ∪ ((fun N' => N' / B) '' (T1 ∪ T2))).Finite :=
        (Set.finite_singleton 1).union ((hT1_fin.union hT2_fin).image _)
      calc Set.ncard {N : ℕ | (∃ x, M ℓ x = N) ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1)}
            ≤ Set.ncard (({1} : Set ℕ) ∪ ((fun N' => N' / B) '' (T1 ∪ T2))) :=
              Set.ncard_le_ncard hsub_set hfin_rhs
        _ ≤ Set.ncard ({1} : Set ℕ) + Set.ncard ((fun N' => N' / B) '' (T1 ∪ T2)) :=
              Set.ncard_union_le _ _
        _ ≤ 1 + Set.ncard (T1 ∪ T2) := by
              rw [Set.ncard_singleton]; exact Nat.add_le_add_left (Set.ncard_image_le (hT1_fin.union hT2_fin)) 1
        _ ≤ 1 + (Set.ncard T1 + Set.ncard T2) := Nat.add_le_add_left (Set.ncard_union_le T1 T2) 1
        _ ≤ 1 + (C_L + C_L) := Nat.add_le_add_left (Nat.add_le_add (hCL (S.sub ℓ) (k + b_log))
              (hCL (S.sub ℓ) (k + b_log + 1))) 1
        _ = 2 * C_L + 1 := by omega
  have hM_sub : ∀ (σ : ℕ → ℕ), StrictMono σ → IsGoodSelector (fun ℓ x => M (σ ℓ) x) := fun σ hσ => by
    refine ⟨fun ℓ => hM_good.1 (σ ℓ), fun N₀ => ?_, ?_⟩
    · obtain ⟨ℓ₀, hℓ₀⟩ := hM_good.2.1 N₀
      exact ⟨ℓ₀, fun ℓ hℓ x => hℓ₀ (σ ℓ) (hℓ.trans hσ.le_apply) x⟩
    · obtain ⟨C, hC⟩ := hM_good.2.2
      exact ⟨C, fun ℓ k => hC (σ ℓ) k⟩
  -- Extract `B` selected laws `lam_t` (`t : Fin B`) along ONE common subsequence `σ`.
  have hextract : ∀ (m : ℕ), m ≤ B →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧
        ∀ t : Fin m,
          let O_t := O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)
          ∃ (lam_t : Measure (O_t.Space × (Fin K → A_Z.Y))) (_ : IsProbabilityMeasure lam_t),
            MeasurePreserving (selectedShift O_t A_Z.Y A_Z.S b) lam_t lam_t ∧
            (∀ (F' : C(O_t.Space, ℝ)) (H : Fin K → A_Z.Y → ℝ),
              (∀ i, Measurable (H i) ∧ ∃ M0 : ℝ, ∀ z, |H i z| ≤ M0) →
              Tendsto (fun ℓ => ∫ z, cesaro (M (σ ℓ) (A_Z.x 0 z)) (fun n : ℕ =>
                F' (O_t.point n) * ∏ i : Fin K, H i (intIter A_Z.S (b i * n) z)) ∂A_Z.m)
                atTop (𝓝 (∫ p, F' p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam_t))) ∧
            (∀ i : Fin K, lam_t.map (fun p => p.2 i) = A_Z.m) ∧
            (∀ (F' : C(O_t.Space, ℝ)) (i : Fin K) (H : A_Z.Y → ℝ),
              Measurable H → (∃ M0 : ℝ, ∀ z, |H z| ≤ M0) →
              ∫ p, F' p.1 * H (p.2 i) ∂lam_t = (∫ w, F' w ∂(lam_t.map Prod.fst)) * (∫ z, H z ∂A_Z.m)) ∧
            (∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A_Z.Y → ℝ),
              Measurable Hi → (∃ M0 : ℝ, ∀ z, |Hi z| ≤ M0) →
              Measurable Hj → (∃ M0 : ℝ, ∀ z, |Hj z| ≤ M0) →
              ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam_t =
                ∫ z, Hi z * (A_Z.m[Hj | MeasurableSpace.invariants (intIter A_Z.S (b j - b i) : A_Z.Y → A_Z.Y)]) z
                  ∂A_Z.m) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨id, strictMono_id, fun t => Fin.elim0 t⟩
    | succ m ih =>
      intro hm
      obtain ⟨σ₀, hσ₀, hprev⟩ := ih (Nat.le_of_succ_le hm)
      let O_m := O_base.prog (S.d * B) ((S.d : ℤ) * (m : ℤ) + S.t)
      have hOm : AdmissibleOrbit O_m := admissibleOrbit_prog O_base hO (S.d * B) (Nat.mul_pos S.hd hB_pos) _
      obtain ⟨lam_m, hpm, τ, hτ, hRm, hevm, hslotm, hWslotm, htwom⟩ :=
        lem_3_4_sel_exist hPub O_m hOm A_Z hK b hb hb0 (fun ℓ x => M (σ₀ ℓ) x) (hM_sub σ₀ hσ₀)
      refine ⟨σ₀ ∘ τ, hσ₀.comp hτ, fun t => ?_⟩
      by_cases hlt : t.val < m
      · obtain ⟨lam_t, hpt, hRt, hevt, hslott, hWslott, htwot⟩ := hprev ⟨t.val, hlt⟩
        exact ⟨lam_t, hpt, hRt, fun F' H hH => (hevt F' H hH).comp hτ.tendsto_atTop, hslott, hWslott, htwot⟩
      · have htm : t.val = m := by omega
        dsimp only
        rw [htm]
        exact ⟨lam_m, hpm, hRm, hevm, hslotm, hWslotm, htwom⟩
  obtain ⟨σ, hσ, hlam_all⟩ := hextract B le_rfl
  choose lam_t hlam_prob hlam_R hlam_ev hlam_slot hlam_Wslot hlam_two using hlam_all
  -- Step 5: Residue-averaged square identity (eq. (3.12)).
  let Ft_Z : Fin B → Fin K → Z → ℝ := fun t i z =>
    if i = i_b then Q_t t z else Fi i (intIter S.A.S (b i * (t.val : ℤ)) (z.2 i_b))
  have hFt_m : ∀ t i, Measurable (Ft_Z t i) ∧ ∀ z, |Ft_Z t i z| ≤ 1 := fun t i => by
    by_cases h : i = i_b
    · simp only [Ft_Z, h, ↓reduceIte]
      exact ⟨(hQt_role t).mono (A_Z.roleSigma true).le le_rfl, hQt_1 t⟩
    · simp only [Ft_Z, h, ↓reduceIte]
      have hFi_m : Measurable (Fi i) := by
        by_cases hiJ : i ∈ J
        · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
          exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
        · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
          exact h1.mono S.A.P.le le_rfl
      exact ⟨hFi_m.comp ((measurable_intIter S.A.S _).comp (hmp_slot i_b).measurable), fun z => (hFi i).1 _⟩
  -- Key finite-`ℓ` identity: for each `ℓ` and `t : Fin B`, conditioning inside `cesaro (M (σ ℓ) (x_0))` replaces `Q_t` by `g`!
  have hfinite_eq : ∀ (ℓ : ℕ) (t : Fin B),
      ∫ z : Z, cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
          F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)) ∂S.lam =
        ∫ y : S.A.Y, cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
          F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) ∂S.A.m := by
    intro ℓ t
    have hpt_O : ∀ n : ℕ, (O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n =
        O'.point ((B * n + t.val : ℕ) : ℤ) := fun n => by
      dsimp only [O']
      rw [O_base.prog_point, O_base.prog_point]
      congr 1; push_cast; ring
    have hterm_Z : ∀ (n : ℕ) (z : Z),
        F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
          ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z) =
        (F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b))) *
          Q (intIter R_raw ((B * n + t.val : ℕ) : ℤ) z) := fun n z => by
      rw [hpt_O n, ← Finset.mul_prod_erase Finset.univ (fun i => Ft_Z t i (intIter R (b i * n) z)) (Finset.mem_univ i_b)]
      have hQt_eval : Ft_Z t i_b (intIter R (b i_b * n) z) = Q (intIter R_raw ((B * n + t.val : ℕ) : ℤ) z) := by
        simp only [Ft_Z, Q_t, ↓reduceIte]
        change Q (intIter R_raw (t.val : ℤ) (intIter (intIterEquiv R_raw ε) (b i_b * n) z)) = _
        rw [← intIter_mul_apply, ← intIter_add]
        congr 2
        calc (t.val : ℤ) + ε * (b i_b * (n : ℤ)) = (ε * b i_b) * (n : ℤ) + (t.val : ℤ) := by ring
          _ = ((B * n + t.val : ℕ) : ℤ) := by rw [hεb]; push_cast; ring
      have hoff_eval : ∀ i ∈ Finset.univ.erase i_b,
          Ft_Z t i (intIter R (b i * n) z) = Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b)) := by
        intro i hi
        have hne : i ≠ i_b := (Finset.mem_erase.mp hi).1
        simp only [Ft_Z, hne, ↓reduceIte]
        change Fi i (intIter S.A.S (b i * (t.val : ℤ)) ((intIter (intIterEquiv R_raw ε) (b i * n) z).2 i_b)) = _
        rw [← intIter_mul_apply, intIter_selectedShift, ← intIter_add]
        congr 2
        calc b i * (t.val : ℤ) + b i_b * (ε * (b i * (n : ℤ)))
              = b i * ((ε * b i_b) * (n : ℤ) + (t.val : ℤ)) := by ring
          _ = b i * ((B * n + t.val : ℕ) : ℤ) := by rw [hεb]; push_cast; ring
      rw [hQt_eval, Finset.prod_congr rfl hoff_eval]; ring
    -- Partition by level sets `E_N = {y | M (σ ℓ) (S.A.x 0 y) = N}` and evaluate each `N` and `n < N`!
    let E : ℕ → Set S.A.Y := fun N => {y : S.A.Y | M (σ ℓ) (S.A.x 0 y) = N}
    have hE_m : ∀ N, MeasurableSet (E N) := fun N =>
      ((hM_good.1 (σ ℓ)).1.comp (S.A.hx_mp 0).measurable) (measurableSet_singleton N)
    have hE_disj : Pairwise (fun a b => Disjoint (E a) (E b)) := fun a b hab =>
      Set.disjoint_left.mpr fun y ha hb => hab (ha.symm.trans hb)
    have hE_univ : (⋃ N : ℕ, E N) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y => Set.mem_iUnion.mpr ⟨M (σ ℓ) (S.A.x 0 y), rfl⟩
    let EZ : ℕ → Set Z := fun N => (fun z : Z => z.2 i_b) ⁻¹' E N
    have hEZ_m : ∀ N, MeasurableSet (EZ N) := fun N => (hmp_slot i_b).measurable (hE_m N)
    have hEZ_disj : Pairwise (fun a b => Disjoint (EZ a) (EZ b)) := fun a b hab => (hE_disj hab).preimage _
    have hEZ_univ : (⋃ N : ℕ, EZ N) = Set.univ := by
      rw [← Set.preimage_iUnion, hE_univ, Set.preimage_univ]
    have hZ_int : Integrable (fun z : Z => cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
        F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
          ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z))) S.lam := by
      have hm_ces : Measurable (fun z : Z => cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
          F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z))) :=
        measurable_cesaro_sel (fun n z => F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z))
          (fun n => measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
            (hFt_m t i).1.comp (measurable_intIter R _)))
          (fun z => M (σ ℓ) (S.A.x 0 (z.2 i_b)))
          ((hM_good.1 (σ ℓ)).1.comp ((S.A.hx_mp 0).measurable.comp (hmp_slot i_b).measurable))
      refine wdr_integrable_of_abs_le S.lam _ hm_ces 1 fun z =>
        abs_cesaro_le _ _ 1 zero_le_one fun n => by
          rw [abs_mul]
          have hp : |∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)| ≤ 1 := by
            simpa using (abs_prod_le_pow Finset.univ (fun i => Ft_Z t i (intIter R (b i * n) z)) 1
              le_rfl (fun i => (hFt_m t i).2 _))
          exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hY_int : Integrable (fun y : S.A.Y => cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
        F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
          g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))) S.A.m := by
      have hm_ces : Measurable (fun y : S.A.Y => cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
          F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))) :=
        measurable_cesaro_sel (fun n y => F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))
          (fun n => (measurable_const.mul (hg_m.comp (measurable_intIter S.A.S _))).mul
            (Finset.measurable_fun_prod _ fun i _ => by
              have hFi_m : Measurable (Fi i) := by
                by_cases hiJ : i ∈ J
                · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
                  exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
                · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
                  exact h1.mono S.A.P.le le_rfl
              exact hFi_m.comp (measurable_intIter S.A.S _)))
          (fun y => M (σ ℓ) (S.A.x 0 y))
          ((hM_good.1 (σ ℓ)).1.comp (S.A.hx_mp 0).measurable)
      refine wdr_integrable_of_abs_le S.A.m _ hm_ces 1 fun y =>
        abs_cesaro_le _ _ 1 zero_le_one fun n => by
          rw [abs_mul, abs_mul]
          have hp : |∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)| ≤ 1 := by
            simpa using (abs_prod_le_pow (Finset.univ.erase i_b)
              (fun i => Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) 1 le_rfl (fun i => (hFi i).1 _))
          exact (mul_le_mul ((mul_le_mul (hF1 _) (hg_1 _) (abs_nonneg _) zero_le_one).trans (by norm_num))
            hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    rw [← setIntegral_univ, ← hEZ_univ, integral_iUnion hEZ_m hEZ_disj hZ_int.integrableOn,
      ← setIntegral_univ, ← hE_univ, integral_iUnion hE_m hE_disj hY_int.integrableOn]
    refine tsum_congr fun N => ?_
    have hL_N : ∫ z in EZ N, cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
          F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)) ∂S.lam =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ z in EZ N,
          (F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b))) *
            Q (intIter R_raw ((B * n + t.val : ℕ) : ℤ) z) ∂S.lam := by
      have hcon : Set.EqOn (fun z : Z => cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
            F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
              ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)))
          (fun z : Z => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            (F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
              ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b))) *
              Q (intIter R_raw ((B * n + t.val : ℕ) : ℤ) z)) (EZ N) := fun z hz => by
        have hMN : M (σ ℓ) (S.A.x 0 (z.2 i_b)) = N := hz
        dsimp only
        rw [hMN]; unfold cesaro; congr 1
        exact Finset.sum_congr rfl fun n _ => hterm_Z n z
      rw [setIntegral_congr_fun (hEZ_m N) hcon, integral_const_mul, integral_finsetSum]
      intro n _
      refine (wdr_integrable_of_abs_le S.lam _ ?_ 1 fun z => ?_).integrableOn
      · exact (measurable_const.mul (Finset.measurable_fun_prod _ fun i hi => by
          have hFi_m : Measurable (Fi i) := by
            by_cases hiJ : i ∈ J
            · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
              exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
            · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
              exact h1.mono S.A.P.le le_rfl
          exact hFi_m.comp ((measurable_intIter S.A.S _).comp (hmp_slot i_b).measurable))).mul
          (hQ_m.comp (measurable_intIter R_raw _))
      · rw [abs_mul, abs_mul]
        have hp : |∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b))| ≤ 1 := by
          simpa using (abs_prod_le_pow (Finset.univ.erase i_b)
            (fun i => Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) (z.2 i_b))) 1 le_rfl (fun i => (hFi i).1 _))
        exact (mul_le_mul ((mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num))
          (hQ_1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hR_N : ∫ y in E N, cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
          F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) ∂S.A.m =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ y in E N,
          (F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) ∂S.A.m := by
      have hcon : Set.EqOn (fun y : S.A.Y => cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
            F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
              g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
              ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)))
          (fun y : S.A.Y => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            (F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
              ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) *
              g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y)) (E N) := fun y hy => by
        have hMN : M (σ ℓ) (S.A.x 0 y) = N := hy
        dsimp only
        rw [hMN]; unfold cesaro; congr 1
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [setIntegral_congr_fun (hE_m N) hcon, integral_const_mul, integral_finsetSum]
      intro n _
      refine (wdr_integrable_of_abs_le S.A.m _ ?_ 1 fun y => ?_).integrableOn
      · exact (measurable_const.mul (Finset.measurable_fun_prod _ fun i hi => by
          have hFi_m : Measurable (Fi i) := by
            by_cases hiJ : i ∈ J
            · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
              exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
            · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
              exact h1.mono S.A.P.le le_rfl
          exact hFi_m.comp (measurable_intIter S.A.S _))).mul (hg_m.comp (measurable_intIter S.A.S _))
      · rw [abs_mul, abs_mul]
        have hp : |∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)| ≤ 1 := by
          simpa using (abs_prod_le_pow (Finset.univ.erase i_b)
            (fun i => Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) 1 le_rfl (fun i => (hFi i).1 _))
        exact (mul_le_mul ((mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num))
          (hg_1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    rw [hL_N, hR_N]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    let u : ℤ := ((B * n + t.val : ℕ) : ℤ)
    let φ : S.A.Y → ℝ := (E N).indicator fun y =>
      F (O'.point u) * ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) y)
    have hφ_m : Measurable φ :=
      (measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => by
        have hFi_m : Measurable (Fi i) := by
          by_cases hiJ : i ∈ J
          · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
            exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
          · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
            exact h1.mono S.A.P.le le_rfl
        exact hFi_m.comp (measurable_intIter S.A.S _))).indicator (hE_m N)
    have hφ_1 : ∀ y, |φ y| ≤ 1 := fun y => by
      dsimp only [φ]
      by_cases hy : y ∈ E N
      · rw [Set.indicator_of_mem hy, abs_mul]
        have hp : |∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) y)| ≤ 1 := by
          simpa using (abs_prod_le_pow (Finset.univ.erase i_b)
            (fun i => Fi i (intIter S.A.S (b i * u) y)) 1 le_rfl (fun i => (hFi i).1 _))
        exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
      · rw [Set.indicator_of_notMem hy]; norm_num
    have hL_ind : ∫ z in EZ N, (F (O'.point u) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) (z.2 i_b))) *
          Q (intIter R_raw u z) ∂S.lam =
        ∫ z : Z, φ (z.2 i_b) * Q (intIter R_raw u z) ∂S.lam := by
      rw [← integral_indicator (hEZ_m N)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z.2 i_b ∈ E N
      · have hz' : z ∈ EZ N := hz
        simp [φ, hz, hz']
      · have hz' : z ∉ EZ N := hz
        simp [φ, hz, hz']
    have hR_ind : ∫ y in E N, (F (O'.point u) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) y)) *
          g (intIter S.A.S (b i_b * u) y) ∂S.A.m =
        ∫ y : S.A.Y, φ y * g (intIter S.A.S (b i_b * u) y) ∂S.A.m := by
      rw [← integral_indicator (hE_m N)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ E N <;> simp [φ, hy]
    rw [hL_ind, hR_ind]
    let h_shift : S.A.Y → ℝ := fun y => φ (intIter S.A.S (-(b i_b * u)) y)
    have hh_m : Measurable h_shift := hφ_m.comp (measurable_intIter S.A.S _)
    have hh_1 : ∀ y, |h_shift y| ≤ 1 := fun y => hφ_1 _
    have hZ_shift : ∫ z : Z, φ (z.2 i_b) * Q (intIter R_raw u z) ∂S.lam =
        ∫ z' : Z, h_shift (z'.2 i_b) * Q z' ∂S.lam := by
      have hRu_mp : MeasurePreserving (intIterEquiv R_raw u) S.lam S.lam :=
        measurePreserving_intIterEquiv R_raw S.hR u
      rw [← mp_integral_comp hRu_mp (fun z' : Z => h_shift (z'.2 i_b) * Q z')
        ((hh_m.comp (hmp_slot i_b).measurable).mul hQ_m).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [h_shift]
      symm
      change φ (intIter S.A.S (-(b i_b * u)) ((intIter R_raw u z).2 i_b)) * Q (intIter R_raw u z) = _
      rw [intIter_selectedShift, ← intIter_add, neg_add_cancel, intIter_zero]
    have hY_shift : ∫ y : S.A.Y, φ y * g (intIter S.A.S (b i_b * u) y) ∂S.A.m =
        ∫ y' : S.A.Y, h_shift y' * g y' ∂S.A.m := by
      have hSu_mp : MeasurePreserving (intIterEquiv S.A.S (b i_b * u)) S.A.m S.A.m :=
        measurePreserving_intIterEquiv S.A.S S.A.hS (b i_b * u)
      rw [← mp_integral_comp hSu_mp (fun y' : S.A.Y => h_shift y' * g y')
        (hh_m.mul hg_m).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [h_shift]
      symm
      change φ (intIter S.A.S (-(b i_b * u)) (intIter S.A.S (b i_b * u) y)) * g (intIter S.A.S (b i_b * u) y) = _
      rw [← intIter_add, neg_add_cancel, intIter_zero]
    rw [hZ_shift, hY_shift, hg_prop h_shift hh_m hh_1]
  -- Average `hfinite_eq` over `t : Fin B` and take `ℓ → ∞`!
  have hLHS_lim : Tendsto (fun ℓ => (B : ℝ)⁻¹ * ∑ t : Fin B,
        ∫ z : Z, cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
          F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)) ∂S.lam)
      atTop (𝓝 ((B : ℝ)⁻¹ * ∑ t : Fin B, ∫ p, F p.1 * ∏ i : Fin K, Ft_Z t i (p.2 i) ∂(lam_t t))) := by
    refine (tendsto_finset_sum Finset.univ fun t _ => ?_).const_mul (B : ℝ)⁻¹
    exact hlam_ev t F (Ft_Z t) (fun i => ⟨(hFt_m t i).1, 1, (hFt_m t i).2⟩)
  let H_Y : Fin K → S.A.Y → ℝ := fun i => if i = i_b then g else Fi i
  have hHY_spec : ∀ i, Measurable (H_Y i) ∧ ∃ M0 : ℝ, ∀ y, |H_Y i y| ≤ M0 := fun i => by
    by_cases h : i = i_b
    · simp only [H_Y, h, ↓reduceIte]; exact ⟨hg_m, 1, hg_1⟩
    · simp only [H_Y, h, ↓reduceIte]
      have hFi_m : Measurable (Fi i) := by
        by_cases hiJ : i ∈ J
        · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
          exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
        · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
          exact h1.mono S.A.P.le le_rfl
      exact ⟨hFi_m, 1, (hFi i).1⟩
  have hRHS_eq : ∀ ℓ, ((B : ℝ)⁻¹ * ∑ t : Fin B,
        ∫ z : Z, cesaro (M (σ ℓ) (S.A.x 0 (z.2 i_b))) (fun n : ℕ =>
          F ((O_base.prog (S.d * B) ((S.d : ℤ) * (t.val : ℤ) + S.t)).point n) *
            ∏ i : Fin K, Ft_Z t i (intIter R (b i * n) z)) ∂S.lam) =
      ∫ y : S.A.Y, cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
        F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) ∂S.A.m := fun ℓ => by
    simp_rw [hfinite_eq ℓ]
    have hi_t : ∀ t : Fin B, Integrable (fun y : S.A.Y => cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
        F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
          g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))) S.A.m := fun t => by
      have hm_ces : Measurable (fun y : S.A.Y => cesaro (M (σ ℓ) (S.A.x 0 y)) (fun n : ℕ =>
          F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))) :=
        measurable_cesaro_sel (fun n y => F (O'.point ((B * n + t.val : ℕ) : ℤ)) *
            g (intIter S.A.S (b i_b * ((B * n + t.val : ℕ) : ℤ)) y) *
            ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y))
          (fun n => (measurable_const.mul (hg_m.comp (measurable_intIter S.A.S _))).mul
            (Finset.measurable_fun_prod _ fun i _ => by
              have hFi_m : Measurable (Fi i) := by
                by_cases hiJ : i ∈ J
                · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
                  exact h1.1.mono (S.A.roleSigma (e i)).le le_rfl
                · have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
                  exact h1.mono S.A.P.le le_rfl
              exact hFi_m.comp (measurable_intIter S.A.S _)))
          (fun y => M (σ ℓ) (S.A.x 0 y))
          ((hM_good.1 (σ ℓ)).1.comp (S.A.hx_mp 0).measurable)
      exact wdr_integrable_of_abs_le S.A.m _ hm_ces 1 fun y => abs_cesaro_le _ _ 1 zero_le_one fun n => by
        rw [abs_mul, abs_mul]
        have hp : |∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)| ≤ 1 := by
          simpa using (abs_prod_le_pow (Finset.univ.erase i_b)
            (fun i => Fi i (intIter S.A.S (b i * ((B * n + t.val : ℕ) : ℤ)) y)) 1 le_rfl (fun i => (hFi i).1 _))
        exact (mul_le_mul ((mul_le_mul (hF1 _) (hg_1 _) (abs_nonneg _) zero_le_one).trans (by norm_num))
          hp (abs_nonneg _) zero_le_one).trans (by norm_num)
    rw [← integral_finsetSum _ fun t _ => hi_t t, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hprod_u : ∀ u : ℕ, F (O'.point u) * g (intIter S.A.S (b i_b * u) y) *
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) y) =
        F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y) := fun u => by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => H_Y i (intIter S.A.S (b i * u) y)) (Finset.mem_univ i_b)]
      have h1 : H_Y i_b (intIter S.A.S (b i_b * u) y) = g (intIter S.A.S (b i_b * u) y) := by simp [H_Y]
      have h2 : ∏ i ∈ Finset.univ.erase i_b, H_Y i (intIter S.A.S (b i * u) y) =
          ∏ i ∈ Finset.univ.erase i_b, Fi i (intIter S.A.S (b i * u) y) :=
        Finset.prod_congr rfl fun i hi => by simp [H_Y, (Finset.mem_erase.mp hi).1]
      rw [h1, h2]; ring
    simp_rw [hprod_u]
    exact cesaro_mul_residues B (M (σ ℓ) (S.A.x 0 y)) hB_pos
      (fun u => F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))
  have hRHS_lim : Tendsto (fun ℓ => ∫ y : S.A.Y, cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
        F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) ∂S.A.m)
      atTop (𝓝 (∫ y, g y * g y ∂S.A.m)) := by
    have hbase_lim : Tendsto (fun ℓ => ∫ y : S.A.Y, cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) (fun u : ℕ =>
          F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) ∂S.A.m)
        atTop (𝓝 (∫ y, g y * g y ∂S.A.m)) := by
      have h1 := (S.hev F H_Y hHY_spec).comp hσ.tendsto_atTop
      have hlim_eq : ∫ p : Z, F p.1 * ∏ i : Fin K, H_Y i (p.2 i) ∂S.lam = ∫ y, g y * g y ∂S.A.m := by
        rw [← hg_prop g hg_m hg_1]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [Q]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => H_Y i (z.2 i)) (Finset.mem_univ i_b)]
        have h1 : H_Y i_b (z.2 i_b) = g (z.2 i_b) := by simp [H_Y]
        have h2 : ∏ i ∈ Finset.univ.erase i_b, H_Y i (z.2 i) = ∏ i ∈ Finset.univ.erase i_b, Fi i (z.2 i) :=
          Finset.prod_congr rfl fun i hi => by simp [H_Y, (Finset.mem_erase.mp hi).1]
        rw [h1, h2]; ring
      rwa [hlim_eq] at h1
    -- Show the difference between `cesaro (B * M (σ ℓ))` and `cesaro (S.L (S.sub (σ ℓ)))` tends to `0`.
    have hdiff_zero : Tendsto (fun ℓ =>
        (∫ y : S.A.Y, cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
          F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) ∂S.A.m) -
        (∫ y : S.A.Y, cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) (fun u : ℕ =>
          F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) ∂S.A.m)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let N_big : ℕ := max B (Nat.ceil (2 * (B : ℝ) / δ) + 1)
      obtain ⟨ℓ₀, hℓ₀⟩ := S.hL.2.1 N_big
      refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hL_ge : ∀ x, N_big ≤ S.L (S.sub (σ ℓ)) x := fun x =>
        hℓ₀ (S.sub (σ ℓ)) ((hℓ.trans hσ.le_apply).trans S.hsub.le_apply) x
      have hHY_1 : ∀ i y, |H_Y i y| ≤ 1 := fun i y => by
        dsimp only [H_Y]; split_ifs
        · exact hg_1 y
        · exact (hFi i).1 y
      have ha_1 : ∀ y (u : ℕ), |F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)| ≤ 1 := fun y u => by
        rw [abs_mul]
        have hp : |∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)| ≤ 1 := by
          simpa using (abs_prod_le_pow Finset.univ (fun i => H_Y i (intIter S.A.S (b i * u) y)) 1
            le_rfl (fun i => hHY_1 i _))
        exact (mul_le_mul (hF1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hi1 : Integrable (fun y : S.A.Y => cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
          F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))) S.A.m :=
        wdr_integrable_of_abs_le S.A.m _ (measurable_cesaro_sel
          (fun u y => F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))
          (fun u => measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
            (hHY_spec i).1.comp (measurable_intIter S.A.S _)))
          (fun y => B * M (σ ℓ) (S.A.x 0 y))
          (measurable_const.mul ((hM_good.1 (σ ℓ)).1.comp (S.A.hx_mp 0).measurable))) 1
          fun y => abs_cesaro_le _ _ 1 zero_le_one (ha_1 y)
      have hi2 : Integrable (fun y : S.A.Y => cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) (fun u : ℕ =>
          F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))) S.A.m :=
        wdr_integrable_of_abs_le S.A.m _ (measurable_cesaro_sel
          (fun u y => F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))
          (fun u => measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
            (hHY_spec i).1.comp (measurable_intIter S.A.S _)))
          (fun y => S.L (S.sub (σ ℓ)) (S.A.x 0 y))
          ((S.hL.1 (S.sub (σ ℓ))).1.comp (S.A.hx_mp 0).measurable)) 1
          fun y => abs_cesaro_le _ _ 1 zero_le_one (ha_1 y)
      rw [← integral_sub hi1 hi2]
      calc |∫ y : S.A.Y, (cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
              F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) -
              cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) (fun u : ℕ =>
                F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))) ∂S.A.m|
            ≤ ∫ y : S.A.Y, |cesaro (B * M (σ ℓ) (S.A.x 0 y)) (fun u : ℕ =>
              F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y)) -
              cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) (fun u : ℕ =>
                F (O'.point u) * ∏ i : Fin K, H_Y i (intIter S.A.S (b i * u) y))| ∂S.A.m :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _y : S.A.Y, (2 * (B : ℝ) / (N_big : ℝ)) ∂S.A.m := by
              refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun y => ?_
              have hge : N_big ≤ S.L (S.sub (σ ℓ)) (S.A.x 0 y) := hL_ge _
              have hgeB : B ≤ S.L (S.sub (σ ℓ)) (S.A.x 0 y) := (le_max_left _ _).trans hge
              have hM_eq : M (σ ℓ) (S.A.x 0 y) = S.L (S.sub (σ ℓ)) (S.A.x 0 y) / B :=
                max_eq_right ((Nat.le_div_iff_mul_le hB_pos).mpr (by simpa using hgeB))
              have h1 : 1 ≤ B * M (σ ℓ) (S.A.x 0 y) :=
                Nat.mul_pos hB_pos ((hM_good.1 (σ ℓ)).2 _)
              have h12 : B * M (σ ℓ) (S.A.x 0 y) ≤ S.L (S.sub (σ ℓ)) (S.A.x 0 y) := by
                rw [hM_eq]; exact Nat.mul_div_le _ _
              have hdiff_B : S.L (S.sub (σ ℓ)) (S.A.x 0 y) - B * M (σ ℓ) (S.A.x 0 y) ≤ B := by
                rw [hM_eq]
                have hdm := Nat.div_add_mod (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) B
                have hmod := (Nat.mod_lt (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) hB_pos).le
                omega
              have hNb_pos : (0 : ℝ) < N_big := by exact_mod_cast (lt_of_lt_of_le hB_pos (le_max_left _ _))
              calc |cesaro (B * M (σ ℓ) (S.A.x 0 y)) _ - cesaro (S.L (S.sub (σ ℓ)) (S.A.x 0 y)) _|
                    ≤ 2 * ((S.L (S.sub (σ ℓ)) (S.A.x 0 y) - B * M (σ ℓ) (S.A.x 0 y) : ℕ) : ℝ) /
                        (S.L (S.sub (σ ℓ)) (S.A.x 0 y) : ℝ) :=
                      abs_cesaro_sub_cesaro_le _ _ h1 h12 _ (ha_1 y)
                _ ≤ 2 * (B : ℝ) / (N_big : ℝ) := by
                      have hnum : 2 * ((S.L (S.sub (σ ℓ)) (S.A.x 0 y) - B * M (σ ℓ) (S.A.x 0 y) : ℕ) : ℝ) ≤
                          2 * (B : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hdiff_B)
                      have hden : (N_big : ℝ) ≤ (S.L (S.sub (σ ℓ)) (S.A.x 0 y) : ℝ) := by exact_mod_cast hge
                      calc _ ≤ 2 * (B : ℝ) / (S.L (S.sub (σ ℓ)) (S.A.x 0 y) : ℝ) :=
                            div_le_div_of_nonneg_right hnum (hNb_pos.le.trans hden)
                        _ ≤ 2 * (B : ℝ) / (N_big : ℝ) :=
                            div_le_div_of_nonneg_left (by positivity) hNb_pos hden
        _ = 2 * (B : ℝ) / (N_big : ℝ) := by simp
        _ < δ := by
              have hNb_pos : (0 : ℝ) < N_big := by exact_mod_cast (lt_of_lt_of_le hB_pos (le_max_left _ _))
              rw [div_lt_iff₀ hNb_pos]
              have hceil : 2 * (B : ℝ) / δ < (N_big : ℝ) := by
                have h1 : (Nat.ceil (2 * (B : ℝ) / δ) : ℝ) + 1 ≤ (N_big : ℝ) := by
                  dsimp only [N_big]
                  exact_mod_cast (le_max_right B (Nat.ceil (2 * (B : ℝ) / δ) + 1))
                linarith [Nat.le_ceil (2 * (B : ℝ) / δ)]
              linarith [(div_lt_iff₀ hδ).mp hceil]
    have hsum := hdiff_zero.add hbase_lim
    simpa using hsum
  have havg_eq : (B : ℝ)⁻¹ * ∑ t : Fin B, ∫ p, F p.1 * ∏ i : Fin K, Ft_Z t i (p.2 i) ∂(lam_t t) =
      ∫ y, g y * g y ∂S.A.m :=
    tendsto_nhds_unique hLHS_lim (by simpa only [← hRHS_eq] using hRHS_lim)
  -- Pick `t₀ : Fin B` with nonzero integral!
  have ht₀_ex : ∃ t₀ : Fin B, ∫ p, F p.1 * ∏ i : Fin K, Ft_Z t₀ i (p.2 i) ∂(lam_t t₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (B : ℝ)⁻¹ * ∑ t : Fin B, ∫ p, F p.1 * ∏ i : Fin K, Ft_Z t i (p.2 i) ∂(lam_t t) = 0 := by
      simp [hall]
    linarith [havg_eq, hg2_pos]
  obtain ⟨t₀, ht₀_ne⟩ := ht₀_ex
  -- Step 6: Package `lam_t t₀` and `Ft_Z t₀` as `HasCorr O_base K b k (r + 1)` → contradiction!
  let S_new : SelLawData O_base K b :=
    { d := S.d * B
      hd := Nat.mul_pos S.hd hB_pos
      t := (S.d : ℤ) * (t₀.val : ℤ) + S.t
      A := A_Z
      L := M
      hL := hM_good
      lam := lam_t t₀
      prob := hlam_prob t₀
      sub := σ
      hsub := hσ
      hR := hlam_R t₀
      hev := hlam_ev t₀
      hslot := hlam_slot t₀
      hWslot := hlam_Wslot t₀
      htwo := hlam_two t₀ }
  let e_new : Fin K → Bool := Function.update e i_b true
  have he_new_card : (J.filter fun i => e_new i = true).card = r + 1 := by
    have hset : J.filter (fun i => e_new i = true) = insert i_b (J.filter fun i => e i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases h : i = i_b
      · subst h; simp [e_new, hi_b_J]
      · simp [e_new, Function.update_of_ne h, h]
    have hni : i_b ∉ J.filter (fun i => e i = true) := by simp [he_ib]
    rw [hset, Finset.card_insert_of_notMem hni, hJr]
  have hFt₀_spec : ∀ i : Fin K, (∀ z : Z, |Ft_Z t₀ i z| ≤ 1) ∧
      if i ∈ J then Measurable[(A_Z.roleSigma (e_new i)).ms] (Ft_Z t₀ i) ∧
        A_Z.m[Ft_Z t₀ i | A_Z.P.ms] =ᵐ[A_Z.m] 0
      else Measurable[A_Z.P.ms] (Ft_Z t₀ i) := by
    intro i
    refine ⟨(hFt_m t₀ i).2, ?_⟩
    by_cases hib : i = i_b
    · rw [hib]
      have hen : e_new i_b = true := Function.update_self i_b true e
      simp only [hi_b_J, Ft_Z, ↓reduceIte]
      rw [hen]
      exact ⟨hQt_role t₀, hQt_cent t₀⟩
    · simp only [Ft_Z, hib, ↓reduceIte]
      by_cases hiJ : i ∈ J
      · have hen : e_new i = e i := Function.update_of_ne hib true e
        simp only [hiJ, ↓reduceIte]
        rw [hen]
        have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
        have hshift_m : Measurable[(S.A.roleSigma (e i)).ms] (fun y => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y)) :=
          h1.1.comp (aux_roleSigma_intIter_measurable S.A (e i) (b i * (t₀.val : ℤ)))
        refine ⟨?_, ?_⟩
        · -- Pulling `(S.A.roleSigma (e i))` along `z ↦ z.2 i_b` lands inside `A_Z.roleSigma (e i)`.
          have hpull : Measurable[(A_Z.roleSigma (e i)).ms, (S.A.roleSigma (e i)).ms] (fun z : Z => z.2 i_b) := by
            cases hei : e i with
            | false =>
              rw [measurable_iff_comap_le]
              change MeasurableSpace.comap (fun z : Z => z.2 i_b)
                (S.A.P.ms ⊔ MeasurableSpace.comap (S.A.x 0) inferInstance) ≤
                Pstar.ms ⊔ MeasurableSpace.comap (fun z : Z => S.A.x 0 (z.2 i_b)) inferInstance
              rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
              exact sup_le (((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
                ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right).trans le_sup_left)
                le_sup_right
            | true =>
              rw [measurable_iff_comap_le]
              change MeasurableSpace.comap (fun z : Z => z.2 i_b)
                (S.A.P.ms ⊔ ⨆ γ : Fin S.A.p, MeasurableSpace.comap (S.A.x γ.succ) inferInstance) ≤
                (A_Z.roleSigma true).ms
              rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
              refine sup_le (((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
                ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right).trans le_sup_left)
                (iSup_le fun γ => ?_)
              rw [MeasurableSpace.comap_comp]
              have hx_inl : Measurable[(A_Z.roleSigma true).ms] (fun z : Z => S.A.x γ.succ (z.2 i_b)) := by
                refine (fun (idx' : Idx) (hidx : idx' = Sum.inl γ)
                    (hm : @Measurable Z (Xidx idx') (A_Z.roleSigma true).ms (mXidx idx') (xidx idx')) => by
                      subst hidx; exact hm)
                  (eIdx (eIdx.symm (Sum.inl γ))) (eIdx.apply_symm_apply _) ?_
                have hα := le_iSup (fun α : Fin pZ => (@SubSigma.comap Z (XZ α.succ) _ (mXZ α.succ) (xZ α.succ)
                  (hxZ_mp α.succ).measurable (@SubSigma.top (XZ α.succ) (mXZ α.succ))).ms)
                  (eIdx.symm (Sum.inl γ))
                exact (comap_measurable (xZ (eIdx.symm (Sum.inl γ)).succ)).mono (hα.trans le_sup_right) le_rfl
              exact hx_inl.comap_le
          exact hshift_m.comp hpull
        · -- Centering via Lemma 3.5(1) + `condExp_comp_equiv_inv`.
          have hlem1 := lem_3_5_part1 hPub O' mW hmW_mp DWc hDWc hDW_cond S.A b hb0 S.lam S.hR
            hmW_eq S.hslot S.hWslot i_b (e i) (fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by simp)
            (fun y => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y)) hshift_m 1 (fun y => (hFi i).1 _)
          have hSt_mp : MeasurePreserving (intIterEquiv S.A.S (b i * (t₀.val : ℤ))) S.A.m S.A.m :=
            measurePreserving_intIterEquiv S.A.S S.A.hS _
          have hP_inv : IsInvFactor (intIterEquiv S.A.S (b i * (t₀.val : ℤ))) S.A.P :=
            isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor S.A.hP_distal) _
          have hFi_int : Integrable (Fi i) S.A.m :=
            wdr_integrable_of_abs_le S.A.m (Fi i) (h1.1.mono (S.A.roleSigma (e i)).le le_rfl) 1 (hFi i).1
          have hshift_cent : S.A.m[fun y => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y) | S.A.P.ms] =ᵐ[S.A.m] 0 := by
            filter_upwards [condExp_comp_equiv_inv hSt_mp hP_inv (Fi i) hFi_int,
              hSt_mp.quasiMeasurePreserving.ae (p := fun y => S.A.m[Fi i | S.A.P.ms] y = 0) h1.2] with y hy1 hy2
            exact hy1.trans hy2
          have hpull_0 := (hmp_slot i_b).quasiMeasurePreserving.ae
            (p := fun y => S.A.m[fun y' => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y') | S.A.P.ms] y = 0)
            hshift_cent
          filter_upwards [hlem1, hpull_0] with z hz1 hz0
          have h1W : (mW[fun _ => (1 : ℝ) | DW.ms]) z.1 = 1 := by rw [condExp_const DW.le (1 : ℝ)]
          have hz1' : S.lam[fun p : Z => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) (p.2 i_b)) | Pstar.ms] z =
              (mW[fun _ => (1 : ℝ) | DW.ms]) z.1 *
                (S.A.m[fun y => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y) | S.A.P.ms]) (z.2 i_b) := by
            have h := hz1
            change S.lam[fun p : Z => (1 : ℝ) * Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) (p.2 i_b)) | Pstar.ms] z = _ at h
            simpa only [one_mul] using h
          rw [h1W, one_mul] at hz1'
          exact hz1'.trans hz0
      · simp only [hiJ, ↓reduceIte]
        have h1 := (hFi i).2; simp only [hiJ, ↓reduceIte] at h1
        have hP_inv : IsInvFactor (intIterEquiv S.A.S (b i * (t₀.val : ℤ))) S.A.P :=
          isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor S.A.hP_distal) _
        have hshift_P : Measurable[S.A.P.ms] (fun y => Fi i (intIter S.A.S (b i * (t₀.val : ℤ)) y)) :=
          h1.comp (measurable_of_isInvFactor hP_inv)
        exact (hshift_P.comp (comap_measurable (fun z : Z => z.2 i_b))).mono
          ((le_iSup (fun l : Fin K => (SubSigma.comap (fun z : Z => z.2 l)
            ((measurable_pi_apply l).comp measurable_snd) S.A.P).ms) i_b).trans le_sup_right) le_rfl
  exact hmax_r (r + 1) (Nat.lt_succ_self r)
    ⟨hk1, S_new, J, e_new, F, Ft_Z t₀, hJk, he_new_card, hF1, hFt₀_spec, ht₀_ne⟩

/-- **Theorem 3.2** (Weighted distal reduction):
for any admissible source orbit `O`, `F ∈ C(O.Space, ℂ)`, distinct nonzero speeds `b : Fin K → ℤ`
(`K ≥ 1`), ergodic invertible standard system `(X, μ, T)` with maximal distal factor `D`, and
bounded observables `f_i ∈ L^∞(X, μ)` with `μ[f_j | D] =ᵐ[μ] 0` for some `j`,
`cesaro N (fun n => F (O.point n) * ∏ i, f i (intIter T (b i * n) x)) → 0` for `μ`-a.e. `x`. -/
theorem thm_3_2_distal_red
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℂ))
    (K : ℕ) (hK : 1 ≤ K) (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (D : SubSigma X) (hD : IsMaximalDistalFactor μ T D)
    (f : Fin K → X → ℂ) (hf : ∀ i, MemLp (f i) ⊤ μ)
    (j : Fin K) (hj : μ[f j | D.ms] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * ∏ i : Fin K, f i (intIter T (b i * n) x))) atTop (𝓝 0) := by
  classical
  -- Step 1: Prove the real `1`-bounded version first.
  have hreal : ∀ (FR : C(O.Space, ℝ)), (∀ w, |FR w| ≤ 1) →
      ∀ (fR : Fin K → X → ℝ), (∀ i, Measurable (fR i) ∧ ∀ x, |fR i x| ≤ 1) →
      μ[fR j | D.ms] =ᵐ[μ] 0 →
      ∀ᵐ x ∂μ, Tendsto (fun N => cesaro N (fun n : ℕ =>
        FR (O.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x))) atTop (𝓝 0) := by
    intro FR hFR1 fR hfR hfj0
    let Aavg : C(O.Space, ℝ) → ℕ → X → ℝ := fun G N x =>
      cesaro N (fun n : ℕ => G (O.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x))
    have hA_m : ∀ (G : C(O.Space, ℝ)) (N : ℕ), Measurable (Aavg G N) := fun G N => by
      unfold Aavg cesaro
      exact measurable_const.mul (Finset.measurable_fun_sum _ fun n _ =>
        measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
          (hfR i).1.comp (measurable_intIter T _)))
    -- Core claim: for every `1`-bounded `G ∈ C(O.Space, ℝ)` and `η > 0`, `{limsup Aavg G N > 2η}` has measure `0`.
    have hno_pos : ∀ (G : C(O.Space, ℝ)), (∀ w, |G w| ≤ 1) → ∀ (η : ℝ), 0 < η →
        μ {x : X | ∀ N₀ : ℕ, ∃ N ≥ N₀, 2 * η < Aavg G N x} = 0 := by
      intro G hG1 η hη
      let E : Set X := {x : X | ∀ N₀ : ℕ, ∃ N ≥ N₀, 2 * η < Aavg G N x}
      have hE_m : MeasurableSet E := by
        have hE_eq : E = ⋂ N₀ : ℕ, ⋃ (N : ℕ) (_ : N₀ ≤ N), {x : X | 2 * η < Aavg G N x} := by
          ext x; simp [E]
        rw [hE_eq]
        exact MeasurableSet.iInter fun N₀ => MeasurableSet.iUnion fun N =>
          MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (hA_m G N)
      by_contra hE_ne0
      have hE_pos : 0 < (μ E).toReal :=
        ENNReal.toReal_pos hE_ne0 (measure_ne_top μ E)
      -- Substep 1a: `L^1` (from `L^2` via `prop_4_1_part2`) convergence `∫ |Aavg G N| ∂μ → 0`.
      have hL1_zero : Tendsto (fun N : ℕ => ∫ x, |Aavg G N x| ∂μ) atTop (𝓝 0) := by
        obtain ⟨C₂, _, hC₂⟩ := prop_4_1_part2 hPub K hK b hb hb0
        let fC : Fin K → X → ℂ := fun i x => (fR i x : ℂ)
        have hfC : ∀ i, Measurable (fC i) ∧ ∀ x, ‖fC i x‖ ≤ 1 := fun i =>
          ⟨Complex.continuous_ofReal.measurable.comp (hfR i).1, fun x => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact (hfR i).2 x⟩
        have hfjC_top : MemLp (fC j) ⊤ μ := memLp_top_of_bound (hfC j).1.aestronglyMeasurable 1
          (ae_of_all _ fun x => (hfC j).2 x)
        have hfjC_D : μ[fC j | D.ms] =ᵐ[μ] 0 := by
          filter_upwards [condExp_ofReal_eq μ D (fR j) (wdr_integrable_of_abs_le μ (fR j) (hfR j).1 1 (hfR j).2),
            hfj0] with x hx1 hx2
          rw [hx1, hx2]; simp
        have hfjC_Zinf : μ[fC j | hostKraInfFactor μ T] =ᵐ[μ] 0 :=
          hPub.hk05_zinf_le_distal X μ T hT D hD (fC j) hfjC_top hfjC_D
        have hfjC_ZK : μ[fC j | hostKraFactor μ T K] =ᵐ[μ] 0 := by
          have hle : hostKraFactor μ T K ≤ hostKraInfFactor μ T := le_iSup (hostKraFactor μ T) K
          have h1 := condExp_condExp_of_le hle (hostKraInfFactor_le μ T) (μ := μ) (f := fC j)
          have h2 : μ[μ[fC j | hostKraInfFactor μ T] | hostKraFactor μ T K] =ᵐ[μ] 0 :=
            (condExp_congr_ae hfjC_Zinf).trans (by rw [condExp_zero])
          exact h1.symm.trans h2
        have hunif0 : uniformityPower μ (intIter T) (K + 1) (fC j) = 0 :=
          (hPub.hk05_display42 X μ T hT.toMeasurePreserving K (fC j) hfjC_top).mpr hfjC_ZK
        have hlim_le := hC₂ X μ T hT.toMeasurePreserving (fun n => (G (O.point n) : ℂ))
          (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hG1 _) fC hfC j
        have hrpow0 : (uniformityPower μ (intIter T) (K + 1) (fC j)) ^
            ((2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) = 0 := by
          rw [hunif0, Real.zero_rpow (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
        rw [hrpow0, mul_zero] at hlim_le
        have hA_eqC : ∀ N x, cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x)) =
            ((Aavg G N x : ℝ) : ℂ) := fun N x => by
          unfold Aavg cesaro
          push_cast
          rfl
        have hAC_sm : ∀ N, AEStronglyMeasurable (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) μ := fun N => by
          simp_rw [hA_eqC]; exact (Complex.continuous_ofReal.measurable.comp (hA_m G N)).aestronglyMeasurable
        have hAC_bd : ∀ N x, ‖cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))‖ ≤ 1 :=
          fun N x => by
            rw [hA_eqC, Complex.norm_real, Real.norm_eq_abs]
            exact abs_cesaro_le N _ 1 zero_le_one fun n => by
              rw [abs_mul]
              have hp : |∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := by
                simpa using (abs_prod_le_pow Finset.univ (fun i => fR i (intIter T (b i * n) x)) 1
                  le_rfl (fun i => (hfR i).2 _))
              exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
        have hL2_le1 : ∀ N, (eLpNorm (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ).toReal ≤ 1 := by
          intro N
          have hle_top : eLpNorm (fun x =>
              cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ ≤ 1 :=
            (eLpNorm_le_of_ae_bound (hAC_sm N) (C := 1) (ae_of_all _ (hAC_bd N))).trans (by simp)
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_top
        have hL2_zero : Tendsto (fun N : ℕ => (eLpNorm (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ).toReal)
            atTop (𝓝 0) := by
          have hbd_le : Filter.IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (eLpNorm (fun x =>
              cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ).toReal) :=
            Filter.isBoundedUnder_of ⟨1, hL2_le1⟩
          have hbd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => (eLpNorm (fun x =>
              cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ).toReal) :=
            Filter.isBoundedUnder_of ⟨0, fun _ => ENNReal.toReal_nonneg⟩
          have h0_le_liminf : (0 : ℝ) ≤ liminf (fun N : ℕ => (eLpNorm (fun x =>
              cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ).toReal) atTop :=
            le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop (fun N => hL2_le1 N))
              (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          exact tendsto_of_le_liminf_of_limsup_le h0_le_liminf hlim_le hbd_le hbd_ge
        refine squeeze_zero (fun N => integral_nonneg fun x => abs_nonneg _) (fun N => ?_) hL2_zero
        have hL1_eq : ∫ x, |Aavg G N x| ∂μ = (eLpNorm (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          · have hint : Integrable (fun x => |Aavg G N x|) μ :=
              wdr_integrable_of_abs_le μ _ (hA_m G N).abs 1 fun x => by
                rw [abs_abs]
                exact abs_cesaro_le N _ 1 zero_le_one fun n => by
                  rw [abs_mul]
                  have hp : |∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := by
                    simpa using (abs_prod_le_pow Finset.univ (fun i => fR i (intIter T (b i * n) x)) 1
                      le_rfl (fun i => (hfR i).2 _))
                  exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hint.aestronglyMeasurable]
            congr 1
            refine lintegral_congr fun x => ?_
            rw [hA_eqC, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          · exact hAC_sm N
        rw [hL1_eq]
        have h12 : eLpNorm (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 1 μ ≤
            eLpNorm (fun x =>
              cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have h2_ne_top : eLpNorm (fun x =>
            cesaro N (fun n : ℕ => (G (O.point n) : ℂ) * ∏ i : Fin K, fC i (intIter T (b i * n) x))) 2 μ ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            ((eLpNorm_le_of_ae_bound (hAC_sm N) (C := 1) (ae_of_all _ (hAC_bd N))).trans (by simp))
        exact ENNReal.toReal_mono h2_ne_top h12
      -- Substep 1b: Dyadic grid good selector `L`.
      let M₀ : ℕ := Nat.ceil (4 / η) + 1
      have hM₀_pos : 0 < M₀ := Nat.succ_pos _
      have hM₀_gt : 4 / η < (M₀ : ℝ) := by
        dsimp only [M₀]; push_cast; linarith [Nat.le_ceil (4 / η)]
      let ℓ_min : ℕ := M₀
      have h2_lmin : M₀ ≤ 2 ^ ℓ_min := Nat.le_of_lt (Nat.lt_two_pow_self (n := M₀))
      let inGrid : ℕ → Prop := fun N => ∃ (k : ℕ) (r : Fin M₀), N = 2 ^ k + (2 ^ k * r.val) / M₀
      have hround : ∀ (ℓ : ℕ) (x : X), x ∈ E → ∃ N : ℕ, 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x := by
        intro ℓ x hxE
        obtain ⟨N, hN_ge, hAN⟩ := hxE (2 ^ (ℓ + ℓ_min))
        have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hN_ge
        let k : ℕ := Nat.log 2 N
        have hk_lo : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
        have hk_hi : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
        have h2k_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
        have h2k_ge : 2 ^ (ℓ + ℓ_min) ≤ 2 ^ k := by
          have hk_ge : ℓ + ℓ_min ≤ k := (Nat.le_log_iff_pow_le (by decide) hN_pos.ne').mpr hN_ge
          exact Nat.pow_le_pow_right (by decide) hk_ge
        let r_nat : ℕ := ((N - 2 ^ k) * M₀) / 2 ^ k
        have hr_lt : r_nat < M₀ := by
          rw [Nat.div_lt_iff_lt_mul h2k_pos]
          have hsub : N - 2 ^ k < 2 ^ k := by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
            omega
          rw [mul_comm M₀ (2 ^ k)]
          exact Nat.mul_lt_mul_of_pos_right hsub hM₀_pos
        let N' : ℕ := 2 ^ k + (2 ^ k * r_nat) / M₀
        have hN'_ge : 2 ^ (ℓ + ℓ_min) ≤ N' := h2k_ge.trans (Nat.le_add_right _ _)
        have hN'_le : N' ≤ N := by
          have h1 : 2 ^ k * r_nat ≤ (N - 2 ^ k) * M₀ := by
            dsimp only [r_nat]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
          have h2 : (2 ^ k * r_nat) / M₀ ≤ N - 2 ^ k :=
            Nat.div_le_of_le_mul (by linarith : 2 ^ k * r_nat ≤ M₀ * (N - 2 ^ k))
          omega
        have hN'_gap : N - N' ≤ N / M₀ + 1 := by
          have hmod : (N - 2 ^ k) * M₀ < 2 ^ k * (r_nat + 1) := by
            have hdm := Nat.div_add_mod ((N - 2 ^ k) * M₀) (2 ^ k)
            have hlt := Nat.mod_lt ((N - 2 ^ k) * M₀) h2k_pos
            change 2 ^ k * r_nat + ((N - 2 ^ k) * M₀) % 2 ^ k = (N - 2 ^ k) * M₀ at hdm
            nlinarith
          have h1 : (N - 2 ^ k) * M₀ ≤ 2 ^ k * r_nat + 2 ^ k := by
            rw [mul_add, mul_one] at hmod; exact Nat.le_of_lt hmod
          have h2 : N - 2 ^ k ≤ (2 ^ k * r_nat) / M₀ + (2 ^ k) / M₀ + 1 := by
            have hd1 := Nat.div_add_mod (2 ^ k * r_nat) M₀
            have hd2 := Nat.div_add_mod (2 ^ k) M₀
            have hm1 := Nat.mod_lt (2 ^ k * r_nat) hM₀_pos
            have hm2 := Nat.mod_lt (2 ^ k) hM₀_pos
            nlinarith
          have h3 : 2 ^ k / M₀ ≤ N / M₀ := Nat.div_le_div_right hk_lo
          omega
        have h1_N' : 1 ≤ N' := (Nat.one_le_pow _ 2 (by decide)).trans hN'_ge
        have ha1 : ∀ n : ℕ, |G (O.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := fun n => by
          rw [abs_mul]
          have hp : |∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := by
            simpa using (abs_prod_le_pow Finset.univ (fun i => fR i (intIter T (b i * n) x)) 1
              le_rfl (fun i => (hfR i).2 _))
          exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
        have hdiff := abs_cesaro_sub_cesaro_le N' N h1_N' hN'_le _ ha1
        have hN_ge_M₀ : M₀ ≤ N :=
          h2_lmin.trans ((Nat.pow_le_pow_right (by decide) (Nat.le_add_left ℓ_min ℓ)).trans hN_ge)
        have hgap_lt : 2 * ((N - N' : ℕ) : ℝ) / (N : ℝ) < η := by
          have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
          have hM₀r_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
          have hNM : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_M₀
          have hdiv_le : ((N / M₀ : ℕ) : ℝ) ≤ (N : ℝ) / (M₀ : ℝ) := by
            rw [le_div_iff₀ hM₀r_pos]
            exact_mod_cast Nat.div_mul_le_self N M₀
          have hnum : ((N - N' : ℕ) : ℝ) ≤ (N : ℝ) / (M₀ : ℝ) + 1 := by
            have h1 : ((N - N' : ℕ) : ℝ) ≤ ((N / M₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hN'_gap
            linarith
          have hstep1 : 2 * ((N - N' : ℕ) : ℝ) / (N : ℝ) ≤ 2 / (M₀ : ℝ) + 2 / (N : ℝ) := by
            calc 2 * ((N - N' : ℕ) : ℝ) / (N : ℝ)
                  ≤ 2 * ((N : ℝ) / (M₀ : ℝ) + 1) / (N : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) hNr_pos.le
              _ = 2 / (M₀ : ℝ) + 2 / (N : ℝ) := by field_simp [hNr_pos.ne', hM₀r_pos.ne']
          have hstep2 : 2 / (N : ℝ) ≤ 2 / (M₀ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hM₀r_pos hNM
          have hstep3 : 4 / (M₀ : ℝ) < η := (div_lt_iff₀ hM₀r_pos).mpr (by linarith [(div_lt_iff₀ hη).mp hM₀_gt])
          have h22 : 2 / (M₀ : ℝ) + 2 / (M₀ : ℝ) = 4 / (M₀ : ℝ) := by ring
          linarith
        have hAN' : η < Aavg G N' x := by
          have h1 : Aavg G N x - Aavg G N' x ≤ 2 * ((N - N' : ℕ) : ℝ) / (N : ℝ) := by
            have hd := (abs_sub_le_iff.mp hdiff).2
            simpa [Aavg] using hd
          linarith
        exact ⟨N', hN'_ge, ⟨k, ⟨r_nat, hr_lt⟩, rfl⟩, hAN'⟩
      let L : ℕ → X → ℕ := fun ℓ x =>
        if h : ∃ N : ℕ, 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x then Nat.find h else 2 ^ (ℓ + ℓ_min)
      have hL_good : IsGoodSelector L := by
        refine ⟨fun ℓ => ⟨?_, fun x => ?_⟩, ?_, ?_⟩
        · -- Measurability of `L ℓ : X → ℕ` (discrete codomain).
          have hpre : ∀ n : ℕ, MeasurableSet (L ℓ ⁻¹' {n}) := by
            intro n
            let P : ℕ → Set X := fun N => {x : X | 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x}
            have hP_m : ∀ N, MeasurableSet (P N) := fun N => by
              by_cases h : 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N
              · have heq : P N = {x : X | η < Aavg G N x} := by ext x; simp [P, h]
                rw [heq]; exact measurableSet_lt measurable_const (hA_m G N)
              · have heq : P N = ∅ := by ext x; simp [P]; exact fun h1 h2 => False.elim (h ⟨h1, h2⟩)
                rw [heq]; exact MeasurableSet.empty
            let S_hit : Set X := P n ∩ ⋂ m < n, (P m)ᶜ
            have hShit_m : MeasurableSet S_hit :=
              (hP_m n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hP_m m).compl)
            by_cases hn : n = 2 ^ (ℓ + ℓ_min)
            · have heq : L ℓ ⁻¹' {n} = S_hit ∪ (⋂ m : ℕ, (P m)ᶜ) := by
                ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
                  Set.mem_iInter, Set.mem_compl_iff, S_hit, P, L]
                by_cases hex : ∃ N, 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x
                · simp only [hex, ↓reduceDIte]
                  constructor
                  · intro hfind; left
                    refine ⟨hfind ▸ Nat.find_spec hex, fun m hm => Nat.find_min hex (hfind.symm ▸ hm)⟩
                  · rintro (⟨hPn, hmin⟩ | hnone)
                    · exact le_antisymm (Nat.find_min' hex hPn) (by
                        by_contra hlt; exact hmin (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex))
                    · obtain ⟨m, hm⟩ := hex; exact absurd hm (hnone m)
                · simp only [hex, ↓reduceDIte, hn]
                  exact ⟨fun _ => Or.inr fun m hm => hex ⟨m, hm⟩, fun _ => trivial⟩
              rw [heq]
              exact hShit_m.union (MeasurableSet.iInter fun m => (hP_m m).compl)
            · have heq : L ℓ ⁻¹' {n} = S_hit := by
                ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
                  Set.mem_iInter, Set.mem_compl_iff, S_hit, P, L]
                by_cases hex : ∃ N, 2 ^ (ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x
                · simp only [hex, ↓reduceDIte]
                  constructor
                  · intro hfind
                    exact ⟨hfind ▸ Nat.find_spec hex, fun m hm => Nat.find_min hex (hfind.symm ▸ hm)⟩
                  · rintro ⟨hPn, hmin⟩
                    exact le_antisymm (Nat.find_min' hex hPn) (by
                      by_contra hlt; exact hmin (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex))
                · simp only [hex, ↓reduceDIte, Ne.symm hn]
                  exact ⟨fun h => False.elim h, fun hPn => absurd ⟨n, hPn.1⟩ hex⟩
              rw [heq]; exact hShit_m
          intro s _
          have hs : L ℓ ⁻¹' s = ⋃ n ∈ s, L ℓ ⁻¹' {n} := by ext x; simp
          rw [hs]
          exact MeasurableSet.biUnion (Set.to_countable s) fun n _ => hpre n
        · dsimp only [L]
          split_ifs with h
          · exact (Nat.one_le_pow _ 2 (by decide)).trans (Nat.find_spec h).1
          · exact Nat.one_le_pow _ 2 (by decide)
        · intro N₀
          refine ⟨N₀, fun ℓ hℓ x => ?_⟩
          have hpow : N₀ ≤ 2 ^ (ℓ + ℓ_min) :=
            hℓ.trans ((Nat.le_add_right ℓ ℓ_min).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
          dsimp only [L]
          split_ifs with h
          · exact hpow.trans (Nat.find_spec h).1
          · exact hpow
        · refine ⟨M₀ + 1, fun ℓ k => ?_⟩
          let band : Set ℕ := {N : ℕ | (∃ x, L ℓ x = N) ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1)}
          let img : Set ℕ := (fun r : Fin M₀ => 2 ^ k + (2 ^ k * r.val) / M₀) '' Set.univ
          have hsub : band ⊆ ({2 ^ (ℓ + ℓ_min)} : Set ℕ) ∪ img := by
            rintro N ⟨⟨x, hx⟩, hlo, hhi⟩
            dsimp only [L] at hx
            by_cases hex : ∃ N', 2 ^ (ℓ + ℓ_min) ≤ N' ∧ inGrid N' ∧ η < Aavg G N' x
            · simp only [hex, ↓reduceDIte] at hx
              right
              have hspec := Nat.find_spec hex
              rw [hx] at hspec
              obtain ⟨k', r', hr'⟩ := hspec.2.1
              have hk'_eq : k' = k := by
                have hdiv_lt : (2 ^ k' * r'.val) / M₀ < 2 ^ k' := by
                  rw [Nat.div_lt_iff_lt_mul hM₀_pos]
                  exact Nat.mul_lt_mul_of_pos_left r'.isLt (Nat.pos_of_ne_zero (by positivity))
                have h1 : 2 ^ k' ≤ N := hr' ▸ Nat.le_add_right _ _
                have h2 : N < 2 ^ (k' + 1) := by
                  rw [hr', Nat.pow_succ, mul_two]
                  exact Nat.add_lt_add_left hdiv_lt _
                have hle1 : k' ≤ k := by
                  by_contra hlt; have hk1 : k + 1 ≤ k' := not_le.mp hlt
                  have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) hk1
                  omega
                have hle2 : k ≤ k' := by
                  by_contra hlt; have hk1 : k' + 1 ≤ k := not_le.mp hlt
                  have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
                  omega
                omega
              subst hk'_eq
              exact ⟨r', Set.mem_univ _, hr'.symm⟩
            · simp only [hex, ↓reduceDIte] at hx
              exact Or.inl hx.symm
          have himg_fin : img.Finite := Set.finite_univ.image _
          calc Set.ncard band ≤ Set.ncard (({2 ^ (ℓ + ℓ_min)} : Set ℕ) ∪ img) :=
                Set.ncard_le_ncard hsub ((Set.finite_singleton _).union himg_fin)
            _ ≤ Set.ncard ({2 ^ (ℓ + ℓ_min)} : Set ℕ) + Set.ncard img := Set.ncard_union_le _ _
            _ ≤ 1 + Set.ncard (Set.univ : Set (Fin M₀)) := by
                rw [Set.ncard_singleton]; exact Nat.add_le_add_left (Set.ncard_image_le Set.finite_univ) 1
            _ = M₀ + 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
      -- Substep 1c: Trivial `AuxSystem` `A₀` (`p = 0`) and initial `SelLawData` `S₀` over `O.prog 1 0`.
      let A₀ : AuxSystem :=
        { Y := X
          m := μ
          S := T
          hS := hT.toMeasurePreserving
          P := D
          hP_distal := hD.1
          p := 0
          X := fun _ => X
          μ := fun _ => μ
          T := fun _ => T
          hT_erg := fun _ => hT
          D := fun _ => D
          hD_max := fun _ => hD
          q := fun _ => 1
          hq := fun _ => one_ne_zero
          x := fun _ => id
          hx_mp := fun _ => MeasurePreserving.id μ
          hx_eq := fun _ y => (intIter_one T y).symm
          hD_le_P := fun _ => le_of_eq MeasurableSpace.comap_id
          hlaw0 := fun f _ _ => ae_of_all _ fun _ => rfl
          hlaw1 := fun _ _ => by
            simp only [Finset.univ_eq_empty, Finset.prod_empty, condExp_const D.le (1 : ℝ)]
            exact ae_eq_refl _
          hlaw0γ := fun γ => Fin.elim0 γ
          C_Y := 1
          hCY_pos := zero_lt_one
          hdom := fun γ => Fin.elim0 γ }
      let O1 := O.prog 1 0
      have hO1 : AdmissibleOrbit O1 := admissibleOrbit_prog O hO 1 zero_lt_one 0
      obtain ⟨lam₀, hlam₀_prob, sub₀, hsub₀, hR₀, hev₀, hslot₀, hWslot₀, htwo₀⟩ :=
        lem_3_4_sel_exist hPub O1 hO1 A₀ hK b hb hb0 L hL_good
      let S₀ : SelLawData O K b :=
        { d := 1
          hd := zero_lt_one
          t := 0
          A := A₀
          L := L
          hL := hL_good
          lam := lam₀
          prob := hlam₀_prob
          sub := sub₀
          hsub := hsub₀
          hR := hR₀
          hev := hev₀
          hslot := hslot₀
          hWslot := hWslot₀
          htwo := htwo₀ }
      have hO1_pt : ∀ n : ℕ, O1.point n = O.point n := fun n => by
        dsimp only [O1]; rw [O.prog_point]; congr 1; ring
      let G1 : C(O1.Space, ℝ) := G
      have hlim_pos : 0 < ∫ p, G1 p.1 * ∏ i : Fin K, fR i (p.2 i) ∂lam₀ := by
        have hev := hev₀ G1 fR (fun i => ⟨(hfR i).1, 1, (hfR i).2⟩)
        have hseq_eq : ∀ ℓ, ∫ y : X, cesaro (L (sub₀ ℓ) (A₀.x 0 y)) (fun n : ℕ =>
              G1 (O1.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) y)) ∂μ =
            ∫ x : X, Aavg G (L (sub₀ ℓ) x) x ∂μ := fun ℓ => by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change cesaro (L (sub₀ ℓ) x) (fun n : ℕ => G (O1.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x)) =
            cesaro (L (sub₀ ℓ) x) (fun n : ℕ => G (O.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x))
          simp_rw [hO1_pt]
        have hev : Tendsto (fun ℓ => ∫ x : X, Aavg G (L (sub₀ ℓ) x) x ∂μ)
            atTop (𝓝 (∫ p, G1 p.1 * ∏ i : Fin K, fR i (p.2 i) ∂lam₀)) := by
          convert hev using 1; funext ℓ; exact (hseq_eq ℓ).symm
        have hlower : ∀ ℓ, η * (μ E).toReal - ∫ x, |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x| ∂μ ≤
            ∫ x, Aavg G (L (sub₀ ℓ) x) x ∂μ := fun ℓ => by
          have hi_L : Integrable (fun x => Aavg G (L (sub₀ ℓ) x) x) μ :=
            wdr_integrable_of_abs_le μ _ (measurable_cesaro_sel
              (fun n x => G (O.point n) * ∏ i : Fin K, fR i (intIter T (b i * n) x))
              (fun n => measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
                (hfR i).1.comp (measurable_intIter T _)))
              (L (sub₀ ℓ)) (hL_good.1 (sub₀ ℓ)).1) 1 fun x =>
                abs_cesaro_le _ _ 1 zero_le_one fun n => by
                  rw [abs_mul]
                  have hp : |∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := by
                    simpa using (abs_prod_le_pow Finset.univ (fun i => fR i (intIter T (b i * n) x)) 1
                      le_rfl (fun i => (hfR i).2 _))
                  exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
          have hi_abs : Integrable (fun x => |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x|) μ :=
            wdr_integrable_of_abs_le μ _ (hA_m G _).abs 1 fun x => by
              rw [abs_abs]
              exact abs_cesaro_le _ _ 1 zero_le_one fun n => by
                rw [abs_mul]
                have hp : |∏ i : Fin K, fR i (intIter T (b i * n) x)| ≤ 1 := by
                  simpa using (abs_prod_le_pow Finset.univ (fun i => fR i (intIter T (b i * n) x)) 1
                    le_rfl (fun i => (hfR i).2 _))
                exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)
          have hpt : ∀ x, E.indicator (fun _ => η) x - |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x| ≤
              Aavg G (L (sub₀ ℓ) x) x := fun x => by
            by_cases hx : x ∈ E
            · rw [Set.indicator_of_mem hx]
              have hex := hround (sub₀ ℓ) x hx
              have hgt : η < Aavg G (L (sub₀ ℓ) x) x := by
                dsimp only [L]; rw [dif_pos hex]; exact (Nat.find_spec hex).2.2
              linarith [abs_nonneg (Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x)]
            · rw [Set.indicator_of_notMem hx, zero_sub]
              dsimp only [L]
              by_cases hex : ∃ N, 2 ^ (sub₀ ℓ + ℓ_min) ≤ N ∧ inGrid N ∧ η < Aavg G N x
              · rw [dif_pos hex]
                linarith [(Nat.find_spec hex).2.2, abs_nonneg (Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x)]
              · rw [dif_neg hex]
                linarith [neg_abs_le (Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x)]
          have hI_ind : ∫ x, E.indicator (fun _ => η) x ∂μ = η * (μ E).toReal := by
            rw [integral_indicator hE_m, setIntegral_const, smul_eq_mul, mul_comm]; rfl
          calc η * (μ E).toReal - ∫ x, |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x| ∂μ
                = ∫ x, (E.indicator (fun _ => η) x - |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x|) ∂μ := by
                  rw [integral_sub ((integrable_const η).indicator hE_m) hi_abs, hI_ind]
            _ ≤ ∫ x, Aavg G (L (sub₀ ℓ) x) x ∂μ :=
                  integral_mono (((integrable_const η).indicator hE_m).sub hi_abs) hi_L hpt
        have hlim_lower : Tendsto (fun ℓ => η * (μ E).toReal - ∫ x, |Aavg G (2 ^ (sub₀ ℓ + ℓ_min)) x| ∂μ)
            atTop (𝓝 (η * (μ E).toReal)) := by
          have hsub_pow : Tendsto (fun ℓ => 2 ^ (sub₀ ℓ + ℓ_min)) atTop atTop :=
            Filter.tendsto_atTop_mono (fun ℓ => (Nat.le_add_right (sub₀ ℓ) ℓ_min).trans
              (Nat.le_of_lt Nat.lt_two_pow_self)) hsub₀.tendsto_atTop
          have h0 := hL1_zero.comp hsub_pow
          simpa using tendsto_const_nhds.sub h0
        have hge : η * (μ E).toReal ≤ ∫ p, G p.1 * ∏ i : Fin K, fR i (p.2 i) ∂lam₀ :=
          le_of_tendsto_of_tendsto hlim_lower hev (Filter.Eventually.of_forall hlower)
        exact lt_of_lt_of_le (mul_pos hη hE_pos) hge
      -- Substep 1d: Expand `fR i = c i + 2 * g i` (for `i ≠ j`) to obtain an initial `HasCorr O K b k r`.
      let c : Fin K → X → ℝ := fun i x => max (-1) (min 1 (μ[fR i | D.ms] x))
      let g : Fin K → X → ℝ := fun i x => if i = j then fR j x else (1 / 2 : ℝ) * (fR i x - c i x)
      have hc_m : ∀ i, Measurable[D.ms] (c i) := fun i =>
        measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
      have hc_1 : ∀ i x, |c i x| ≤ 1 := fun i x => abs_clamp_le _ _ zero_le_one
      have hc_ae : ∀ i, c i =ᵐ[μ] μ[fR i | D.ms] := fun i => by
        filter_upwards [condExp_abs_le_ae μ D (fR i) (hfR i).1 1 (hfR i).2] with x hx
        have hle := abs_le.mp hx; simp [c, min_eq_right hle.2, max_eq_right hle.1]
      have hg_m : ∀ i, Measurable (g i) := fun i => by
        by_cases h : i = j
        · simp only [g, h, ↓reduceIte]; exact (hfR j).1
        · simp only [g, h, ↓reduceIte]; exact measurable_const.mul ((hfR i).1.sub ((hc_m i).mono D.le le_rfl))
      have hg_1 : ∀ i x, |g i x| ≤ 1 := fun i x => by
        by_cases h : i = j
        · simp only [g, h, ↓reduceIte]; exact (hfR j).2 x
        · simp only [g, h, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [abs_sub (fR i x) (c i x), (hfR i).2 x, hc_1 i x]
      have hg_cent : ∀ i, μ[g i | D.ms] =ᵐ[μ] 0 := fun i => by
        by_cases h : i = j
        · subst h; simpa [g] using hfj0
        · have hge : g i = (1 / 2 : ℝ) • (fR i - c i) := funext fun x => by simp [g, h]
          rw [hge]
          have h1 := condExp_smul (1 / 2 : ℝ) (fR i - c i) D.ms (μ := μ)
          have h2 := condExp_sub (wdr_integrable_of_abs_le μ (fR i) (hfR i).1 1 (hfR i).2)
            (wdr_integrable_of_abs_le μ (c i) ((hc_m i).mono D.le le_rfl) 1 (hc_1 i)) D.ms
          have h3 : μ[c i | D.ms] = c i := condExp_of_stronglyMeasurable D.le (hc_m i).stronglyMeasurable
            (wdr_integrable_of_abs_le μ (c i) ((hc_m i).mono D.le le_rfl) 1 (hc_1 i))
          filter_upwards [h1, h2, hc_ae i] with x hx1 hx2 hxc
          rw [hx1]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hx2]; dsimp only [Pi.sub_apply]
          rw [h3, hxc, sub_self, mul_zero]; rfl
      have hterm_ex : ∃ J' ∈ (Finset.univ.erase j).powerset,
          ∫ p, G1 p.1 * ∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)) ∂lam₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hexpand : ∀ p : O1.Space × (Fin K → A₀.Y),
            G1 p.1 * ∏ i : Fin K, fR i (p.2 i) =
              ∑ J' ∈ (Finset.univ.erase j).powerset,
                (2 : ℝ) ^ J'.card * (G1 p.1 * ∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i))) := by
          intro p
          rw [← Finset.mul_prod_erase Finset.univ (fun i => fR i (p.2 i)) (Finset.mem_univ j)]
          have hprod_off : ∏ i ∈ Finset.univ.erase j, fR i (p.2 i) =
              ∏ i ∈ Finset.univ.erase j, ((2 : ℝ) * g i (p.2 i) + c i (p.2 i)) :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              dsimp only [g]; simp only [hne, ↓reduceIte]; ring
          rw [hprod_off, Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J' hJ'p => ?_
          have hJ'sub : J' ⊆ Finset.univ.erase j := Finset.mem_powerset.mp hJ'p
          have hsplit : (∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i))) =
              fR j (p.2 j) * (∏ i ∈ J', g i (p.2 i)) * (∏ i ∈ (Finset.univ.erase j) \ J', c i (p.2 i)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← Finset.prod_sdiff hJ'sub]
            have h1 : (if j ∈ insert j J' then g j (p.2 j) else c j (p.2 j)) = fR j (p.2 j) := by
              simp [g]
            have h2 : ∏ i ∈ J', (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)) =
                ∏ i ∈ J', g i (p.2 i) :=
              Finset.prod_congr rfl fun i hi => by simp [Finset.mem_insert_of_mem hi]
            have h3 : ∏ i ∈ (Finset.univ.erase j) \ J', (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)) =
                ∏ i ∈ (Finset.univ.erase j) \ J', c i (p.2 i) :=
              Finset.prod_congr rfl fun i hi => by
                have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1).1
                have hni : i ∉ J' := (Finset.mem_sdiff.mp hi).2
                simp [hne, hni]
            rw [h1, h2, h3]; ring
          rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const]; ring
        have hzero : ∫ p, G1 p.1 * ∏ i : Fin K, fR i (p.2 i) ∂lam₀ = 0 := by
          simp_rw [hexpand]
          have hi : ∀ J' ∈ (Finset.univ.erase j).powerset,
              Integrable (fun p : O1.Space × (Fin K → A₀.Y) =>
                (2 : ℝ) ^ J'.card * (G1 p.1 * ∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i))))
                lam₀ := fun J' _ =>
            (wdr_integrable_of_abs_le lam₀ (fun p : O1.Space × (Fin K → A₀.Y) =>
                G1 p.1 * ∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)))
              ((G1.continuous.measurable.comp measurable_fst).mul
                (Finset.measurable_fun_prod _ fun i _ => by
                  by_cases h : i ∈ insert j J'
                  · simp only [h, ↓reduceIte]; exact (hg_m i).comp ((measurable_pi_apply i).comp measurable_snd)
                  · simp only [h, ↓reduceIte]; exact ((hc_m i).mono D.le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)))
              1 fun p => by
                rw [abs_mul]
                have hp : |∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i))| ≤ 1 := by
                  simpa using (abs_prod_le_pow Finset.univ
                    (fun i => if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)) 1 le_rfl fun i => by
                      split_ifs
                      · exact hg_1 i _
                      · exact hc_1 i _)
                exact (mul_le_mul (hG1 _) hp (abs_nonneg _) zero_le_one).trans (by norm_num)).const_mul _
          rw [integral_finsetSum _ hi]
          refine Finset.sum_eq_zero fun J' hJ' => ?_
          rw [integral_const_mul, hall J' hJ', mul_zero]
        linarith [hlim_pos]
      obtain ⟨J', _, hJ'_ne⟩ := hterm_ex
      have hex_k : ∃ k : ℕ, ∃ r : ℕ, HasCorr O K b k r := by
        let J₀ := insert j J'
        let Fi₀ : Fin K → A₀.Y → ℝ := fun i => if i ∈ J₀ then g i else c i
        have hJ'_ne' : ∫ p, G1 p.1 * ∏ i : Fin K, Fi₀ i (p.2 i) ∂S₀.lam ≠ 0 := by
          have heq : (fun p : O1.Space × (Fin K → A₀.Y) => G1 p.1 * ∏ i : Fin K, Fi₀ i (p.2 i)) =
              fun p => G1 p.1 * ∏ i : Fin K, (if i ∈ insert j J' then g i (p.2 i) else c i (p.2 i)) :=
            funext fun p => congrArg (G1 p.1 * ·) (Finset.prod_congr rfl fun i _ => by
              dsimp only [Fi₀, J₀]; split_ifs <;> rfl)
          change ∫ p, G1 p.1 * ∏ i : Fin K, Fi₀ i (p.2 i) ∂lam₀ ≠ 0
          rw [heq]; exact hJ'_ne
        refine ⟨J₀.card, 0, Finset.card_pos.mpr ⟨j, Finset.mem_insert_self j J'⟩, S₀, J₀, fun _ => false,
          G1, Fi₀, rfl, by simp, hG1, fun i => ?_, hJ'_ne'⟩
        by_cases hi : i ∈ J₀
        · simp only [Fi₀, hi, ↓reduceIte]
          have htop : (A₀.roleSigma false).ms = A₀.mY := by
            change D.ms ⊔ MeasurableSpace.comap id A₀.mY = A₀.mY
            rw [MeasurableSpace.comap_id, sup_eq_right.mpr D.le]
          exact ⟨hg_1 i, by rw [htop]; exact hg_m i, hg_cent i⟩
        · simp only [Fi₀, hi, ↓reduceIte]; exact ⟨hc_1 i, hc_m i⟩
      -- Substep 1e: Extremal descent (`k` minimal, then `r` maximal) → contradiction!
      let k := Nat.find hex_k
      have hk_ex : ∃ r : ℕ, HasCorr O K b k r := Nat.find_spec hex_k
      have hmin_k : ∀ k' < k, ∀ r', ¬ HasCorr O K b k' r' := fun k' hk' r' hc =>
        Nat.find_min hex_k hk' ⟨r', hc⟩
      have hr_le_k : ∀ r', HasCorr O K b k r' → r' ≤ k := by
        rintro r' ⟨_, _, J₁, e₁, _, _, hJ1k, hJ1r, _, _, _⟩
        rw [← hJ1r, ← hJ1k]; exact Finset.card_le_card (Finset.filter_subset _ J₁)
      let Sr : Finset ℕ := (Finset.range (k + 1)).filter (fun r' => HasCorr O K b k r')
      have hSr_ne : Sr.Nonempty := by
        obtain ⟨r₀, hr₀⟩ := hk_ex
        exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le_k r₀ hr₀)), hr₀⟩⟩
      let r := Sr.max' hSr_ne
      have hr_corr : HasCorr O K b k r := (Finset.mem_filter.mp (Finset.max'_mem Sr hSr_ne)).2
      have hmax_r : ∀ r' > r, ¬ HasCorr O K b k r' := fun r' hr' hc => by
        have hmem : r' ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le_k r' hc)), hc⟩
        exact not_le_of_gt hr' (Finset.le_max' Sr r' hmem)
      have hk1 : 1 ≤ k := hr_corr.1
      have hk_ne1 : k ≠ 1 := fun h1 => hasCorr_not_k_eq_one hPub O hO b hb0 r (h1 ▸ hr_corr)
      have hk2 : 2 ≤ k := by omega
      have hr_ne_k : r ≠ k := fun hrk => hasCorr_not_r_eq_k hPub O hO hK b hb hb0 k (hrk ▸ hr_corr)
      have hrk : r < k := lt_of_le_of_ne (hr_le_k r hr_corr) hr_ne_k
      exact hasCorr_step_r_succ hPub O hO hK b hb hb0 k r hk2 hrk hmin_k hmax_r hr_corr
    -- Deduce a.e. convergence to `0` from `hno_pos` on `FR` and `-FR` along `η = 1 / (2 * (q + 1))`.
    have hpos_ae : ∀ q : ℕ, ∀ᵐ x ∂μ, ∃ N₀ : ℕ, ∀ N ≥ N₀, Aavg FR N x ≤ 1 / ((q : ℝ) + 1) := fun q => by
      have hη : 0 < 1 / (2 * ((q : ℝ) + 1)) := by positivity
      have hnull := hno_pos FR hFR1 (1 / (2 * ((q : ℝ) + 1))) hη
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hx
      obtain ⟨N₀, hN₀⟩ := hx
      refine ⟨N₀, fun N hN => ?_⟩
      have h1 : Aavg FR N x ≤ 2 * (1 / (2 * ((q : ℝ) + 1))) := not_lt.mp fun hlt => hN₀ N ⟨hN, hlt⟩
      have heq : 2 * (1 / (2 * ((q : ℝ) + 1))) = 1 / ((q : ℝ) + 1) := by field_simp
      linarith
    have hneg_ae : ∀ q : ℕ, ∀ᵐ x ∂μ, ∃ N₀ : ℕ, ∀ N ≥ N₀, -Aavg FR N x ≤ 1 / ((q : ℝ) + 1) := fun q => by
      have hη : 0 < 1 / (2 * ((q : ℝ) + 1)) := by positivity
      have hnull := hno_pos (-FR) (fun w => by simp [hFR1 w]) (1 / (2 * ((q : ℝ) + 1))) hη
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hx
      obtain ⟨N₀, hN₀⟩ := hx
      refine ⟨N₀, fun N hN => ?_⟩
      have h1 : Aavg (-FR) N x ≤ 2 * (1 / (2 * ((q : ℝ) + 1))) := not_lt.mp fun hlt => hN₀ N ⟨hN, hlt⟩
      have hneg_eq : Aavg (-FR) N x = -Aavg FR N x := by
        unfold Aavg cesaro; simp [Finset.sum_neg_distrib]
      have heq : 2 * (1 / (2 * ((q : ℝ) + 1))) = 1 / ((q : ℝ) + 1) := by field_simp
      linarith
    filter_upwards [ae_all_iff.mpr hpos_ae, ae_all_iff.mpr hneg_ae] with x hpx hnx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₁, hN₁⟩ := hpx q
    obtain ⟨N₂, hN₂⟩ := hnx q
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
    have h2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
    constructor <;> linarith
  -- Step 2: Reduce complex `MemLp f ⊤ μ` and `F : C(O.Space, ℂ)` to the real `1`-bounded case `hreal`.
  have hF_bd : ∃ MF : ℝ, 1 ≤ MF ∧ ∀ w : O.Space, ‖F w‖ ≤ MF := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
    exact ⟨max 1 C, le_max_left 1 C, fun w => (hC w (Set.mem_univ w)).trans (le_max_right 1 C)⟩
  obtain ⟨MF, hMF1, hMF⟩ := hF_bd
  have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one hMF1
  -- Replace each `f i` by a genuinely measurable bounded `g i` equal to `f i` a.e.
  have hg_ex : ∀ i : Fin K, ∃ (M : ℝ) (g : X → ℂ), 1 ≤ M ∧ Measurable g ∧ (∀ x, ‖g x‖ ≤ M) ∧ g =ᵐ[μ] f i := by
    intro i
    let M : ℝ := max 1 (eLpNorm (f i) ⊤ μ).toReal
    let f₀ : X → ℂ := (hf i).aestronglyMeasurable.mk (f i)
    have hf₀_m : Measurable f₀ := (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf₀_ae : f i =ᵐ[μ] f₀ := (hf i).aestronglyMeasurable.ae_eq_mk
    let g : X → ℂ := fun x => if ‖f₀ x‖ ≤ M then f₀ x else 0
    have hg_m : Measurable g :=
      Measurable.ite (measurableSet_le hf₀_m.norm measurable_const) hf₀_m measurable_const
    have hg_bd : ∀ x, ‖g x‖ ≤ M := fun x => by
      dsimp only [g]; split_ifs with h
      · exact h
      · rw [norm_zero]; exact zero_le_one.trans (le_max_left 1 _)
    have hg_ae : g =ᵐ[μ] f i := by
      have htop_eq : eLpNorm (f i) ⊤ μ = eLpNormEssSup (f i) μ := by
        rw [eLpNorm_exponent_top]
        exact (hf i).aestronglyMeasurable
      have hae_bd : ∀ᵐ x ∂μ, ‖f i x‖ ≤ M := by
        filter_upwards [ae_le_eLpNormEssSup (f := f i) (μ := μ)] with x hx
        have hlt : eLpNormEssSup (f i) μ ≠ ⊤ := by
          rw [← htop_eq]; exact (hf i).eLpNorm_lt_top.ne
        have h1 : ‖f i x‖ ≤ (eLpNorm (f i) ⊤ μ).toReal := by
          rw [htop_eq]
          simpa using ENNReal.toReal_mono hlt hx
        exact h1.trans (le_max_right 1 _)
      filter_upwards [hf₀_ae, hae_bd] with x hx hbd
      dsimp only [g]; rw [← hx, ite_eq_left_iff]; intro hn; exact absurd hbd hn
    exact ⟨M, g, le_max_left 1 _, hg_m, hg_bd, hg_ae⟩
  choose Mf g hMf1 hg_m hg_bd hg_ae using hg_ex
  have hMf_pos : ∀ i, 0 < Mf i := fun i => lt_of_lt_of_le zero_lt_one (hMf1 i)
  -- Scale to `1`-bounded complex observables `F₁` and `g₁`.
  let F₁_re : C(O.Space, ℝ) := ⟨fun w => (F w).re / MF, (Complex.continuous_re.comp F.continuous).div_const MF⟩
  let F₁_im : C(O.Space, ℝ) := ⟨fun w => (F w).im / MF, (Complex.continuous_im.comp F.continuous).div_const MF⟩
  have hF₁_re_1 : ∀ w, |F₁_re w| ≤ 1 := fun w => by
    change |(F w).re / MF| ≤ 1
    rw [abs_div, abs_of_pos hMF_pos, div_le_one hMF_pos]
    exact (Complex.abs_re_le_norm (F w)).trans (hMF w)
  have hF₁_im_1 : ∀ w, |F₁_im w| ≤ 1 := fun w => by
    change |(F w).im / MF| ≤ 1
    rw [abs_div, abs_of_pos hMF_pos, div_le_one hMF_pos]
    exact (Complex.abs_im_le_norm (F w)).trans (hMF w)
  let g₁ : Bool → Fin K → X → ℝ := fun s i x => if s then (g i x).re / Mf i else (g i x).im / Mf i
  have hg₁_spec : ∀ s i, Measurable (g₁ s i) ∧ ∀ x, |g₁ s i x| ≤ 1 := fun s i => by
    cases s
    · refine ⟨(Complex.continuous_im.measurable.comp (hg_m i)).div_const _, fun x => ?_⟩
      dsimp only [g₁]; rw [if_neg Bool.false_ne_true, abs_div, abs_of_pos (hMf_pos i), div_le_one (hMf_pos i)]
      exact (Complex.abs_im_le_norm (g i x)).trans (hg_bd i x)
    · refine ⟨(Complex.continuous_re.measurable.comp (hg_m i)).div_const _, fun x => ?_⟩
      dsimp only [g₁]; rw [if_pos rfl, abs_div, abs_of_pos (hMf_pos i), div_le_one (hMf_pos i)]
      exact (Complex.abs_re_le_norm (g i x)).trans (hg_bd i x)
  -- Centering of `g₁ true j` and `g₁ false j` given `D.ms`.
  have hgj_cent : μ[g j | D.ms] =ᵐ[μ] 0 := (condExp_congr_ae (hg_ae j)).trans hj
  have hg₁_j_cent : ∀ s : Bool, μ[g₁ s j | D.ms] =ᵐ[μ] 0 := by
    have hgre_int : Integrable (fun x => (g j x).re) μ :=
      wdr_integrable_of_abs_le μ _ (Complex.continuous_re.measurable.comp (hg_m j)) (Mf j)
        (fun x => (Complex.abs_re_le_norm _).trans (hg_bd j x))
    have hgim_int : Integrable (fun x => (g j x).im) μ :=
      wdr_integrable_of_abs_le μ _ (Complex.continuous_im.measurable.comp (hg_m j)) (Mf j)
        (fun x => (Complex.abs_im_le_norm _).trans (hg_bd j x))
    have hsplit : g j = (fun x => ((g j x).re : ℂ)) + (Complex.I • fun x => ((g j x).im : ℂ)) := by
      funext x; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (g j x)).symm
    have hce_sum : μ[g j | D.ms] =ᵐ[μ]
        fun x => ((μ[fun y => (g j y).re | D.ms] x : ℝ) : ℂ) +
          Complex.I * ((μ[fun y => (g j y).im | D.ms] x : ℝ) : ℂ) := by
      conv_lhs => rw [hsplit]
      have hreC : Integrable (fun x => ((g j x).re : ℂ)) μ := hgre_int.ofReal
      have himC : Integrable (fun x => ((g j x).im : ℂ)) μ := hgim_int.ofReal
      have h1 := condExp_add hreC (himC.smul Complex.I) D.ms
      have h2 := condExp_smul Complex.I (fun x => ((g j x).im : ℂ)) D.ms (μ := μ)
      filter_upwards [h1, h2, condExp_ofReal_eq μ D _ hgre_int, condExp_ofReal_eq μ D _ hgim_int] with x h1x h2x h3x h4x
      rw [h1x]; dsimp only [Pi.add_apply]; rw [h2x]; dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [h3x, h4x]
    have hre0 : μ[fun y => (g j y).re | D.ms] =ᵐ[μ] 0 := by
      filter_upwards [hgj_cent, hce_sum] with x h0 hsum
      have hEq : (((μ[fun y => (g j y).re | D.ms] x : ℝ) : ℂ) +
          Complex.I * ((μ[fun y => (g j y).im | D.ms] x : ℝ) : ℂ)) = 0 := hsum.symm.trans h0
      have hre := congrArg Complex.re hEq
      simpa using hre
    have him0 : μ[fun y => (g j y).im | D.ms] =ᵐ[μ] 0 := by
      filter_upwards [hgj_cent, hce_sum] with x h0 hsum
      have hEq : (((μ[fun y => (g j y).re | D.ms] x : ℝ) : ℂ) +
          Complex.I * ((μ[fun y => (g j y).im | D.ms] x : ℝ) : ℂ)) = 0 := hsum.symm.trans h0
      have him := congrArg Complex.im hEq
      simpa using him
    intro s
    cases s
    · have heq : g₁ false j = (Mf j)⁻¹ • (fun x => (g j x).im) := funext fun x => by
        simp [g₁, div_eq_inv_mul]
      rw [heq]
      filter_upwards [condExp_smul (Mf j)⁻¹ (fun x => (g j x).im) D.ms (μ := μ), him0] with x hx1 hx2
      have hx2' : μ[fun y => (g j y).im | D.ms] x = 0 := hx2
      rw [hx1]; dsimp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [hx2', mul_zero]
    · have heq : g₁ true j = (Mf j)⁻¹ • (fun x => (g j x).re) := funext fun x => by
        simp [g₁, div_eq_inv_mul]
      rw [heq]
      filter_upwards [condExp_smul (Mf j)⁻¹ (fun x => (g j x).re) D.ms (μ := μ), hre0] with x hx1 hx2
      have hx2' : μ[fun y => (g j y).re | D.ms] x = 0 := hx2
      rw [hx1]; dsimp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [hx2', mul_zero]
  -- Apply `hreal` to all `2 * 2^K` real/imaginary sign patterns and combine!
  have hall_pat : ∀ᵐ x ∂μ, ∀ (sF : Bool) (sg : Fin K → Bool),
      Tendsto (fun N => cesaro N (fun n : ℕ =>
        (if sF then F₁_re (O.point n) else F₁_im (O.point n)) *
          ∏ i : Fin K, g₁ (sg i) i (intIter T (b i * n) x))) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun sF => ae_all_iff.mpr fun sg => ?_
    cases sF
    · simpa using hreal F₁_im hF₁_im_1 (fun i => g₁ (sg i) i) (fun i => hg₁_spec (sg i) i) (hg₁_j_cent (sg j))
    · simpa using hreal F₁_re hF₁_re_1 (fun i => g₁ (sg i) i) (fun i => hg₁_spec (sg i) i) (hg₁_j_cent (sg j))
  have hae_fg : ∀ᵐ x ∂μ, ∀ (n : ℕ) (i : Fin K), g i (intIter T (b i * n) x) = f i (intIter T (b i * n) x) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_intIterEquiv T hT.toMeasurePreserving (b i * n)).quasiMeasurePreserving.ae_eq_comp (hg_ae i)
  filter_upwards [hall_pat, hae_fg] with x hpat hfg
  have hterm_eq : ∀ n : ℕ,
      F (O.point n) * ∏ i : Fin K, f i (intIter T (b i * n) x) =
        ((MF : ℂ) * ∏ i : Fin K, (Mf i : ℂ)) *
          ∑ sF : Bool, ∑ sg : Fin K → Bool,
            ((if sF then (1 : ℂ) else Complex.I) * ∏ i : Fin K, (if sg i then (1 : ℂ) else Complex.I)) *
              (((if sF then F₁_re (O.point n) else F₁_im (O.point n)) *
                ∏ i : Fin K, g₁ (sg i) i (intIter T (b i * n) x) : ℝ) : ℂ) := by
    intro n
    have h1 : ∏ i : Fin K, f i (intIter T (b i * n) x) = ∏ i : Fin K, g i (intIter T (b i * n) x) :=
      Finset.prod_congr rfl fun i _ => (hfg n i).symm
    rw [h1]
    have hF_dec : F (O.point n) = (MF : ℂ) * ∑ sF : Bool, (if sF then (1 : ℂ) else Complex.I) *
        ((if sF then F₁_re (O.point n) else F₁_im (O.point n) : ℝ) : ℂ) := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, F₁_re, F₁_im,
        ContinuousMap.coe_mk, Complex.ofReal_div]
      have hMF_ne : (MF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMF_pos.ne'
      rw [mul_add, mul_div_cancel₀ _ hMF_ne, ← mul_assoc, mul_comm (MF : ℂ) Complex.I, mul_assoc,
        mul_div_cancel₀ _ hMF_ne, mul_comm Complex.I]
      exact (Complex.re_add_im (F (O.point n))).symm
    have hg_dec : ∀ i : Fin K, g i (intIter T (b i * n) x) =
        (Mf i : ℂ) * ∑ s : Bool, (if s then (1 : ℂ) else Complex.I) *
          ((g₁ s i (intIter T (b i * n) x) : ℝ) : ℂ) := fun i => by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, g₁, Complex.ofReal_div]
      have hMi_ne : (Mf i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hMf_pos i).ne'
      rw [mul_add, mul_div_cancel₀ _ hMi_ne, ← mul_assoc, mul_comm (Mf i : ℂ) Complex.I, mul_assoc,
        mul_div_cancel₀ _ hMi_ne, mul_comm Complex.I]
      exact (Complex.re_add_im (g i (intIter T (b i * n) x))).symm
    rw [hF_dec, Finset.prod_congr rfl fun i _ => hg_dec i, Finset.prod_mul_distrib, Fintype.prod_sum]
    have hmul : ((MF : ℂ) * ∑ sF : Bool, (if sF then (1 : ℂ) else Complex.I) *
          ((if sF then F₁_re (O.point n) else F₁_im (O.point n) : ℝ) : ℂ)) *
        ((∏ i : Fin K, (Mf i : ℂ)) * ∑ sg : Fin K → Bool, ∏ i : Fin K,
          ((if sg i then (1 : ℂ) else Complex.I) * ((g₁ (sg i) i (intIter T (b i * n) x) : ℝ) : ℂ))) =
        ((MF : ℂ) * ∏ i : Fin K, (Mf i : ℂ)) *
          ((∑ sF : Bool, (if sF then (1 : ℂ) else Complex.I) *
              ((if sF then F₁_re (O.point n) else F₁_im (O.point n) : ℝ) : ℂ)) *
            (∑ sg : Fin K → Bool, ∏ i : Fin K,
              ((if sg i then (1 : ℂ) else Complex.I) * ((g₁ (sg i) i (intIter T (b i * n) x) : ℝ) : ℂ)))) := by
      ring
    rw [hmul]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun sF _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sg _ => ?_
    rw [Finset.prod_mul_distrib]
    push_cast
    ring
  have hces_eq : ∀ N : ℕ,
      cesaro N (fun n : ℕ => F (O.point n) * ∏ i : Fin K, f i (intIter T (b i * n) x)) =
        ((MF : ℂ) * ∏ i : Fin K, (Mf i : ℂ)) *
          ∑ sF : Bool, ∑ sg : Fin K → Bool,
            ((if sF then (1 : ℂ) else Complex.I) * ∏ i : Fin K, (if sg i then (1 : ℂ) else Complex.I)) *
              ((cesaro N (fun n : ℕ => (if sF then F₁_re (O.point n) else F₁_im (O.point n)) *
                ∏ i : Fin K, g₁ (sg i) i (intIter T (b i * n) x)) : ℝ) : ℂ) := fun N => by
    simp_rw [hterm_eq]
    unfold cesaro
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sF _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sg _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ)⁻¹), mul_assoc]
    congr 1
    push_cast; rfl
  simp_rw [hces_eq]
  have hlim : Tendsto (fun N : ℕ => ((MF : ℂ) * ∏ i : Fin K, (Mf i : ℂ)) *
        ∑ sF : Bool, ∑ sg : Fin K → Bool,
          ((if sF then (1 : ℂ) else Complex.I) * ∏ i : Fin K, (if sg i then (1 : ℂ) else Complex.I)) *
            ((cesaro N (fun n : ℕ => (if sF then F₁_re (O.point n) else F₁_im (O.point n)) *
              ∏ i : Fin K, g₁ (sg i) i (intIter T (b i * n) x)) : ℝ) : ℂ)) atTop
      (𝓝 (((MF : ℂ) * ∏ i : Fin K, (Mf i : ℂ)) *
        ∑ sF : Bool, ∑ sg : Fin K → Bool,
          ((if sF then (1 : ℂ) else Complex.I) * ∏ i : Fin K, (if sg i then (1 : ℂ) else Complex.I)) * (0 : ℂ))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun sF _ => tendsto_finset_sum _ fun sg _ => ?_)
    exact Tendsto.const_mul _ (Complex.continuous_ofReal.tendsto 0 |>.comp (hpat sF sg))
  simpa using hlim

end ReturnTimes
