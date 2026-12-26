-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.PublishedInputs
public import ReturnTimesLean.Infra.Birkhoff
public import ReturnTimesLean.Infra.ErgodicDecomposition
public import ReturnTimesLean.Proofs.Prop41
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 3 — Weighted Distal Reduction with a Prescribed Source Orbit

Formalizes Section 3 of the paper:
- `OrbitSpace.prog` and `admissibleOrbit_prog`: passing an admissible orbit to a progression
  `n ↦ d n + t` (`d ≥ 1`, `t ∈ ℤ`) preserves admissibility;
- `AuxSystem` (Definition 3.3): heterogeneous auxiliary systems carrying the distal base `P`,
  initial coordinate `x₀`, and additional coordinates `x₁, …, x_p`;
- `lem_3_4_sel_exist` (Lemma 3.4): existence, `(U × S_I)`-invariance, evaluation (3.5), low
  marginals, and unweighted two-slot formula (3.6) of selected laws;
- `lem_3_5_part1`, `lem_3_5_part2`, and `lem_3_5_part3` (Lemma 3.5): conditional one-slot, unweighted two-slot, and domination (3.7);
- `prop_3_6_add_indep` (Proposition 3.6): joint conditional independence of `W` and all additional
  coordinates given `P^*`;
- `thm_3_2_distal_red` (Theorem 3.2): weighted distal reduction for ergodic invertible standard
  targets driven by any admissible source orbit.
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ComplexConjugate ENNReal

/-- Arithmetic progression `n ↦ d * n + t` of an `OrbitSpace` (`d ≥ 1`, `t ∈ ℤ`). -/
def OrbitSpace.prog (O : OrbitSpace) (d : ℕ) (t : ℤ) : OrbitSpace where
  r := O.r
  K := O.K
  metric := O.metric
  compact := O.compact
  borel := O.borel
  borelEq := O.borelEq
  standard := O.standard
  U := fun i =>
    { toEquiv := (O.U i).toEquiv ^ (d : ℤ)
      continuous_toFun := by
        change Continuous (⇑((O.U i).toEquiv ^ (d : ℤ)))
        have h : ⇑((O.U i).toEquiv ^ (d : ℤ)) = (O.U i)^[d] := by
          ext x; simp [zpow_natCast, Equiv.Perm.coe_pow]
        rw [h]; exact (O.U i).continuous.iterate d
      continuous_invFun := by
        change Continuous (⇑(((O.U i).toEquiv ^ (d : ℤ)).symm))
        have h : ⇑(((O.U i).toEquiv ^ (d : ℤ)).symm) = (O.U i).symm^[d] := by
          ext x
          change ⇑(((O.U i).toEquiv ^ (d : ℤ))⁻¹) x = (O.U i).symm^[d] x
          rw [zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
          rfl
        rw [h]; exact (O.U i).symm.continuous.iterate d }
  z₀ := fun i => ((O.U i).toEquiv ^ t) (O.z₀ i)

/-- Passing to any arithmetic progression `n ↦ d * n + t` (`d ≥ 1`, `t ∈ ℤ`) preserves
`AdmissibleOrbit`, and `(O.prog d t).point n = O.point (d * n + t)`. -/
theorem OrbitSpace.prog_point (O : OrbitSpace) (d : ℕ) (t n : ℤ) :
    (O.prog d t).point n = O.point ((d : ℤ) * n + t) := by
  funext (i : Fin O.r)
  change (((O.U i).toEquiv ^ (d : ℤ)) ^ n) (((O.U i).toEquiv ^ t) (O.z₀ i)) =
    ((O.U i).toEquiv ^ ((d : ℤ) * n + t)) (O.z₀ i)
  rw [← zpow_mul, ← Equiv.Perm.mul_apply, ← zpow_add]

private theorem perm_zpow_natCast_mul {α : Type*} (e : Equiv.Perm α) (d d₁ : ℕ) :
    e ^ ((d * d₁ : ℕ) : ℤ) = (e ^ (d : ℤ)) ^ (d₁ : ℤ) := by
  rw [Nat.cast_mul, zpow_mul]

theorem homeo_zpow_apply (O : OrbitSpace) (k : ℤ) (w : O.Space) (i : Fin O.r) :
    ((O.homeo.toMeasurableEquiv.toEquiv ^ k : Equiv.Perm O.Space) w) i =
      ((O.U i).toEquiv ^ k) (w i) := by
  induction k using Int.induction_on generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

/-- The content of Definition 3.1 along one progression, with the orbit, the shift and the
coordinate steps as free parameters. -/
private def AdmissibleAlong (r : ℕ) (K : Fin r → Type) [∀ i, MetricSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    [∀ i, StandardBorelSpace (K i)] (z : ℤ → ∀ i, K i) (Ud : (∀ i, K i) ≃ᵐ (∀ i, K i))
    (step : ∀ i, K i ≃ᵐ K i) : Prop :=
  (∀ (F : C(∀ i, K i, ℂ)) (u : ℤ → ℂ), IsNilsequence u →
    ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ => u n * F (z n))) atTop (𝓝 L)) ∧
  ∃ (mW : Measure (∀ i, K i)) (_ : IsProbabilityMeasure mW),
    MeasurePreserving Ud mW mW ∧
    (∀ F : C(∀ i, K i, ℂ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F (z n))) atTop (𝓝 (∫ w, F w ∂mW))) ∧
    (∀ (F : C(∀ i, K i, ℂ)) (Y : Type) [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (S : Y → Y), MeasurePreserving S ν ν →
      ∀ G : Y → ℂ, MemLp G ⊤ ν →
        ∀ᵐ y ∂ν, ∃ L : ℂ,
          Tendsto (fun N => cesaro N (fun n : ℕ => F (z n) * G (S^[n] y))) atTop (𝓝 L)) ∧
    ∃ (D : ∀ i : Fin r, SubSigma (K i)),
      (∀ i : Fin r,
        let μi : Measure (K i) := mW.map (fun w => w i)
        haveI : IsProbabilityMeasure μi :=
          ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
        Ergodic (step i) μi ∧ IsDistalFactor μi (step i) (D i) ∧
          IsRelativelyWeaklyMixing μi (step i) (D i)) ∧
      (let DW : SubSigma (∀ i, K i) :=
         SubSigma.iSup fun i : Fin r =>
           SubSigma.comap (fun w : (∀ i, K i) => w i) (measurable_pi_apply i) (D i)
       ∀ (ψ : (∀ i, K i) → ℂ), Measurable[DW.ms] ψ → MemLp ψ ⊤ mW →
       ∀ (φ : ∀ i : Fin r, K i → ℂ),
         (∀ i, Measurable (φ i) ∧ MemLp (φ i) ⊤ (mW.map (fun w : (∀ i, K i) => w i))) →
         ∫ w, ψ w * (∏ i : Fin r, φ i (w i)) ∂mW =
         ∫ w, ψ w * (∏ i : Fin r,
           ((mW.map (fun w' : (∀ i, K i) => w' i))[φ i | (D i).ms]) (w i)) ∂mW)

private theorem admissibleAlong_congr {r : ℕ} {K : Fin r → Type} [∀ i, MetricSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    [∀ i, StandardBorelSpace (K i)] (z z' : ℤ → ∀ i, K i)
    (Ud Ud' : (∀ i, K i) ≃ᵐ (∀ i, K i)) (step step' : ∀ i, K i ≃ᵐ K i)
    (hz : ∀ n, z n = z' n) (hU : ∀ w, Ud w = Ud' w) (hs : ∀ i w, step i w = step' i w)
    (h : AdmissibleAlong r K z Ud step) : AdmissibleAlong r K z' Ud' step' := by
  have e1 : z = z' := funext hz
  have e2 : Ud = Ud' := MeasurableEquiv.ext (funext hU)
  have e3 : step = step' := funext fun i => MeasurableEquiv.ext (funext (hs i))
  rw [← e1, ← e2, ← e3]
  exact h

theorem admissibleOrbit_prog (O : OrbitSpace) (hO : AdmissibleOrbit O) (d : ℕ) (hd : 0 < d)
    (t : ℤ) : AdmissibleOrbit (O.prog d t) := by
  intro d₁ hd₁ t₁
  have hz : ∀ n : ℤ, O.point (((d * d₁ : ℕ) : ℤ) * n + ((d : ℤ) * t₁ + t)) =
      (O.prog d t).point ((d₁ : ℤ) * n + t₁) := fun n => by
    refine Eq.trans ?_ (O.prog_point d t _).symm
    exact congrArg O.point (by push_cast; ring)
  exact admissibleAlong_congr (r := O.r) (K := O.K)
    (fun n => O.point (((d * d₁ : ℕ) : ℤ) * n + ((d : ℤ) * t₁ + t)))
    (fun n => (O.prog d t).point ((d₁ : ℤ) * n + t₁))
    (intIterEquiv O.homeo.toMeasurableEquiv ((d * d₁ : ℕ) : ℤ))
    (intIterEquiv (O.prog d t).homeo.toMeasurableEquiv (d₁ : ℤ))
    (fun i => O.coordStep i ((d * d₁ : ℕ) : ℤ))
    (fun i => (O.prog d t).coordStep i (d₁ : ℤ)) hz
    (fun w => funext fun i => (homeo_zpow_apply O _ w i).trans
      ((DFunLike.congr_fun (perm_zpow_natCast_mul (O.U i).toEquiv d d₁) (w i)).trans
        (homeo_zpow_apply (O.prog d t) (d₁ : ℤ) w i).symm))
    (fun i w => DFunLike.congr_fun (perm_zpow_natCast_mul (O.U i).toEquiv d d₁) w)
    (hO (d * d₁) (Nat.mul_pos hd hd₁) ((d : ℤ) * t₁ + t))

/-- Definition 3.3 (Heterogeneous auxiliary system):
an invertible standard probability-preserving system `(Y, m, S)` with distal factor `P`,
`p + 1` coordinate maps `x : Fin (p + 1) → Y → X_γ` (`0` is initial, `1..p` are additional)
into ergodic invertible standard systems `(X_γ, μ_γ, T_γ)` with nonzero speeds `q_γ` and maximal
distal bases `D_γ` pulled back into `P`, satisfying the three laws of (3.2). -/
structure AuxSystem where
  Y : Type
  [mY : MeasurableSpace Y]
  [stdY : StandardBorelSpace Y]
  m : Measure Y
  [probY : IsProbabilityMeasure m]
  S : Y ≃ᵐ Y
  hS : MeasurePreserving S m m
  P : SubSigma Y
  hP_distal : IsDistalFactor m S P
  p : ℕ
  X : Fin (p + 1) → Type
  [mX : ∀ γ, MeasurableSpace (X γ)]
  [stdX : ∀ γ, StandardBorelSpace (X γ)]
  μ : ∀ γ, Measure (X γ)
  [probX : ∀ γ, IsProbabilityMeasure (μ γ)]
  T : ∀ γ, X γ ≃ᵐ X γ
  hT_erg : ∀ γ, Ergodic (T γ) (μ γ)
  D : ∀ γ, SubSigma (X γ)
  hD_max : ∀ γ, IsMaximalDistalFactor (μ γ) (T γ) (D γ)
  q : Fin (p + 1) → ℤ
  hq : ∀ γ, q γ ≠ 0
  x : ∀ γ, Y → X γ
  hx_mp : ∀ γ, MeasurePreserving (x γ) m (μ γ)
  hx_eq : ∀ γ y, x γ (S y) = intIter (T γ) (q γ) (x γ y)
  hD_le_P : ∀ γ, (SubSigma.comap (x γ) (hx_mp γ).measurable (D γ)).ms ≤ P.ms
  -- Law 1: `L_m(x_0 | P) = μ_{0, d_0}`
  hlaw0 : ∀ f : X 0 → ℝ, Measurable f → (∀ u, |f u| ≤ 1) →
    m[fun y => f (x 0 y) | P.ms] =ᵐ[m] fun y => ((μ 0)[f | (D 0).ms]) (x 0 y)
  -- Law 2: `L_m((x_γ)_{γ ≥ 1} | P) = ⊗_{γ ≥ 1} μ_{γ, d_γ}`
  hlaw1 : ∀ f : Fin p → (γ : Fin p) → X γ.succ → ℝ,
    (∀ γ, Measurable (f γ γ) ∧ ∀ u, |f γ γ u| ≤ 1) →
    m[fun y => ∏ γ : Fin p, f γ γ (x γ.succ y) | P.ms] =ᵐ[m]
      fun y => ∏ γ : Fin p, ((μ γ.succ)[f γ γ | (D γ.succ).ms]) (x γ.succ y)
  -- Law 3: pairwise conditional independence of `(x_0, x_γ)` over `P` for `γ ≥ 1`
  hlaw0γ : ∀ (γ : Fin p) (f₀ : X 0 → ℝ) (fγ : X γ.succ → ℝ),
    Measurable f₀ → (∀ u, |f₀ u| ≤ 1) → Measurable fγ → (∀ u, |fγ u| ≤ 1) →
    m[fun y => f₀ (x 0 y) * fγ (x γ.succ y) | P.ms] =ᵐ[m]
      fun y => ((μ 0)[f₀ | (D 0).ms]) (x 0 y) * ((μ γ.succ)[fγ | (D γ.succ).ms]) (x γ.succ y)
  -- Law 4: unconditional domination `L_m(x_0, x_γ) ≤ C_Y (μ_0 ⊗ μ_γ)` for `γ ≥ 1`
  C_Y : ℝ
  hCY_pos : 0 < C_Y
  hdom : ∀ (γ : Fin p) (A₀ : Set (X 0)) (Aγ : Set (X γ.succ)),
    MeasurableSet A₀ → MeasurableSet Aγ →
    (m (x 0 ⁻¹' A₀ ∩ x γ.succ ⁻¹' Aγ)).toReal ≤ C_Y * (μ 0 A₀).toReal * (μ γ.succ Aγ).toReal

attribute [instance] AuxSystem.mY AuxSystem.stdY AuxSystem.probY AuxSystem.mX AuxSystem.stdX
  AuxSystem.probX

/-- Selector length sequence satisfying eq. (3.3): `inf L_ℓ → ∞` and uniformly bounded count in
every dyadic band `[2^k, 2^{k+1})`. -/
def IsGoodSelector {X₀ : Type*} [MeasurableSpace X₀] (L : ℕ → X₀ → ℕ) : Prop :=
  (∀ ℓ, Measurable (L ℓ) ∧ ∀ x, 1 ≤ L ℓ x) ∧
  (∀ M : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ x, M ≤ L ℓ x) ∧
  (∃ B : ℕ, ∀ (ℓ k : ℕ),
    Set.ncard {N : ℕ | (∃ x, L ℓ x = N) ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1)} ≤ B)

/-- Product shift `U × S_I` on `O.Space × (Fin K → Y)` for a finite speed tuple `b : Fin K → ℤ`. -/
def selectedShift (O : OrbitSpace) (Y : Type) [MeasurableSpace Y] (S : Y ≃ᵐ Y)
    {K : ℕ} (b : Fin K → ℤ) :
    (O.Space × (Fin K → Y)) ≃ᵐ (O.Space × (Fin K → Y)) :=
  O.homeo.toMeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrRight fun i => intIterEquiv S (b i))

/-! #### Elementary bounds for averages and products -/

theorem abs_cesaro_le (N : ℕ) (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ n, |c n| ≤ M) : |cesaro N c| ≤ M := by
  unfold cesaro
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hM
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN')]
    have h1 : |∑ n ∈ Finset.range N, c n| ≤ N * M := by
      calc |∑ n ∈ Finset.range N, c n| ≤ ∑ n ∈ Finset.range N, |c n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range N, M := Finset.sum_le_sum fun n _ => h n
        _ = N * M := by simp
    calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N, c n| ≤ (N : ℝ)⁻¹ * (N * M) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hN').le
      _ = M := inv_mul_cancel_left₀ hN'.ne' M

private theorem abs_cesaro_shift_le (N : ℕ) (c : ℕ → ℝ) (M : ℝ) (h : ∀ n, |c n| ≤ M) :
    |cesaro N (fun n => c (n + 1)) - cesaro N c| ≤ (N : ℝ)⁻¹ * (2 * M) := by
  have h1 : (∑ n ∈ Finset.range N, c (n + 1)) - ∑ n ∈ Finset.range N, c n = c N - c 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub c N
  have hN' : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  unfold cesaro
  rw [← mul_sub, h1, abs_mul, abs_of_nonneg hN']
  refine mul_le_mul_of_nonneg_left ?_ hN'
  have h2 := abs_sub (c N) (c 0)
  have h3 := h N
  have h4 := h 0
  linarith

private theorem cesaro_const {N : ℕ} (hN : 0 < N) (a : ℝ) : cesaro N (fun _ => a) = a := by
  unfold cesaro
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [hN']

private theorem cesaro_mul_const (N : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    cesaro N (fun n => c n * a) = cesaro N c * a := by
  unfold cesaro
  rw [← Finset.sum_mul, mul_assoc]

private theorem cesaro_const_mul (N : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    cesaro N (fun n => a * c n) = a * cesaro N c := by
  unfold cesaro
  rw [← Finset.mul_sum, mul_left_comm]

private theorem cesaro_ofReal (N : ℕ) (c : ℕ → ℝ) :
    cesaro N (fun n => ((c n : ℝ) : ℂ)) = ((cesaro N c : ℝ) : ℂ) := by
  unfold cesaro
  push_cast
  rfl

theorem abs_prod_le_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (M : ℝ) (_hM : 1 ≤ M)
    (ha : ∀ i, |a i| ≤ M) : |∏ i ∈ s, a i| ≤ M ^ s.card := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ s, |a i| ≤ ∏ _i ∈ s, M :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ha i)
    _ = M ^ s.card := by simp

private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (M : ℝ)
    (hM : 1 ≤ M) (ha : ∀ i, |a i| ≤ M) (hc : ∀ i, |c i| ≤ M) :
    |∏ i ∈ s, a i - ∏ i ∈ s, c i| ≤ M ^ s.card * ∑ i ∈ s, |a i - c i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi]
    have hM0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM
    have hS : 0 ≤ ∑ j ∈ s, |a j - c j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hP : (0 : ℝ) ≤ M ^ s.card := pow_nonneg hM0 _
    have hA := abs_prod_le_pow s a M hM ha
    have e1 : a i * ∏ j ∈ s, a j - c i * ∏ j ∈ s, c j =
        (a i - c i) * ∏ j ∈ s, a j + c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j) := by ring
    have h1 : |(a i - c i) * ∏ j ∈ s, a j| ≤ |a i - c i| * M ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    have h2 : |c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j)| ≤
        M * (M ^ s.card * ∑ j ∈ s, |a j - c j|) := by
      rw [abs_mul]
      exact mul_le_mul (hc i) ih (abs_nonneg _) hM0
    have h3 : |a i - c i| * M ^ s.card ≤ |a i - c i| * (M ^ s.card * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hP hM) (abs_nonneg _)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ |a i - c i| * (M ^ s.card * M) + M * (M ^ s.card * ∑ j ∈ s, |a j - c j|) :=
          add_le_add (h1.trans h3) h2
      _ = M ^ (s.card + 1) * (|a i - c i| + ∑ j ∈ s, |a j - c j|) := by ring

private theorem abs_sub_clamp_le (x t C : ℝ) (hx : |x| ≤ C) :
    |x - max (-C) (min C t)| ≤ |x - t| := by
  have hx1 := neg_le_of_abs_le hx
  have hx2 := le_of_abs_le hx
  rcases le_total t C with h | h
  · rw [min_eq_right h]
    rcases le_total (-C) t with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

theorem abs_clamp_le (t C : ℝ) (hC : 0 ≤ C) : |max (-C) (min C t)| ≤ C := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem intIter_iterate {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) (n : ℕ)
    (x : X) : (intIter T k)^[n] x = intIter T (k * n) x := by
  induction n with
  | zero => simp [intIter_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← intIter_add]
    congr 1
    push_cast
    ring

private theorem measurable_sel {Y β : Type*} [MeasurableSpace Y] [MeasurableSpace β]
    (g : ℕ → Y → β) (hg : ∀ N, Measurable (g N)) (sel : Y → ℕ) (hsel : Measurable sel) :
    Measurable fun y => g (sel y) y := by
  have h : Measurable (fun p : Y × ℕ => g p.2 p.1) :=
    measurable_from_prod_countable_left fun N => hg N
  exact h.comp (measurable_id.prodMk hsel)

private theorem slot_prod_one {K : ℕ} (i : Fin K) (f : Fin K → ℝ) :
    ∏ j : Fin K, (if j = i then f j else 1) = f i := by
  simp

private theorem slot_prod_two {K : ℕ} (i j : Fin K) (hij : i ≠ j) (f g : Fin K → ℝ) :
    ∏ k : Fin K, (if k = i then f k else if k = j then g k else 1) = f i * g j := by
  rw [Fintype.prod_eq_mul i j hij (by rintro k ⟨h1, h2⟩; simp [h1, h2])]
  simp [hij.symm]

/-! #### Integrals of averages with a selected length -/

theorem measurable_cesaro_sel {Y : Type} [MeasurableSpace Y] (c : ℕ → Y → ℝ)
    (hc : ∀ n, Measurable (c n)) (sel : Y → ℕ) (hsel : Measurable sel) :
    Measurable fun y => cesaro (sel y) (fun n => c n y) := by
  refine measurable_sel (fun N y => cesaro N (fun n => c n y)) (fun N => ?_) sel hsel
  unfold cesaro
  exact (Finset.measurable_fun_sum (Finset.range N) fun n _ => hc n).const_mul _

theorem wdr_integrable_of_abs_le {Y : Type} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (g : Y → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    Integrable g m := by
  exact Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)

private theorem integral_cesaro {Y : Type} [MeasurableSpace Y] (m : Measure Y) (N : ℕ)
    (c : ℕ → Y → ℝ) (hc : ∀ n, Integrable (c n) m) :
    ∫ y, cesaro N (fun n => c n y) ∂m = cesaro N (fun n => ∫ y, c n y ∂m) := by
  unfold cesaro
  rw [integral_const_mul, integral_finsetSum _ fun n _ => hc n]

/-- A selected length that tends to infinity uniformly gives the same limit of integrals as the
full sequence, when the averages converge almost everywhere. -/
private theorem tendsto_integral_sel {Y : Type} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ))
    (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (c : ℕ → Y → ℝ) (hc : ∀ n, Measurable (c n)) (M : ℝ) (hM : 0 ≤ M)
    (hcM : ∀ n y, |c n y| ≤ M)
    (hconv : ∀ᵐ y ∂m, ∃ l : ℝ, Tendsto (fun N => cesaro N (fun n => c n y)) atTop (𝓝 l))
    (I : ℝ) (hI : Tendsto (fun N => ∫ y, cesaro N (fun n => c n y) ∂m) atTop (𝓝 I)) :
    Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n => c n y) ∂m) atTop (𝓝 I) := by
  have hm1 : ∀ ℓ, Measurable fun y => cesaro (sel ℓ y) (fun n => c n y) := fun ℓ =>
    measurable_cesaro_sel c hc (sel ℓ) (hsm ℓ)
  have hm2 : ∀ N : ℕ, Measurable fun y => cesaro N (fun n => c n y) := fun N =>
    measurable_cesaro_sel c hc (fun _ => N) measurable_const
  have hb : ∀ (N : ℕ) (y : Y), |cesaro N (fun n => c n y)| ≤ M := fun N y =>
    abs_cesaro_le N _ M hM fun n => hcM n y
  have hi1 : ∀ ℓ, Integrable (fun y => cesaro (sel ℓ y) (fun n => c n y)) m := fun ℓ =>
    wdr_integrable_of_abs_le m _ (hm1 ℓ) M fun y => hb _ y
  have hi2 : ∀ N : ℕ, Integrable (fun y => cesaro N (fun n => c n y)) m := fun N =>
    wdr_integrable_of_abs_le m _ (hm2 N) M fun y => hb _ y
  have hd : Tendsto (fun ℓ => ∫ y, (cesaro (sel ℓ y) (fun n => c n y) -
      cesaro ℓ (fun n => c n y)) ∂m) atTop (𝓝 (∫ _y, (0 : ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M + M)
      (fun ℓ => ((hm1 ℓ).sub (hm2 ℓ)).aestronglyMeasurable) (integrable_const _)
      (fun ℓ => ae_of_all _ fun y => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hb _ y) (hb _ y))
    · filter_upwards [hconv] with y hy
      obtain ⟨l, hl⟩ := hy
      have h1 : Tendsto (fun ℓ => sel ℓ y) atTop atTop := by
        refine tendsto_atTop.2 fun N => ?_
        obtain ⟨ℓ₀, h⟩ := hsel N
        filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ using h ℓ hℓ y
      have h2 := (hl.comp h1).sub hl
      rw [sub_self] at h2
      exact h2
  rw [integral_zero] at hd
  have hs := hd.add hI
  rw [zero_add] at hs
  refine hs.congr fun ℓ => ?_
  rw [integral_sub (hi1 ℓ) (hi2 ℓ)]
  ring

/-! #### The empirical law of a selected length -/

private theorem measurable_empirical {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (N : ℕ) :
    Measurable fun y => ((N : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range N, Measure.dirac (Φ n y) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : (fun y => (((N : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range N, Measure.dirac (Φ n y)) s) =
      fun y => ((N : ℝ≥0∞))⁻¹ * ∑ n ∈ Finset.range N, s.indicator (1 : Ω → ℝ≥0∞) (Φ n y) := by
    funext y
    rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    simp only [Measure.dirac_apply' _ hs]
  rw [h]
  exact (Finset.measurable_fun_sum (Finset.range N) fun n _ =>
    (measurable_one.indicator hs).comp (hΦ n)).const_mul _

private noncomputable def selKernel {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (sel : Y → ℕ) (hsel : Measurable sel) :
    Kernel Y Ω where
  toFun y := ((sel y : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range (sel y), Measure.dirac (Φ n y)
  measurable' := by
    exact measurable_sel
        (fun N y => ((N : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range N, Measure.dirac (Φ n y))
        (measurable_empirical Φ hΦ) sel hsel

private theorem selKernel_apply {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (sel : Y → ℕ) (hsel : Measurable sel) (y : Y) :
    selKernel Φ hΦ sel hsel y =
      ((sel y : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range (sel y), Measure.dirac (Φ n y) := rfl

private theorem selKernel_markov {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (sel : Y → ℕ) (hsel : Measurable sel)
    (h1 : ∀ y, 1 ≤ sel y) : IsMarkovKernel (selKernel Φ hΦ sel hsel) := by
  refine ⟨fun y => ⟨?_⟩⟩
  have h0 : ((sel y : ℕ) : ℝ≥0∞) ≠ 0 := by
    have := h1 y
    exact_mod_cast (by omega : sel y ≠ 0)
  rw [selKernel_apply, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

private theorem integral_selKernel {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (sel : Y → ℕ) (hsel : Measurable sel)
    (G : Ω → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ p, |G p| ≤ M) (y : Y) :
    ∫ p, G p ∂(selKernel Φ hΦ sel hsel y) = cesaro (sel y) (fun n => G (Φ n y)) := by
  rw [selKernel_apply, integral_smul_measure,
    integral_finsetSum_measure fun n _ => wdr_integrable_of_abs_le _ G hG M hM]
  unfold cesaro
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun n _ => integral_dirac' G _ hG.stronglyMeasurable

private theorem integral_selLaw {Y Ω : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    (m : Measure Y) [IsProbabilityMeasure m]
    (Φ : ℕ → Y → Ω) (hΦ : ∀ n, Measurable (Φ n)) (sel : Y → ℕ) (hsel : Measurable sel)
    (h1 : ∀ y, 1 ≤ sel y)
    (G : Ω → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ p, |G p| ≤ M) :
    ∫ p, G p ∂(m.bind (selKernel Φ hΦ sel hsel)) =
      ∫ y, cesaro (sel y) (fun n => G (Φ n y)) ∂m := by
  haveI := selKernel_markov Φ hΦ sel hsel h1
  have hP : IsProbabilityMeasure (m.bind (selKernel Φ hΦ sel hsel)) := inferInstance
  have hI : Integrable G (m.bind (selKernel Φ hΦ sel hsel)) := wdr_integrable_of_abs_le _ G hG M hM
  rw [Measure.comp_eq_comp_const_apply] at hI ⊢
  rw [Kernel.integral_comp hI, Kernel.const_apply]
  exact integral_congr_ae (ae_of_all _ fun y => integral_selKernel Φ hΦ sel hsel G hG M hM y)
/-! #### A compact topology that induces the given Borel structure -/

private theorem exists_compact_real_model (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ s : Set ℝ, IsCompact s ∧ Nonempty (Y ≃ᵐ s) := by
  by_cases hc : Countable Y
  · rcases finite_or_infinite Y with hf | hi
    · obtain ⟨s, -, ⟨e⟩⟩ := exists_subset_real_measurableEquiv Y
      haveI : Finite s := Finite.of_equiv Y e.toEquiv
      exact ⟨s, s.toFinite.isCompact, ⟨e⟩⟩
    · have hs : IsCompact (insert (0 : ℝ) (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))) := by
        refine Filter.Tendsto.isCompact_insert_range_of_cofinite ?_
        rw [Nat.cofinite_eq_atTop]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : (insert (0 : ℝ) (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))).Countable :=
        (Set.countable_range _).insert 0
      have h2 : (insert (0 : ℝ) (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))).Infinite := by
        refine (Set.infinite_range_of_injective ?_).mono (Set.subset_insert _ _)
        intro p q hpq
        simpa using hpq
      haveI := h1.to_subtype
      haveI := h2.to_subtype
      haveI := hs.isClosed.measurableSet.standardBorel
      obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Y)
        (β := ↥(insert (0 : ℝ) (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))))
      exact ⟨_, hs, ⟨PolishSpace.Equiv.measurableEquiv e⟩⟩
  · haveI : StandardBorelSpace (Set.Icc (0 : ℝ) 1) := measurableSet_Icc.standardBorel
    refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc,
      ⟨PolishSpace.measurableEquivOfNotCountable hc ?_⟩⟩
    intro h
    have h1 : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp h
    have h2 : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr h1
    rw [Cardinal.mk_Icc_real zero_lt_one] at h2
    exact absurd h2 (not_le.mpr Cardinal.aleph0_lt_continuum)

private theorem exists_compact_topology (Y : Type) [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] :
    ∃ τ : TopologicalSpace Y, @CompactSpace Y τ ∧ @T2Space Y τ ∧
      @SecondCountableTopology Y τ ∧ @BorelSpace Y τ mY := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_compact_real_model Y
  letI τ : TopologicalSpace Y := TopologicalSpace.induced e inferInstance
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let h : Y ≃ₜ s := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  refine ⟨τ, h.symm.compactSpace, h.symm.t2Space, h.secondCountableTopology, ⟨?_⟩⟩
  have h1 : MeasurableSpace.comap e (inferInstance : MeasurableSpace s) = mY :=
    e.measurableEmbedding.comap_eq
  have h2 : (inferInstance : MeasurableSpace s) = borel s := BorelSpace.measurable_eq
  exact h1.symm.trans ((congrArg (MeasurableSpace.comap e) h2).trans borel_comap.symm)

/-! #### Existence of selected laws for a compact source and a standard target -/

private theorem tendsto_of_approx (a : ℕ → ℝ) (l : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a' r : ℕ → ℝ) (l' r₀ : ℝ), Tendsto a' atTop (𝓝 l') ∧
      Tendsto r atTop (𝓝 r₀) ∧ r₀ ≤ ε ∧ (∀ n, |a n - a' n| ≤ r n) ∧ |l - l'| ≤ ε) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a', r, l', r₀, h1, h2, h3, h4, h5⟩ := h (ε / 5) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp h1 (ε / 5) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp h2 (ε / 5) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (le_trans (le_max_left _ _) hn)
  have e2 := hN2 n (le_trans (le_max_right _ _) hn)
  have e3 := h4 n
  rw [Real.dist_eq, abs_lt] at e1 e2 ⊢
  rw [abs_le] at e3 h5
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, h5.1, h5.2]

private theorem measurable_test {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {K : ℕ}
    (F : Z → ℝ) (hF : Measurable F) (H : Fin K → Y → ℝ) (hH : ∀ i, Measurable (H i)) :
    Measurable fun p : Z × (Fin K → Y) => F p.1 * ∏ i : Fin K, H i (p.2 i) := by
  refine (hF.comp measurable_fst).mul ?_
  exact Finset.measurable_fun_prod Finset.univ fun i _ =>
    (hH i).comp ((measurable_pi_apply i).comp measurable_snd)

private theorem abs_test_le {Z Y : Type} {K : ℕ} (F : Z → ℝ) (C : ℝ) (hC : ∀ w, |F w| ≤ C)
    (H : Fin K → Y → ℝ) (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ i y, |H i y| ≤ M)
    (p : Z × (Fin K → Y)) : |F p.1 * ∏ i : Fin K, H i (p.2 i)| ≤ C * M ^ K := by
  have h1 := abs_prod_le_pow Finset.univ (fun i : Fin K => H i (p.2 i)) M hM1
    (fun i => hM i (p.2 i))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [abs_mul]
  exact mul_le_mul (hC p.1) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))

private theorem abs_test_sub_le {Z Y : Type} {K : ℕ} (F : Z → ℝ) (C : ℝ)
    (hC : ∀ w, |F w| ≤ C) (H h : Fin K → Y → ℝ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i y, |H i y| ≤ M) (hM' : ∀ i y, |h i y| ≤ M) (p : Z × (Fin K → Y)) :
    |F p.1 * ∏ i : Fin K, H i (p.2 i) - F p.1 * ∏ i : Fin K, h i (p.2 i)| ≤
      C * M ^ K * ∑ i : Fin K, |H i (p.2 i) - h i (p.2 i)| := by
  have h1 := abs_prod_sub_prod_le Finset.univ (fun i : Fin K => H i (p.2 i))
    (fun i : Fin K => h i (p.2 i)) M hM1 (fun i => hM i (p.2 i)) (fun i => hM' i (p.2 i))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul (hC p.1) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))

/-- A bounded measurable function is close in `L¹` to a continuous one with the same bound. -/
theorem exists_continuous_close {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] (H : Y → ℝ) (hH : Measurable H) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ y, |H y| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : Y → ℝ, Continuous h ∧ (∀ y, |h y| ≤ M) ∧ ∫ y, |H y - h y| ∂m ≤ ε := by
  obtain ⟨g, hg, hgi⟩ :=
    (wdr_integrable_of_abs_le m H hH M hM).exists_boundedContinuous_integral_sub_le hε
  have hc : Continuous fun y => max (-M) (min M (g y)) :=
    continuous_const.max (continuous_const.min g.continuous)
  refine ⟨fun y => max (-M) (min M (g y)), hc, fun y => abs_clamp_le _ _ hM0, ?_⟩
  refine le_trans (integral_mono ?_ ((wdr_integrable_of_abs_le m H hH M hM).sub hgi).norm
    fun y => ?_) hg
  · refine wdr_integrable_of_abs_le m _ (hH.sub hc.measurable).abs (M + M) fun y => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hM y) (abs_clamp_le _ _ hM0))
  · exact abs_sub_clamp_le _ _ _ (hM y)

/-- The slots of a limit law have the law `m`. -/
private theorem limit_marginal {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    [TopologicalSpace Z] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [BorelSpace Y] {K : ℕ}
    (m : Measure Y) [IsProbabilityMeasure m] (lam : Measure (Z × (Fin K → Y)))
    [IsProbabilityMeasure lam] (P : ℕ → Measure (Z × (Fin K → Y)))
    (hlim : ∀ G : Z × (Fin K → Y) → ℝ, Continuous G → (∃ C, ∀ p, |G p| ≤ C) →
      Tendsto (fun ℓ => ∫ p, G p ∂(P ℓ)) atTop (𝓝 (∫ p, G p ∂lam)))
    (hmarg : ∀ (i : Fin K) (H : Y → ℝ), Measurable H → (∃ C, ∀ y, |H y| ≤ C) →
      Tendsto (fun ℓ => ∫ p, H (p.2 i) ∂(P ℓ)) atTop (𝓝 (∫ y, H y ∂m)))
    (i : Fin K) : lam.map (fun p => p.2 i) = m := by
  have hp : Measurable fun p : Z × (Fin K → Y) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  haveI : IsProbabilityMeasure (lam.map fun p => p.2 i) := isProb_map hp
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hp.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hb : ∃ C, ∀ y, |f y| ≤ C := ⟨‖f‖, fun y => f.norm_coe_le_norm y⟩
  refine tendsto_nhds_unique (hlim (fun p => f (p.2 i)) ?_ ?_)
    (hmarg i f f.continuous.measurable hb)
  · exact f.continuous.comp ((continuous_apply i).comp continuous_snd)
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun p => hC _⟩

/-- Weak convergence and convergence of the slots on bounded measurable functions give convergence
on products of a continuous source function and bounded measurable slot functions. -/
private theorem limit_eval {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [BorelSpace Y] {K : ℕ}
    (m : Measure Y) [IsProbabilityMeasure m] (lam : Measure (Z × (Fin K → Y)))
    [IsProbabilityMeasure lam] (P : ℕ → Measure (Z × (Fin K → Y)))
    (hP : ∀ ℓ, IsProbabilityMeasure (P ℓ))
    (hlim : ∀ G : Z × (Fin K → Y) → ℝ, Continuous G → (∃ C, ∀ p, |G p| ≤ C) →
      Tendsto (fun ℓ => ∫ p, G p ∂(P ℓ)) atTop (𝓝 (∫ p, G p ∂lam)))
    (hmarg : ∀ (i : Fin K) (H : Y → ℝ), Measurable H → (∃ C, ∀ y, |H y| ≤ C) →
      Tendsto (fun ℓ => ∫ p, H (p.2 i) ∂(P ℓ)) atTop (𝓝 (∫ y, H y ∂m)))
    (hlam : ∀ i : Fin K, lam.map (fun p => p.2 i) = m)
    (F : Z → ℝ) (hF : Continuous F) (C : ℝ) (hC0 : 0 < C) (hC : ∀ w, |F w| ≤ C)
    (H : Fin K → Y → ℝ) (hH : ∀ i, Measurable (H i)) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i y, |H i y| ≤ M) :
    Tendsto (fun ℓ => ∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂(P ℓ)) atTop
      (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)) := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  refine tendsto_of_approx _ _ fun ε hε => ?_
  have hR : 0 < C * M ^ K := by positivity
  have hδ : 0 < ε / (C * M ^ K * (K + 1)) := by positivity
  choose h hhc hhM hhε using fun i =>
    exists_continuous_close m (H i) (hH i) M hM0.le (hM i) _ hδ
  have hDm : ∀ i, Measurable fun y => |H i y - h i y| := fun i =>
    ((hH i).sub (hhc i).measurable).abs
  have hDb : ∀ i y, |(|H i y - h i y|)| ≤ M + M := fun i y => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hM i y) (hhM i y))
  have hpm : ∀ i : Fin K, Measurable fun p : Z × (Fin K → Y) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hGH := measurable_test F hF.measurable H hH
  have hGh := measurable_test F hF.measurable h fun i => (hhc i).measurable
  have hkey : ∀ ν : Measure (Z × (Fin K → Y)), IsProbabilityMeasure ν →
      |(∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂ν) - ∫ p, F p.1 * ∏ i : Fin K, h i (p.2 i) ∂ν| ≤
        C * M ^ K * ∑ i : Fin K, ∫ p, |H i (p.2 i) - h i (p.2 i)| ∂ν := by
    intro ν hν
    have hDi : ∀ i, Integrable (fun p : Z × (Fin K → Y) => |H i (p.2 i) - h i (p.2 i)|) ν :=
      fun i => wdr_integrable_of_abs_le ν _ ((hDm i).comp (hpm i)) (M + M) fun p => hDb i (p.2 i)
    rw [← integral_finsetSum _ fun i _ => hDi i, ← integral_const_mul,
      ← integral_sub (wdr_integrable_of_abs_le ν _ hGH _ (abs_test_le F C hC H M hM1 hM))
        (wdr_integrable_of_abs_le ν _ hGh _ (abs_test_le F C hC h M hM1 hhM))]
    refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun p => ?_)
    · exact ((wdr_integrable_of_abs_le ν _ hGH _ (abs_test_le F C hC H M hM1 hM)).sub
        (wdr_integrable_of_abs_le ν _ hGh _ (abs_test_le F C hC h M hM1 hhM))).abs
    · exact (integrable_finsetSum _ fun i _ => hDi i).const_mul _
    · exact abs_test_sub_le F C hC H h M hM1 hM hhM p
  have hsum : C * M ^ K * ∑ i : Fin K, ∫ y, |H i y - h i y| ∂m ≤ ε := by
    have h1 : ∑ i : Fin K, ∫ y, |H i y - h i y| ∂m ≤
        (K : ℝ) * (ε / (C * M ^ K * (K + 1))) := by
      refine (Finset.sum_le_sum fun i _ => hhε i).trans ?_
      simp
    refine (mul_le_mul_of_nonneg_left h1 hR.le).trans ?_
    have h2 : C * M ^ K * ((K : ℝ) * (ε / (C * M ^ K * (K + 1)))) = ε * (K / (K + 1)) := by
      generalize C * M ^ K = R at hR
      calc R * ((K : ℝ) * (ε / (R * (K + 1)))) = (R * R⁻¹) * (ε * (K / (K + 1))) := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
            ring
        _ = ε * (K / (K + 1)) := by rw [mul_inv_cancel₀ hR.ne', one_mul]
    rw [h2]
    have h3 : (K : ℝ) / (K + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ε * ((K : ℝ) / (K + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 hε.le
      _ = ε := mul_one ε
  refine ⟨fun ℓ => ∫ p, F p.1 * ∏ i : Fin K, h i (p.2 i) ∂(P ℓ),
    fun ℓ => C * M ^ K * ∑ i : Fin K, ∫ p, |H i (p.2 i) - h i (p.2 i)| ∂(P ℓ),
    ∫ p, F p.1 * ∏ i : Fin K, h i (p.2 i) ∂lam,
    C * M ^ K * ∑ i : Fin K, ∫ y, |H i y - h i y| ∂m, ?_, ?_, hsum,
    fun ℓ => hkey (P ℓ) (hP ℓ), ?_⟩
  · refine hlim _ ?_ ⟨_, abs_test_le F C hC h M hM1 hhM⟩
    refine (hF.comp continuous_fst).mul ?_
    exact continuous_finsetProd _ fun i _ =>
      (hhc i).comp ((continuous_apply i).comp continuous_snd)
  · exact (tendsto_finsetSum _ fun i _ =>
      hmarg i (fun y => |H i y - h i y|) (hDm i) ⟨_, hDb i⟩).const_mul _
  · refine (hkey lam inferInstance).trans (le_of_eq_of_le ?_ hsum)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := integral_map (μ := lam) (hpm i).aemeasurable
      (f := fun y => |H i y - h i y|) (hDm i).aestronglyMeasurable
    rw [hlam i] at h1
    exact h1.symm

/-- A law on `Z × (Fin K → Y)` is determined by products of continuous functions of the source and
bounded measurable functions of the slots. -/
private theorem law_ext {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [BorelSpace Z]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
    {K : ℕ} (ν ν' : Measure (Z × (Fin K → Y))) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ∀ (F : Z → ℝ) (H : Fin K → Y → ℝ), Continuous F →
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      ∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂ν = ∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂ν') :
    ν = ν' := by
  refine Measure.ext_of_integral_mul_prod_boundedContinuousFunction fun f g => ?_
  exact h f (fun i => g i) f.continuous fun i =>
    ⟨(g i).continuous.measurable, ‖g i‖, fun y => (g i).norm_coe_le_norm y⟩

private theorem exists_common_bound {Y : Type} {K : ℕ} (H : Fin K → Y → ℝ)
    (hH : ∀ i, ∃ M : ℝ, ∀ y, |H i y| ≤ M) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i y, |H i y| ≤ M := by
  choose M hM using hH
  refine ⟨1 + ∑ i : Fin K, |M i|, ?_, fun i y => ?_⟩
  · have : 0 ≤ ∑ i : Fin K, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  · have h1 : |M i| ≤ ∑ i : Fin K, |M i| :=
      Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := hM i y
    have h3 := le_abs_self (M i)
    linarith

/-- Existence, evaluation (3.5) and slot laws of a selected law, for any compact source and any
sequence of selectors along which the single slots converge. -/
private theorem exists_selected_law {Z Y : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m] {K : ℕ}
    (z : ℕ → Z) (θ : ℕ → Fin K → Y → Y) (hθ : ∀ n i, Measurable (θ n i))
    (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ)) (hs1 : ∀ ℓ y, 1 ≤ sel ℓ y)
    (hmarg : ∀ (i : Fin K) (H : Y → ℝ), Measurable H → (∃ C, ∀ y, |H y| ≤ C) →
      Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n => H (θ n i y)) ∂m) atTop
        (𝓝 (∫ y, H y ∂m))) :
    ∃ (lam : Measure (Z × (Fin K → Y))) (_ : IsProbabilityMeasure lam) (sub : ℕ → ℕ),
      StrictMono sub ∧ (∀ i : Fin K, lam.map (fun p => p.2 i) = m) ∧
      ∀ (F : Z → ℝ) (H : Fin K → Y → ℝ), Continuous F →
        (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
        Tendsto (fun ℓ => ∫ y, cesaro (sel (sub ℓ) y) (fun n : ℕ =>
          F (z n) * ∏ i : Fin K, H i (θ n i y)) ∂m) atTop
          (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_compact_topology Y
  letI := τ
  haveI := h1
  haveI := h2
  haveI := h3
  haveI := h4
  let Φ : ℕ → Y → Z × (Fin K → Y) := fun n y => (z n, fun i => θ n i y)
  have hΦ : ∀ n, Measurable (Φ n) := fun n =>
    measurable_const.prodMk (measurable_pi_iff.mpr fun i => hθ n i)
  haveI : ∀ ℓ, IsMarkovKernel (selKernel Φ hΦ (sel ℓ) (hsm ℓ)) := fun ℓ =>
    selKernel_markov Φ hΦ (sel ℓ) (hsm ℓ) (hs1 ℓ)
  have hPp : ∀ ℓ, IsProbabilityMeasure (m.bind (selKernel Φ hΦ (sel ℓ) (hsm ℓ))) := fun ℓ =>
    inferInstance
  let P : ℕ → ProbabilityMeasure (Z × (Fin K → Y)) := fun ℓ =>
    ⟨m.bind (selKernel Φ hΦ (sel ℓ) (hsm ℓ)), hPp ℓ⟩
  obtain ⟨lamP, sub, hsub, hlimP⟩ := CompactSpace.tendsto_subseq P
  have hev : ∀ (ℓ : ℕ) (G : Z × (Fin K → Y) → ℝ), Measurable G → (∃ C, ∀ p, |G p| ≤ C) →
      ∫ p, G p ∂(m.bind (selKernel Φ hΦ (sel ℓ) (hsm ℓ))) =
        ∫ y, cesaro (sel ℓ y) (fun n => G (Φ n y)) ∂m := by
    intro ℓ G hG hGb
    obtain ⟨C, hC⟩ := hGb
    exact integral_selLaw m Φ hΦ (sel ℓ) (hsm ℓ) (hs1 ℓ) G hG C hC
  have hlim : ∀ G : Z × (Fin K → Y) → ℝ, Continuous G → (∃ C, ∀ p, |G p| ≤ C) →
      Tendsto (fun ℓ => ∫ p, G p ∂(m.bind (selKernel Φ hΦ (sel (sub ℓ)) (hsm (sub ℓ))))) atTop
        (𝓝 (∫ p, G p ∂(lamP : Measure (Z × (Fin K → Y))))) := by
    intro G hG _
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimP)
      (BoundedContinuousFunction.mkOfCompact ⟨G, hG⟩)
  have hmarg' : ∀ (i : Fin K) (H : Y → ℝ), Measurable H → (∃ C, ∀ y, |H y| ≤ C) →
      Tendsto (fun ℓ => ∫ p, H (p.2 i) ∂(m.bind (selKernel Φ hΦ (sel (sub ℓ)) (hsm (sub ℓ)))))
        atTop (𝓝 (∫ y, H y ∂m)) := by
    intro i H hH hHb
    refine ((hmarg i H hH hHb).comp hsub.tendsto_atTop).congr fun ℓ => ?_
    refine (hev (sub ℓ) (fun p => H (p.2 i))
      (hH.comp ((measurable_pi_apply i).comp measurable_snd)) ?_).symm
    obtain ⟨C, hC⟩ := hHb
    exact ⟨C, fun p => hC _⟩
  have hslots := limit_marginal m (lamP : Measure (Z × (Fin K → Y))) _ hlim hmarg'
  refine ⟨(lamP : Measure (Z × (Fin K → Y))), inferInstance, sub, hsub, hslots, ?_⟩
  intro F H hF hH
  obtain ⟨M, hM1, hM⟩ := exists_common_bound H fun i => (hH i).2
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ w, |F w| ≤ C := by
    refine ⟨‖(⟨F, hF⟩ : C(Z, ℝ))‖ + 1, by positivity, fun w => ?_⟩
    have := (⟨F, hF⟩ : C(Z, ℝ)).norm_coe_le_norm w
    rw [Real.norm_eq_abs] at this
    exact this.trans (by linarith)
  refine (limit_eval m (lamP : Measure (Z × (Fin K → Y))) _ (fun ℓ => hPp (sub ℓ)) hlim hmarg'
    hslots F hF C hC0 hC H (fun i => (hH i).1) M hM1 hM).congr fun ℓ => ?_
  exact hev (sub ℓ) _ (measurable_test F hF.measurable H fun i => (hH i).1)
    ⟨_, abs_test_le F C hC H M hM1 hM⟩

/-! #### Single slots, source slots and pairs of slots -/

private theorem tendsto_re_of_ofReal {c : ℕ → ℝ} {L : ℂ}
    (h : Tendsto (fun N => cesaro N (fun n => ((c n : ℝ) : ℂ))) atTop (𝓝 L)) :
    Tendsto (fun N => cesaro N c) atTop (𝓝 L.re) := by
  have h1 := (Complex.continuous_re.tendsto L).comp h
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply, cesaro_ofReal, Complex.ofReal_re]

private theorem memLp_top_ofReal {Y : Type} [MeasurableSpace Y] (m : Measure Y) (H : Y → ℝ)
    (hH : Measurable H) (M : ℝ) (hM : ∀ y, |H y| ≤ M) :
    MemLp (fun y => ((H y : ℝ) : ℂ)) ⊤ m := by
  exact memLp_top_of_bound (Complex.measurable_ofReal.comp hH).aestronglyMeasurable M
    (ae_of_all _ fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hM y)

private theorem integral_comp_intIter {Y : Type} [MeasurableSpace Y] (m : Measure Y)
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S m m) (k : ℤ) (G : Y → ℝ) :
    ∫ y, G (intIter S k y) ∂m = ∫ y, G y ∂m := by
  exact (measurePreserving_intIterEquiv S hS k).integral_comp' G

/-- One slot with a source weight that averages to `J`. -/
private theorem source_slot_limit {Y : Type} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S m m) (k : ℤ)
    (w : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |w n| ≤ C) (J : ℝ)
    (hw : Tendsto (fun N => cesaro N w) atTop (𝓝 J))
    (H : Y → ℝ) (hH : Measurable H) (M : ℝ) (hM : ∀ y, |H y| ≤ M)
    (hconv : ∀ᵐ y ∂m, ∃ l : ℝ,
      Tendsto (fun N => cesaro N (fun n : ℕ => w n * H (intIter S (k * n) y))) atTop (𝓝 l))
    (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ))
    (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y) :
    Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ => w n * H (intIter S (k * n) y)) ∂m)
      atTop (𝓝 (J * ∫ y, H y ∂m)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : ∀ n : ℕ, Measurable fun y => w n * H (intIter S (k * n) y) := fun n =>
    (hH.comp (measurable_intIter S _)).const_mul _
  have hb : ∀ (n : ℕ) (y : Y), |w n * H (intIter S (k * n) y)| ≤ C * M := fun n y => by
    rw [abs_mul]
    exact mul_le_mul (hC n) (hM _) (abs_nonneg _) hC0
  refine tendsto_integral_sel m sel hsm hsel (fun n y => w n * H (intIter S (k * n) y)) hm
    (max (C * M) 0) (le_max_right _ _) (fun n y => (hb n y).trans (le_max_left _ _)) hconv _ ?_
  refine (hw.mul_const (∫ y, H y ∂m)).congr fun N => ?_
  rw [integral_cesaro m N _ fun n => wdr_integrable_of_abs_le m _ (hm n) _ (hb n),
    ← cesaro_mul_const]
  congr 1
  funext n
  rw [integral_const_mul, integral_comp_intIter m S hS (k * n) H]

private theorem invariantSigma_eq {Y : Type} [MeasurableSpace Y] (f : Y → Y) :
    StatLean.TimeSeries.invariantSigma f = MeasurableSpace.invariants f := by
  exact MeasurableSpace.ext fun _ => Iff.rfl
/-- The limit of the unweighted averages of a pair of slots. -/
private theorem pair_integral_limit {Y : Type} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (S : Y ≃ᵐ Y) (hS : MeasurePreserving S m m) (k k' : ℤ)
    (H H' : Y → ℝ) (hH : Measurable H) (hH' : Measurable H') (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y, |H y| ≤ M) (hM' : ∀ y, |H' y| ≤ M) :
    Tendsto (fun N => ∫ y, cesaro N (fun n : ℕ =>
        H (intIter S (k * n) y) * H' (intIter S (k' * n) y)) ∂m) atTop
      (𝓝 (∫ y, H y *
        (m[H' | MeasurableSpace.invariants (intIter S (k' - k) : Y → Y)]) y ∂m)) := by
  have hmp : MeasurePreserving (intIter S (k' - k)) m m := measurePreserving_intIter S hS _
  have hbk := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hmp
    (measurable_intIter S (k' - k)) (wdr_integrable_of_abs_le m H' hH' M hM')
  rw [invariantSigma_eq] at hbk
  have hav : ∀ N : ℕ, Measurable fun y => cesaro N (fun n : ℕ => H' (intIter S ((k' - k) * n) y)) :=
    fun N => measurable_cesaro_sel (fun n y => H' (intIter S ((k' - k) * n) y))
      (fun n => hH'.comp (measurable_intIter S _)) (fun _ => N) measurable_const
  have hlim : Tendsto (fun N : ℕ => ∫ y, H y *
      cesaro N (fun n : ℕ => H' (intIter S ((k' - k) * n) y)) ∂m) atTop
      (𝓝 (∫ y, H y *
        (m[H' | MeasurableSpace.invariants (intIter S (k' - k) : Y → Y)]) y ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M * M)
      (fun N => (hH.mul (hav N)).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun y => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM y) (abs_cesaro_le N _ M hM0 fun n => hM' _) (abs_nonneg _) hM0
    · filter_upwards [hbk] with y hy
      refine (hy.congr fun N => ?_).const_mul (H y)
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
      unfold cesaro
      congr 1
      exact Finset.sum_congr rfl fun n _ => congrArg H' (intIter_iterate S (k' - k) n y)
  refine hlim.congr fun N => ?_
  have hm1 : ∀ n : ℕ, Measurable fun y => H y * H' (intIter S ((k' - k) * n) y) := fun n =>
    hH.mul (hH'.comp (measurable_intIter S _))
  have hm2 : ∀ n : ℕ, Measurable fun y =>
      H (intIter S (k * n) y) * H' (intIter S (k' * n) y) := fun n =>
    (hH.comp (measurable_intIter S _)).mul (hH'.comp (measurable_intIter S _))
  have hbd : ∀ a c : ℝ, |a| ≤ M → |c| ≤ M → |a * c| ≤ M * M := fun a c ha hc => by
    rw [abs_mul]
    exact mul_le_mul ha hc (abs_nonneg _) hM0
  rw [integral_cesaro m N _ fun n => wdr_integrable_of_abs_le m _ (hm2 n) (M * M)
    fun y => hbd _ _ (hM _) (hM' _)]
  have e1 : (∫ y, H y * cesaro N (fun n : ℕ => H' (intIter S ((k' - k) * n) y)) ∂m) =
      ∫ y, cesaro N (fun n : ℕ => H y * H' (intIter S ((k' - k) * n) y)) ∂m :=
    integral_congr_ae (ae_of_all _ fun y => (cesaro_const_mul N _ _).symm)
  rw [e1, integral_cesaro m N _ fun n => wdr_integrable_of_abs_le m _ (hm1 n) (M * M)
    fun y => hbd _ _ (hM _) (hM' _)]
  congr 1
  funext n
  rw [← integral_comp_intIter m S hS (k * n) fun y => H y * H' (intIter S ((k' - k) * n) y)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change H (intIter S (k * n) y) * H' (intIter S ((k' - k) * n) (intIter S (k * n) y)) =
    H (intIter S (k * n) y) * H' (intIter S (k' * n) y)
  rw [← intIter_add]
  congr 3
  ring

private theorem pair_ae_converges (hPub : PublishedInputs) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S m m) (k k' : ℤ) (H H' : Y → ℝ) (hH : Measurable H)
    (hH' : Measurable H') (M : ℝ) (hM : ∀ y, |H y| ≤ M) (hM' : ∀ y, |H' y| ≤ M) :
    ∀ᵐ y ∂m, ∃ l : ℝ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      H (intIter S (k * n) y) * H' (intIter S (k' * n) y))) atTop (𝓝 l) := by
  have hg : ∀ i : Fin 2, MemLp ((![fun y => ((H y : ℝ) : ℂ), fun y => ((H' y : ℝ) : ℂ)] :
      Fin 2 → Y → ℂ) i) ⊤ m := by
    intro i
    fin_cases i
    · exact memLp_top_ofReal m H hH M hM
    · exact memLp_top_ofReal m H' hH' M hM'
  filter_upwards [hPub.ghwxz26_thm_1_1 Y m S hS 2 ![k, k'] _ hg] with y hy
  obtain ⟨L, hL⟩ := hy
  refine ⟨L.re, tendsto_re_of_ofReal (hL.congr fun N => ?_)⟩
  congr 1
  funext n
  rw [Fin.prod_univ_two, Complex.ofReal_mul]
  rfl

private theorem slot_ae_converges (hPub : PublishedInputs) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S m m) (k : ℤ) (H : Y → ℝ) (hH : Measurable H)
    (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ y, |H y| ≤ M) :
    ∀ᵐ y ∂m, ∃ l : ℝ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      (1 : ℝ) * H (intIter S (k * n) y))) atTop (𝓝 l) := by
  exact pair_ae_converges hPub m S hS 0 k (fun _ => 1) H measurable_const hH M
    (fun _ => by simpa using hM1) hM

/-- Property (a) of an admissible orbit at `d = 1`, `t = 0`, for real functions. -/
private theorem source_average (O : OrbitSpace) (hO : AdmissibleOrbit O) :
    ∃ J : C(O.Space, ℝ) → ℝ, ∀ F : C(O.Space, ℝ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F (O.point n))) atTop (𝓝 (J F)) := by
  obtain ⟨-, mW, hW, -, hF, -⟩ := hO 1 one_pos 0
  refine ⟨fun F => (∫ w, ((F w : ℝ) : ℂ) ∂mW).re, fun F => ?_⟩
  have h := hF ⟨fun w => ((F w : ℝ) : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  refine tendsto_re_of_ofReal (h.congr fun N => ?_)
  congr 1
  funext n
  change ((F (O.point (((1 : ℕ) : ℤ) * (n : ℤ) + 0)) : ℝ) : ℂ) = ((F (O.point n) : ℝ) : ℂ)
  rw [Nat.cast_one, one_mul, add_zero]

/-- Property (b) of an admissible orbit at `d = 1`, `t = 0`, for real functions. -/
private theorem source_ae_converges (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (F : C(O.Space, ℝ)) {Y : Type} [MeasurableSpace Y] (m : Measure Y) [IsProbabilityMeasure m]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S m m) (k : ℤ) (H : Y → ℝ) (hH : Measurable H)
    (M : ℝ) (hM : ∀ y, |H y| ≤ M) :
    ∀ᵐ y ∂m, ∃ l : ℝ, Tendsto (fun N => cesaro N (fun n : ℕ =>
      F (O.point n) * H (intIter S (k * n) y))) atTop (𝓝 l) := by
  obtain ⟨-, mW, hW, -, -, hb, -⟩ := hO 1 one_pos 0
  have h := hb ⟨fun w => ((F w : ℝ) : ℂ), Complex.continuous_ofReal.comp F.continuous⟩ Y m
    (intIter S k) (measurePreserving_intIter S hS k) (fun y => ((H y : ℝ) : ℂ))
    (memLp_top_ofReal m H hH M hM)
  filter_upwards [h] with y hy
  obtain ⟨L, hL⟩ := hy
  refine ⟨L.re, tendsto_re_of_ofReal (hL.congr fun N => ?_)⟩
  congr 1
  funext n
  change ((F (O.point (((1 : ℕ) : ℤ) * (n : ℤ) + 0)) : ℝ) : ℂ) *
    ((H ((intIter S k)^[n] y) : ℝ) : ℂ) = ((F (O.point n) * H (intIter S (k * n) y) : ℝ) : ℂ)
  rw [Nat.cast_one, one_mul, add_zero, intIter_iterate, Complex.ofReal_mul]

private theorem homeo_point (O : OrbitSpace) (n : ℤ) :
    O.homeo (O.point n) = O.point (n + 1) := by
  funext i
  change (O.U i).toEquiv (((O.U i).toEquiv ^ n) (O.z₀ i)) = ((O.U i).toEquiv ^ (n + 1)) (O.z₀ i)
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private theorem abs_source_le (O : OrbitSpace) (F : C(O.Space, ℝ)) (w : O.Space) :
    |F w| ≤ ‖F‖ := by
  have h := F.norm_coe_le_norm w
  rwa [Real.norm_eq_abs] at h

/-- The evaluation (3.5) and the convergence of the selectors give invariance under the shift. -/
private theorem selected_law_invariant (O : OrbitSpace) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y) {K : ℕ}
    (b : Fin K → ℤ) (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ))
    (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (lam : Measure (O.Space × (Fin K → Y))) [IsProbabilityMeasure lam]
    (hev : ∀ (F : O.Space → ℝ) (H : Fin K → Y → ℝ), Continuous F →
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter S (b i * n) y)) ∂m) atTop
        (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam))) :
    MeasurePreserving (selectedShift O Y S b) lam lam := by
  have hmeas : Measurable (selectedShift O Y S b) := (selectedShift O Y S b).measurable
  refine ⟨hmeas, ?_⟩
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_compact_topology Y
  letI := τ
  haveI := h1
  haveI := h2
  haveI := h3
  haveI := h4
  haveI : IsProbabilityMeasure (lam.map (selectedShift O Y S b)) := isProb_map hmeas
  refine law_ext _ _ fun F H hF hH => ?_
  obtain ⟨M, hM1, hM⟩ := exists_common_bound H fun i => (hH i).2
  have hC := abs_source_le O ⟨F, hF⟩
  have hGm := measurable_test F hF.measurable H fun i => (hH i).1
  rw [integral_map hmeas.aemeasurable hGm.aestronglyMeasurable]
  let c : ℕ → Y → ℝ := fun n y => F (O.point n) * ∏ i : Fin K, H i (intIter S (b i * n) y)
  have hcm : ∀ n, Measurable (c n) := fun n =>
    (Finset.measurable_fun_prod Finset.univ fun i _ =>
      (hH i).1.comp (measurable_intIter S _)).const_mul _
  have hcb : ∀ n y, |c n y| ≤ ‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K := fun n y =>
    abs_test_le F _ hC H M hM1 hM (O.point n, fun i => intIter S (b i * n) y)
  have e1 := hev F H hF hH
  have e2 := hev (fun w => F (O.homeo w)) (fun i y => H i (intIter S (b i) y))
    (hF.comp O.homeo.continuous) fun i =>
      ⟨(hH i).1.comp (measurable_intIter S _), M, fun y => hM i _⟩
  have e3 : ∀ (n : ℕ) (y : Y), F (O.homeo (O.point n)) *
      ∏ i : Fin K, H i (intIter S (b i) (intIter S (b i * n) y)) = c (n + 1) y := by
    intro n y
    change _ = F (O.point ((n + 1 : ℕ) : ℤ)) *
      ∏ i : Fin K, H i (intIter S (b i * ((n + 1 : ℕ) : ℤ)) y)
    rw [homeo_point, Nat.cast_add, Nat.cast_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← intIter_add]
    congr 2
    ring
  have e4 : Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n => c (n + 1) y) ∂m) atTop
      (𝓝 (∫ p, F (O.homeo p.1) * ∏ i : Fin K, H i (intIter S (b i) (p.2 i)) ∂lam)) := by
    refine e2.congr fun ℓ => ?_
    simp only [e3]
  have e5 : Tendsto (fun ℓ => (∫ y, cesaro (sel ℓ y) (fun n => c (n + 1) y) ∂m) -
      ∫ y, cesaro (sel ℓ y) (fun n => c n y) ∂m) atTop (𝓝 0) := by
    have hM0 : 0 ≤ ‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K := (abs_nonneg _).trans
      (hcb 0 (Classical.choice (nonempty_of_isProbabilityMeasure m)))
    have hi1 : ∀ ℓ, Integrable (fun y => cesaro (sel ℓ y) (fun n => c (n + 1) y)) m := fun ℓ =>
      wdr_integrable_of_abs_le m _ (measurable_cesaro_sel (fun n => c (n + 1))
        (fun n => hcm (n + 1)) (sel ℓ) (hsm ℓ)) _
        fun y => abs_cesaro_le _ _ _ hM0 fun n => hcb (n + 1) y
    have hi2 : ∀ ℓ, Integrable (fun y => cesaro (sel ℓ y) (fun n => c n y)) m := fun ℓ =>
      wdr_integrable_of_abs_le m _ (measurable_cesaro_sel c hcm (sel ℓ) (hsm ℓ)) _
        fun y => abs_cesaro_le _ _ _ hM0 fun n => hcb n y
    have hz : Tendsto (fun ℓ => ∫ y, (cesaro (sel ℓ y) (fun n => c (n + 1) y) -
        cesaro (sel ℓ y) (fun n => c n y)) ∂m) atTop (𝓝 (∫ _y, (0 : ℝ) ∂m)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ => ‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K + ‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K)
        (fun ℓ => ((hi1 ℓ).sub (hi2 ℓ)).aestronglyMeasurable) (integrable_const _)
        (fun ℓ => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add
          (abs_cesaro_le _ _ _ hM0 fun n => hcb (n + 1) y)
          (abs_cesaro_le _ _ _ hM0 fun n => hcb n y))
      · have h5 : Tendsto (fun ℓ => sel ℓ y) atTop atTop := by
          refine tendsto_atTop.2 fun N => ?_
          obtain ⟨ℓ₀, h⟩ := hsel N
          filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ using h ℓ hℓ y
        have h6 : Tendsto (fun ℓ => ((sel ℓ y : ℕ) : ℝ)⁻¹ *
            (2 * (‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K))) atTop (𝓝 0) := by
          have h7 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
            (tendsto_natCast_atTop_atTop.comp h5)).mul_const
              (2 * (‖(⟨F, hF⟩ : C(O.Space, ℝ))‖ * M ^ K))
          rw [zero_mul] at h7
          exact h7
        refine squeeze_zero_norm (fun ℓ => ?_) h6
        rw [Real.norm_eq_abs]
        exact abs_cesaro_shift_le (sel ℓ y) (fun n => c n y) _ fun n => hcb n y
    rw [integral_zero] at hz
    exact hz.congr fun ℓ => integral_sub (hi1 ℓ) (hi2 ℓ)
  have e6 := tendsto_nhds_unique e5 (e4.sub e1)
  exact sub_eq_zero.mp e6.symm

private theorem slot_ite {Y : Type} [MeasurableSpace Y] {p : Prop} [Decidable p] (H H' : Y → ℝ)
    (h : Measurable H ∧ ∃ M : ℝ, ∀ y, |H y| ≤ M) (h' : Measurable H' ∧ ∃ M : ℝ, ∀ y, |H' y| ≤ M) :
    Measurable (fun y => if p then H y else H' y) ∧
      ∃ M : ℝ, ∀ y, |if p then H y else H' y| ≤ M := by
  by_cases hp : p
  · simpa only [if_pos hp] using h
  · simpa only [if_neg hp] using h'

private theorem slot_const {Y : Type} [MeasurableSpace Y] :
    Measurable (fun _ : Y => (1 : ℝ)) ∧ ∃ M : ℝ, ∀ _y : Y, |(1 : ℝ)| ≤ M := by
  exact ⟨measurable_const, 1, fun _ => by simp⟩

private theorem slot_limit (hPub : PublishedInputs) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S m m) (k : ℤ) (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ))
    (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (H : Y → ℝ) (hH : Measurable H) (hHb : ∃ C, ∀ y, |H y| ≤ C) :
    Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ => H (intIter S (k * n) y)) ∂m) atTop
      (𝓝 (∫ y, H y ∂m)) := by
  obtain ⟨M, hM⟩ := hHb
  have hM' : ∀ y, |H y| ≤ max M 1 := fun y => (hM y).trans (le_max_left _ _)
  have hw : Tendsto (fun N => cesaro N (fun _ : ℕ => (1 : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using (cesaro_const hN 1).symm
  have h := source_slot_limit m S hS k (fun _ => 1) 1 (fun _ => by simp) 1 hw H hH (max M 1) hM'
    (slot_ae_converges hPub m S hS k H hH (max M 1) (le_max_right _ _) hM') sel hsm hsel
  simpa only [one_mul] using h

/-- One slot of the selected law is independent of the source. -/
private theorem selected_source_slot (O : OrbitSpace) (hO : AdmissibleOrbit O)
    {Y : Type} [MeasurableSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y)
    (hS : MeasurePreserving S m m) {K : ℕ} (b : Fin K → ℤ) (sel : ℕ → Y → ℕ)
    (hsm : ∀ ℓ, Measurable (sel ℓ)) (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (lam : Measure (O.Space × (Fin K → Y))) [IsProbabilityMeasure lam]
    (hev : ∀ (F : O.Space → ℝ) (H : Fin K → Y → ℝ), Continuous F →
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter S (b i * n) y)) ∂m) atTop
        (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (F : C(O.Space, ℝ)) (i : Fin K) (H : Y → ℝ) (hH : Measurable H)
    (hHb : ∃ M : ℝ, ∀ y, |H y| ≤ M) :
    ∫ p, F p.1 * H (p.2 i) ∂lam =
      (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂m) := by
  obtain ⟨J, hJ⟩ := source_average O hO
  have key : ∀ H : Y → ℝ, Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = J F * ∫ y, H y ∂m := by
    intro H hH hHb
    have h1 := hev F (fun j y => if j = i then H y else 1) F.continuous fun j =>
      slot_ite H (fun _ => 1) ⟨hH, hHb⟩ slot_const
    simp only [slot_prod_one] at h1
    obtain ⟨M, hM⟩ := hHb
    exact tendsto_nhds_unique h1 (source_slot_limit m S hS (b i) (fun n => F (O.point n)) ‖F‖
      (fun n => abs_source_le O F _) (J F) (hJ F) H hH M hM
      (source_ae_converges O hO F m S hS (b i) H hH M hM) sel hsm hsel)
  have h2 : ∫ w, F w ∂(lam.map Prod.fst) = J F := by
    rw [integral_map measurable_fst.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    have h3 := key (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simpa using h3
  rw [h2]
  exact key H hH hHb

/-- The two-slot formula (3.6). -/
private theorem selected_two_slot (hPub : PublishedInputs) (O : OrbitSpace)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (m : Measure Y) [IsProbabilityMeasure m]
    (S : Y ≃ᵐ Y) (hS : MeasurePreserving S m m) {K : ℕ} (b : Fin K → ℤ) (sel : ℕ → Y → ℕ)
    (hsm : ∀ ℓ, Measurable (sel ℓ)) (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (lam : Measure (O.Space × (Fin K → Y)))
    (hev : ∀ (F : O.Space → ℝ) (H : Fin K → Y → ℝ), Continuous F →
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter S (b i * n) y)) ∂m) atTop
        (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (i j : Fin K) (hij : i ≠ j) (Hi Hj : Y → ℝ) (hi : Measurable Hi)
    (hib : ∃ M : ℝ, ∀ y, |Hi y| ≤ M) (hj : Measurable Hj) (hjb : ∃ M : ℝ, ∀ y, |Hj y| ≤ M) :
    ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
      ∫ y, Hi y * (m[Hj | MeasurableSpace.invariants (intIter S (b j - b i) : Y → Y)]) y ∂m := by
  have h1 := hev (fun _ => 1) (fun k y => if k = i then Hi y else if k = j then Hj y else 1)
    continuous_const fun k => slot_ite Hi (fun y => if k = j then Hj y else 1) ⟨hi, hib⟩
      (slot_ite Hj (fun _ => 1) ⟨hj, hjb⟩ slot_const)
  simp only [slot_prod_two i j hij, one_mul] at h1
  obtain ⟨M₁, hM₁⟩ := hib
  obtain ⟨M₂, hM₂⟩ := hjb
  have hM0 : 0 ≤ max (max M₁ M₂) 0 := le_max_right _ _
  have ha : ∀ y, |Hi y| ≤ max (max M₁ M₂) 0 := fun y =>
    (hM₁ y).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc : ∀ y, |Hj y| ≤ max (max M₁ M₂) 0 := fun y =>
    (hM₂ y).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine tendsto_nhds_unique h1 (tendsto_integral_sel m sel hsm hsel
    (fun n y => Hi (intIter S (b i * n) y) * Hj (intIter S (b j * n) y))
    (fun n => (hi.comp (measurable_intIter S _)).mul (hj.comp (measurable_intIter S _)))
    (max (max M₁ M₂) 0 * max (max M₁ M₂) 0) (mul_nonneg hM0 hM0) (fun n y => ?_)
    (pair_ae_converges hPub m S hS (b i) (b j) Hi Hj hi hj _ ha hc) _
    (pair_integral_limit m S hS (b i) (b j) Hi Hj hi hj _ hM0 ha hc))
  rw [abs_mul]
  exact mul_le_mul (ha _) (hc _) (abs_nonneg _) hM0

/-- **Lemma 3.4** (Existence and low marginals of selected laws):
for any admissible orbit `O`, `AuxSystem A`, distinct nonzero speeds `b : Fin K → ℤ`, and good
selector `L`, there exists a subsequence `φ : ℕ → ℕ` (strictly increasing) and a
`(U × S_I)`-invariant Borel probability measure `lam` on `O.Space × (Fin K → A.Y)` satisfying:
- evaluation identity (3.5) for all `F ∈ C(O.Space, ℝ)` and bounded measurable `H_i : A.Y → ℝ`;
- `W`-marginal equals `mW` (from `AdmissibleOrbit O` at `d = 1, t = 0`);
- `(W, y_i)`-marginal equals `mW.prod A.m` for every `i`;
- two-slot identity (3.6) for distinct `i ≠ j`. -/
theorem lem_3_4_sel_exist
    (hPub : PublishedInputs)
    (O : OrbitSpace) (hO : AdmissibleOrbit O)
    (A : AuxSystem) {K : ℕ} (hK : 1 ≤ K) (b : Fin K → ℤ)
    (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (L : ℕ → A.X 0 → ℕ) (hL : IsGoodSelector L) :
    ∃ (lam : Measure (O.Space × (Fin K → A.Y))) (_ : IsProbabilityMeasure lam)
      (sub : ℕ → ℕ), StrictMono sub ∧
      MeasurePreserving (selectedShift O A.Y A.S b) lam lam ∧
      (∀ (F : C(O.Space, ℝ)) (H : Fin K → A.Y → ℝ),
        (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
        Tendsto (fun ℓ =>
          ∫ y, cesaro (L (sub ℓ) (A.x 0 y)) (fun n : ℕ =>
            F (O.point n) * ∏ i : Fin K, H i (intIter A.S (b i * n) y)) ∂A.m)
          atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam))) ∧
      (∀ i : Fin K, lam.map (fun p => p.2 i) = A.m) ∧
      (∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
        Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
        ∫ p, F p.1 * H (p.2 i) ∂lam =
          (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m)) ∧
      (∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
        Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
        Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
        ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
          ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
            ∂A.m) := by
  have hsm : ∀ ℓ, Measurable fun y => L ℓ (A.x 0 y) := fun ℓ =>
    (hL.1 ℓ).1.comp (A.hx_mp 0).measurable
  have hs1 : ∀ ℓ y, 1 ≤ L ℓ (A.x 0 y) := fun ℓ y => (hL.1 ℓ).2 _
  have hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ L ℓ (A.x 0 y) := fun N => by
    obtain ⟨ℓ₀, h⟩ := hL.2.1 N
    exact ⟨ℓ₀, fun ℓ hℓ y => h ℓ hℓ _⟩
  obtain ⟨lam, hlam, sub, hsub, hslot, hev⟩ := exists_selected_law A.m
    (fun n : ℕ => O.point n) (fun (n : ℕ) (i : Fin K) => intIter A.S (b i * n))
    (fun n i => measurable_intIter A.S _) (fun ℓ y => L ℓ (A.x 0 y)) hsm hs1
    (fun i H hH hHb => slot_limit hPub A.m A.S A.hS (b i) _ hsm hsel H hH hHb)
  have hsm' : ∀ ℓ, Measurable fun y => L (sub ℓ) (A.x 0 y) := fun ℓ => hsm (sub ℓ)
  have hsel' : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ L (sub ℓ) (A.x 0 y) := fun N => by
    obtain ⟨ℓ₀, h⟩ := hsel N
    exact ⟨ℓ₀, fun ℓ hℓ y => h (sub ℓ) (le_trans hℓ hsub.le_apply) y⟩
  exact ⟨lam, hlam, sub, hsub,
    selected_law_invariant O A.m A.S b _ hsm' hsel' lam hev,
    fun F H hH => hev F H F.continuous hH, hslot,
    fun F i H hH hHb =>
      selected_source_slot O hO A.m A.S A.hS b _ hsm' hsel' lam hev F i H hH hHb,
    fun i j hij Hi Hj hi hib hj hjb =>
      selected_two_slot hPub O A.m A.S A.hS b _ hsm' hsel' lam hev i j hij Hi Hj hi hib hj hjb⟩

/-! #### Section A: Sub-σ-algebras, conditional expectations, distal towers, and conditional-product RWM -/

theorem intIter_mul_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (a b : ℤ) (x : X) :
    intIter T (a * b) x = intIter (intIterEquiv T a) b x := by
  simp only [intIter, intIterEquiv, zpow_mul]

theorem aux_x_intIter (A : AuxSystem) (γ : Fin (A.p + 1)) (k : ℤ) (y : A.Y) :
    A.x γ (intIter A.S k y) = intIter (A.T γ) (A.q γ * k) (A.x γ y) := by
  induction k using Int.induction_on generalizing y with
  | zero => simp [intIter_zero]
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, intIter_add, intIter_one, A.hx_eq, ih,
      ← intIter_add]
    congr 1; ring
  | pred n ih =>
    have hinv : ∀ z, A.x γ (A.S.symm z) = intIter (A.T γ) (-A.q γ) (A.x γ z) := fun z => by
      have h1 := A.hx_eq γ (A.S.symm z)
      rw [A.S.apply_symm_apply] at h1
      have h2 := congrArg (intIter (A.T γ) (-A.q γ)) h1
      rw [← intIter_add, neg_add_cancel, intIter_zero] at h2
      exact h2.symm
    rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add]
    change A.x γ (A.S.symm (intIter A.S (-(n : ℤ)) y)) = _
    rw [hinv, ih, ← intIter_add]
    congr 1; ring

private theorem isInvFactor_bot {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) :
    IsInvFactor S (SubSigma.bot Y) := MeasurableSpace.comap_bot

theorem wdr_isInvFactor_top {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y) :
    IsInvFactor S (SubSigma.top Y) := S.measurableEmbedding.comap_eq

theorem wdr_isInvFactor_sup {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y)
    {A B : SubSigma Y} (hA : IsInvFactor S A) (hB : IsInvFactor S B) :
    IsInvFactor S (A.sup B) := by
  unfold IsInvFactor SubSigma.sup at *
  rw [MeasurableSpace.comap_sup, hA, hB]

theorem wdr_isInvFactor_iSup {Y : Type*} [MeasurableSpace Y] (S : Y ≃ᵐ Y)
    {ι : Sort*} {F : ι → SubSigma Y} (hF : ∀ i, IsInvFactor S (F i)) :
    IsInvFactor S (SubSigma.iSup F) := by
  unfold IsInvFactor SubSigma.iSup at *
  rw [MeasurableSpace.comap_iSup]
  exact iSup_congr hF

theorem isInvFactor_comap {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {R : Z ≃ᵐ Z} {S : Y ≃ᵐ Y} (π : Z → Y) (hπ : Measurable π) (heq : ∀ z, π (R z) = S (π z))
    {A : SubSigma Y} (hA : IsInvFactor S A) :
    IsInvFactor R (SubSigma.comap π hπ A) := by
  unfold IsInvFactor SubSigma.comap at *
  rw [MeasurableSpace.comap_comp]
  have h1 : (π ∘ R : Z → Y) = S ∘ π := funext heq
  rw [h1, ← MeasurableSpace.comap_comp, hA]

private theorem isInvFactor_symm {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y}
    {A : SubSigma Y} (hA : IsInvFactor S A) : IsInvFactor S.symm A := by
  unfold IsInvFactor at *
  have h1 : MeasurableSpace.comap (S.symm : Y → Y) (MeasurableSpace.comap (S : Y → Y) A.ms) = A.ms := by
    rw [MeasurableSpace.comap_comp]
    have : ((S : Y → Y) ∘ (S.symm : Y → Y)) = id := funext S.apply_symm_apply
    rw [this, MeasurableSpace.comap_id]
  simpa [hA] using h1

theorem isInvFactor_intIterEquiv {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y}
    {A : SubSigma Y} (hA : IsInvFactor S A) (k : ℤ) :
    IsInvFactor (intIterEquiv S k) A := by
  unfold IsInvFactor at *
  induction k using Int.induction_on with
  | zero =>
    have h0 : (intIterEquiv S 0 : Y → Y) = id := funext (intIter_zero S)
    rw [h0, MeasurableSpace.comap_id]
  | succ n ih =>
    have h1 : (intIterEquiv S ((n : ℤ) + 1) : Y → Y) = (S : Y → Y) ∘ (intIterEquiv S n : Y → Y) := by
      funext y; change intIter S ((n : ℤ) + 1) y = S (intIter S n y)
      rw [add_comm, intIter_add, intIter_one]
    rw [h1, ← MeasurableSpace.comap_comp, hA, ih]
  | pred n ih =>
    have h1 : (intIterEquiv S (-(n : ℤ) - 1) : Y → Y) =
        (S.symm : Y → Y) ∘ (intIterEquiv S (-(n : ℤ)) : Y → Y) := by
      funext y
      change intIter S (-(n : ℤ) - 1) y = S.symm (intIter S (-(n : ℤ)) y)
      rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add]
      simp [intIter]
    rw [h1, ← MeasurableSpace.comap_comp, isInvFactor_symm hA, ih]

private theorem isInvFactor_of_isDistalOver {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ B : SubSigma Y} (h : IsDistalOver ν S A₀ B) :
    IsInvFactor S B := by
  induction h with
  | base h0 => exact h0
  | compact _ hc => exact hc.2.1
  | limit _ _ ih => exact wdr_isInvFactor_iSup S ih

theorem isInvFactor_of_isDistalFactor {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {D : SubSigma Y} (h : IsDistalFactor ν S D) :
    IsInvFactor S D := isInvFactor_of_isDistalOver h

theorem measurable_of_isInvFactor {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y}
    {A : SubSigma Y} (hA : IsInvFactor S A) : Measurable[A.ms, A.ms] S := by
  intro s hs; rw [← hA]; exact ⟨s, hs, rfl⟩

private theorem measurable_symm_of_isInvFactor {Y : Type*} [MeasurableSpace Y] {S : Y ≃ᵐ Y}
    {A : SubSigma Y} (hA : IsInvFactor S A) : Measurable[A.ms, A.ms] S.symm :=
  measurable_of_isInvFactor (isInvFactor_symm hA)

private theorem integrable_of_bound_complex {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (g : Y → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ y, ‖g y‖ ≤ M) :
    Integrable g m :=
  Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)

theorem wdr_memLp_two_of_top {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    [IsProbabilityMeasure m] {E : Type*} [NormedAddCommGroup E] {f : Y → E}
    (hf : MemLp f ⊤ m) : MemLp f 2 m :=
  hf.mono_exponent (by simp)

private theorem prod_norm_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ∏ i ∈ s, ‖f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => norm_nonneg _) zero_le_one).trans (by norm_num)

private theorem memLp_indicator_const {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {s : Set Y} (hs : MeasurableSet s) (c : ℂ) :
    MemLp (s.indicator fun _ => c) ⊤ ν :=
  memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable ‖c‖
    (ae_of_all _ fun y => by by_cases hy : y ∈ s <;> simp [hy])

private theorem prod_ms_mono {α β : Type*} {m₁ m₁' : MeasurableSpace α}
    {m₂ m₂' : MeasurableSpace β} (h1 : m₁ ≤ m₁') (h2 : m₂ ≤ m₂') :
    m₁.prod m₂ ≤ m₁'.prod m₂' :=
  sup_le ((MeasurableSpace.comap_mono h1).trans le_sup_left)
    ((MeasurableSpace.comap_mono h2).trans le_sup_right)

theorem mp_integral_comp {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {lam : Measure Z} {ν : Measure Y} {π : Z → Y} (hπ : MeasurePreserving π lam ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Y → E) (hg : AEStronglyMeasurable g ν) :
    ∫ z, g (π z) ∂lam = ∫ y, g y ∂ν := by
  have h1 : ∫ y, g y ∂(lam.map π) = ∫ z, g (π z) ∂lam :=
    integral_map hπ.measurable.aemeasurable (hπ.map_eq.symm ▸ hg)
  rw [hπ.map_eq] at h1
  exact h1.symm

private theorem subSigma_ext {Y : Type*} [MeasurableSpace Y] {A B : SubSigma Y}
    (h : A.ms = B.ms) : A = B := by
  cases A; cases B; simp only [SubSigma.mk.injEq] at h ⊢; exact h

private theorem memLp_two_mul_top {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {c f : Y → ℂ} (hc : MemLp c ⊤ m) (hf : MemLp f 2 m) :
    MemLp (fun y => c y * f y) 2 m := by
  have hne : eLpNorm c ⊤ m ≠ ⊤ := hc.eLpNorm_ne_top
  set C : ℝ := (eLpNorm c ⊤ m).toReal
  have hC : ∀ᵐ y ∂m, ‖c y‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := m)] with y hy
    have h1 : ‖c y‖ₑ ≤ eLpNorm c ⊤ m := by rw [eLpNorm_exponent_top]; exact hy; exact hc.aestronglyMeasurable
    have h2 := ENNReal.toReal_mono hne h1
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    exact h2
  refine MemLp.mono' (hf.norm.const_mul C) (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hC] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

private theorem integrable_mul_top {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {c f : Y → ℂ} (hf : Integrable f m) (hc : MemLp c ⊤ m) :
    Integrable (fun y => f y * c y) m := by
  have hne : eLpNorm c ⊤ m ≠ ⊤ := hc.eLpNorm_ne_top
  set C : ℝ := (eLpNorm c ⊤ m).toReal
  have hC : ∀ᵐ y ∂m, ‖c y‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := m)] with y hy
    have h1 : ‖c y‖ₑ ≤ eLpNorm c ⊤ m := by rw [eLpNorm_exponent_top]; exact hy; exact hc.aestronglyMeasurable
    have h2 := ENNReal.toReal_mono hne h1
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    exact h2
  refine Integrable.mono' (hf.norm.const_mul C) (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards [hC] with y hy
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem condExp_ofReal_eq {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (D : SubSigma Y) (f : Y → ℝ) (hf : Integrable f m) :
    m[fun y => ((f y : ℝ) : ℂ) | D.ms] =ᵐ[m] fun y => ((m[f | D.ms] y : ℝ) : ℂ) := by
  have hfc : Integrable (fun y => ((f y : ℝ) : ℂ)) m := hf.ofReal
  refine (ae_eq_condExp_of_forall_setIntegral_eq D.le hfc
    (fun s _ _ => integrable_condExp.ofReal.integrableOn) (fun s hs _ => ?_)
    (Complex.continuous_ofReal.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable).symm
  have hL : ∫ y in s, ((m[f | D.ms] y : ℝ) : ℂ) ∂m = Complex.ofRealCLM (∫ y in s, m[f | D.ms] y ∂m) :=
    Complex.ofRealCLM.integral_comp_comm integrable_condExp.integrableOn
  have hR : ∫ y in s, ((f y : ℝ) : ℂ) ∂m = Complex.ofRealCLM (∫ y in s, f y ∂m) :=
    Complex.ofRealCLM.integral_comp_comm hf.integrableOn
  change ∫ y in s, ((m[f | D.ms] y : ℝ) : ℂ) ∂m = ∫ y in s, ((f y : ℝ) : ℂ) ∂m
  rw [hL, hR, setIntegral_condExp D.le hf hs]

private theorem condExp_re_eq {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (D : SubSigma Y) (f : Y → ℂ) (hf : Integrable f m) :
    m[fun y => (f y).re | D.ms] =ᵐ[m] fun y => (m[f | D.ms] y).re :=
  (Complex.reCLM.comp_condExp_comm hf (m := D.ms)).symm

private theorem condExp_im_eq {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    [IsProbabilityMeasure m] (D : SubSigma Y) (f : Y → ℂ) (hf : Integrable f m) :
    m[fun y => (f y).im | D.ms] =ᵐ[m] fun y => (m[f | D.ms] y).im :=
  (Complex.imCLM.comp_condExp_comm hf (m := D.ms)).symm

private theorem condExp_mul_complex_left {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    [IsProbabilityMeasure m] (D : SubSigma Y) (f g : Y → ℂ)
    (hf : StronglyMeasurable[D.ms] f) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (hg : Integrable g m) :
    m[fun y => f y * g y | D.ms] =ᵐ[m] fun y => f y * m[g | D.ms] y := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.choice (nonempty_of_isProbabilityMeasure m)))
  have hfr : StronglyMeasurable[D.ms] (fun y => (f y).re) := Complex.continuous_re.comp_stronglyMeasurable hf
  have hfi : StronglyMeasurable[D.ms] (fun y => (f y).im) := Complex.continuous_im.comp_stronglyMeasurable hf
  have hgr : Integrable (fun y => (g y).re) m := Complex.reCLM.integrable_comp hg
  have hgi : Integrable (fun y => (g y).im) m := Complex.imCLM.integrable_comp hg
  have hfr_b : ∀ y, |(f y).re| ≤ M := fun y => (Complex.abs_re_le_norm (f y)).trans (hM y)
  have hfi_b : ∀ y, |(f y).im| ≤ M := fun y => (Complex.abs_im_le_norm (f y)).trans (hM y)
  have hmul_int : ∀ (a b : Y → ℝ), StronglyMeasurable[D.ms] a → (∀ y, |a y| ≤ M) →
      Integrable b m → Integrable (fun y => a y * b y) m := fun a b ha haM hb =>
    Integrable.mono' (hb.norm.const_mul M)
      ((ha.mono D.le).aestronglyMeasurable.mul hb.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (haM y) (abs_nonneg _))
  have hfg_int : Integrable (fun y => f y * g y) m :=
    Integrable.mono' (hg.norm.const_mul M)
      ((hf.mono D.le).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
  have hre_fg := condExp_re_eq m D (fun y => f y * g y) hfg_int
  have him_fg := condExp_im_eq m D (fun y => f y * g y) hfg_int
  have hre_g := condExp_re_eq m D g hg
  have him_g := condExp_im_eq m D g hg
  have h1 := condExp_mul_of_stronglyMeasurable_left hfr (hmul_int _ _ hfr hfr_b hgr) hgr
  have h2 := condExp_mul_of_stronglyMeasurable_left hfi (hmul_int _ _ hfi hfi_b hgi) hgi
  have h3 := condExp_mul_of_stronglyMeasurable_left hfr (hmul_int _ _ hfr hfr_b hgi) hgi
  have h4 := condExp_mul_of_stronglyMeasurable_left hfi (hmul_int _ _ hfi hfi_b hgr) hgr
  have hsub := condExp_sub (hmul_int _ _ hfr hfr_b hgr) (hmul_int _ _ hfi hfi_b hgi) D.ms
  have hadd := condExp_add (hmul_int _ _ hfr hfr_b hgi) (hmul_int _ _ hfi hfi_b hgr) D.ms
  have hre_eq : (fun y => (f y * g y).re) = (fun y => (f y).re * (g y).re) - (fun y => (f y).im * (g y).im) := by
    funext y; simp [Complex.mul_re]
  have him_eq : (fun y => (f y * g y).im) = (fun y => (f y).re * (g y).im) + (fun y => (f y).im * (g y).re) := by
    funext y; simp [Complex.mul_im]
  rw [hre_eq] at hre_fg; rw [him_eq] at him_fg
  filter_upwards [hre_fg, him_fg, hre_g, him_g, h1, h2, h3, h4, hsub, hadd] with y
    hry hiy hrg hig h1y h2y h3y h4y hsuby haddy
  apply Complex.ext
  · rw [← hry, hsuby]; simp only [Pi.sub_apply]
    change m[(fun y => (f y).re) * (fun y => (g y).re) | D.ms] y -
      m[(fun y => (f y).im) * (fun y => (g y).im) | D.ms] y = _
    rw [h1y, h2y]; simp only [Pi.mul_apply, Complex.mul_re, ← hrg, ← hig]
  · rw [← hiy, haddy]; simp only [Pi.add_apply]
    change m[(fun y => (f y).re) * (fun y => (g y).im) | D.ms] y +
      m[(fun y => (f y).im) * (fun y => (g y).re) | D.ms] y = _
    rw [h3y, h4y]; simp only [Pi.mul_apply, Complex.mul_im, ← hrg, ← hig]

theorem condExp_comp_equiv_inv {Y : Type*} [mY : MeasurableSpace Y] {m : Measure Y}
    [IsProbabilityMeasure m] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S m m) {D : SubSigma Y}
    (hD : IsInvFactor S D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Y → E) (hf : Integrable f m) :
    m[fun y => f (S y) | D.ms] =ᵐ[m] fun y => (m[f | D.ms]) (S y) := by
  have hfS : Integrable (fun y => f (S y)) m := hS.integrable_comp_of_integrable hf
  have hsm : StronglyMeasurable[D.ms] (fun y => (m[f | D.ms]) (S y)) :=
    stronglyMeasurable_condExp.comp_measurable (measurable_of_isInvFactor hD)
  refine (ae_eq_condExp_of_forall_setIntegral_eq D.le hfS
    (fun s _ _ => (hS.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ => ?_) hsm.aestronglyMeasurable).symm
  have hs' : MeasurableSet[D.ms] (S '' s) := by
    have hpre : S.symm ⁻¹' s = S '' s := by
      ext y; constructor
      · intro hy; exact ⟨S.symm y, hy, S.apply_symm_apply y⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [← hpre]; exact measurable_symm_of_isInvFactor hD hs
  have hs_eq : S ⁻¹' (S '' s) = s := S.injective.preimage_image s
  have hA : ∫ y in s, (m[f | D.ms]) (S y) ∂m = ∫ y in S '' s, (m[f | D.ms]) y ∂m := by
    conv_lhs => rw [← hs_eq]
    exact hS.setIntegral_preimage_emb S.measurableEmbedding (m[f | D.ms]) (S '' s)
  have hB : ∫ y in s, f (S y) ∂m = ∫ y in S '' s, f y ∂m := by
    conv_lhs => rw [← hs_eq]
    exact hS.setIntegral_preimage_emb S.measurableEmbedding f (S '' s)
  change ∫ y in s, (m[f | D.ms]) (S y) ∂m = ∫ y in s, f (S y) ∂m
  rw [hA, hB, setIntegral_condExp D.le hf hs']

theorem condExp_comap_mp {Z Y : Type*} [mZ : MeasurableSpace Z] [mY : MeasurableSpace Y]
    {lam : Measure Z} [IsProbabilityMeasure lam] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Z → Y} (hπ : MeasurePreserving π lam ν) (D : SubSigma Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Y → E) (hf : Integrable f ν) :
    lam[fun z => f (π z) | (SubSigma.comap π hπ.measurable D).ms] =ᵐ[lam]
      fun z => (ν[f | D.ms]) (π z) := by
  have hD : (SubSigma.comap π hπ.measurable D).ms ≤ mZ := (SubSigma.comap π hπ.measurable D).le
  have hfπ : Integrable (fun z => f (π z)) lam := hπ.integrable_comp_of_integrable hf
  have hsm : StronglyMeasurable[(SubSigma.comap π hπ.measurable D).ms]
      (fun z => (ν[f | D.ms]) (π z)) :=
    stronglyMeasurable_condExp.comp_measurable (comap_measurable π)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hD hfπ
    (fun s _ _ => (hπ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ => ?_) hsm.aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have htY : MeasurableSet t := D.le t ht
  change ∫ z in π ⁻¹' t, (ν[f | D.ms]) (π z) ∂lam = ∫ z in π ⁻¹' t, f (π z) ∂lam
  rw [← integral_indicator (hπ.measurable htY), ← integral_indicator (hπ.measurable htY)]
  have h1 : (π ⁻¹' t).indicator (fun z => (ν[f | D.ms]) (π z)) =
      fun z => t.indicator (ν[f | D.ms]) (π z) := by
    ext z; by_cases hz : π z ∈ t <;> simp [hz]
  have h2 : (π ⁻¹' t).indicator (fun z => f (π z)) = fun z => t.indicator f (π z) := by
    ext z; by_cases hz : π z ∈ t <;> simp [hz]
  rw [h1, h2, mp_integral_comp hπ _ ((stronglyMeasurable_condExp.mono D.le).aestronglyMeasurable.indicator htY),
    mp_integral_comp hπ _ (hf.aestronglyMeasurable.indicator htY),
    integral_indicator htY, integral_indicator htY, setIntegral_condExp D.le hf ht]

/-- Given a measure-preserving map `π : Ω → X` and a `1`-bounded measurable `G : Ω → ℝ`,
constructs a `1`-bounded measurable `KG : X → ℝ` representing `E_lam(G | π)`. -/
theorem exists_condExp_pushforward {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {lam : Measure Ω} [IsProbabilityMeasure lam] {μ : Measure X} [IsProbabilityMeasure μ]
    (π : Ω → X) (hπ : MeasurePreserving π lam μ) (G : Ω → ℝ) (hG : Measurable G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    ∃ KG : X → ℝ, Measurable KG ∧ (∀ x, |KG x| ≤ 1) ∧
      ∀ h : X → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
        ∫ ω, h (π ω) * G ω ∂lam = ∫ x, h x * KG x ∂μ := by
  let Gp : Ω → ℝ := fun ω => max (G ω) 0
  let Gm : Ω → ℝ := fun ω => max (-G ω) 0
  have hGp_m : Measurable Gp := hG.max measurable_const
  have hGm_m : Measurable Gm := hG.neg.max measurable_const
  have hGp_0 : ∀ ω, 0 ≤ Gp ω := fun ω => le_max_right _ _
  have hGm_0 : ∀ ω, 0 ≤ Gm ω := fun ω => le_max_right _ _
  have hGp_1 : ∀ ω, Gp ω ≤ 1 := fun ω => max_le (le_of_abs_le (hGb ω)) zero_le_one
  have hGm_1 : ∀ ω, Gm ω ≤ 1 := fun ω => max_le (by linarith [neg_le_of_abs_le (hGb ω)]) zero_le_one
  have hG_eq : ∀ ω, G ω = Gp ω - Gm ω := fun ω => by
    dsimp [Gp, Gm]; rcases le_total (G ω) 0 with h | h <;> simp [max_eq_left, max_eq_right, h,
      neg_nonneg.mpr, neg_nonpos.mpr]
  have aux : ∀ (H : Ω → ℝ), Measurable H → (∀ ω, 0 ≤ H ω) → (∀ ω, H ω ≤ 1) →
      ∃ k : X → ℝ, Measurable k ∧ (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ 1) ∧
        ∀ h : X → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
          ∫ ω, h (π ω) * H ω ∂lam = ∫ x, h x * k x ∂μ := by
    intro H hH hH0 hH1
    let ν : Measure X := (lam.withDensity fun ω => ENNReal.ofReal (H ω)).map π
    have hν_le : ν ≤ μ := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.map_apply hπ.measurable hs, withDensity_apply _ (hπ.measurable hs)]
      calc ∫⁻ ω in π ⁻¹' s, ENNReal.ofReal (H ω) ∂lam
            ≤ ∫⁻ _ω in π ⁻¹' s, 1 ∂lam :=
              setLIntegral_mono' (hπ.measurable hs) fun ω _ => ENNReal.ofReal_le_one.mpr (hH1 ω)
        _ = lam (π ⁻¹' s) := by simp
        _ = μ s := hπ.measure_preimage hs.nullMeasurableSet
    have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν_le
    have hν_ac : ν ≪ μ := Measure.absolutelyContinuous_of_le hν_le
    let k0 : X → ℝ := fun x => (ν.rnDeriv μ x).toReal
    have hk0_m : Measurable k0 := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
    have hk0_le : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ 1 := Measure.rnDeriv_le_one_of_le hν_le
    let k : X → ℝ := fun x => max 0 (min 1 (k0 x))
    have hk_m : Measurable k := measurable_const.max (measurable_const.min hk0_m)
    have hk0 : ∀ x, 0 ≤ k x := fun x => le_max_left _ _
    have hk1 : ∀ x, k x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
    have hk_ae : k =ᵐ[μ] k0 := by
      filter_upwards [hk0_le] with x hx
      have hle : k0 x ≤ 1 := by simpa [k0] using ENNReal.toReal_mono ENNReal.one_ne_top hx
      have h0 : 0 ≤ k0 x := ENNReal.toReal_nonneg
      simp [k, min_eq_right hle, max_eq_right h0]
    have h_eq_set : ∀ s : Set X, MeasurableSet s →
        ∫ ω in π ⁻¹' s, H ω ∂lam = ∫ x in s, k x ∂μ := by
      intro s hs
      have hHi : IntegrableOn H (π ⁻¹' s) lam :=
        (wdr_integrable_of_abs_le lam H hH 1 fun ω => by rw [abs_of_nonneg (hH0 ω)]; exact hH1 ω).integrableOn
      have hki : IntegrableOn k s μ :=
        (wdr_integrable_of_abs_le μ k hk_m 1 fun x => by rw [abs_of_nonneg (hk0 x)]; exact hk1 x).integrableOn
      have h1 : ENNReal.ofReal (∫ ω in π ⁻¹' s, H ω ∂lam) = ν s := by
        rw [Measure.map_apply hπ.measurable hs, withDensity_apply _ (hπ.measurable hs)]
        exact ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)
      have h2 : ν s = ∫⁻ x in s, ν.rnDeriv μ x ∂μ := (Measure.setLIntegral_rnDeriv hν_ac s).symm
      have h3 : ENNReal.ofReal (∫ x in s, k x ∂μ) = ∫⁻ x in s, ν.rnDeriv μ x ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0)]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hk_ae, hk0_le] with x hkx hx
        have hkx' : k x = (ν.rnDeriv μ x).toReal := hkx
        rw [hkx', ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
      have hnn1 : 0 ≤ ∫ ω in π ⁻¹' s, H ω ∂lam := setIntegral_nonneg (hπ.measurable hs) fun ω _ => hH0 ω
      have hnn2 : 0 ≤ ∫ x in s, k x ∂μ := setIntegral_nonneg hs fun x _ => hk0 x
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp (h1.trans (h2.trans h3.symm))
    refine ⟨k, hk_m, hk0, hk1, fun h hh hhb => ?_⟩
    have h_ind : ∀ (c : ℝ) (s : Set X), MeasurableSet s →
        ∫ ω, (s.indicator (fun _ => c) (π ω)) * H ω ∂lam =
          ∫ x, (s.indicator (fun _ => c) x) * k x ∂μ := by
      intro c s hs
      have hL : (fun ω => s.indicator (fun _ => c) (π ω) * H ω) =
          (π ⁻¹' s).indicator (fun ω => c * H ω) := by
        ext ω; by_cases hω : π ω ∈ s <;> simp [hω]
      have hR : (fun x => s.indicator (fun _ => c) x * k x) = s.indicator (fun x => c * k x) := by
        ext x; by_cases hx : x ∈ s <;> simp [hx]
      rw [hL, hR, integral_indicator (hπ.measurable hs), integral_indicator hs,
        integral_const_mul, integral_const_mul, h_eq_set s hs]
    have hsf_bdd : ∀ sf' : SimpleFunc X ℝ, ∃ M : ℝ, ∀ x, |sf' x| ≤ M := fun sf' =>
      (sf'.map abs).exists_forall_le
    have h_sf : ∀ sf : SimpleFunc X ℝ,
        ∫ ω, sf (π ω) * H ω ∂lam = ∫ x, sf x * k x ∂μ := by
      intro sf
      refine SimpleFunc.induction (motive := fun sf =>
        ∫ ω, sf (π ω) * H ω ∂lam = ∫ x, sf x * k x ∂μ) ?_ ?_ sf
      · intro c s hs
        have h1 : ∀ x, SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0) x =
            s.indicator (fun _ => c) x := fun x => by by_cases hx : x ∈ s <;> simp [hx]
        simp_rw [h1]; exact h_ind c s hs
      · intro sf1 sf2 _ h1 h2
        simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
        have hi : ∀ sf' : SimpleFunc X ℝ, Integrable (fun ω => sf' (π ω) * H ω) lam := fun sf' => by
          obtain ⟨M, hM⟩ := hsf_bdd sf'
          refine wdr_integrable_of_abs_le lam _ ((sf'.measurable.comp hπ.measurable).mul hH)
            (max M 0) fun ω => ?_
          change |sf' (π ω) * H ω| ≤ max M 0
          rw [abs_mul, abs_of_nonneg (hH0 ω)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hH1 ω)).trans ((hM (π ω)).trans (le_max_left _ _))
        have hj : ∀ sf' : SimpleFunc X ℝ, Integrable (fun x => sf' x * k x) μ := fun sf' => by
          obtain ⟨M, hM⟩ := hsf_bdd sf'
          refine wdr_integrable_of_abs_le μ _ (sf'.measurable.mul hk_m) (max M 0) fun x => ?_
          change |sf' x * k x| ≤ max M 0
          rw [abs_mul, abs_of_nonneg (hk0 x)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hk1 x)).trans ((hM x).trans (le_max_left _ _))
        rw [integral_add (hi sf1) (hi sf2), integral_add (hj sf1) (hj sf2), h1, h2]
    have hh1 : Integrable h μ := wdr_integrable_of_abs_le μ h hh 1 hhb
    have hdiff_zero : ∀ ε : ℝ, 0 < ε →
        |(∫ ω, h (π ω) * H ω ∂lam) - ∫ x, h x * k x ∂μ| < ε := by
      intro ε hε
      obtain ⟨sf, hsf, -⟩ := (memLp_one_iff_integrable.mpr hh1).exists_simpleFunc_eLpNorm_sub_lt
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
      have hsf_int1 : Integrable (fun x => sf x) μ := by
        obtain ⟨M, hM⟩ := hsf_bdd sf
        exact wdr_integrable_of_abs_le μ sf sf.measurable (max M 0) fun x => (hM x).trans (le_max_left _ _)
      have hsf_int : ∫ x, |h x - sf x| ∂μ < ε / 2 := by
        have habs_int : Integrable (fun x => |h x - sf x|) μ := (hh1.sub hsf_int1).abs
        have h1 : eLpNorm (h - fun x => sf x) 1 μ = ENNReal.ofReal (∫ x, |h x - sf x| ∂μ) := by
          rw [eLpNorm_one_eq_lintegral_enorm (hh1.sub hsf_int1).aestronglyMeasurable,
            ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun x => abs_nonneg _)]
          refine lintegral_congr fun x => ?_
          change ‖h x - sf x‖ₑ = ENNReal.ofReal |h x - sf x|
          rw [← ofReal_norm, Real.norm_eq_abs]
        rw [h1] at hsf
        exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hsf
      have hsf_m : Integrable (fun x => sf x * k x) μ := by
        obtain ⟨M, hM⟩ := hsf_bdd sf
        refine wdr_integrable_of_abs_le μ _ (sf.measurable.mul hk_m) (max M 0) fun x => ?_
        change |sf x * k x| ≤ max M 0
        rw [abs_mul, abs_of_nonneg (hk0 x)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hk1 x)).trans ((hM x).trans (le_max_left _ _))
      have hsf_mL : Integrable (fun ω => sf (π ω) * H ω) lam := by
        obtain ⟨M, hM⟩ := hsf_bdd sf
        refine wdr_integrable_of_abs_le lam _ ((sf.measurable.comp hπ.measurable).mul hH) (max M 0) fun ω => ?_
        change |sf (π ω) * H ω| ≤ max M 0
        rw [abs_mul, abs_of_nonneg (hH0 ω)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hH1 ω)).trans ((hM (π ω)).trans (le_max_left _ _))
      have hhH_int : Integrable (fun ω => h (π ω) * H ω) lam :=
        wdr_integrable_of_abs_le lam _ ((hh.comp hπ.measurable).mul hH) 1 fun ω => by
          change |h (π ω) * H ω| ≤ 1
          rw [abs_mul, abs_of_nonneg (hH0 ω)]
          exact (mul_le_mul (hhb (π ω)) (hH1 ω) (hH0 ω) zero_le_one).trans (by norm_num)
      have hhk_int : Integrable (fun x => h x * k x) μ :=
        wdr_integrable_of_abs_le μ _ (hh.mul hk_m) 1 fun x => by
          change |h x * k x| ≤ 1
          rw [abs_mul, abs_of_nonneg (hk0 x)]
          exact (mul_le_mul (hhb x) (hk1 x) (hk0 x) zero_le_one).trans (by norm_num)
      have hL_diff : |(∫ ω, h (π ω) * H ω ∂lam) - ∫ ω, sf (π ω) * H ω ∂lam| ≤ ∫ x, |h x - sf x| ∂μ := by
        rw [← integral_sub hhH_int hsf_mL]
        refine abs_integral_le_integral_abs.trans ?_
        rw [← mp_integral_comp hπ (fun x => |h x - sf x|) (hh.sub sf.measurable).abs.aestronglyMeasurable]
        refine integral_mono (hhH_int.sub hsf_mL).abs (hπ.integrable_comp_of_integrable (hh1.sub hsf_int1).abs) fun ω => ?_
        change |h (π ω) * H ω - sf (π ω) * H ω| ≤ |h (π ω) - sf (π ω)|
        rw [← sub_mul, abs_mul, abs_of_nonneg (hH0 ω)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hH1 ω)
      have hR_diff : |(∫ x, sf x * k x ∂μ) - ∫ x, h x * k x ∂μ| ≤ ∫ x, |h x - sf x| ∂μ := by
        rw [← integral_sub hsf_m hhk_int]
        refine abs_integral_le_integral_abs.trans (integral_mono (hsf_m.sub hhk_int).abs (hh1.sub hsf_int1).abs fun x => ?_)
        change |sf x * k x - h x * k x| ≤ |h x - sf x|
        rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (hk0 x)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hk1 x)
      calc |(∫ ω, h (π ω) * H ω ∂lam) - ∫ x, h x * k x ∂μ|
            = |((∫ ω, h (π ω) * H ω ∂lam) - ∫ ω, sf (π ω) * H ω ∂lam) +
                ((∫ x, sf x * k x ∂μ) - ∫ x, h x * k x ∂μ)| := by rw [h_sf sf]; ring_nf
        _ ≤ |(∫ ω, h (π ω) * H ω ∂lam) - ∫ ω, sf (π ω) * H ω ∂lam| +
            |(∫ x, sf x * k x ∂μ) - ∫ x, h x * k x ∂μ| := abs_add_le _ _
        _ ≤ (∫ x, |h x - sf x| ∂μ) + (∫ x, |h x - sf x| ∂μ) := add_le_add hL_diff hR_diff
        _ < ε / 2 + ε / 2 := add_lt_add hsf_int hsf_int
        _ = ε := add_halves ε
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε => by linarith [hdiff_zero ε hε]) (abs_nonneg _)))
  obtain ⟨kp, hkp_m, hkp0, hkp1, hkp_int⟩ := aux Gp hGp_m hGp_0 hGp_1
  obtain ⟨km, hkm_m, hkm0, hkm1, hkm_int⟩ := aux Gm hGm_m hGm_0 hGm_1
  refine ⟨fun x => kp x - km x, hkp_m.sub hkm_m, fun x => ?_, fun h hh hhb => ?_⟩
  · rw [abs_le]; constructor <;> linarith [hkp0 x, hkp1 x, hkm0 x, hkm1 x]
  · have hi_p : Integrable (fun ω => h (π ω) * Gp ω) lam :=
      wdr_integrable_of_abs_le lam _ ((hh.comp hπ.measurable).mul hGp_m) 1 fun ω => by
        rw [abs_mul, abs_of_nonneg (hGp_0 ω)]
        exact (mul_le_mul (hhb (π ω)) (hGp_1 ω) (hGp_0 ω) zero_le_one).trans (by norm_num)
    have hi_m : Integrable (fun ω => h (π ω) * Gm ω) lam :=
      wdr_integrable_of_abs_le lam _ ((hh.comp hπ.measurable).mul hGm_m) 1 fun ω => by
        rw [abs_mul, abs_of_nonneg (hGm_0 ω)]
        exact (mul_le_mul (hhb (π ω)) (hGm_1 ω) (hGm_0 ω) zero_le_one).trans (by norm_num)
    have hj_p : Integrable (fun x => h x * kp x) μ :=
      wdr_integrable_of_abs_le μ _ (hh.mul hkp_m) 1 fun x => by
        rw [abs_mul, abs_of_nonneg (hkp0 x)]
        exact (mul_le_mul (hhb x) (hkp1 x) (hkp0 x) zero_le_one).trans (by norm_num)
    have hj_m : Integrable (fun x => h x * km x) μ :=
      wdr_integrable_of_abs_le μ _ (hh.mul hkm_m) 1 fun x => by
        rw [abs_mul, abs_of_nonneg (hkm0 x)]
        exact (mul_le_mul (hhb x) (hkm1 x) (hkm0 x) zero_le_one).trans (by norm_num)
    have hL : (fun ω => h (π ω) * G ω) = fun ω => h (π ω) * Gp ω - h (π ω) * Gm ω := by
      funext ω; rw [hG_eq ω, mul_sub]
    have hR : (fun x => h x * (kp x - km x)) = fun x => h x * kp x - h x * km x := by
      funext x; rw [mul_sub]
    rw [hL, hR, integral_sub hi_p hi_m, integral_sub hj_p hj_m, hkp_int h hh hhb, hkm_int h hh hhb]

private theorem exists_simpleFunc_l2_close_raw {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : Y → ℂ) (hf : MemLp f 2 ν) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ sf : SimpleFunc Y ℂ, eLpNorm (fun y => f y - sf y) 2 ν < ε := by
  obtain ⟨sf, hsf, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε
  exact ⟨sf, hsf⟩

/-- Every `L^2(B, ν)` function is approximated in `L^2(ν)` by `B`-measurable simple functions. -/
private theorem exists_simpleFunc_l2_close {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (B : SubSigma Y) (f : Y → ℂ)
    (hfB : AEStronglyMeasurable[B.ms] f ν) (hf2 : MemLp f 2 ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ sf : @SimpleFunc Y B.ms ℂ, (eLpNorm (fun y => f y - sf y) 2 ν).toReal < ε := by
  have hmk_sm : StronglyMeasurable[B.ms] (hfB.mk f) := hfB.stronglyMeasurable_mk
  have hmk_2 : MemLp (hfB.mk f) 2 ν := hf2.ae_eq hfB.ae_eq_mk
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hmk_trim : MemLp (m0 := B.ms) (hfB.mk f) 2 (ν.trim B.le) := by
    change eLpNorm (hfB.mk f) 2 (ν.trim B.le) < ⊤
    rw [eLpNorm_trim B.le hmk_sm]
    exact hmk_2.eLpNorm_lt_top
  obtain ⟨sf, hsf⟩ := @exists_simpleFunc_l2_close_raw Y B.ms (ν.trim B.le) (hfB.mk f)
    hmk_trim
    (ENNReal.ofReal ε) hε'
  refine ⟨sf, ?_⟩
  have hsm_diff : StronglyMeasurable[B.ms] (fun y => hfB.mk f y - sf y) :=
    hmk_sm.sub sf.stronglyMeasurable
  have hlt : eLpNorm (fun y => f y - sf y) 2 ν < ENNReal.ofReal ε := by
    have hcongr : eLpNorm (fun y => f y - sf y) 2 ν = eLpNorm (fun y => hfB.mk f y - sf y) 2 ν :=
      eLpNorm_congr_ae (hfB.ae_eq_mk.mono fun y hy => by simp [hy])
    rw [hcongr, ← eLpNorm_trim B.le hsm_diff]
    exact hsf
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

/-! #### Distal tower closure properties -/

private theorem isDistalOver_trans {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {S : Y ≃ᵐ Y} {A₀ A₁ A₂ : SubSigma Y}
    (h1 : IsDistalOver ν S A₀ A₁) (h2 : IsDistalOver ν S A₁ A₂) :
    IsDistalOver ν S A₀ A₂ := by
  induction h2 with
  | base _ => exact h1
  | compact _ hc ih => exact IsDistalOver.compact ih hc
  | limit hm _ ih => exact IsDistalOver.limit hm ih

private theorem isFiniteRankModule_intIterEquiv {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A B : SubSigma Y} {M : Set (Y → ℂ)}
    (hM : IsFiniteRankModule ν S A B M) (k : ℤ) :
    IsFiniteRankModule ν (intIterEquiv S k) A B M := by
  rcases hM with ⟨hA, hB, hAB, hmem, hinv, hadd, hmul, hgen⟩
  have hcomp : ∀ (m : ℤ) (f : Y → ℂ), f ∈ M → (f ∘ intIterEquiv S m) ∈ M := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro f hf
      have : f ∘ intIterEquiv S 0 = f := funext fun y => by simp [intIterEquiv_apply, intIter_zero]
      rwa [this]
    | succ n ih =>
      intro f hf
      have : f ∘ intIterEquiv S ((n : ℤ) + 1) = (f ∘ S) ∘ intIterEquiv S n := by
        funext y; simp only [Function.comp_apply, intIterEquiv_apply]
        rw [add_comm, intIter_add, intIter_one]
      rw [this]; exact ih (f ∘ S) (hinv f hf).1
    | pred n ih =>
      intro f hf
      have : f ∘ intIterEquiv S (-(n : ℤ) - 1) = (f ∘ S.symm) ∘ intIterEquiv S (-(n : ℤ)) := by
        funext y; simp only [Function.comp_apply, intIterEquiv_apply]
        rw [show -(n : ℤ) - 1 = (-1) + (-(n : ℤ)) by ring, intIter_add]
        simp [intIter]
      rw [this]; exact ih (f ∘ S.symm) (hinv f hf).2
  refine ⟨isInvFactor_intIterEquiv hA k, isInvFactor_intIterEquiv hB k, hAB, hmem, fun f hf => ?_,
    hadd, hmul, hgen⟩
  refine ⟨hcomp k f hf, ?_⟩
  have hsymm : (intIterEquiv S k).symm = intIterEquiv S (-k) := by
    ext y; change ((S.toEquiv ^ k)⁻¹ : Equiv.Perm Y) y = (S.toEquiv ^ (-k)) y; rw [zpow_neg]
  rw [hsymm]; exact hcomp (-k) f hf

theorem isDistalOver_intIterEquiv {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y ≃ᵐ Y} {A₀ B : SubSigma Y}
    (h : IsDistalOver ν S A₀ B) (k : ℤ) :
    IsDistalOver ν (intIterEquiv S k) A₀ B := by
  induction h with
  | base h0 => exact IsDistalOver.base (isInvFactor_intIterEquiv h0 k)
  | compact _ hc ih =>
    refine IsDistalOver.compact ih ⟨isInvFactor_intIterEquiv hc.1 k,
      isInvFactor_intIterEquiv hc.2.1 k, hc.2.2.1, fun f hfB hf2 ε hε => ?_⟩
    obtain ⟨M, g, hM, hgM, hdist⟩ := hc.2.2.2 f hfB hf2 ε hε
    exact ⟨M, g, isFiniteRankModule_intIterEquiv hM k, hgM, hdist⟩
  | limit hm _ ih => exact IsDistalOver.limit hm ih

/-- Given generators `e : Fin d → Y → ℂ` in `L^2(B, ν)` whose `S` and `S⁻¹` shifts lie in their
`A`-linear span, their full `A`-linear span in `L^2(B, ν)` is a finite-rank module. -/
private theorem isFiniteRankModule_span {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A B : SubSigma Y} (hA : IsInvFactor S A) (hB : IsInvFactor S B) (hAB : A.ms ≤ B.ms)
    {d : ℕ} (e : Fin d → Y → ℂ)
    (he : ∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ MemLp (e r) 2 ν)
    (heS : ∀ r, ∃ a : Fin d → Y → ℂ, (∀ s, Measurable[A.ms] (a s)) ∧
      (e r ∘ S) =ᵐ[ν] fun y => ∑ s : Fin d, a s y * e s y)
    (heSi : ∀ r, ∃ a : Fin d → Y → ℂ, (∀ s, Measurable[A.ms] (a s)) ∧
      (e r ∘ S.symm) =ᵐ[ν] fun y => ∑ s : Fin d, a s y * e s y) :
    let M : Set (Y → ℂ) := { f : Y → ℂ | AEStronglyMeasurable[B.ms] f ν ∧ MemLp f 2 ν ∧
      ∃ c : Fin d → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
        f =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y }
    IsFiniteRankModule ν S A B M := by
  intro M
  refine ⟨hA, hB, hAB, fun f hf => ⟨hf.1, hf.2.1⟩, fun f hf => ?_, fun f g hf hg => ?_,
    fun c f hcM hcInf hf => ?_, ⟨d, e, fun r => ?_, fun f hf => hf.2.2⟩⟩
  · rcases hf with ⟨hfB, hf2, c, hcM, hfeq⟩
    have hSinv : MeasurePreserving S.symm ν ν := hS.symm S
    choose aS haS haSeq using heS
    choose aSi haSi haSieq using heSi
    constructor
    · refine ⟨(hfB.stronglyMeasurable_mk.comp_measurable (measurable_of_isInvFactor hB)).aestronglyMeasurable.congr
        ((hS.quasiMeasurePreserving.ae_eq_comp hfB.ae_eq_mk).symm),
        hf2.comp_measurePreserving hS, ?_⟩
      refine ⟨fun s y => ∑ r : Fin d, c r (S y) * aS r s y,
        fun s => Finset.measurable_fun_sum Finset.univ fun r _ =>
          ((hcM r).comp (measurable_of_isInvFactor hA)).mul (haS r s), ?_⟩
      have h1 : (f ∘ S) =ᵐ[ν] fun y => ∑ r : Fin d, c r (S y) * (e r (S y)) :=
        hS.quasiMeasurePreserving.ae_eq_comp hfeq
      have h2 : ∀ᵐ y ∂ν, ∀ r : Fin d, e r (S y) = ∑ s : Fin d, aS r s y * e s y :=
        ae_all_iff.mpr haSeq
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hy1]; simp_rw [hy2, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    · refine ⟨(hfB.stronglyMeasurable_mk.comp_measurable (measurable_symm_of_isInvFactor hB)).aestronglyMeasurable.congr
        ((hSinv.quasiMeasurePreserving.ae_eq_comp hfB.ae_eq_mk).symm),
        hf2.comp_measurePreserving hSinv, ?_⟩
      refine ⟨fun s y => ∑ r : Fin d, c r (S.symm y) * aSi r s y,
        fun s => Finset.measurable_fun_sum Finset.univ fun r _ =>
          ((hcM r).comp (measurable_symm_of_isInvFactor hA)).mul (haSi r s), ?_⟩
      have h1 : (f ∘ S.symm) =ᵐ[ν] fun y => ∑ r : Fin d, c r (S.symm y) * (e r (S.symm y)) :=
        hSinv.quasiMeasurePreserving.ae_eq_comp hfeq
      have h2 : ∀ᵐ y ∂ν, ∀ r : Fin d, e r (S.symm y) = ∑ s : Fin d, aSi r s y * e s y :=
        ae_all_iff.mpr haSieq
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hy1]; simp_rw [hy2, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
  · rcases hf with ⟨hfB, hf2, cf, hcfM, hfeq⟩
    rcases hg with ⟨hgB, hg2, cg, hcgM, hgeq⟩
    refine ⟨hfB.add hgB, hf2.add hg2, fun r y => cf r y + cg r y,
      fun r => (hcfM r).add (hcgM r), ?_⟩
    filter_upwards [hfeq, hgeq] with y hyf hyg
    rw [hyf, hyg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  · rcases hf with ⟨hfB, hf2, cf, hcfM, hfeq⟩
    refine ⟨(hcM.mono hAB le_rfl).aestronglyMeasurable.mul hfB,
      memLp_two_mul_top hcInf hf2, fun r y => c y * cf r y,
      fun r => hcM.mul (hcfM r), ?_⟩
    filter_upwards [hfeq] with y hyf
    rw [hyf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · refine ⟨(he r).1, (he r).2, fun s _ => if s = r then (1 : ℂ) else 0,
      fun s => measurable_const, ae_of_all _ fun y => by simp⟩

/-- Closure under finite-rank approximation in `L^2(B, ν)`. -/
private theorem isCompactExtension_of_piSystem {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A B : SubSigma Y} (hA : IsInvFactor S A) (hB : IsInvFactor S B) (hAB : A.ms ≤ B.ms)
    (𝒮 : Set (Set Y)) (h𝒮_pi : IsPiSystem 𝒮) (h𝒮_gen : B.ms = MeasurableSpace.generateFrom 𝒮)
    (h𝒮_approx : ∀ s ∈ 𝒮, ∀ ε : ℝ, 0 < ε →
      ∃ (M : Set (Y → ℂ)) (g : Y → ℂ), IsFiniteRankModule ν S A B M ∧ g ∈ M ∧
        (eLpNorm (s.indicator (fun _ => (1 : ℂ)) - g) 2 ν).toReal < ε) :
    IsCompactExtension ν S A B := by
  refine ⟨hA, hB, hAB, ?_⟩
  let Approx : (Y → ℂ) → Prop := fun f => MemLp f 2 ν ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (M : Set (Y → ℂ)) (g : Y → ℂ), IsFiniteRankModule ν S A B M ∧ g ∈ M ∧
      (eLpNorm (f - g) 2 ν).toReal < ε
  have hApprox_const : ∀ c : ℂ, Approx (fun _ => c) := fun c => ⟨memLp_const c, fun ε hε => by
    let e : Fin 1 → Y → ℂ := fun _ _ => 1
    have hM := isFiniteRankModule_span hS hA hB hAB e
      (fun _ => ⟨aestronglyMeasurable_const, memLp_const 1⟩)
      (fun _ => ⟨fun _ _ => 1, fun _ => measurable_const, ae_of_all _ fun _ => by simp [e]⟩)
      (fun _ => ⟨fun _ _ => 1, fun _ => measurable_const, ae_of_all _ fun _ => by simp [e]⟩)
    refine ⟨_, fun _ => c, hM, ⟨aestronglyMeasurable_const, memLp_const c,
      fun _ _ => c, fun _ => measurable_const, ae_of_all _ fun _ => by simp [e]⟩, ?_⟩
    simp [hε]⟩
  have hApprox_smul : ∀ (c : ℂ) (f : Y → ℂ), Approx f → Approx (fun y => c * f y) := by
    intro c f ⟨hf2, hf⟩
    refine ⟨hf2.const_mul c, fun ε hε => ?_⟩
    by_cases hc : c = 0
    · simpa [hc] using (hApprox_const 0).2 ε hε
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨M, g, hM, hgM, hdist⟩ := hf (ε / ‖c‖) (div_pos hε hcn)
      refine ⟨M, fun y => c * g y, hM, hM.2.2.2.2.2.2.1 (fun _ => c) g measurable_const
        (memLp_const c) hgM, ?_⟩
      have heq : (fun y => c * f y) - (fun y => c * g y) = c • (f - g) := by
        funext y; simp [mul_sub]
      rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul]
      have h1 : ‖c‖ₑ.toReal = ‖c‖ := by simp
      rw [h1]
      exact (mul_lt_mul_of_pos_left hdist hcn).trans_eq (mul_div_cancel₀ ε hcn.ne')
  have hApprox_add : ∀ f₁ f₂ : Y → ℂ, Approx f₁ → Approx f₂ → Approx (f₁ + f₂) := by
    intro f₁ f₂ ⟨hf12, hf₁⟩ ⟨hf22, hf₂⟩
    refine ⟨hf12.add hf22, fun ε hε => ?_⟩
    obtain ⟨M₁, g₁, hM₁, hg₁, hd₁⟩ := hf₁ (ε / 2) (half_pos hε)
    obtain ⟨M₂, g₂, hM₂, hg₂, hd₂⟩ := hf₂ (ε / 2) (half_pos hε)
    obtain ⟨d₁, e₁, he₁M, he₁span⟩ := hM₁.2.2.2.2.2.2.2
    obtain ⟨d₂, e₂, he₂M, he₂span⟩ := hM₂.2.2.2.2.2.2.2
    let e : Fin (d₁ + d₂) → Y → ℂ := Fin.append e₁ e₂
    have heB : ∀ r, AEStronglyMeasurable[B.ms] (e r) ν ∧ MemLp (e r) 2 ν := fun r => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simpa [e] using hM₁.2.2.2.1 (e₁ i) (he₁M i)
      · simpa [e] using hM₂.2.2.2.1 (e₂ j) (he₂M j)
    have hLift1 : ∀ (c₁ : Fin d₁ → Y → ℂ), (∀ i, Measurable[A.ms] (c₁ i)) →
        ∃ c : Fin (d₁ + d₂) → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
          ∀ y, (∑ i : Fin d₁, c₁ i y * e₁ i y) = ∑ r : Fin (d₁ + d₂), c r y * e r y := by
      intro c₁ hc₁
      refine ⟨Fin.append c₁ (fun _ _ => 0), fun r => ?_, fun y => ?_⟩
      · refine Fin.addCases (fun i => by simpa using hc₁ i) (fun j => by simp [measurable_const]) r
      · rw [Fin.sum_univ_add]; simp [e]
    have hLift2 : ∀ (c₂ : Fin d₂ → Y → ℂ), (∀ j, Measurable[A.ms] (c₂ j)) →
        ∃ c : Fin (d₁ + d₂) → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
          ∀ y, (∑ j : Fin d₂, c₂ j y * e₂ j y) = ∑ r : Fin (d₁ + d₂), c r y * e r y := by
      intro c₂ hc₂
      refine ⟨Fin.append (fun _ _ => 0) c₂, fun r => ?_, fun y => ?_⟩
      · refine Fin.addCases (fun i => by simp [measurable_const]) (fun j => by simpa using hc₂ j) r
      · rw [Fin.sum_univ_add]; simp [e]
    have heS : ∀ r, ∃ a : Fin (d₁ + d₂) → Y → ℂ, (∀ s, Measurable[A.ms] (a s)) ∧
        (e r ∘ S) =ᵐ[ν] fun y => ∑ s : Fin (d₁ + d₂), a s y * e s y := fun r => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · obtain ⟨c₁, hc₁, hceq⟩ := he₁span _ (hM₁.2.2.2.2.1 _ (he₁M i)).1
        obtain ⟨a, ha, haeq⟩ := hLift1 c₁ hc₁
        refine ⟨a, ha, ?_⟩
        filter_upwards [hceq] with y hy; simpa [e, haeq y] using hy
      · obtain ⟨c₂, hc₂, hceq⟩ := he₂span _ (hM₂.2.2.2.2.1 _ (he₂M j)).1
        obtain ⟨a, ha, haeq⟩ := hLift2 c₂ hc₂
        refine ⟨a, ha, ?_⟩
        filter_upwards [hceq] with y hy; simpa [e, haeq y] using hy
    have heSi : ∀ r, ∃ a : Fin (d₁ + d₂) → Y → ℂ, (∀ s, Measurable[A.ms] (a s)) ∧
        (e r ∘ S.symm) =ᵐ[ν] fun y => ∑ s : Fin (d₁ + d₂), a s y * e s y := fun r => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · obtain ⟨c₁, hc₁, hceq⟩ := he₁span _ (hM₁.2.2.2.2.1 _ (he₁M i)).2
        obtain ⟨a, ha, haeq⟩ := hLift1 c₁ hc₁
        refine ⟨a, ha, ?_⟩
        filter_upwards [hceq] with y hy; simpa [e, haeq y] using hy
      · obtain ⟨c₂, hc₂, hceq⟩ := he₂span _ (hM₂.2.2.2.2.1 _ (he₂M j)).2
        obtain ⟨a, ha, haeq⟩ := hLift2 c₂ hc₂
        refine ⟨a, ha, ?_⟩
        filter_upwards [hceq] with y hy; simpa [e, haeq y] using hy
    have hM := isFiniteRankModule_span hS hA hB hAB e heB heS heSi
    obtain ⟨c₁, hc₁, hg₁eq⟩ := he₁span g₁ hg₁
    obtain ⟨c₂, hc₂, hg₂eq⟩ := he₂span g₂ hg₂
    obtain ⟨a₁, ha₁, ha₁eq⟩ := hLift1 c₁ hc₁
    obtain ⟨a₂, ha₂, ha₂eq⟩ := hLift2 c₂ hc₂
    have hg12_mem : (g₁ + g₂) ∈ { f : Y → ℂ | AEStronglyMeasurable[B.ms] f ν ∧ MemLp f 2 ν ∧
        ∃ c : Fin (d₁ + d₂) → Y → ℂ, (∀ r, Measurable[A.ms] (c r)) ∧
          f =ᵐ[ν] fun y => ∑ r : Fin (d₁ + d₂), c r y * e r y } := by
      refine ⟨(hM₁.2.2.2.1 g₁ hg₁).1.add (hM₂.2.2.2.1 g₂ hg₂).1,
        (hM₁.2.2.2.1 g₁ hg₁).2.add (hM₂.2.2.2.1 g₂ hg₂).2,
        fun r y => a₁ r y + a₂ r y, fun r => (ha₁ r).add (ha₂ r), ?_⟩
      filter_upwards [hg₁eq, hg₂eq] with y hy1 hy2
      change g₁ y + g₂ y = _
      rw [hy1, hy2, ha₁eq y, ha₂eq y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    refine ⟨_, g₁ + g₂, hM, hg12_mem, ?_⟩
    have hsub : f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by funext y; simp; ring
    rw [hsub]
    have h1m : MemLp (f₁ - g₁) 2 ν := hf12.sub (hM₁.2.2.2.1 g₁ hg₁).2
    have h2m : MemLp (f₂ - g₂) 2 ν := hf22.sub (hM₂.2.2.2.1 g₂ hg₂).2
    have htri : eLpNorm ((f₁ - g₁) + (f₂ - g₂)) 2 ν ≤
        eLpNorm (f₁ - g₁) 2 ν + eLpNorm (f₂ - g₂) 2 ν :=
      eLpNorm_add_le (by norm_num)
    calc (eLpNorm ((f₁ - g₁) + (f₂ - g₂)) 2 ν).toReal
          ≤ (eLpNorm (f₁ - g₁) 2 ν + eLpNorm (f₂ - g₂) 2 ν).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1m.eLpNorm_ne_top, h2m.eLpNorm_ne_top⟩) htri
      _ = (eLpNorm (f₁ - g₁) 2 ν).toReal + (eLpNorm (f₂ - g₂) 2 ν).toReal :=
            ENNReal.toReal_add h1m.eLpNorm_ne_top h2m.eLpNorm_ne_top
      _ < ε / 2 + ε / 2 := add_lt_add hd₁ hd₂
      _ = ε := add_halves ε
  have hApprox_close : ∀ f : Y → ℂ, MemLp f 2 ν →
      (∀ δ : ℝ, 0 < δ → ∃ h : Y → ℂ, Approx h ∧ (eLpNorm (f - h) 2 ν).toReal < δ) →
      Approx f := by
    intro f hf2 hclose
    refine ⟨hf2, fun ε hε => ?_⟩
    obtain ⟨h, ⟨hh2, hhA⟩, hfh⟩ := hclose (ε / 2) (half_pos hε)
    obtain ⟨M, g, hM, hgM, hhg⟩ := hhA (ε / 2) (half_pos hε)
    refine ⟨M, g, hM, hgM, ?_⟩
    have hsub : f - g = (f - h) + (h - g) := by funext y; simp
    rw [hsub]
    have h1m : MemLp (f - h) 2 ν := hf2.sub hh2
    have h2m : MemLp (h - g) 2 ν := hh2.sub (hM.2.2.2.1 g hgM).2
    have htri : eLpNorm ((f - h) + (h - g)) 2 ν ≤
        eLpNorm (f - h) 2 ν + eLpNorm (h - g) 2 ν :=
      eLpNorm_add_le (by norm_num)
    calc (eLpNorm ((f - h) + (h - g)) 2 ν).toReal
          ≤ (eLpNorm (f - h) 2 ν + eLpNorm (h - g) 2 ν).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1m.eLpNorm_ne_top, h2m.eLpNorm_ne_top⟩) htri
      _ = (eLpNorm (f - h) 2 ν).toReal + (eLpNorm (h - g) 2 ν).toReal :=
            ENNReal.toReal_add h1m.eLpNorm_ne_top h2m.eLpNorm_ne_top
      _ < ε / 2 + ε / 2 := add_lt_add hfh hhg
      _ = ε := add_halves ε
  have hInd : ∀ s : Set Y, MeasurableSet[B.ms] s → Approx (s.indicator (fun _ => (1 : ℂ))) := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (C := fun s _ => Approx (s.indicator (fun _ => (1 : ℂ))))
      h𝒮_gen h𝒮_pi ?_ ?_ ?_ ?_ s hs
    · simpa using hApprox_const 0
    · intro t ht
      have htB : MeasurableSet t := B.le t (h𝒮_gen ▸ MeasurableSpace.measurableSet_generateFrom ht)
      exact ⟨wdr_memLp_two_of_top (memLp_indicator_const htB 1), h𝒮_approx t ht⟩
    · intro t ht iht
      have hcomp : tᶜ.indicator (fun _ => (1 : ℂ)) = (fun _ => (1 : ℂ)) +
          (fun y => (-1 : ℂ) * t.indicator (fun _ => (1 : ℂ)) y) := by
        funext y; by_cases hy : y ∈ t <;> simp [hy]
      rw [hcomp]
      exact hApprox_add _ _ (hApprox_const 1) (hApprox_smul (-1) _ iht)
    · intro fn hdisj hfn ihfn
      have hU : MeasurableSet (⋃ n, fn n) := B.le _ (MeasurableSet.iUnion hfn)
      refine hApprox_close _ (wdr_memLp_two_of_top (memLp_indicator_const hU 1)) fun δ hδ => ?_
      have hpart : ∀ N : ℕ, Approx (fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y) := by
        intro N
        induction N with
        | zero => simpa using hApprox_const 0
        | succ N ihN =>
          have : (fun y => ∑ k ∈ Finset.range (N + 1), (fn k).indicator (fun _ => (1 : ℂ)) y) =
              (fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y) +
                (fn N).indicator (fun _ => (1 : ℂ)) := by
            funext y; simp [Finset.sum_range_succ]
          rw [this]; exact hApprox_add _ _ ihN (ihfn N)
      have hconv : Tendsto (fun N : ℕ => ∫ y, ‖(⋃ n, fn n).indicator (fun _ => (1 : ℂ)) y -
          ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
        have h_eq : ∀ (N : ℕ) (y : Y),
            ‖(⋃ n, fn n).indicator (fun _ => (1 : ℂ)) y -
              ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y‖ ^ 2 =
            (⋃ n ≥ N, fn n).indicator (fun _ => (1 : ℝ)) y := by
          intro N y
          by_cases hy : y ∈ ⋃ n, fn n
          · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
            have hsum : ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y =
                if n < N then 1 else 0 := by
              by_cases hlt : n < N
              · rw [Finset.sum_eq_single n]
                · simp [hn, hlt]
                · intro k _ hkn
                  have : y ∉ fn k := fun hk => Set.disjoint_left.mp (hdisj hkn) hk hn
                  simp [this]
                · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
              · rw [Finset.sum_eq_zero]
                · simp [hlt]
                · intro k hk
                  have hkn : k ≠ n := fun h => hlt (h ▸ Finset.mem_range.mp hk)
                  have : y ∉ fn k := fun h' => Set.disjoint_left.mp (hdisj hkn) h' hn
                  simp [this]
            rw [Set.indicator_of_mem hy, hsum]
            by_cases hlt : n < N
            · have hnot : y ∉ ⋃ m ≥ N, fn m := by
                simp only [Set.mem_iUnion, not_exists]
                intro m hm hmy
                exact Set.disjoint_left.mp (hdisj (by omega : m ≠ n)) hmy hn
              simp [hlt, hnot]
            · have hmem : y ∈ ⋃ m ≥ N, fn m := Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨by omega, hn⟩⟩
              simp [hlt, hmem]
          · have hnot : y ∉ ⋃ m ≥ N, fn m := fun h => hy (by
              obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
              obtain ⟨_, hmy⟩ := Set.mem_iUnion.mp hm
              exact Set.mem_iUnion.mpr ⟨m, hmy⟩)
            have hsum : ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have : y ∉ fn k := fun hk => hy (Set.mem_iUnion.mpr ⟨k, hk⟩)
              simp [this]
            simp [hy, hnot, hsum]
        simp_rw [h_eq]
        rw [← integral_zero (μ := ν) (G := ℝ)]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun N => (measurable_const.indicator
            (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => B.le _ (hfn m))).aestronglyMeasurable)
          (integrable_const 1)
          (fun N => ae_of_all _ fun y => by
            rw [Real.norm_eq_abs]; by_cases hy : y ∈ ⋃ n ≥ N, fn n <;> simp [hy])
          (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ ⋃ n, fn n
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop n] with N hN
          have hnot : y ∉ ⋃ m ≥ N, fn m := by
            simp only [Set.mem_iUnion, not_exists]
            intro m hm hmy
            exact Set.disjoint_left.mp (hdisj (by omega : m ≠ n)) hmy hn
          simp [hnot]
        · refine tendsto_const_nhds.congr fun N => ?_
          have hnot : y ∉ ⋃ m ≥ N, fn m := fun h => hy (by
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
            obtain ⟨_, hmy⟩ := Set.mem_iUnion.mp hm
            exact Set.mem_iUnion.mpr ⟨m, hmy⟩)
          simp [hnot]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (δ ^ 2) (sq_pos_of_pos hδ)
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y => sq_nonneg _)] at hN'
      refine ⟨fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y, hpart N, ?_⟩
      have hdiff_m : MemLp ((⋃ n, fn n).indicator (fun _ => (1 : ℂ)) -
          fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y) 2 ν :=
        (wdr_memLp_two_of_top (memLp_indicator_const hU 1)).sub
          (memLp_finset_sum _ fun k _ => wdr_memLp_two_of_top (memLp_indicator_const (B.le _ (hfn k)) 1))
      have hsq : (eLpNorm ((⋃ n, fn n).indicator (fun _ => (1 : ℂ)) -
          fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y) 2 ν).toReal ^ 2 =
          ∫ y, ‖(⋃ n, fn n).indicator (fun _ => (1 : ℂ)) y -
            ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y‖ ^ 2 ∂ν := by
        rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hdiff_m]
        simp only [ENNReal.toReal_ofNat, one_div, Pi.sub_apply]
        have hnn : 0 ≤ ∫ y, ‖(⋃ n, fn n).indicator (fun _ => (1 : ℂ)) y -
            ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y‖ ^ (2 : ℝ) ∂ν :=
          integral_nonneg fun y => by positivity
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      have hlt : (eLpNorm _ 2 ν).toReal ^ 2 < δ ^ 2 := hsq.trans_lt hN'
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm ((⋃ n, fn n).indicator (fun _ => (1 : ℂ)) -
        fun y => ∑ k ∈ Finset.range N, (fn k).indicator (fun _ => (1 : ℂ)) y) 2 ν)]
  have hSF : ∀ sf : @SimpleFunc Y B.ms ℂ, Approx (fun y => sf y) := fun sf => by
    refine @SimpleFunc.induction Y ℂ B.ms _ (motive := fun sf => Approx (fun y => sf y)) ?_ ?_ sf
    · intro c s hs
      have : (fun y => (@SimpleFunc.piecewise Y ℂ B.ms s hs
          (@SimpleFunc.const Y ℂ B.ms c) (@SimpleFunc.const Y ℂ B.ms 0)) y) =
          fun y => c * s.indicator (fun _ => (1 : ℂ)) y := by
        funext y; by_cases hy : y ∈ s <;> simp [hy]
      rw [this]; exact hApprox_smul c _ (hInd s hs)
    · intro sf1 sf2 _ h1 h2; exact hApprox_add (fun y => sf1 y) (fun y => sf2 y) h1 h2
  intro f hfB hf2 ε hε
  refine (hApprox_close f hf2 fun δ hδ => ?_).2 ε hε
  obtain ⟨sf, hsf⟩ := exists_simpleFunc_l2_close ν B f hfB hf2 δ hδ
  exact ⟨fun y => sf y, hSF sf, hsf⟩

private theorem isDistalOver_comap {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {lam : Measure Z} [IsProbabilityMeasure lam] {ν : Measure Y} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {S : Y ≃ᵐ Y} (hR : MeasurePreserving R lam lam)
    (π : Z → Y) (hπ : MeasurePreserving π lam ν) (heq : ∀ z, π (R z) = S (π z))
    {A₀ B : SubSigma Y} (h : IsDistalOver ν S A₀ B) :
    IsDistalOver lam R (SubSigma.comap π hπ.measurable A₀) (SubSigma.comap π hπ.measurable B) := by
  induction h with
  | base h0 => exact IsDistalOver.base (isInvFactor_comap π hπ.measurable heq h0)
  | @compact A B _ hc ih =>
    refine IsDistalOver.compact ih ?_
    let A' := SubSigma.comap π hπ.measurable A
    let B' := SubSigma.comap π hπ.measurable B
    have hA' : IsInvFactor R A' := isInvFactor_comap π hπ.measurable heq hc.1
    have hB' : IsInvFactor R B' := isInvFactor_comap π hπ.measurable heq hc.2.1
    have hA'B' : A'.ms ≤ B'.ms := MeasurableSpace.comap_mono hc.2.2.1
    let 𝒮 : Set (Set Z) := { s : Set Z | MeasurableSet[B'.ms] s }
    refine isCompactExtension_of_piSystem hR hA' hB' hA'B' 𝒮
      (fun s hs t ht _ => @MeasurableSet.inter Z B'.ms s t hs ht)
      (@MeasurableSpace.generateFrom_measurableSet Z B'.ms).symm fun s hs ε hε => ?_
    obtain ⟨t, ht, rfl⟩ := (hs : MeasurableSet[B'.ms] s)
    obtain ⟨M, g, hM, hgM, hdist⟩ := hc.2.2.2 (t.indicator (fun _ => (1 : ℂ)))
      (measurable_const.indicator ht).aestronglyMeasurable
      (wdr_memLp_two_of_top (memLp_indicator_const (B.le t ht) 1)) ε hε
    obtain ⟨d, e, heM, hespan⟩ := hM.2.2.2.2.2.2.2
    have hcomp_B : ∀ f : Y → ℂ, AEStronglyMeasurable[B.ms] f ν →
        AEStronglyMeasurable[B'.ms] (f ∘ π) lam := fun f hf =>
      (hf.stronglyMeasurable_mk.comp_measurable (comap_measurable π)).aestronglyMeasurable.congr
        ((hπ.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk).symm)
    have hM' := isFiniteRankModule_span hR hA' hB' hA'B' (fun r => e r ∘ π)
      (fun r => ⟨hcomp_B (e r) (hM.2.2.2.1 (e r) (heM r)).1,
        (hM.2.2.2.1 (e r) (heM r)).2.comp_measurePreserving hπ⟩)
      (fun r => by
        obtain ⟨a, ha, haeq⟩ := hespan _ (hM.2.2.2.2.1 _ (heM r)).1
        refine ⟨fun s => a s ∘ π, fun s => (ha s).comp (comap_measurable π), ?_⟩
        have h1 := hπ.quasiMeasurePreserving.ae_eq_comp haeq
        filter_upwards [h1] with z hz
        simpa only [Function.comp_apply, heq z] using hz)
      (fun r => by
        obtain ⟨a, ha, haeq⟩ := hespan _ (hM.2.2.2.2.1 _ (heM r)).2
        refine ⟨fun s => a s ∘ π, fun s => (ha s).comp (comap_measurable π), ?_⟩
        have heq_symm : ∀ z, π (R.symm z) = S.symm (π z) := fun z => by
          have := heq (R.symm z); rw [R.apply_symm_apply] at this
          exact (S.symm_apply_eq.mpr this).symm
        have h1 := hπ.quasiMeasurePreserving.ae_eq_comp haeq
        filter_upwards [h1] with z hz
        simpa only [Function.comp_apply, heq_symm z] using hz)
    obtain ⟨cg, hcg, hgeq⟩ := hespan g hgM
    refine ⟨_, g ∘ π, hM', ⟨hcomp_B g (hM.2.2.2.1 g hgM).1,
      (hM.2.2.2.1 g hgM).2.comp_measurePreserving hπ, fun r => cg r ∘ π,
      fun r => (hcg r).comp (comap_measurable π), hπ.quasiMeasurePreserving.ae_eq_comp hgeq⟩, ?_⟩
    have hsub : (π ⁻¹' t).indicator (fun _ => (1 : ℂ)) - g ∘ π =
        (t.indicator (fun _ => (1 : ℂ)) - g) ∘ π := by
      funext z; by_cases hz : π z ∈ t <;> simp [hz]
    rw [hsub, eLpNorm_comp_measurePreserving
      (((measurable_const.indicator (B.le t ht)).aestronglyMeasurable).sub
        (hM.2.2.2.1 g hgM).2.aestronglyMeasurable) hπ]
    exact hdist
  | @limit F hm _ ih =>
    have heq' : SubSigma.comap π hπ.measurable (SubSigma.iSup F) =
        SubSigma.iSup (fun n => SubSigma.comap π hπ.measurable (F n)) := by
      simp only [SubSigma.comap, SubSigma.iSup, MeasurableSpace.comap_iSup]
    rw [heq']
    exact IsDistalOver.limit (fun n => MeasurableSpace.comap_mono (hm n)) ih

private theorem isDistalOver_sup_left {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {A₀ B C : SubSigma Y} (hC : IsInvFactor S C) (hA₀C : A₀.ms ≤ C.ms)
    (h : IsDistalOver ν S A₀ B) :
    IsDistalOver ν S C (C.sup B) := by
  induction h with
  | base _ =>
    have heq : C.sup A₀ = C := by
      cases C; cases A₀; simp only [SubSigma.sup, SubSigma.mk.injEq]
      exact sup_eq_left.mpr hA₀C
    rw [heq]; exact IsDistalOver.base hC
  | @compact A B _ hc ih =>
    refine IsDistalOver.compact ih ?_
    have hCA : IsInvFactor S (C.sup A) := wdr_isInvFactor_sup S hC hc.1
    have hCB : IsInvFactor S (C.sup B) := wdr_isInvFactor_sup S hC hc.2.1
    have hle : (C.sup A).ms ≤ (C.sup B).ms := sup_le_sup_left hc.2.2.1 C.ms
    let 𝒮 : Set (Set Y) := { u | ∃ s t : Set Y, MeasurableSet[C.ms] s ∧ MeasurableSet[B.ms] t ∧
      u = s ∩ t }
    have h𝒮_pi : IsPiSystem 𝒮 := by
      rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
      exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂, by ext y; simp; tauto⟩
    have h𝒮_gen : (C.sup B).ms = MeasurableSpace.generateFrom 𝒮 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le (fun s hs => MeasurableSpace.measurableSet_generateFrom
            ⟨s, Set.univ, hs, MeasurableSet.univ, by simp⟩)
          (fun t ht => MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, t, MeasurableSet.univ, ht, by simp⟩)
      · rintro _ ⟨s, t, hs, ht, rfl⟩
        exact (le_sup_left (a := C.ms) (b := B.ms) s hs).inter
          (le_sup_right (a := C.ms) (b := B.ms) t ht)
    refine isCompactExtension_of_piSystem hS hCA hCB hle 𝒮 h𝒮_pi h𝒮_gen ?_
    rintro _ ⟨s, t, hs, ht, rfl⟩ ε hε
    obtain ⟨M, g, hM, hgM, hdist⟩ := hc.2.2.2 (t.indicator (fun _ => (1 : ℂ)))
      (measurable_const.indicator ht).aestronglyMeasurable
      (wdr_memLp_two_of_top (memLp_indicator_const (B.le t ht) 1)) ε hε
    obtain ⟨d, e, heM, hespan⟩ := hM.2.2.2.2.2.2.2
    have hM' := isFiniteRankModule_span hS hCA hCB hle e
      (fun r => ⟨(hM.2.2.2.1 (e r) (heM r)).1.mono le_sup_right, (hM.2.2.2.1 (e r) (heM r)).2⟩)
      (fun r => by
        obtain ⟨a, ha, haeq⟩ := hespan _ (hM.2.2.2.2.1 _ (heM r)).1
        exact ⟨a, fun k => (ha k).mono le_sup_right le_rfl, haeq⟩)
      (fun r => by
        obtain ⟨a, ha, haeq⟩ := hespan _ (hM.2.2.2.2.1 _ (heM r)).2
        exact ⟨a, fun k => (ha k).mono le_sup_right le_rfl, haeq⟩)
    obtain ⟨cg, hcg, hgeq⟩ := hespan g hgM
    let g' : Y → ℂ := fun y => s.indicator (fun _ => (1 : ℂ)) y * g y
    have hg'_mem : g' ∈ { f : Y → ℂ | AEStronglyMeasurable[(C.sup B).ms] f ν ∧ MemLp f 2 ν ∧
        ∃ c : Fin d → Y → ℂ, (∀ r, Measurable[(C.sup A).ms] (c r)) ∧
          f =ᵐ[ν] fun y => ∑ r : Fin d, c r y * e r y } := by
      refine ⟨((measurable_const.indicator hs).mono le_sup_left le_rfl).aestronglyMeasurable.mul
        ((hM.2.2.2.1 g hgM).1.mono le_sup_right),
        memLp_two_mul_top (memLp_indicator_const (C.le s hs) 1) (hM.2.2.2.1 g hgM).2,
        fun r y => s.indicator (fun _ => (1 : ℂ)) y * cg r y,
        fun r => ((measurable_const.indicator hs).mono le_sup_left le_rfl).mul
          ((hcg r).mono le_sup_right le_rfl), ?_⟩
      filter_upwards [hgeq] with y hy
      dsimp only [g']
      rw [hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    refine ⟨_, g', hM', hg'_mem, ?_⟩
    have hle_pt : ∀ y, ‖((s ∩ t).indicator (fun _ => (1 : ℂ)) - g') y‖ ≤
        ‖(t.indicator (fun _ => (1 : ℂ)) - g) y‖ := fun y => by
      change ‖(s ∩ t).indicator (fun _ => (1 : ℂ)) y - g' y‖ ≤ ‖t.indicator (fun _ => (1 : ℂ)) y - g y‖
      dsimp only [g']
      by_cases hys : y ∈ s
      · by_cases hyt : y ∈ t <;> simp [hys, hyt]
      · simp [hys]
    have hle_e : eLpNorm ((s ∩ t).indicator (fun _ => (1 : ℂ)) - g') 2 ν ≤
        eLpNorm (t.indicator (fun _ => (1 : ℂ)) - g) 2 ν :=
      eLpNorm_mono
        (((wdr_memLp_two_of_top (memLp_indicator_const ((C.le s hs).inter (B.le t ht)) 1)).sub hg'_mem.2.1).aestronglyMeasurable)
        hle_pt
    have hne : eLpNorm (t.indicator (fun _ => (1 : ℂ)) - g) 2 ν ≠ ⊤ :=
      ((wdr_memLp_two_of_top (memLp_indicator_const (B.le t ht) 1)).sub (hM.2.2.2.1 g hgM).2).eLpNorm_ne_top
    exact (ENNReal.toReal_mono hne hle_e).trans_lt hdist
  | @limit F hm _ ih =>
    have heq : C.sup (SubSigma.iSup F) = SubSigma.iSup (fun n => C.sup (F n)) := by
      refine subSigma_ext ?_
      simp only [SubSigma.sup, SubSigma.iSup]
      refine le_antisymm ?_ (iSup_le fun n => sup_le_sup_left (le_iSup (fun k => (F k).ms) n) _)
      refine sup_le (le_trans le_sup_left (le_iSup (fun n => C.ms ⊔ (F n).ms) 0))
        (iSup_le fun n => le_trans le_sup_right (le_iSup (fun k => C.ms ⊔ (F k).ms) n))
    rw [heq]
    exact IsDistalOver.limit (fun n => sup_le_sup_left (hm n) C.ms) ih

private theorem isDistalFactor_sup {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {B₁ B₂ : SubSigma Y} (h1 : IsDistalFactor ν S B₁) (h2 : IsDistalFactor ν S B₂) :
    IsDistalFactor ν S (B₁.sup B₂) :=
  isDistalOver_trans h1 (isDistalOver_sup_left hS (isInvFactor_of_isDistalFactor h1) bot_le h2)

private theorem isDistalFactor_iSup_fin {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {n : ℕ} (F : Fin n → SubSigma Y) (hF : ∀ i, IsDistalFactor ν S (F i)) :
    IsDistalFactor ν S (SubSigma.iSup F) := by
  induction n with
  | zero =>
    have heq : SubSigma.iSup F = SubSigma.bot Y := by
      simp only [SubSigma.iSup, SubSigma.bot, SubSigma.mk.injEq]
      exact iSup_eq_bot.mpr fun i => Fin.elim0 i
    rw [heq]; exact IsDistalOver.base (isInvFactor_bot S)
  | succ n ih =>
    have heq : SubSigma.iSup F = (F 0).sup (SubSigma.iSup fun i : Fin n => F i.succ) := by
      simp only [SubSigma.iSup, SubSigma.sup, SubSigma.mk.injEq]
      refine le_antisymm (iSup_le fun i => Fin.cases le_sup_left
          (fun j => le_trans (le_iSup (fun k : Fin n => (F k.succ).ms) j) le_sup_right) i)
        (sup_le (le_iSup (fun i => (F i).ms) 0)
          (iSup_le fun j => le_iSup (fun i => (F i).ms) j.succ))
    rw [heq]
    exact isDistalFactor_sup hS (hF 0) (ih (fun i => F i.succ) (fun i => hF i.succ))

private theorem isDistalOver_of_isDistalFactor {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y ≃ᵐ Y} (hS : MeasurePreserving S ν ν)
    {D P : SubSigma Y} (hD : IsInvFactor S D) (hP : IsDistalFactor ν S P) (hDP : D.ms ≤ P.ms) :
    IsDistalOver ν S D P := by
  have h1 := isDistalOver_sup_left hS hD bot_le hP
  have heq : D.sup P = P := by
    cases D; cases P; simp only [SubSigma.sup, SubSigma.mk.injEq]
    exact sup_eq_right.mpr hDP
  rwa [heq] at h1

/-! #### Relative independent square and Master Conditional-Product RWM Lemma -/

private theorem relIndepSquare_integral_mul {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam] (D : SubSigma Z)
    (f₁ f₂ : Z → ℂ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (M : ℝ) (hM₁ : ∀ z, ‖f₁ z‖ ≤ M) (hM₂ : ∀ z, ‖f₂ z‖ ≤ M) :
    ∫ p, f₁ p.1 * f₂ p.2 ∂(relIndepSquare lam D.ms D.le) =
      ∫ z, (lam[f₁ | D.ms]) z * (lam[f₂ | D.ms]) z ∂lam := by
  haveI : IsProbabilityMeasure (relIndepSquare lam D.ms D.le) :=
    relIndepSquare_isProbabilityMeasure lam D.ms D.le
  let κ : @Kernel Z Z D.ms mZ := @condExpKernel Z mZ _ lam _ D.ms
  haveI : @IsMarkovKernel Z Z D.ms mZ κ :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel Z D.ms mZ _ lam _
  have hprod_int : Integrable (fun p : Z × Z => f₁ p.1 * f₂ p.2) (relIndepSquare lam D.ms D.le) :=
    integrable_of_bound_complex _ _ ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd))
      (M * M) fun p => by
        rw [norm_mul]
        exact mul_le_mul (hM₁ p.1) (hM₂ p.2) (norm_nonneg _) ((norm_nonneg _).trans (hM₁ p.1))
  unfold relIndepSquare at hprod_int ⊢
  rw [Measure.comp_eq_comp_const_apply] at hprod_int ⊢
  rw [Kernel.integral_comp hprod_int, Kernel.const_apply]
  have hinner : ∀ z : Z, ∫ p, f₁ p.1 * f₂ p.2 ∂((κ ×ₖ κ) z) =
      (∫ u, f₁ u ∂(κ z)) * (∫ v, f₂ v ∂(κ z)) := fun z => by
    rw [Kernel.prod_apply]
    exact MeasureTheory.integral_prod_mul f₁ f₂
  change ∫ z, ∫ p, f₁ p.1 * f₂ p.2 ∂((κ ×ₖ κ) z) ∂(lam.trim D.le) = _
  simp_rw [hinner]
  have hsm1 : StronglyMeasurable[D.ms] (fun z => ∫ u, f₁ u ∂(κ z)) :=
    (hf₁.comp (measurable_snd : Measurable[D.ms.prod mZ, mZ] Prod.snd)).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hsm2 : StronglyMeasurable[D.ms] (fun z => ∫ v, f₂ v ∂(κ z)) :=
    (hf₂.comp (measurable_snd : Measurable[D.ms.prod mZ, mZ] Prod.snd)).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have htrim_eq := integral_trim (μ := lam) D.le (hsm1.mul hsm2)
  change ∫ z, ((fun z => ∫ u, f₁ u ∂(κ z)) * (fun z => ∫ v, f₂ v ∂(κ z))) z ∂(lam.trim D.le) = _
  rw [← htrim_eq]
  have h1 := condExp_ae_eq_integral_condExpKernel D.le (integrable_of_bound_complex lam f₁ hf₁ M hM₁)
  have h2 := condExp_ae_eq_integral_condExpKernel D.le (integrable_of_bound_complex lam f₂ hf₂ M hM₂)
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with z hz1 hz2
  change (∫ u, f₁ u ∂κ z) * (∫ v, f₂ v ∂κ z) = _
  rw [← hz1, ← hz2]

private theorem relIndepSquare_measurePreserving_prod {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
    {R : Z ≃ᵐ Z} (hR : MeasurePreserving R lam lam) (D : SubSigma Z) (hD : IsInvFactor R D) :
    MeasurePreserving (R.prodCongr R) (relIndepSquare lam D.ms D.le) (relIndepSquare lam D.ms D.le) := by
  haveI : IsProbabilityMeasure (relIndepSquare lam D.ms D.le) :=
    relIndepSquare_isProbabilityMeasure lam D.ms D.le
  refine ⟨(R.prodCongr R).measurable, ?_⟩
  haveI : IsProbabilityMeasure ((relIndepSquare lam D.ms D.le).map (R.prodCongr R)) :=
    isProb_map (R.prodCongr R).measurable
  refine Measure.ext_of_generateFrom_of_iUnion (C := Set.image2 (· ×ˢ ·) {s : Set Z | MeasurableSet s}
      {t : Set Z | MeasurableSet t}) (fun _ => Set.univ) ?_ ?_ ?_ ?_ ?_ ?_
  · exact generateFrom_prod.symm
  · rintro _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ _ ⟨s₂, hs₂, t₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, hs₁.inter hs₂, t₁ ∩ t₂, ht₁.inter ht₂, Set.prod_inter_prod.symm⟩
  · exact Set.iUnion_const _
  · intro _; exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  · intro _; exact measure_ne_top _ _
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have hmap : (((relIndepSquare lam D.ms D.le).map (R.prodCongr R)) (s ×ˢ t)).toReal =
        ((relIndepSquare lam D.ms D.le) (s ×ˢ t)).toReal := by
      have h1 : (((relIndepSquare lam D.ms D.le).map (R.prodCongr R)) (s ×ˢ t)).toReal =
          (∫ p, (s.indicator (fun _ => (1 : ℂ)) (R p.1)) * (t.indicator (fun _ => (1 : ℂ)) (R p.2))
            ∂(relIndepSquare lam D.ms D.le)).re := by
        rw [Measure.map_apply (R.prodCongr R).measurable (hs.prod ht)]
        have heq : (fun p : Z × Z => s.indicator (fun _ => (1 : ℂ)) (R p.1) *
            t.indicator (fun _ => (1 : ℂ)) (R p.2)) =
            ((R.prodCongr R) ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℂ)) := by
          ext ⟨z₁, z₂⟩
          change (s.indicator (fun _ => (1 : ℂ)) (R z₁) * t.indicator (fun _ => (1 : ℂ)) (R z₂)) =
            ((R.prodCongr R) ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℂ)) (z₁, z₂)
          have hmem : (z₁, z₂) ∈ (R.prodCongr R) ⁻¹' (s ×ˢ t) ↔ R z₁ ∈ s ∧ R z₂ ∈ t := Iff.rfl
          by_cases h1 : R z₁ ∈ s <;> by_cases h2 : R z₂ ∈ t <;> simp [hmem, h1, h2]
        rw [heq, integral_indicator ((R.prodCongr R).measurable (hs.prod ht)),
          setIntegral_const, Complex.real_smul, mul_one, Complex.ofReal_re]; rfl
      have h2 : ((relIndepSquare lam D.ms D.le) (s ×ˢ t)).toReal =
          (∫ p, (s.indicator (fun _ => (1 : ℂ)) p.1) * (t.indicator (fun _ => (1 : ℂ)) p.2)
            ∂(relIndepSquare lam D.ms D.le)).re := by
        have heq : (fun p : Z × Z => s.indicator (fun _ => (1 : ℂ)) p.1 *
            t.indicator (fun _ => (1 : ℂ)) p.2) = (s ×ˢ t).indicator (fun _ => (1 : ℂ)) := by
          ext ⟨z₁, z₂⟩; by_cases h1 : z₁ ∈ s <;> by_cases h2 : z₂ ∈ t <;> simp [h1, h2]
        rw [heq, integral_indicator (hs.prod ht), setIntegral_const, Complex.real_smul, mul_one,
          Complex.ofReal_re]; rfl
      rw [h1, h2]
      congr 1
      rw [relIndepSquare_integral_mul lam D (fun z => s.indicator (fun _ => (1 : ℂ)) (R z))
          (fun z => t.indicator (fun _ => (1 : ℂ)) (R z))
          ((measurable_const.indicator hs).comp R.measurable)
          ((measurable_const.indicator ht).comp R.measurable) 1
          (fun z => by by_cases h : R z ∈ s <;> simp [h])
          (fun z => by by_cases h : R z ∈ t <;> simp [h]),
        relIndepSquare_integral_mul lam D (s.indicator (fun _ => (1 : ℂ)))
          (t.indicator (fun _ => (1 : ℂ)))
          (measurable_const.indicator hs) (measurable_const.indicator ht) 1
          (fun z => by by_cases h : z ∈ s <;> simp [h])
          (fun z => by by_cases h : z ∈ t <;> simp [h])]
      have hc1 := condExp_comp_equiv_inv hR hD (s.indicator (fun _ => (1 : ℂ)))
        ((integrable_const (1 : ℂ)).indicator hs)
      have hc2 := condExp_comp_equiv_inv hR hD (t.indicator (fun _ => (1 : ℂ)))
        ((integrable_const (1 : ℂ)).indicator ht)
      have hmul : (fun z => lam[fun y => s.indicator (fun _ => (1 : ℂ)) (R y) | D.ms] z *
          lam[fun y => t.indicator (fun _ => (1 : ℂ)) (R y) | D.ms] z) =ᵐ[lam]
          fun z => lam[s.indicator (fun _ => (1 : ℂ)) | D.ms] (R z) *
            lam[t.indicator (fun _ => (1 : ℂ)) | D.ms] (R z) := by
        filter_upwards [hc1, hc2] with z hz1 hz2; rw [hz1, hz2]
      rw [integral_congr_ae hmul, hR.integral_comp'
        (g := fun z => (lam[s.indicator (fun _ => (1 : ℂ)) | D.ms]) z *
          (lam[t.indicator (fun _ => (1 : ℂ)) | D.ms]) z)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmap

private theorem relIndepSquare_measurePreserving_swap {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam] (D : SubSigma Z) :
    MeasurePreserving Prod.swap (relIndepSquare lam D.ms D.le) (relIndepSquare lam D.ms D.le) := by
  let σ := relIndepSquare lam D.ms D.le
  haveI : IsProbabilityMeasure σ := relIndepSquare_isProbabilityMeasure lam D.ms D.le
  refine ⟨measurable_swap, ?_⟩
  haveI : IsProbabilityMeasure (σ.map Prod.swap) := isProb_map measurable_swap
  refine Measure.ext_of_generateFrom_of_iUnion (C := Set.image2 (· ×ˢ ·)
    {s : Set Z | MeasurableSet s} {t : Set Z | MeasurableSet t}) (fun _ => Set.univ)
    generateFrom_prod.symm
    (by rintro _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ _ ⟨s₂, hs₂, t₂, ht₂, rfl⟩ _
        exact ⟨s₁ ∩ s₂, hs₁.inter hs₂, t₁ ∩ t₂, ht₁.inter ht₂, Set.prod_inter_prod.symm⟩)
    (Set.iUnion_const _)
    (fun _ => ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩)
    (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have heq : ((σ.map Prod.swap) (s ×ˢ t)).toReal = (σ (s ×ˢ t)).toReal := by
    rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod]
    have hL : (σ (t ×ˢ s)).toReal = (∫ p, t.indicator (fun _ => (1 : ℂ)) p.1 *
        s.indicator (fun _ => (1 : ℂ)) p.2 ∂σ).re := by
      have : (fun p : Z × Z => t.indicator (fun _ => (1 : ℂ)) p.1 *
          s.indicator (fun _ => (1 : ℂ)) p.2) = (t ×ˢ s).indicator (fun _ => (1 : ℂ)) := by
        ext ⟨a, b⟩; by_cases h1 : a ∈ t <;> by_cases h2 : b ∈ s <;> simp [h1, h2]
      rw [this, integral_indicator (ht.prod hs), setIntegral_const, Complex.real_smul, mul_one,
        Complex.ofReal_re]; rfl
    have hR : (σ (s ×ˢ t)).toReal = (∫ p, s.indicator (fun _ => (1 : ℂ)) p.1 *
        t.indicator (fun _ => (1 : ℂ)) p.2 ∂σ).re := by
      have : (fun p : Z × Z => s.indicator (fun _ => (1 : ℂ)) p.1 *
          t.indicator (fun _ => (1 : ℂ)) p.2) = (s ×ˢ t).indicator (fun _ => (1 : ℂ)) := by
        ext ⟨a, b⟩; by_cases h1 : a ∈ s <;> by_cases h2 : b ∈ t <;> simp [h1, h2]
      rw [this, integral_indicator (hs.prod ht), setIntegral_const, Complex.real_smul, mul_one,
        Complex.ofReal_re]; rfl
    rw [hL, hR]; congr 1
    rw [relIndepSquare_integral_mul lam D _ _ (measurable_const.indicator ht) (measurable_const.indicator hs)
        1 (fun z => by by_cases h : z ∈ t <;> simp [h]) (fun z => by by_cases h : z ∈ s <;> simp [h]),
      relIndepSquare_integral_mul lam D _ _ (measurable_const.indicator hs) (measurable_const.indicator ht)
        1 (fun z => by by_cases h : z ∈ s <;> simp [h]) (fun z => by by_cases h : z ∈ t <;> simp [h])]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

private theorem relIndepSquare_ae_eq_fst_snd {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam] (D : SubSigma Z)
    (g : Z → ℂ) (hg : Measurable[D.ms] g) (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) :
    (fun p : Z × Z => g p.1) =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.2) := by
  let σ := relIndepSquare lam D.ms D.le
  haveI : IsProbabilityMeasure σ := relIndepSquare_isProbabilityMeasure lam D.ms D.le
  have hgZ : Measurable g := hg.mono D.le le_rfl
  let M' := max M 1
  have hM'0 : 0 ≤ M' := le_trans zero_le_one (le_max_right _ _)
  have hM' : ∀ z, ‖g z‖ ≤ M' := fun z => (hM z).trans (le_max_left _ _)
  have hM'c : ∀ z, ‖conj (g z)‖ ≤ M' := fun z => by simpa using hM' z
  have hM'2 : ∀ z, ‖g z * conj (g z)‖ ≤ M' * M' := fun z => by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hM' z) (hM' z) (norm_nonneg _) hM'0
  have h1M' : ∀ _z : Z, ‖(1 : ℂ)‖ ≤ M' * M' := fun _ => by
    rw [norm_one]; nlinarith [le_max_right M 1]
  have hint : ∀ (u v : Z → ℂ), Measurable[D.ms] u → Measurable[D.ms] v →
      (∀ z, ‖u z‖ ≤ M' * M') → (∀ z, ‖v z‖ ≤ M' * M') →
      ∫ p, u p.1 * v p.2 ∂σ = ∫ z, u z * v z ∂lam := by
    intro u v hu hv huM hvM
    rw [relIndepSquare_integral_mul lam D u v (hu.mono D.le le_rfl) (hv.mono D.le le_rfl)
      (M' * M') huM hvM]
    rw [condExp_of_stronglyMeasurable D.le hu.stronglyMeasurable
        (integrable_of_bound_complex lam u (hu.mono D.le le_rfl) _ huM),
      condExp_of_stronglyMeasurable D.le hv.stronglyMeasurable
        (integrable_of_bound_complex lam v (hv.mono D.le le_rfl) _ hvM)]
  have hgc : Measurable[D.ms] (fun z => conj (g z)) := Complex.continuous_conj.measurable.comp hg
  have hM'le : M' ≤ M' * M' := by nlinarith [le_max_right M 1]
  have i1 := hint (fun z => g z * conj (g z)) (fun _ => 1) (hg.mul hgc) measurable_const hM'2 h1M'
  have i2 := hint g (fun z => conj (g z)) hg hgc (fun z => (hM' z).trans hM'le) (fun z => (hM'c z).trans hM'le)
  have i3 := hint (fun z => conj (g z)) g hgc hg (fun z => (hM'c z).trans hM'le) (fun z => (hM' z).trans hM'le)
  have i4 := hint (fun _ => 1) (fun z => g z * conj (g z)) measurable_const (hg.mul hgc) h1M' hM'2
  have hi_1 : Integrable (fun p : Z × Z => g p.1 * conj (g p.1)) σ :=
    integrable_of_bound_complex σ _
      ((hgZ.comp measurable_fst).mul ((Complex.continuous_conj.measurable.comp hgZ).comp measurable_fst))
      (M' * M') fun p => hM'2 p.1
  have hi_2 : Integrable (fun p : Z × Z => g p.1 * conj (g p.2)) σ :=
    integrable_of_bound_complex σ _
      ((hgZ.comp measurable_fst).mul ((Complex.continuous_conj.measurable.comp hgZ).comp measurable_snd))
      (M' * M') fun p => by
        rw [norm_mul]; exact mul_le_mul (hM' p.1) (hM'c p.2) (norm_nonneg _) hM'0
  have hi_3 : Integrable (fun p : Z × Z => conj (g p.1) * g p.2) σ :=
    integrable_of_bound_complex σ _
      (((Complex.continuous_conj.measurable.comp hgZ).comp measurable_fst).mul (hgZ.comp measurable_snd))
      (M' * M') fun p => by
        rw [norm_mul]; exact mul_le_mul (hM'c p.1) (hM' p.2) (norm_nonneg _) hM'0
  have hi_4 : Integrable (fun p : Z × Z => g p.2 * conj (g p.2)) σ :=
    integrable_of_bound_complex σ _
      ((hgZ.comp measurable_snd).mul ((Complex.continuous_conj.measurable.comp hgZ).comp measurable_snd))
      (M' * M') fun p => hM'2 p.2
  have hsum : ∫ p, (g p.1 * conj (g p.1) - g p.1 * conj (g p.2) - conj (g p.1) * g p.2 +
      g p.2 * conj (g p.2)) ∂σ = 0 := by
    have h1 := integral_add ((hi_1.sub hi_2).sub hi_3) hi_4
    have h2 := integral_sub (hi_1.sub hi_2) hi_3
    have h3 := integral_sub hi_1 hi_2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [h1, h2, h3]
    simp only [mul_one, one_mul] at i1 i4
    rw [i1, i2, i3, i4]
    have hcomm : ∫ z, conj (g z) * g z ∂lam = ∫ z, g z * conj (g z) ∂lam :=
      integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [hcomm]; ring
  have hnorm : ∀ a b : ℂ, (‖a - b‖ ^ 2 : ℝ) =
      (a * conj a - a * conj b - conj a * b + b * conj b).re := fun a b => by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have h_zero : ∫ p, ‖g p.1 - g p.2‖ ^ 2 ∂σ = 0 := by
    simp_rw [hnorm]
    have hre_eq : ∫ p, (g p.1 * conj (g p.1) - g p.1 * conj (g p.2) - conj (g p.1) * g p.2 +
        g p.2 * conj (g p.2)).re ∂σ =
        Complex.reCLM (∫ p, (g p.1 * conj (g p.1) - g p.1 * conj (g p.2) - conj (g p.1) * g p.2 +
          g p.2 * conj (g p.2)) ∂σ) :=
      Complex.reCLM.integral_comp_comm (((hi_1.sub hi_2).sub hi_3).add hi_4)
    rw [hre_eq, hsum, map_zero]
  have hae : (fun p : Z × Z => ‖g p.1 - g p.2‖ ^ 2) =ᵐ[σ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) ?_).mp h_zero
    refine Integrable.of_bound
      (((hgZ.comp measurable_fst).sub (hgZ.comp measurable_snd)).norm.pow_const 2).aestronglyMeasurable
      ((M' + M') ^ 2) (ae_of_all _ fun p => ?_)
    change ‖‖g p.1 - g p.2‖ ^ 2‖ ≤ (M' + M') ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖g p.1 - g p.2‖ ≤ M' + M' := (norm_sub_le _ _).trans (add_le_add (hM' p.1) (hM' p.2))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  filter_upwards [hae] with p hp
  have h0 : ‖g p.1 - g p.2‖ = 0 := by
    have hp' : ‖g p.1 - g p.2‖ ^ 2 = 0 := hp
    exact sq_eq_zero_iff.mp hp'
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- If `k : Z × Z → ℂ` is measurable w.r.t. `comap Prod.fst D`, it factors through `Prod.fst`. -/
private theorem exists_eq_comp_fst_of_measurable_comap {Z : Type*} [MeasurableSpace Z]
    {D : SubSigma Z} {k : Z × Z → ℂ}
    (hk : Measurable[(SubSigma.comap Prod.fst measurable_fst D).ms] k) :
    ∃ g : Z → ℂ, Measurable[D.ms] g ∧ ∀ p : Z × Z, k p = g p.1 := by
  refine ⟨fun z => k (z, z), ?_, fun ⟨z₁, z₂⟩ => ?_⟩
  · have hdiag : Measurable[D.ms, (SubSigma.comap Prod.fst measurable_fst D).ms] (fun z => (z, z)) := by
      rintro _ ⟨A, hA, rfl⟩; exact hA
    exact hk.comp hdiag
  · have hs : MeasurableSet[(SubSigma.comap Prod.fst measurable_fst D).ms] (k ⁻¹' {k (z₁, z₁)}) :=
      hk (measurableSet_singleton _)
    obtain ⟨A, _, hAeq⟩ := hs
    have hmem : (z₁, z₁) ∈ Prod.fst ⁻¹' A := by rw [hAeq]; rfl
    have hmem2 : (z₁, z₂) ∈ Prod.fst ⁻¹' A := hmem
    rw [hAeq] at hmem2
    exact hmem2

/-- Any `(R × R)`-invariant `K ∈ L^2(relIndepSquare lam D)` is orthogonal to `f₁(p.1) * f₂(p.2)`
whenever `f₁` has vanishing Cesàro mean of `L^2`-norms of `D`-correlations. -/
private theorem relIndepSquare_ortho_of_cesaro {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam) (D : SubSigma Z) (hD : IsInvFactor R D)
    (K : Z × Z → ℂ) (hK2 : MemLp K 2 (relIndepSquare lam D.ms D.le))
    (hKinv : (fun p => K (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] K)
    (f₁ f₂ : Z → ℂ) (M₁ M₂ : ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hM₁ : ∀ z, ‖f₁ z‖ ≤ M₁) (hM₂ : ∀ z, ‖f₂ z‖ ≤ M₂)
    (hces : Tendsto (fun N : ℕ => cesaro N (fun k : ℕ =>
      ∫ z, ‖(lam[fun z' => conj (f₁ z') * f₁ (intIter R k z') | D.ms]) z‖ ^ 2 ∂lam)) atTop (𝓝 0)) :
    ∫ p, K p * (f₁ p.1 * f₂ p.2) ∂(relIndepSquare lam D.ms D.le) = 0 := by
  let σ : Measure (Z × Z) := relIndepSquare lam D.ms D.le
  haveI : IsProbabilityMeasure σ := relIndepSquare_isProbabilityMeasure lam D.ms D.le
  have hσR : MeasurePreserving (R.prodCongr R) σ σ :=
    relIndepSquare_measurePreserving_prod lam hR D hD
  have hM10 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ (Classical.choice (nonempty_of_isProbabilityMeasure lam)))
  have hM20 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (Classical.choice (nonempty_of_isProbabilityMeasure lam)))
  set I : ℂ := ∫ p, K p * (f₁ p.1 * f₂ p.2) ∂σ
  have hcoord : ∀ (k : ℕ) (p : Z × Z),
      intIter (R.prodCongr R) k p = (intIter R k p.1, intIter R k p.2) := by
    intro k p
    induction k with
    | zero => simp [intIter_zero]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm, intIter_add, intIter_one, ih]
      change (R (intIter R k p.1), R (intIter R k p.2)) = _
      rw [← intIter_one R, ← intIter_add, ← intIter_one R, ← intIter_add]
  have hKk : ∀ k : ℕ, (fun p => K (intIter (R.prodCongr R) k p)) =ᵐ[σ] K := by
    intro k
    induction k with
    | zero => exact ae_of_all _ fun p => by simp [intIter_zero]
    | succ k ih =>
      have h1 : (fun p => K (intIter (R.prodCongr R) ((k + 1 : ℕ) : ℤ) p)) =
          (fun p => K (R p.1, R p.2)) ∘ (intIterEquiv (R.prodCongr R) k) := by
        funext p
        simp only [Function.comp_apply, intIterEquiv_apply]
        rw [Nat.cast_add, Nat.cast_one, add_comm, intIter_add, intIter_one]
        rfl
      rw [h1]
      exact ((measurePreserving_intIterEquiv (R.prodCongr R) hσR k).quasiMeasurePreserving.ae_eq_comp
        hKinv).trans ih
  have hI_shift : ∀ k : ℕ, I = ∫ p, K p * (f₁ (intIter R k p.1) * f₂ (intIter R k p.2)) ∂σ := by
    intro k
    have hRk : MeasurePreserving (intIterEquiv (R.prodCongr R) k) σ σ :=
      measurePreserving_intIterEquiv (R.prodCongr R) hσR k
    have h1 : I = ∫ p, K (intIter (R.prodCongr R) k p) *
        (f₁ (intIter R k p.1) * f₂ (intIter R k p.2)) ∂σ := by
      dsimp only [I]
      rw [← hRk.integral_comp' (g := fun p => K p * (f₁ p.1 * f₂ p.2))]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [intIterEquiv_apply, hcoord k p])
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hKk k] with p hp
    rw [hp]
  let c : ℤ → ℝ := fun k =>
    ∫ z, ‖(lam[fun z' => conj (f₁ z') * f₁ (intIter R k z') | D.ms]) z‖ ^ 2 ∂lam
  have hc_neg : ∀ k : ℤ, c (-k) = c k := fun k => by
    dsimp only [c]
    have hRk := measurePreserving_intIterEquiv R hR k
    have hDk := isInvFactor_intIterEquiv hD k
    have h1 : lam[fun z' => conj (f₁ (intIter R k z')) * f₁ z' | D.ms] =ᵐ[lam]
        fun z => (lam[fun z' => conj (f₁ z') * f₁ (intIter R (-k) z') | D.ms]) (intIter R k z) := by
      have hinv := condExp_comp_equiv_inv hRk hDk (fun z' => conj (f₁ z') * f₁ (intIter R (-k) z'))
        (integrable_of_bound_complex lam _
          ((Complex.continuous_conj.measurable.comp hf₁).mul (hf₁.comp (measurable_intIter R (-k))))
          (M₁ * M₁) fun z => by
            change ‖conj (f₁ z) * f₁ (intIter R (-k) z)‖ ≤ M₁ * M₁
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hM₁ _) (hM₁ _) (norm_nonneg _) hM10)
      refine (condExp_congr_ae (ae_of_all _ fun z => ?_)).trans hinv
      simp only [intIterEquiv_apply, ← intIter_add, neg_add_cancel, intIter_zero]
    have h2 : lam[fun z' => conj (conj (f₁ z') * f₁ (intIter R k z')) | D.ms] =ᵐ[lam]
        fun z => conj ((lam[fun z' => conj (f₁ z') * f₁ (intIter R k z') | D.ms]) z) :=
      (Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
        (integrable_of_bound_complex lam _
          ((Complex.continuous_conj.measurable.comp hf₁).mul (hf₁.comp (measurable_intIter R k)))
          (M₁ * M₁) fun z => by
            change ‖conj (f₁ z) * f₁ (intIter R k z)‖ ≤ M₁ * M₁
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hM₁ _) (hM₁ _) (norm_nonneg _) hM10)
        (m := D.ms)).symm
    have h3 : (fun z' => conj (f₁ (intIter R k z')) * f₁ z') =
        fun z' => conj (conj (f₁ z') * f₁ (intIter R k z')) := by funext z'; simp [mul_comm]
    rw [← hRk.integral_comp' (g := fun z => ‖(lam[fun z' => conj (f₁ z') * f₁ (intIter R (-k) z') | D.ms]) z‖ ^ 2)]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with z hz1 hz2
    rw [intIterEquiv_apply, ← hz1, h3, hz2, Complex.norm_conj]
  have hpair : ∀ k₁ k₂ : ℕ,
      ‖∫ p, (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
        (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ‖ ≤
        M₂ ^ 2 * Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ))) := by
    intro k₁ k₂
    let u₁ : Z → ℂ := fun z => f₁ (intIter R k₁ z) * conj (f₁ (intIter R k₂ z))
    let u₂ : Z → ℂ := fun z => f₂ (intIter R k₁ z) * conj (f₂ (intIter R k₂ z))
    have hu₁m : Measurable u₁ := (hf₁.comp (measurable_intIter R k₁)).mul
      (Complex.continuous_conj.measurable.comp (hf₁.comp (measurable_intIter R k₂)))
    have hu₂m : Measurable u₂ := (hf₂.comp (measurable_intIter R k₁)).mul
      (Complex.continuous_conj.measurable.comp (hf₂.comp (measurable_intIter R k₂)))
    have hu₁b : ∀ z, ‖u₁ z‖ ≤ M₁ * M₁ := fun z => by
      dsimp only [u₁]; rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hM₁ _) (hM₁ _) (norm_nonneg _) hM10
    have hu₂b : ∀ z, ‖u₂ z‖ ≤ M₂ * M₂ := fun z => by
      dsimp only [u₂]; rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hM₂ _) (hM₂ _) (norm_nonneg _) hM20
    rw [relIndepSquare_integral_mul lam D u₁ u₂ hu₁m hu₂m (max (M₁ * M₁) (M₂ * M₂))
      (fun z => (hu₁b z).trans (le_max_left _ _)) (fun z => (hu₂b z).trans (le_max_right _ _))]
    have hcond2 : ∀ᵐ z ∂lam, ‖(lam[u₂ | D.ms]) z‖ ≤ M₂ ^ 2 := by
      have hle := norm_condExp_le (m := D.ms) (μ := lam) u₂
      have hbd2 : lam[fun z => ‖u₂ z‖ | D.ms] ≤ᵐ[lam] fun _ => M₂ ^ 2 := by
        rw [← condExp_const (μ := lam) D.le (M₂ ^ 2)]
        exact condExp_mono (Integrable.of_bound hu₂m.norm.aestronglyMeasurable (M₂ * M₂)
          (ae_of_all _ fun z => by
            change ‖‖u₂ z‖‖ ≤ M₂ * M₂
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hu₂b z))
          (integrable_const _) (ae_of_all _ fun z => by rw [sq]; exact hu₂b z)
      filter_upwards [hle, hbd2] with z h1 h2 using h1.trans h2
    have hstep1 : ‖∫ z, (lam[u₁ | D.ms]) z * (lam[u₂ | D.ms]) z ∂lam‖ ≤
        M₂ ^ 2 * ∫ z, ‖(lam[u₁ | D.ms]) z‖ ∂lam := by
      calc _ ≤ ∫ z, ‖(lam[u₁ | D.ms]) z * (lam[u₂ | D.ms]) z‖ ∂lam := norm_integral_le_integral_norm _
        _ ≤ ∫ z, M₂ ^ 2 * ‖(lam[u₁ | D.ms]) z‖ ∂lam := by
            refine integral_mono_ae ?_ (integrable_condExp.norm.const_mul _) ?_
            · exact (integrable_mul_top integrable_condExp
                (memLp_top_of_bound
                  ((stronglyMeasurable_condExp (μ := lam) (m := D.ms) (f := u₂)).mono D.le).aestronglyMeasurable
                  (M₂ ^ 2) hcond2)).norm
            · filter_upwards [hcond2] with z hz
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ = M₂ ^ 2 * ∫ z, ‖(lam[u₁ | D.ms]) z‖ ∂lam := integral_const_mul _ _
    have hL1_L2 : ∫ z, ‖(lam[u₁ | D.ms]) z‖ ∂lam ≤ Real.sqrt (∫ z, ‖(lam[u₁ | D.ms]) z‖ ^ 2 ∂lam) := by
      have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (ae_of_all _ fun _ => zero_le_one)
        (ae_of_all _ fun z => norm_nonneg ((lam[u₁ | D.ms]) z)) (memLp_const (1 : ℝ))
        (by rw [h2_eq]; exact ((wdr_memLp_two_of_top (memLp_top_of_bound hu₁m.aestronglyMeasurable (M₁ * M₁)
          (ae_of_all _ hu₁b))).condExp one_le_two).norm)
      simpa [Real.sqrt_eq_rpow] using hcs
    have hshift_u1 : ∫ z, ‖(lam[u₁ | D.ms]) z‖ ^ 2 ∂lam = c ((k₁ : ℤ) - (k₂ : ℤ)) := by
      dsimp only [c]
      have hRk2 := measurePreserving_intIterEquiv R hR k₂
      have hDk2 := isInvFactor_intIterEquiv hD k₂
      have hcomp := condExp_comp_equiv_inv hRk2 hDk2
        (fun z' => conj (f₁ z') * f₁ (intIter R ((k₁ : ℤ) - (k₂ : ℤ)) z'))
        (integrable_of_bound_complex lam _
          ((Complex.continuous_conj.measurable.comp hf₁).mul (hf₁.comp (measurable_intIter R _)))
          (M₁ * M₁) fun z => by
            change ‖conj (f₁ z) * f₁ (intIter R ((k₁ : ℤ) - (k₂ : ℤ)) z)‖ ≤ M₁ * M₁
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hM₁ _) (hM₁ _) (norm_nonneg _) hM10)
      have hcongr : u₁ = fun z' => conj (f₁ ((intIterEquiv R k₂) z')) *
          f₁ (intIter R ((k₁ : ℤ) - (k₂ : ℤ)) ((intIterEquiv R k₂) z')) := by
        funext z'; simp only [u₁, intIterEquiv_apply, ← intIter_add, sub_add_cancel, mul_comm]
      rw [← hRk2.integral_comp' (g := fun z =>
        ‖(lam[fun z' => conj (f₁ z') * f₁ (intIter R ((k₁ : ℤ) - (k₂ : ℤ)) z') | D.ms]) z‖ ^ 2)]
      refine integral_congr_ae ?_
      filter_upwards [hcomp] with z hz
      rw [hcongr, hz]
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hL1_L2.trans_eq (congrArg Real.sqrt hshift_u1))
      (sq_nonneg M₂))
  have hbd : ∀ N : ℕ, 0 < N → ‖I‖ ^ 2 ≤ (∫ p, ‖K p‖ ^ 2 ∂σ) *
      (M₂ ^ 2 * Real.sqrt (2 * cesaro N (fun k : ℕ => c (k : ℤ)))) := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    let AN : Z × Z → ℂ := fun p =>
      ((N : ℂ))⁻¹ * ∑ k ∈ Finset.range N, f₁ (intIter R k p.1) * f₂ (intIter R k p.2)
    have hAN_m : Measurable AN :=
      (Finset.measurable_fun_sum (Finset.range N) fun k _ =>
        ((hf₁.comp (measurable_intIter R k)).comp measurable_fst).mul
          ((hf₂.comp (measurable_intIter R k)).comp measurable_snd)).const_mul _
    have hAN_b : ∀ p, ‖AN p‖ ≤ M₁ * M₂ := fun p => by
      dsimp only [AN]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ k ∈ Finset.range N, f₁ (intIter R k p.1) * f₂ (intIter R k p.2)‖ ≤
          (N : ℝ) * (M₁ * M₂) := by
        calc ‖∑ k ∈ Finset.range N, f₁ (intIter R k p.1) * f₂ (intIter R k p.2)‖
              ≤ ∑ k ∈ Finset.range N, ‖f₁ (intIter R k p.1) * f₂ (intIter R k p.2)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range N, (M₁ * M₂) := Finset.sum_le_sum fun k _ => by
              rw [norm_mul]; exact mul_le_mul (hM₁ _) (hM₂ _) (norm_nonneg _) hM10
          _ = (N : ℝ) * (M₁ * M₂) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (M₁ * M₂)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = M₁ * M₂ := inv_mul_cancel_left₀ hN' _
    have hI_eq : I = ∫ p, K p * AN p ∂σ := by
      have h1 : I = ((N : ℂ))⁻¹ * ∑ k ∈ Finset.range N,
          ∫ p, K p * (f₁ (intIter R k p.1) * f₂ (intIter R k p.2)) ∂σ := by
        simp_rw [← hI_shift]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact (inv_mul_cancel_left₀ hNC I).symm
      rw [h1]
      have hi : ∀ k ∈ Finset.range N,
          Integrable (fun p => K p * (f₁ (intIter R k p.1) * f₂ (intIter R k p.2))) σ := fun k _ =>
        integrable_mul_top (hK2.integrable one_le_two)
          (memLp_top_of_bound (((hf₁.comp (measurable_intIter R k)).comp measurable_fst).mul
            ((hf₂.comp (measurable_intIter R k)).comp measurable_snd)).aestronglyMeasurable
            (M₁ * M₂) (ae_of_all _ fun p => by
              change ‖f₁ (intIter R k p.1) * f₂ (intIter R k p.2)‖ ≤ M₁ * M₂
              rw [norm_mul]; exact mul_le_mul (hM₁ _) (hM₂ _) (norm_nonneg _) hM10))
      rw [← integral_finsetSum _ hi, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [AN]
      rw [← mul_assoc, mul_comm (K p) ((N : ℂ)⁻¹), mul_assoc, ← Finset.mul_sum]
    have hCS : ‖I‖ ^ 2 ≤ (∫ p, ‖K p‖ ^ 2 ∂σ) * (∫ p, ‖AN p‖ ^ 2 ∂σ) := by
      rw [hI_eq]
      have h1 : ‖∫ p, K p * AN p ∂σ‖ ≤ ∫ p, ‖K p‖ * ‖AN p‖ ∂σ :=
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun p => norm_mul _ _))
      have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hANn : MemLp (fun p => ‖AN p‖) 2 σ :=
        wdr_memLp_two_of_top (memLp_top_of_bound hAN_m.norm.aestronglyMeasurable (M₁ * M₂)
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hAN_b p))
      have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (ae_of_all _ fun p => norm_nonneg (K p))
        (ae_of_all _ fun p => norm_nonneg (AN p)) (by rw [h2_eq]; exact hK2.norm) (by rw [h2_eq]; exact hANn)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      rw [mul_pow] at hsq
      have hp1 : ((∫ p, ‖K p‖ ^ (2 : ℝ) ∂σ) ^ ((1 : ℝ) / 2)) ^ 2 = ∫ p, ‖K p‖ ^ 2 ∂σ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun p => by positivity)]
        norm_num
      have hp2 : ((∫ p, ‖AN p‖ ^ (2 : ℝ) ∂σ) ^ ((1 : ℝ) / 2)) ^ 2 = ∫ p, ‖AN p‖ ^ 2 ∂σ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun p => by positivity)]
        norm_num
      rw [hp1, hp2] at hsq
      exact hsq
    have hAN_sq : ∫ p, ‖AN p‖ ^ 2 ∂σ ≤ M₂ ^ 2 * Real.sqrt (2 * cesaro N (fun k : ℕ => c (k : ℤ))) := by
      have hexp : ∫ p, ‖AN p‖ ^ 2 ∂σ =
          ((N : ℝ)⁻¹ ^ 2) * (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
            ∫ p, (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
              (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ).re := by
        have hpt : ∀ p, (‖AN p‖ ^ 2 : ℝ) = ((N : ℝ)⁻¹ ^ 2) *
            (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2)))).re := fun p => by
          dsimp only [AN]; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]; congr 1
          have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z => by
            simp [Complex.sq_norm, Complex.normSq_apply]
          rw [hns, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum, map_mul]
          congr 1; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
        simp_rw [hpt]; rw [integral_const_mul]; congr 1
        have hi : ∀ k₁ ∈ Finset.range N, ∀ k₂ ∈ Finset.range N,
            Integrable (fun p : Z × Z =>
              (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2)))) σ := fun k₁ _ k₂ _ =>
          integrable_of_bound_complex σ _
            ((((hf₁.comp (measurable_intIter R k₁)).comp measurable_fst).mul
              ((Complex.continuous_conj.measurable.comp (hf₁.comp (measurable_intIter R k₂))).comp measurable_fst)).mul
             (((hf₂.comp (measurable_intIter R k₁)).comp measurable_snd).mul
              ((Complex.continuous_conj.measurable.comp (hf₂.comp (measurable_intIter R k₂))).comp measurable_snd)))
            ((M₁ * M₁) * (M₂ * M₂)) fun p => by
              change ‖(f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2)))‖ ≤ _
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
              exact mul_le_mul (mul_le_mul (hM₁ _) (hM₁ _) (norm_nonneg _) hM10)
                (mul_le_mul (hM₂ _) (hM₂ _) (norm_nonneg _) hM20)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM10 hM10)
        have hsum_i : Integrable (fun p => ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
            (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
              (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2)))) σ :=
          integrable_finsetSum _ fun k₁ hk₁ => integrable_finsetSum _ fun k₂ hk₂ => hi k₁ hk₁ k₂ hk₂
        have hre_eq : ∫ p, (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
            (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
              (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2)))).re ∂σ =
            (∫ p, ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ).re :=
          Complex.reCLM.integral_comp_comm hsum_i
        rw [hre_eq]
        congr 1
        rw [integral_finsetSum _ fun k₁ hk₁ => integrable_finsetSum _ fun k₂ hk₂ => hi k₁ hk₁ k₂ hk₂]
        exact Finset.sum_congr rfl fun k₁ hk₁ => integral_finsetSum _ fun k₂ hk₂ => hi k₁ hk₁ k₂ hk₂
      rw [hexp]
      have hnn : ∀ k : ℤ, 0 ≤ c k := fun k => integral_nonneg fun z => sq_nonneg _
      have hstepA : (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
          ∫ p, (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
            (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ).re ≤
          M₂ ^ 2 * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ))) := by
        calc _ ≤ ‖∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              ∫ p, (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ‖ := Complex.re_le_norm _
          _ ≤ ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              ‖∫ p, (f₁ (intIter R k₁ p.1) * conj (f₁ (intIter R k₂ p.1))) *
                (f₂ (intIter R k₁ p.2) * conj (f₂ (intIter R k₂ p.2))) ∂σ‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => norm_sum_le _ _)
          _ ≤ ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              M₂ ^ 2 * Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ))) :=
              Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hpair k₁ k₂
          _ = M₂ ^ 2 * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ))) := by simp_rw [← Finset.mul_sum]
      have hstepB : ((N : ℝ)⁻¹ ^ 2) * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
          Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ))) ≤
          Real.sqrt (((N : ℝ)⁻¹ ^ 2) * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
            c ((k₁ : ℤ) - (k₂ : ℤ))) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N ×ˢ Finset.range N)
          (fun _ => (1 : ℝ)) (fun q : ℕ × ℕ => Real.sqrt (c ((q.1 : ℤ) - (q.2 : ℤ))))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, Finset.card_range,
          nsmul_eq_mul, mul_one, Real.sq_sqrt (hnn _), Finset.sum_product] at hcs
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow]
        calc ((N : ℝ)⁻¹ ^ 2) ^ 2 * (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ)))) ^ 2
            ≤ ((N : ℝ)⁻¹ ^ 2) ^ 2 * (((N : ℝ) * (N : ℝ)) *
              ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, c ((k₁ : ℤ) - (k₂ : ℤ))) :=
              mul_le_mul_of_nonneg_left (by simpa [Nat.cast_mul] using hcs) (sq_nonneg _)
          _ = ((N : ℝ)⁻¹ ^ 2) * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              c ((k₁ : ℤ) - (k₂ : ℤ)) := by field_simp [hN']
      have hstepC : ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, c ((k₁ : ℤ) - (k₂ : ℤ)) ≤
          2 * (N : ℝ) * ∑ k ∈ Finset.range N, c (k : ℤ) := by
        have hsplit : ∀ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, c ((k₁ : ℤ) - (k₂ : ℤ)) ≤
            2 * ∑ k ∈ Finset.range N, c (k : ℤ) := by
          intro k₁ hk₁
          have hk₁N : k₁ < N := Finset.mem_range.mp hk₁
          have hle1 : ∑ k₂ ∈ (Finset.range N).filter (· ≤ k₁), c ((k₁ : ℤ) - (k₂ : ℤ)) ≤
              ∑ k ∈ Finset.range N, c (k : ℤ) := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (s := ((Finset.range N).filter (· ≤ k₁)).image (fun k₂ => k₁ - k₂))
              (t := Finset.range N) (fun d hd => by
                obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hd; exact Finset.mem_range.mpr (by omega))
              (fun k _ _ => hnn k)
            refine le_of_eq_of_le ?_ hsub
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
              rw [Nat.cast_sub (Finset.mem_filter.mp hk₂).2]
            · intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              dsimp only at hab; omega
          have hle2 : ∑ k₂ ∈ (Finset.range N).filter (fun k₂ => ¬ k₂ ≤ k₁), c ((k₁ : ℤ) - (k₂ : ℤ)) ≤
              ∑ k ∈ Finset.range N, c (k : ℤ) := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (s := ((Finset.range N).filter (fun k₂ => ¬ k₂ ≤ k₁)).image (fun k₂ => k₂ - k₁))
              (t := Finset.range N) (fun d hd => by
                obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hd
                have hk₂N : k₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
                exact Finset.mem_range.mpr (by omega))
              (fun k _ _ => hnn k)
            refine le_of_eq_of_le ?_ hsub
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
              have hlt : k₁ < k₂ := Nat.lt_of_not_ge (Finset.mem_filter.mp hk₂).2
              rw [← hc_neg, neg_sub, Nat.cast_sub hlt.le]
            · intro a ha b hb hab
              have ha' : k₁ < a := Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
              have hb' : k₁ < b := Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2
              dsimp only at hab; omega
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ k₁)
            (fun k₂ => c ((k₁ : ℤ) - (k₂ : ℤ)))).symm
          linarith
        calc _ ≤ ∑ _k₁ ∈ Finset.range N, (2 * ∑ k ∈ Finset.range N, c (k : ℤ)) :=
              Finset.sum_le_sum hsplit
          _ = 2 * (N : ℝ) * ∑ k ∈ Finset.range N, c (k : ℤ) := by simp; ring
      have hstepD : ((N : ℝ)⁻¹ ^ 2) * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
          c ((k₁ : ℤ) - (k₂ : ℤ)) ≤ 2 * cesaro N (fun k : ℕ => c (k : ℤ)) := by
        unfold cesaro
        calc _ ≤ ((N : ℝ)⁻¹ ^ 2) * (2 * (N : ℝ) * ∑ k ∈ Finset.range N, c (k : ℤ)) :=
              mul_le_mul_of_nonneg_left hstepC (sq_nonneg _)
          _ = 2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, c (k : ℤ)) := by field_simp [hN']
      calc _ ≤ ((N : ℝ)⁻¹ ^ 2) * (M₂ ^ 2 * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ)))) := mul_le_mul_of_nonneg_left hstepA (sq_nonneg _)
        _ = M₂ ^ 2 * (((N : ℝ)⁻¹ ^ 2) * ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
              Real.sqrt (c ((k₁ : ℤ) - (k₂ : ℤ)))) := by ring
        _ ≤ M₂ ^ 2 * Real.sqrt (2 * cesaro N (fun k : ℕ => c (k : ℤ))) :=
            mul_le_mul_of_nonneg_left (hstepB.trans (Real.sqrt_le_sqrt hstepD)) (sq_nonneg M₂)
    exact hCS.trans (mul_le_mul_of_nonneg_left hAN_sq (integral_nonneg fun p => sq_nonneg _))
  have hlim : Tendsto (fun N : ℕ => (∫ p, ‖K p‖ ^ 2 ∂σ) *
      (M₂ ^ 2 * Real.sqrt (2 * cesaro N (fun k : ℕ => c (k : ℤ))))) atTop (𝓝 0) := by
    have h1 := ((hces.const_mul 2).sqrt.const_mul (M₂ ^ 2)).const_mul (∫ p, ‖K p‖ ^ 2 ∂σ)
    simpa [c] using h1
  have hle0 : ‖I‖ ^ 2 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun N hN => hbd N hN⟩)
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖I‖])

/-- Cesàro mean of `L^2`-norms of `D`-correlations vanishes for a basic product with a centered factor. -/
private theorem cesaro_vanish_of_cond_prod
    (hPub : PublishedInputs)
    {Z : Type} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    (lam : Measure Z) [IsProbabilityMeasure lam] (R : Z ≃ᵐ Z) (D : SubSigma Z) (hD : IsInvFactor R D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)]
    (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)]
    (T : ∀ t, X t ≃ᵐ X t) (hT : ∀ t, MeasurePreserving (T t) (μ t) (μ t))
    (Dt : ∀ t, SubSigma (X t)) (hRWM : ∀ t, IsRelativelyWeaklyMixing (μ t) (T t) (Dt t))
    (π : ∀ t, Z → X t) (hπ : ∀ t, MeasurePreserving (π t) lam (μ t))
    (hπ_eq : ∀ t z, π t (R z) = T t (π t z))
    (hprod : ∀ (φ : ∀ t : ι, X t → ℂ),
      (∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1) →
      lam[fun z => ∏ t : ι, φ t (π t z) | D.ms] =ᵐ[lam]
        fun z => ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z))
    (ψ : Z → ℂ) (hψ : Measurable[D.ms] ψ) (hψ1 : ∀ z, ‖ψ z‖ ≤ 1)
    (φ : ∀ t : ι, X t → ℂ) (hφ : ∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1)
    (t₀ : ι) (ht₀ : (μ t₀)[φ t₀ | (Dt t₀).ms] =ᵐ[μ t₀] 0) :
    Tendsto (fun N : ℕ => cesaro N (fun k : ℕ =>
      ∫ z, ‖(lam[fun z' => conj (ψ z' * ∏ t, φ t (π t z')) *
        (ψ (intIter R k z') * ∏ t, φ t (π t (intIter R k z'))) | D.ms]) z‖ ^ 2 ∂lam))
      atTop (𝓝 0) := by
  have hrwm0 := ((hPub.ghwxz26_rwm_power (X t₀) (μ t₀) (T t₀) (hT t₀) (Dt t₀) (hRWM t₀).1).2.mp
    (hRWM t₀)) (φ t₀) (fun x => conj (φ t₀ x))
    (memLp_top_of_bound (hφ t₀).1.aestronglyMeasurable 1 (ae_of_all _ (hφ t₀).2))
    (memLp_top_of_bound (Complex.continuous_conj.measurable.comp (hφ t₀).1).aestronglyMeasurable
      1 (ae_of_all _ fun x => by simpa using (hφ t₀).2 x)) ht₀
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hrwm0
  · unfold cesaro
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => integral_nonneg fun z => sq_nonneg _)
  · unfold cesaro
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hψk : Measurable[D.ms] (fun z => conj (ψ z) * ψ (intIter R k z)) :=
      (Complex.continuous_conj.measurable.comp hψ).mul
        (hψ.comp (measurable_of_isInvFactor (isInvFactor_intIterEquiv hD k)))
    have hψk1 : ∀ z, ‖conj (ψ z) * ψ (intIter R k z)‖ ≤ 1 := fun z => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hψ1 z) (hψ1 _) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hπk : ∀ (t : ι) (j : ℕ) (z : Z), π t (intIter R j z) = intIter (T t) j (π t z) := by
      intro t j z
      induction j with
      | zero => simp [intIter_zero]
      | succ j ih =>
        rw [Nat.cast_add, Nat.cast_one, add_comm, intIter_add, intIter_one, hπ_eq, ih,
          ← intIter_one (T t), ← intIter_add]
    let Φ : ∀ t : ι, X t → ℂ := fun t x => conj (φ t x) * φ t (intIter (T t) k x)
    have hΦ : ∀ t, Measurable (Φ t) ∧ ∀ x, ‖Φ t x‖ ≤ 1 := fun t =>
      ⟨(Complex.continuous_conj.measurable.comp (hφ t).1).mul
        ((hφ t).1.comp (measurable_intIter (T t) k)), fun x => by
          change ‖conj (φ t x) * φ t (intIter (T t) k x)‖ ≤ 1
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul ((hφ t).2 x) ((hφ t).2 _) (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
    have hrew : (fun z' => conj (ψ z' * ∏ t, φ t (π t z')) *
        (ψ (intIter R k z') * ∏ t, φ t (π t (intIter R k z')))) =
        fun z' => (conj (ψ z') * ψ (intIter R k z')) * ∏ t, Φ t (π t z') := by
      funext z'
      simp only [map_mul, map_prod, hπk, Φ]
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    have hce1 : lam[fun z' => (conj (ψ z') * ψ (intIter R k z')) * ∏ t, Φ t (π t z') | D.ms] =ᵐ[lam]
        fun z => (conj (ψ z) * ψ (intIter R k z)) * lam[fun z' => ∏ t, Φ t (π t z') | D.ms] z :=
      condExp_mul_complex_left D (fun z' => conj (ψ z') * ψ (intIter R k z'))
        (fun z' => ∏ t, Φ t (π t z')) hψk.stronglyMeasurable 1 hψk1
        (integrable_of_bound_complex lam _
          (Finset.measurable_fun_prod _ fun t _ => (hΦ t).1.comp (hπ t).measurable) 1 fun z => by
            change ‖∏ t, Φ t (π t z)‖ ≤ 1
            rw [norm_prod]
            exact prod_norm_le_one _ _ fun t _ => (hΦ t).2 _)
    have hce2 := hprod Φ hΦ
    have hce_all : ∀ᵐ z ∂lam, ∀ t : ι, ‖((μ t)[Φ t | (Dt t).ms]) (π t z)‖ ≤ 1 :=
      ae_all_iff.mpr fun t => (hπ t).quasiMeasurePreserving.ae (by
        have hle := norm_condExp_le (m := (Dt t).ms) (μ := μ t) (Φ t)
        have hbd : (μ t)[fun x => ‖Φ t x‖ | (Dt t).ms] ≤ᵐ[μ t] fun _ => (1 : ℝ) := by
          rw [← condExp_const (μ := μ t) (Dt t).le (1 : ℝ)]
          exact condExp_mono (wdr_integrable_of_abs_le (μ t) _ (hΦ t).1.norm 1 fun x => by
            change |‖Φ t x‖| ≤ 1; rw [abs_of_nonneg (norm_nonneg _)]; exact (hΦ t).2 x)
            (integrable_const 1) (ae_of_all _ fun x => (hΦ t).2 x)
        filter_upwards [hle, hbd] with x hx1 hx2 using hx1.trans hx2)
    have hpt : ∀ᵐ z ∂lam,
        ‖(lam[fun z' => conj (ψ z' * ∏ t, φ t (π t z')) *
          (ψ (intIter R k z') * ∏ t, φ t (π t (intIter R k z'))) | D.ms]) z‖ ^ 2 ≤
        ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) (π t₀ z)‖ ^ 2 := by
      rw [hrew]
      filter_upwards [hce1, hce2, hce_all] with z hz1 hz2 hzt
      rw [hz1, hz2, norm_mul, norm_prod]
      have hprod_le : ∏ t : ι, ‖((μ t)[Φ t | (Dt t).ms]) (π t z)‖ ≤
          ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) (π t₀ z)‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (prod_norm_le_one _ _ fun t _ => hzt t)
      have hle1 : ‖conj (ψ z) * ψ (intIter R k z)‖ *
          ∏ t : ι, ‖((μ t)[Φ t | (Dt t).ms]) (π t z)‖ ≤
          ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) (π t₀ z)‖ :=
        (mul_le_mul_of_nonneg_right (hψk1 z) (Finset.prod_nonneg fun t _ => norm_nonneg _)).trans
          ((one_mul _).trans_le hprod_le)
      exact pow_le_pow_left₀ (by positivity) hle1 2
    have hRHS_eq : ∫ z, ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) (π t₀ z)‖ ^ 2 ∂lam =
        ∫ x, ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) x‖ ^ 2 ∂(μ t₀) :=
      mp_integral_comp (hπ t₀) (fun x => ‖((μ t₀)[Φ t₀ | (Dt t₀).ms]) x‖ ^ 2)
        (((stronglyMeasurable_condExp.mono (Dt t₀).le).norm.pow 2).aestronglyMeasurable)
    rw [← hRHS_eq]
    have hL2_lhs : MemLp (lam[fun z' => (conj (ψ z') * ψ (intIter R k z')) * ∏ t, Φ t (π t z') | D.ms]) 2 lam := by
      refine (wdr_memLp_two_of_top (memLp_top_of_bound
        ((hψk.mono D.le le_rfl).mul (Finset.measurable_fun_prod _ fun t _ =>
          (hΦ t).1.comp (hπ t).measurable)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
            change ‖(conj (ψ z) * ψ (intIter R k z)) * ∏ t, Φ t (π t z)‖ ≤ 1
            rw [norm_mul, norm_prod]
            exact (mul_le_mul (hψk1 z) (prod_norm_le_one _ _ fun t _ => (hΦ t).2 _)
              (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num)))).condExp one_le_two
    have hL2_rhs : MemLp (fun z => ((μ t₀)[Φ t₀ | (Dt t₀).ms]) (π t₀ z)) 2 lam :=
      ((wdr_memLp_two_of_top (memLp_top_of_bound (hΦ t₀).1.aestronglyMeasurable 1
        (ae_of_all _ (hΦ t₀).2))).condExp one_le_two).comp_measurePreserving (hπ t₀)
    refine integral_mono_ae ?_ hL2_rhs.norm.integrable_sq hpt
    rw [hrew]; exact hL2_lhs.norm.integrable_sq

set_option maxHeartbeats 800000 in
/-- **Master Conditional-Product RWM Lemma** (`[GHWXZ26, (2.5)]`). -/
theorem rwm_of_cond_prod
    (hPub : PublishedInputs)
    {Z : Type} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    (lam : Measure Z) [IsProbabilityMeasure lam] (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (D : SubSigma Z) (hD : IsInvFactor R D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)]
    (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)]
    (T : ∀ t, X t ≃ᵐ X t) (hT : ∀ t, MeasurePreserving (T t) (μ t) (μ t))
    (Dt : ∀ t, SubSigma (X t)) (hRWM : ∀ t, IsRelativelyWeaklyMixing (μ t) (T t) (Dt t))
    (π : ∀ t, Z → X t) (hπ : ∀ t, MeasurePreserving (π t) lam (μ t))
    (hπ_eq : ∀ t z, π t (R z) = T t (π t z))
    (hDt_le : ∀ t, (SubSigma.comap (π t) (hπ t).measurable (Dt t)).ms ≤ D.ms)
    (hprod : ∀ (φ : ∀ t : ι, X t → ℂ),
      (∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1) →
      lam[fun z => ∏ t : ι, φ t (π t z) | D.ms] =ᵐ[lam]
        fun z => ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z)) :
    let F : SubSigma Z := D.sup (SubSigma.iSup fun t : ι =>
      SubSigma.comap (π t) (hπ t).measurable (SubSigma.top (X t)))
    ∀ H : Z × Z → ℂ, MemLp H 2 (relIndepSquare lam D.ms D.le) →
      AEStronglyMeasurable[F.ms.prod F.ms] H (relIndepSquare lam D.ms D.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] H →
      ∃ g : Z → ℂ, Measurable[D.ms] g ∧ H =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.1) := by
  intro F H hH2 hHF hHinv
  let σ : Measure (Z × Z) := relIndepSquare lam D.ms D.le
  haveI : IsProbabilityMeasure σ := relIndepSquare_isProbabilityMeasure lam D.ms D.le
  have hσR : MeasurePreserving (R.prodCongr R) σ σ :=
    relIndepSquare_measurePreserving_prod lam hR D hD
  have hswap : MeasurePreserving Prod.swap σ σ := relIndepSquare_measurePreserving_swap lam D
  let Dfst : SubSigma (Z × Z) := SubSigma.comap Prod.fst measurable_fst D
  have hDfst_inv : IsInvFactor (R.prodCongr R) Dfst :=
    isInvFactor_comap Prod.fst measurable_fst (fun _ => rfl) hD
  let H' : Z × Z → ℂ := H - σ[H | Dfst.ms]
  have hH'2 : MemLp H' 2 σ := hH2.sub (hH2.condExp one_le_two)
  have hH'inv : (fun p => H' (R p.1, R p.2)) =ᵐ[σ] H' := by
    have hc := condExp_comp_equiv_inv hσR hDfst_inv H (hH2.integrable one_le_two)
    have hcongr : σ[fun p => H ((R.prodCongr R) p) | Dfst.ms] =ᵐ[σ] σ[H | Dfst.ms] :=
      condExp_congr_ae hHinv
    filter_upwards [hHinv, hc, hcongr] with p hp1 hp2 hp3
    change H (R p.1, R p.2) - (σ[H | Dfst.ms]) ((R.prodCongr R) p) = H p - (σ[H | Dfst.ms]) p
    rw [hp1, ← hp2, hp3]
  have hH'F : AEStronglyMeasurable[F.ms.prod F.ms] H' σ := by
    have hle : Dfst.ms ≤ F.ms.prod F.ms :=
      (MeasurableSpace.comap_mono (le_sup_left : D.ms ≤ F.ms)).trans le_sup_left
    exact hHF.sub (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable
  -- H' is orthogonal to every bounded Dfst-measurable function
  have hH'_ortho_Dfst : ∀ (g : Z → ℂ), Measurable[D.ms] g → (∃ M, ∀ z, ‖g z‖ ≤ M) →
      ∫ p, H' p * g p.1 ∂σ = 0 := by
    intro g hg ⟨M, hM⟩
    have hgDfst : StronglyMeasurable[Dfst.ms] (fun p : Z × Z => g p.1) :=
      hg.stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
    have hgtop : MemLp (fun p : Z × Z => g p.1) ⊤ σ :=
      memLp_top_of_bound ((hg.mono D.le le_rfl).comp measurable_fst).aestronglyMeasurable M
        (ae_of_all _ fun p => hM p.1)
    have hiH : Integrable (fun p : Z × Z => H p * g p.1) σ :=
      integrable_mul_top (hH2.integrable one_le_two) hgtop
    have hiE : Integrable (fun p : Z × Z => σ[H | Dfst.ms] p * g p.1) σ :=
      integrable_mul_top integrable_condExp hgtop
    have hce : σ[fun p : Z × Z => H p * g p.1 | Dfst.ms] =ᵐ[σ]
        fun p : Z × Z => σ[H | Dfst.ms] p * g p.1 := by
      have h1 := condExp_mul_complex_left Dfst (fun p : Z × Z => g p.1) H hgDfst M (fun p => hM p.1)
        (hH2.integrable one_le_two)
      have hcomm : (fun p : Z × Z => H p * g p.1) = fun p => g p.1 * H p := funext fun p => mul_comm _ _
      rw [hcomm]
      exact h1.mono fun p hp => by dsimp only at hp ⊢; rw [hp, mul_comm]
    have hsub : (fun p : Z × Z => H' p * g p.1) =
        fun p => H p * g p.1 - σ[H | Dfst.ms] p * g p.1 := by
      funext p; simp [H', sub_mul]
    rw [hsub, integral_sub hiH hiE, ← integral_congr_ae hce, integral_condExp Dfst.le, sub_self]
  have hOrthoL : ∀ (ψ : Z → ℂ) (φ : ∀ t : ι, X t → ℂ) (f₂ : Z → ℂ) (M₂ : ℝ),
      Measurable[D.ms] ψ → (∀ z, ‖ψ z‖ ≤ 1) →
      (∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1) →
      (∃ t₀ : ι, (μ t₀)[φ t₀ | (Dt t₀).ms] =ᵐ[μ t₀] 0) →
      Measurable f₂ → (∀ z, ‖f₂ z‖ ≤ M₂) →
      ∫ p, H' p * ((ψ p.1 * ∏ t, φ t (π t p.1)) * f₂ p.2) ∂σ = 0 := by
    intro ψ φ f₂ M₂ hψ hψ1 hφ ⟨t₀, ht₀⟩ hf₂ hM₂
    refine relIndepSquare_ortho_of_cesaro lam R hR D hD H' hH'2 hH'inv
      (fun z => ψ z * ∏ t, φ t (π t z)) f₂ 1 M₂
      ((hψ.mono D.le le_rfl).mul (Finset.measurable_fun_prod _ fun t _ => (hφ t).1.comp (hπ t).measurable))
      hf₂ (fun z => by
        rw [norm_mul, norm_prod]
        exact (mul_le_mul (hψ1 z) (prod_norm_le_one _ _ fun t _ => (hφ t).2 _)
          (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num))
      hM₂ (cesaro_vanish_of_cond_prod hPub lam R D hD X μ T hT Dt hRWM π hπ hπ_eq hprod ψ hψ hψ1 φ hφ t₀ ht₀)
  have hOrthoR : ∀ (f₁ : Z → ℂ) (M₁ : ℝ) (ψ : Z → ℂ) (φ : ∀ t : ι, X t → ℂ),
      Measurable f₁ → (∀ z, ‖f₁ z‖ ≤ M₁) →
      Measurable[D.ms] ψ → (∀ z, ‖ψ z‖ ≤ 1) →
      (∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1) →
      (∃ t₀ : ι, (μ t₀)[φ t₀ | (Dt t₀).ms] =ᵐ[μ t₀] 0) →
      ∫ p, H' p * (f₁ p.1 * (ψ p.2 * ∏ t, φ t (π t p.2))) ∂σ = 0 := by
    intro f₁ M₁ ψ φ hf₁ hM₁ hψ hψ1 hφ ⟨t₀, ht₀⟩
    have hI_swap : ∫ p, H' p * (f₁ p.1 * (ψ p.2 * ∏ t, φ t (π t p.2))) ∂σ =
        ∫ p, (H' ∘ Prod.swap) p * ((ψ p.1 * ∏ t, φ t (π t p.1)) * f₁ p.2) ∂σ := by
      have hae_m : AEStronglyMeasurable (fun p : Z × Z => H' p * (f₁ p.1 * (ψ p.2 * ∏ t, φ t (π t p.2)))) σ :=
        hH'2.aestronglyMeasurable.mul
          ((hf₁.comp measurable_fst).mul (((hψ.mono D.le le_rfl).mul
            (Finset.measurable_fun_prod _ fun t _ => (hφ t).1.comp (hπ t).measurable)).comp measurable_snd)).aestronglyMeasurable
      rw [← mp_integral_comp hswap (fun p => H' p * (f₁ p.1 * (ψ p.2 * ∏ t, φ t (π t p.2)))) hae_m]
      exact integral_congr_ae (ae_of_all _ fun ⟨a, b⟩ => by simp [mul_comm])
    rw [hI_swap]
    have hKinv_swap : (fun p : Z × Z => (H' ∘ Prod.swap) (R p.1, R p.2)) =ᵐ[σ] (H' ∘ Prod.swap) := by
      filter_upwards [hswap.quasiMeasurePreserving.ae_eq_comp hH'inv] with p hp
      exact hp
    exact relIndepSquare_ortho_of_cesaro lam R hR D hD (H' ∘ Prod.swap)
      (hH'2.comp_measurePreserving hswap) hKinv_swap
      (fun z => ψ z * ∏ t, φ t (π t z)) f₁ 1 M₁
      ((hψ.mono D.le le_rfl).mul (Finset.measurable_fun_prod _ fun t _ => (hφ t).1.comp (hπ t).measurable))
      hf₁ (fun z => by
        rw [norm_mul, norm_prod]
        exact (mul_le_mul (hψ1 z) (prod_norm_le_one _ _ fun t _ => (hφ t).2 _)
          (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num))
      hM₁ (cesaro_vanish_of_cond_prod hPub lam R D hD X μ T hT Dt hRWM π hπ hπ_eq hprod ψ hψ hψ1 φ hφ t₀ ht₀)
  -- Generating π-system for F
  let 𝒮 : Set (Set Z) := { u | ∃ (A : Set Z) (B : ∀ t : ι, Set (X t)),
    MeasurableSet[D.ms] A ∧ (∀ t, MeasurableSet (B t)) ∧ u = A ∩ ⋂ t : ι, π t ⁻¹' B t }
  have h𝒮_pi : IsPiSystem 𝒮 := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, fun t => B₁ t ∩ B₂ t, hA₁.inter hA₂, fun t => (hB₁ t).inter (hB₂ t), ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩; exact ⟨⟨ha1, ha2⟩, fun t => ⟨hb1 t, hb2 t⟩⟩
    · rintro ⟨⟨ha1, ha2⟩, hb⟩; exact ⟨⟨ha1, fun t => (hb t).1⟩, ⟨ha2, fun t => (hb t).2⟩⟩
  have h𝒮_gen : F.ms = MeasurableSpace.generateFrom 𝒮 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le ?_ (iSup_le fun t => ?_)
      · intro A hA
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, fun _ => Set.univ, hA, fun _ => MeasurableSet.univ, by simp⟩
      · rintro _ ⟨B₀, hB₀, rfl⟩
        classical
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, fun s => if h : s = t then h ▸ B₀ else Set.univ, MeasurableSet.univ,
            fun s => by
              by_cases h : s = t
              · subst h; simp only [↓reduceDIte]; exact hB₀
              · simp [h], ?_⟩
        ext z; simp only [Set.univ_inter, Set.mem_preimage, Set.mem_iInter]
        constructor
        · intro hz s
          by_cases h : s = t
          · subst h; simp only [↓reduceDIte]; exact hz
          · simp [h]
        · intro h; simpa using h t
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      refine (le_sup_left (a := D.ms) A hA).inter (MeasurableSet.iInter fun t => ?_)
      exact (le_sup_right (a := D.ms)) _
        (le_iSup (fun s => (SubSigma.comap (π s) (hπ s).measurable (SubSigma.top (X s))).ms) t
          _ ⟨B t, hB t, rfl⟩)
  -- Decompose indicator of u ∈ 𝒮 into D-part + finite sum of centered products
  have hDecomp : ∀ u ∈ 𝒮, ∃ (g : Z → ℂ), Measurable[D.ms] g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ∃ (k : ℕ) (ψ : Fin k → Z → ℂ) (φ : Fin k → ∀ t : ι, X t → ℂ) (c : Fin k → ℂ),
        (∀ r, Measurable[D.ms] (ψ r) ∧ ∀ z, ‖ψ r z‖ ≤ 1) ∧
        (∀ r t, Measurable (φ r t) ∧ ∀ x, ‖φ r t x‖ ≤ 1) ∧
        (∀ r, ∃ t₀ : ι, (μ t₀)[φ r t₀ | (Dt t₀).ms] =ᵐ[μ t₀] 0) ∧
        ∀ z, u.indicator (fun _ => (1 : ℂ)) z =
          g z + ∑ r : Fin k, c r * (ψ r z * ∏ t : ι, φ r t (π t z)) := by
    rintro _ ⟨A, B, hA, hB, rfl⟩
    let φ0 : ∀ t : ι, X t → ℂ := fun t x =>
      ((max 0 (min 1 (((μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms]) x)) : ℝ) : ℂ)
    let φ1 : ∀ t : ι, X t → ℂ := fun t x =>
      (1 / 2 : ℂ) * ((B t).indicator (fun _ => (1 : ℂ)) x - φ0 t x)
    have hφ0_m : ∀ t, Measurable[(Dt t).ms] (φ0 t) := fun t =>
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable))
    have hφ0_1 : ∀ t x, ‖φ0 t x‖ ≤ 1 := fun t x => by
      dsimp only [φ0]; rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    have hφ0_eq : ∀ t, φ0 t =ᵐ[μ t] (μ t)[(B t).indicator (fun _ => (1 : ℂ)) | (Dt t).ms] := fun t => by
      have hreal : (fun x => max 0 (min 1 (((μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms]) x))) =ᵐ[μ t]
          (μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms] := by
        have h0 : (0 : X t → ℝ) ≤ᵐ[μ t] (μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms] :=
          condExp_nonneg (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
        have h1 : (μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms] ≤ᵐ[μ t] fun _ => (1 : ℝ) := by
          conv_rhs => rw [← condExp_const (μ := μ t) (Dt t).le (1 : ℝ)]
          exact condExp_mono ((integrable_const (1 : ℝ)).indicator (hB t)) (integrable_const 1)
            (ae_of_all _ fun x => by by_cases hx : x ∈ B t <;> simp [hx])
        filter_upwards [h0, h1] with x hx0 hx1
        have hx0' : (0 : ℝ) ≤ (μ t)[(B t).indicator (fun _ => (1 : ℝ)) | (Dt t).ms] x := hx0
        rw [min_eq_right hx1, max_eq_right hx0']
      have hof := condExp_ofReal_eq (μ t) (Dt t) ((B t).indicator (fun _ => (1 : ℝ)))
        ((integrable_const (1 : ℝ)).indicator (hB t))
      have hind : (fun x => (((B t).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) =
          (B t).indicator (fun _ => (1 : ℂ)) := by
        funext x; by_cases hx : x ∈ B t <;> simp [hx]
      rw [hind] at hof
      filter_upwards [hreal, hof] with x hrx hox
      dsimp only [φ0]; rw [hrx, ← hox]
    have hφ1_m : ∀ t, Measurable (φ1 t) := fun t =>
      measurable_const.mul ((measurable_const.indicator (hB t)).sub ((hφ0_m t).mono (Dt t).le le_rfl))
    have hφ1_1 : ∀ t x, ‖φ1 t x‖ ≤ 1 := fun t x => by
      dsimp only [φ1]; rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hsub : ‖(B t).indicator (fun _ => (1 : ℂ)) x - φ0 t x‖ ≤ 2 := by
        have hb1 : ‖(B t).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by by_cases hx : x ∈ B t <;> simp [hx]
        exact (norm_sub_le _ _).trans (by linarith [hφ0_1 t x])
      linarith
    have hφ1_cent : ∀ t, (μ t)[φ1 t | (Dt t).ms] =ᵐ[μ t] 0 := fun t => by
      have hi1 : Integrable ((B t).indicator (fun _ => (1 : ℂ))) (μ t) :=
        (integrable_const (1 : ℂ)).indicator (hB t)
      have hi0 : Integrable (φ0 t) (μ t) :=
        integrable_of_bound_complex (μ t) (φ0 t) ((hφ0_m t).mono (Dt t).le le_rfl) 1 (hφ0_1 t)
      have hsm : (μ t)[φ1 t | (Dt t).ms] =ᵐ[μ t]
          fun x => (1 / 2 : ℂ) * ((μ t)[(B t).indicator (fun _ => (1 : ℂ)) | (Dt t).ms] x -
            (μ t)[φ0 t | (Dt t).ms] x) := by
        have h1 : (μ t)[(1 / 2 : ℂ) • ((B t).indicator (fun _ => (1 : ℂ)) - φ0 t) | (Dt t).ms] =ᵐ[μ t]
            (1 / 2 : ℂ) • (μ t)[(B t).indicator (fun _ => (1 : ℂ)) - φ0 t | (Dt t).ms] :=
          condExp_smul (1 / 2 : ℂ) _ _
        have h2 := condExp_sub hi1 hi0 (Dt t).ms
        have heq_f : φ1 t = (1 / 2 : ℂ) • ((B t).indicator (fun _ => (1 : ℂ)) - φ0 t) := by
          funext x; simp [φ1]
        rw [heq_f]
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1]; simp [hx2]
      have h3 : (μ t)[φ0 t | (Dt t).ms] = φ0 t :=
        condExp_of_stronglyMeasurable (Dt t).le (hφ0_m t).stronglyMeasurable hi0
      filter_upwards [hsm, hφ0_eq t] with x hxs hxe
      rw [hxs, h3, hxe, sub_self, mul_zero]; rfl
    let NonemptySub := { S : Finset ι // S.Nonempty }
    let eSub : NonemptySub ≃ Fin (Fintype.card NonemptySub) := Fintype.equivFin NonemptySub
    let g : Z → ℂ := fun z => A.indicator (fun _ => (1 : ℂ)) z * ∏ t : ι, φ0 t (π t z)
    refine ⟨g, (measurable_const.indicator hA).mul (Finset.measurable_fun_prod _ fun t _ =>
      ((hφ0_m t).comp (comap_measurable (π t))).mono (hDt_le t) le_rfl),
      fun z => by
        dsimp only [g]; rw [norm_mul, norm_prod]
        have ha : ‖A.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by by_cases hz : z ∈ A <;> simp [hz]
        exact (mul_le_mul ha (prod_norm_le_one _ _ fun t _ => hφ0_1 t _)
          (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num),
      Fintype.card NonemptySub,
      fun r z => A.indicator (fun _ => (1 : ℂ)) z *
        ∏ t ∈ Finset.univ \ (eSub.symm r).1, φ0 t (π t z),
      fun r t x => if t ∈ (eSub.symm r).1 then φ1 t x else 1,
      fun r => (2 : ℂ) ^ (eSub.symm r).1.card,
      fun r => ⟨(measurable_const.indicator hA).mul (Finset.measurable_fun_prod _ fun t _ =>
          ((hφ0_m t).comp (comap_measurable (π t))).mono (hDt_le t) le_rfl),
        fun z => by
          rw [norm_mul, norm_prod]
          have ha : ‖A.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by by_cases hz : z ∈ A <;> simp [hz]
          exact (mul_le_mul ha (prod_norm_le_one _ _ fun t _ => hφ0_1 t _)
            (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num)⟩,
      fun r t => by
        by_cases ht : t ∈ (eSub.symm r).1
        · simp only [ht, ↓reduceIte]; exact ⟨hφ1_m t, hφ1_1 t⟩
        · simp only [ht, ↓reduceIte]; exact ⟨measurable_const, fun _ => by simp⟩,
      fun r => by
        obtain ⟨t₀, ht₀⟩ := (eSub.symm r).2
        exact ⟨t₀, by simpa [ht₀] using hφ1_cent t₀⟩,
      fun z => ?_⟩
    have hind_eq : (A ∩ ⋂ t : ι, π t ⁻¹' B t).indicator (fun _ => (1 : ℂ)) z =
        A.indicator (fun _ => (1 : ℂ)) z * ∏ t : ι, (B t).indicator (fun _ => (1 : ℂ)) (π t z) := by
      by_cases h1 : z ∈ A
      · by_cases h2 : ∀ t : ι, π t z ∈ B t
        · simp [h1, h2]
        · push Not at h2; obtain ⟨t, ht⟩ := h2
          have hnot : z ∉ A ∩ ⋂ s : ι, π s ⁻¹' B s := fun h => ht (Set.mem_iInter.mp h.2 t)
          rw [Set.indicator_of_notMem hnot, Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), mul_zero]
      · have hnot : z ∉ A ∩ ⋂ s : ι, π s ⁻¹' B s := fun h => h1 h.1
        simp [h1, hnot]
    have hsplit : ∀ t : ι, (B t).indicator (fun _ => (1 : ℂ)) (π t z) =
        φ0 t (π t z) + (2 : ℂ) * φ1 t (π t z) := fun t => by dsimp only [φ1]; ring
    have hsplit_sum : ∑ S ∈ (Finset.univ : Finset ι).powerset,
        A.indicator (fun _ => (1 : ℂ)) z *
          ((∏ t ∈ Finset.univ \ S, φ0 t (π t z)) * (∏ t ∈ S, (2 : ℂ) * φ1 t (π t z))) =
        g z + ∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
          A.indicator (fun _ => (1 : ℂ)) z *
            ((∏ t ∈ Finset.univ \ S, φ0 t (π t z)) * (∏ t ∈ S, (2 : ℂ) * φ1 t (π t z))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
      simp [g]
    have hprod_add : ∏ t : ι, (φ0 t (π t z) + (2 : ℂ) * φ1 t (π t z)) =
        ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (∏ t ∈ Finset.univ \ S, φ0 t (π t z)) * (∏ t ∈ S, (2 : ℂ) * φ1 t (π t z)) := by
      rw [Finset.prod_add]
      refine Finset.sum_bij (fun S _ => Finset.univ \ S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun S₁ _ S₂ _ h => by simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using congrArg (Finset.univ \ ·) h)
        (fun S _ => ⟨Finset.univ \ S, Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩)
        (fun S _ => by simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)])
    have hstep1 : A.indicator (fun _ => (1 : ℂ)) z *
        ∏ t : ι, (φ0 t (π t z) + (2 : ℂ) * φ1 t (π t z)) =
        g z + ∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
          A.indicator (fun _ => (1 : ℂ)) z *
            ((∏ t ∈ Finset.univ \ S, φ0 t (π t z)) * (∏ t ∈ S, (2 : ℂ) * φ1 t (π t z))) := by
      rw [hprod_add, Finset.mul_sum, hsplit_sum]
    have hsplit' : A.indicator (fun _ => (1 : ℂ)) z * ∏ t : ι, (B t).indicator (fun _ => (1 : ℂ)) (π t z) =
        A.indicator (fun _ => (1 : ℂ)) z * ∏ t : ι, (φ0 t (π t z) + (2 : ℂ) * φ1 t (π t z)) := by
      congr 1; exact Finset.prod_congr rfl fun t _ => hsplit t
    rw [hind_eq, hsplit', hstep1]
    congr 1
    refine Finset.sum_bij (fun S hS => eSub ⟨S, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ hS₁ S₂ hS₂ h => by
        have := eSub.injective h; exact congrArg Subtype.val this)
      (fun r _ => ⟨(eSub.symm r).1, Finset.mem_erase.mpr
        ⟨Finset.nonempty_iff_ne_empty.mp (eSub.symm r).2, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
        by simp⟩)
      (fun S hS => ?_)
    simp only [Equiv.symm_apply_apply]
    have h2prod : (∏ t ∈ S, (2 : ℂ) * φ1 t (π t z)) =
        (2 : ℂ) ^ S.card * ∏ t : ι, (if t ∈ S then φ1 t (π t z) else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h2prod]; ring
  -- Now show ∫ H' * (1_{u₁}(p.1) * 1_{u₂}(p.2)) dσ = 0 for all u₁, u₂ ∈ 𝒮!
  have hOrtho_rect : ∀ u₁ ∈ 𝒮, ∀ u₂ ∈ 𝒮,
      ∫ p, H' p * (u₁.indicator (fun _ => (1 : ℂ)) p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2) ∂σ = 0 := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨g₁, hg₁m, hg₁1, k₁, ψ₁, φ₁, c₁, hψ₁, hφ₁, hcent₁, hu₁_eq⟩ := hDecomp u₁ hu₁
    obtain ⟨g₂, hg₂m, hg₂1, k₂, ψ₂, φ₂, c₂, hψ₂, hφ₂, hcent₂, hu₂_eq⟩ := hDecomp u₂ hu₂
    have hu₂m : Measurable (u₂.indicator (fun _ => (1 : ℂ))) :=
      measurable_const.indicator (F.le u₂ (h𝒮_gen ▸ MeasurableSpace.measurableSet_generateFrom hu₂))
    have hu₂1 : ∀ z, ‖u₂.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := fun z => by by_cases hz : z ∈ u₂ <;> simp [hz]
    have hsplit1 : (fun p : Z × Z => H' p * (u₁.indicator (fun _ => (1 : ℂ)) p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2)) =
        fun p => H' p * (g₁ p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2) +
          ∑ r : Fin k₁, c₁ r * (H' p * ((ψ₁ r p.1 * ∏ t, φ₁ r t (π t p.1)) * u₂.indicator (fun _ => (1 : ℂ)) p.2)) := by
      funext p; rw [hu₁_eq p.1, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    have hi_g1 : Integrable (fun p : Z × Z => H' p * (g₁ p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2)) σ :=
      integrable_mul_top (hH'2.integrable one_le_two)
        (memLp_top_of_bound (((hg₁m.mono D.le le_rfl).comp measurable_fst).mul (hu₂m.comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun p => by
            change ‖g₁ p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2‖ ≤ 1
            rw [norm_mul]; exact (mul_le_mul (hg₁1 p.1) (hu₂1 p.2) (norm_nonneg _) zero_le_one).trans (by norm_num)))
    have hi_r1 : ∀ r : Fin k₁, Integrable (fun p : Z × Z =>
        c₁ r * (H' p * ((ψ₁ r p.1 * ∏ t, φ₁ r t (π t p.1)) * u₂.indicator (fun _ => (1 : ℂ)) p.2))) σ := fun r =>
      (integrable_mul_top (hH'2.integrable one_le_two)
        (memLp_top_of_bound
          ((((((hψ₁ r).1.mono D.le le_rfl).mul (Finset.measurable_fun_prod _ fun t _ =>
            (hφ₁ r t).1.comp (hπ t).measurable)).comp measurable_fst).mul (hu₂m.comp measurable_snd))).aestronglyMeasurable
          1 (ae_of_all _ fun p => by
            change ‖(ψ₁ r p.1 * ∏ t, φ₁ r t (π t p.1)) * u₂.indicator (fun _ => (1 : ℂ)) p.2‖ ≤ 1
            rw [norm_mul, norm_mul, norm_prod]
            have h1 : ‖ψ₁ r p.1‖ * ∏ t, ‖φ₁ r t (π t p.1)‖ ≤ 1 :=
              (mul_le_mul ((hψ₁ r).2 p.1) (prod_norm_le_one _ _ fun t _ => (hφ₁ r t).2 _)
                (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (mul_le_mul h1 (hu₂1 p.2) (norm_nonneg _) zero_le_one).trans (by norm_num)))).const_mul (c₁ r)
    rw [hsplit1, integral_add hi_g1 (integrable_finsetSum _ fun r _ => hi_r1 r),
      integral_finsetSum _ fun r _ => hi_r1 r]
    have hsum1 : ∑ r : Fin k₁, ∫ p, c₁ r * (H' p * ((ψ₁ r p.1 * ∏ t, φ₁ r t (π t p.1)) *
        u₂.indicator (fun _ => (1 : ℂ)) p.2)) ∂σ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [integral_const_mul, hOrthoL (ψ₁ r) (φ₁ r) (u₂.indicator (fun _ => (1 : ℂ))) 1
        (hψ₁ r).1 (hψ₁ r).2 (hφ₁ r) (hcent₁ r) hu₂m hu₂1, mul_zero]
    rw [hsum1, add_zero]
    -- Now expand u₂
    have hsplit2 : (fun p : Z × Z => H' p * (g₁ p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2)) =
        fun p => H' p * (g₁ p.1 * g₂ p.2) +
          ∑ r : Fin k₂, c₂ r * (H' p * (g₁ p.1 * (ψ₂ r p.2 * ∏ t, φ₂ r t (π t p.2)))) := by
      funext p; rw [hu₂_eq p.2, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    have hi_g12 : Integrable (fun p : Z × Z => H' p * (g₁ p.1 * g₂ p.2)) σ :=
      integrable_mul_top (hH'2.integrable one_le_two)
        (memLp_top_of_bound (((hg₁m.mono D.le le_rfl).comp measurable_fst).mul
          ((hg₂m.mono D.le le_rfl).comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            change ‖g₁ p.1 * g₂ p.2‖ ≤ 1
            rw [norm_mul]; exact (mul_le_mul (hg₁1 p.1) (hg₂1 p.2) (norm_nonneg _) zero_le_one).trans (by norm_num)))
    have hi_r2 : ∀ r : Fin k₂, Integrable (fun p : Z × Z =>
        c₂ r * (H' p * (g₁ p.1 * (ψ₂ r p.2 * ∏ t, φ₂ r t (π t p.2))))) σ := fun r =>
      (integrable_mul_top (hH'2.integrable one_le_two)
        (memLp_top_of_bound
          (((hg₁m.mono D.le le_rfl).comp measurable_fst).mul
            ((((hψ₂ r).1.mono D.le le_rfl).mul (Finset.measurable_fun_prod _ fun t _ =>
              (hφ₂ r t).1.comp (hπ t).measurable)).comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun p => by
            change ‖g₁ p.1 * (ψ₂ r p.2 * ∏ t, φ₂ r t (π t p.2))‖ ≤ 1
            rw [norm_mul, norm_mul, norm_prod]
            have h2 : ‖ψ₂ r p.2‖ * ∏ t, ‖φ₂ r t (π t p.2)‖ ≤ 1 :=
              (mul_le_mul ((hψ₂ r).2 p.2) (prod_norm_le_one _ _ fun t _ => (hφ₂ r t).2 _)
                (Finset.prod_nonneg fun t _ => norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (mul_le_mul (hg₁1 p.1) h2 (by positivity) zero_le_one).trans (by norm_num)))).const_mul (c₂ r)
    rw [hsplit2, integral_add hi_g12 (integrable_finsetSum _ fun r _ => hi_r2 r),
      integral_finsetSum _ fun r _ => hi_r2 r]
    have hsum2 : ∑ r : Fin k₂, ∫ p, c₂ r * (H' p * (g₁ p.1 * (ψ₂ r p.2 * ∏ t, φ₂ r t (π t p.2)))) ∂σ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [integral_const_mul, hOrthoR g₁ 1 (ψ₂ r) (φ₂ r) (hg₁m.mono D.le le_rfl) hg₁1
        (hψ₂ r).1 (hψ₂ r).2 (hφ₂ r) (hcent₂ r), mul_zero]
    rw [hsum2, add_zero]
    -- Finally g₂ p.2 = g₂ p.1 σ-a.e., so g₁ * g₂ is Dfst-measurable!
    have hfst := relIndepSquare_ae_eq_fst_snd lam D g₂ hg₂m 1 hg₂1
    have hcongr : (fun p : Z × Z => H' p * (g₁ p.1 * g₂ p.2)) =ᵐ[σ]
        fun p : Z × Z => H' p * (g₁ p.1 * g₂ p.1) := by
      filter_upwards [hfst] with p hp; rw [hp]
    rw [integral_congr_ae hcongr]
    exact hH'_ortho_Dfst (fun z => g₁ z * g₂ z) (hg₁m.mul hg₂m)
      ⟨1, fun z => by rw [norm_mul]; exact (mul_le_mul (hg₁1 z) (hg₂1 z) (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  -- Extend orthogonality from 𝒮 × 𝒮 to all of F.ms.prod F.ms via π-λ
  have hOrtho_prod : ∀ U : Set (Z × Z), MeasurableSet[F.ms.prod F.ms] U → ∫ p in U, H' p ∂σ = 0 := by
    let ℛ : Set (Set (Z × Z)) := Set.image2 (· ×ˢ ·) 𝒮 𝒮
    have hℛ_pi : IsPiSystem ℛ := by
      rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ hne
      have ha_ne : (a₁ ∩ a₂).Nonempty := by
        obtain ⟨⟨x, y⟩, h1, h2⟩ := hne; exact ⟨x, h1.1, h2.1⟩
      have hb_ne : (b₁ ∩ b₂).Nonempty := by
        obtain ⟨⟨x, y⟩, h1, h2⟩ := hne; exact ⟨y, h1.2, h2.2⟩
      exact ⟨a₁ ∩ a₂, h𝒮_pi a₁ ha₁ a₂ ha₂ ha_ne, b₁ ∩ b₂, h𝒮_pi b₁ hb₁ b₂ hb₂ hb_ne,
        Set.prod_inter_prod.symm⟩
    have hℛ_gen : F.ms.prod F.ms = MeasurableSpace.generateFrom ℛ := by
      rw [h𝒮_gen]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · rw [MeasurableSpace.comap_generateFrom]
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨s, hs, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨s, hs, Set.univ, ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
              fun _ => MeasurableSet.univ, by simp⟩, by ext ⟨x, y⟩; simp⟩
        · rw [MeasurableSpace.comap_generateFrom]
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨t, ht, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
              fun _ => MeasurableSet.univ, by simp⟩, t, ht, by ext ⟨x, y⟩; simp⟩
      · rintro _ ⟨s, hs, t, ht, rfl⟩
        exact (MeasurableSpace.measurableSet_generateFrom hs).prod
          (MeasurableSpace.measurableSet_generateFrom ht)
    intro U hU
    refine MeasurableSpace.induction_on_inter (C := fun U _ => ∫ p in U, H' p ∂σ = 0)
      hℛ_gen hℛ_pi (by simp) ?_ ?_ ?_ U hU
    · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hu₁F : MeasurableSet u₁ := F.le u₁ (h𝒮_gen ▸ MeasurableSpace.measurableSet_generateFrom hu₁)
      have hu₂F : MeasurableSet u₂ := F.le u₂ (h𝒮_gen ▸ MeasurableSpace.measurableSet_generateFrom hu₂)
      rw [← integral_indicator (hu₁F.prod hu₂F)]
      have heq : (u₁ ×ˢ u₂).indicator H' =
          fun p => H' p * (u₁.indicator (fun _ => (1 : ℂ)) p.1 * u₂.indicator (fun _ => (1 : ℂ)) p.2) := by
        ext ⟨a, b⟩; by_cases h1 : a ∈ u₁ <;> by_cases h2 : b ∈ u₂ <;> simp [h1, h2]
      rw [heq]; exact hOrtho_rect u₁ hu₁ u₂ hu₂
    · intro U hU hU0
      have hUm : MeasurableSet U := (prod_ms_mono F.le F.le) U hU
      have htot : ∫ p, H' p ∂σ = 0 := by
        simpa using hH'_ortho_Dfst (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      have hadd := integral_add_compl hUm (hH'2.integrable one_le_two)
      rw [hU0, zero_add, htot] at hadd; exact hadd
    · intro fn hdisj hfn ihfn
      rw [integral_iUnion (fun n => (prod_ms_mono F.le F.le) _ (hfn n)) hdisj
        (hH'2.integrable one_le_two).integrableOn]
      simp [ihfn]
  -- Hence σ[H' | F × F] = 0 a.e., and H' is F × F measurable, so H' = 0 a.e.!
  have hH'_zero : H' =ᵐ[σ] 0 := by
    have hFle : F.ms.prod F.ms ≤ mZ.prod mZ := prod_ms_mono F.le F.le
    have hce0 : (0 : Z × Z → ℂ) =ᵐ[σ] σ[H' | F.ms.prod F.ms] :=
      ae_eq_condExp_of_forall_setIntegral_eq hFle (hH'2.integrable one_le_two)
        (fun _ _ _ => integrableOn_zero) (fun s hs _ => by simp [hOrtho_prod s hs])
        aestronglyMeasurable_const
    have hce_mk : σ[hH'F.mk H' | F.ms.prod F.ms] =ᵐ[σ] hH'F.mk H' :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hFle hH'F.stronglyMeasurable_mk
        ((hH'2.integrable one_le_two).congr hH'F.ae_eq_mk))
    have hceH' : σ[H' | F.ms.prod F.ms] =ᵐ[σ] H' :=
      (condExp_congr_ae hH'F.ae_eq_mk).trans (hce_mk.trans hH'F.ae_eq_mk.symm)
    exact (hceH'.symm.trans hce0.symm)
  -- Finally extract g : Z → ℂ from σ[H | Dfst.ms]
  obtain ⟨g, hgD, hgeq⟩ := exists_eq_comp_fst_of_measurable_comap
    (stronglyMeasurable_condExp (μ := σ) (m := Dfst.ms) (f := H)).measurable
  refine ⟨g, hgD, ?_⟩
  filter_upwards [hH'_zero] with p hp
  have hsub : H p - σ[H | Dfst.ms] p = 0 := hp
  rw [sub_eq_zero.mp hsub, hgeq p]

private theorem relIndepSquare_measurePreserving_fst {Z : Type*} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam] (D : SubSigma Z) :
    MeasurePreserving Prod.fst (relIndepSquare lam D.ms D.le) lam := by
  let σ := relIndepSquare lam D.ms D.le
  haveI : IsProbabilityMeasure σ := relIndepSquare_isProbabilityMeasure lam D.ms D.le
  refine ⟨measurable_fst, ?_⟩
  haveI : IsProbabilityMeasure (σ.map Prod.fst) := isProb_map measurable_fst
  refine Measure.ext fun s hs => ?_
  have heq : ((σ.map Prod.fst) s).toReal = (lam s).toReal := by
    rw [Measure.map_apply measurable_fst hs]
    have h1 : (σ (Prod.fst ⁻¹' s)).toReal = (∫ p, s.indicator (fun _ => (1 : ℂ)) p.1 * (1 : ℂ) ∂σ).re := by
      have : (fun p : Z × Z => s.indicator (fun _ => (1 : ℂ)) p.1 * (1 : ℂ)) =
          (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ℂ)) := by
        ext ⟨a, b⟩; by_cases ha : a ∈ s <;> simp [ha]
      rw [this, integral_indicator (measurable_fst hs), setIntegral_const, Complex.real_smul,
        mul_one, Complex.ofReal_re]; rfl
    rw [h1, relIndepSquare_integral_mul lam D (s.indicator (fun _ => (1 : ℂ))) (fun _ => 1)
      (measurable_const.indicator hs) measurable_const 1
      (fun z => by by_cases hz : z ∈ s <;> simp [hz]) (fun _ => by simp),
      condExp_const (μ := lam) D.le (1 : ℂ)]
    simp only [mul_one, integral_condExp D.le, integral_indicator hs, setIntegral_const,
      Complex.real_smul, Complex.ofReal_re]; rfl
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

private theorem exists_measurable_ae_eq_condExp_invariants {Z : Type} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (F : SubSigma Z) (hF : IsInvFactor R F)
    (h : Z → ℝ) (hh_F : Measurable[F.ms] h) (hh_int : Integrable h lam) :
    ∃ glim : Z → ℝ, Measurable[F.ms] glim ∧
      glim =ᵐ[lam] lam[h | MeasurableSpace.invariants (R : Z → Z)] := by
  have hbk := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp hR R.measurable hh_int
  rw [invariantSigma_eq] at hbk
  have hbn : ∀ N : ℕ, Measurable[F.ms] (birkhoffAverage ℝ R h N) := fun N => by
    have heq : birkhoffAverage ℝ R h N = fun z => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, h (intIter R n z) := by
      funext z
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsum_eq : ∑ n ∈ Finset.range N, h (R^[n] z) = ∑ n ∈ Finset.range N, h (intIter R n z) := by
        refine Finset.sum_congr rfl fun n _ => congrArg h ?_
        have h1 : (intIter R 1)^[n] z = R^[n] z := by
          have : intIter R 1 = R := funext (intIter_one R)
          rw [this]
        rw [← h1, intIter_iterate, one_mul]
      rw [hsum_eq]
    rw [heq]
    exact (Finset.measurable_fun_sum (Finset.range N) fun n _ =>
      hh_F.comp (measurable_of_isInvFactor (isInvFactor_intIterEquiv hF n))).const_mul _
  let glim : Z → ℝ := fun z =>
    (Filter.limsup (fun N => ((birkhoffAverage ℝ R h N z : ℝ) : EReal)) atTop).toReal
  refine ⟨glim, measurable_ereal_toReal.comp
    (Measurable.limsup fun N => measurable_coe_real_ereal.comp (hbn N)), ?_⟩
  filter_upwards [hbk] with z hz
  have h1 : Tendsto (fun N => ((birkhoffAverage ℝ R h N z : ℝ) : EReal)) atTop
      (𝓝 ((lam[h | MeasurableSpace.invariants (R : Z → Z)] z : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hz
  change (Filter.limsup (fun N => ((birkhoffAverage ℝ R h N z : ℝ) : EReal)) atTop).toReal = _
  rw [h1.limsup_eq, EReal.toReal_coe]

private theorem condExp_invariants_comp_ae {Z : Type} [mZ : MeasurableSpace Z]
    (lam : Measure Z) [IsProbabilityMeasure lam]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (h : Z → ℝ) (hh_int : Integrable h lam) :
    (fun z => lam[h | MeasurableSpace.invariants (R : Z → Z)] (R z)) =ᵐ[lam]
      lam[h | MeasurableSpace.invariants (R : Z → Z)] := by
  let invR : SubSigma Z := ⟨MeasurableSpace.invariants (R : Z → Z), invariants_le_ambient (R : Z → Z)⟩
  have hinv_R : IsInvFactor R invR := by
    unfold IsInvFactor; ext s
    constructor
    · rintro ⟨t, ⟨htm, hteq⟩, rfl⟩
      exact ⟨R.measurable htm, by change R ⁻¹' (R ⁻¹' t) = R ⁻¹' t; rw [hteq, hteq]⟩
    · intro ⟨hsm, hseq⟩
      exact ⟨s, ⟨hsm, hseq⟩, hseq⟩
  have hc := condExp_comp_equiv_inv hR hinv_R h hh_int
  have hcomp_eq : lam[fun z => h (R z) | invR.ms] =ᵐ[lam] lam[h | invR.ms] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq invR.le (hR.integrable_comp_of_integrable hh_int)
      (fun s _ _ => (integrable_condExp (m := invR.ms) (μ := lam) (f := h)).integrableOn)
      (fun s hs _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
    rw [setIntegral_condExp invR.le hh_int hs]
    have h1 : R ⁻¹' s = s := hs.2
    conv_rhs => rw [← h1]
    exact (hR.setIntegral_preimage_emb R.measurableEmbedding h s).symm
  exact hc.symm.trans hcomp_eq

private theorem condExp_invariants_zero_of_rwm {Z : Type} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (F D : SubSigma Z) (hF : IsInvFactor R F)
    (hRWM : ∀ H : Z × Z → ℂ, MemLp H 2 (relIndepSquare lam D.ms D.le) →
      AEStronglyMeasurable[F.ms.prod F.ms] H (relIndepSquare lam D.ms D.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] H →
      ∃ g : Z → ℂ, Measurable[D.ms] g ∧ H =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.1))
    (h : Z → ℝ) (hh_F : Measurable[F.ms] h) (hh2 : MemLp h 2 lam) (hh_ceD : lam[h | D.ms] =ᵐ[lam] 0) :
    lam[h | MeasurableSpace.invariants (R : Z → Z)] =ᵐ[lam] 0 := by
  let invR : SubSigma Z := ⟨MeasurableSpace.invariants (R : Z → Z), invariants_le_ambient (R : Z → Z)⟩
  let g : Z → ℝ := lam[h | invR.ms]
  have hh_int : Integrable h lam := hh2.integrable one_le_two
  obtain ⟨glim, hglim_m, hglim_ae⟩ :=
    exists_measurable_ae_eq_condExp_invariants lam R hR F hF h hh_F hh_int
  have hg_inv : (fun z => g (R z)) =ᵐ[lam] g := condExp_invariants_comp_ae lam R hR h hh_int
  have hg2 : MemLp g 2 lam := hh2.condExp one_le_two
  have hg_sm : StronglyMeasurable[invR.ms] g := stronglyMeasurable_condExp
  have hfst_mp : MeasurePreserving Prod.fst (relIndepSquare lam D.ms D.le) lam :=
    relIndepSquare_measurePreserving_fst lam D
  have hH2 : MemLp (fun p : Z × Z => ((g p.1 : ℝ) : ℂ)) 2 (relIndepSquare lam D.ms D.le) := by
    have h1 : MemLp (fun p : Z × Z => g p.1) 2 (relIndepSquare lam D.ms D.le) :=
      hg2.comp_measurePreserving hfst_mp
    exact h1.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable h1.aestronglyMeasurable)
      (ae_of_all _ fun p => by simp [Complex.norm_real])
  have hHF : AEStronglyMeasurable[F.ms.prod F.ms]
      (fun p : Z × Z => ((g p.1 : ℝ) : ℂ)) (relIndepSquare lam D.ms D.le) := by
    have hsm : StronglyMeasurable[F.ms.prod F.ms] (fun p : Z × Z => ((glim p.1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp_stronglyMeasurable hglim_m.stronglyMeasurable).comp_measurable
        (measurable_fst : Measurable[F.ms.prod F.ms, F.ms] Prod.fst)
    exact hsm.aestronglyMeasurable.congr
      ((hfst_mp.quasiMeasurePreserving.ae_eq_comp hglim_ae).mono fun p hp =>
        congrArg (fun r : ℝ => (r : ℂ)) hp)
  have hHinv : (fun p : Z × Z => ((g (R p.1) : ℝ) : ℂ)) =ᵐ[relIndepSquare lam D.ms D.le]
      (fun p : Z × Z => ((g p.1 : ℝ) : ℂ)) := by
    filter_upwards [hfst_mp.quasiMeasurePreserving.ae_eq_comp hg_inv] with p hp
    exact congrArg (fun r : ℝ => (r : ℂ)) hp
  obtain ⟨gD, hgDm, hgDeq⟩ := hRWM _ hH2 hHF hHinv
  have hgD_re_m : Measurable[D.ms] (fun z => (gD z).re) := Complex.continuous_re.measurable.comp hgDm
  have hg_eq_gD : g =ᵐ[lam] fun z => (gD z).re := by
    have h1 : ∀ᵐ p ∂(relIndepSquare lam D.ms D.le), g p.1 = (gD p.1).re := by
      filter_upwards [hgDeq] with p hp
      have := congrArg Complex.re hp
      simpa using this
    have hms : MeasurableSet {z | g z ≠ (gD z).re} :=
      (measurableSet_eq_fun (hg_sm.measurable.mono invR.le le_rfl)
        (hgD_re_m.mono D.le le_rfl)).compl
    have hnull : (relIndepSquare lam D.ms D.le) (Prod.fst ⁻¹' {z | g z ≠ (gD z).re}) = 0 :=
      ae_iff.mp h1
    rw [hfst_mp.measure_preimage hms.nullMeasurableSet] at hnull
    exact ae_iff.mpr hnull
  have hg_sq : ∫ z, g z * g z ∂lam = 0 := by
    have hgh : Integrable (g * h) lam := hg2.integrable_mul hh2
    have h1 : ∫ z, g z * g z ∂lam = ∫ z, g z * h z ∂lam := by
      have hce := condExp_mul_of_stronglyMeasurable_left (m := invR.ms) hg_sm hgh hh_int
      have h2 : ∫ z, (g * g) z ∂lam = ∫ z, lam[g * h | invR.ms] z ∂lam :=
        (integral_congr_ae hce).symm
      rw [integral_condExp invR.le] at h2
      exact h2
    have h2 : ∫ z, g z * h z ∂lam = ∫ z, (gD z).re * h z ∂lam :=
      integral_congr_ae (hg_eq_gD.mono fun z hz => by dsimp only; rw [hz])
    have h3 : ∫ z, (gD z).re * h z ∂lam = 0 := by
      let gDr : Z → ℝ := fun z => (gD z).re
      have hgh' : Integrable (gDr * h) lam :=
        hgh.congr (hg_eq_gD.mono fun z hz => by simp [gDr, hz])
      have hceD := condExp_mul_of_stronglyMeasurable_left (m := D.ms)
        hgD_re_m.stronglyMeasurable hgh' hh_int
      have h3a : ∫ z, (gDr * h) z ∂lam = ∫ z, (gDr * lam[h | D.ms]) z ∂lam := by
        rw [← integral_condExp D.le (f := gDr * h)]
        exact integral_congr_ae hceD
      have hz0 : (gDr * lam[h | D.ms]) =ᵐ[lam] 0 :=
        hh_ceD.mono fun z hz => by simp [hz]
      change ∫ z, (gDr * h) z ∂lam = 0
      rw [h3a, integral_congr_ae hz0]; simp
    rw [h1, h2, h3]
  have hnn : (fun z => g z * g z) =ᵐ[lam] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _) (hg2.integrable_mul hg2)).mp hg_sq
  filter_upwards [hnn] with z hz
  exact mul_self_eq_zero.mp hz

/-- On an RWM extension `F → D` under `R`, invariant functions in `F` are `D`-measurable, so
`E_lam(f | I(R)) = E_lam(E_lam(f | D) | I(R))` for bounded `F`-measurable `f`. -/
private theorem condExp_invariants_of_rwm {Z : Type} [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] (lam : Measure Z) [IsProbabilityMeasure lam]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (F D : SubSigma Z) (hF : IsInvFactor R F) (_hD : IsInvFactor R D) (hDF : D.ms ≤ F.ms)
    (hRWM : ∀ H : Z × Z → ℂ, MemLp H 2 (relIndepSquare lam D.ms D.le) →
      AEStronglyMeasurable[F.ms.prod F.ms] H (relIndepSquare lam D.ms D.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] H →
      ∃ g : Z → ℂ, Measurable[D.ms] g ∧ H =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.1))
    (f : Z → ℝ) (hfF : Measurable[F.ms] f) (M : ℝ) (hM : ∀ z, |f z| ≤ M) :
    lam[f | MeasurableSpace.invariants (R : Z → Z)] =ᵐ[lam]
      lam[lam[f | D.ms] | MeasurableSpace.invariants (R : Z → Z)] := by
  have hf_int : Integrable f lam := wdr_integrable_of_abs_le lam f (hfF.mono F.le le_rfl) M hM
  have hf2 : MemLp f 2 lam := wdr_memLp_two_of_top (memLp_top_of_bound (hfF.mono F.le le_rfl).aestronglyMeasurable
    (max M 0) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (hM z).trans (le_max_left _ _)))
  have hh_ceD : lam[f - lam[f | D.ms] | D.ms] =ᵐ[lam] 0 := by
    have h1 := condExp_sub hf_int (integrable_condExp (m := D.ms) (μ := lam) (f := f)) D.ms
    have h2 : lam[lam[f | D.ms] | D.ms] = lam[f | D.ms] :=
      condExp_of_stronglyMeasurable D.le stronglyMeasurable_condExp integrable_condExp
    filter_upwards [h1] with z hz
    rw [hz, Pi.sub_apply, h2, sub_self]; rfl
  have hg_zero := condExp_invariants_zero_of_rwm lam R hR F D hF hRWM
    (f - lam[f | D.ms]) (hfF.sub (stronglyMeasurable_condExp.measurable.mono hDF le_rfl))
    (hf2.sub (hf2.condExp one_le_two)) hh_ceD
  have hsub := condExp_sub hf_int (integrable_condExp (m := D.ms) (μ := lam) (f := f))
    (MeasurableSpace.invariants (R : Z → Z))
  filter_upwards [hsub, hg_zero] with z hsz hgz
  rw [hsz, Pi.sub_apply] at hgz
  exact sub_eq_zero.mp hgz

/-! #### Section B: Rectangle conditional expectations, complex lifting, and Lemma 3.5 -/

/-- Two integrable functions with equal set integrals on all `A × B`-rectangles have the same
conditional expectation given `A ⊔ B`. -/
private theorem condExp_sup_eq_of_rect {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (lam : Measure Ω) [IsProbabilityMeasure lam] (A B : SubSigma Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : Ω → E) (hf : Integrable f lam) (hg : Integrable g lam)
    (hg_m : AEStronglyMeasurable[(A.sup B).ms] g lam)
    (hrect : ∀ s t : Set Ω, MeasurableSet[A.ms] s → MeasurableSet[B.ms] t →
      ∫ ω in s ∩ t, f ω ∂lam = ∫ ω in s ∩ t, g ω ∂lam) :
    lam[f | (A.sup B).ms] =ᵐ[lam] g := by
  let C : Set (Set Ω) := {u | ∃ s t, MeasurableSet[A.ms] s ∧ MeasurableSet[B.ms] t ∧ u = s ∩ t}
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂, by ext ω; simp [Set.mem_inter_iff]; tauto⟩
  have hgen : (A.sup B).ms = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, MeasurableSet.univ, by simp⟩
      · intro t ht
        exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, t, MeasurableSet.univ, ht, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, t, hs, ht, rfl⟩
      exact (le_sup_left (a := A.ms) (b := B.ms) s hs).inter
        (le_sup_right (a := A.ms) (b := B.ms) t ht)
  have huniv : ∫ ω, f ω ∂lam = ∫ ω, g ω ∂lam := by
    have h := hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    simpa using h
  have hall : ∀ u : Set Ω, MeasurableSet[(A.sup B).ms] u →
      ∫ ω in u, f ω ∂lam = ∫ ω in u, g ω ∂lam := by
    intro u hu
    induction u, hu using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic u hu =>
      rcases hu with ⟨s, t, hs, ht, rfl⟩
      exact hrect s t hs ht
    | compl u hu ih =>
      have hu_amb : MeasurableSet u := (A.sup B).le u hu
      have hL := integral_add_compl hu_amb hf
      have hR := integral_add_compl hu_amb hg
      rw [ih, huniv] at hL
      exact add_left_cancel (hL.trans hR.symm)
    | iUnion fn hdisj hfn ih =>
      have hfn_amb : ∀ n, MeasurableSet (fn n) := fun n => (A.sup B).le _ (hfn n)
      rw [integral_iUnion hfn_amb hdisj hf.integrableOn,
        integral_iUnion hfn_amb hdisj hg.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq (A.sup B).le hf
    (fun _ _ _ => hg.integrableOn) (fun u hu _ => (hall u hu).symm) hg_m).symm

/-- Real conditional product formula lifts automatically to complex `1`-bounded observables. -/
theorem condExp_prod_complex_of_real {Z : Type} [mZ : MeasurableSpace Z]
    (lam : Measure Z) [IsProbabilityMeasure lam] (D : SubSigma Z)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ t, MeasurableSpace (X t)]
    (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)]
    (Dt : ∀ t, SubSigma (X t))
    (π : ∀ t, Z → X t) (hπ : ∀ t, MeasurePreserving (π t) lam (μ t))
    (hreal : ∀ (φ : ∀ t : ι, X t → ℝ),
      (∀ t, Measurable (φ t) ∧ ∀ x, |φ t x| ≤ 1) →
      lam[fun z => ∏ t : ι, φ t (π t z) | D.ms] =ᵐ[lam]
        fun z => ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z)) :
    ∀ (φ : ∀ t : ι, X t → ℂ),
      (∀ t, Measurable (φ t) ∧ ∀ x, ‖φ t x‖ ≤ 1) →
      lam[fun z => ∏ t : ι, φ t (π t z) | D.ms] =ᵐ[lam]
        fun z => ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z) := by
  intro φ hφ
  let ψ : Finset ι → ∀ t : ι, X t → ℝ := fun s t x =>
    if t ∈ s then (φ t x).re else (φ t x).im
  have hψ : ∀ s t, Measurable (ψ s t) ∧ ∀ x, |ψ s t x| ≤ 1 := fun s t => by
    refine ⟨?_, fun x => ?_⟩
    · by_cases ht : t ∈ s
      · simp only [ψ, ht, ↓reduceIte]; exact Complex.continuous_re.measurable.comp (hφ t).1
      · simp only [ψ, ht, ↓reduceIte]; exact Complex.continuous_im.measurable.comp (hφ t).1
    · by_cases ht : t ∈ s
      · simp only [ψ, ht, ↓reduceIte]; exact (Complex.abs_re_le_norm _).trans ((hφ t).2 x)
      · simp only [ψ, ht, ↓reduceIte]; exact (Complex.abs_im_le_norm _).trans ((hφ t).2 x)
  have hψ_prod1 : ∀ (s : Finset ι) (z : Z), |∏ t : ι, ψ s t (π t z)| ≤ 1 := fun s z => by
    simpa using abs_prod_le_pow Finset.univ (fun t => ψ s t (π t z)) 1 le_rfl
      fun t => (hψ s t).2 (π t z)
  have h_expand_lhs : (fun z => ∏ t : ι, φ t (π t z)) =
      ∑ s : Finset ι, fun z => Complex.I ^ sᶜ.card *
        ((∏ t : ι, ψ s t (π t z) : ℝ) : ℂ) := by
    funext z
    rw [Finset.sum_apply]
    have hpt : ∏ t : ι, φ t (π t z) =
        ∏ t : ι, (((φ t (π t z)).re : ℂ) + Complex.I * ((φ t (π t z)).im : ℂ)) :=
      Finset.prod_congr rfl fun t _ => by rw [mul_comm, Complex.re_add_im]
    rw [hpt, Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Complex.ofReal_prod]
    have hsplit : ∏ t : ι, ((ψ s t (π t z) : ℝ) : ℂ) =
        (∏ t ∈ s, ((φ t (π t z)).re : ℂ)) * (∏ t ∈ sᶜ, ((φ t (π t z)).im : ℂ)) := by
      rw [← Finset.prod_mul_prod_compl s (fun t => ((ψ s t (π t z) : ℝ) : ℂ))]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => by simp [ψ, ht]
      · refine Finset.prod_congr rfl fun t ht => by
          have hnt : t ∉ s := Finset.mem_compl.mp ht
          simp [ψ, hnt]
    rw [hsplit]; ring
  have hterm_int : ∀ s : Finset ι,
      Integrable (fun z => Complex.I ^ sᶜ.card * ((∏ t : ι, ψ s t (π t z) : ℝ) : ℂ)) lam := by
    intro s
    refine integrable_of_bound_complex lam _
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_fun_prod _ fun t _ => (hψ s t).1.comp (hπ t).measurable))) 1 fun z => ?_
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hψ_prod1 s z
  have hterm_ce : ∀ s : Finset ι,
      lam[fun z => Complex.I ^ sᶜ.card * ((∏ t : ι, ψ s t (π t z) : ℝ) : ℂ) | D.ms] =ᵐ[lam]
        fun z => Complex.I ^ sᶜ.card *
          ((∏ t : ι, ((μ t)[ψ s t | (Dt t).ms]) (π t z) : ℝ) : ℂ) := by
    intro s
    have hprod_int : Integrable (fun z => ((∏ t : ι, ψ s t (π t z) : ℝ) : ℂ)) lam :=
      integrable_of_bound_complex lam _
        (Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_fun_prod _ fun t _ => (hψ s t).1.comp (hπ t).measurable)) 1 fun z => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hψ_prod1 s z
    have h1 := condExp_mul_complex_left D (fun _ => Complex.I ^ sᶜ.card)
      (fun z => ((∏ t : ι, ψ s t (π t z) : ℝ) : ℂ)) stronglyMeasurable_const 1
      (fun _ => by rw [norm_pow, Complex.norm_I, one_pow]) hprod_int
    have h2 := condExp_ofReal_eq lam D (fun z => ∏ t : ι, ψ s t (π t z))
      (wdr_integrable_of_abs_le lam _
        (Finset.measurable_fun_prod _ fun t _ => (hψ s t).1.comp (hπ t).measurable) 1 (hψ_prod1 s))
    have h3 := hreal (ψ s) (hψ s)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    rw [hz1, hz2, hz3]
  have hsum_ce := condExp_finset_sum (μ := lam) (m := D.ms) (s := Finset.univ)
    (fun s _ => hterm_int s)
  have hcomp_t : ∀ t : ι,
      ∀ᵐ z ∂lam, ((μ t)[φ t | (Dt t).ms]) (π t z) =
        (((μ t)[fun x => (φ t x).re | (Dt t).ms]) (π t z) : ℂ) +
          Complex.I * (((μ t)[fun x => (φ t x).im | (Dt t).ms]) (π t z) : ℂ) := by
    intro t
    have hφ_int : Integrable (φ t) (μ t) := integrable_of_bound_complex (μ t) (φ t) (hφ t).1 1 (hφ t).2
    have hre := condExp_re_eq (μ t) (Dt t) (φ t) hφ_int
    have him := condExp_im_eq (μ t) (Dt t) (φ t) hφ_int
    have hcomb : ∀ᵐ x ∂(μ t), ((μ t)[φ t | (Dt t).ms]) x =
        (((μ t)[fun u => (φ t u).re | (Dt t).ms]) x : ℂ) +
          Complex.I * (((μ t)[fun u => (φ t u).im | (Dt t).ms]) x : ℂ) := by
      filter_upwards [hre, him] with x hxre hxim
      have hre' : ((μ t)[fun u => (φ t u).re | (Dt t).ms]) x = ((μ t)[φ t | (Dt t).ms] x).re := hxre
      have him' : ((μ t)[fun u => (φ t u).im | (Dt t).ms]) x = ((μ t)[φ t | (Dt t).ms] x).im := hxim
      rw [hre', him', mul_comm, Complex.re_add_im]
    exact (hπ t).quasiMeasurePreserving.ae (p := fun x => ((μ t)[φ t | (Dt t).ms]) x =
        (((μ t)[fun u => (φ t u).re | (Dt t).ms]) x : ℂ) +
          Complex.I * (((μ t)[fun u => (φ t u).im | (Dt t).ms]) x : ℂ)) hcomb
  have hall_s : ∀ᵐ z ∂lam, ∀ s : Finset ι,
      lam[fun z' => Complex.I ^ sᶜ.card * ((∏ t : ι, ψ s t (π t z') : ℝ) : ℂ) | D.ms] z =
        Complex.I ^ sᶜ.card * ((∏ t : ι, ((μ t)[ψ s t | (Dt t).ms]) (π t z) : ℝ) : ℂ) :=
    ae_all_iff.mpr hterm_ce
  have hall_t : ∀ᵐ z ∂lam, ∀ t : ι,
      ((μ t)[φ t | (Dt t).ms]) (π t z) =
        (((μ t)[fun x => (φ t x).re | (Dt t).ms]) (π t z) : ℂ) +
          Complex.I * (((μ t)[fun x => (φ t x).im | (Dt t).ms]) (π t z) : ℂ) :=
    ae_all_iff.mpr hcomp_t
  rw [h_expand_lhs]
  filter_upwards [hsum_ce, hall_s, hall_t] with z hsz hzs hzt
  have hsum_apply : lam[∑ s : Finset ι, fun z' =>
      Complex.I ^ sᶜ.card * ((∏ t : ι, ψ s t (π t z') : ℝ) : ℂ) | D.ms] z =
      ∑ s : Finset ι, lam[fun z' => Complex.I ^ sᶜ.card *
        ((∏ t : ι, ψ s t (π t z') : ℝ) : ℂ) | D.ms] z := by
    simpa [Finset.sum_apply] using hsz
  rw [hsum_apply]
  have hrhs_expand : ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z) =
      ∑ s : Finset ι, Complex.I ^ sᶜ.card *
        ((∏ t : ι, ((μ t)[ψ s t | (Dt t).ms]) (π t z) : ℝ) : ℂ) := by
    have h1 : ∏ t : ι, ((μ t)[φ t | (Dt t).ms]) (π t z) =
        ∏ t : ι, ((((μ t)[fun x => (φ t x).re | (Dt t).ms]) (π t z) : ℂ) +
          Complex.I * (((μ t)[fun x => (φ t x).im | (Dt t).ms]) (π t z) : ℂ)) :=
      Finset.prod_congr rfl fun t _ => hzt t
    rw [h1, Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Complex.ofReal_prod]
    have hsplit : ∏ t : ι, (((μ t)[ψ s t | (Dt t).ms]) (π t z) : ℂ) =
        (∏ t ∈ s, (((μ t)[fun x => (φ t x).re | (Dt t).ms]) (π t z) : ℂ)) *
        (∏ t ∈ sᶜ, (((μ t)[fun x => (φ t x).im | (Dt t).ms]) (π t z) : ℂ)) := by
      rw [← Finset.prod_mul_prod_compl s (fun t => (((μ t)[ψ s t | (Dt t).ms]) (π t z) : ℂ))]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => by
          have heq : ψ s t = fun x => (φ t x).re := funext fun x => by simp [ψ, ht]
          rw [heq]
      · refine Finset.prod_congr rfl fun t ht => by
          have hnt : t ∉ s := Finset.mem_compl.mp ht
          have heq : ψ s t = fun x => (φ t x).im := funext fun x => by simp [ψ, hnt]
          rw [heq]
    rw [hsplit]; ring
  rw [hrhs_expand]
  exact Finset.sum_congr rfl fun s _ => hzs s

/-- The `W`-marginal of a selected law equals the empirical source law `mW`. -/
theorem selected_W_marginal (O : OrbitSpace) (hO : AdmissibleOrbit O)
    {Y : Type} [MeasurableSpace Y] (m : Measure Y) [IsProbabilityMeasure m] (S : Y ≃ᵐ Y)
    {K : ℕ} (b : Fin K → ℤ)
    (sel : ℕ → Y → ℕ) (hsm : ∀ ℓ, Measurable (sel ℓ))
    (hsel : ∀ N : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ y, N ≤ sel ℓ y)
    (lam : Measure (O.Space × (Fin K → Y))) [IsProbabilityMeasure lam]
    (hev : ∀ (F : C(O.Space, ℝ)) (H : Fin K → Y → ℝ),
      (∀ i, Measurable (H i) ∧ ∃ M : ℝ, ∀ y, |H i y| ≤ M) →
      Tendsto (fun ℓ => ∫ y, cesaro (sel ℓ y) (fun n : ℕ =>
        F (O.point n) * ∏ i : Fin K, H i (intIter S (b i * n) y)) ∂m)
        atTop (𝓝 (∫ p, F p.1 * ∏ i : Fin K, H i (p.2 i) ∂lam)))
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW : ∀ F : C(O.Space, ℂ),
      Tendsto (fun N => cesaro N (fun n : ℕ => F (O.point ((1 : ℕ) * n + 0)))) atTop
        (𝓝 (∫ w, F w ∂mW))) :
    lam.map Prod.fst = mW := by
  haveI : IsProbabilityMeasure (lam.map Prod.fst) := isProb_map measurable_fst
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map measurable_fst.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  let Fc : C(O.Space, ℝ) := ⟨F, F.continuous⟩
  have h1 := hev Fc (fun _ _ => 1) (fun _ => ⟨measurable_const, 1, fun _ => by simp⟩)
  simp only [Finset.prod_const_one, mul_one] at h1
  have hFC : Tendsto (fun N => cesaro N (fun n : ℕ => ((F (O.point n) : ℝ) : ℂ))) atTop
      (𝓝 (∫ w, ((F w : ℝ) : ℂ) ∂mW)) := by
    have := hmW ⟨fun w => (F w : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
    simpa [one_mul, add_zero] using this
  have hFR : Tendsto (fun N => cesaro N (fun n : ℕ => F (O.point n))) atTop (𝓝 (∫ w, F w ∂mW)) := by
    have hre := tendsto_re_of_ofReal hFC
    have hint : (∫ w, ((F w : ℝ) : ℂ) ∂mW).re = ∫ w, F w ∂mW := by
      have h2 : ∫ w, ((F w : ℝ) : ℂ) ∂mW = ((∫ w, F w ∂mW : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (wdr_integrable_of_abs_le mW F F.continuous.measurable ‖F‖ fun w => F.norm_coe_le_norm w)
      rw [h2, Complex.ofReal_re]
    rwa [hint] at hre
  have h2 := tendsto_integral_sel m sel hsm hsel (fun n _ => F (O.point n))
    (fun _ => measurable_const) ‖F‖ (norm_nonneg _)
    (fun _ _ => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)
    (ae_of_all _ fun _ => ⟨∫ w, F w ∂mW, hFR⟩) (∫ w, F w ∂mW)
    (hFR.congr fun N => by simp [integral_const])
  exact tendsto_nhds_unique h1 h2

/-- Extending the `(W, y_i)` product expectation from continuous `F` to all bounded measurable `F`. -/
theorem selected_W_slot_mul {O : OrbitSpace} {Y : Type} [MeasurableSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] {K : ℕ}
    (lam : Measure (O.Space × (Fin K → Y))) [IsProbabilityMeasure lam]
    (mW : Measure O.Space) [IsProbabilityMeasure mW] (hmW : lam.map Prod.fst = mW)
    (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = m)
    (hWslot : ∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : Y → ℝ),
      Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂m))
    (i : Fin K) (F : O.Space → ℝ) (hF : Measurable F) (MF : ℝ) (hMF : ∀ w, |F w| ≤ MF)
    (H : Y → ℝ) (hH : Measurable H) (MH : ℝ) (hMH : ∀ y, |H y| ≤ MH) :
    ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂mW) * (∫ y, H y ∂m) := by
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF (O.point 0))
  have hMH0 : 0 ≤ MH := by
    have : Nonempty Y := by
      by_contra hne
      haveI : IsEmpty Y := not_nonempty_iff.mp hne
      have h1 : m Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hMH (Classical.arbitrary Y))
  have hmp_fst : MeasurePreserving Prod.fst lam mW := ⟨measurable_fst, hmW⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  let δ := ε / (2 * (MH + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Fc, hFc_c, hFc_b, hFc_close⟩ := exists_continuous_close mW F hF MF hMF0 hMF δ hδ
  have h_eq : ∫ p, Fc p.1 * H (p.2 i) ∂lam = (∫ w, Fc w ∂mW) * (∫ y, H y ∂m) := by
    have := hWslot ⟨Fc, hFc_c⟩ i H hH ⟨MH, hMH⟩
    rwa [hmW] at this
  have h1 : |∫ p, F p.1 * H (p.2 i) ∂lam - ∫ p, Fc p.1 * H (p.2 i) ∂lam| ≤ MH * δ := by
    have hiF : Integrable (fun p : O.Space × (Fin K → Y) => F p.1 * H (p.2 i)) lam :=
      wdr_integrable_of_abs_le lam _ ((hF.comp measurable_fst).mul
        (hH.comp ((measurable_pi_apply i).comp measurable_snd))) (MF * MH) fun p => by
          rw [abs_mul]; exact mul_le_mul (hMF _) (hMH _) (abs_nonneg _) hMF0
    have hiFc : Integrable (fun p : O.Space × (Fin K → Y) => Fc p.1 * H (p.2 i)) lam :=
      wdr_integrable_of_abs_le lam _ ((hFc_c.measurable.comp measurable_fst).mul
        (hH.comp ((measurable_pi_apply i).comp measurable_snd))) (MF * MH) fun p => by
          rw [abs_mul]; exact mul_le_mul (hFc_b _) (hMH _) (abs_nonneg _) hMF0
    rw [← integral_sub hiF hiFc]
    calc |∫ p, (F p.1 * H (p.2 i) - Fc p.1 * H (p.2 i)) ∂lam|
          ≤ ∫ p, |F p.1 * H (p.2 i) - Fc p.1 * H (p.2 i)| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ p, MH * |F p.1 - Fc p.1| ∂lam := by
          refine integral_mono (hiF.sub hiFc).abs
            ((wdr_integrable_of_abs_le lam _ ((hF.comp measurable_fst).sub
              (hFc_c.measurable.comp measurable_fst)).abs (MF + MF) fun p => by
                rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hMF _) (hFc_b _))).const_mul MH)
            fun p => ?_
          rw [← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMH _) (abs_nonneg _)
      _ = MH * ∫ w, |F w - Fc w| ∂mW := by
          rw [integral_const_mul, mp_integral_comp hmp_fst (fun w => |F w - Fc w|)
            (hF.sub hFc_c.measurable).abs.aestronglyMeasurable]
      _ ≤ MH * δ := mul_le_mul_of_nonneg_left hFc_close hMH0
  have h2 : |(∫ w, F w ∂mW) * (∫ y, H y ∂m) - (∫ w, Fc w ∂mW) * (∫ y, H y ∂m)| ≤ MH * δ := by
    rw [← sub_mul, abs_mul]
    have hH_le : |∫ y, H y ∂m| ≤ MH := by
      calc |∫ y, H y ∂m| ≤ ∫ y, |H y| ∂m := abs_integral_le_integral_abs
        _ ≤ ∫ _y, MH ∂m := integral_mono (wdr_integrable_of_abs_le m H hH MH hMH).abs (integrable_const MH) hMH
        _ = MH := by simp
    have hF_le : |∫ w, F w ∂mW - ∫ w, Fc w ∂mW| ≤ δ := by
      rw [← integral_sub (wdr_integrable_of_abs_le mW F hF MF hMF)
        (wdr_integrable_of_abs_le mW Fc hFc_c.measurable MF hFc_b)]
      exact abs_integral_le_integral_abs.trans hFc_close
    calc |∫ w, F w ∂mW - ∫ w, Fc w ∂mW| * |∫ y, H y ∂m|
          ≤ δ * MH := mul_le_mul hF_le hH_le (abs_nonneg _) hδ.le
      _ = MH * δ := mul_comm _ _
  rw [Real.dist_eq]
  have hsplit : ∫ p, F p.1 * H (p.2 i) ∂lam - (∫ w, F w ∂mW) * (∫ y, H y ∂m) =
      (∫ p, F p.1 * H (p.2 i) ∂lam - ∫ p, Fc p.1 * H (p.2 i) ∂lam) -
      ((∫ w, F w ∂mW) * (∫ y, H y ∂m) - (∫ w, Fc w ∂mW) * (∫ y, H y ∂m)) := by
    rw [h_eq]; ring
  rw [hsplit]
  calc |(∫ p, F p.1 * H (p.2 i) ∂lam - ∫ p, Fc p.1 * H (p.2 i) ∂lam) -
          ((∫ w, F w ∂mW) * (∫ y, H y ∂m) - (∫ w, Fc w ∂mW) * (∫ y, H y ∂m))|
        ≤ |∫ p, F p.1 * H (p.2 i) ∂lam - ∫ p, Fc p.1 * H (p.2 i) ∂lam| +
          |(∫ w, F w ∂mW) * (∫ y, H y ∂m) - (∫ w, Fc w ∂mW) * (∫ y, H y ∂m)| := abs_sub _ _
    _ ≤ MH * δ + MH * δ := add_le_add h1 h2
    _ ≤ ε := by
        have hpos : 0 < MH + 1 := by positivity
        have : 2 * MH * δ ≤ 2 * (MH + 1) * δ := by nlinarith
        have hcancel : 2 * (MH + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
        linarith

/-- The role sub-σ-algebra `F_e := σ(P, ξ_e)` on `A.Y` (`false` = initial `x_0`, `true` = additional `x_1..p`). -/
def AuxSystem.roleSigma (A : AuxSystem) : Bool → SubSigma A.Y
  | false => A.P.sup (SubSigma.comap (A.x 0) (A.hx_mp 0).measurable (SubSigma.top (A.X 0)))
  | true => A.P.sup (SubSigma.iSup fun γ : Fin A.p =>
      SubSigma.comap (A.x γ.succ) (A.hx_mp γ.succ).measurable (SubSigma.top (A.X γ.succ)))

private theorem aux_x_comap_top_inv (A : AuxSystem) (γ : Fin (A.p + 1)) (k : ℤ) :
    IsInvFactor (intIterEquiv A.S k)
      (SubSigma.comap (A.x γ) (A.hx_mp γ).measurable (SubSigma.top (A.X γ))) :=
  isInvFactor_comap (A.x γ) (A.hx_mp γ).measurable
    (fun y => aux_x_intIter A γ k y)
    (wdr_isInvFactor_top (intIterEquiv (A.T γ) (A.q γ * k)))

private theorem aux_roleSigma_inv (A : AuxSystem) (e : Bool) (k : ℤ) :
    IsInvFactor (intIterEquiv A.S k) (A.roleSigma e) := by
  have hP := isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) k
  cases e with
  | false => exact wdr_isInvFactor_sup _ hP (aux_x_comap_top_inv A 0 k)
  | true => exact wdr_isInvFactor_sup _ hP (wdr_isInvFactor_iSup _ fun γ => aux_x_comap_top_inv A γ.succ k)

private theorem nonempty_of_isProb {Y : Type*} [MeasurableSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] : Nonempty Y := by
  by_contra hne
  haveI : IsEmpty Y := not_nonempty_iff.mp hne
  have h1 : m Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
  exact zero_ne_one h1

theorem condExp_abs_le_ae {Y : Type} [MeasurableSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] (D : SubSigma Y)
    (f : Y → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ y, |f y| ≤ M) :
    ∀ᵐ y ∂m, |m[f | D.ms] y| ≤ M := by
  have hf_int : Integrable f m := wdr_integrable_of_abs_le m f hf M hM
  have h1 := norm_condExp_le (m := D.ms) (μ := m) f
  have h2 : m[fun y => ‖f y‖ | D.ms] ≤ᵐ[m] fun _ => M := by
    rw [← condExp_const (μ := m) D.le M]
    exact condExp_mono hf_int.norm (integrable_const M)
      (ae_of_all _ fun y => by change ‖f y‖ ≤ M; rw [Real.norm_eq_abs]; exact hM y)
  filter_upwards [h1, h2] with y hy1 hy2
  rw [Real.norm_eq_abs] at hy1
  exact hy1.trans hy2

def AuxSystem.roleIdx (A : AuxSystem) : Bool → Type
  | false => Fin 1
  | true => Fin A.p

instance (A : AuxSystem) (e : Bool) : Fintype (A.roleIdx e) := by
  cases e <;> dsimp [AuxSystem.roleIdx] <;> infer_instance

instance (A : AuxSystem) (e : Bool) : DecidableEq (A.roleIdx e) := by
  cases e <;> dsimp [AuxSystem.roleIdx] <;> infer_instance

def AuxSystem.roleγ (A : AuxSystem) : (e : Bool) → A.roleIdx e → Fin (A.p + 1)
  | false, _ => 0
  | true, γ => γ.succ

theorem aux_hlaw_role (A : AuxSystem) (e : Bool)
    (φ : ∀ s : A.roleIdx e, A.X (A.roleγ e s) → ℝ)
    (hφ : ∀ s, Measurable (φ s) ∧ ∀ x, |φ s x| ≤ 1) :
    A.m[fun y => ∏ s : A.roleIdx e, φ s (A.x (A.roleγ e s) y) | A.P.ms] =ᵐ[A.m]
      fun y => ∏ s : A.roleIdx e, ((A.μ (A.roleγ e s))[φ s | (A.D (A.roleγ e s)).ms])
        (A.x (A.roleγ e s) y) := by
  cases e with
  | false =>
    dsimp [AuxSystem.roleIdx, AuxSystem.roleγ] at φ hφ ⊢
    have hL : (fun y => ∏ s : Fin 1, φ s (A.x 0 y)) = fun y => φ 0 (A.x 0 y) :=
      funext fun y => Fin.prod_univ_one _
    rw [hL]
    exact (A.hlaw0 (φ 0) (hφ 0).1 (hφ 0).2).trans
      (ae_of_all _ fun y => (Fin.prod_univ_one (fun s : Fin 1 => ((A.μ 0)[φ s | (A.D 0).ms]) (A.x 0 y))).symm)
  | true =>
    dsimp [AuxSystem.roleIdx, AuxSystem.roleγ] at φ hφ ⊢
    exact A.hlaw1 (fun _ s => φ s) hφ

theorem aux_roleSigma_eq_iSup (A : AuxSystem) (e : Bool) :
    (A.roleSigma e).ms =
      (A.P.sup (SubSigma.iSup fun s : A.roleIdx e =>
        SubSigma.comap (A.x (A.roleγ e s)) (A.hx_mp (A.roleγ e s)).measurable
          (SubSigma.top (A.X (A.roleγ e s))))).ms := by
  cases e with
  | false =>
    simp [AuxSystem.roleSigma, AuxSystem.roleIdx, AuxSystem.roleγ, SubSigma.sup, SubSigma.iSup]
    rfl
  | true => rfl

/-- On an auxiliary system `A`, the extension `F_e → P` is RWM under every nonzero power `S^a`. -/
private theorem aux_roleSigma_rwm (hPub : PublishedInputs) (A : AuxSystem) (e : Bool)
    (a : ℤ) (ha : a ≠ 0) :
    ∀ H : A.Y × A.Y → ℂ, MemLp H 2 (relIndepSquare A.m A.P.ms A.P.le) →
      AEStronglyMeasurable[(A.roleSigma e).ms.prod (A.roleSigma e).ms] H
        (relIndepSquare A.m A.P.ms A.P.le) →
      (fun p => H (intIterEquiv A.S a p.1, intIterEquiv A.S a p.2)) =ᵐ[relIndepSquare A.m A.P.ms A.P.le] H →
      ∃ g : A.Y → ℂ, Measurable[A.P.ms] g ∧
        H =ᵐ[relIndepSquare A.m A.P.ms A.P.le] (fun p => g p.1) := by
  have hSa : MeasurePreserving (intIterEquiv A.S a) A.m A.m :=
    measurePreserving_intIterEquiv A.S A.hS a
  have hPa : IsInvFactor (intIterEquiv A.S a) A.P :=
    isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) a
  have hRWM_γ : ∀ γ : Fin (A.p + 1),
      IsRelativelyWeaklyMixing (A.μ γ) (intIterEquiv (A.T γ) (A.q γ * a)) (A.D γ) := fun γ =>
    (hPub.ghwxz26_rwm_power (A.X γ) (A.μ γ) (A.T γ) (A.hT_erg γ).toMeasurePreserving (A.D γ)
      (A.hD_max γ).2.1).1 (A.hD_max γ).2 (A.q γ * a) (mul_ne_zero (A.hq γ) ha)
  have hprod_c := condExp_prod_complex_of_real A.m A.P (fun s : A.roleIdx e => A.X (A.roleγ e s))
    (fun s => A.μ (A.roleγ e s)) (fun s => A.D (A.roleγ e s))
    (fun s => A.x (A.roleγ e s)) (fun s => A.hx_mp (A.roleγ e s)) (aux_hlaw_role A e)
  have hrwm := rwm_of_cond_prod hPub A.m (intIterEquiv A.S a) hSa A.P hPa
    (fun s : A.roleIdx e => A.X (A.roleγ e s)) (fun s => A.μ (A.roleγ e s))
    (fun s => intIterEquiv (A.T (A.roleγ e s)) (A.q (A.roleγ e s) * a))
    (fun s => measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _)
    (fun s => A.D (A.roleγ e s)) (fun s => hRWM_γ (A.roleγ e s))
    (fun s => A.x (A.roleγ e s)) (fun s => A.hx_mp (A.roleγ e s))
    (fun s y => aux_x_intIter A (A.roleγ e s) a y) (fun s => A.hD_le_P (A.roleγ e s)) hprod_c
  intro H hH2 hHF hHinv
  rw [aux_roleSigma_eq_iSup A e] at hHF
  exact hrwm H hH2 hHF hHinv

private theorem aux_condExp_invariants_of_roleSigma (hPub : PublishedInputs) (A : AuxSystem)
    (e : Bool) (a : ℤ) (ha : a ≠ 0)
    (H : A.Y → ℝ) (hH : Measurable[(A.roleSigma e).ms] H) (M : ℝ) (hM : ∀ y, |H y| ≤ M) :
    A.m[H | MeasurableSpace.invariants (intIter A.S a : A.Y → A.Y)] =ᵐ[A.m]
      A.m[A.m[H | A.P.ms] | MeasurableSpace.invariants (intIter A.S a : A.Y → A.Y)] := by
  have hDF : A.P.ms ≤ (A.roleSigma e).ms := by cases e <;> exact le_sup_left
  exact condExp_invariants_of_rwm A.m (intIterEquiv A.S a) (measurePreserving_intIterEquiv A.S A.hS a)
    (A.roleSigma e) A.P (aux_roleSigma_inv A e a)
    (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) a)
    hDF (aux_roleSigma_rwm hPub A e a ha) H hH M hM

/-- Joint distal factor `D_W` on `O.Space`. -/
def orbitDW (O : OrbitSpace) (D : ∀ r : Fin O.r, SubSigma (O.K r)) : SubSigma O.Space :=
  SubSigma.iSup fun r : Fin O.r => SubSigma.comap (fun w : O.Space => w r) (measurable_pi_apply r) (D r)

/-- Joint distal parameter `P^* = (D_W, (P_i)_{i ∈ I})` on `O.Space × (Fin K → A.Y)`. -/
def selPstar (O : OrbitSpace) (D : ∀ r : Fin O.r, SubSigma (O.K r))
    (A : AuxSystem) (K : ℕ) : SubSigma (O.Space × (Fin K → A.Y)) :=
  (SubSigma.comap Prod.fst measurable_fst (orbitDW O D)).sup
    (SubSigma.iSup fun i : Fin K =>
      SubSigma.comap (fun p : O.Space × (Fin K → A.Y) => p.2 i)
        ((measurable_pi_apply i).comp measurable_snd) A.P)

private theorem isDistalFactor_comap {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {lam : Measure Z} [IsProbabilityMeasure lam] {ν : Measure Y} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {S : Y ≃ᵐ Y} (hR : MeasurePreserving R lam lam)
    (π : Z → Y) (hπ : MeasurePreserving π lam ν) (heq : ∀ z, π (R z) = S (π z))
    {B : SubSigma Y} (h : IsDistalFactor ν S B) :
    IsDistalFactor lam R (SubSigma.comap π hπ.measurable B) := by
  have hbot : SubSigma.comap π hπ.measurable (SubSigma.bot Y) = SubSigma.bot Z :=
    subSigma_ext MeasurableSpace.comap_bot
  have h1 := isDistalOver_comap hR π hπ heq h
  rwa [hbot] at h1

private theorem orbitDW_isDistalFactor (O : OrbitSpace)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (D : ∀ r : Fin O.r, SubSigma (O.K r))
    (hD_dist : ∀ r : Fin O.r,
      IsDistalFactor (mW.map (fun w => w r)) (O.coordStep r 1) (D r)) :
    IsDistalFactor mW O.homeo.toMeasurableEquiv (orbitDW O D) := by
  refine isDistalFactor_iSup_fin hmW_mp _ (fun r => ?_)
  haveI : IsProbabilityMeasure (mW.map (fun w : O.Space => w r)) := isProb_map (measurable_pi_apply r)
  have hmp : MeasurePreserving (fun w : O.Space => w r) mW (mW.map (fun w => w r)) :=
    ⟨measurable_pi_apply r, rfl⟩
  have heq : ∀ w : O.Space, (O.homeo.toMeasurableEquiv w) r = O.coordStep r 1 (w r) := fun w => by
    simp [OrbitSpace.homeo, OrbitSpace.coordStep, intIterEquiv, intIter_one]
  exact isDistalFactor_comap hmW_mp (fun w : O.Space => w r) hmp heq (hD_dist r)

theorem selPstar_isDistalFactor (O : OrbitSpace)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (D : ∀ r : Fin O.r, SubSigma (O.K r))
    (hD_dist : ∀ r : Fin O.r,
      IsDistalFactor (mW.map (fun w => w r)) (O.coordStep r 1) (D r))
    (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m) :
    IsDistalFactor lam (selectedShift O A.Y A.S b) (selPstar O D A K) := by
  refine isDistalFactor_sup hR ?_ (isDistalFactor_iSup_fin hR _ fun i => ?_)
  · exact isDistalFactor_comap hR Prod.fst ⟨measurable_fst, hmW⟩ (fun _ => rfl)
      (orbitDW_isDistalFactor O mW hmW_mp D hD_dist)
  · have hPi : IsDistalFactor A.m (intIterEquiv A.S (b i)) A.P :=
      isDistalOver_intIterEquiv A.hP_distal (b i)
    exact isDistalFactor_comap hR (fun p => p.2 i)
      ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩ (fun _ => rfl) hPi

theorem isDistalOver_of_le_distal {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} [IsProbabilityMeasure lam] {R : Ω ≃ᵐ Ω}
    (hR : MeasurePreserving R lam lam) {D P : SubSigma Ω}
    (hD_inv : IsInvFactor R D) (hDP : D.ms ≤ P.ms) (hP_dist : IsDistalFactor lam R P) :
    IsDistalOver lam R D P := by
  have heq : D.sup P = P := subSigma_ext (sup_eq_right.mpr hDP)
  rw [← heq]
  exact isDistalOver_sup_left hR hD_inv bot_le hP_dist

/-- Conditional product formula on `O.Space` from `AdmissibleOrbit` property (c). -/
private theorem orbit_condExp_prod (O : OrbitSpace)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (D : ∀ r : Fin O.r, SubSigma (O.K r))
    (hcond : ∀ (ψ : O.Space → ℂ), Measurable[(orbitDW O D).ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ r : Fin O.r, O.K r → ℂ),
        (∀ r, Measurable (φ r) ∧ MemLp (φ r) ⊤ (mW.map (fun w : O.Space => w r))) →
        ∫ w, ψ w * (∏ r : Fin O.r, φ r (w r)) ∂mW =
        ∫ w, ψ w * (∏ r : Fin O.r,
          ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) ∂mW)
    (φ : ∀ r : Fin O.r, O.K r → ℂ) (hφ : ∀ r, Measurable (φ r) ∧ ∀ x, ‖φ r x‖ ≤ 1) :
    mW[fun w => ∏ r : Fin O.r, φ r (w r) | (orbitDW O D).ms] =ᵐ[mW]
      fun w => ∏ r : Fin O.r, ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r) := by
  haveI : ∀ r : Fin O.r, IsProbabilityMeasure (mW.map (fun w : O.Space => w r)) := fun r =>
    isProb_map (measurable_pi_apply r)
  have hf_int : Integrable (fun w => ∏ r : Fin O.r, φ r (w r)) mW :=
    integrable_of_bound_complex mW _
      (Finset.measurable_fun_prod _ fun r _ => (hφ r).1.comp (measurable_pi_apply r)) 1 fun w => by
        rw [norm_prod]; exact prod_norm_le_one _ _ fun r _ => (hφ r).2 _
  have hce_b : ∀ r : Fin O.r,
      ∀ᵐ w ∂mW, ‖((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)‖ ≤ 1 := fun r => by
    have hmp : MeasurePreserving (fun w : O.Space => w r) mW (mW.map (fun w => w r)) :=
      ⟨measurable_pi_apply r, rfl⟩
    refine hmp.quasiMeasurePreserving.ae (p := fun x => ‖((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) x‖ ≤ 1) ?_
    have hle := norm_condExp_le (m := (D r).ms) (μ := mW.map (fun w => w r)) (φ r)
    have hbd : (mW.map (fun w => w r))[fun x => ‖φ r x‖ | (D r).ms] ≤ᵐ[mW.map (fun w => w r)]
        fun _ => (1 : ℝ) := by
      rw [← condExp_const (μ := mW.map (fun w => w r)) (D r).le (1 : ℝ)]
      exact condExp_mono (wdr_integrable_of_abs_le _ _ (hφ r).1.norm 1 fun x => by
        rw [abs_of_nonneg (norm_nonneg _)]; exact (hφ r).2 x) (integrable_const 1)
        (ae_of_all _ fun x => (hφ r).2 x)
    filter_upwards [hle, hbd] with x hx1 hx2 using hx1.trans hx2
  have hg_m : Measurable[(orbitDW O D).ms]
      (fun w : O.Space => ∏ r : Fin O.r,
        ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) := by
    refine Finset.measurable_fun_prod _ fun r _ => ?_
    have hm1 : Measurable[(SubSigma.comap (fun w : O.Space => w r) (measurable_pi_apply r) (D r)).ms]
        (fun w : O.Space => ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) :=
      stronglyMeasurable_condExp.measurable.comp (comap_measurable _)
    exact hm1.mono (le_iSup (fun r : Fin O.r =>
      (SubSigma.comap (fun w : O.Space => w r) (measurable_pi_apply r) (D r)).ms) r) le_rfl
  have hg_int : Integrable (fun w : O.Space => ∏ r : Fin O.r,
      ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) mW := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hg_m.mono (orbitDW O D).le le_rfl).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hce_b] with w hw
    rw [norm_prod]; exact prod_norm_le_one _ _ fun r _ => hw r
  refine (ae_eq_condExp_of_forall_setIntegral_eq (orbitDW O D).le hf_int
    (fun _ _ _ => hg_int.integrableOn) (fun s hs _ => ?_)
    hg_m.stronglyMeasurable.aestronglyMeasurable).symm
  have hs_amb : MeasurableSet s := (orbitDW O D).le s hs
  have h1 := hcond (s.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hs)
    (memLp_indicator_const hs_amb 1) φ (fun r => ⟨(hφ r).1,
      memLp_top_of_bound (hφ r).1.aestronglyMeasurable 1 (ae_of_all _ (hφ r).2)⟩)
  have hL : (fun w => s.indicator (fun _ => (1 : ℂ)) w * ∏ r : Fin O.r, φ r (w r)) =
      s.indicator (fun w => ∏ r : Fin O.r, φ r (w r)) := by
    ext w; by_cases hw : w ∈ s <;> simp [hw]
  have hR : (fun w => s.indicator (fun _ => (1 : ℂ)) w *
      ∏ r : Fin O.r, ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) =
      s.indicator (fun w => ∏ r : Fin O.r,
        ((mW.map (fun w' : O.Space => w' r))[φ r | (D r).ms]) (w r)) := by
    ext w; by_cases hw : w ∈ s <;> simp [hw]
  rw [hL, hR, integral_indicator hs_amb, integral_indicator hs_amb] at h1
  exact h1.symm

/-- Two-family wrapper around `rwm_of_cond_prod` avoiding dependent `let`-binding coercions. -/
private theorem rwm_of_cond_prod_sum
    (hPub : PublishedInputs)
    {Z : Type} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    (lam : Measure Z) [IsProbabilityMeasure lam] (R : Z ≃ᵐ Z) (hR : MeasurePreserving R lam lam)
    (D : SubSigma Z) (hD : IsInvFactor R D)
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (X₁ : ι₁ → Type) [mX₁ : ∀ t, MeasurableSpace (X₁ t)] [stdX₁ : ∀ t, StandardBorelSpace (X₁ t)]
    (μ₁ : ∀ t, Measure (X₁ t)) [prob₁ : ∀ t, IsProbabilityMeasure (μ₁ t)]
    (T₁ : ∀ t, X₁ t ≃ᵐ X₁ t) (hT₁ : ∀ t, MeasurePreserving (T₁ t) (μ₁ t) (μ₁ t))
    (Dt₁ : ∀ t, SubSigma (X₁ t)) (hRWM₁ : ∀ t, IsRelativelyWeaklyMixing (μ₁ t) (T₁ t) (Dt₁ t))
    (π₁ : ∀ t, Z → X₁ t) (hπ₁ : ∀ t, MeasurePreserving (π₁ t) lam (μ₁ t))
    (hπ₁_eq : ∀ t z, π₁ t (R z) = T₁ t (π₁ t z))
    (hDt₁_le : ∀ t, (SubSigma.comap (π₁ t) (hπ₁ t).measurable (Dt₁ t)).ms ≤ D.ms)
    (X₂ : ι₂ → Type) [mX₂ : ∀ t, MeasurableSpace (X₂ t)] [stdX₂ : ∀ t, StandardBorelSpace (X₂ t)]
    (μ₂ : ∀ t, Measure (X₂ t)) [prob₂ : ∀ t, IsProbabilityMeasure (μ₂ t)]
    (T₂ : ∀ t, X₂ t ≃ᵐ X₂ t) (hT₂ : ∀ t, MeasurePreserving (T₂ t) (μ₂ t) (μ₂ t))
    (Dt₂ : ∀ t, SubSigma (X₂ t)) (hRWM₂ : ∀ t, IsRelativelyWeaklyMixing (μ₂ t) (T₂ t) (Dt₂ t))
    (π₂ : ∀ t, Z → X₂ t) (hπ₂ : ∀ t, MeasurePreserving (π₂ t) lam (μ₂ t))
    (hπ₂_eq : ∀ t z, π₂ t (R z) = T₂ t (π₂ t z))
    (hDt₂_le : ∀ t, (SubSigma.comap (π₂ t) (hπ₂ t).measurable (Dt₂ t)).ms ≤ D.ms)
    (hprod : ∀ (φ₁ : ∀ t : ι₁, X₁ t → ℝ) (φ₂ : ∀ t : ι₂, X₂ t → ℝ),
      (∀ t, Measurable (φ₁ t) ∧ ∀ x, |φ₁ t x| ≤ 1) →
      (∀ t, Measurable (φ₂ t) ∧ ∀ x, |φ₂ t x| ≤ 1) →
      lam[fun z => (∏ t : ι₁, φ₁ t (π₁ t z)) * (∏ t : ι₂, φ₂ t (π₂ t z)) | D.ms] =ᵐ[lam]
        fun z => (∏ t : ι₁, ((μ₁ t)[φ₁ t | (Dt₁ t).ms]) (π₁ t z)) *
          (∏ t : ι₂, ((μ₂ t)[φ₂ t | (Dt₂ t).ms]) (π₂ t z))) :
    let F : SubSigma Z := (D.sup (SubSigma.iSup fun t : ι₁ =>
      SubSigma.comap (π₁ t) (hπ₁ t).measurable (SubSigma.top (X₁ t)))).sup
      (SubSigma.iSup fun t : ι₂ =>
        SubSigma.comap (π₂ t) (hπ₂ t).measurable (SubSigma.top (X₂ t)))
    ∀ H : Z × Z → ℂ, MemLp H 2 (relIndepSquare lam D.ms D.le) →
      AEStronglyMeasurable[F.ms.prod F.ms] H (relIndepSquare lam D.ms D.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D.ms D.le] H →
      ∃ g : Z → ℂ, Measurable[D.ms] g ∧ H =ᵐ[relIndepSquare lam D.ms D.le] (fun p => g p.1) := by
  intro F H hH2 hHF hHinv
  letI mS : ∀ t : ι₁ ⊕ ι₂, MeasurableSpace (Sum.elim X₁ X₂ t) := Sum.rec mX₁ mX₂
  letI stdS : ∀ t : ι₁ ⊕ ι₂, StandardBorelSpace (Sum.elim X₁ X₂ t) := Sum.rec stdX₁ stdX₂
  let μS : ∀ t : ι₁ ⊕ ι₂, Measure (Sum.elim X₁ X₂ t) := Sum.rec μ₁ μ₂
  letI probS : ∀ t : ι₁ ⊕ ι₂, IsProbabilityMeasure (μS t) := Sum.rec prob₁ prob₂
  let TS : ∀ t : ι₁ ⊕ ι₂, Sum.elim X₁ X₂ t ≃ᵐ Sum.elim X₁ X₂ t := Sum.rec T₁ T₂
  let DtS : ∀ t : ι₁ ⊕ ι₂, SubSigma (Sum.elim X₁ X₂ t) := Sum.rec Dt₁ Dt₂
  let πS : ∀ t : ι₁ ⊕ ι₂, Z → Sum.elim X₁ X₂ t := Sum.rec π₁ π₂
  have hπS : ∀ t, MeasurePreserving (πS t) lam (μS t) := Sum.rec hπ₁ hπ₂
  have hF_eq : F.ms = (D.sup (SubSigma.iSup fun t : ι₁ ⊕ ι₂ =>
      SubSigma.comap (πS t) (hπS t).measurable (SubSigma.top (Sum.elim X₁ X₂ t)))).ms := by
    change (D.ms ⊔ ⨆ t : ι₁, (SubSigma.comap (π₁ t) _ (SubSigma.top _)).ms) ⊔
        (⨆ t : ι₂, (SubSigma.comap (π₂ t) _ (SubSigma.top _)).ms) =
      D.ms ⊔ ⨆ t : ι₁ ⊕ ι₂, (SubSigma.comap (πS t) _ (SubSigma.top _)).ms
    rw [sup_assoc]
    congr 1
    refine le_antisymm ?_ ?_
    · refine sup_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
      · exact le_iSup (fun s : ι₁ ⊕ ι₂ => (SubSigma.comap (πS s) (hπS s).measurable (SubSigma.top _)).ms)
          (Sum.inl t)
      · exact le_iSup (fun s : ι₁ ⊕ ι₂ => (SubSigma.comap (πS s) (hπS s).measurable (SubSigma.top _)).ms)
          (Sum.inr t)
    · refine iSup_le fun t => ?_
      cases t with
      | inl a => exact (le_iSup (fun s : ι₁ => (SubSigma.comap (π₁ s) (hπ₁ s).measurable (SubSigma.top _)).ms) a).trans le_sup_left
      | inr b => exact (le_iSup (fun s : ι₂ => (SubSigma.comap (π₂ s) (hπ₂ s).measurable (SubSigma.top _)).ms) b).trans le_sup_right
  have hprod_c := @condExp_prod_complex_of_real Z mZ lam _ D (ι₁ ⊕ ι₂) _ _
    (Sum.elim X₁ X₂) mS μS probS DtS πS hπS fun φ hφ => by
    have h1 := hprod (fun t => φ (Sum.inl t)) (fun t => φ (Sum.inr t))
      (fun t => hφ (Sum.inl t)) (fun t => hφ (Sum.inr t))
    have hL : (fun z => ∏ t : ι₁ ⊕ ι₂, φ t (πS t z)) =
        fun z => (∏ t : ι₁, φ (Sum.inl t) (π₁ t z)) * (∏ t : ι₂, φ (Sum.inr t) (π₂ t z)) :=
      funext fun z => Fintype.prod_sum_type _
    have hR : (fun z => ∏ t : ι₁ ⊕ ι₂, ((μS t)[φ t | (DtS t).ms]) (πS t z)) =
        fun z => (∏ t : ι₁, ((μ₁ t)[φ (Sum.inl t) | (Dt₁ t).ms]) (π₁ t z)) *
          (∏ t : ι₂, ((μ₂ t)[φ (Sum.inr t) | (Dt₂ t).ms]) (π₂ t z)) :=
      funext fun z => Fintype.prod_sum_type _
    rw [hL, hR]; exact h1
  have hrwm := @rwm_of_cond_prod hPub Z mZ _ lam _ R hR D hD (ι₁ ⊕ ι₂) _ _
    (Sum.elim X₁ X₂) mS stdS μS probS TS
    (fun t => by cases t with | inl a => exact hT₁ a | inr b => exact hT₂ b)
    DtS (fun t => by cases t with | inl a => exact hRWM₁ a | inr b => exact hRWM₂ b)
    πS hπS (fun t z => by cases t with | inl a => exact hπ₁_eq a z | inr b => exact hπ₂_eq b z)
    (fun t => by cases t with | inl a => exact hDt₁_le a | inr b => exact hDt₂_le b)
    hprod_c
  rw [hF_eq] at hHF
  exact hrwm H hH2 hHF hHinv

/-- Real-valued version of `orbit_condExp_prod`. -/
theorem orbit_condExp_prod_real (O : OrbitSpace)
    (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (hDW_cond : ∀ (ψ : O.Space → ℂ), Measurable[(orbitDW O DWc).ms] ψ → MemLp ψ ⊤ mW →
      ∀ (φ : ∀ r : Fin O.r, O.K r → ℂ),
        (∀ r, Measurable (φ r) ∧ MemLp (φ r) ⊤ (mW.map (fun w : O.Space => w r))) →
        ∫ w, ψ w * (∏ r : Fin O.r, φ r (w r)) ∂mW =
        ∫ w, ψ w * (∏ r : Fin O.r,
          ((mW.map (fun w' : O.Space => w' r))[φ r | (DWc r).ms]) (w r)) ∂mW)
    (φW : ∀ r : Fin O.r, O.K r → ℝ) (hφW : ∀ r, Measurable (φW r) ∧ ∀ x, |φW r x| ≤ 1) :
    mW[fun w => ∏ r : Fin O.r, φW r (w r) | (orbitDW O DWc).ms] =ᵐ[mW]
      fun w => ∏ r : Fin O.r, ((mW.map (fun w' => w' r))[φW r | (DWc r).ms]) (w r) := by
  haveI : ∀ r : Fin O.r, IsProbabilityMeasure (mW.map (fun w : O.Space => w r)) := fun r =>
    isProb_map (measurable_pi_apply r)
  have hc := orbit_condExp_prod O mW DWc hDW_cond (fun r x => (φW r x : ℂ))
    (fun r => ⟨Complex.continuous_ofReal.measurable.comp (hφW r).1,
      fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hφW r).2 x⟩)
  have hl := condExp_ofReal_eq mW (orbitDW O DWc) (fun w => ∏ r : Fin O.r, φW r (w r))
    (wdr_integrable_of_abs_le mW _
      (Finset.measurable_fun_prod _ fun r _ => (hφW r).1.comp (measurable_pi_apply r)) 1
      (fun w => by simpa using (abs_prod_le_pow Finset.univ (fun r => φW r (w r)) 1 le_rfl (fun r => (hφW r).2 _))))
  have hr : ∀ r : Fin O.r, ∀ᵐ w ∂mW,
      ((mW.map (fun w' => w' r))[fun x => (φW r x : ℂ) | (DWc r).ms]) (w r) =
        (((mW.map (fun w' => w' r))[φW r | (DWc r).ms]) (w r) : ℂ) := fun r => by
    have hmp : MeasurePreserving (fun w : O.Space => w r) mW (mW.map (fun w => w r)) :=
      ⟨measurable_pi_apply r, rfl⟩
    exact hmp.quasiMeasurePreserving.ae (p := fun x =>
      ((mW.map (fun w' => w' r))[fun u => (φW r u : ℂ) | (DWc r).ms]) x =
        (((mW.map (fun w' => w' r))[φW r | (DWc r).ms]) x : ℂ))
      (condExp_ofReal_eq _ (DWc r) (φW r)
        (wdr_integrable_of_abs_le _ _ (hφW r).1 1 (hφW r).2))
  filter_upwards [hc, hl, ae_all_iff.mpr hr] with w hcw hlw hrw
  have hEq : (((mW[fun w' => ∏ r : Fin O.r, φW r (w' r) | (orbitDW O DWc).ms]) w : ℝ) : ℂ) =
      (((∏ r : Fin O.r, ((mW.map (fun w' => w' r))[φW r | (DWc r).ms]) (w r)) : ℝ) : ℂ) := by
    rw [← hlw]
    have hprodC : (fun w' : O.Space => ((∏ r : Fin O.r, φW r (w' r) : ℝ) : ℂ)) =
        fun w' => ∏ r : Fin O.r, (φW r (w' r) : ℂ) := funext fun w' => Complex.ofReal_prod _ _
    rw [hprodC, hcw, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun r _ => hrw r
  exact Complex.ofReal_injective hEq

/-- Step 1 of Lemma 3.5(1): conditional expectation of `F(W) * H(y_i)` given `PW ⊔ Pi`. -/
private theorem lem_3_5_part1_base
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (A : AuxSystem) {K : ℕ}
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (hWslot : ∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
      Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m))
    (i : Fin K)
    (F' : O.Space → ℝ) (hF' : Measurable F') (MF' : ℝ) (hMF' : ∀ w, |F' w| ≤ MF')
    (H' : A.Y → ℝ) (hH' : Measurable H') (MH' : ℝ) (hMH' : ∀ y, |H' y| ≤ MH') :
    lam[fun p : O.Space × (Fin K → A.Y) => F' p.1 * H' (p.2 i) |
      ((SubSigma.comap Prod.fst measurable_fst (orbitDW O DWc)).sup
        (SubSigma.comap (fun p : O.Space × (Fin K → A.Y) => p.2 i)
          ((measurable_pi_apply i).comp measurable_snd) A.P)).ms] =ᵐ[lam]
      fun p => (mW[F' | (orbitDW O DWc).ms]) p.1 * (A.m[H' | A.P.ms]) (p.2 i) := by
  let Ω := O.Space × (Fin K → A.Y)
  let DW := orbitDW O DWc
  let PW : SubSigma Ω := SubSigma.comap Prod.fst measurable_fst DW
  let Pi : SubSigma Ω := SubSigma.comap (fun p : Ω => p.2 i)
    ((measurable_pi_apply i).comp measurable_snd) A.P
  have hmp_W : MeasurePreserving (Prod.fst : Ω → O.Space) lam mW := ⟨measurable_fst, hmW⟩
  have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
    ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
  have hMF'0 : 0 ≤ MF' := (abs_nonneg _).trans (hMF' (O.point 0))
  have hMH'0 : 0 ≤ MH' := (abs_nonneg _).trans (hMH' (Classical.choice (nonempty_of_isProb A.m)))
  have hF'_int : Integrable F' mW := wdr_integrable_of_abs_le mW F' hF' MF' hMF'
  have hH'_int : Integrable H' A.m := wdr_integrable_of_abs_le A.m H' hH' MH' hMH'
  have hceF_b := condExp_abs_le_ae mW DW F' hF' MF' hMF'
  have hceH_b := condExp_abs_le_ae A.m A.P H' hH' MH' hMH'
  let cF : O.Space → ℝ := fun w => max (-MF') (min MF' (mW[F' | DW.ms] w))
  let cH : A.Y → ℝ := fun y => max (-MH') (min MH' (A.m[H' | A.P.ms] y))
  have hcF_ae : cF =ᵐ[mW] mW[F' | DW.ms] := by
    filter_upwards [hceF_b] with w hw
    have hle := abs_le.mp hw
    simp [cF, min_eq_right hle.2, max_eq_right hle.1]
  have hcH_ae : cH =ᵐ[A.m] A.m[H' | A.P.ms] := by
    filter_upwards [hceH_b] with y hy
    have hle := abs_le.mp hy
    simp [cH, min_eq_right hle.2, max_eq_right hle.1]
  have hcF_m : Measurable[DW.ms] cF :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcH_m : Measurable[A.P.ms] cH :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have h1 : lam[fun p : Ω => F' p.1 * H' (p.2 i) | (PW.sup Pi).ms] =ᵐ[lam] fun p => cF p.1 * cH (p.2 i) := by
    refine condExp_sup_eq_of_rect lam PW Pi _ _
      (wdr_integrable_of_abs_le lam _ ((hF'.comp measurable_fst).mul
        (hH'.comp ((measurable_pi_apply i).comp measurable_snd))) (MF' * MH') fun p => by
          rw [abs_mul]; exact mul_le_mul (hMF' _) (hMH' _) (abs_nonneg _) hMF'0)
      (wdr_integrable_of_abs_le lam _ (((hcF_m.mono DW.le le_rfl).comp measurable_fst).mul
        ((hcH_m.mono A.P.le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd))) (MF' * MH')
        fun p => by
          rw [abs_mul]; exact mul_le_mul (abs_clamp_le _ _ hMF'0) (abs_clamp_le _ _ hMH'0)
            (abs_nonneg _) hMF'0)
      (((hcF_m.comp (comap_measurable _)).mono le_sup_left le_rfl).mul
        ((hcH_m.comp (comap_measurable _)).mono le_sup_right le_rfl)).stronglyMeasurable.aestronglyMeasurable
      ?_
    rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    have hA₁_amb : MeasurableSet A₁ := DW.le _ hA₁
    have hA₂_amb : MeasurableSet A₂ := A.P.le _ hA₂
    have hset_amb : MeasurableSet (Prod.fst ⁻¹' A₁ ∩ (fun p : Ω => p.2 i) ⁻¹' A₂) :=
      (measurable_fst hA₁_amb).inter (((measurable_pi_apply i).comp measurable_snd) hA₂_amb)
    have hind1 : (Prod.fst ⁻¹' A₁ ∩ (fun p : Ω => p.2 i) ⁻¹' A₂).indicator
        (fun p : Ω => F' p.1 * H' (p.2 i)) =
        fun p => (A₁.indicator F') p.1 * (A₂.indicator H') (p.2 i) := by
      ext p; by_cases h1 : p.1 ∈ A₁ <;> by_cases h2 : p.2 i ∈ A₂ <;> simp [h1, h2]
    have hind2 : (Prod.fst ⁻¹' A₁ ∩ (fun p : Ω => p.2 i) ⁻¹' A₂).indicator
        (fun p : Ω => cF p.1 * cH (p.2 i)) =
        fun p => (A₁.indicator cF) p.1 * (A₂.indicator cH) (p.2 i) := by
      ext p; by_cases h1 : p.1 ∈ A₁ <;> by_cases h2 : p.2 i ∈ A₂ <;> simp [h1, h2]
    rw [← integral_indicator hset_amb, ← integral_indicator hset_amb, hind1, hind2,
      selected_W_slot_mul A.m lam mW hmW hslot hWslot i _ (hF'.indicator hA₁_amb) MF'
        (fun w => by by_cases hw : w ∈ A₁ <;> simp [hw, hMF', hMF'0])
        _ (hH'.indicator hA₂_amb) MH'
        (fun y => by by_cases hy : y ∈ A₂ <;> simp [hy, hMH', hMH'0]),
      selected_W_slot_mul A.m lam mW hmW hslot hWslot i _ ((hcF_m.mono DW.le le_rfl).indicator hA₁_amb)
        MF' (fun w => by
          by_cases hw : w ∈ A₁
          · rw [Set.indicator_of_mem hw]; exact abs_clamp_le _ _ hMF'0
          · rw [Set.indicator_of_notMem hw, abs_zero]; exact hMF'0)
        _ ((hcH_m.mono A.P.le le_rfl).indicator hA₂_amb) MH'
        (fun y => by
          by_cases hy : y ∈ A₂
          · rw [Set.indicator_of_mem hy]; exact abs_clamp_le _ _ hMH'0
          · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMH'0),
      integral_indicator hA₁_amb, integral_indicator hA₂_amb,
      integral_indicator hA₁_amb, integral_indicator hA₂_amb]
    rw [setIntegral_congr_ae hA₁_amb (hcF_ae.mono fun w hw _ => hw),
      setIntegral_congr_ae hA₂_amb (hcH_ae.mono fun y hy _ => hy),
      setIntegral_condExp DW.le hF'_int hA₁, setIntegral_condExp A.P.le hH'_int hA₂]
  filter_upwards [h1, hmp_W.quasiMeasurePreserving.ae_eq_comp hcF_ae,
    hmp_i.quasiMeasurePreserving.ae_eq_comp hcH_ae] with p hp hFae hHae
  have hFae' : cF p.1 = mW[F' | DW.ms] p.1 := hFae
  have hHae' : cH (p.2 i) = A.m[H' | A.P.ms] (p.2 i) := hHae
  rw [hp]; change cF p.1 * cH (p.2 i) = _; rw [hFae', hHae']

/-- Step 2 of Lemma 3.5(1): RWM of `(W, ξ_e(y_i))` over `PW ⊔ Pi`, abstracted from
`MetricSpace`/`CompactSpace` and `Measure.map` so kernel checking is instant. -/
private theorem lem_3_5_part1_rwm_gen
    (hPub : PublishedInputs)
    {rW : ℕ} (KW : Fin rW → Type) [∀ r, MeasurableSpace (KW r)] [∀ r, StandardBorelSpace (KW r)]
    (UW : ∀ r, KW r ≃ᵐ KW r)
    (mW : Measure (∀ r, KW r)) [IsProbabilityMeasure mW]
    (μW : ∀ r : Fin rW, Measure (KW r)) [∀ r, IsProbabilityMeasure (μW r)]
    (hμW : ∀ r : Fin rW, mW.map (fun w => w r) = μW r)
    (DWc : ∀ r : Fin rW, SubSigma (KW r))
    (hDW_inv : IsInvFactor (MeasurableEquiv.piCongrRight UW)
      (SubSigma.iSup fun r : Fin rW => SubSigma.comap (fun w : ∀ r, KW r => w r) (measurable_pi_apply r) (DWc r)))
    (hDWc_mp : ∀ r : Fin rW, MeasurePreserving (UW r) (μW r) (μW r))
    (hDWc_rwm : ∀ r : Fin rW, IsRelativelyWeaklyMixing (μW r) (UW r) (DWc r))
    (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ) (hb0 : ∀ i, b i ≠ 0)
    (lam : Measure ((∀ r, KW r) × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving
      ((MeasurableEquiv.piCongrRight UW).prodCongr (MeasurableEquiv.piCongrRight fun l => intIterEquiv A.S (b l)))
      lam lam)
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (i : Fin K) (e : Bool)
    (hprod_ap : ∀ (φW : ∀ r : Fin rW, KW r → ℝ) (φS : ∀ s : A.roleIdx e, A.X (A.roleγ e s) → ℝ),
      (∀ r, Measurable (φW r) ∧ ∀ x, |φW r x| ≤ 1) →
      (∀ s, Measurable (φS s) ∧ ∀ x, |φS s x| ≤ 1) →
      lam[fun p : (∀ r, KW r) × (Fin K → A.Y) =>
          (∏ r : Fin rW, φW r (p.1 r)) * (∏ s : A.roleIdx e, φS s (A.x (A.roleγ e s) (p.2 i))) |
        ((SubSigma.comap Prod.fst measurable_fst
          (SubSigma.iSup fun r : Fin rW => SubSigma.comap (fun w : ∀ r, KW r => w r) (measurable_pi_apply r) (DWc r))).sup
          (SubSigma.comap (fun p : (∀ r, KW r) × (Fin K → A.Y) => p.2 i)
            ((measurable_pi_apply i).comp measurable_snd) A.P)).ms] =ᵐ[lam]
        fun p => (∏ r : Fin rW, ((μW r)[φW r | (DWc r).ms]) (p.1 r)) *
          (∏ s : A.roleIdx e, ((A.μ (A.roleγ e s))[φS s | (A.D (A.roleγ e s)).ms]) (A.x (A.roleγ e s) (p.2 i)))) :
    let Ω := (∀ r, KW r) × (Fin K → A.Y)
    let R := (MeasurableEquiv.piCongrRight UW).prodCongr
      (MeasurableEquiv.piCongrRight fun l => intIterEquiv A.S (b l))
    let DW : SubSigma (∀ r, KW r) :=
      SubSigma.iSup fun r : Fin rW => SubSigma.comap (fun w : ∀ r, KW r => w r) (measurable_pi_apply r) (DWc r)
    let D₀ : SubSigma Ω := (SubSigma.comap Prod.fst measurable_fst DW).sup
      (SubSigma.comap (fun p : Ω => p.2 i) ((measurable_pi_apply i).comp measurable_snd) A.P)
    let Ftot : SubSigma Ω :=
      (D₀.sup (SubSigma.iSup fun r : Fin rW =>
        SubSigma.comap (fun p : Ω => p.1 r) ((measurable_pi_apply r).comp measurable_fst) (SubSigma.top (KW r)))).sup
      (SubSigma.iSup fun s : A.roleIdx e =>
        SubSigma.comap (fun p : Ω => A.x (A.roleγ e s) (p.2 i))
          ((A.hx_mp (A.roleγ e s)).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
          (SubSigma.top (A.X (A.roleγ e s))))
    ∀ H : Ω × Ω → ℂ, MemLp H 2 (relIndepSquare lam D₀.ms D₀.le) →
      AEStronglyMeasurable[Ftot.ms.prod Ftot.ms] H (relIndepSquare lam D₀.ms D₀.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D₀.ms D₀.le] H →
      ∃ g : Ω → ℂ, Measurable[D₀.ms] g ∧ H =ᵐ[relIndepSquare lam D₀.ms D₀.le] (fun p => g p.1) := by
  intro Ω R DW D₀ Ftot H hH2 hHF hHinv
  have hmp_W : MeasurePreserving (Prod.fst : Ω → ∀ r, KW r) lam mW := ⟨measurable_fst, hmW⟩
  have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
    ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
  have hD₀_inv : IsInvFactor R D₀ :=
    wdr_isInvFactor_sup R (isInvFactor_comap Prod.fst measurable_fst (fun _ => rfl) hDW_inv)
      (isInvFactor_comap (fun p : Ω => p.2 i) ((measurable_pi_apply i).comp measurable_snd)
        (fun _ => rfl) (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) (b i)))
  have hRWM_γ : ∀ γ : Fin (A.p + 1),
      IsRelativelyWeaklyMixing (A.μ γ) (intIterEquiv (A.T γ) (A.q γ * b i)) (A.D γ) := fun γ =>
    (hPub.ghwxz26_rwm_power (A.X γ) (A.μ γ) (A.T γ) (A.hT_erg γ).toMeasurePreserving (A.D γ)
      (A.hD_max γ).2.1).1 (A.hD_max γ).2 (A.q γ * b i) (mul_ne_zero (A.hq γ) (hb0 i))
  have hmp_W_r : ∀ r : Fin rW, MeasurePreserving (fun p : Ω => p.1 r) lam (μW r) :=
    fun r => (⟨measurable_pi_apply r, hμW r⟩ : MeasurePreserving _ mW (μW r)).comp hmp_W
  have hmp_S_s : ∀ s : A.roleIdx e, MeasurePreserving (fun p : Ω => A.x (A.roleγ e s) (p.2 i)) lam
      (A.μ (A.roleγ e s)) := fun s => (A.hx_mp (A.roleγ e s)).comp hmp_i
  have hrwm := rwm_of_cond_prod_sum hPub lam R hR D₀ hD₀_inv
    KW μW UW hDWc_mp DWc hDWc_rwm
    (fun r p => p.1 r) hmp_W_r (fun _ _ => rfl)
    (fun r => by
      have h1 : (SubSigma.comap (fun p : Ω => p.1 r) (hmp_W_r r).measurable (DWc r)).ms =
          MeasurableSpace.comap Prod.fst
            (SubSigma.comap (fun w : ∀ r, KW r => w r) (measurable_pi_apply r) (DWc r)).ms := by
        simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
      rw [h1]
      exact (MeasurableSpace.comap_mono (le_iSup (fun r' : Fin rW =>
        (SubSigma.comap (fun w : ∀ r, KW r => w r') (measurable_pi_apply r') (DWc r')).ms) r)).trans
        le_sup_left)
    (fun s : A.roleIdx e => A.X (A.roleγ e s)) (fun s => A.μ (A.roleγ e s))
    (fun s => intIterEquiv (A.T (A.roleγ e s)) (A.q (A.roleγ e s) * b i))
    (fun s => measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _)
    (fun s => A.D (A.roleγ e s)) (fun s => hRWM_γ (A.roleγ e s))
    (fun s p => A.x (A.roleγ e s) (p.2 i)) hmp_S_s
    (fun s p => aux_x_intIter A (A.roleγ e s) (b i) (p.2 i))
    (fun s => by
      have h1 : (SubSigma.comap (fun p : Ω => A.x (A.roleγ e s) (p.2 i)) (hmp_S_s s).measurable
          (A.D (A.roleγ e s))).ms =
          MeasurableSpace.comap (fun p : Ω => p.2 i)
            (SubSigma.comap (A.x (A.roleγ e s)) (A.hx_mp _).measurable (A.D _)).ms := by
        simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
      rw [h1]
      exact (MeasurableSpace.comap_mono (A.hD_le_P (A.roleγ e s))).trans le_sup_right)
    hprod_ap
  exact hrwm H hH2 hHF hHinv

/-- **Lemma 3.5(1)**: Conditional one-slot law `L_lam(W, ξ_e(y_i) | P^*) = κ_W(D_W) ⊗ κ_e(P_i)`. -/
theorem lem_3_5_part1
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
    (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ) (hb0 : ∀ i, b i ≠ 0)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (hWslot : ∀ (F : C(O.Space, ℝ)) (i : Fin K) (H : A.Y → ℝ),
      Measurable H → (∃ M : ℝ, ∀ y, |H y| ≤ M) →
      ∫ p, F p.1 * H (p.2 i) ∂lam = (∫ w, F w ∂(lam.map Prod.fst)) * (∫ y, H y ∂A.m))
    (i : Fin K) (e : Bool)
    (F : O.Space → ℝ) (hF : Measurable F) (MF : ℝ) (hMF : ∀ w, |F w| ≤ MF)
    (H : A.Y → ℝ) (hH : Measurable[(A.roleSigma e).ms] H) (MH : ℝ) (hMH : ∀ y, |H y| ≤ MH) :
    lam[fun p => F p.1 * H (p.2 i) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => (mW[F | (orbitDW O DWc).ms]) p.1 * (A.m[H | A.P.ms]) (p.2 i) := by
  let Ω := O.Space × (Fin K → A.Y)
  let R := selectedShift O A.Y A.S b
  let D₀ : SubSigma Ω := (SubSigma.comap Prod.fst measurable_fst (orbitDW O DWc)).sup
    (SubSigma.comap (fun p : Ω => p.2 i) ((measurable_pi_apply i).comp measurable_snd) A.P)
  let Ftot : SubSigma Ω :=
    (D₀.sup (SubSigma.iSup fun r : Fin O.r =>
      SubSigma.comap (fun p : Ω => p.1 r) ((measurable_pi_apply r).comp measurable_fst) (SubSigma.top (O.K r)))).sup
    (SubSigma.iSup fun s : A.roleIdx e =>
      SubSigma.comap (fun p : Ω => A.x (A.roleγ e s) (p.2 i))
        ((A.hx_mp (A.roleγ e s)).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
        (SubSigma.top (A.X (A.roleγ e s))))
  have hPstar_dist : IsDistalFactor lam R (selPstar O DWc A K) :=
    selPstar_isDistalFactor O mW hmW_mp DWc (fun r => (hDWc r).2.1) A b lam hR hmW hslot
  have hDW_inv : IsInvFactor O.homeo.toMeasurableEquiv (orbitDW O DWc) :=
    isInvFactor_of_isDistalFactor (orbitDW_isDistalFactor O mW hmW_mp DWc fun r => (hDWc r).2.1)
  have hD₀_inv : IsInvFactor R D₀ :=
    wdr_isInvFactor_sup R (isInvFactor_comap Prod.fst measurable_fst (fun _ => rfl) hDW_inv)
      (isInvFactor_comap (fun p : Ω => p.2 i) ((measurable_pi_apply i).comp measurable_snd)
        (fun _ => rfl) (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) (b i)))
  have hD₀_le : D₀.ms ≤ (selPstar O DWc A K).ms :=
    sup_le le_sup_left ((le_iSup (fun j : Fin K =>
      (SubSigma.comap (fun p : Ω => p.2 j) ((measurable_pi_apply j).comp measurable_snd) A.P).ms) i).trans
      le_sup_right)
  have hPstar_over : IsDistalOver lam R D₀ (selPstar O DWc A K) :=
    isDistalOver_of_le_distal hR hD₀_inv hD₀_le hPstar_dist
  have hPstar_inv : IsInvFactor R (selPstar O DWc A K) := isInvFactor_of_isDistalFactor hPstar_dist
  have hFtot_rwm : ∀ H : Ω × Ω → ℂ, MemLp H 2 (relIndepSquare lam D₀.ms D₀.le) →
      AEStronglyMeasurable[Ftot.ms.prod Ftot.ms] H (relIndepSquare lam D₀.ms D₀.le) →
      (fun p => H (R p.1, R p.2)) =ᵐ[relIndepSquare lam D₀.ms D₀.le] H →
      ∃ g : Ω → ℂ, Measurable[D₀.ms] g ∧ H =ᵐ[relIndepSquare lam D₀.ms D₀.le] (fun p => g p.1) := by
    have hR_eq : ((MeasurableEquiv.piCongrRight fun r => O.coordStep r 1).prodCongr
        (MeasurableEquiv.piCongrRight fun l => intIterEquiv A.S (b l))) = R := by
      ext p r
      · change ((O.U r).toEquiv ^ (1 : ℤ)) (p.1 r) = O.U r (p.1 r)
        rw [zpow_one]; rfl
      · rfl
    have hDW_inv' : IsInvFactor (MeasurableEquiv.piCongrRight fun r => O.coordStep r 1) (orbitDW O DWc) := by
      have heq : MeasurableEquiv.piCongrRight (fun r => O.coordStep r 1) = O.homeo.toMeasurableEquiv := by
        ext w r; change ((O.U r).toEquiv ^ (1 : ℤ)) (w r) = O.U r (w r); rw [zpow_one]; rfl
      rw [heq]; exact hDW_inv
    have hmp_W : MeasurePreserving (Prod.fst : Ω → O.Space) lam mW := ⟨measurable_fst, hmW⟩
    have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
      ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
    let μW : ∀ r : Fin O.r, Measure (O.K r) := fun r => mW.map (fun w => w r)
    haveI : ∀ r : Fin O.r, IsProbabilityMeasure (μW r) := fun r =>
      isProb_map (measurable_pi_apply r)
    have hprod_ap : ∀ (φW : ∀ r : Fin O.r, O.K r → ℝ) (φS : ∀ s : A.roleIdx e, A.X (A.roleγ e s) → ℝ),
        (∀ r, Measurable (φW r) ∧ ∀ x, |φW r x| ≤ 1) →
        (∀ s, Measurable (φS s) ∧ ∀ x, |φS s x| ≤ 1) →
        lam[fun p : Ω => (∏ r : Fin O.r, φW r (p.1 r)) * (∏ s : A.roleIdx e, φS s (A.x (A.roleγ e s) (p.2 i))) | D₀.ms] =ᵐ[lam]
          fun p => (∏ r : Fin O.r, ((μW r)[φW r | (DWc r).ms]) (p.1 r)) *
            (∏ s : A.roleIdx e, ((A.μ (A.roleγ e s))[φS s | (A.D (A.roleγ e s)).ms]) (A.x (A.roleγ e s) (p.2 i))) := by
      intro φW φS hφW hφS
      have hbase_ap := lem_3_5_part1_base O mW DWc A lam hmW hslot hWslot i
        (fun w => ∏ r : Fin O.r, φW r (w r))
        (Finset.measurable_fun_prod _ fun r _ => (hφW r).1.comp (measurable_pi_apply r)) 1
        (fun w => by simpa using (abs_prod_le_pow Finset.univ (fun r => φW r (w r)) 1 le_rfl (fun r => (hφW r).2 _)))
        (fun y => ∏ s : A.roleIdx e, φS s (A.x (A.roleγ e s) y))
        (Finset.measurable_fun_prod _ fun s _ => (hφS s).1.comp (A.hx_mp _).measurable) 1
        (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun s => φS s (A.x (A.roleγ e s) y)) 1
          le_rfl (fun s => (hφS s).2 _)))
      have hW_ce := orbit_condExp_prod_real O mW DWc hDW_cond φW hφW
      have hS_ce := aux_hlaw_role A e φS hφS
      filter_upwards [hbase_ap, hmp_W.quasiMeasurePreserving.ae_eq_comp hW_ce,
        hmp_i.quasiMeasurePreserving.ae_eq_comp hS_ce] with p hbp hWp hSp
      have hWp' : mW[fun w => ∏ r : Fin O.r, φW r (w r) | (orbitDW O DWc).ms] p.1 =
          ∏ r : Fin O.r, ((μW r)[φW r | (DWc r).ms]) (p.1 r) := hWp
      have hSp' : A.m[fun y => ∏ s : A.roleIdx e, φS s (A.x (A.roleγ e s) y) | A.P.ms] (p.2 i) =
          ∏ s : A.roleIdx e, ((A.μ (A.roleγ e s))[φS s | (A.D (A.roleγ e s)).ms])
            (A.x (A.roleγ e s) (p.2 i)) := hSp
      exact hbp.trans (by rw [hWp', hSp'])
    have hgen := lem_3_5_part1_rwm_gen hPub O.K (fun r => O.coordStep r 1) mW
      μW (fun _ => rfl) DWc hDW_inv'
      (fun r => (hDWc r).1.toMeasurePreserving) (fun r => (hDWc r).2.2) A b hb0 lam
      (by rw [hR_eq]; exact hR) hmW hslot i e hprod_ap
    rw [hR_eq] at hgen
    exact hgen
  have hFtot_inv : IsInvFactor R Ftot :=
    wdr_isInvFactor_sup R (wdr_isInvFactor_sup R hD₀_inv (wdr_isInvFactor_iSup R fun r =>
      isInvFactor_comap (fun p : Ω => p.1 r) ((measurable_pi_apply r).comp measurable_fst)
        (fun p => by
          change (O.U r) (p.1 r) = ((O.U r).toEquiv ^ (1 : ℤ)) (p.1 r)
          rw [zpow_one]; rfl)
        (wdr_isInvFactor_top (O.coordStep r 1))))
      (wdr_isInvFactor_iSup R fun s =>
        isInvFactor_comap (fun p : Ω => A.x (A.roleγ e s) (p.2 i))
          ((A.hx_mp (A.roleγ e s)).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
          (fun p => aux_x_intIter A (A.roleγ e s) (b i) (p.2 i))
          (wdr_isInvFactor_top (intIterEquiv (A.T (A.roleγ e s)) (A.q (A.roleγ e s) * b i))))
  have hF_le : (SubSigma.comap Prod.fst measurable_fst (SubSigma.top O.Space)).ms ≤ Ftot.ms := by
    have hpi_top : (inferInstance : MeasurableSpace O.Space) =
        ⨆ r : Fin O.r, MeasurableSpace.comap (fun w : O.Space => w r) inferInstance := rfl
    change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace O.Space) ≤ Ftot.ms
    rw [hpi_top, MeasurableSpace.comap_iSup]
    refine iSup_le fun r => ?_
    have hstep : MeasurableSpace.comap Prod.fst
        (MeasurableSpace.comap (fun w : O.Space => w r) inferInstance) =
        (SubSigma.comap (fun p : Ω => p.1 r) ((measurable_pi_apply r).comp measurable_fst) (SubSigma.top (O.K r))).ms := by
      simp only [SubSigma.comap, SubSigma.top, MeasurableSpace.comap_comp]; rfl
    rw [hstep]
    exact ((le_iSup (fun r' : Fin O.r =>
      (SubSigma.comap (fun p : Ω => p.1 r') ((measurable_pi_apply r').comp measurable_fst) (SubSigma.top (O.K r'))).ms) r).trans
      le_sup_right).trans le_sup_left
  have hH_le : (SubSigma.comap (fun p : Ω => p.2 i)
      ((measurable_pi_apply i).comp measurable_snd) (A.roleSigma e)).ms ≤ Ftot.ms := by
    change MeasurableSpace.comap (fun p : Ω => p.2 i) (A.roleSigma e).ms ≤ Ftot.ms
    rw [aux_roleSigma_eq_iSup A e]
    change MeasurableSpace.comap (fun p : Ω => p.2 i)
      (A.P.ms ⊔ ⨆ s : A.roleIdx e, MeasurableSpace.comap (A.x (A.roleγ e s)) inferInstance) ≤ Ftot.ms
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
    refine sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (iSup_le fun s => ?_)
    have hstep : MeasurableSpace.comap (fun p : Ω => p.2 i)
        (MeasurableSpace.comap (A.x (A.roleγ e s)) inferInstance) =
        (SubSigma.comap (fun p : Ω => A.x (A.roleγ e s) (p.2 i))
          ((A.hx_mp (A.roleγ e s)).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
          (SubSigma.top (A.X (A.roleγ e s)))).ms := by
      simp only [SubSigma.comap, SubSigma.top, MeasurableSpace.comap_comp]; rfl
    rw [hstep]
    exact (le_iSup (fun s' : A.roleIdx e =>
      (SubSigma.comap (fun p : Ω => A.x (A.roleγ e s') (p.2 i))
        ((A.hx_mp (A.roleγ e s')).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
        (SubSigma.top (A.X (A.roleγ e s')))).ms) s).trans le_sup_right
  have hFH_Ftot : Measurable[Ftot.ms] (fun p : Ω => ((F p.1 * H (p.2 i) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((hF.comp (comap_measurable _)).mono hF_le le_rfl).mul
        ((hH.comp (comap_measurable _)).mono hH_le le_rfl))
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF (O.point 0))
  have hMH0 : 0 ≤ MH := (abs_nonneg _).trans (hMH (Classical.choice (nonempty_of_isProb A.m)))
  have hdisj := hPub.ghwxz26_rwm_disjoint Ω lam R hR Ftot D₀ (selPstar O DWc A K) hFtot_inv hD₀_inv hPstar_inv
    (le_sup_left.trans le_sup_left) hD₀_le hFtot_rwm hPstar_over
    (fun p : Ω => ((F p.1 * H (p.2 i) : ℝ) : ℂ))
    hFH_Ftot.stronglyMeasurable.aestronglyMeasurable
    (memLp_top_of_bound (hFH_Ftot.mono Ftot.le le_rfl).aestronglyMeasurable (MF * MH)
      (ae_of_all _ fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMF _) (hMH _) (abs_nonneg _) hMF0))
  have hFH_int : Integrable (fun p : Ω => F p.1 * H (p.2 i)) lam :=
    wdr_integrable_of_abs_le lam _ ((hF.comp measurable_fst).mul
      ((hH.mono (A.roleSigma e).le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)))
      (MF * MH) fun p => by rw [abs_mul]; exact mul_le_mul (hMF _) (hMH _) (abs_nonneg _) hMF0
  have hPstar_R := condExp_ofReal_eq lam (selPstar O DWc A K) (fun p => F p.1 * H (p.2 i)) hFH_int
  have hD₀_R := condExp_ofReal_eq lam D₀ (fun p => F p.1 * H (p.2 i)) hFH_int
  have hb := lem_3_5_part1_base O mW DWc A lam hmW hslot hWslot i F hF MF hMF H
    (hH.mono (A.roleSigma e).le le_rfl) MH hMH
  filter_upwards [hdisj, hPstar_R, hD₀_R, hb] with p hdp hpr hdr hbp
  have hEq : ((lam[fun p' => F p'.1 * H (p'.2 i) | (selPstar O DWc A K).ms] p : ℝ) : ℂ) =
      ((lam[fun p' => F p'.1 * H (p'.2 i) | D₀.ms] p : ℝ) : ℂ) := by
    rw [← hpr, ← hdr, hdp]
  exact (Complex.ofReal_injective hEq).trans hbp

set_option maxHeartbeats 800000 in
/-- **Lemma 3.5(2)**: Conditional two-slot law `L_lam(ξ_{ei}(y_i), ξ_{ej}(y_j) | P^*) = κ_{ei}(P_i) ⊗ κ_{ej}(P_j)`. -/
theorem lem_3_5_part2
    (hPub : PublishedInputs)
    (O : OrbitSpace) (mW : Measure O.Space) [IsProbabilityMeasure mW]
    (hmW_mp : MeasurePreserving O.homeo.toMeasurableEquiv mW mW)
    (DWc : ∀ r : Fin O.r, SubSigma (O.K r))
    (hDWc : ∀ r : Fin O.r,
      let μr := mW.map (fun w => w r)
      haveI : IsProbabilityMeasure μr := isProb_map (measurable_pi_apply r)
      Ergodic (O.coordStep r 1) μr ∧ IsDistalFactor μr (O.coordStep r 1) (DWc r) ∧
        IsRelativelyWeaklyMixing μr (O.coordStep r 1) (DWc r))
    (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ) (hb : Function.Injective b) (hb0 : ∀ i, b i ≠ 0)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (hR : MeasurePreserving (selectedShift O A.Y A.S b) lam lam)
    (hmW : lam.map Prod.fst = mW) (hslot : ∀ i : Fin K, lam.map (fun p => p.2 i) = A.m)
    (htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
      Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
      Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
        ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
          ∂A.m)
    (i j : Fin K) (hij : i ≠ j) (ei ej : Bool)
    (Hi : A.Y → ℝ) (hHi : Measurable[(A.roleSigma ei).ms] Hi) (Mi : ℝ) (hMi : ∀ y, |Hi y| ≤ Mi)
    (Hj : A.Y → ℝ) (hHj : Measurable[(A.roleSigma ej).ms] Hj) (Mj : ℝ) (hMj : ∀ y, |Hj y| ≤ Mj) :
    lam[fun p => Hi (p.2 i) * Hj (p.2 j) | (selPstar O DWc A K).ms] =ᵐ[lam]
      fun p => (A.m[Hi | A.P.ms]) (p.2 i) * (A.m[Hj | A.P.ms]) (p.2 j) := by
  let Ω := O.Space × (Fin K → A.Y)
  let R := selectedShift O A.Y A.S b
  let Pi : SubSigma Ω := SubSigma.comap (fun p : Ω => p.2 i)
    ((measurable_pi_apply i).comp measurable_snd) A.P
  let Pj : SubSigma Ω := SubSigma.comap (fun p : Ω => p.2 j)
    ((measurable_pi_apply j).comp measurable_snd) A.P
  let D₀ : SubSigma Ω := Pi.sup Pj
  let Pstar := selPstar O DWc A K
  have hmp_i : MeasurePreserving (fun p : Ω => p.2 i) lam A.m :=
    ⟨(measurable_pi_apply i).comp measurable_snd, hslot i⟩
  have hmp_j : MeasurePreserving (fun p : Ω => p.2 j) lam A.m :=
    ⟨(measurable_pi_apply j).comp measurable_snd, hslot j⟩
  have hdiff_ne : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hb h).symm)
  have hdiff_ne' : b i - b j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hb h))
  -- Step 1: Conditional expectation given `D₀ = Pi ⊔ Pj` via two-slot formula (3.6) + RWM.
  have hbase : ∀ (Hi' : A.Y → ℝ) (hHi' : Measurable[(A.roleSigma ei).ms] Hi') (Mi' : ℝ)
      (hMi' : ∀ y, |Hi' y| ≤ Mi')
      (Hj' : A.Y → ℝ) (hHj' : Measurable[(A.roleSigma ej).ms] Hj') (Mj' : ℝ)
      (hMj' : ∀ y, |Hj' y| ≤ Mj'),
      lam[fun p : Ω => Hi' (p.2 i) * Hj' (p.2 j) | D₀.ms] =ᵐ[lam]
        fun p => (A.m[Hi' | A.P.ms]) (p.2 i) * (A.m[Hj' | A.P.ms]) (p.2 j) := by
    intro Hi' hHi' Mi' hMi' Hj' hHj' Mj' hMj'
    have hMi'0 : 0 ≤ Mi' := (abs_nonneg _).trans (hMi' (Classical.choice (nonempty_of_isProb A.m)))
    have hMj'0 : 0 ≤ Mj' := (abs_nonneg _).trans (hMj' (Classical.choice (nonempty_of_isProb A.m)))
    have hHi'_amb : Measurable Hi' := hHi'.mono (A.roleSigma ei).le le_rfl
    have hHj'_amb : Measurable Hj' := hHj'.mono (A.roleSigma ej).le le_rfl
    have hHi'_int : Integrable Hi' A.m := wdr_integrable_of_abs_le A.m Hi' hHi'_amb Mi' hMi'
    have hHj'_int : Integrable Hj' A.m := wdr_integrable_of_abs_le A.m Hj' hHj'_amb Mj' hMj'
    have hceHi_b := condExp_abs_le_ae A.m A.P Hi' hHi'_amb Mi' hMi'
    have hceHj_b := condExp_abs_le_ae A.m A.P Hj' hHj'_amb Mj' hMj'
    let cHi : A.Y → ℝ := fun y => max (-Mi') (min Mi' (A.m[Hi' | A.P.ms] y))
    let cHj : A.Y → ℝ := fun y => max (-Mj') (min Mj' (A.m[Hj' | A.P.ms] y))
    have hcHi_ae : cHi =ᵐ[A.m] A.m[Hi' | A.P.ms] := by
      filter_upwards [hceHi_b] with y hy
      have hle := abs_le.mp hy
      simp [cHi, min_eq_right hle.2, max_eq_right hle.1]
    have hcHj_ae : cHj =ᵐ[A.m] A.m[Hj' | A.P.ms] := by
      filter_upwards [hceHj_b] with y hy
      have hle := abs_le.mp hy
      simp [cHj, min_eq_right hle.2, max_eq_right hle.1]
    have hcHi_m : Measurable[A.P.ms] cHi :=
      measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
    have hcHj_m : Measurable[A.P.ms] cHj :=
      measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
    have h1 : lam[fun p : Ω => Hi' (p.2 i) * Hj' (p.2 j) | D₀.ms] =ᵐ[lam]
        fun p => cHi (p.2 i) * cHj (p.2 j) := by
      refine condExp_sup_eq_of_rect lam Pi Pj _ _
        (wdr_integrable_of_abs_le lam _ ((hHi'_amb.comp ((measurable_pi_apply i).comp measurable_snd)).mul
          (hHj'_amb.comp ((measurable_pi_apply j).comp measurable_snd))) (Mi' * Mj') fun p => by
            rw [abs_mul]; exact mul_le_mul (hMi' _) (hMj' _) (abs_nonneg _) hMi'0)
        (wdr_integrable_of_abs_le lam _ (((hcHi_m.mono A.P.le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)).mul
          ((hcHj_m.mono A.P.le le_rfl).comp ((measurable_pi_apply j).comp measurable_snd))) (Mi' * Mj')
          fun p => by
            rw [abs_mul]; exact mul_le_mul (abs_clamp_le _ _ hMi'0) (abs_clamp_le _ _ hMj'0)
              (abs_nonneg _) hMi'0)
        (((hcHi_m.comp (comap_measurable _)).mono le_sup_left le_rfl).mul
          ((hcHj_m.comp (comap_measurable _)).mono le_sup_right le_rfl)).stronglyMeasurable.aestronglyMeasurable
        ?_
      rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
      have hA₁_amb : MeasurableSet A₁ := A.P.le _ hA₁
      have hA₂_amb : MeasurableSet A₂ := A.P.le _ hA₂
      have hset_amb : MeasurableSet ((fun p : Ω => p.2 i) ⁻¹' A₁ ∩ (fun p : Ω => p.2 j) ⁻¹' A₂) :=
        (((measurable_pi_apply i).comp measurable_snd) hA₁_amb).inter
          (((measurable_pi_apply j).comp measurable_snd) hA₂_amb)
      have hind1 : ((fun p : Ω => p.2 i) ⁻¹' A₁ ∩ (fun p : Ω => p.2 j) ⁻¹' A₂).indicator
          (fun p : Ω => Hi' (p.2 i) * Hj' (p.2 j)) =
          fun p => (A₁.indicator Hi') (p.2 i) * (A₂.indicator Hj') (p.2 j) := by
        ext p; by_cases h1 : p.2 i ∈ A₁ <;> by_cases h2 : p.2 j ∈ A₂ <;> simp [h1, h2]
      have hind2 : ((fun p : Ω => p.2 i) ⁻¹' A₁ ∩ (fun p : Ω => p.2 j) ⁻¹' A₂).indicator
          (fun p : Ω => cHi (p.2 i) * cHj (p.2 j)) =
          fun p => (A₁.indicator cHi) (p.2 i) * (A₂.indicator cHj) (p.2 j) := by
        ext p; by_cases h1 : p.2 i ∈ A₁ <;> by_cases h2 : p.2 j ∈ A₂ <;> simp [h1, h2]
      rw [← integral_indicator hset_amb, ← integral_indicator hset_amb, hind1, hind2]
      have hP_le_ei : A.P.ms ≤ (A.roleSigma ei).ms := by cases ei <;> exact le_sup_left
      have hP_le_ej : A.P.ms ≤ (A.roleSigma ej).ms := by cases ej <;> exact le_sup_left
      have hFi_m : Measurable[(A.roleSigma ei).ms] (A₁.indicator Hi') := hHi'.indicator (hP_le_ei _ hA₁)
      have hFj_m : Measurable[(A.roleSigma ej).ms] (A₂.indicator Hj') := hHj'.indicator (hP_le_ej _ hA₂)
      have hFi_b : ∀ y, |A₁.indicator Hi' y| ≤ Mi' := fun y => by
        by_cases hy : y ∈ A₁ <;> simp [hy, hMi', hMi'0]
      have hFj_b : ∀ y, |A₂.indicator Hj' y| ≤ Mj' := fun y => by
        by_cases hy : y ∈ A₂ <;> simp [hy, hMj', hMj'0]
      have hci_b : ∀ y, |A₁.indicator cHi y| ≤ Mi' := fun y => by
        by_cases hy : y ∈ A₁
        · rw [Set.indicator_of_mem hy]; exact abs_clamp_le _ _ hMi'0
        · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMi'0
      have hcj_b : ∀ y, |A₂.indicator cHj y| ≤ Mj' := fun y => by
        by_cases hy : y ∈ A₂
        · rw [Set.indicator_of_mem hy]; exact abs_clamp_le _ _ hMj'0
        · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMj'0
      have hFj_ceP : A.m[A₂.indicator Hj' | A.P.ms] =ᵐ[A.m] A₂.indicator cHj := by
        have h1 := condExp_indicator hHj'_int hA₂
        filter_upwards [h1, hcHj_ae] with y hy1 hy2
        rw [hy1]; by_cases hy : y ∈ A₂ <;> simp [hy, hy2]
      have hFi_ceP : A.m[A₁.indicator Hi' | A.P.ms] =ᵐ[A.m] A₁.indicator cHi := by
        have h1 := condExp_indicator hHi'_int hA₁
        filter_upwards [h1, hcHi_ae] with y hy1 hy2
        rw [hy1]; by_cases hy : y ∈ A₁ <;> simp [hy, hy2]
      -- Replace `A₂.indicator Hj'` with `A₂.indicator cHj` using `htwo i j hij` + RWM
      have hstep1 : ∫ p : Ω, (A₁.indicator Hi') (p.2 i) * (A₂.indicator Hj') (p.2 j) ∂lam =
          ∫ p : Ω, (A₁.indicator Hi') (p.2 i) * (A₂.indicator cHj) (p.2 j) ∂lam := by
        rw [htwo i j hij _ _ (hFi_m.mono (A.roleSigma ei).le le_rfl) ⟨Mi', hFi_b⟩
            (hFj_m.mono (A.roleSigma ej).le le_rfl) ⟨Mj', hFj_b⟩,
          htwo i j hij _ _ (hFi_m.mono (A.roleSigma ei).le le_rfl) ⟨Mi', hFi_b⟩
            ((hcHj_m.mono A.P.le le_rfl).indicator hA₂_amb) ⟨Mj', hcj_b⟩]
        have hrwm_j := (aux_condExp_invariants_of_roleSigma hPub A ej (b j - b i) hdiff_ne
          (A₂.indicator Hj') hFj_m Mj' hFj_b).trans (condExp_congr_ae hFj_ceP)
        exact integral_congr_ae (hrwm_j.mono fun y hy => by dsimp only; rw [hy])
      -- Swap and replace `A₁.indicator Hi'` with `A₁.indicator cHi` using `htwo j i hij.symm` + RWM
      have hstep2 : ∫ p : Ω, (A₁.indicator Hi') (p.2 i) * (A₂.indicator cHj) (p.2 j) ∂lam =
          ∫ p : Ω, (A₁.indicator cHi) (p.2 i) * (A₂.indicator cHj) (p.2 j) ∂lam := by
        have hcomm1 : (fun p : Ω => (A₁.indicator Hi') (p.2 i) * (A₂.indicator cHj) (p.2 j)) =
            fun p => (A₂.indicator cHj) (p.2 j) * (A₁.indicator Hi') (p.2 i) :=
          funext fun p => mul_comm _ _
        have hcomm2 : (fun p : Ω => (A₁.indicator cHi) (p.2 i) * (A₂.indicator cHj) (p.2 j)) =
            fun p => (A₂.indicator cHj) (p.2 j) * (A₁.indicator cHi) (p.2 i) :=
          funext fun p => mul_comm _ _
        rw [hcomm1, hcomm2,
          htwo j i hij.symm _ _ ((hcHj_m.mono A.P.le le_rfl).indicator hA₂_amb) ⟨Mj', hcj_b⟩
            (hFi_m.mono (A.roleSigma ei).le le_rfl) ⟨Mi', hFi_b⟩,
          htwo j i hij.symm _ _ ((hcHj_m.mono A.P.le le_rfl).indicator hA₂_amb) ⟨Mj', hcj_b⟩
            ((hcHi_m.mono A.P.le le_rfl).indicator hA₁_amb) ⟨Mi', hci_b⟩]
        have hrwm_i := (aux_condExp_invariants_of_roleSigma hPub A ei (b i - b j) hdiff_ne'
          (A₁.indicator Hi') hFi_m Mi' hFi_b).trans (condExp_congr_ae hFi_ceP)
        exact integral_congr_ae (hrwm_i.mono fun y hy => by dsimp only; rw [hy])
      exact hstep1.trans hstep2
    filter_upwards [h1, hmp_i.quasiMeasurePreserving.ae_eq_comp hcHi_ae,
      hmp_j.quasiMeasurePreserving.ae_eq_comp hcHj_ae] with p hp hiae hjae
    have hiae' : cHi (p.2 i) = A.m[Hi' | A.P.ms] (p.2 i) := hiae
    have hjae' : cHj (p.2 j) = A.m[Hj' | A.P.ms] (p.2 j) := hjae
    rw [hp]; change cHi (p.2 i) * cHj (p.2 j) = _; rw [hiae', hjae']
  -- Step 2: Enlarge `D₀ = Pi ⊔ Pj` to `Pstar` via `rwm_of_cond_prod` + `ghwxz26_rwm_disjoint`.
  have hPstar_dist : IsDistalFactor lam R Pstar :=
    selPstar_isDistalFactor O mW hmW_mp DWc (fun r => (hDWc r).2.1) A b lam hR hmW hslot
  have hPi_inv : IsInvFactor R Pi :=
    isInvFactor_comap (fun p : Ω => p.2 i) ((measurable_pi_apply i).comp measurable_snd)
      (fun _ => rfl) (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) (b i))
  have hPj_inv : IsInvFactor R Pj :=
    isInvFactor_comap (fun p : Ω => p.2 j) ((measurable_pi_apply j).comp measurable_snd)
      (fun _ => rfl) (isInvFactor_intIterEquiv (isInvFactor_of_isDistalFactor A.hP_distal) (b j))
  have hD₀_inv : IsInvFactor R D₀ := wdr_isInvFactor_sup R hPi_inv hPj_inv
  have hD₀_le : D₀.ms ≤ Pstar.ms :=
    sup_le
      ((le_iSup (fun k : Fin K => (SubSigma.comap (fun p : Ω => p.2 k)
        ((measurable_pi_apply k).comp measurable_snd) A.P).ms) i).trans le_sup_right)
      ((le_iSup (fun k : Fin K => (SubSigma.comap (fun p : Ω => p.2 k)
        ((measurable_pi_apply k).comp measurable_snd) A.P).ms) j).trans le_sup_right)
  have hPstar_over : IsDistalOver lam R D₀ Pstar :=
    isDistalOver_of_le_distal hR hD₀_inv hD₀_le hPstar_dist
  have hPstar_inv : IsInvFactor R Pstar := isInvFactor_of_isDistalFactor hPstar_dist
  have hRWM_γ : ∀ (k : Fin K) (γ : Fin (A.p + 1)),
      IsRelativelyWeaklyMixing (A.μ γ) (intIterEquiv (A.T γ) (A.q γ * b k)) (A.D γ) := fun k γ =>
    (hPub.ghwxz26_rwm_power (A.X γ) (A.μ γ) (A.T γ) (A.hT_erg γ).toMeasurePreserving (A.D γ)
      (A.hD_max γ).2.1).1 (A.hD_max γ).2 (A.q γ * b k) (mul_ne_zero (A.hq γ) (hb0 k))
  have hmp_Si : ∀ s : A.roleIdx ei, MeasurePreserving (fun p : Ω => A.x (A.roleγ ei s) (p.2 i)) lam
      (A.μ (A.roleγ ei s)) := fun s => (A.hx_mp (A.roleγ ei s)).comp hmp_i
  have hmp_Sj : ∀ s : A.roleIdx ej, MeasurePreserving (fun p : Ω => A.x (A.roleγ ej s) (p.2 j)) lam
      (A.μ (A.roleγ ej s)) := fun s => (A.hx_mp (A.roleγ ej s)).comp hmp_j
  let Ftot : SubSigma Ω :=
    (D₀.sup (SubSigma.iSup fun s : A.roleIdx ei =>
      SubSigma.comap (fun p : Ω => A.x (A.roleγ ei s) (p.2 i)) (hmp_Si s).measurable
        (SubSigma.top (A.X (A.roleγ ei s))))).sup
    (SubSigma.iSup fun s : A.roleIdx ej =>
      SubSigma.comap (fun p : Ω => A.x (A.roleγ ej s) (p.2 j)) (hmp_Sj s).measurable
        (SubSigma.top (A.X (A.roleγ ej s))))
  have hFtot_rwm := rwm_of_cond_prod_sum hPub lam R hR D₀ hD₀_inv
    (fun s : A.roleIdx ei => A.X (A.roleγ ei s)) (fun s => A.μ (A.roleγ ei s))
    (fun s => intIterEquiv (A.T (A.roleγ ei s)) (A.q (A.roleγ ei s) * b i))
    (fun s => measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _)
    (fun s => A.D (A.roleγ ei s)) (fun s => hRWM_γ i (A.roleγ ei s))
    (fun s p => A.x (A.roleγ ei s) (p.2 i)) hmp_Si
    (fun s p => aux_x_intIter A (A.roleγ ei s) (b i) (p.2 i))
    (fun s => by
      have h1 : (SubSigma.comap (fun p : Ω => A.x (A.roleγ ei s) (p.2 i)) (hmp_Si s).measurable
          (A.D (A.roleγ ei s))).ms =
          MeasurableSpace.comap (fun p : Ω => p.2 i)
            (SubSigma.comap (A.x (A.roleγ ei s)) (A.hx_mp _).measurable (A.D _)).ms := by
        simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
      rw [h1]; exact (MeasurableSpace.comap_mono (A.hD_le_P _)).trans le_sup_left)
    (fun s : A.roleIdx ej => A.X (A.roleγ ej s)) (fun s => A.μ (A.roleγ ej s))
    (fun s => intIterEquiv (A.T (A.roleγ ej s)) (A.q (A.roleγ ej s) * b j))
    (fun s => measurePreserving_intIterEquiv _ (A.hT_erg _).toMeasurePreserving _)
    (fun s => A.D (A.roleγ ej s)) (fun s => hRWM_γ j (A.roleγ ej s))
    (fun s p => A.x (A.roleγ ej s) (p.2 j)) hmp_Sj
    (fun s p => aux_x_intIter A (A.roleγ ej s) (b j) (p.2 j))
    (fun s => by
      have h1 : (SubSigma.comap (fun p : Ω => A.x (A.roleγ ej s) (p.2 j)) (hmp_Sj s).measurable
          (A.D (A.roleγ ej s))).ms =
          MeasurableSpace.comap (fun p : Ω => p.2 j)
            (SubSigma.comap (A.x (A.roleγ ej s)) (A.hx_mp _).measurable (A.D _)).ms := by
        simp [SubSigma.comap, MeasurableSpace.comap_comp]; rfl
      rw [h1]; exact (MeasurableSpace.comap_mono (A.hD_le_P _)).trans le_sup_right)
    (fun φi φj hφi hφj => by
      have hφi_m : Measurable[(A.roleSigma ei).ms] (fun y => ∏ s : A.roleIdx ei, φi s (A.x (A.roleγ ei s) y)) := by
        rw [aux_roleSigma_eq_iSup A ei]
        refine Finset.measurable_fun_prod _ fun s _ => ?_
        have hm1 : Measurable[(SubSigma.comap (A.x (A.roleγ ei s)) (A.hx_mp _).measurable
            (SubSigma.top _)).ms] (fun y => φi s (A.x (A.roleγ ei s) y)) :=
          (hφi s).1.comp (comap_measurable _)
        exact hm1.mono ((le_iSup (fun s' : A.roleIdx ei =>
          (SubSigma.comap (A.x (A.roleγ ei s')) (A.hx_mp _).measurable (SubSigma.top _)).ms) s).trans
          le_sup_right) le_rfl
      have hφj_m : Measurable[(A.roleSigma ej).ms] (fun y => ∏ s : A.roleIdx ej, φj s (A.x (A.roleγ ej s) y)) := by
        rw [aux_roleSigma_eq_iSup A ej]
        refine Finset.measurable_fun_prod _ fun s _ => ?_
        have hm1 : Measurable[(SubSigma.comap (A.x (A.roleγ ej s)) (A.hx_mp _).measurable
            (SubSigma.top _)).ms] (fun y => φj s (A.x (A.roleγ ej s) y)) :=
          (hφj s).1.comp (comap_measurable _)
        exact hm1.mono ((le_iSup (fun s' : A.roleIdx ej =>
          (SubSigma.comap (A.x (A.roleγ ej s')) (A.hx_mp _).measurable (SubSigma.top _)).ms) s).trans
          le_sup_right) le_rfl
      have hbase_ap := hbase _ hφi_m 1
        (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun s => φi s (A.x (A.roleγ ei s) y)) 1
          le_rfl (fun s => (hφi s).2 _)))
        _ hφj_m 1
        (fun y => by simpa using (abs_prod_le_pow Finset.univ (fun s => φj s (A.x (A.roleγ ej s) y)) 1
          le_rfl (fun s => (hφj s).2 _)))
      have hi_ce := aux_hlaw_role A ei φi hφi
      have hj_ce := aux_hlaw_role A ej φj hφj
      filter_upwards [hbase_ap, hmp_i.quasiMeasurePreserving.ae_eq_comp hi_ce,
        hmp_j.quasiMeasurePreserving.ae_eq_comp hj_ce] with p hbp hip hjp
      have hip' : A.m[fun y => ∏ s : A.roleIdx ei, φi s (A.x (A.roleγ ei s) y) | A.P.ms] (p.2 i) =
          ∏ s : A.roleIdx ei, ((A.μ (A.roleγ ei s))[φi s | (A.D (A.roleγ ei s)).ms])
            (A.x (A.roleγ ei s) (p.2 i)) := hip
      have hjp' : A.m[fun y => ∏ s : A.roleIdx ej, φj s (A.x (A.roleγ ej s) y) | A.P.ms] (p.2 j) =
          ∏ s : A.roleIdx ej, ((A.μ (A.roleγ ej s))[φj s | (A.D (A.roleγ ej s)).ms])
            (A.x (A.roleγ ej s) (p.2 j)) := hjp
      rw [hbp, hip', hjp'])
  have hFtot_inv : IsInvFactor R Ftot :=
    wdr_isInvFactor_sup R (wdr_isInvFactor_sup R hD₀_inv (wdr_isInvFactor_iSup R fun s =>
      isInvFactor_comap (fun p : Ω => A.x (A.roleγ ei s) (p.2 i)) (hmp_Si s).measurable
        (fun p => aux_x_intIter A (A.roleγ ei s) (b i) (p.2 i))
        (wdr_isInvFactor_top (intIterEquiv (A.T (A.roleγ ei s)) (A.q (A.roleγ ei s) * b i)))))
      (wdr_isInvFactor_iSup R fun s =>
        isInvFactor_comap (fun p : Ω => A.x (A.roleγ ej s) (p.2 j)) (hmp_Sj s).measurable
          (fun p => aux_x_intIter A (A.roleγ ej s) (b j) (p.2 j))
          (wdr_isInvFactor_top (intIterEquiv (A.T (A.roleγ ej s)) (A.q (A.roleγ ej s) * b j))))
  have hHi_le : (SubSigma.comap (fun p : Ω => p.2 i)
      ((measurable_pi_apply i).comp measurable_snd) (A.roleSigma ei)).ms ≤ Ftot.ms := by
    change MeasurableSpace.comap (fun p : Ω => p.2 i) (A.roleSigma ei).ms ≤ Ftot.ms
    rw [aux_roleSigma_eq_iSup A ei]
    change MeasurableSpace.comap (fun p : Ω => p.2 i)
      (A.P.ms ⊔ ⨆ s : A.roleIdx ei, MeasurableSpace.comap (A.x (A.roleγ ei s)) inferInstance) ≤ Ftot.ms
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
    refine sup_le ((le_sup_left.trans le_sup_left).trans le_sup_left) (iSup_le fun s => ?_)
    have hstep : MeasurableSpace.comap (fun p : Ω => p.2 i)
        (MeasurableSpace.comap (A.x (A.roleγ ei s)) inferInstance) =
        (SubSigma.comap (fun p : Ω => A.x (A.roleγ ei s) (p.2 i)) (hmp_Si s).measurable
          (SubSigma.top (A.X (A.roleγ ei s)))).ms := by
      simp only [SubSigma.comap, SubSigma.top, MeasurableSpace.comap_comp]; rfl
    rw [hstep]
    exact ((le_iSup (fun s' : A.roleIdx ei =>
      (SubSigma.comap (fun p : Ω => A.x (A.roleγ ei s') (p.2 i)) (hmp_Si s').measurable
        (SubSigma.top (A.X (A.roleγ ei s')))).ms) s).trans le_sup_right).trans le_sup_left
  have hHj_le : (SubSigma.comap (fun p : Ω => p.2 j)
      ((measurable_pi_apply j).comp measurable_snd) (A.roleSigma ej)).ms ≤ Ftot.ms := by
    change MeasurableSpace.comap (fun p : Ω => p.2 j) (A.roleSigma ej).ms ≤ Ftot.ms
    rw [aux_roleSigma_eq_iSup A ej]
    change MeasurableSpace.comap (fun p : Ω => p.2 j)
      (A.P.ms ⊔ ⨆ s : A.roleIdx ej, MeasurableSpace.comap (A.x (A.roleγ ej s)) inferInstance) ≤ Ftot.ms
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
    refine sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (iSup_le fun s => ?_)
    have hstep : MeasurableSpace.comap (fun p : Ω => p.2 j)
        (MeasurableSpace.comap (A.x (A.roleγ ej s)) inferInstance) =
        (SubSigma.comap (fun p : Ω => A.x (A.roleγ ej s) (p.2 j)) (hmp_Sj s).measurable
          (SubSigma.top (A.X (A.roleγ ej s)))).ms := by
      simp only [SubSigma.comap, SubSigma.top, MeasurableSpace.comap_comp]; rfl
    rw [hstep]
    exact (le_iSup (fun s' : A.roleIdx ej =>
      (SubSigma.comap (fun p : Ω => A.x (A.roleγ ej s') (p.2 j)) (hmp_Sj s').measurable
        (SubSigma.top (A.X (A.roleγ ej s')))).ms) s).trans le_sup_right
  have hHH_Ftot : Measurable[Ftot.ms] (fun p : Ω => ((Hi (p.2 i) * Hj (p.2 j) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((hHi.comp (comap_measurable _)).mono hHi_le le_rfl).mul
        ((hHj.comp (comap_measurable _)).mono hHj_le le_rfl))
  have hMi0 : 0 ≤ Mi := (abs_nonneg _).trans (hMi (Classical.choice (nonempty_of_isProb A.m)))
  have hdisj := hPub.ghwxz26_rwm_disjoint Ω lam R hR Ftot D₀ Pstar hFtot_inv hD₀_inv hPstar_inv
    (le_sup_left.trans le_sup_left) hD₀_le hFtot_rwm hPstar_over
    (fun p : Ω => ((Hi (p.2 i) * Hj (p.2 j) : ℝ) : ℂ))
    hHH_Ftot.stronglyMeasurable.aestronglyMeasurable
    (memLp_top_of_bound (hHH_Ftot.mono Ftot.le le_rfl).aestronglyMeasurable (Mi * Mj)
      (ae_of_all _ fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMi _) (hMj _) (abs_nonneg _) hMi0))
  have hHH_int : Integrable (fun p : Ω => Hi (p.2 i) * Hj (p.2 j)) lam :=
    wdr_integrable_of_abs_le lam _
      (((hHi.mono (A.roleSigma ei).le le_rfl).comp ((measurable_pi_apply i).comp measurable_snd)).mul
        ((hHj.mono (A.roleSigma ej).le le_rfl).comp ((measurable_pi_apply j).comp measurable_snd)))
      (Mi * Mj) fun p => by rw [abs_mul]; exact mul_le_mul (hMi _) (hMj _) (abs_nonneg _) hMi0
  have hPstar_R := condExp_ofReal_eq lam Pstar (fun p => Hi (p.2 i) * Hj (p.2 j)) hHH_int
  have hD₀_R := condExp_ofReal_eq lam D₀ (fun p => Hi (p.2 i) * Hj (p.2 j)) hHH_int
  have hb_ap := hbase Hi hHi Mi hMi Hj hHj Mj hMj
  filter_upwards [hdisj, hPstar_R, hD₀_R, hb_ap] with p hdp hpr hdr hbp
  have hEq : ((lam[fun p' => Hi (p'.2 i) * Hj (p'.2 j) | Pstar.ms] p : ℝ) : ℂ) =
      ((lam[fun p' => Hi (p'.2 i) * Hj (p'.2 j) | D₀.ms] p : ℝ) : ℂ) := by
    rw [← hpr, ← hdr, hdp]
  rw [Complex.ofReal_injective hEq, hbp]

/-- Conditional expectation of `g ∘ x_δ` on `I(S^c)` pulls back from `I(T_δ^{q_δ c})`. -/
private theorem aux_condExp_invariants_comp_x (A : AuxSystem) (δ : Fin (A.p + 1)) (c : ℤ)
    (g : A.X δ → ℝ) (hg : Integrable g (A.μ δ)) :
    A.m[fun y => g (A.x δ y) | MeasurableSpace.invariants (intIter A.S c : A.Y → A.Y)] =ᵐ[A.m]
      fun y => ((A.μ δ)[g | MeasurableSpace.invariants
        (intIter (A.T δ) (A.q δ * c) : A.X δ → A.X δ)]) (A.x δ y) := by
  have h1 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
    (measurePreserving_intIter A.S A.hS c) (measurable_intIter A.S c)
    ((A.hx_mp δ).integrable_comp_of_integrable hg)
  have h2 := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_condexp
    (measurePreserving_intIter (A.T δ) (A.hT_erg δ).toMeasurePreserving (A.q δ * c))
    (measurable_intIter (A.T δ) (A.q δ * c)) hg
  rw [invariantSigma_eq] at h1 h2
  have h2_pull := (A.hx_mp δ).quasiMeasurePreserving.ae
    (p := fun x => Tendsto (fun N => birkhoffAverage ℝ (intIter (A.T δ) (A.q δ * c)) g N x)
      atTop (𝓝 ((A.μ δ)[g | MeasurableSpace.invariants
        (intIter (A.T δ) (A.q δ * c) : A.X δ → A.X δ)] x))) h2
  filter_upwards [h1, h2_pull] with y hy1 hy2
  have heq : ∀ N : ℕ, birkhoffAverage ℝ (intIter A.S c) (fun y' => g (A.x δ y')) N y =
      birkhoffAverage ℝ (intIter (A.T δ) (A.q δ * c)) g N (A.x δ y) := fun N => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => congrArg g ?_
    rw [intIter_iterate, intIter_iterate, aux_x_intIter]
    congr 1; ring
  have hy1' : Tendsto (fun N => birkhoffAverage ℝ (intIter (A.T δ) (A.q δ * c)) g N (A.x δ y))
      atTop (𝓝 (A.m[fun y' => g (A.x δ y') | MeasurableSpace.invariants
        (intIter A.S c : A.Y → A.Y)] y)) :=
    hy1.congr heq
  exact tendsto_nhds_unique hy1' hy2

/-- **Lemma 3.5(3)** (Unconditional two-slot domination, eq. (3.7)):
`L_lam(x_{γ,i}, x_{δ,j}) ≤ |q_δ (b_j - b_i)| (μ_γ ⊗ μ_δ)` for all `i ≠ j`. -/
theorem lem_3_5_part3
    (hPub : PublishedInputs)
    (O : OrbitSpace) (A : AuxSystem) {K : ℕ} (b : Fin K → ℤ) (hb : Function.Injective b)
    (lam : Measure (O.Space × (Fin K → A.Y))) [IsProbabilityMeasure lam]
    (htwo : ∀ (i j : Fin K), i ≠ j → ∀ (Hi Hj : A.Y → ℝ),
      Measurable Hi → (∃ M : ℝ, ∀ y, |Hi y| ≤ M) →
      Measurable Hj → (∃ M : ℝ, ∀ y, |Hj y| ≤ M) →
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam =
        ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y
          ∂A.m)
    (γ δ : Fin (A.p + 1)) (i j : Fin K) (hij : i ≠ j)
    (Aγ : Set (A.X γ)) (Aδ : Set (A.X δ)) (hAγ : MeasurableSet Aγ) (hAδ : MeasurableSet Aδ) :
    (lam ((fun p => A.x γ (p.2 i)) ⁻¹' Aγ ∩ (fun p => A.x δ (p.2 j)) ⁻¹' Aδ)).toReal ≤
      (|A.q δ * (b j - b i)| : ℝ) * (A.μ γ Aγ).toReal * (A.μ δ Aδ).toReal := by
  let Hi : A.Y → ℝ := fun y => Aγ.indicator (fun _ => (1 : ℝ)) (A.x γ y)
  let Hj : A.Y → ℝ := fun y => Aδ.indicator (fun _ => (1 : ℝ)) (A.x δ y)
  have hHi_m : Measurable Hi := (measurable_const.indicator hAγ).comp (A.hx_mp γ).measurable
  have hHj_m : Measurable Hj := (measurable_const.indicator hAδ).comp (A.hx_mp δ).measurable
  have hHi_b : ∀ y, |Hi y| ≤ 1 := fun y => by
    dsimp [Hi]; by_cases h : A.x γ y ∈ Aγ <;> simp [h]
  have hHj_b : ∀ y, |Hj y| ≤ 1 := fun y => by
    dsimp [Hj]; by_cases h : A.x δ y ∈ Aδ <;> simp [h]
  have hHi_nn : ∀ y, 0 ≤ Hi y := fun y => by
    dsimp [Hi]; by_cases h : A.x γ y ∈ Aγ <;> simp [h]
  have hset_m : MeasurableSet ((fun p : O.Space × (Fin K → A.Y) => A.x γ (p.2 i)) ⁻¹' Aγ ∩
      (fun p => A.x δ (p.2 j)) ⁻¹' Aδ) :=
    ((A.hx_mp γ).measurable.comp ((measurable_pi_apply i).comp measurable_snd) hAγ).inter
      ((A.hx_mp δ).measurable.comp ((measurable_pi_apply j).comp measurable_snd) hAδ)
  have hLHS : (lam ((fun p => A.x γ (p.2 i)) ⁻¹' Aγ ∩ (fun p => A.x δ (p.2 j)) ⁻¹' Aδ)).toReal =
      ∫ p, Hi (p.2 i) * Hj (p.2 j) ∂lam := by
    have hind : (fun p : O.Space × (Fin K → A.Y) => Hi (p.2 i) * Hj (p.2 j)) =
        ((fun p => A.x γ (p.2 i)) ⁻¹' Aγ ∩ (fun p => A.x δ (p.2 j)) ⁻¹' Aδ).indicator
          (fun _ => (1 : ℝ)) := by
      ext p; dsimp [Hi, Hj]
      by_cases h1 : A.x γ (p.2 i) ∈ Aγ <;> by_cases h2 : A.x δ (p.2 j) ∈ Aδ <;> simp [h1, h2]
    rw [hind, integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_one]; rfl
  rw [hLHS, htwo i j hij Hi Hj hHi_m ⟨1, hHi_b⟩ hHj_m ⟨1, hHj_b⟩]
  have hc_ne : A.q δ * (b j - b i) ≠ 0 := mul_ne_zero (A.hq δ) (sub_ne_zero.mpr fun h => hij (hb h).symm)
  have hcyc := (hPub.ghwxz26_cyclic_inv (A.X δ) (A.μ δ) (A.T δ) (A.hT_erg δ)
    (A.q δ * (b j - b i)) hc_ne).1
    (Aδ.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hAδ)
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (memLp_top_of_bound (measurable_const.indicator hAδ).aestronglyMeasurable 1
      (ae_of_all _ fun x => by by_cases hx : x ∈ Aδ <;> simp [hx]))
  have hce_pull := aux_condExp_invariants_comp_x A δ (b j - b i)
    (Aδ.indicator fun _ => (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hAδ)
  have hcyc_pull := (A.hx_mp δ).quasiMeasurePreserving.ae (p := fun x =>
    ((A.μ δ)[Aδ.indicator fun _ => (1 : ℝ) | MeasurableSpace.invariants
      (intIter (A.T δ) (A.q δ * (b j - b i)) : A.X δ → A.X δ)]) x ≤
      (|(A.q δ * (b j - b i) : ℤ)| : ℝ) * ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ)) hcyc
  have hpt : ∀ᵐ y ∂A.m,
      Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y ≤
        Hi y * ((|(A.q δ * (b j - b i) : ℤ)| : ℝ) * ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ)) := by
    filter_upwards [hce_pull, hcyc_pull] with y hy1 hy2
    exact mul_le_mul_of_nonneg_left (hy1.trans_le hy2) (hHi_nn y)
  have hce_int : Integrable (fun y => Hi y *
      (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y) A.m := by
    have hHi2 : MemLp Hi 2 A.m := wdr_memLp_two_of_top (memLp_top_of_bound hHi_m.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hHi_b y))
    have hHj2 : MemLp Hj 2 A.m := wdr_memLp_two_of_top (memLp_top_of_bound hHj_m.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hHj_b y))
    exact hHi2.integrable_mul (hHj2.condExp one_le_two)
  have hRHS_int : Integrable (fun y => Hi y *
      ((|(A.q δ * (b j - b i) : ℤ)| : ℝ) * ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ))) A.m :=
    (wdr_integrable_of_abs_le A.m Hi hHi_m 1 hHi_b).mul_const _
  calc ∫ y, Hi y * (A.m[Hj | MeasurableSpace.invariants (intIter A.S (b j - b i) : A.Y → A.Y)]) y ∂A.m
        ≤ ∫ y, Hi y * ((|(A.q δ * (b j - b i) : ℤ)| : ℝ) *
            ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ)) ∂A.m :=
          integral_mono_ae hce_int hRHS_int hpt
    _ = (∫ y, Hi y ∂A.m) * ((|(A.q δ * (b j - b i) : ℤ)| : ℝ) *
            ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ)) := integral_mul_const _ _
    _ = (|A.q δ * (b j - b i)| : ℝ) * (A.μ γ Aγ).toReal * (A.μ δ Aδ).toReal := by
          have hIγ : ∫ y, Hi y ∂A.m = (A.μ γ Aγ).toReal := by
            rw [mp_integral_comp (A.hx_mp γ) (Aγ.indicator fun _ => (1 : ℝ))
              (measurable_const.indicator hAγ).aestronglyMeasurable,
              integral_indicator hAγ, setIntegral_const, smul_eq_mul, mul_one]; rfl
          have hIδ : ∫ u, Aδ.indicator (fun _ => (1 : ℝ)) u ∂(A.μ δ) = (A.μ δ Aδ).toReal := by
            rw [integral_indicator hAδ, setIntegral_const, smul_eq_mul, mul_one]; rfl
          rw [hIγ, hIδ]; push_cast; ring

end ReturnTimes
