-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.ChallengeDefs
public import ReturnTimesLean.Defs.PublishedInputs
import ReturnTimesLean.Proofs.MainTheorems
import ReturnTimesLean.Proofs.Theorem13Part2
public import ReturnTimesLean.Defs.SkewPhase
public import ReturnTimesLean.Defs.Torus
public import ReturnTimesLean.Defs.Orders
public import ReturnTimesLean.Defs.GenericPhase
public import ReturnTimesLean.Defs.IndependentChain
public import ReturnTimesLean.Defs.Uniformity
public import ReturnTimesLean.Defs.NilGroup
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.GroupTheory.Nilpotent
import ReturnTimesLean.Proofs.Vandermonde
import ReturnTimesLean.Proofs.SkewPhase
import ReturnTimesLean.Proofs.GenericPhase
import ReturnTimesLean.Proofs.Torus
import ReturnTimesLean.Proofs.SkewShiftHaar
import ReturnTimesLean.Proofs.CenteredTail
import ReturnTimesLean.Proofs.IndependentChain
import ReturnTimesLean.Proofs.Orders
import ReturnTimesLean.Proofs.Truncation
import ReturnTimesLean.Proofs.Holder
import ReturnTimesLean.Proofs.Ergodic
import ReturnTimesLean.Proofs.NilGroup
import ReturnTimesLean.Proofs.Uniformity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Statements of the paper

This file exports the numbered main results of the paper (*Bourgain's Return Times Theorem Holds
for All Linear Patterns and Finite Chains*):
- `theorem_1_1`: Theorem 1.1 (two-system multilinear return times across the complete Hölder
  duality range `∑ 1/p_j + ∑ 1/q_i ≤ 1`, arbitrary linear speeds, and all nilsequences);
- `theorem_1_2`: Theorem 1.2 (iterated multi-stage multilinear return times across arbitrary
  finite chains of probability-preserving systems);
- `theorem_1_3_part1` & `theorem_1_3_part1_nonstandard_target`: Theorem 1.3(1) (optimal
  Host–Kra characteristic-factor orders `d_m = q + ∑_{r=m}^M J_r − 1_{m=1}` across arbitrary
  finite chains and the non-standard ergodic target clause at `M = 2, q = 0`);
- `theorem_1_3_part2`: Theorem 1.3(2) (simultaneous optimality at every stage via ergodic skew
  shifts on tori and `q`-step nilsequences);
- `corollary_1_4_part1` & `corollary_1_4_part2`: Corollary 1.4 (unconditional resolution of the
  Assani–Folks–Moore problem `[AFM25, Eq. (3)]` and Problem 6 of Fornal–Krause `[FK26, p. 17]`).

All statements live on the paper's real mathematical objects (`orbitStep`, `intIter`, `cesaro`,
non-circular cube-measure Host–Kra factors `hostKraFactor` and `hostKraFactorGeneral`, and real
Lie-group nilmanifolds / nilsequences `IsNilsequenceOfStep` / `IsNilsequence`), parameterized by
`PublishedInputs`—which collects the cited external results (`[HK05]`, `[CFH11]`, `[HK09]`,
`[ZK14]`, `[ZK18]`, `[GHWXZ26]`) with minor combinations/extensions (`hk05_zinf_le_distal`,
`cfh11_ergodic_disint`, `ghwxz26_lem_3_2_prop_4_1`) noted on their fields—and by
`HK05_CFH11_Display42` alone for `theorem_1_3_part2`.
-/

@[expose] public section

namespace ReturnTimesLean

open ReturnTimes Polynomial MeasureTheory Filter Topology
open scoped ENNReal

/-- **Theorem 1.1** (Two-system linear return times with arbitrary speeds and nilsequence weights):
for any probability-preserving system `(X, μ, T)`, block length `J ≥ 1`, admissible speeds
`a : Fin J → ℤ` (nonnegative if `T` is non-invertible, arbitrary integers if `T` is invertible),
exponents `p_j ∈ [1, ∞]` with `∑ 1/p_j ≤ 1`, and `f_j ∈ L^{p_j}(μ)`, there exists a measurable
conull set `X' ⊆ X` such that for every `x ∈ X'`, every probability-preserving system `(Y, ν, S)`,
block length `K ≥ 1`, admissible speeds `b : Fin K → ℤ`, exponents `q_i ∈ [1, ∞]` with
`∑ 1/p_j + ∑ 1/q_i ≤ 1`, and `g_i ∈ L^{q_i}(ν)`, there exists a measurable conull set `Y' ⊆ Y`
on which `cesaro N (u_n ∏_j f_j(T^{a_j n} x) ∏_i g_i(S^{b_i n} y))` converges simultaneously for
all nilsequences `(u_n)` (including `u_n ≡ 1`). -/
theorem theorem_1_1
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : SpeedsAdmissible T a)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (K : ℕ), 0 < K → ∀ (b : Fin K → ℤ), SpeedsAdmissible S b →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
            ∃ Y' : Set Y, MeasurableSet Y' ∧ ν Y' = 1 ∧
              ∀ y ∈ Y', ∀ u : ℤ → ℂ, IsNilsequence u →
                ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
                  u n * (∏ j : Fin J, f j (orbitStep T (a j * n) x)) *
                    (∏ i : Fin K, g i (orbitStep S (b i * n) y)))) atTop (𝓝 L) :=
  theorem_1_1_proof hPub X μ T hT J hJ a ha p hp hpsum f hf

/-- **Theorem 1.2** (Iterated multi-stage multilinear return times):
for any `M ≥ 1` and block lengths `J₁, …, J_M ≥ 1` (`sizes ≠ []`, `∀ J ∈ sizes, 0 < J`),
nested measurable conull sets yield almost-everywhere convergence of the full `M`-system product
against every nilsequence simultaneously throughout the complete Hölder duality range
`∑_{m=1}^M ∑_{j=1}^{J_m} 1/p_{m,j} ≤ 1`. -/
theorem theorem_1_2
    (hPub : PublishedInputs)
    (sizes : List ℕ) (hsizes : sizes ≠ []) (hpos : ∀ J ∈ sizes, 0 < J) :
    IteratedReturnTimes sizes 1 (fun _ => 1) :=
  theorem_1_2_proof hPub sizes hsizes hpos

/-- **Theorem 1.3(1)** (Optimal Host–Kra characteristic-factor orders across arbitrary finite
chains on the complete Hölder duality range):
for any `q ≥ 0`, `M ≥ 2` (`rest ≠ []`), and block lengths `J₁, …, J_M ≥ 1`, with distinct nonzero
speeds on standard invertible systems and exponents `∑_{m,j} 1/p_{m,j} ≤ 1`, if at any stage `m`
some observable satisfies `E_{μ_m}(f_{m,j} | Z_{d_m}(T_m)) = 0` where
`d_m = q + ∑_{r=m}^M J_r − 1_{m=1}`, then the chain averages weighted by any `q`-step nilsequence
converge to `0` simultaneously for all `q`-step nilsequences. -/
theorem theorem_1_3_part1
    (hPub : PublishedInputs)
    (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ []) (hrest : ∀ J ∈ rest, 0 < J) :
    IteratedHKVanish q true false (J₁ :: rest) 1 (fun _ => 1) :=
  theorem_1_3_part1_proof hPub q J₁ rest hJ₁ hM hrest

/-- **Theorem 1.3(1), non-standard ergodic target clause (`M = 2, q = 0`)**:
at `M = 2, q = 0`, the universal target characteristic factor `Z_K(S)` (`hostKraFactorGeneral`)
extends to arbitrary invertible ergodic targets `(Y, ν, S)` (including non-standard ones) across
the complete Hölder range `∑ 1/p_j + ∑ 1/q_i ≤ 1`. -/
theorem theorem_1_3_part1_nonstandard_target
    (hPub : PublishedInputs)
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (J : ℕ) (hJ : 0 < J) (a : Fin J → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (p : Fin J → ENNReal) (hp : ∀ j, 1 ≤ p j) (hpsum : (∑ j : Fin J, (p j)⁻¹) ≤ 1)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) (p j) μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y ≃ᵐ Y), Ergodic S ν →
          ∀ (K : ℕ), 0 < K →
          ∀ (b : Fin K → ℤ), Function.Injective b → (∀ i, b i ≠ 0) →
          ∀ (q : Fin K → ENNReal), (∀ i, 1 ≤ q i) →
            (∑ j : Fin J, (p j)⁻¹) + (∑ i : Fin K, (q i)⁻¹) ≤ 1 →
          ∀ (g : Fin K → Y → ℂ), (∀ i, MemLp (g i) (q i) ν) →
          (∃ i₀ : Fin K, ν[g i₀ | hostKraFactorGeneral ν S K] =ᵐ[ν] 0) →
            ∀ᵐ y ∂ν, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (intIter T (a j * n) x)) *
                (∏ i : Fin K, g i (intIter S (b i * n) y)))) atTop (𝓝 0) :=
  theorem_1_3_part1_nonstandard_target_proof hPub X μ T hT J hJ a ha ha0 p hp hpsum f hf

/-- **Theorem 1.3(2)** (Simultaneous optimality / sharpness of the Host–Kra orders at every stage):
for any `q ≥ 0`, `M ≥ 2` (`rest ≠ []`), block lengths `J₁, …, J_M ≥ 1`, and distinct nonzero
stage-1 speeds `a₁`, there exist an ergodic skew shift `T₁ = R_{d₁, α}` on `𝕋^{d₁}`
(`d₁ = q + ∑ J_r − 1`, `α` irrational) and measurable unimodular observables `f_{1,j}` orthogonal
to `Z_{d₁−1}(T₁)` such that for Haar-a.e. `x₁`, the nested `SharpnessChain` closes across all
later stages (ergodic skew-shift products with observables orthogonal to `Z_{d_m−1}(T_m)`) and
terminates with a `q`-step nilsequence `u_n` satisfying `u_n ∏_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`
for all `n ∈ ℤ`. Depends only on `HK05_CFH11_Display42` (`[CFH11, (10)]` / `[HK05, Lem. 4.3]`). -/
theorem theorem_1_3_part2
    (hHK : HK05_CFH11_Display42)
    (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J)
    (a₁ : Fin J₁ → ℤ) (ha₁ : Function.Injective a₁) (ha₁0 : ∀ j, a₁ j ≠ 0) :
    let d₁ : ℕ := J₁ + (q + rest.sum) - 1
    let X₁ := Fin d₁ → UnitAddCircle
    ∃ (T₁ : X₁ ≃ᵐ X₁) (α : ℝ),
      Irrational α ∧
      (∀ x, T₁ x = skewShift d₁ α x) ∧
      MeasurePreserving T₁ volume volume ∧ Ergodic T₁ volume ∧
      ∃ f₁ : Fin J₁ → X₁ → ℂ,
        (∀ j, Measurable (f₁ j)) ∧
        (∀ j x, ‖f₁ j x‖ = 1) ∧
        (∀ j, (volume : Measure X₁)[f₁ j | hostKraFactor (volume : Measure X₁) T₁ (d₁ - 1)]
          =ᵐ[volume] 0) ∧
        ∀ᵐ x₁ ∂(volume : Measure X₁), SharpnessChain q rest
          (fun n => ∏ j : Fin J₁, f₁ j (intIter T₁ (a₁ j * n) x₁)) :=
  theorem_1_3_part2_proof hHK q J₁ rest hJ₁ hM hrest a₁ ha₁ ha₁0

/-- **Corollary 1.4(1)** (Unconditional resolution of the Assani–Folks–Moore problem,
`[AFM25, Eq. (3)]`): for any `J, K ≥ 1`, probability-preserving system `(X, μ, T)`, and bounded
`f_j ∈ L^∞(μ)`, there is a measurable conull set `X' ⊆ X` such that for every `x ∈ X'`, every
probability-preserving system `(Y, ν, S)`, and bounded `g_k ∈ L^∞(ν)`, the averages
`cesaro N (∏_{j=1}^J f_j(T^{jn} x) ∏_{k=1}^K g_k(S^{kn} y))` converge `ν`-a.e. -/
theorem corollary_1_4_part1
    (hPub : PublishedInputs)
    (J K : ℕ) (hJ : 0 < J) (hK : 0 < K)
    (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (f : Fin J → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ X' : Set X, MeasurableSet X' ∧ μ X' = 1 ∧
      ∀ x ∈ X',
        ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
          (S : Y → Y), MeasurePreserving S ν ν →
          ∀ (g : Fin K → Y → ℂ), (∀ k, MemLp (g k) ⊤ ν) →
            ∀ᵐ y ∂ν, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              (∏ j : Fin J, f j (T^[((j : ℕ) + 1) * n] x)) *
                (∏ k : Fin K, g k (S^[((k : ℕ) + 1) * n] y)))) atTop (𝓝 L) :=
  corollary_1_4_part1_proof hPub J K hJ hK X μ T hT f hf

/-- **Corollary 1.4(2)** (Resolution of Problem 6 of Fornal–Krause `[FK26, p. 17]`):
for any probability-preserving system `(Ω, μ₀, S)` and bounded `h ∈ L^∞(μ₀)`, there is a
measurable conull set `Ω_h ⊆ Ω` such that for every `ω ∈ Ω_h`, every invertible
probability-preserving system `(X, μ, T)`, and bounded `f, g ∈ L^∞(μ)`, the averages
`cesaro N (h(S^n ω) f(T^n x) g(T^{-n} x))` converge `μ`-a.e. -/
theorem corollary_1_4_part2
    (hPub : PublishedInputs)
    (Ω : Type) [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    (S : Ω → Ω) (hS : MeasurePreserving S μ₀ μ₀)
    (h : Ω → ℂ) (hh : MemLp h ⊤ μ₀) :
    ∃ Ωh : Set Ω, MeasurableSet Ωh ∧ μ₀ Ωh = 1 ∧
      ∀ ω ∈ Ωh,
        ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
          (T : X ≃ᵐ X), MeasurePreserving T μ μ →
          ∀ (f g : X → ℂ), MemLp f ⊤ μ → MemLp g ⊤ μ →
            ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N => cesaro N (fun n : ℕ =>
              h (S^[n] ω) * f (intIter T (n : ℤ) x) * g (intIter T (-(n : ℤ)) x)))
              atTop (𝓝 L) :=
  corollary_1_4_part2_proof hPub Ω μ₀ S hS h hh

/-! ### Theorem 1.3 — the orders `d_m` -/

/-- Theorem 1.3, display (1.5), and the formula `d_m = q + Σ_{r=m}^M J_r − 1_{m=1}` of the abstract,
the introduction and Section 7; with `s_{m-1} = J_m + s_m = d_m` for `m ≥ 2` (proof of Theorem 6.2,
"Propagation to later stages"), and `s_m = q + (J_{m+1} + ⋯ + J_M)` as a list sum. -/
theorem orders_formula (q M : ℕ) (J : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hJ : ∀ r, 1 ≤ r → r ≤ M → 1 ≤ J r) :
    dOrder q M J m = q + ∑ r ∈ Finset.Icc m M, J r - (if m = 1 then 1 else 0) ∧
    (2 ≤ m → sOrder q M J (m - 1) = dOrder q M J m) ∧
    sOrder q M J m = q + ((List.range' (m + 1) (M - m)).map J).sum :=
  orders_formula_proof q M J m hm hmM hJ

/-- Theorem 1.3 discussion (after the theorem), Figure 1, Table 1 and Figure 3 (panel (a) and caption): at `M = 2`,
`q = 0` the orders are `(d_1, d_2) = (J + K − 1, K)` (so `(1,1)`, `(2,1)`, `(2,2)` at `(J,K) = (1,1)`,
`(2,1)`, `(1,2)`); single-term chains (`J_m = 1`, `q = 0`) have `d_m = M − m + 1 − 1_{m=1}`; the
chain `(J_1,…,J_4) = (3,2,3,2)` has orders `(11, 9, 7, 4)` at `q = 2` and `(9, 7, 5, 2)` at `q = 0`. -/
theorem orders_examples :
    (∀ J K : ℕ, 1 ≤ J → 1 ≤ K →
      dOrder 0 2 (fun r => if r = 1 then J else K) 1 = J + K - 1 ∧
      dOrder 0 2 (fun r => if r = 1 then J else K) 2 = K) ∧
    (∀ M m : ℕ, 1 ≤ m → m ≤ M →
      dOrder 0 M (fun _ => 1) m = M - m + 1 - (if m = 1 then 1 else 0)) ∧
    ((List.range 4).map (fun i => dOrder 2 4 (fun r => [0, 3, 2, 3, 2].getD r 0) (i + 1)) =
      [11, 9, 7, 4]) ∧
    ((List.range 4).map (fun i => dOrder 0 4 (fun r => [0, 3, 2, 3, 2].getD r 0) (i + 1)) =
      [9, 7, 5, 2]) :=
  orders_examples_proof

/-! ### Theorem 1.3(2) — the sharpness construction (Section 6.1, proof of Theorem 6.2) -/

/-- Section 6.1, the Vandermonde property: for `t ≥ 1` distinct nonzero integer speeds there are nonzero
integers `k_i` with `Σ k_i b_i^r = 0` at the `t − 1` consecutive orders `s < r < s + t`, while the moments
immediately below (`r = s`) and above (`r = s + t`) are nonzero. -/
theorem vandermonde_property {t : ℕ} (b : Fin t → ℤ) (ht : 0 < t) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : Fin t → ℤ, (∀ i, k i ≠ 0) ∧
      (∀ r, s < r → r < s + t → ∑ i, k i * b i ^ r = 0) ∧
      ∑ i, k i * b i ^ s ≠ 0 ∧ ∑ i, k i * b i ^ (s + t) ≠ 0 :=
  vandermonde_proof b ht hb hb0 s

/-- Section 6.1, display (6.2): applying the Vandermonde property to the first `v − s` speeds gives
`l_{v,i}` supported exactly on `i ≤ v − s`, with `B_{v,r} = Σ_i l_{v,i} b_i^r = 0` for `s < r < v`,
`B_{v,v} ≠ 0`, and the lower neighbouring moment `B_{v,s} ≠ 0`. -/
theorem vandermonde_prefix {n : ℕ} (b : Fin n → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (s v : ℕ) (hsv : s < v) (hv : v ≤ s + n) :
    ∃ k : Fin n → ℤ, (∀ i : Fin n, k i ≠ 0 ↔ (i : ℕ) < v - s) ∧
      (∀ r, s < r → r < v → ∑ i, k i * b i ^ r = 0) ∧
      ∑ i, k i * b i ^ s ≠ 0 ∧ ∑ i, k i * b i ^ v ≠ 0 :=
  prefix_vandermonde_proof b hb hb0 s v hsv hv

/-- Section 6.1, the display before (6.2): `[n^r] Σ_j k_j P(a_j n) = (Σ_j k_j a_j^r) [n^r] P(n)`. -/
theorem phase_coefficient {n : ℕ} (b k : Fin n → ℤ) (P : ℝ[X]) (r : ℕ) :
    (∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).coeff r = ((∑ i, k i * b i ^ r : ℤ) : ℝ) * P.coeff r :=
  phase_coeff_proof b k P r

/-- Section 6.1, stage 1: with `k` from the Vandermonde property killing orders `s + 1, …, s + J − 1`, the
stage-1 phase `Σ_j k_j P(a_j n)` of any polynomial `P` of degree at most `d_1 = s + J − 1` has degree at
most `s`, and its order-`s` coefficient is nonzero exactly when that of `P` is. -/
theorem first_stage_degree {n : ℕ} (b : Fin n → ℤ) (hn : 0 < n) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0) ∧ ∑ i, k i * b i ^ s ≠ 0 ∧
      ∀ P : ℝ[X], P.natDegree ≤ s + n - 1 →
        (∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).natDegree ≤ s ∧
        ((∑ i, C (k i : ℝ) * P.comp (C (b i : ℝ) * X)).coeff s ≠ 0 ↔ P.coeff s ≠ 0) :=
  first_stage_proof b hn hb hb0 s

/-- Section 6.1, stage `m ≥ 2` and display (6.2): for an incoming phase `Q` of degree at most
`d = s + J_m`, the tori `v` at the active degrees `s < v` of `Q`, with the prefix coefficients `l_{v,i}`
and rotations `β_v = −v! u_v / B_{v,v}`, cancel every coefficient of degree `s < r ≤ d` for every point. -/
theorem adaptive_stage_degree {n : ℕ} (b : Fin n → ℤ) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (s : ℕ) :
    ∃ k : ℕ → Fin n → ℤ,
      (∀ v, s < v → v ≤ s + n →
        (∀ i : Fin n, k v i ≠ 0 ↔ (i : ℕ) < v - s) ∧
        (∀ r, s < r → r < v → ∑ i, k v i * b i ^ r = 0) ∧
        ∑ i, k v i * b i ^ s ≠ 0 ∧ ∑ i, k v i * b i ^ v ≠ 0) ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ s + n →
        ∃ β : ℕ → ℝ,
          (∀ v ∈ Q.support.filter (s < ·),
            β v = -(v.factorial : ℝ) * Q.coeff v / ((∑ i, k v i * b i ^ v : ℤ) : ℝ) ∧ β v ≠ 0) ∧
          ∀ y : ℕ → ℕ → ℝ,
            (Q + ∑ v ∈ Q.support.filter (s < ·),
              ∑ i, C (k v i : ℝ) * (skewPhase v (β v) (y v)).comp (C (b i : ℝ) * X)).natDegree ≤ s :=
  adaptive_skew_proof b hb hb0 s

/-- Section 6.1: `R_{d,α}` is invertible and preserves Haar measure on `𝕋^d`. -/
theorem skew_shift_haar (d : ℕ) (α : ℝ) :
    Function.Bijective (skewShift d α) ∧ MeasurePreserving (skewShift d α) volume volume :=
  skew_shift_haar_proof d α

/-- `skewIter d α n` is the `n`-th iterate of `R_{d,α}` for every `n ∈ ℤ` (it starts at the identity
and each step applies `R_{d,α}`; with `skew_shift_haar` this determines it). -/
theorem skew_shift_iterate (d : ℕ) (α : ℝ) :
    (∀ x, skewIter d α 0 x = x) ∧
    ∀ (n : ℤ) (x : Fin d → UnitAddCircle), skewIter d α (n + 1) x = skewShift d α (skewIter d α n x) :=
  skew_shift_iterate_proof d α

/-- Section 6.1, the display defining `P_{d,x,α}`: for every `n ∈ ℤ`, the last coordinate of `R_{d,α}^n x` is represented
modulo `1` by `P_{d,x,α}(n) = x_d + Σ_{r=1}^{d-1} C(n,r) x_{d-r} + α C(n,d)`, a real polynomial in `n` of
degree at most `d` with `[n^d] = α / d!` (real lifts `x̃` of the coordinates; `skewPhase` lists them as
`x_d, x_{d-1}, …`). -/
theorem skew_shift_last_coordinate (d : ℕ) (hd : 0 < d) (α : ℝ) (x : Fin d → ℝ) :
    (skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).natDegree ≤ d ∧
    (skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).coeff d =
      α / (d.factorial : ℝ) ∧
    ∀ n : ℤ, lastCoord (skewIter d α n (fun i => (x i : UnitAddCircle))) =
      (((skewPhase d α (fun r => if r < d then x ⟨d - 1 - r, lt_of_le_of_lt (Nat.sub_le (d - 1) r) (Nat.sub_lt hd Nat.one_pos)⟩ else 0)).eval
        (n : ℝ) : ℝ) : UnitAddCircle) :=
  skew_shift_last_coordinate_proof d hd α x

/-- Theorem 1.3(2), phase form (Section 6.1): in the nested order (stage-1 frequencies first; after
each incoming phase, the next stage's speeds, then frequencies and rotations, then its point), the
phase is reduced to degree at most `s_1, s_2, …` and finally cancelled by a binomial phase
`P_{q,z,γ}` of degree at most `q`. -/
theorem thm_1_3_2_phase_chain {n : ℕ} (b : Fin n → ℤ) (hn : 0 < n) (hb : Function.Injective b)
    (hb0 : ∀ i, b i ≠ 0) (q : ℕ) (ns : List ℕ) :
    ∃ k : Fin n → ℤ, (∀ i, k i ≠ 0) ∧ ∑ i, k i * b i ^ (q + ns.sum) ≠ 0 ∧
      ∀ (α : ℝ) (x : ℕ → ℝ),
        (∑ i, C (k i : ℝ) * (skewPhase (q + ns.sum + n - 1) α x).comp (C (b i : ℝ) * X)).natDegree ≤
          q + ns.sum ∧
        adaptiveTail q ns (∑ i, C (k i : ℝ) * (skewPhase (q + ns.sum + n - 1) α x).comp (C (b i : ℝ) * X)) :=
  polynomial_chain_proof b hn hb hb0 q ns

/-- Section 6.1, stage 1 (the paragraph after the coefficient display): for an irrational rotation `α`, for
almost every point (real lifts of the coordinates of `𝕋^{d}`, Lebesgue measure), the indexed family of `1` and the
positive-degree coefficients `u_r` (`1 ≤ r ≤ s`, `Σ_j k_j a_j^r ≠ 0`) of the stage-1 phase is linearly
independent over `ℚ`. Holds for all integers `k`, speeds `b` and `s ≤ d`. -/
theorem stage1_generic_independence {n : ℕ} (b k : Fin n → ℤ) (s d : ℕ) (hsd : s ≤ d) (α : ℝ)
    (hα : Irrational α) :
    ∀ᵐ x : PhasePoints {d},
      ratFree (residualPhase b (fun _ => k) {d} 0 (fun _ => α) x).coeff
        (fun r => 0 < r ∧ r ≤ s ∧ ∑ i, k i * b i ^ r ≠ 0) :=
  first_generic_proof b k s d hsd α hα

/-- Section 6.1, stage `m ≥ 2` (the paragraph after (6.2)): if `1` and the active positive-degree coefficients
of the incoming phase are linearly independent over `ℚ`, then for almost every point of the new tori (real
lifts, Lebesgue measure) so are `1` and the residual coefficients at every degree in
`E_m = {1 ≤ r ≤ s : u_r ≠ 0 or B_{v,r} ≠ 0 for some v}`. Holds for all `k`, `β` and tori `v > s`. -/
theorem later_stage_generic_independence {A : Finset ℕ} {n : ℕ} (b : Fin n → ℤ) (k : ℕ → Fin n → ℤ)
    (Q : ℝ[X]) (β : ℕ → ℝ) (s : ℕ) (hA : ∀ v ∈ A, s < v)
    (hQ : ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0)) :
    ∀ᵐ x : PhasePoints A,
      ratFree (residualPhase b k A Q β x).coeff
        (fun r => 0 < r ∧ r ≤ s ∧ (Q.coeff r ≠ 0 ∨ ∃ v ∈ A, ∑ i, k v i * b i ^ r ≠ 0)) :=
  later_generic_proof b k Q β s hA hQ

/-- Section 6.1, stage `m ≥ 2`: the rotations `β_v = −v! u_v / B_{v,v}` (`v` active, `B_{v,v} ≠ 0`) form, with `1`,
a family linearly independent over `ℚ` whenever `1` and the active coefficients `u_v` are (the rational
independence behind "`T_m` is ergodic"; ergodicity itself is not stated here). -/
theorem rotations_rationally_independent {Q : ℝ[X]} {β : ℕ → ℝ} {s : ℕ} (B : ℕ → ℤ)
    (hQ : ratFree Q.coeff (fun r => 0 < r ∧ Q.coeff r ≠ 0))
    (hB : ∀ v ∈ Q.support.filter (s < ·), B v ≠ 0)
    (hβ : ∀ v ∈ Q.support.filter (s < ·), β v = -(v.factorial : ℝ) * Q.coeff v / (B v : ℝ)) :
    ratFree β (fun v => v ∈ Q.support.filter (s < ·)) :=
  rotations_free_proof B hQ hB hβ

/-- Theorem 1.3(2), the identity `u_n ∏_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1` for all `n ∈ ℤ`
(Section 6.1): for `M ≥ 2` blocks of sizes `J_1, …, J_M ≥ 1` and distinct nonzero stage-1 speeds, there
are nonzero frequencies `k_j` such that for EVERY rotation `α` and EVERY point `x` of `𝕋^{d_1}`
(`d_1 = J_1 + s_1 − 1`), the observables `f_{1,j}(x) = 𝐞(k_j x_{d_1})` under `R_{d_1,α}` start a chain
that closes in the nested order of `ChainCloses`. Ergodicity, the almost-everywhere conditions and the
orthogonality to `Z_{d_m − 1}` are not part of this statement. -/
theorem thm_1_3_2_identity (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J) (a : Fin J₁ → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) :
    ∃ k : Fin J₁ → ℤ, (∀ j, k j ≠ 0) ∧
      ∀ (α : ℝ) (x : Fin (J₁ + (q + rest.sum) - 1) → UnitAddCircle),
        ChainCloses q rest (fun n => ∏ j : Fin J₁,
          fourier (k j) (lastCoord (skewIter (J₁ + (q + rest.sum) - 1) α (a j * n) x))) :=
  thm_1_3_2_identity_proof q J₁ rest hJ₁ hM hrest a ha ha0

/-- Section 6.1 (after the definition of `R_{d,α}`): a finite product `∏_{v ∈ V} R_{v,β_v}` is ergodic (for the product of
the Haar measures) whenever the indexed family `(1, (β_v)_{v ∈ V})` is linearly independent over `ℚ`. -/
theorem skew_product_ergodic (V : Finset ℕ) (β : ℕ → ℝ) (hβ : ratFree β (fun v => v ∈ V)) :
    Ergodic (fun y : (v : V) → Fin (v : ℕ) → UnitAddCircle =>
      fun v => skewShift (v : ℕ) (β v) (y v)) volume :=
  skew_product_ergodic_proof V β hβ

/-- Section 6.1 (after the definition of `R_{d,α}`), the step behind the orthogonality to `Z_{r−1}`: on a product
`∏_{v ∈ V} R_{v,β_v}` with `(1, (β_v))` linearly independent over `ℚ`, every character whose highest occupied coordinate
index across all blocks is `r ≥ 1` has `‖χ‖_{U^r} = 0`, with the uniformity seminorms of display (4.1) (`c = 1`;
`uniformityPower` stores `‖χ‖_{U^r}^{2^r}`). The passage from `‖χ‖_{U^r} = 0` to `𝔼(χ ∣ Z_{r−1}) = 0` is display (4.2),
used in `theorem_1_3_part2`. -/
theorem skew_character_uniformity (V : Finset ℕ) (β : ℕ → ℝ)
    (hβ : ratFree β (fun v => v ∈ V)) (r : ℕ) (hr : 0 < r)
    (k : (v : V) → Fin (v : ℕ) → ℤ)
    (hmax : ∀ (v : V) (i : Fin (v : ℕ)), r ≤ i.val → k v i = 0)
    (hocc : ∃ (v : V) (i : Fin (v : ℕ)), i.val + 1 = r ∧ k v i ≠ 0) :
    uniformityPower volume
      (fun (h : ℤ) (x : (v : V) → Fin (v : ℕ) → UnitAddCircle) v =>
        skewIter (v : ℕ) (β v) h (x v)) r
      (fun x => ∏ v : V, ∏ i : Fin (v : ℕ), fourier (k v i) (x v i)) = 0 :=
  skew_character_uniformity_proof V β hβ r hr k hmax hocc

/-- Theorem 1.3(2) in the printed nested order (Section 6.1): there are nonzero stage-1 frequencies `k_j` such that
for every irrational `α` and almost every `x_1 ∈ 𝕋^{d_1}` (Haar measure), at each later stage, for its speeds there
are tori `v ∈ V ⊆ (s_m, d_m]` with `d_m ∈ V`, rotations `β_v` with `(1, (β_v)_{v ∈ V})` linearly independent over `ℚ`
and frequencies with `l_{d_m,i} ≠ 0`, such that for almost every point of `∏_{v ∈ V} 𝕋^v` (Haar measure) the chain
continues; after the last stage `u_n = 𝐞(Q(n))` with `deg Q ≤ q` gives `u_n ∏_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`
for all `n ∈ ℤ`. See `theorem_1_3_part2` for the full version including orthogonality to `Z_{d_m − 1}` and the
`q`-step nilsequence realization of `u_n`. -/
theorem thm_1_3_2_nested (q J₁ : ℕ) (rest : List ℕ) (hJ₁ : 0 < J₁) (hM : rest ≠ [])
    (hrest : ∀ J ∈ rest, 0 < J) (a : Fin J₁ → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) :
    ∃ k : Fin J₁ → ℤ, (∀ j, k j ≠ 0) ∧
      ∀ (α : ℝ), Irrational α →
        ∀ᵐ x : Fin (J₁ + (q + rest.sum) - 1) → UnitAddCircle,
          IndependentChain q rest (fun n => ∏ j : Fin J₁,
            fourier (k j) (lastCoord (skewIter (J₁ + (q + rest.sum) - 1) α (a j * n) x))) :=
  independent_chain_proof q J₁ rest hJ₁ hM hrest a ha ha0

/-- Section 6.1, end of the proof of Theorem 6.2: for `q ≥ 1`, the group `G = ℝ^q ⋊_A ℤ` with
`(v, k)(w, m) = (v + A^k w, k + m)`, where `A` is the unipotent linear part of `R_{q,γ}`, has
`G_{j+1} ⊆ (A − I)^j ℝ^q × {0}` for `j ≥ 1` (Mathlib's `lowerCentralSeries j` is the paper's `G_{j+1}`), so `G_{q+1}`
is trivial and its nilpotency step is at most `q`. See `poly_phase_isNilsequenceOfStep` and `theorem_1_3_part2` for
the nilmanifold realization `G/(ℤ^q ⋊_A ℤ) ≅ 𝕋^q` showing `u_n = 𝐞(−Q(n))` is a `q`-step nilsequence. -/
theorem nil_group_step (q : ℕ) (hq : 1 ≤ q) :
    (∀ (v w : Fin q → ℝ) (k m : ℤ), NilG.mk v k * NilG.mk w m =
      NilG.mk (v + Multiplicative.toAdd ((skewAut q ^ k) (Multiplicative.ofAdd w))) (k + m)) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ g ∈ (⊤ : Subgroup (NilG q)).lowerCentralSeries j,
      Multiplicative.toAdd g.right = 0 ∧ Multiplicative.toAdd g.left ∈ (nilShift q ^ j).range) ∧
    (⊤ : Subgroup (NilG q)).lowerCentralSeries q = ⊥ :=
  ⟨fun v w k m => nilG_mul_eq v w k m, fun _ hj _ hg => nilG_lowerCentralSeries_sharp q hj hg,
    nilG_lowerCentralSeries_proof q hq⟩

/-! ### Section 6.2 — the complete Hölder range -/

/-- Section 6.2, display (6.5): telescoping the product difference and Hölder's inequality for the
normalized counting measure on `{0, …, N−1}`. Slots `s ∈ ι` have exponents `1 ≤ p_s < ∞` with truncations
`|g_s| ≤ |f_s|`; slots `t ∈ κ` are the `p = ∞` slots (no remainder), bounded by `C_t`; `Σ_s 1/p_s ≤ 1`. -/
theorem holder_telescope {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (N : ℕ) (hN : 0 < N)
    (u : ℕ → ℂ) (U : ℝ) (hu : ∀ n, ‖u n‖ ≤ U)
    (f g : ι → ℕ → ℂ) (hgf : ∀ s n, ‖g s n‖ ≤ ‖f s n‖)
    (h : κ → ℕ → ℂ) (C : κ → ℝ) (hh : ∀ t n, ‖h t n‖ ≤ C t)
    (p : ι → ℝ) (hp : ∀ s, 1 ≤ p s) (hsum : ∑ s, 1 / p s ≤ 1) :
    ‖cesaro N (fun n => u n * (∏ s, f s n) * ∏ t, h t n) -
        cesaro N (fun n => u n * (∏ s, g s n) * ∏ t, h t n)‖ ≤
      U * (∏ t, C t) * ∑ s₀, (cesaro N (fun n => ‖f s₀ n - g s₀ n‖ ^ p s₀)) ^ (1 / p s₀) *
        ∏ s ∈ Finset.univ.erase s₀, (cesaro N (fun n => ‖f s n‖ ^ p s)) ^ (1 / p s) :=
  holder_telescope_proof N hN u U hu f g hgf h C hh p hp hsum

/-- Section 6.2, the last step of the Hölder truncation: if every truncated average `A^{(R)}_N`
converges as `N → ∞` and `limsup_N |A_N − A^{(R)}_N| ≤ ε_R` with `ε_R → 0`, then `A_N` converges. -/
theorem truncation_limit (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (ε : ℕ → ℝ)
    (hB : ∀ R, ∃ L, Tendsto (B R) atTop (𝓝 L))
    (hbound : ∀ R, ∀ δ > 0, ∀ᶠ N in atTop, ‖A N - B R N‖ ≤ ε R + δ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ L, Tendsto A atTop (𝓝 L) :=
  truncation_limit_proof A B ε hB hbound hε

/-- Proof of Corollary 6.3, display (6.7): if `𝔼(f ∣ 𝒵) = 0` and `f = f^{(R)} + r^{(R)}`, then
`|f − (f^{(R)} − 𝔼(f^{(R)} ∣ 𝒵))| ≤ |r^{(R)}| + 𝔼(|r^{(R)}| ∣ 𝒵)` almost everywhere, for any sub-σ-algebra
`𝒵` (the paper uses `𝒵 = Z_d(T_m)`). -/
theorem centered_tail {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f fR r : Ω → ℂ) (hf : Integrable f μ) (hr : Integrable r μ)
    (hdecomp : f = fR + r) (hcent : μ[f|m] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ‖f x - (fR x - μ[fR|m] x)‖ ≤ ‖r x‖ + μ[fun y => ‖r y‖|m] x :=
  centered_tail_proof hm f fR r hf hr hdecomp hcent

end ReturnTimesLean
