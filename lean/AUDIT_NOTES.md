# Audit notes

Notes on proof-route choices, real-object definitions, and exact external-input parameterization.

## 1. Typed `PublishedInputs` and `HK05_CFH11_Display42` (zero custom postulates)

No extra-kernel postulates are declared anywhere in the project. Every declaration audited in `AUDIT.md` depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **`theorem_1_3_part2`** depends **only** on the single classical Host–Kra characterization `HK05_CFH11_Display42` (`[CFH11, (10)]` & `[HK05, Lem. 4.3, (11)]`, display (4.2): $`\|f\|_{U^{k+1}(T)} = 0 \iff \mathbb{E}_\mu(f \mid Z_k(T)) = 0`$). It is completely independent of `[GHWXZ26]` and all other fields of `PublishedInputs`.
- **`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`, `corollary_1_4_part1`, `corollary_1_4_part2`** take the typed `Prop` record `PublishedInputs` defined in `ReturnTimesLean/Defs/ChallengeDefs.lean` (and mirrored verbatim in `RegistryChallenge.lean`). Its 19 fields collect cited external results from five published papers (`[HK05]`, `[CFH11]`, `[HK09]`, `[ZK14]`, `[ZK18]`) and one preprint of December 2026 (`[GHWXZ26]`).
  - **Vanishing form of display (5.3) proved in Lean** (`ReturnTimes.display_5_3_joint_eq_iterated` in `ReturnTimesLean/Proofs/Display53.lean`, given `PublishedInputs`): proves that the iterated Cesàro average tends to $`0`$ if and only if the joint `[0, H)^l` cube average tends to $`0`$, derived directly from `hk09_shift_seminorm` (`[HK09, Def. 2.3, Prop. 2.2, §2.2.2 & (10)–(11)]`), `cfh11_onesided_recursion` (`[CFH11, §2.2, (5)–(6)]`), and Birkhoff's ergodic theorem (`Infra/Birkhoff.lean`).
  - **Five of the 19 fields combine or extend cited statements:**
    1. `hk05_factor_functoriality` combines `[HK05, Prop. 4.6]` with display (4.2) to state functoriality of conditional expectations onto $`Z_k`$.
    2. `hk05_zinf_le_distal` combines `[HK05, Lem. 6.2 & Prop. 6.3]` with `[GHWXZ26, (2.6)]` to deduce $`Z_\infty(S) \subseteq D(S)`$ (derived in one sentence in the paper).
    3. `cfh11_ergodic_disint` states the `[CFH11, (9)]` / `[ZK18, (2.2)]` disintegration of `uniformityPowerMod` for arbitrary measurable families of $`S`$-invariant probability measures disintegrating $`\nu`$, including $`l = 1`$ with any $`c \neq 0`$ (the paper derives the $`l = 1`$ ergodic disintegration case directly).
    4. `cfh11_nil_approx` packages `[CFH11, Prop. 3.1 & Cor. 3.7]` and `[HK05, Thm. 10.1]` already including the bound $`|\psi| \le 1`$ and the extension of the nilsequence from $`\mathbb{N}`$ to $`\mathbb{Z}`$.
    5. `ghwxz26_lem_3_2_prop_4_1` existentially couples `[GHWXZ26, Lem. 3.2]` (for every measure-preserving `T₁`, without assuming ergodicity) and `[GHWXZ26, Prop. 4.1]` via a shared joining-regularity predicate, matching the paper's exact use in Section 3 without naming the internal class `ℋ(T^b, D)`.
  - **Scope of the remaining `[GHWXZ26]` fields (outside those five):** In `[GHWXZ26]`, Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing, and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power`, and `ghwxz26_rwm_disjoint` (the paper also mentions ergodic decomposition in Lemma 3.4, although the cited convergence result already applies). For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it; the paper uses the basis in Lemma 6.1, while the Lean proof uses only the bound from this field.

## 2. Proof-route choices

- **Section 2 bypassed via empty orbit + Theorem 5.5:** Section 2 of the manuscript (Lemma 2.1, Proposition 2.2, Theorem 2.3, Proposition 2.4) gives a direct proof for one ergodic system; its four results are neither stated nor assumed in Lean. Instead, `MainTheorems.lean` starts from `emptyOrbit` (`r = 0`) and applies `thm_5_5_closure` directly, as permitted by the manuscript.
- **Host–Kra factors (`hostKraFactor`, `hostKraInfFactor`, `hostKraFactorGeneral`):** defined non-circularly via inductively constructed Host–Kra cube measures `cubeMeasure` (relative independent squares `relIndepSquare` over invariant σ-algebras `cubeShift`) and the non-origin face σ-algebra `faceSigma`, so `HK05_CFH11_Display42` is a genuine mathematical theorem rather than a tautology. `MainObjectsConsistency.lean` proves `display42At_zero` unconditionally for $`k = 0`$ on every standard invertible system.
- **Nilmanifolds and nilsequences (`Nilrotation`, `IsBasicNilsequence`, `IsNilsequenceOfStep`, `IsNilsequence`):** defined using Mathlib's real finite-dimensional `LieGroup 𝓘(ℝ, E) ∞ G`, nilpotency condition `(⊤ : Subgroup G).lowerCentralSeries q = ⊥` (Mathlib's `lowerCentralSeries q` is the paper's $`G_{q+1}`$), discrete cocompact subgroup `Γ`, and continuous functions on `G ⧸ Γ`, matching `[HK09, Definition 1.2]`. `NilManifoldRealization.lean` unconditionally constructs the Lie group $`\mathbb{R}^q \rtimes_A \mathbb{Z}`$ and discrete cocompact lattice $`\mathbb{Z}^q \rtimes_A \mathbb{Z}`$ with $`(\mathbb{R}^q \rtimes_A \mathbb{Z})/(\mathbb{Z}^q \rtimes_A \mathbb{Z}) \cong \mathbb{T}^q`$, proving `poly_phase_isNilsequenceOfStep`.
- **Non-invertible orbit steps (`orbitStep`):** agrees with `T^[k.toNat]` for $`k \ge 0`$ and with `(e.symm)^[(-k).toNat]` when $`T`$ is invertible (`SpeedsAdmissible`), allowing unified statements of Theorems 1.1 and 1.2 across invertible and non-invertible systems.

## 3. Auxiliary and sharpness proofs (original unconditional library)

- `Proofs/Vandermonde.lean`: constructs the integer frequency weights by inverting the Vandermonde matrix over $`\mathbb{Q}`$ (`Matrix.det_vandermonde`) and clearing denominators.
- `Proofs/SkewPhase.lean` and `Proofs/Torus.lean`: proves `skew_shift_iterate` and `skew_shift_last_coordinate` by induction on `n : ℤ` using generalized binomial coefficients `Ring.choose`.
- `Proofs/GenericPhase.lean`: establishes `stage1_generic_independence` and `later_stage_generic_independence` by showing each nontrivial rational relation defines a proper affine hyperplane of Lebesgue measure zero, then taking a countable union over $`\mathbb{Q}`$-linear relations.
- `Proofs/Ergodic.lean` and `Proofs/Uniformity.lean`: proves `skew_product_ergodic` and `skew_character_uniformity` by Fourier analysis on $`\prod_{v \in V} \mathbb{T}^v`$ and induction on the highest occupied coordinate index.
- `Proofs/NilGroup.lean`: proves `nil_group_step` via the semidirect product `NilG q := Multiplicative (Fin q → ℝ) ⋊[skewAction q] Multiplicative ℤ` and induction on the lower central series.
- `Proofs/Holder.lean`, `Proofs/Truncation.lean`, `Proofs/CenteredTail.lean`: proves the complete Hölder-range telescoping bound (`holder_telescope`), truncation limit (`truncation_limit`), and centered tail inequality (`centered_tail`) for Section 6.2.

## 4. Upstream Lean adaptations

- `ReturnTimesLean/Infra/ErgodicDecomposition.lean`: adapted from `lacey-gatech/CantorSzemeredi` (`Proof/ErgodicDecomposition.lean`, Apache-2.0).
- `ReturnTimesLean/Infra/Birkhoff.lean`: adapted from `StatLean` (`StatLean/TimeSeries/ForMathlib/Ergodic/Birkhoff.lean`, Apache-2.0).
