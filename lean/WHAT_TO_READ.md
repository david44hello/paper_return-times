# What to read

[Paper/Statements.lean](ReturnTimesLean/Paper/Statements.lean) exports all **29** main and supporting theorem statements of the paper: all **7** main numbered results (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`, `theorem_1_3_part2`, `corollary_1_4_part1`, `corollary_1_4_part2`, also compared in [RegistryChallenge.lean](RegistryChallenge.lean)) together with all **22** unconditional auxiliary and sharpness declarations (`orders_formula` through `centered_tail`). [The map](CLAIM_MAP.tsv) gives the scope of numbered results and selected printed claims. [AUDIT.md](AUDIT.md) lists the kernel axioms Lean reports for every mapped declaration. [AUDIT_NOTES.md](AUDIT_NOTES.md) summarizes proof choices and selected hypotheses. The complete `PublishedInputs` record is in [ChallengeDefs.lean](ReturnTimesLean/Defs/ChallengeDefs.lean).

Comments inside the Lean library files are short navigational summaries. What is proved is the Lean statement itself (including all hypotheses and typeclass binders in its elaborated type).

## What is proved

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom postulates.

### Main results of the paper (all exported in [Paper/Statements.lean](ReturnTimesLean/Paper/Statements.lean) and compared in [RegistryChallenge.lean](RegistryChallenge.lean))

All statements live on the paper's real mathematical objects (`orbitStep`, `intIter`, `cesaro`, non-circular cube-measure Host–Kra factors `hostKraFactor` and `hostKraFactorGeneral`, and real Lie-group nilmanifolds / nilsequences `IsNilsequenceOfStep` / `IsNilsequence`; spaces live in Lean's universe `Type`):

- **Theorem 1.1 (`theorem_1_1`)** & **Theorem 1.2 (`theorem_1_2`)**: two-system and arbitrary finite-chain iterated multilinear return times across the complete Hölder duality range $`\sum_m \sum_j 1/p_{m,j} \le 1`$, with arbitrary integer speeds for invertible maps and nonnegative integer speeds for non-invertible maps (covering non-ergodic and non-standard systems), and simultaneous convergence against every nilsequence. Parameterized by `PublishedInputs`.
- **Theorem 1.3(1) (`theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`)**: for arbitrary finite chains of standard invertible systems with pairwise distinct nonzero speeds in each stage on the complete Hölder duality range, orthogonality of one observable in stage $`m`$ to $`Z_{d_m}(T_m)`$ ($`d_m = q + \sum_{r=m}^M J_r - \mathbf{1}_{m=1}`$) forces vanishing against every $`q`$-step nilsequence; together with the non-standard ergodic target clause at $`M = 2, q = 0`$ (standard invertible source, pairwise distinct nonzero speeds on both sides, using `hostKraFactorGeneral`). Parameterized by `PublishedInputs`; sharpness comes from `theorem_1_3_part2`.
- **Theorem 1.3(2) (`theorem_1_3_part2`)**: for pairwise distinct nonzero speeds, stage 1 is an ergodic toral skew-shift on $`\mathbb{T}^{d_1}`$ and each later stage yields an ergodic standard invertible system with unimodular observables orthogonal to $`Z_{d_m - 1}(T_m)`$. After the last point is chosen, there is a single $`q`$-step nilsequence $`u`$ satisfying $`u_n \prod_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`$. Lean constructs the compact quotient and proves the torus projection and translation identities. A homeomorphism of the quotient with the torus is outside the formalization. Parameterized **only** by the single classical Host–Kra characterization `HK05_CFH11_Display42` (completely independent of `[GHWXZ26]`).
- **Corollary 1.4 (`corollary_1_4_part1`, `corollary_1_4_part2`)**: resolution of the Assani–Folks–Moore problem `[AFM25, Eq. (3)]` and Problem 6 of Fornal–Krause `[FK26, p. 17]`. Parameterized by `PublishedInputs`.

### Unconditional proofs (zero external hypotheses)

Proved from Lean's three standard axioms and Mathlib alone, with no hypothesis record:

- **All 22 auxiliary and sharpness declarations**: orders formula (`orders_formula`, `orders_examples`), skew-shift Haar invariance, iterates, ergodicity, `U^r`-uniformity vanishing, Vandermonde phase cancellation, generic rational independence, nilpotency step of $`\mathbb{R}^q \rtimes_A \mathbb{Z}`$, pointwise & nested identities (`thm_1_3_2_identity`, `thm_1_3_2_phase_chain`, `thm_1_3_2_nested`), Hölder telescoping (`holder_telescope`), truncation limit (`truncation_limit`), and centered tail (`centered_tail`).
- **Nilmanifold realization (`ReturnTimes.poly_phase_isNilsequenceOfStep`)**: constructs the Lie group $`\mathbb{R}^q \rtimes_A \mathbb{Z}`$, discrete cocompact lattice $`\mathbb{Z}^q \rtimes_A \mathbb{Z}`$, and compact quotient. The projection and translation identities give `poly_phase_isNilsequenceOfStep` for polynomial phases of degree at most `q`.
- **Appendix A (`ReturnTimes.lem_A_1_fz_dichotomy`, `ReturnTimes.lem_A_2_rel_tower`, `ReturnTimes.lem_A_3_part1`, `ReturnTimes.lem_A_3_part3`)**: existence of a distal factor over which the system is relatively weakly mixing, Lemma A.2 in the inductive form `IsDistalOver` over `Z_∞(Y, S)` (with compact extensions and limits of increasing sequences indexed by `ℕ`; it does not state the existence of an explicit ordinal-indexed tower), the bounded fiberwise orthonormal basis of Lemma A.3(1) (without the claim `e_r ∈ M`), and Lemma A.3(3) for bounded `g` when `Z_∞(S) ⊆ A`. Not stated in Lean: maximality of `D` and the module orthogonal to `L^2(A)` in Lemma A.1 (a private lemma gives a weaker form); an explicit ordinal-indexed tower in Lemma A.2; `e_r ∈ M` in Lemma A.3(1); the `√d ‖g‖_∞` bound in Lemma A.3(2); and density in Lemma A.3(3) without `Z_∞(S) ⊆ A`. ("Finite rank" in `IsFiniteRankModule` means finitely many generators inside `M`.)
- **Limit stage of transfinite distal induction (`ReturnTimes.prop_4_4_limit_stage`, for increasing sequences indexed by `ℕ`; the step to a cofinal sequence is not stated)** and **admissible-orbit progression stability (`ReturnTimes.admissibleOrbit_prog`)**, plus Mathlib-based infrastructure for Birkhoff's pointwise ergodic theorem (`Infra/Birkhoff.lean`, adapted from `StatLean`, Apache-2.0), ergodic decomposition (`Infra/ErgodicDecomposition.lean`, adapted from `lacey-gatech/CantorSzemeredi`, Apache-2.0), van der Corput (`Infra/VanDerCorput.lean`), and two-sided natural extensions (`Infra/NaturalExtension.lean`).

### Intermediate numbered results (Sections 3–6, parameterized by `PublishedInputs`)

- Weighted distal reduction (`thm_3_2_distal_red`, `lem_3_4_sel_exist`, plus `lem_3_5_part1/2/3` and private `prop_3_6_add_indep`).
- Uniformity control for measurable 1-bounded representatives and, in Part 2, arbitrary 1-bounded weights and transfinite distal convergence (`prop_4_1_part1/2`, `prop_4_2_base_zinf`, `prop_4_3_compact_step`, `thm_4_5_distal_conv`, `cor_4_6_target_zk`).
- Vanishing form of display (5.3) (`display_5_3_joint_eq_iterated`, derived in `Proofs/Display53.lean` from `hk09_shift_seminorm`, `cfh11_onesided_recursion`, and Birkhoff's ergodic theorem).
- Transfer, simultaneous nilsequence convergence, and admissibility closure (`thm_5_1_transfer`, `lem_5_2_sim_nil`, `lem_5_3_closure_ac`, `lem_5_4_closure_b`, `thm_5_5_closure`).
- Modified seminorms and bounded-observable Host–Kra orders (`lem_6_1_mod_seminorm`, `thm_6_2_one_block`, `thm_6_2_propagate`, `thm_6_2_nonstandard_target_bounded`).

## What is taken as given (`PublishedInputs` and `HK05_CFH11_Display42`)

All six main theorems taking `hPub` are parameterized by `PublishedInputs`—which collects 19 hypotheses from five published papers (`[HK05]`, `[CFH11]`, `[HK09]`, `[ZK14]`, `[ZK18]`) and one preprint of December 2026 (`[GHWXZ26]`), of which five fields include six short steps of this paper (`hk05_factor_functoriality`, `hk05_zinf_le_distal`, `cfh11_ergodic_disint` including `l = 1` and `c ≠ 0`, `cfh11_nil_approx` including the bound `1` and agreement with a two-sided nilsequence at positive indices, and `ghwxz26_lem_3_2_prop_4_1` taking Lemma 3.2 for every standard invertible measure-preserving `T₁` without ergodicity)—and `theorem_1_3_part2` is parameterized by `HK05_CFH11_Display42` alone. The paper’s measurable uniform row bounds `C_N` are also assumed in `ghwxz26_lem_3_2_prop_4_1`. They lie in `[0,1]`, bound the conditional averages of row maxima for each admissible matrix almost everywhere, and have integrals tending to zero. The paper uses continuity in the matrix and a countable supremum to establish measurability. In `[GHWXZ26]`, Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing, and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power`, and `ghwxz26_rwm_disjoint` (our paper also invokes ergodic decomposition in Lemma 3.4, although the cited convergence result already applies). For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it; the paper uses the basis in Lemma 6.1, while the Lean proof uses only the bound from this field. No main theorem of the paper is assumed, and the Lean project declares zero custom postulates.

## What is not formalized

Section 2 is the paper's direct proof for one ergodic system (Lemma 2.1, Proposition 2.2, Theorem 2.3, Proposition 2.4). Its four results are neither stated nor assumed in Lean: the Lean proof starts from the empty orbit and applies Theorem 5.5, as the paper allows. The private lemma `abs_cesaro_shift_le` in `Proofs/WeightedDistalReductionBase.lean` proves the Section 1 summation-range bound `2M/N` for real sequences bounded in absolute value by `M`.

## Where the Lean proofs take another route

See [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How the release was checked

- `bash scripts/check.sh` verifies all SHA-256 digests in [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS), scans every `.lean` source file (including comments and strings) for forbidden constructs via `python3 -B scripts/audit.py --scan`, builds the entire Lean library from scratch (`lake --no-cache build`), and verifies that every mapped declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) depends only on `propext`, `Classical.choice`, and `Quot.sound` and matches [AUDIT.md](AUDIT.md).
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of all compared theorems.
- Independent verification via `nanoda` and statement comparison via `lake comparator` against `RegistryChallenge.lean` (`comparator.json`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
