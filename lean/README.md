<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Seven Lean theorems formalizing Theorems 1.1, 1.2, 1.3(1), 1.3(2), and Corollary 1.4 are proved using only Lean's standard foundations (no custom Lean axioms are declared): six take as an explicit typed theorem parameter the record `PublishedInputs` (19 fields from Host–Kra 2005/2009, Chu–Frantzikinakis–Host 2011, Zorin-Kranich 2014/2019, and Guo–Hu–Wan–Xiao–Zhang 2026, of which five include six short steps of this paper, listed below), while `theorem_1_3_part2` takes only `HK05_CFH11_Display42`. These hypotheses are stated in Lean and assumed without proof. All 22 auxiliary/sharpness declarations, the nilmanifold realization, Proposition 4.4 for ℕ-indexed sequences, and the Appendix A lemmas stated in Lean (including Lemma A.2 in the inductive form `IsDistalOver`, without an explicit ordinal-indexed tower) are proved unconditionally.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard foundations | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | The seven selected Lean statements match the challenge declarations. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_return-times/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains

Theorem numbers as in version 1 of the paper.

*(Note: the footnote in version 1 of the manuscript describes an earlier state of the Lean companion before Theorems 1.1, 1.2, 1.3(1), and Corollary 1.4 were formalized.)*

Six of the seven Lean theorems (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`, `corollary_1_4_part1`, `corollary_1_4_part2`) take the record `PublishedInputs` as a theorem input (19 hypotheses from Host–Kra 2005/2009, Chu–Frantzikinakis–Host 2011, Zorin-Kranich 2014/2019, and Guo–Hu–Wan–Xiao–Zhang 2026, of which five fields include six short steps of this paper, listed below), while `theorem_1_3_part2` takes only `HK05_CFH11_Display42`; these hypotheses are passed as theorem inputs rather than proved in Lean.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_return-times).

## What is proved

All seven main theorems are declared in `RegistryChallenge.lean` and proved in `ReturnTimesLean/Proofs/MainTheorems.lean` and `ReturnTimesLean/Proofs/Theorem13Part2.lean` (exported through `ReturnTimesLean/Paper/Statements.lean` and `RegistrySolution.lean`), using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom Lean axioms, on the paper's real mathematical objects (`orbitStep`, `intIter`, `cesaro`, non-circular cube-measure Host–Kra factors `hostKraFactor` and `hostKraFactorGeneral`, and real Lie-group nilmanifolds / nilsequences `IsNilsequenceOfStep` / `IsNilsequence`; spaces live in Lean's universe `Type`):

1. **`ReturnTimesLean.theorem_1_1`** — Theorem 1.1: two-system multilinear universal return times across the complete Hölder duality range $`\sum_j 1/p_j + \sum_i 1/q_i \le 1`$, with arbitrary integer speeds for invertible maps and nonnegative integer speeds for maps not assumed invertible (covering non-ergodic and non-standard spaces), and simultaneous convergence against every nilsequence (given `PublishedInputs`).
2. **`ReturnTimesLean.theorem_1_2`** — Theorem 1.2: iterated multi-stage multilinear universal return times across arbitrary finite chains of probability-preserving systems on the complete Hölder duality range, with arbitrary integer speeds for invertible maps and nonnegative integer speeds for non-invertible maps (given `PublishedInputs`).
3. **`ReturnTimesLean.theorem_1_3_part1`** — Theorem 1.3(1): for arbitrary finite chains of $`M \ge 2`$ standard invertible systems with pairwise distinct nonzero speeds in each stage on the complete Hölder duality range, if one observable of stage $`m`$ has zero conditional expectation on $`Z_{d_m}(T_m)`$ ($`d_m = q + \sum_{r=m}^M J_r - \mathbf{1}_{m=1}`$), then for every point of nested conull sets the averages converge to $`0`$ against every $`q`$-step nilsequence at once (given `PublishedInputs`; same or slightly stronger in quantifier order because later speeds come after earlier conull sets).
4. **`ReturnTimesLean.theorem_1_3_part1_nonstandard_target`** — Theorem 1.3(1), non-standard ergodic target clause at $`M = 2`$, $`q = 0`$ for a standard invertible source and an ergodic invertible target with pairwise distinct nonzero speeds on both sides, using `hostKraFactorGeneral` (given `PublishedInputs`; stronger in quantifier order because the conull source set is chosen before $`K`$ and the target speeds).
5. **`ReturnTimesLean.theorem_1_3_part2`** — Theorem 1.3(2): for pairwise distinct nonzero speeds, the first stage is realized by an ergodic toral skew-shift on $`\mathbb{T}^{d_1}`$ with unimodular observables orthogonal to $`Z_{d_1 - 1}`$; for almost every $`x_1`$ there is a second-stage ergodic standard invertible system with unimodular observables orthogonal to $`Z_{d_2 - 1}`$, and so on; and for almost every $`x_M`$ there is one $`q`$-step nilsequence $`u`$, depending on $`x_1, \dots, x_M`$, with $`u_n \prod_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`$ for all $`n \in \mathbb{Z}`$ (given only `HK05_CFH11_Display42`, independent of `[GHWXZ26]`; stronger in quantifier order because later speeds may depend on earlier systems and points). The proof constructs the later-stage skew-shift products. Lean constructs the compact quotient and proves the torus projection and translation identities. A homeomorphism of the quotient with the torus is outside the formalization. `theorem_1_3_part2` shows that order $`d_m - 1`$ is not enough at any stage; monotonicity $`Z_k \subseteq Z_{d_m - 1}`$ for $`k \le d_m - 1`$ is proved in Lean as a private lemma (`c5a_hostKra_mono`), and the conclusion for smaller orders is not stated as a separate theorem.
6. **`ReturnTimesLean.corollary_1_4_part1`** — Corollary 1.4, part 1: multiple-recurrence return times resolving the question of Assani, Folks, and Moore `[AFM25, Eq. (3)]` without Wiener–Wintner assumptions (given `PublishedInputs`).
7. **`ReturnTimesLean.corollary_1_4_part2`** — Corollary 1.4, part 2: return times for the symmetric pair $`\{n, -n\}`$, resolving Problem 6 of Fornal and Krause `[FK26, p. 17]` (given `PublishedInputs`).

The 22 auxiliary and sharpness declarations (`orders_formula` through `centered_tail`), the nilmanifold realization `ReturnTimes.poly_phase_isNilsequenceOfStep`, Proposition 4.4 for increasing sequences indexed by $`\mathbb{N}`$ (`prop_4_4_limit_stage`; the paper's step to a cofinal sequence for a countable limit ordinal is not stated), and `admissibleOrbit_prog` are proved **unconditionally** with zero external hypotheses. From Appendix A, Lean proves without external hypotheses: the existence of a distal factor over which the system is relatively weakly mixing (`lem_A_1_fz_dichotomy`), Lemma A.2 in the inductive form `IsDistalOver` (`lem_A_2_rel_tower`, with compact extensions and limits of increasing sequences indexed by $`\mathbb{N}`$; it does not state the existence of an explicit ordinal-indexed tower), the bounded orthonormal basis of Lemma A.3(1) without the claim $`e_r \in M`$ (`lem_A_3_part1`), and Lemma A.3(3) for bounded $`g`$ when $`Z_\infty(S) \subseteq A`$ (`lem_A_3_part3`). Not stated in Lean from Appendix A: maximality of $`D`$ in Lemma A.1; the module orthogonal to $`L^2(A)`$ in Lemma A.1 (a private lemma gives a weaker form); an explicit ordinal-indexed tower in Lemma A.2; $`e_r \in M`$ in Lemma A.3(1); the $`\sqrt{d}\|g\|_\infty`$ bound in Lemma A.3(2); and density in Lemma A.3(3) without $`Z_\infty(S) \subseteq A`$. ("Finite rank" in `IsFiniteRankModule` means finitely many generators inside $`M`$.) The vanishing form of display (5.3) (`display_5_3_joint_eq_iterated`) and the remaining numbered results of Sections 3–6 are proved given `PublishedInputs`.

## What is assumed (explicit theorem hypotheses; zero custom axioms)

No custom Lean axioms are declared anywhere. The six main theorems (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`, `corollary_1_4_part1`, `corollary_1_4_part2`) take as explicit typed theorem inputs the `Prop` record `PublishedInputs` (defined in `ReturnTimesLean/Defs/ChallengeDefs.lean` and repeated verbatim in `RegistryChallenge.lean`), and `theorem_1_3_part2` takes only the single classical field `HK05_CFH11_Display42`. The assumptions are stated in Lean and taken as hypotheses without proof.

- **`HK05_CFH11_Display42`**: `[CFH11, (10)]` & `[HK05, Lem. 4.3, (11)]` (display (4.2): $`\|f\|_{U^{k+1}(T)} = 0 \iff \mathbb{E}_\mu(f \mid Z_k(T)) = 0`$). The characterization concerns bounded observables on standard invertible probability-preserving systems.
- **`PublishedInputs`**: collects 19 hypotheses from five published papers (`[HK05]`, `[CFH11]`, `[HK09]`, `[ZK14]`, `[ZK18]`) and one preprint of December 2026 (`[GHWXZ26]`). Five fields include six short steps of this paper. We count the approximation bound and the extension separately.
  - `hk05_factor_functoriality`: combines `[HK05, Prop. 4.6]` with display (4.2) to state functoriality for bounded observables along ergodic factor maps between standard invertible systems, expressed by the pullback of conditional expectations onto $`Z_k`$;
  - `hk05_zinf_le_distal`: combines `[HK05, Lem. 6.2 & Prop. 6.3]` with `[GHWXZ26, (2.6)]` to conclude, for ergodic standard invertible systems in the bounded-observable orthogonality formulation, $`Z_\infty(S) \subseteq D(S)`$ (derived in one sentence in the paper);
  - `cfh11_ergodic_disint` assumes the disintegration of `uniformityPowerMod` for bounded observables on standard invertible systems, including order one for any nonzero integer `c`. The disintegrating family is measurable and each measure is an invariant probability. The paper derives the order-one case for ergodic disintegration. See `[CFH11, (9)]` and `[ZK18, (2.2)]`.
  - `cfh11_nil_approx`: packages `[CFH11, Prop. 3.1 & Cor. 3.7]` and `[HK05, Thm. 10.1]` for real, pointwise 1-bounded, `Z_k`-measurable data. The approximation is bounded by one and agrees along the orbit almost surely with a two-sided nilsequence at all positive indices.
  - `ghwxz26_lem_3_2_prop_4_1`: existentially couples `[GHWXZ26, Lem. 3.2]` (for every standard invertible measure-preserving $`T_1`$, without assuming ergodicity; noted here rather than in the Lean docstring) and `[GHWXZ26, Prop. 4.1]` through a shared joining-regularity predicate. The paper’s measurable uniform row bounds `C_N` are also assumed in `ghwxz26_lem_3_2_prop_4_1`. They lie in `[0,1]`, bound the conditional averages of row maxima for each admissible matrix almost everywhere, and have integrals tending to zero. The paper uses continuity in the matrix and a countable supremum to establish measurability.
  In `[GHWXZ26]`, Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing, and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power`, and `ghwxz26_rwm_disjoint` (the paper also mentions ergodic decomposition in Lemma 3.4, although the cited convergence result already applies). For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it. The paper uses the basis in Lemma 6.1. The Lean proof uses only the bound from this field.
  For any $`1`$-bounded sequence $`a : \mathbb{Z} \to \mathbb{C}`$, $`l \ge 2`$, and shift correlations $`c(h)`$ whose Cesàro limits exist, the vanishing form of display (5.3) (that the $`l`$-fold iterated Cesàro average of $`c`$ tends to $`0`$ if and only if the joint $`[0, H)^l`$ cube average tends to $`0`$) is proved in `ReturnTimesLean/Proofs/Display53.lean`, given `PublishedInputs`, from `hk09_shift_seminorm` (`[HK09, Def. 2.3, Prop. 2.2, §2.2.2 & (10)–(11)]`), `cfh11_onesided_recursion` (`[CFH11, §2.2, (5)–(6)]`), and Birkhoff's ergodic theorem.

## What is not formalized

Section 2 is the paper's direct proof for one ergodic system (Lemma 2.1, Proposition 2.2, Theorem 2.3, Proposition 2.4). Its four results are neither stated nor assumed in Lean: the Lean proof starts from the empty orbit and applies Theorem 5.5, as the paper allows. The private lemma `abs_cesaro_shift_le` in `Proofs/WeightedDistalReductionBase.lean` proves the Section 1 summation-range bound `2M/N` for real sequences bounded in absolute value by `M`.

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, upstream attribution, and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`), then run from this directory:

```bash
bash scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To inspect the elaborated types and axioms directly:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE`. `ReturnTimesLean/Infra/ErgodicDecomposition.lean` adapts `Proof/ErgodicDecomposition.lean` from `lacey-gatech/CantorSzemeredi` (Apache-2.0), and `ReturnTimesLean/Infra/Birkhoff.lean` adapts `StatLean/TimeSeries/ForMathlib/Ergodic/Birkhoff.lean` from `StatLean` (Apache-2.0).
