# Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Paper:** [Zenodo v1 (`10.5281/zenodo.25349647`)](https://doi.org/10.5281/zenodo.25349647) · [Concept DOI (`10.5281/zenodo.25349646`)](https://doi.org/10.5281/zenodo.25349646)

This repository contains the Lean 4 (`v4.35.0`) formalization companion (`lean/` and `comparator/`) for version 1 of *Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains*.

## Summary

We prove the general multilinear and iterated universal return times theorem across arbitrary finite chains of probability-preserving systems, arbitrary finite lengths, and arbitrary integer speeds for invertible maps (and nonnegative integer speeds otherwise) throughout the complete Hölder duality range $`\sum_m \sum_j 1/p_{m,j} \le 1`$, covering $`L^1`$ endpoints, non-ergodic and non-standard spaces, and convergence against every nilsequence. A single full-measure source set, chosen before any target system, length, speed tuple, or observable is selected, yields almost-everywhere convergence for all targets at once, settling the multiple-recurrence return times question of Assani, Folks, and Moore (2026) without Wiener–Wintner decay assumptions as well as Problem 6 of Fornal and Krause (2026). For chains of $`M \ge 2`$ standard invertible systems with pairwise distinct nonzero speeds in each stage and $`q`$-step nilsequence weights, we also determine the exact optimal universal Host–Kra orders $`d_m = q + \sum_{r=m}^M J_r - \mathbf{1}_{m=1}`$ across the full Hölder range, and show sharpness at every stage via adaptive triangular toral skew-shifts.

## Repository Contents

| Path | Description |
| --- | --- |
| `lean/` | Lean 4 (`v4.35.0`) formalization covering all seven main theorems (**Theorems 1.1, 1.2, 1.3(1), 1.3(2), Corollary 1.4**), the stated Sections 3–6 results (Proposition 4.4 for $`\mathbb{N}`$-indexed increasing sequences; display (5.3) in its vanishing form), the stated Appendix A lemmas (Lemma A.2 in the inductive form `IsDistalOver` without an explicit ordinal-indexed tower, omitting the unstated clauses listed in `lean/README.md`), and all 22 unconditional auxiliary declarations (no custom Lean axioms; explicit typed theorem parameters `PublishedInputs` and `HK05_CFH11_Display42`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide |
| `SHA256SUMS` | SHA-256 checksums for the repository metadata and frozen statement digest |

## Lean 4 Verification Scope

- **Main-theorem formalization (no custom Lean axioms; checked against Lean's standard foundations):** Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) verifies all **7** main numbered results exported in `ReturnTimesLean/Paper/Statements.lean` and compared in `lean/RegistryChallenge.lean` (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_part1`, `theorem_1_3_part1_nonstandard_target`, `theorem_1_3_part2`, `corollary_1_4_part1`, `corollary_1_4_part2`), the stated supporting theorems of Sections 3–6 (Proposition 4.4 for $`\mathbb{N}`$-indexed increasing sequences; display (5.3) in its vanishing form) and the stated Appendix A lemmas (Lemma A.2 in the inductive form `IsDistalOver`, with compact extensions and limits of increasing sequences indexed by $`\mathbb{N}`$, without an explicit ordinal-indexed tower, and omitting the unstated clauses listed in `lean/README.md`), and all **22** unconditional auxiliary and sharpness declarations. All statements live on the paper's real mathematical objects (`orbitStep`, `intIter`, `cesaro`, non-circular cube-measure Host–Kra factors `hostKraFactor` / `hostKraFactorGeneral`, and real Lie-group nilmanifolds / nilsequences `IsNilsequenceOfStep` / `IsNilsequence`).
- **Hypothesis parameterization disclosure:** Six of the seven main statements take as explicit typed theorem inputs the `Prop` record `PublishedInputs` — which collects 19 hypotheses from Host–Kra 2005/2009, Chu–Frantzikinakis–Host 2011, Zorin-Kranich 2014/2019, and Guo–Hu–Wan–Xiao–Zhang 2026, of which five include six short steps of this paper (`hk05_factor_functoriality`, `hk05_zinf_le_distal`, `cfh11_ergodic_disint` including `l = 1` and `c ≠ 0`, `cfh11_nil_approx` including the bound `1` and agreement with a two-sided nilsequence at positive indices, and `ghwxz26_lem_3_2_prop_4_1` taking Lemma 3.2 for every standard invertible measure-preserving `T₁` without ergodicity) — passed as theorem inputs rather than proved in Lean; `theorem_1_3_part2` takes `HK05_CFH11_Display42` alone. The paper’s measurable uniform row bounds `C_N` are also assumed in `ghwxz26_lem_3_2_prop_4_1`. They lie in `[0,1]`, bound the conditional averages of row maxima for each admissible matrix almost everywhere, and have integrals tending to zero. The paper uses continuity in the matrix and a countable supremum to establish measurability. In `[GHWXZ26]`, Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing, and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power`, and `ghwxz26_rwm_disjoint` (the paper also mentions ergodic decomposition in Lemma 3.4, although the cited convergence result already applies). For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it; the paper uses the basis in Lemma 6.1, while the Lean proof uses only the bound from this field. The vanishing form of display (5.3) is proved in Lean given `PublishedInputs`. The 22 auxiliary declarations, the nilmanifold realization (`poly_phase_isNilsequenceOfStep`), Proposition 4.4 for `ℕ`-indexed increasing sequences, and the Appendix A lemmas stated in Lean (including Lemma A.2 in the inductive form `IsDistalOver`, with compact extensions and limits of increasing sequences indexed by `ℕ`, rather than an explicit ordinal-indexed tower) are proved unconditionally from Mathlib with zero external hypotheses.
- The guide in the [`lean` folder](lean/README.md) explains the full scope, verification commands, claim map, and axiom audit; see also [`comparator/README.md`](comparator/README.md).

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
