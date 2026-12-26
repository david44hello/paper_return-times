# Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains*.

## Summary

We prove the general multilinear and iterated universal return times theorem across arbitrary finite chains of probability-preserving systems, arbitrary finite lengths, and arbitrary integer speeds for invertible maps (and nonnegative integer speeds otherwise) throughout the complete Hölder duality range `∑_m ∑_j 1/p_{m,j} ≤ 1`, covering `L¹` endpoints, non-ergodic and non-standard spaces, and convergence against every nilsequence. A single full-measure source set, chosen before any target system, length, speed tuple, or observable is selected, yields almost-everywhere convergence for all targets at once, settling the multiple-recurrence return times question of Assani, Folks, and Moore (2026) without Wiener–Wintner decay assumptions as well as Problem 6 of Fornal and Krause (2026). For chains of `M ≥ 2` standard invertible systems with pairwise distinct nonzero speeds in each stage and `q`-step nilsequence weights, we also determine the exact optimal universal Host–Kra orders `d_m = q + ∑_{r=m}^M J_r − 1_{m=1}` across the full Hölder range, and show sharpness at every stage via adaptive triangular toral skew-shifts.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/return_times_v1.pdf` | Frozen `v1` manuscript PDF (38 pages) |
| `paper/return_times.tex` | Public LaTeX source for `v1` |
| `lean/` | Lean 4 (`v4.35.0`) formalization covering Theorems 1.1, 1.2, 1.3(1), 1.3(2), Corollary 1.4, stated Sections 3–6 and Appendix A results (Lemma A.2 as `IsDistalOver`), and 22 unconditional auxiliary declarations (explicit typed parameters `PublishedInputs` and `HK05_CFH11_Display42`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

Lean 4 source: https://github.com/david44hello/paper_return-times/tree/main/lean

Theorem numbers as in version 1 of the paper. We checked the statements with `lake comparator` and nanoda 0.4.32. The registry comparison covers 7 conditional statements for Theorems 1.1, 1.2, 1.3 and Corollary 1.4. The standalone comparison covers 29 statements in all, the same 7 plus 22 unconditional auxiliary and sharpness results (`orders_formula` through `centered_tail`). No custom or cited axioms are declared.

Theorem 1.3(2) is proved from the Host–Kra characterization in display (4.2), cited from Host–Kra and Chu–Frantzikinakis–Host and passed as its only external hypothesis, `HK05_CFH11_Display42`. The other six statements take `PublishedInputs`, a record of 19 hypotheses from Host–Kra, Chu–Frantzikinakis–Host, Zorin-Kranich and Guo–Hu–Wan–Xiao–Zhang. Five fields combine or extend cited results with short steps of this paper's own proof. The [Lean guide](lean/README.md) lists them as `hk05_factor_functoriality`, `hk05_zinf_le_distal`, `cfh11_ergodic_disint`, `cfh11_nil_approx` and `ghwxz26_lem_3_2_prop_4_1`. Lean takes these inputs as theorem parameters and does not prove them. In [GHWXZ26], Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power` and `ghwxz26_rwm_disjoint`. For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it; the paper uses the basis in Lemma 6.1, while the Lean proof uses only the bound from this field.

Separately, the axiom audit covers 53 declarations across 50 mapped rows. Beyond the 29 compared statements, the library proves the nilmanifold realization, Proposition 4.4 for increasing sequences indexed by the natural numbers, `admissibleOrbit_prog` and the stated parts of Appendix A without external inputs: Lean proves Lemma A.2 in the inductive form `IsDistalOver`, with compact extensions and limits of increasing sequences indexed by the natural numbers, and does not state the existence of an explicit ordinal-indexed tower. Given `PublishedInputs`, it proves the vanishing equivalence in (5.3).

Not formalized in Lean are the alternative proof in Section 2, the summation-range remark in Section 1, equality of arbitrary limiting values in (5.3), the cofinal-sequence step for countable limit ordinals in Proposition 4.4, an explicit ordinal-indexed tower in Lemma A.2, maximality and the orthogonal module in Lemma A.1, membership of the basis vectors in the module in Lemma A.3(1), the bound in Lemma A.3(2), and the general density claim in Lemma A.3(3). The density result in Lean is for bounded functions under the additional assumption that Z∞(S) is contained in A.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
