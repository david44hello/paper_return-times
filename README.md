# Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25648075  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25349646

## Abstract

We prove the general multilinear and iterated universal return times theorem across arbitrary finite chains of probability-preserving systems, arbitrary finite lengths, and arbitrary integer speeds. The result holds throughout the complete Hölder duality range ∑_{m=1}^{M} ∑_{j=1}^{J_m} 1/p_{m,j} ≤ 1, covering L¹ endpoints, non-ergodic and non-standard spaces, and convergence against every nilsequence. A single full-measure source set, chosen before any target system, length, speed tuple, or observable is selected, yields almost-everywhere convergence for all targets at once. This unconditionally settles the multiple-recurrence return times question of Assani, Folks, and Moore (2026) without Wiener–Wintner decay assumptions, as well as Problem 6 of Fornal and Krause (2026). For chains of M ≥ 2 standard invertible systems with pairwise distinct nonzero speeds in each stage and q-step nilsequence weights, we also determine the exact optimal universal Host–Kra orders d_m = q + ∑_{r=m}^{M} J_r − 1_{m=1} across the full Hölder range. Adaptive triangular toral skew-shifts show that these orders are sharp at every stage.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_return-times/tree/main/lean

Theorem numbers as in version 2 of the paper (unchanged from version 1). We checked the statements with `lake comparator` and nanoda 0.4.32. The registry comparison covers 7 conditional statements for Theorems 1.1, 1.2, 1.3 and Corollary 1.4. The standalone comparison covers 29 statements in all, the same 7 plus 22 unconditional auxiliary and sharpness results (`orders_formula` through `centered_tail`). No custom or cited axioms are declared.

Theorem 1.3(2) is proved from the Host–Kra characterization in display (4.2), cited from Host–Kra and Chu–Frantzikinakis–Host and passed as its only external hypothesis, `HK05_CFH11_Display42`. The other six statements take `PublishedInputs`, a record of 19 hypotheses from Host–Kra, Chu–Frantzikinakis–Host, Zorin-Kranich and Guo–Hu–Wan–Xiao–Zhang. Five fields incorporate six short steps of the paper, counting the bound and two-sided extension in the approximation field separately. The [Lean guide](lean/README.md) lists them as `hk05_factor_functoriality`, `hk05_zinf_le_distal`, `cfh11_ergodic_disint`, `cfh11_nil_approx` and `ghwxz26_lem_3_2_prop_4_1`. Lean takes these inputs as theorem parameters and does not prove them. The paper’s measurable uniform row bounds `C_N` are also assumed in `ghwxz26_lem_3_2_prop_4_1`. They lie in `[0,1]`, bound the conditional averages of row maxima for each admissible matrix almost everywhere, and have integrals tending to zero. The paper uses continuity in the matrix and a countable supremum to establish measurability. In [GHWXZ26], Theorem 1.1 and (2.4)–(2.6) require no ergodicity for the convergence, relative weak mixing and relative disjointness used in `ghwxz26_thm_1_1`, `ghwxz26_rwm_power` and `ghwxz26_rwm_disjoint`. For an ergodic system, `ghwxz26_cyclic_inv` includes the bound (2.7) and the eigenfunction basis from the decomposition immediately above it; the paper uses the basis in Lemma 6.1, while the Lean proof uses only the bound from this field.

Separately, the axiom audit covers 53 declarations across 50 mapped rows. Beyond the 29 compared statements, the library proves the nilmanifold realization, Proposition 4.4 for increasing sequences indexed by the natural numbers, `admissibleOrbit_prog` and the stated parts of Appendix A without external inputs: Lean proves Lemma A.2 in the inductive form `IsDistalOver`, with compact extensions and limits of increasing sequences indexed by the natural numbers, and does not state the existence of an explicit ordinal-indexed tower. Given `PublishedInputs`, it proves the vanishing equivalence in (5.3). Lean constructs the compact quotient and proves the torus projection and translation identities. A homeomorphism of the quotient with the torus is outside the formalization. The private lemma `abs_cesaro_shift_le` in `Proofs/WeightedDistalReductionBase.lean` proves the Section 1 summation-range bound `2M/N` for real sequences bounded in absolute value by `M`.

Not formalized in Lean are the alternative proof in Section 2, equality of arbitrary limiting values in (5.3), the cofinal-sequence step for countable limit ordinals in Proposition 4.4, an explicit ordinal-indexed tower in Lemma A.2, maximality and the orthogonal module in Lemma A.1, membership of the basis vectors in the module in Lemma A.3(1), the bound in Lemma A.3(2), and the general density claim in Lemma A.3(3). The density result in Lean is for bounded functions under the additional assumption that Z∞(S) is contained in A.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_return-times/

## Contents

- `paper/return_times_v2.pdf`: the paper (v2, 38 pages).
- `paper/return_times_v2.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981652** (`2026-12-26 06:31:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
