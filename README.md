# Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Bourgain's Return Times Theorem Holds for All Linear Patterns and Finite Chains*.

## Summary

We prove the general multilinear and iterated universal return times theorem across arbitrary finite chains of probability-preserving systems, arbitrary finite lengths, and arbitrary integer speeds throughout the complete Hölder duality range `∑_m ∑_j 1/p_{m,j} ≤ 1`, covering `L¹` endpoints, non-ergodic and non-standard spaces, and convergence against every nilsequence. A single full-measure source set, chosen before any target system, length, speed tuple, or observable is selected, yields almost-everywhere convergence for all targets at once, settling the multiple-recurrence return times question of Assani, Folks, and Moore (2026) without Wiener–Wintner decay assumptions as well as Problem 6 of Fornal and Krause (2026). For chains of `M ≥ 2` standard invertible systems with pairwise distinct nonzero speeds in each stage and `q`-step nilsequence weights, we also determine the exact optimal universal Host–Kra orders `d_m = q + ∑_{r=m}^M J_r − 1_{m=1}` across the full Hölder range, and show sharpness at every stage via adaptive triangular toral skew-shifts.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/return_times_v1.pdf` | Frozen `v1` manuscript PDF (38 pages) |
| `paper/return_times.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`22` mapped declarations across `23` `.lean` files, `0` custom axioms, net `0` unproved cited inputs) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`22` mapped declarations, `0` custom axioms, net `0` unproved cited inputs; Host–Kra factors, nilsequences, and Furstenberg–Zimmer theory remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, parts of the sharpness construction in Theorem 1.3(2) — the skew shifts and their iterates, the Vandermonde property, stage-by-stage phase cancellation and the nested product identity `u_n ∏ f_{m,j}(T_m^{a_{m,j} n} x_m) = 1`, almost-everywhere rational independence of the coefficients and rotations, ergodicity of the systems, vanishing of the uniformity seminorms of order `d_m`, and for `q ≥ 1` nilpotency of the group `ℝ^q ⋊_A ℤ` behind `u_n` — together with the orders `d_m`, the bounds (6.5) and (6.7), and the final convergence step of Section 6.2. Theorems 1.1, 1.2, and 1.3(1), Corollary 1.4, the passage from vanishing seminorms to orthogonality to `Z_{d_m − 1}`, and the nilmanifold realization of `u_n` rest on Host–Kra factors, nilsequences, and Furstenberg–Zimmer theory and remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
