# What to read

[Paper/Statements.lean](ReturnTimesLean/Paper/Statements.lean) states one theorem per claim, named by the paper's numbering;
each docstring cites the place in the paper. [The map](CLAIM_MAP.tsv) gives the scope of every numbered result and
printed claim. [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem. [AUDIT_NOTES.md](AUDIT_NOTES.md)
describes where a Lean proof takes another route.

## What is proved

From Lean's three standard axioms alone:

- Theorem 1.3(2), the sharpness construction (Section 6.1, proof of Theorem 6.2):
  - the skew shifts `R_{d,α}` are invertible and preserve Haar measure, and the last coordinate of `R_{d,α}^n x` is
    `P_{d,x,α}(n)` modulo `1` for every `n ∈ ℤ`;
  - the Vandermonde property, and its prefix form behind display (6.2);
  - the stage-1 phase has degree at most `s_1`, and every later stage cancels all degrees `s_m < r ≤ d_m`;
  - for almost every point, `1` and the active coefficients are linearly independent over `ℚ` at every stage, and so are
    `1` and the rotations `β_v`;
  - a product of skew shifts `∏_v R_{v,β_v}` is ergodic whenever `(1, (β_v)_v)` is linearly independent over `ℚ`, so
    every system in the nested construction is ergodic;
  - on such a product, a character whose highest occupied coordinate index is `r ≥ 1` has `‖χ‖_{U^r} = 0` for the
    uniformity seminorms of display (4.1); this covers the observables of the nested construction, whose highest index
    is `d_m`;
  - the identity `u_n ∏_{m,j} f_{m,j}(T_m^{a_{m,j} n} x_m) = 1` for all `n ∈ ℤ`, with `u_n = 𝐞(Q(n))` and `deg Q ≤ q`: in
    the printed nested order with the same rotations satisfying the rational independence, for every irrational initial
    rotation and almost every point at each stage (`thm_1_3_2_nested`); and for every initial rotation and every
    point (`thm_1_3_2_identity`). Each observable of a later stage has a nonzero frequency at the top coordinate `d_m`.
  - for `q ≥ 1`, the group `G = ℝ^q ⋊_A ℤ` of the closing step has `G_{j+1} ⊆ (A − I)^j ℝ^q × {0}` for `j ≥ 1`, so its
    nilpotency step is at most `q`.
- Theorem 1.3, display (1.5): the orders `d_m = q + Σ_{r=m}^M J_r − 1_{m=1}` and the printed values in Figure 1, Table 1
  and Figure 3.
- Section 6.2 and the proof of Corollary 6.3: the telescoping Hölder bound (6.5), the final convergence step of the truncation
  argument, and the centered tail bound (6.7).

## What is taken as given

Nothing. No theorem takes an outside result as a hypothesis, and the folder declares no axioms.

## What is not formalized

Lean's library (Mathlib) has no Host–Kra factors or seminorms, nilsequences or nilmanifolds, Furstenberg–Zimmer theory,
or Birkhoff's pointwise ergodic theorem. The results that rest on them are not formalized here: Theorems 1.1, 1.2 and
1.3(1), Corollary 1.4, the results of Sections 2 to 5, Lemma 6.1, Theorem 6.2(1), Corollary 6.3, and Appendix A. In
Theorem 1.3(2), the orthogonality of the observables to `Z_{d_m − 1}(T_m)` is not formalized: it follows from
`‖f_{m,j}‖_{U^{d_m}} = 0` by display (4.2), a result on Host–Kra factors. For `q ≥ 1`, that `u_n` is a `q`-step nilsequence
also needs the nilmanifold `G/(ℤ^q ⋊_A ℤ) ≅ 𝕋^q`, which is not formalized here; for `q = 0`, `deg Q ≤ 0` makes `u_n` a
constant of modulus `1`.

## Where the Lean proofs take another route

See [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How the release was checked

- On a fresh checkout, `bash scripts/check.sh` checks the statement hashes, builds the project from empty and checks the
  axioms of the 22 theorems in [the map](CLAIM_MAP.tsv); each depends only on `propext`, `Classical.choice` and
  `Quot.sound`.
- The whole project was exported with its dependencies (45,441 declarations) and checked again outside Lean's own build
  by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, NanoDa (bundled with `lake comparator`),
  NanoDa 0.4.32, `con-leche` and `con-ron`. All seven checker runs passed, and the export declares no axioms beyond the
  three above. One compiler helper that Lean generates for a recursive definition is marked `unsafe`; such helpers are
  excluded from both the replay and the export, and no theorem depends on them.
- `lake comparator` checked that each theorem of `comparator/Challenge.lean` is proved with exactly the stated type and only
  these axioms: with the bundled NanoDa and with NanoDa 0.4.32, each in standard and `--paranoid` mode. Each run ended
  with `Your solution is okay!`. How to run it: [comparator/README.md](../comparator/README.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
