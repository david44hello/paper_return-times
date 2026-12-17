# Multilinear and iterated return times: the sharpness construction in Lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_return-times).

Parts of the sharpness construction of Theorem 1.3(2) are proved here in Lean 4: the skew shifts and their
iterates, the Vandermonde property, the stage-by-stage cancellation of the polynomial phases, the almost-everywhere
rational independence of the coefficients and rotations, the ergodicity of the systems, the vanishing of the
uniformity seminorms of order `d_m` of the observables, the nilpotency of the group behind `u_n`, and the identity
`u_n ∏ f_{m,j}(T_m^{a_{m,j} n} x_m) = 1` in the paper's nested order. The step from the vanishing seminorms to
orthogonality to `Z_{d_m − 1}` uses Host–Kra factors and is not formalized. Also proved: the orders `d_m` of
Theorem 1.3 with their printed values, and the bounds (6.5) and (6.7) and the final convergence step of Section 6.2.
Nothing is taken as given. Theorems 1.1, 1.2 and 1.3(1) and Corollary 1.4 rest on Host–Kra factors and nilsequences,
which Lean's library does not have, and are not formalized.
The [guide](WHAT_TO_READ.md) lists every result with its scope.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In
this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and dependencies pinned in this directory. The command checks the statement
hashes, builds the project and checks the axioms of each declaration in
[the map](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md). A successful run ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
