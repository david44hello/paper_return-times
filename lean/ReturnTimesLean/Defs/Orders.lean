-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.ChallengeDefs

/-! The Host–Kra orders of Theorem 1.3 (and re-export of `cesaro`). -/

@[expose] public section

namespace ReturnTimes

/-- `s_m := q + Σ_{r=m+1}^M J_r` (Theorem 1.3); stages are numbered `1, …, M`. -/
def sOrder (q M : ℕ) (J : ℕ → ℕ) (m : ℕ) : ℕ := q + ∑ r ∈ Finset.Ioc m M, J r

/-- `d_m := J_m + s_m − 1_{m=1}` (Theorem 1.3). -/
def dOrder (q M : ℕ) (J : ℕ → ℕ) (m : ℕ) : ℕ := J m + sOrder q M J m - if m = 1 then 1 else 0

end ReturnTimes
