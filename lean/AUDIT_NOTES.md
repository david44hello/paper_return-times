# Notes on the Lean proofs

Where a Lean proof takes another route than the printed proof, or states a claim in another form:

1. Iterates of the skew shift. The Lean folder defines the iterate `R_{d,α}^n` for every `n ∈ ℤ` by the closed form with
   generalized binomial coefficients and proves that it is the iterate: it starts at the identity and each step applies
   `R_{d,α}` (`skew_shift_iterate`); `R_{d,α}` is invertible (`skew_shift_haar`), so this determines it.
2. Haar measure. The printed text states that `R_{d,α}` preserves Haar measure. The Lean proof writes `R_{d,α}` as a
   translation composed with its additive part, which is a continuous surjective homomorphism of the torus; it maps Haar
   measure to a Haar probability measure, which equals Haar measure by uniqueness.
3. The identity of Theorem 1.3(2) at every point (`thm_1_3_2_identity`). To make the identity hold at every point and every
   initial rotation, the Lean construction uses a torus for every dimension `v` with `s_m < v ≤ d_m`, with rotation `0` where the
   incoming coefficient of degree `v` vanishes. The printed construction uses only the active dimensions; the nested row
   `thm_1_3_2_nested` follows the printed construction, with the top dimension `d_m` always included.
4. Almost everywhere. `stage1_generic_independence` and `later_stage_generic_independence` are stated for real lifts of
   the coordinates with Lebesgue measure; restricting to the unit cube gives the printed statements on the torus.
   `thm_1_3_2_nested` is stated on the tori with Haar measure and passes through measure-preserving lifts.
5. Speeds. In `thm_1_3_2_identity` and `thm_1_3_2_nested`, the speeds of each later stage are chosen after the points of the
   earlier stages, which is at least as strong as the printed order with all speeds prescribed first.
6. Display (6.5). The Hölder inequality for the normalized counting measure with `Σ 1/p ≤ 1` is proved from the weighted
   inequality of arithmetic and geometric means, with the remaining weight on the constant function `1`.
7. The final step of the truncation argument (`truncation_limit`). The printed text bounds `|A_{N_1} − A_{N_2}|`; the Lean
   statement takes the bound on `|A_N − A_N^{(R)}|` with `ε_R → 0` and concludes by completeness of `ℂ`.
8. Display (6.7) (`centered_tail`) is proved for any sub-σ-algebra `𝒵` and any decomposition `f = f^{(R)} + r^{(R)}` with `f` and `r^{(R)}`
   integrable and `𝔼(f ∣ 𝒵) = 0`; its last
   step is the conditional Jensen inequality for the norm.
