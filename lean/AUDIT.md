# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 39.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ReturnTimesLean.adaptive_stage_degree` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.centered_tail` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.first_stage_degree` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.holder_telescope` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.later_stage_generic_independence` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.nil_group_step` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.orders_examples` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.orders_formula` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.phase_coefficient` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.rotations_rationally_independent` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_character_uniformity` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_product_ergodic` | 34, 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_haar` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_iterate` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_last_coordinate` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.stage1_generic_independence` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_identity` | 7, 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_nested` | 8, 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_phase_chain` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.truncation_limit` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.vandermonde_prefix` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.vandermonde_property` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
