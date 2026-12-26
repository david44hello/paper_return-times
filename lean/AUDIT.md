# Kernel axiom audit

Lean reported dependencies for 53 distinct declarations in 50 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ReturnTimes.cor_4_6_target_zk` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.display_5_3_joint_eq_iterated` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_3_4_sel_exist` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_5_2_sim_nil` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_5_3_closure_ac` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_5_4_closure_b` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_6_1_mod_seminorm` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_A_1_fz_dichotomy` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_A_2_rel_tower` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_A_3_part1` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.lem_A_3_part3` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.poly_phase_isNilsequenceOfStep` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.prop_4_1_part1` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.prop_4_1_part2` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.prop_4_2_base_zinf` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.prop_4_3_compact_step` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.prop_4_4_limit_stage` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_3_2_distal_red` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_4_5_distal_conv` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_5_1_transfer` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_5_5_closure` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_6_2_nonstandard_target_bounded` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_6_2_one_block` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimes.thm_6_2_propagate` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.adaptive_stage_degree` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.centered_tail` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.corollary_1_4_part1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.corollary_1_4_part2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.first_stage_degree` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.holder_telescope` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.later_stage_generic_independence` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.nil_group_step` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.orders_examples` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.orders_formula` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.phase_coefficient` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.rotations_rationally_independent` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_character_uniformity` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_product_ergodic` | 35, 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_haar` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_iterate` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.skew_shift_last_coordinate` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.stage1_generic_independence` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.theorem_1_1` | 2, 49, 50, 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.theorem_1_2` | 3, 49, 50, 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.theorem_1_3_part1` | 6, 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.theorem_1_3_part1_nonstandard_target` | 6, 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.theorem_1_3_part2` | 7, 10, 35, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_identity` | 8, 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_nested` | 9, 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.thm_1_3_2_phase_chain` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.truncation_limit` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.vandermonde_prefix` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReturnTimesLean.vandermonde_property` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
