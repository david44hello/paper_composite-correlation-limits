# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CompositeCorrelation.kvz12_equioscillation` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.kvz12_error_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.qOf_facts` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.schwarzPick_blaschke` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm1_sharp_spectral` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm1_sharp_unconditional` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm1_upper_spectral` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm1_upper_unconditional` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2C_strict` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_abs_sharp` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_abs_upper` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_hs2d_endpoints` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_hs2d_gap_peak` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_hs2d_ratio_peak` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_minimax_relative` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_mult_sharp` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_mult_upper` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm2_parity` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm3_hs_bounds` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm3_laminate` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm3_laminate_HS` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm3_s2_match` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm4_lagrange_kill` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm4_laws` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm4_parameters` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm4_tail` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_Dpl_bounds` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_Dpl_eq` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_inverse_loss` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_node_monotone` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_phase_sharp` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_phase_upper` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_q_circle` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_slope` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `CompositeCorrelation.thm5_unit_modulus` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
