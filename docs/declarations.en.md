# Selected Lean declarations and their axioms

[中文](declarations.zh.md) · [Scope and hypotheses](lean.en.md) · [Check source](../lean/checks/Archive.lean)

The first column links to a comparison with the written statement. Each declaration name links to the source in this snapshot. The last column gives the full list returned by `#print axioms`, including transitive dependencies. The list is selective. Multiple declarations may participate in one mathematical result.

Of the 79 entries, **68** use only standard axioms or a subset of them. **11** also use native evaluation. The two numbers in §§6.14–6.15 are separate checks of separate declarations.

| § | Declaration | Axioms |
| --- | --- | --- |
| [1 · 01](fidelity.en.md#f01) | [`Erdos64.hasPowerCycle_of_even_cycle_interval`](../lean/Erdos64/Stage.lean#L108) | `propext`, `Classical.choice`, `Quot.sound` |
| [1 · 02](fidelity.en.md#f02) | [`Erdos64.hasCycleLength_append_complements`](../lean/Erdos64/Stage.lean#L137) | `propext`, `Quot.sound` |
| [2 · 03](fidelity.en.md#f03) | [`Erdos64.PentagonReturns.short_returns`](../lean/Erdos64/PentagonReturns.lean#L49) | **Native** `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [2 · 04](fidelity.en.md#f04) | [`Erdos64.PentagonClusters.no_joint_short_failure`](../lean/Erdos64/PentagonClusters.lean#L154) | **Native** `propext`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [3 · 05](fidelity.en.md#f05) | [`Erdos64.TriangleHexagons.triangle_search`](../lean/Erdos64/TriangleHexagons.lean#L76) | **Native** `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [3 · 06](fidelity.en.md#f06) | [`Erdos64.MixedGluing.configuration_counts`](../lean/Erdos64/MixedGluing.lean#L107) | **Native** `propext`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [4 · 07](fidelity.en.md#f07) | [`Erdos64.HighEvenGirth.theorem_four`](../lean/Erdos64/TheoremFour.lean#L10) | `propext`, `Classical.choice`, `Quot.sound` |
| [4 · 08](fidelity.en.md#f08) | [`Erdos64.HighEvenGirth.theorem_four_asymptotic`](../lean/Erdos64/TheoremFour.lean#L37) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.5 · 09](fidelity.en.md#f09) | [`Erdos64.FixedOrdinaryGirth.exists_power_free_density`](../lean/Erdos64/FixedGirthConclusion.lean#L9) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.5 · 10](fidelity.en.md#f10) | [`Erdos64.FixedOrdinaryGirth.fixed_girth_general`](../lean/Erdos64/FixedGirthConclusion.lean#L24) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.5 · 11](fidelity.en.md#f11) | [`Erdos64.FixedOrdinaryGirth.linear_short_cycle_packing`](../lean/Erdos64/FixedGirthConclusion.lean#L31) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.6 · 12](fidelity.en.md#f12) | [`Erdos64.Theta.exists_even_cycle`](../lean/Erdos64/ShortTheta.lean#L56) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.6 · 13](fidelity.en.md#f13) | [`Erdos64.pack_short_thetas_of_transversal_bound`](../lean/Erdos64/ShortTheta.lean#L178) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.6 · 14](fidelity.en.md#f14) | [`Erdos64.even_cycle_packing_of_thetas`](../lean/Erdos64/ShortTheta.lean#L191) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.6 · 15](fidelity.en.md#f15) | [`Erdos64.exists_bounded_theta_split`](../lean/Erdos64/ThetaSplitObstructions.lean#L118) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.6 · 16](fidelity.en.md#f16) | [`Erdos64.measurableSet_random_cactus_forest_adj`](../lean/Erdos64/ThetaRandomForest.lean#L109) | `propext`, `Classical.choice`, `Quot.sound` |
| [4.8 · 17](fidelity.en.md#f17) | [`Erdos64.ApexSeriesParallel.apex_cycle_of_leaf_block`](../lean/Erdos64/ApexLeafBlock.lean#L152) | `propext`, `Classical.choice`, `Quot.sound` |
| [5 · 18](fidelity.en.md#f18) | [`Erdos64.Witness370.isRegularOfDegree_three`](../lean/Erdos64/Witness370.lean#L20) | **Native** `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [5 · 19](fidelity.en.md#f19) | [`Erdos64.Witness370.hasCycleLength64`](../lean/Erdos64/Witness370.lean#L41) | **Native** `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [5 · 20](fidelity.en.md#f20) | [`Erdos64.SpliceCertificate.base_census`](../lean/Erdos64/SpliceCertificate.lean#L142) | **Native** `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [5 · 21](fidelity.en.md#f21) | [`Erdos64.SpliceCertificate.base_census_9076`](../lean/Erdos64/SpliceCertificate.lean#L157) | **Native** `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [5 · 22](fidelity.en.md#f22) | [`Erdos64.SpliceCertificate.base_census_370`](../lean/Erdos64/SpliceCertificate.lean#L194) | **Native** `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [5 · 23](fidelity.en.md#f23) | [`Erdos64.SpliceCertificate.block_checks`](../lean/Erdos64/SpliceCertificate.lean#L207) | **Native** `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [6.8 · 24](fidelity.en.md#f24) | [`Erdos64.ShortCycleReductions.bipartite_powerCycle_or_smaller_graph`](../lean/Erdos64/BipartiteCore.lean#L167) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.8 · 25](fidelity.en.md#f25) | [`Erdos64.ShortCycleReductions.independent_ncard_lt_neighborhood`](../lean/Erdos64/BipartiteCore.lean#L255) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.8 · 26](fidelity.en.md#f26) | [`Erdos64.ShortCycleReductions.odd_cycle_after_deleting_edge`](../lean/Erdos64/BipartiteCore.lean#L411) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.9 · 27](fidelity.en.md#f27) | [`Erdos64.ShortCycleReductions.equal_shores_of_vertex_deletion`](../lean/Erdos64/BipartiteCore.lean#L318) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.9 · 28](fidelity.en.md#f28) | [`Erdos64.ShortCycleReductions.four_cubic_neighbors_of_vertex_deletion`](../lean/Erdos64/VertexDeletion.lean#L123) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.9 · 29](fidelity.en.md#f29) | [`Erdos64.ShortCycleReductions.odd_cycle_lengths_of_bipartite_vertex_deletion`](../lean/Erdos64/SplitOddCycles.lean#L151) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.10 · 30](fidelity.en.md#f30) | [`Erdos64.ShortCycleReductions.dyadic_paths_in_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L296) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.10 · 31](fidelity.en.md#f31) | [`Erdos64.ShortCycleReductions.odd_cycles_through_edge_of_tight_independent_incidence`](../lean/Erdos64/IdentifyEndpoints.lean#L310) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.10 · 32](fidelity.en.md#f32) | [`Erdos64.ShortCycleReductions.crossing_neighbor_budget`](../lean/Erdos64/TwoStepExtension.lean#L340) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.10 · 33](fidelity.en.md#f33) | [`Erdos64.TwoColourReturns.exists_even_returns`](../lean/Erdos64/EvenReturns.lean#L40) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.10 · 34](fidelity.en.md#f34) | [`Erdos64.TwoColourReturns.count_separated_returns`](../lean/Erdos64/SeparatedReturns.lean#L127) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.11 · 35](fidelity.en.md#f35) | [`Erdos64.ShortCycleReductions.small_shore_near_dyadic_cycle`](../lean/Erdos64/NearDyadicShore.lean#L626) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.11 · 36](fidelity.en.md#f36) | [`Erdos64.ShortCycleReductions.near_dyadic_cycles_of_cut_vertex`](../lean/Erdos64/NearDyadicShore.lean#L797) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.11 · 37](fidelity.en.md#f37) | [`Erdos64.ShortCycleReductions.near_dyadic_cycles_of_disjoint_two_port_blocks`](../lean/Erdos64/NearDyadicShore.lean#L920) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.12 · 38](fidelity.en.md#f38) | [`Erdos64.CyclicBlockCompression.order_bound_of_cyclic_sumset`](../lean/Erdos64/BlockLengthIntervals.lean#L495) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.12 · 39](fidelity.en.md#f39) | [`Erdos64.CyclicBlockCompression.order_bound_of_ne_twice`](../lean/Erdos64/BlockLengthIntervals.lean#L554) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.13 · 40](fidelity.en.md#f40) | [`Erdos64.ShortCycleReductions.exists_dyadic_cycle_family_avoiding_edge`](../lean/Erdos64/CycleDeletion.lean#L332) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.14 · 41](fidelity.en.md#f41) | [`Erdos64.EightNeighborApex.theorem_six_fourteen`](../lean/Erdos64/ApexBlockReduction.lean#L215) | **Native** `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler` |
| [6.15 · 42](fidelity.en.md#f42) | [`Erdos64.EightNeighborApex.theorem_six_fifteen`](../lean/Erdos64/SchurBoundaryClassification.lean#L251) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.16 · 43](fidelity.en.md#f43) | [`Erdos64.FiveBitLabels.no_paired_admissible`](../lean/Erdos64/FiveBitLabels.lean#L43) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 44](fidelity.en.md#f44) | [`Erdos64.ShortCycleReductions.half_integral_two_factor_after_vertex_deletion`](../lean/Erdos64/SpanningFactors.lean#L203) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 45](fidelity.en.md#f45) | [`Erdos64.ShortCycleReductions.half_integral_two_factor_with_edge_weight`](../lean/Erdos64/SpanningFactors.lean#L247) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 46](fidelity.en.md#f46) | [`Erdos64.ShortCycleReductions.strict_fractional_two_factor`](../lean/Erdos64/SpanningFactors.lean#L384) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 47](fidelity.en.md#f47) | [`Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_independent_endpoints`](../lean/Erdos64/OptimalPathDecomposition.lean#L441) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 48](fidelity.en.md#f48) | [`Erdos64.ShortCycleReductions.exists_separated_induced_odd_cycles_of_positive_path_count`](../lean/Erdos64/FactorTutteBarrier.lean#L1444) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 49](fidelity.en.md#f49) | [`Erdos64.ShortCycleReductions.least_half_integral_two_factor_odd_cycle_count_of_minimal`](../lean/Erdos64/FactorHalfWeightLift.lean#L917) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.17 · 50](fidelity.en.md#f50) | [`Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_with_prescribed_cycle_endpoints`](../lean/Erdos64/FactorHalfWeightLift.lean#L1065) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 51](fidelity.en.md#f51) | [`Erdos64.Theta.lift_simple_quotient_cycle_fourfold`](../lean/Erdos64/SmallThetaFactors.lean#L721) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 52](fidelity.en.md#f52) | [`Erdos64.Theta.hasPowerCycle_of_port_perfect_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L830) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 53](fidelity.en.md#f53) | [`Erdos64.Theta.hasPowerCycle_of_partial_port_matching`](../lean/Erdos64/SmallThetaQuotient.lean#L845) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 54](fidelity.en.md#f54) | [`Erdos64.Theta.simple_quotient_not_minDegree_three`](../lean/Erdos64/SmallThetaQuotient.lean#L113) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 55](fidelity.en.md#f55) | [`Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor`](../lean/Erdos64/SmallThetaBranching.lean#L2313) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.18 · 56](fidelity.en.md#f56) | [`Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound`](../lean/Erdos64/SmallThetaLower.lean#L834) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 57](fidelity.en.md#f57) | [`Erdos64.ExpanderExactCycles.exact_even_cycle_window`](../lean/Erdos64/ExpanderEvenWindow.lean#L52) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 58](fidelity.en.md#f58) | [`Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L17) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 59](fidelity.en.md#f59) | [`Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window`](../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L40) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 60](fidelity.en.md#f60) | [`Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L224) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 61](fidelity.en.md#f61) | [`Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry`](../lean/Erdos64/ExpanderProfileEvenWindow.lean#L308) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 62](fidelity.en.md#f62) | [`Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L85) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 63](fidelity.en.md#f63) | [`Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile`](../lean/Erdos64/ExpanderProfilePowerCycles.lean#L108) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 64](fidelity.en.md#f64) | [`Erdos64.ExpanderExactCycles.exists_critical_profile_of_isoperimetry`](../lean/Erdos64/ExpanderCriticalProfile.lean#L247) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.19 · 65](fidelity.en.md#f65) | [`Erdos64.ExpanderExactCycles.critical_profile_dyadic_dissipation`](../lean/Erdos64/ExpanderCriticalProfile.lean#L304) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 66](fidelity.en.md#f66) | [`Erdos64.PlanarSixHub.ChartedCurveEmbedding.facial_triangle_of_cubic_corner`](../lean/Erdos64/CurveTriangleJordan.lean#L1486) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 67](fidelity.en.md#f67) | [`Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_deletion_cofacial`](../lean/Erdos64/PlanarSixHubDeletion.lean#L287) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 68](fidelity.en.md#f68) | [`Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_cofacial`](../lean/Erdos64/PlanarPartnerDeletion.lean#L216) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 69](fidelity.en.md#f69) | [`Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_distance_bounds`](../lean/Erdos64/PlanarPortDistances.lean#L254) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 70](fidelity.en.md#f70) | [`Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_distance_bound`](../lean/Erdos64/PlanarPortDistances.lean#L283) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 71](fidelity.en.md#f71) | [`Erdos64.PlanarSixHub.PortCertificate.baseArcs_return_lower_bound`](../lean/Erdos64/PlanarPortCertificate.lean#L347) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 72](fidelity.en.md#f72) | [`Erdos64.PlanarSixHub.PortCertificate.Wiring.shortCycle_of_splice`](../lean/Erdos64/PlanarPortSplice.lean#L221) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 73](fidelity.en.md#f73) | [`Erdos64.PlanarSixHub.PortCertificate.Wiring.exists_cubic_of_threshold`](../lean/Erdos64/PlanarPortSplice.lean#L508) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 74](fidelity.en.md#f74) | [`Erdos64.PlanarSixHub.mem_component_of_nonseparating_union`](../lean/Erdos64/PlanarWinding.lean#L435) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 75](fidelity.en.md#f75) | [`Erdos64.exists_injective_path_subset`](../lean/Erdos64/PathArc.lean#L375) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 76](fidelity.en.md#f76) | [`Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L947) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 77](fidelity.en.md#f77) | [`Erdos64.PlanarSixHub.CurveEmbedding.exists_disjoint_bivalent_face_access`](../lean/Erdos64/PlanarPortAccess.lean#L995) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 78](fidelity.en.md#f78) | [`Erdos64.PlanarSixHub.CurveEmbedding.exists_outer_face_with_bivalent_access`](../lean/Erdos64/PlanarOuterFace.lean#L275) | `propext`, `Classical.choice`, `Quot.sound` |
| [6.20 · 79](fidelity.en.md#f79) | [`Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_circle_access`](../lean/Erdos64/PlanarPortRouting.lean#L421) | `propext`, `Classical.choice`, `Quot.sound` |

## Aggregate check

In the same run, Lean traversed the dependencies of 14,531 theorem constants in 387 imported modules (357 in `Erdos64` and 30 in `JordanCurveTheorem`). This includes private constants and automatically generated theorems. The union was `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. No `sorryAx` appeared. The script rejects any other axiom. The separate [§4.5 file](../lean/checks/section45/Paper45.lean) prints four additional dependency reports.
