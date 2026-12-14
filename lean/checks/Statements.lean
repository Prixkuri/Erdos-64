import Erdos64

/-! Print the elaborated types of the declarations listed in Archive.lean. -/
set_option pp.fullNames true

-- 01 / 1
#check @Erdos64.hasPowerCycle_of_even_cycle_interval

-- 02 / 1
#check @Erdos64.hasCycleLength_append_complements

-- 03 / 2
#check @Erdos64.PentagonReturns.short_returns

-- 04 / 2
#check @Erdos64.PentagonClusters.no_joint_short_failure

-- 05 / 3
#check @Erdos64.TriangleHexagons.triangle_search

-- 06 / 3
#check @Erdos64.MixedGluing.configuration_counts

-- 07 / 4
#check @Erdos64.HighEvenGirth.theorem_four

-- 08 / 4
#check @Erdos64.HighEvenGirth.theorem_four_asymptotic

-- 09 / 4.5
#check @Erdos64.FixedOrdinaryGirth.exists_power_free_density

-- 10 / 4.5
#check @Erdos64.FixedOrdinaryGirth.fixed_girth_general

-- 11 / 4.5
#check @Erdos64.FixedOrdinaryGirth.linear_short_cycle_packing

-- 12 / 4.6
#check @Erdos64.Theta.exists_even_cycle

-- 13 / 4.6
#check @Erdos64.pack_short_thetas_of_transversal_bound

-- 14 / 4.6
#check @Erdos64.even_cycle_packing_of_thetas

-- 15 / 4.6
#check @Erdos64.exists_bounded_theta_split

-- 16 / 4.6
#check @Erdos64.measurableSet_random_cactus_forest_adj

-- 17 / 4.8
#check @Erdos64.ApexSeriesParallel.apex_cycle_of_leaf_block

-- 18 / 5
#check @Erdos64.Witness370.isRegularOfDegree_three

-- 19 / 5
#check @Erdos64.Witness370.hasCycleLength64

-- 20 / 5
#check @Erdos64.SpliceCertificate.base_census

-- 21 / 5
#check @Erdos64.SpliceCertificate.base_census_9076

-- 22 / 5
#check @Erdos64.SpliceCertificate.base_census_370

-- 23 / 5
#check @Erdos64.SpliceCertificate.block_checks

-- 24 / 6.8
#check @Erdos64.ShortCycleReductions.bipartite_powerCycle_or_smaller_graph

-- 25 / 6.8
#check @Erdos64.ShortCycleReductions.independent_ncard_lt_neighborhood

-- 26 / 6.8
#check @Erdos64.ShortCycleReductions.odd_cycle_after_deleting_edge

-- 27 / 6.9
#check @Erdos64.ShortCycleReductions.equal_shores_of_vertex_deletion

-- 28 / 6.9
#check @Erdos64.ShortCycleReductions.four_cubic_neighbors_of_vertex_deletion

-- 29 / 6.9
#check @Erdos64.ShortCycleReductions.odd_cycle_lengths_of_bipartite_vertex_deletion

-- 30 / 6.10
#check @Erdos64.ShortCycleReductions.dyadic_paths_in_tight_independent_incidence

-- 31 / 6.10
#check @Erdos64.ShortCycleReductions.odd_cycles_through_edge_of_tight_independent_incidence

-- 32 / 6.10
#check @Erdos64.ShortCycleReductions.crossing_neighbor_budget

-- 33 / 6.10
#check @Erdos64.TwoColourReturns.exists_even_returns

-- 34 / 6.10
#check @Erdos64.TwoColourReturns.count_separated_returns

-- 35 / 6.11
#check @Erdos64.ShortCycleReductions.small_shore_near_dyadic_cycle

-- 36 / 6.11
#check @Erdos64.ShortCycleReductions.near_dyadic_cycles_of_cut_vertex

-- 37 / 6.11
#check @Erdos64.ShortCycleReductions.near_dyadic_cycles_of_disjoint_two_port_blocks

-- 38 / 6.12
#check @Erdos64.CyclicBlockCompression.order_bound_of_cyclic_sumset

-- 39 / 6.12
#check @Erdos64.CyclicBlockCompression.order_bound_of_ne_twice

-- 40 / 6.13
#check @Erdos64.ShortCycleReductions.exists_dyadic_cycle_family_avoiding_edge

-- 41 / 6.14
#check @Erdos64.EightNeighborApex.theorem_six_fourteen

-- 42 / 6.15
#check @Erdos64.EightNeighborApex.theorem_six_fifteen

-- 43 / 6.16
#check @Erdos64.FiveBitLabels.no_paired_admissible

-- 44 / 6.17
#check @Erdos64.ShortCycleReductions.half_integral_two_factor_after_vertex_deletion

-- 45 / 6.17
#check @Erdos64.ShortCycleReductions.half_integral_two_factor_with_edge_weight

-- 46 / 6.17
#check @Erdos64.ShortCycleReductions.strict_fractional_two_factor

-- 47 / 6.17
#check @Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_independent_endpoints

-- 48 / 6.17
#check @Erdos64.ShortCycleReductions.exists_separated_induced_odd_cycles_of_positive_path_count

-- 49 / 6.17
#check @Erdos64.ShortCycleReductions.least_half_integral_two_factor_odd_cycle_count_of_minimal

-- 50 / 6.17
#check @Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_with_prescribed_cycle_endpoints

-- 51 / 6.18
#check @Erdos64.Theta.lift_simple_quotient_cycle_fourfold

-- 52 / 6.18
#check @Erdos64.Theta.hasPowerCycle_of_port_perfect_matching

-- 53 / 6.18
#check @Erdos64.Theta.hasPowerCycle_of_partial_port_matching

-- 54 / 6.18
#check @Erdos64.Theta.simple_quotient_not_minDegree_three

-- 55 / 6.18
#check @Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor

-- 56 / 6.18
#check @Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound

-- 57 / 6.19
#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window

-- 58 / 6.19
#check @Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff

-- 59 / 6.19
#check @Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window

-- 60 / 6.19
#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry

-- 61 / 6.19
#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry

-- 62 / 6.19
#check @Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile

-- 63 / 6.19
#check @Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile

-- 64 / 6.19
#check @Erdos64.ExpanderExactCycles.exists_critical_profile_of_isoperimetry

-- 65 / 6.19
#check @Erdos64.ExpanderExactCycles.critical_profile_dyadic_dissipation

-- 66 / 6.20
#check @Erdos64.PlanarSixHub.ChartedCurveEmbedding.facial_triangle_of_cubic_corner

-- 67 / 6.20
#check @Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_deletion_cofacial

-- 68 / 6.20
#check @Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_cofacial

-- 69 / 6.20
#check @Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_distance_bounds

-- 70 / 6.20
#check @Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_distance_bound

-- 71 / 6.20
#check @Erdos64.PlanarSixHub.PortCertificate.baseArcs_return_lower_bound

-- 72 / 6.20
#check @Erdos64.PlanarSixHub.PortCertificate.Wiring.shortCycle_of_splice

-- 73 / 6.20
#check @Erdos64.PlanarSixHub.PortCertificate.Wiring.exists_cubic_of_threshold

-- 74 / 6.20
#check @Erdos64.PlanarSixHub.mem_component_of_nonseparating_union

-- 75 / 6.20
#check @Erdos64.exists_injective_path_subset

-- 76 / 6.20
#check @Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_face_access

-- 77 / 6.20
#check @Erdos64.PlanarSixHub.CurveEmbedding.exists_disjoint_bivalent_face_access

-- 78 / 6.20
#check @Erdos64.PlanarSixHub.CurveEmbedding.exists_outer_face_with_bivalent_access

-- 79 / 6.20
#check @Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_circle_access
