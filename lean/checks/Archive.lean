import Erdos64
import Lean.Util.CollectAxioms

/-!
Run from the Lean package with `lake env lean checks/Archive.lean`.
The first check follows dependencies from *all* imported theorem constants
in the two libraries, including private and generated theorems. The second
reports the actual dependencies of selected results individually.
-/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool, ``Lean.trustCompiler]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Erdos64." || mod.toString.startsWith "JordanCurveTheorem." then
      modules := modules + 1
      for ci in data.constants do
        if let .thmInfo info := ci then
          roots := roots.push info.name
  unless modules == 387 do
    throwError "Expected 357 project modules and 30 Jordan theorem modules, got {modules}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless allowedAxioms.contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Modules {modules}, theorem constants {roots.size}, axioms {state.axioms}"

-- §1
#print axioms Erdos64.hasPowerCycle_of_even_cycle_interval
#print axioms Erdos64.hasCycleLength_append_complements

-- §2
#print axioms Erdos64.PentagonReturns.short_returns
#print axioms Erdos64.PentagonClusters.no_joint_short_failure

-- §3
#print axioms Erdos64.TriangleHexagons.triangle_search
#print axioms Erdos64.MixedGluing.configuration_counts

-- §4
#print axioms Erdos64.HighEvenGirth.theorem_four
#print axioms Erdos64.HighEvenGirth.theorem_four_asymptotic

-- §4.5
#print axioms Erdos64.FixedOrdinaryGirth.exists_power_free_density
#print axioms Erdos64.FixedOrdinaryGirth.fixed_girth_general
#print axioms Erdos64.FixedOrdinaryGirth.linear_short_cycle_packing

-- §4.6
#print axioms Erdos64.Theta.exists_even_cycle
#print axioms Erdos64.pack_short_thetas_of_transversal_bound
#print axioms Erdos64.even_cycle_packing_of_thetas
#print axioms Erdos64.exists_bounded_theta_split
#print axioms Erdos64.measurableSet_random_cactus_forest_adj

-- §4.8
#print axioms Erdos64.ApexSeriesParallel.apex_cycle_of_leaf_block

-- §5
#print axioms Erdos64.Witness370.isRegularOfDegree_three
#print axioms Erdos64.Witness370.hasCycleLength64
#print axioms Erdos64.SpliceCertificate.base_census
#print axioms Erdos64.SpliceCertificate.base_census_9076
#print axioms Erdos64.SpliceCertificate.base_census_370
#print axioms Erdos64.SpliceCertificate.block_checks

-- §6.8
#print axioms Erdos64.ShortCycleReductions.bipartite_powerCycle_or_smaller_graph
#print axioms Erdos64.ShortCycleReductions.independent_ncard_lt_neighborhood
#print axioms Erdos64.ShortCycleReductions.odd_cycle_after_deleting_edge

-- §6.9
#print axioms Erdos64.ShortCycleReductions.equal_shores_of_vertex_deletion
#print axioms Erdos64.ShortCycleReductions.four_cubic_neighbors_of_vertex_deletion
#print axioms Erdos64.ShortCycleReductions.odd_cycle_lengths_of_bipartite_vertex_deletion

-- §6.10
#print axioms Erdos64.ShortCycleReductions.dyadic_paths_in_tight_independent_incidence
#print axioms Erdos64.ShortCycleReductions.odd_cycles_through_edge_of_tight_independent_incidence
#print axioms Erdos64.ShortCycleReductions.crossing_neighbor_budget
#print axioms Erdos64.TwoColourReturns.exists_even_returns
#print axioms Erdos64.TwoColourReturns.count_separated_returns

-- §6.11
#print axioms Erdos64.ShortCycleReductions.small_shore_near_dyadic_cycle
#print axioms Erdos64.ShortCycleReductions.near_dyadic_cycles_of_cut_vertex
#print axioms Erdos64.ShortCycleReductions.near_dyadic_cycles_of_disjoint_two_port_blocks

-- §6.12
#print axioms Erdos64.CyclicBlockCompression.order_bound_of_cyclic_sumset
#print axioms Erdos64.CyclicBlockCompression.order_bound_of_ne_twice

-- §6.13
#print axioms Erdos64.ShortCycleReductions.exists_dyadic_cycle_family_avoiding_edge

-- §6.14
#print axioms Erdos64.EightNeighborApex.theorem_six_fourteen

-- §6.15
#print axioms Erdos64.EightNeighborApex.theorem_six_fifteen

-- §6.16
#print axioms Erdos64.FiveBitLabels.no_paired_admissible

-- §6.17
#print axioms Erdos64.ShortCycleReductions.half_integral_two_factor_after_vertex_deletion
#print axioms Erdos64.ShortCycleReductions.half_integral_two_factor_with_edge_weight
#print axioms Erdos64.ShortCycleReductions.strict_fractional_two_factor
#print axioms Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_independent_endpoints
#print axioms Erdos64.ShortCycleReductions.exists_separated_induced_odd_cycles_of_positive_path_count
#print axioms Erdos64.ShortCycleReductions.least_half_integral_two_factor_odd_cycle_count_of_minimal
#print axioms Erdos64.ShortCycleReductions.exists_optimal_path_decomposition_with_prescribed_cycle_endpoints

-- §6.18
#print axioms Erdos64.Theta.lift_simple_quotient_cycle_fourfold
#print axioms Erdos64.Theta.hasPowerCycle_of_port_perfect_matching
#print axioms Erdos64.Theta.hasPowerCycle_of_partial_port_matching
#print axioms Erdos64.Theta.simple_quotient_not_minDegree_three
#print axioms Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor
#print axioms Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound

-- §6.19
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window
#print axioms Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff
#print axioms Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry
#print axioms Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile
#print axioms Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile
#print axioms Erdos64.ExpanderExactCycles.exists_critical_profile_of_isoperimetry
#print axioms Erdos64.ExpanderExactCycles.critical_profile_dyadic_dissipation

-- §6.20
#print axioms Erdos64.PlanarSixHub.ChartedCurveEmbedding.facial_triangle_of_cubic_corner
#print axioms Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_deletion_cofacial
#print axioms Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_cofacial
#print axioms Erdos64.PlanarSixHub.ChartedCurveEmbedding.consecutive_spoke_distance_bounds
#print axioms Erdos64.PlanarSixHub.ChartedCurveEmbedding.partner_deletion_distance_bound
#print axioms Erdos64.PlanarSixHub.PortCertificate.baseArcs_return_lower_bound
#print axioms Erdos64.PlanarSixHub.PortCertificate.Wiring.shortCycle_of_splice
#print axioms Erdos64.PlanarSixHub.PortCertificate.Wiring.exists_cubic_of_threshold
#print axioms Erdos64.PlanarSixHub.mem_component_of_nonseparating_union
#print axioms Erdos64.exists_injective_path_subset
#print axioms Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_face_access
#print axioms Erdos64.PlanarSixHub.CurveEmbedding.exists_disjoint_bivalent_face_access
#print axioms Erdos64.PlanarSixHub.CurveEmbedding.exists_outer_face_with_bivalent_access
#print axioms Erdos64.PlanarSixHub.CurveEmbedding.exists_bivalent_circle_access
