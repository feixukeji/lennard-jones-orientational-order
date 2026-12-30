import Main

/-! Check each declaration in the imported project, including generated and
private declarations. Only the 25 indicated certificate axioms are exempt
from the three-axiom check. A missing certificate is also reported. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := [`Main, `Statement, `Order, `Orient, `SunHu, `LJExp, `LJLow,
    `LJLocal, `LJ, `LJCheck, `OAI]
  let certs := ["block_ok", "cells0A", "cells0B", "cells0C", "cells1A", "cells1B",
    "cells1C", "local_ok", "origin_ok", "p_ok", "quad_ok", "res_ok", "tail_ok",
    "tauCells0", "tauCells1", "tauCells2", "tauCells3", "tauCells4", "tauCells5",
    "tauCells6", "tauCells7", "tauCells8", "tauOrigin_ok", "tauRes_ok", "tauTail_ok"]
  let nativeNames := certs.map fun s => ("LJCert." ++ s ++ "._native.native_decide.ax_1_1").toName
  let core := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut declarations := 0
  let mut theorems := 0
  let mut standard := 0
  for mod in env.header.moduleNames do
    if roots.contains mod.getRoot then mods := mods.insert mod
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mods.contains mod do continue
    declarations := declarations + 1
    if info.isTheorem then theorems := theorems + 1
    if let .axiomInfo _ := info then
      unless (`LJ.Cert).isPrefixOf mod && nativeNames.contains n do
        throwError "Unexpected axiom {n} declared in {mod}"
    let deps ← collectAxioms n
    if deps.all core.contains then standard := standard + 1
    for a in deps do
      unless core.contains a || nativeNames.contains a do
        throwError "Unexpected dependency {a} of {n} in {mod}"
      seen := seen.insert a
  for n in nativeNames do
    unless seen.contains n do throwError "Missing certificate {n}"
  IO.println s!"Modules: {mods.toArray.size}"
  IO.println s!"Declarations: {declarations}; theorems: {theorems}; core only: {standard}"
  for m in mods.toArray.qsort Name.lt do IO.println s!"Module {m}"
  for a in seen.toArray.qsort Name.lt do IO.println s!"Dependency {a}"
  IO.println "All declarations passed."

#print axioms Orient.corollary91
#print axioms Orient.gibbs_iff
#print axioms Orient.thinning_trees
#print axioms Orient.lemma21
#print axioms Orient.thinning
#print axioms Orient.Concrete.Code.compatible_atlas
#print axioms Orient.Rec.records
#print axioms Orient.Rec.measurable_pieces
#print axioms Orient.Rec.fibre_geometry
#print axioms Orient.Rec.Fibre.count_layout
#print axioms Orient.Rec.Fibre.alphabet_partition
#print axioms Orient.Rec.Fibre.small_alphabet
#print axioms Orient.Rec.Fibre.two_transitions
#print axioms Orient.Rec.Fibre.count_labels
#print axioms Orient.Rec.Fibre.square_strain
#print axioms Orient.Rec.Fibre.fine_step
#print axioms Orient.Rec.Fibre.alphabet_bound
#print axioms Orient.lemma42
#print axioms Orient.coding
#print axioms Orient.Vib.smooth_energy
#print axioms Orient.Vib.Mod.directed_pairs
#print axioms Orient.Vib.Mod.phi_line
#print axioms Orient.Vib.Mod.site_derivatives
#print axioms Orient.Vib.Mod.correction_hessian
#print axioms Orient.Vib.Mod.small_lists
#print axioms Orient.Vib.Mod.complete_forms
#print axioms Orient.Vib.Mod.Valid.edge_budget
#print axioms Orient.Vib.Mod.correction_remainders
#print axioms Orient.Vib.Mod.model_value
#print axioms Orient.Vib.Mod.cost_table
#print axioms Orient.Vib.Mod.parameters_uniform
#print axioms Orient.Vib.responses_uniform
#print axioms Orient.Vib.Block.resolution
#print axioms Orient.Vib.Block.trace_low
#print axioms Orient.Vib.Mod.long_lists
#print axioms Orient.Vib.Mod.long_pairs
#print axioms Orient.Vib.Block.match_tori
#print axioms Orient.Vib.Block.comparison_charts
#print axioms Orient.Vib.traces_uniform
#print axioms Orient.Vib.branch_stability
#print axioms Orient.Vib.stable_uniform
#print axioms Orient.Vib.free_uniform
#print axioms Orient.Vib.Prepared.physical_lists
#print axioms Orient.Vib.DiscChart.physical_remainder
#print axioms Orient.Vib.coefficient_mass
#print axioms Orient.Vib.static_taylor
#print axioms Orient.Vib.Mod.site_series
#print axioms Orient.Vib.DiscFrame.actual_offset
#print axioms Orient.Vib.offset_estimate
#print axioms Orient.Vib.static_linear
#print axioms Orient.Vib.static_rank
#print axioms Orient.Vib.static_stress
#print axioms Orient.Vib.Pinned.Consistent.polar_bounds
#print axioms Orient.Vib.Pinned.pair_bounds
#print axioms Orient.Vib.Pinned.Net.window_energy
#print axioms Orient.Vib.Pinned.Net.lists_bound
#print axioms Orient.Vib.Pinned.routed_forms
#print axioms Orient.Vib.Pinned.mean_forms
#print axioms Orient.Vib.Pinned.Net.point_near_pin
#print axioms Orient.Vib.Pinned.extras_bound
#print axioms Orient.Vib.Pinned.graph_forms
#print axioms Orient.Vib.Pinned.mean_graph
#print axioms Orient.Vib.Pinned.true_correction
#print axioms Orient.Vib.Pinned.Net.partition_pairs
#print axioms Orient.Vib.Pinned.true_pairs
#print axioms Orient.Vib.Pinned.agreement
#print axioms Orient.Vib.Pinned.convex_extension
#print axioms Orient.Vib.FinVol.Radial.cut_le_wall
#print axioms Orient.Vib.centered_tilt
#print axioms Orient.Vib.Pinned.physical_path
#print axioms Orient.Vib.Pinned.record_meas
#print axioms Orient.Vib.Pinned.physical_pressure
#print axioms Orient.Vib.Pinned.Net.total_cost
#print axioms Orient.Vib.Pinned.Net.weighted_frame
#print axioms Orient.Vib.Pinned.frame_range
#print axioms Orient.Vib.Pinned.Net.chart_of_depth
#print axioms Orient.Vib.Pinned.Net.contrast_dual
#print axioms Orient.Vib.Pinned.Net.lattice_path
#print axioms Orient.Vib.Pinned.Net.wall_strength
#print axioms Orient.Vib.Pinned.Net.strong_wall
#print axioms Orient.Vib.Pinned.Net.row_budget
#print axioms Orient.Vib.Pinned.Net.long_wall_budget
#print axioms Orient.Vib.Wedge.logarithmic
#print axioms Orient.Vib.Wedge.patch_log
#print axioms Orient.Vib.Pinned.Net.physical_lists_log
#print axioms Orient.Vib.Pinned.Net.shallow_log
#print axioms Orient.Vib.Pinned.Net.log_point
#print axioms Orient.Vib.Pinned.Net.lists_log
#print axioms Orient.Vib.MaxLinear.plane_max
#print axioms Orient.Vib.Pinned.Net.list_moment
#print axioms Orient.Vib.Pinned.Net.mass_moment
#print axioms Orient.Vib.Pinned.Net.point_variance
#print axioms Orient.Vib.Pinned.Net.low_cost
#print axioms Orient.Vib.Pinned.Net.integrate_graph
#print axioms Orient.Vib.Pinned.Net.rates_budget
#print axioms Orient.Vib.Pinned.Net.cover_trace
#print axioms Orient.Vib.Mod.Valid.mass_trace
#print axioms Orient.Vib.Pinned.Net.bounded_gap
#print axioms Orient.Vib.Pinned.Net.parallel_lines
#print axioms Orient.Vib.Pinned.Net.mean_dual
#print axioms Orient.Vib.Pinned.Net.read_embedding
#print axioms Orient.Vib.Pinned.Net.square_trace
#print axioms Orient.Vib.Block.chosen_layer
#print axioms Orient.Vib.Block.layer_coercive
#print axioms Orient.Vib.Pinned.Net.graph_boxes
#print axioms Orient.Vib.Pinned.Net.graph_long_pairs
#print axioms Orient.Vib.Pinned.Net.force_patch
#print axioms Orient.Vib.Pinned.Net.graph_long_lists
#print axioms Orient.Vib.Pinned.Net.graph_force_sum
#print axioms Orient.Vib.Pinned.Net.grouped_tests
#print axioms Orient.Vib.Pinned.Net.graph_work
#print axioms Orient.Vib.Pinned.Net.match_graph
#print axioms Orient.Vib.Pinned.Net.graph_comparison
#print axioms Orient.Vib.Pinned.Net.graph_volume
#print axioms Orient.Vib.Pinned.graph_pressure
#print axioms Orient.Vib.Pinned.wall_catalogue
#print axioms Orient.Vib.Pinned.list_equiv_sum
#print axioms Orient.Vib.Pinned.wall_order
#print axioms Orient.Vib.Pinned.paired_pressure
#print axioms Orient.Vib.MassPath.tangent_pressure
#print axioms Orient.Vib.Pinned.Net.physical_basis
#print axioms Orient.Vib.Pinned.Net.wall_variance
#print axioms Orient.Vib.Pinned.Net.dynamic_offset
#print axioms Orient.Vib.Pinned.Net.motion_dual
#print axioms Orient.Vib.Pinned.Net.wall_forces
#print axioms Orient.Vib.Pinned.Net.wall_motion
#print axioms Orient.Vib.Pinned.Net.local_sync
#print axioms Orient.Vib.Pinned.Net.angle_moment
#print axioms Orient.Vib.Pinned.Net.motion_pressure
#print axioms Orient.Vib.Mod.pair_jet
#print axioms Orient.Vib.Mod.pair_expansion
#print axioms Orient.Vib.Mod.pair_direction
#print axioms Orient.Vib.Mod.guarded_line
#print axioms Orient.Vib.Mod.difference_affine
#print axioms Orient.Vib.Mod.difference_transfer
#print axioms Orient.Vib.Mod.difference_taylor
#print axioms Orient.Vib.Mod.guard_table
#print axioms Orient.Vib.Pinned.sign_max
#print axioms Orient.Vib.Pinned.signed_family
#print axioms Orient.Vib.Pinned.Net.total_trace
#print axioms Orient.Vib.Pinned.Net.total_moment
#print axioms Orient.Vib.Pinned.Net.guard_work
#print axioms Orient.Vib.Pinned.Net.guard_variance
#print axioms Orient.Vib.Pinned.Net.correction_motion
#print axioms Orient.Vib.Pinned.Net.routed_work
#print axioms Orient.Vib.Pinned.Net.routed_family
#print axioms Orient.Vib.Pinned.Net.extra_motion
#print axioms Orient.Vib.Pinned.Net.smooth_motion
#print axioms Orient.Vib.Pinned.Net.linear_pressure
#print axioms Orient.Vib.Pinned.linear_fibre
#print axioms Orient.Vib.Pinned.Net.graph_covariance
#print axioms Orient.Vib.Pinned.Net.cost_cover
#print axioms Orient.Vib.Pinned.Net.rotation_layer
#print axioms Orient.Vib.Pinned.Net.pair_rotation
#print axioms Orient.Vib.Pinned.Net.list_rotation
#print axioms Orient.Vib.Pinned.Net.wall_rotation
#print axioms Orient.Vib.Pinned.Net.rotation_estimate
#print axioms Orient.Vib.Pinned.Net.balanced_frame
#print axioms Orient.Vib.Pinned.offset_fibre
#print axioms Orient.Vib.Pinned.Net.bulk_offset
#print axioms Orient.Vib.Pinned.Net.compare_layer
#print axioms Orient.Vib.Pinned.Net.bulk_transfer
#print axioms Orient.Vib.Pinned.Net.guard_bulk
#print axioms Orient.Vib.Pinned.Net.pair_bulk
#print axioms Orient.Vib.Pinned.Net.wall_projection
#print axioms Orient.Vib.Pinned.Net.wall_bulk
#print axioms Orient.Vib.Mod.reference_slope
#print axioms Orient.Vib.Pinned.Net.common_derivative
#print axioms Orient.Vib.Pinned.Net.dynamic_stress
#print axioms Orient.Vib.Pinned.comparison
#print axioms Orient.proposition43
#print axioms Orient.vibration
#print axioms Orient.Faces.covered_le
#print axioms Orient.Rec.record_price
#print axioms Orient.Rec.colour_minimum
#print axioms Orient.Rec.layout_meas
#print axioms Orient.Rec.word_partition
#print axioms Orient.Rec.word_change
#print axioms Orient.Rec.layout_mass
#print axioms Orient.Rec.word_sum
#print axioms Orient.Rec.entropy_cut
#print axioms Orient.Rec.fibre_entropy
#print axioms Orient.Rec.record_deficit
#print axioms Orient.Rec.test_log
#print axioms Orient.Rec.early_rare
#print axioms Orient.Rec.test_cover
#print axioms Orient.Rec.deep_ring
#print axioms Orient.Rec.drop_walls
#print axioms Orient.Rec.trigger_one
#print axioms Orient.Rec.exit_integral
#print axioms Orient.Rec.successful_exit
#print axioms Orient.Rec.annular_deficit
#print axioms Orient.Faces.void_area
#print axioms Orient.Rec.void_gain
#print axioms Orient.Rec.light_sample
#print axioms Orient.Rec.ring_margin
#print axioms Orient.Rec.quiet_edge
#print axioms Orient.Rec.deformed_wind
#print axioms Orient.Rec.old_orientation
#print axioms Orient.Faces.closed_intersection
#print axioms Orient.Rec.star_embedding
#print axioms Orient.Rec.fitted_labels
#print axioms Orient.Rec.fit_success
#print axioms Orient.Rec.failed_fit
#print axioms Orient.Rec.fit_matrix
#print axioms Orient.Rec.fitted_motion
#print axioms Orient.Rec.test_weights
#print axioms Orient.Rec.read_average
#print axioms Orient.Rec.fit_uniform
#print axioms Orient.Rec.window_failure
#print axioms Orient.Rec.grid_fit
#print axioms Orient.Rec.window_displacement
#print axioms Orient.Rec.label_distance
#print axioms Orient.Rec.walk_labels
#print axioms Orient.Rec.common_chart
#print axioms Orient.proposition51
#print axioms Orient.total
#print axioms Orient.Swap.smooth_uniform
#print axioms Orient.Swap.refill_uniform
#print axioms Orient.lemma61
#print axioms Orient.Evo.Low.ideal_log
#print axioms Orient.Swap.End.periodic_weight
#print axioms Orient.Swap.End.Context.layout_bits
#print axioms Orient.Swap.End.Context.layout_prior
#print axioms Orient.Swap.End.mass_uniform
#print axioms Orient.four_integrals
#print axioms Orient.localization
#print axioms Orient.Swap.Str.conditioning
#print axioms Orient.Swap.Str.ideal_selection
#print axioms Orient.Swap.Str.ideal_sample
#print axioms Orient.Swap.Str.wall_exchange
#print axioms Orient.Swap.Str.wall_allowance
#print axioms Orient.Swap.Str.plane_quadratic
#print axioms Orient.Swap.Str.ring_curvature
#print axioms Orient.Swap.Str.strip_smooth
#print axioms Orient.Swap.Str.bit_cancel
#print axioms Orient.Swap.Str.rate_cancel
#print axioms Orient.Swap.Str.smooth_exchange
#print axioms Orient.Swap.Str.first_refill
#print axioms Orient.Swap.Str.Stitch.old_periodic
#print axioms Orient.Swap.Str.last_complete
#print axioms Orient.Swap.Str.physical_exchange
#print axioms Orient.Swap.Str.lift_integration
#print axioms Orient.Swap.Str.label_integration
#print axioms Orient.Swap.Str.seam_integration
#print axioms Orient.Swap.Str.source_count
#print axioms Orient.Swap.Str.refill_count
#print axioms Orient.Swap.Str.periodic_count
#print axioms Orient.Swap.Str.old_law
#print axioms Orient.Swap.Str.ideal_trial
#print axioms Orient.Swap.Str.strip_coordinates
#print axioms Orient.Swap.Str.trial_perm
#print axioms Orient.Swap.Str.one_trial
#print axioms Orient.Swap.Str.physical_trials
#print axioms Orient.Swap.Str.steps
#print axioms Orient.exchanges
#print axioms Orient.proposition71
#print axioms Orient.Swap.incoming_zero
#print axioms Orient.Swap.Jet.wall_jets
#print axioms Orient.Swap.Jet.prod_jets
#print axioms Orient.Swap.Jet.star_jets
#print axioms Orient.Swap.Jet.gate_orbit
#print axioms Orient.Swap.Jet.bit_jets
#print axioms Orient.Swap.Jet.old_test_jets
#print axioms Orient.Swap.Jet.stable_completion
#print axioms Orient.Swap.Jet.weight_jets
#print axioms Orient.Swap.Jet.prelim_jets
#print axioms Orient.Swap.Jet.exit_jets
#print axioms Orient.Swap.Jet.localH_jets
#print axioms Orient.Swap.Jet.interior_jets
#print axioms Orient.Swap.Jet.flat_extension
#print axioms Orient.Swap.Jet.normalizer_jets
#print axioms Orient.Swap.Jet.raw_uniform
#print axioms Orient.incoming
#print axioms Orient.lemma81
#print axioms Orient.Swap.Jet.normalizer_bounds
#print axioms Orient.Swap.Jet.coefficient_bounds
#print axioms Orient.Evo.gas_energy
#print axioms Orient.Evo.sector_space
#print axioms Orient.Evo.sector_partials
#print axioms Orient.Evo.sector_borel
#print axioms Orient.Evo.action_energy
#print axioms Orient.Evo.action_measure
#print axioms Orient.Evo.Action.clipped_product
#print axioms Orient.Evo.Action.average
#print axioms Orient.Evo.Action.operator
#print axioms Orient.Evo.represented
#print axioms Orient.Evo.physical_operator
#print axioms Orient.Evo.solution_unique
#print axioms Orient.Evo.strong_flow
#print axioms Orient.Evo.sector_evolution
#print axioms Orient.Evo.gas_insertion
#print axioms Orient.Evo.flow_tree
#print axioms Orient.Evo.flow_local
#print axioms Orient.Evo.mixed_integral
#print axioms Orient.Evo.mixed_exp
#print axioms Orient.Evo.Flow.flow_integral
#print axioms Orient.Evo.Flow.flow_mass
#print axioms Orient.Evo.Flow.flow_far
#print axioms Orient.Evo.Flow.flow_factor
#print axioms Orient.Evo.Flow.flow_exponent
#print axioms Orient.Evo.Flow.flow_terms
#print axioms Orient.Evo.Flow.sources_of_terms
#print axioms Orient.Evo.physical_sources
#print axioms Orient.Evo.flow_bootstrap
#print axioms Orient.Evo.flow_norms
#print axioms Orient.Evo.Volume.star_image
#print axioms Orient.Evo.Volume.completion_image
#print axioms Orient.Evo.Volume.fit_image
#print axioms Orient.Evo.Volume.regularity_image
#print axioms Orient.Evo.Volume.selection_image
#print axioms Orient.Evo.Volume.conv_image
#print axioms Orient.Evo.Volume.matching_rates
#print axioms Orient.Evo.Volume.Aligned.germ
#print axioms Orient.Evo.Volume.Samples.project_preserving
#print axioms Orient.Evo.Volume.volume_energy
#print axioms Orient.Evo.Volume.branch_product
#print axioms Orient.Evo.Volume.Side.pointwise
#print axioms Orient.Evo.Volume.common_centres
#print axioms Orient.Evo.Volume.volume_of_centres
#print axioms Orient.Evo.Volume.volume_sources
#print axioms Orient.Evo.Volume.compare_volumes
#print axioms Orient.Evo.finite_flow
#print axioms Orient.propagation
#print axioms Orient.lemma82
#print axioms Orient.Swap.protected_uniform
#print axioms Orient.Evo.Dyn.integrate_split
#print axioms Orient.Evo.Dyn.jump_identity
#print axioms Orient.Evo.Dyn.push
#print axioms Orient.weak_equations
#print axioms Orient.dynamics
#print axioms Orient.Swap.transport_kl
#print axioms Orient.Swap.exchange_entropy
#print axioms Orient.Swap.Str.ready
#print axioms Orient.Swap.Str.strip_table
#print axioms Orient.other_marks
#print axioms Orient.starEstimate
#print axioms Orient.static
#print axioms Orient.squareTransfer
#print axioms Orient.uniform_limits
#print axioms Orient.all_inputs
#print axioms Orient.all_stages
#print axioms Orient.stage_sequence
#print axioms Orient.finite_order
#print axioms Orient.periodicLimit
#print axioms Orient.theorem11
#print axioms Orient.theorem11_full
