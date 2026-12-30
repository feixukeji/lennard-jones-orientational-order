# Guide to the proofs

The numbering refers to version 2 of [the paper](../main.tex). The namespace
is `Orient` unless otherwise indicated. [Statement.lean](Statement.lean)
defines the observables and quantifiers. A definition of a proposition
records the claim; only a proof of that proposition establishes it.

## Index

| Paper | Lean result or proof used in its place |
| --- | --- |
| Theorem 1.1 and other marks | [`theorem11`, `theorem11_full`](Main.lean) |
| Lemma 2.1 | [`lemma21`, `thinning`](Order/Thinning.lean) |
| Lemma 2.2 | [`Rigid.charts`](Orient/Rigid/Charts.lean) on discs; [`Rec.common_chart`](Order/CommonChart.lean) for the annuli used in the proof |
| Lemma 4.1 | [`lemma41`](Order/Static.lean) |
| Lemma 4.2 | [`lemma42`](Order/Coding.lean) |
| Proposition 4.3 | [`proposition43`](Order/Vibration.lean) and [`Vib.stable_uniform`](Order/Stability.lean) |
| Proposition 5.1 | [`proposition51`](Order/Total.lean) |
| Lemma 6.1 | [`lemma61`, `four_integrals`](Order/Localization.lean) |
| Proposition 7.1 | [`proposition71`](Order/Exchanges.lean) |
| Lemma 7.2 | [`Swap.transport_kl`](Order/Transport.lean), [`Swap.exchange_entropy`](Order/Exchange.lean) and [`Swap.Str.strip_table`](Order/StripMetric.lean) |
| Lemma 8.1 | [`lemma81`](Order/Incoming.lean) |
| Lemma 8.2 | [`lemma82`](Order/Propagation.lean) |
| Corollary 9.1 | [`corollary91`](Main.lean) |
| Lemma A.1 | [`Vib.Pinned.mean_forms`](Order/RoutedForms.lean), [`Vib.Pinned.mean_graph`](Order/GraphForms.lean) and [`Vib.Mod.complete_forms`](Order/SmallLists.lean) |
| Lemma B.1 | [`Vib.localCoupling`](Orient/Vib/Coupling.lean) and the trace estimates described below |
| Lemma C.1 | [`Vib.Pinned.Net.smooth_motion`](Order/CombinedMotion.lean), [`Vib.Pinned.Net.wall_motion`](Order/WallMotion.lean) and [`Vib.Pinned.linear_fibre`](Order/LinearFibre.lean) |

## Theorem 1.1 and Corollary 9.1

* **Theorem 1.1.** [Main.lean](Main.lean) proves `theorem11 : Main`.
  The exponents are real, with `6 ≤ n < m`. The interval of chemical
  potentials is closed, bounded and strictly above the ground-state
  energy; its endpoints may coincide. For each sufficiently small fixed
  positive `q`, the constants and temperature threshold are uniform on
  that interval. For each permitted `β` and `μ`, a single stationary
  Gibbs measure has both limits, a count limit at least `c > 0`, a ratio
  in `[1 − C/β, 1]`, positive mean density, and normalized one-point
  order at least `1 − C/β`. It breaks rotational symmetry. The filter
  `far` takes the limit as the norm of the displacement tends to infinity
  at fixed temperature, in all directions.
* **Other marks.** `theorem11_full : Full` includes the result for all
  compatible marks and Corollary 9.1 on that same measure.
  `other_marks` and `extend_marks` compare the two
  deficits on a fixed state. `simultaneous_marks : Full ↔ Main` proves
  that all compatible marks can be included with the same state after
  doubling the constant. No covariance under rotations is required for
  the additional marks. `rotate_mark` proves the spin-six transformation
  law for the original mark.
* **Corollary 9.1.** `corollary91` proves both conclusions for every
  Gibbs state with `2 < n < m` and positive inverse temperature.
  `tail_law_stationary` gives one exceptional null set for all translations.
  `smoothed_limit` allows two independently chosen real test functions.
  `limits` identifies both ordinary limits with second moments of tail
  conditional expectations. `uniform_limits` gives the count lower bound
  and the weaker ratio bound `[0,1]` for every Gibbs state in the
  low-temperature range. Theorem 1.1 is an existence assertion.
* **Specification.** `gibbs_iff` relates the square DLR equations to the
  tempered specification. `bounded_windows` gives the bounded Borel
  window version, local moments and absolute convergence of the field.
  `cyclic_iff`, `least_tolerance`, `mark_eq`, `error_eq`, `mu_eq` and
  `spacing_eq` relate the geometric and thermodynamic conventions.

## Finite periods

* **Lemma 2.1.** [Order/Thinning.lean](Order/Thinning.lean) proves
  `lemma21 : Thin.Cluster.InitialBounds` and `thinning : Thinning`.
  The retained particles are almost surely separated. The coupling is unnormalized,
  so its marginals have the same total mass. The mixed bounds hold
  through order seven both on every sufficiently large torus and on
  the plane. Later increments only need order six on the plane. `volBound` compares
  each torus with the plane; the two-torus estimate follows by the
  triangle inequality, and `DiscEstimate` also gives a direct comparison.
  `Thin.Cluster.expansion` uses subset convolution and a forest recursion
  with shared priorities. `activity_control` treats repeated derivatives
  and deletions by divided differences. The volume estimate removes
  attractive image terms one ordered pair at a time. `two_pin_change`
  gives a forest with at most two roots. `two_pin_integral` uses a common
  translation to integrate the marked kernel. This replaces the
  interpolation of the image terms in the paper.
* **Lemma 2.2.** `Rigid.charts` gives the vertex statement on an interior
  disc, with injection, coverage, orientation and the rigid approximation.
  `rigidity` treats Lipschitz maps on fixed shapes with finite convex
  covers; `discFixedPoint` gives the planar fixed point theorem.
  `Rigid.field_seed` and `Rigid.match_labels` give continuation from a
  specified patch and agreement on disc overlaps. The general continuous
  statement about arbitrary annuli and homotopies is bypassed. Section 5 uses a
  direct construction on the low-strain annulus. `Rec.label_distance`
  and `Rec.walk_labels` prove consistency for all the paths used there.
  The separate quantitative lower bounds for each type of nontrivial
  holonomy are bypassed.
* **Spacing and Section 3.** [Orient/Table.lean](Orient/Table.lean)
  gives the order of choices. `calibration` proves the numerical
  conditions on a common tail. `spacing` constructs the stage spacings
  from the free energy, and `Concrete.root_unique` gives uniqueness.
  [Geometry.lean](Orient/Design/Geometry.lean) defines the retained
  labels, fitted motion and polygon. [Selection.lean](Orient/Design/Selection.lean)
  defines the two completions, tests and weights. The zero padding
  outside the tested patch and its forced spoke endpoints is part of
  the definition. `Concrete.gates` proves the identities used to
  install colours and normalize the exit rate.
* **Lemma 4.1.** `lemma41` is the periodic static inequality in physical
  variables. `static` specializes it to the reference periods of the
  induction. `Faces.occupied_le` compares the occupied area with a sum
  over ordered triples. `skip_area` bounds the loss at omitted vertices.
* **Lemma 4.2.** [Order/Coding.lean](Order/Coding.lean) proves `lemma42`
  and `coding : Coding D`. The estimate holds for every spaced
  stage on a uniform tail of Table 1. `Concrete.Code.compatible_atlas` constructs one chart
  system for the occupied regular leaves. `parent_step` and
  `no_independent_origins` enforce agreement along the tree. Each child
  inherits the parent labels on the overlap in the appropriate lift.
  `Concrete.Code.atlas_ok` proves coverage and uniqueness of candidate
  lifts. `Rec.records` proves decoding and prefix separation.
  `Rec.measurable_pieces` proves measurability by decoding a finite
  table indexed by the ranks of the sites in each leaf. `Rec.fibre_geometry`
  gives the relative displacement estimate, the deep wall comparison
  and the energy and depth charges, including after further conditioning.
  `Rec.Fibre.alphabet_bound` and `Rec.Fibre.word_length` give the length
  estimate. There are three changes in the proof:
  * The boundary trace estimate `Rec.Fibre.trace_diff` controls the coarse
    averages. Only one finer average is encoded per occupied regular leaf.
    Its domain is a lattice parallelogram of side `⌊u/100⌋` at the predicted
    centre. `fine_fibre` compares the average to its conditional mean and
    `fine_step` compares adjacent leaves using a common square. These use
    a fixed fraction of the leaf area. `Rec.chart_gradient` identifies
    this average in the common chart of Section 5.2, including the
    period shift and the physical spacing.
  * `two_transitions` works on the uniform refinement of the torus.
    The support of a disagreement contains an even subgraph. Removing
    the two period obstructions would make its indicator the difference
    of a potential constant along the tree. This argument bounds the
    number of identifications without assuming that the motions commute.
  * The integer budget of a signature is the minimum over all its
    realizations and conditional laws. `attained` supplies witnesses for
    counting, while `bill_candidate` allows every further conditioning.
* **Proposition 4.3.** `proposition43` proves the free energy, spacing
  and conditional comparison at every stage with valid input.
  The branch estimate `Stability` quantifies over arbitrary admissible
  zero-bit corrections and cutoffs. The conditional comparison and ideal
  integral bound are specialized to the records, spacings and cutoffs
  of the construction. These are the instances used in Sections 5–7.
  `Vib.Pinned.comparison` includes the case of zero free particles and
  arbitrary further conditioning. `Vib.Pinned.physical_pressure` bounds the entropy expression
  in the proposition by the static terms and the centred log partition
  function of the physical graph, at every positive mass and every
  quadratic wall regularization. The bound includes the mass times the
  input second moment. `FinVol.Radial.cut_le_wall` bounds each retained
  wall, with any subset omitted. `Vib.Pinned.wall_order` matches the
  indexed tests on the fibre with those of the graph, preserving
  repetitions and the cardinality of the deletion set.
  `Vib.Pinned.paired_pressure` includes the intrinsic comparison with
  the complete crystal. The argument for the difference of the physical
  and intrinsic centred log partition functions is described under
  Appendix C below.
  The finite-dimensional variance and coupling tools are `brascampLieb`
  and `commonNoise`.
  For the complete reference lattice, `Vib.Mod.complete_forms` proves
  uniform ellipticity for the full smooth energy, including the correction.
  `Vib.Mod.correction_remainders` bounds the change in log partition
  function at fixed spacing, uniformly in the wall regularization.
  `Vib.Mod.model_value` bounds the absolute pressure by comparison
  with a Gaussian forest and a product of unit discs.
  `Vib.Mod.parameters_uniform` and `Vib.responses_uniform` establish
  the finite-volume spacing, correction and wall estimates. The proof
  of the spacing estimates interpolates between two fixed spacings using
  the homogeneity of the two inverse powers. It cancels the linear
  correction after summing over the whole torus. `Vib.traces_uniform`
  and `Vib.control_uniform` compare different periods. `Vib.stable_uniform`
  gives the differentiability and stability of the limiting branch for
  all reference inputs. `Vib.free_uniform` gives the free energy, the
  ideal partition bound and the spacing at each scale with valid input.
* **Proposition 5.1.** [Order/Total.lean](Order/Total.lean) proves
  `proposition51` and `total : Total D`. There is one choice of
  constants for the defective mass bound at every stage satisfying
  the induction input. `Rec.early_rare J` is a separate proof for a
  prescribed finite initial segment.
  `Faces.covered_le` bounds the covered area by counting at most six
  ordered representations at each interior point. `Rec.record_price`
  combines the static, vibrational and hierarchy estimates at any
  further conditional mean. `Rec.colour_minimum` sums the compatible
  colour weights at fixed positions, keeping the smallest exit cost
  among the compatible assignments.
  `Rec.word_sum` carries out the change of variables and summation in
  Section 5.3. The word fixes the particle number. Permutations cancel
  the factorial, and disjoint translates of the period give the
  labelled free coordinates. `Rec.sorted_pins` bounds the volume of
  the ordered fixed coordinates. `Rec.entropy_cut` normalizes on
  increasing sets with bounded position, log density and smooth energy.
  This also works with no free coordinates. `Rec.test_log` relates
  excess mass in a measurable test set to the exit, area and wall
  costs at a conditional mean.
  `Rec.failed_fit` shows that a violation would give a single clean
  annulus with no vacant disc in the test region and a conditional
  mean of small strain. This annulus is fixed before any further
  measurable tests are chosen. `Faces.void_area` and `Rec.void_gain`
  charge a vacant disc to the uncovered area at the mean. A nearest
  particle supplies the translation of the disc.
  `Rec.drop_walls` records a single flag for a wall failure and omits
  all candidate walls in the failed annulus. Their number grows at
  most cubically in the radius. The cost of a single failure grows
  as the eighth power, so no address of the failed wall is needed.
  `Rec.fit_success` proves the preliminary weight bound on a patch
  passing the fit tests. This includes transfer of the trigger and the
  old stars, the direct edge test, nonoverlap of closed faces, positive
  orientation, polygon membership and the original coloured labels.
  `Rec.successful_exit` adds the exit gains over all successful discs,
  including discs meeting the period boundary. `Rec.fit_uniform`
  checks the centre, polar rotation and all position and average tests
  for the actual fitted motion. `Rec.window_failure` reduces the
  problem to a bound on displacement averages on a common
  annular chart. It tests singletons, the four fitting blocks and the
  actual strip rectangles directly. The price `32 + 8 log(R/h)` covers
  all four signed coordinates and allows a squared logarithm in the
  squared displacement estimate. `Rec.read_average` transfers a failed
  signed test to the conditional mean.
  `Rec.shell_leaf` locates a regular leaf using a particle near radius
  `2R` in spacing units. `Rec.common_chart` continues its orientation
  across overlapping discs. The mean over a centred hexagon is
  invariant under lattice rotations. At the same physical particle
  it predicts the same label on every walk, by `Rec.label_distance`
  and lattice separation. Interior coverage gives agreement in the
  other direction. `Rec.grid_fit` bounds the two axis gradients by
  the strain. `Rec.window_displacement` compares motions along the
  annulus and uses `Rec.square_log` for the last comparison to a small
  window. The angle chosen from the recorded leaf is common to all
  conditional laws. The origin is centred anew for each law.
* **Lemma 6.1.** [Order/Localization.lean](Order/Localization.lean)
  proves `lemma61`, `four_integrals` and `localization : Localization D`.
  `Swap.refill_uniform` builds the product of perturbation discs and
  `Swap.fill_uniform` integrates it. The hypothesis is positivity of an
  old selection, including when its bit probability is zero.
  `Swap.smooth_uniform` controls the smoothed plane increment.
  `Evo.Low.ideal_log` and `Swap.End.periodic_weight` compare the complete
  energy with the physical all-zero-bit density in the fitted period.
  Planar packing gives a fourth-power pair tail and ranked insertion gives
  a fourth-power cutoff error per site. `Swap.End.Context.layout_smooth`
  controls the two smooth increments, `layout_bits` keeps the actual
  retained roots and `layout_prior` handles every earlier exit integral.
  The latter uses cancellation of mixed differences and a common lifted
  integration disc. `Swap.End.mass_uniform` proves the decomposition on
  the four supports, with one function of each end. The common term
  retains the local bit and exit contributions; `Swap.ends_of_mass`
  separates out the specified middle walls.
* **Proposition 7.1.** [Order/Exchanges.lean](Order/Exchanges.lean)
  proves `proposition71`: the uniform bound `Run.Ratio` at every
  stage with `Run.Input`. `ChannelOK` allows all bit assignments through
  the current cutoff and requires the retained labels to refer to
  particles in the exterior. The numerator is the selected integral
  `Zo`. `Swap.Str.ideal_selection` constructs the
  pinned input with one conditioning for all levels. A volume-preserving
  reflection exchanges the pin and the full mean, giving centering.
  `Swap.Str.ideal_sample` realizes that law on the complete seam and
  computes the log weight with its Jacobian. `Swap.Str.wall_exchange`
  proves strict feasibility and the wall cost on both strips. Its column
  weights bound each contrast by the largest error in its support;
  exponential decay at each scale pays for the extra powers of the
  scale. `Swap.Str.smooth_exchange` proves the smooth cost for both
  exchanges. `Swap.Str.active_pairs` extends the variation by zero on
  the reference torus and retains all short directed pairs. For the
  correction, `Swap.Str.plane_quadratic` inserts one label at a time,
  subtracting its velocity from every velocity before estimating the
  three-point tree sum. The endpoint estimate uses the third moment of
  the lattice kernel and the first-radius bound. `Swap.Str.bit_cancel`
  and `Swap.Str.rate_cancel` cancel the remaining bit and earlier rate
  terms on paired samples; the latter checks the trigger at each
  integration centre.

  `Swap.Str.first_refill`, `Swap.Str.Stitch.old_periodic` and
  `Swap.Str.last_complete` verify the physical supports in Section 6.4.
  The first periodic output retains the original core and the original
  field throughout the region needed for the next exchange. The new
  outside field provides the periodic boundary data for that exchange.
  `Swap.Str.seam_integration` integrates the supplied labels in scaled
  coordinates and the remaining coloured particles with the factorial
  weights of the gas. `source_count` uses one admissible lift,
  `refill_count` uses uniqueness, and `periodic_count` sums all distinct
  pinned lifts. These three results are in the `Swap.Str` namespace.

  `Swap.Str.one_trial` transports the full laws. All four strip charts
  have the same Jacobian, which cancels from the energy difference and
  from the change in entropy minus mean energy. `Swap.Str.physical_trials`
  uses the full intermediate law twice, with two different strip
  projections. The final complete law has exactly the initial source
  marginal on the smaller annulus. `exchanges : Exchanges D` combines
  the resulting estimates with the periodic comparison.
* **Lemma 7.2.** `midpointTransport` gives the finite-dimensional
  entropy inequality for both signs of a strict contraction and a
  single optimal coupling for interpolation. `Swap.transport_kl` gives
  the factor `4/c` and derives the moment and integrability bounds from
  finite relative entropy. `Swap.exchange_entropy` treats the full
  exchange with auxiliary coordinates, including counts.
  `Swap.Str.strip_table` supplies the two strip metrics and contractions.
  `Swap.Str.TrialSplit.experiment_joint` applies these coordinates to
  the actual input and output fields of each exchange.
* **Section 8.1.** [Order/Dynamics.lean](Order/Dynamics.lean) proves
  `weak_equations` and `dynamics : Dynamics D`. `Swap.protected_uniform`
  uses the closest vertex in the old chart to identify every exterior
  particle close enough to see a change with a retained label.
  `Evo.Dyn.jump_identity` keeps the common exterior probability as a
  factor, including when it vanishes. `Evo.Dyn.integrate_split` counts
  the choices of a subset with its colours. `Evo.Dyn.push` applies the
  resulting identity to every bounded measurable test on the sector.
  Differentiation and the Poisson series give the terminal distribution
  and the expected number of edits of the same process.
* **Lemma 8.1.** [Order/Incoming.lean](Order/Incoming.lean) proves
  `lemma81` and `incoming : Incoming D`. The derivative words can repeat
  a coordinate. In `Swap.Jet`, `wall_jets` treats each flat endpoint,
  `both_jets` expands a failed product by its first failed factor, and
  `gate_orbit` keeps all six rotations and the multiplicities of the
  contrast tests. `stable_completion` transports the discrete conditions
  of both charts under small motions. `prelim_jets` counts the positive
  candidates by a site and a spoke. `exit_jets` restricts the differences
  of exit integrals to the affected centres before differentiating.
  `localH_jets` differentiates the translated convolution kernel, using
  only the available regularity of the plane correction. `cross_decay`
  and `flat_extension` justify extending by zero when a fixed integration
  particle reaches the separation threshold. `normalizer_jets` uses
  a fixed integration domain and proves the differentiation formula
  through order seven. `raw_uniform` combines the bounds before division.
* **Lemma 8.2.** [Order/SectorEvolution.lean](Order/SectorEvolution.lean)
  proves `Evo.sector_evolution`: on each finite period the selected flow
  solves (8.2) on the full time interval, and the time derivative commutes
  with every mixed operation of length at most seven. `Evo.gas_energy`
  includes the periodic self-images. `Evo.sector_space` and
  `Evo.sector_partials` identify a Banach space of bounded functions with
  bounded continuous derivatives on the open coloured sectors. The smooth
  coefficients are differentiated one additional time to obtain continuity
  at order seven; the extra derivative falls on the smoothing kernel for
  the local energy. `Evo.Action.clipped_product` handles the zero extension
  against a function defined on separated configurations. Exponentiating
  the increment gives a positive linear equation with bounded operators.
  `Evo.physical_operator` constructs these operators, and `Evo.strong_flow`
  identifies the solution with the selected flow by uniqueness. The bounds
  used for this construction may depend on the period.

  [Order/FlowNorm.lean](Order/FlowNorm.lean) proves `Evo.flow_norms`,
  the uniform first through seventh order bounds in (8.4), with the
  increment through order six. `Flow.flow_integral` uses a common
  index set on every deletion face. `Flow.flow_far` removes distant
  marks from the coefficients, and `Flow.flow_factor` matches each
  remaining derivative to the corresponding vertex weight. For a
  deletion, `mixed_exp` applies the mean value theorem to an interpolation
  after the outer operations have been applied. This retains the sign of
  the highest order term. `flow_tree` joins the resulting trees and
  integrates out the centre. `gas_insertion` permits one extra operation
  on the pair potential. `physical_sources` and `flow_bootstrap` use
  comparison on the full set of labelled configurations, including
  repeated derivatives at one particle.

  For the last line of (8.4), `Evo.Volume.matching_rates` identifies
  the two physical coefficients, including the refill normalizer,
  bit probabilities and differences of earlier exit rates. A reflection
  exchanges the two lattice axes and reverses the order of the spokes.
  `Aligned.germ` proves equality in moving coordinates on an open
  neighbourhood. `Samples.project_preserving` folds the same marked
  sample onto both tori. `volume_energy` compares the exponents by
  inserting the changed points one at a time. After a second deletion
  only the pair connecting the two labels contributes to the image
  error. `branch_product` keeps the sign of the jump term by interpolating
  both deletion differences with the same parameter. `common_centres`
  sums the contributions on the common interior; `volume_sources` also
  bounds the exterior and the convolution with the boundary weight.
  `compare_volumes` compares insertions under arbitrary plane isometries
  and coordinate derivatives in a common frame. It allows nested radii,
  so the second boundary weight vanishes on exhaustion.

  [Order/Propagation.lean](Order/Propagation.lean) proves `lemma82` and
  `propagation : Propagation D`. `Evo.finite_flow` supplies all estimates
  for the same solution. `Evo.propagated` includes the value bound and
  the actual forward equation, and passes to the invariant plane limit
  with six continuous derivatives. `Concrete.closed` proves the next
  induction input. The bounds use the stage budgets for the input norms;
  the smallness condition follows from the parameter choices in Table 1.
* **Section 9.** [Order/FiniteOrder.lean](Order/FiniteOrder.lean) proves
  `finite_order : FiniteOrder`. `initial_input` starts with the correction
  from thinning, `all_inputs` iterates the propagation estimate, and
  `all_stages` combines the defective mass bound, partition lower bound
  and jump estimates for the coupled process. `stage_sequence` applies
  `squareTransfer` to the original gas on a single sequence of growing
  periods. The sequence and the error tending to zero are independent
  of the side length of the observation square. `calibration` and
  `table_iff` fix the constants before the choice of `β` and `μ`.
  `periodicLimit` gives one subsequence for every fixed integer square
  and the squared-error observable. The limit satisfies the DLR equations.
  `starEstimate` supplies the density and squared-error bounds.
  `main_of_finite` combines these statements. In `tailStep`, `select_ball`
  chooses a positive-probability tail event on which the complex mean
  lies in a ball of radius `K/β`. This avoids choosing a branch of the
  argument. The proof recomputes both limits in the conditioned state.
* **Appendices A–C.** Lemma A.1: `Vib.Crystal.phonon` and
  `Vib.phonon_uniform` address the undeformed complete lattice.
  `Vib.Mod.directed_pairs` includes arbitrary deletions of long directed
  pairs at each root on a complete periodic lattice.
  For (A.1), `Vib.Mod.phi_line` proves the value and the first two
  directional estimates. `Vib.Mod.site_derivatives` differentiates the
  sum in the spacing twice. `Vib.Mod.shield_line` bounds the first two
  displacement derivatives of the product cutoff using a polynomial in
  the logarithm of the number of factors. `Vib.Mod.correction_hessian`
  and `Vib.Mod.small_lists` prove the displacement Hessian bound needed
  for ellipticity with any dyadic weight `ρ^k` for `ρ ≥ 4/63`. We use
  `3/32` for the path estimate.
  On the defect graph, `Vib.Pinned.mean_forms` proves both Hessian
  inequalities at every conditional mean for the complete short lists,
  any selection of longer pairs in interior charts, and the deep
  correction lists. The bounds hold for all displacements in both
  physical and intrinsic coordinates. Complete stars at fixed sites are
  included in the graph, with zero displacement there. We average over
  the six choices of first spoke. Translation of a pair within its buffer
  is a permutation of directed spokes. `Consistent.polar_bounds` cancels
  the signed areas of triangles using these permutations, which avoids
  localization of a Fourier symbol. `Net.window_energy` uses a cubic
  bound for the sum of the largest squared differences on each list;
  this suffices for summation with the weight `(3/32)^k`.
  `Vib.Pinned.mean_graph` includes the remaining directed physical
  pairs in shells near pins, also allowing individual deletions.
  `Net.point_near_pin` uses a path of decreasing periodic distance
  stopped at the first pin. `partner_count` uses the larger separation
  inside the buffer and the global separation outside. Together they
  give a summable inverse-square bound per dyadic shell.
  `Vib.Pinned.convex_extension` constructs the two smooth energies and
  identifies the physical Taylor remainder on the whole fibre, up to
  a linear term and an error bounded by `C/6` times the number of pins.
  `Net.partition_pairs` accounts for all six orientations at each root,
   assigning the missing fraction to physical shells. For corrections,
   the shallow roots are omitted using the uniform estimate in value
   on their contribution at both configurations (`true_correction`).
   For the logarithmic bounds, `Vib.Wedge.logarithmic` distributes a
   unit flow uniformly along the successive rows of a triangular grid.
   Two grids with a common last row compare their tips. On the lattice,
   `Wedge.patch_log` and `Net.lists_log` give the single-list and summed
   estimates. In the physical plane, `Net.physical_lists_log` samples
   nearest labels and charges the short steps to complete stars. This
   works across holes: two sampled pins cost zero. Applying the same
   argument to lengths gives `Net.log_point` in both coordinate systems
   and the corresponding sum near pins, `Net.shallow_log`.
   `Mod.pair_jet` bounds the first and second joint derivatives of one
   extended pair, with inverse eighth-power decay, and `Mod.pair_expansion`
   permits an arbitrary change of offset between separated endpoints.
   For the correction, `Mod.difference_affine` separates the linear
   subtraction in the displacement. `Mod.guarded_line` handles joint
   variations of all reference offsets and displacements, even when
   the displaced list has a collision. `Mod.difference_transfer` and
   `Mod.difference_taylor` give the corresponding force and value
   estimates. This argument uses two derivatives. The separate third-
   and fourth-order estimates in the paper have not been formalized.
  Lemma B.1: `Vib.localCoupling` gives the finite-dimensional comparison
  for the specified common box. `Vib.Cpl.Local` contains the gradient
  and centred bounds and the large-mass estimate. The separate bound
  on the uncentred field at small mass is bypassed. The proof instead
  controls the constant mode in the integrated trace, as described below.
  `Vib.Block.resolution` constructs the
  orthogonal block averages for a square common to two tori, using four
  binary levels at once. `Vib.Block.trace_low` proves the single-torus
  logarithmic point variance bound, including the removal of wall
  regularization. For larger masses `Vib.Block.comparison_charts`
  constructs every layer on the two tori. It uses a rectangular cutoff
  and assigns the localization error of each short correction list to
  a coordinate of largest discrepancy. The incidence bound and total
  number of assignments give a uniform 26th moment for these coefficients.
  For long lists, translation invariance interchanges the root and the
  observation site in the sum of second moments (`Vib.Mod.transpose_force`).
  `Vib.Block.unregularize` passes the trace comparison to the original
   walls. For the defect graph, `Vib.Pinned.Net.lattice_path` constructs
   a centred law at every positive mass, including any subset of the
   intrinsic walls. `Net.chart_of_depth` proves that the wall support lies
   in a flat chart without repeated vertices. `Net.contrast_dual` bounds
   the squared wall coordinate by `64/(b² β s)` times the gradient form.
   `Net.wall_strength` gives exponential decay in `β s` for every positive
   integer moment of the regularized wall strength. `Net.strong_wall`
   includes the mass dependence. `Net.row_budget` and `Net.long_wall_budget`
   control the incidences and the force of any subset of long walls.
   `Net.list_moment` and `Net.mass_moment` bound the even moments of
   the largest list displacement by taking the maximum of finitely many
   linear observables under a centred tilt.
   `Net.low_cost` compares the log partition functions at any two masses
   with the upper mass fixed at the inverse period scale. `Net.integrate_graph`
   integrates a one-sided trace estimate against a complete torus.
   `Net.cover_trace` and `Net.rates_budget` reduce that estimate to
   averages on whole squares. Each square of side `16r` uses equal
   fractions of its 256 translated children. The unused fractions occur
   at at most two scales per root, with a total cost bounded by the
   depth sum. `Net.bounded_gap` proves the comparison for bounded
   squares at all masses. At high mass `Mod.Valid.mass_trace` uses a
   product of Gaussians restricted to unit discs, where every wall
   vanishes. `Net.parallel_lines` samples parallel line segments and
   `Net.mean_dual` bounds the square average by a constant times the
   reciprocal of mass times side length. This weaker bound suffices
   for the one-sided pressure estimate: `Net.square_trace` discards
   the nonnegative constant mode of the reference torus at small mass.
   It uses the common-box comparison for the other modes.
   `Block.chosen_layer` handles the centring tilt and subtraction of
   the cutoff-weighted mean. `Net.graph_long_pairs` and
   `Net.graph_long_lists` bound the remaining forces in the graph
   coordinates. For the correction lists, `Net.force_patch` sums over
   all roots whose lists meet the observed square before estimating
   the squared norm. This uses no translation invariance of the law.
    `Net.graph_work` identifies the tested drift on a common square.
    Changing the initial spoke rotates both the lattice and the field.
    `Net.grouped_tests` preserves the full list of wall lengths, including
    repetitions. `Net.match_graph` and `Net.graph_comparison` construct
    the comparisons at every positive mass. `Net.graph_volume` integrates
    the trace bound, and `Vib.Pinned.graph_pressure` gives the upper bound
    for the centred intrinsic log partition function with all deep walls.
    Its error is `C/8` times the depth sum plus `logErr` and an arbitrary
    positive tolerance for sufficiently large regularization indices.
   Appendix C, including Lemma C.1: `Vib.static_stress` compares the actual correction at
  the conditional mean to its bulk site value and the area derivative,
  with error bounded by a constant times the deviation and the number of
  fixed sites. `Vib.DiscFrame.actual_offset` follows directed spokes in
  either orientation. For the static Taylor error `Vib.offset_estimate`
  uses nested applications of geometric rigidity. The resulting cubic
  loss is summable. `Vib.node_count` controls multiplicities by the same
   permutations of directed spokes, even across the period seam.
   `Vib.Pinned.frame_range` controls both the sum of squared spoke errors
   and the squared changes of frame weighted by the square of the depth.
   It averages transported first columns with a triangular weight in
   hexagonal distance and normalizes the result, retaining the original
   column at radius one. `Net.dynamic_offset` bounds the sum of squared
   offset errors and depth-weighted relative rotations for deep lists.
   `Net.angle_moment` controls the effect of a change of frame on a
   centred random field. `Net.local_sync` constructs a coupling with a
   complete torus and controls its gradient discrepancy on a common square.
   `MassPath.tangent_pressure` proves the pressure inequality by coupling
   the two centred laws. `Net.wall_variance` uses the intrinsic Hessian
   to control the variance of linear combinations of wall forces.
   `Net.wall_forces` takes the trace in the physical metric, including
   any deleted tests. `Net.wall_motion` restores the missing linear terms.
   `Net.motion_pressure` combines these bounds. For the correction lists,
   `Net.correction_motion` proves the force bound and the expansion of
   the expectation into the two linear terms. The affine subtraction
   contributes zero to both the centred force and the expectation.
   `Pinned.signed_family` uses a finite average of signed directions.
   `Pinned.sign_max` uses fourth moments to pay the square root of the
   number of entries in a list; the resulting cubic factor is summable.
   `Net.routed_work` and `Net.routed_family` give the expansion and
   the variance estimate for all common directed pairs. `Net.extra_motion`
   treats the remaining physical shells by charging their endpoints to
   nearby pins. `Net.smooth_motion` puts all three forces in the same
   metric. `Net.linear_pressure` and `Vib.Pinned.linear_fibre` establish
   the comparison up to the full first-order term. They include the
   missing-wall cost and allow every further conditioning in a record.
   `Net.graph_covariance` uses square averages at successive powers of
   sixteen and a finite average over signs in place of the Neumann
   eigenfunctions. `Net.cost_cover` sums over all translated squares.
   `Net.rotation_layer` uses the covariance bound on large squares and
   individual moment estimates on smaller squares. `Net.pair_rotation`,
   `Net.list_rotation` and `Net.wall_rotation` give the three resulting
   expectation bounds. `Net.balanced_frame` rotates the output frames
   by one common angle so that the mean transverse component vanishes.
   `Vib.Pinned.offset_fibre` leaves the three offset derivatives under
   the intrinsic law, with error coefficient `7*C/8` on the deviation,
   depth sum and deleted test count.
   `Net.compare_layer` and `Net.bulk_transfer` use a separate coupling
   on each translated square to compare the offset derivatives with
   their complete-lattice means. The proof reads each step in the frame
   at its tail. Summing the absolute changes of frame is affordable by
   the depth-weighted estimate. In `Net.bulk_offset` each fixed step
   along a path permutes the directed spokes. This gives the radial
   factor separately for each offset, without averaging over paths or
   using reflection cancellation. `Net.wall_projection` differentiates
   the equality of the full test lists under a change of first spoke.
   `Net.wall_bulk` uses that every contrast vanishes on a dilation.
   `Net.guard_bulk` and `Net.pair_bulk` retain the spacing derivative.
   `Net.common_derivative` identifies it by translation invariance, and
   `Net.dynamic_stress` gives the area term at positive mass.
   `Vib.Mod.reference_slope` passes first to the regularization limit,
   then to the limit of large reference tori. The mass coefficient is
   `1/(2*L^2)` in the exponent. The remaining eighth of the error
   allowance covers this comparison in `Vib.Pinned.comparison`.

## Scope and conventions

`Uniform D` in [Orient/Blocks.lean](Orient/Blocks.lean) quantifies over
a tail of the parameter choices and all admissible initial corrections.
The concrete design `D` specifies functions and a parameter range. The
induction in `all_inputs` proves the input at every stage; `finite_order`
then obtains the initial correction from `thinning`. Neither main theorem
takes a construction, estimate or existence statement as an argument.

The differences described above concern intermediate proofs or the scope
of auxiliary statements. The hypotheses and conclusions of Theorem 1.1
are unchanged. In particular the chart origin is propagated along the
tree as in Section 4.2. Choosing independent origins would leave
translations unaccounted for in the word length. A failed strict star
test at the original configuration is charged at the conditional mean
either to a failed star or to its squared error. In the quadratic
comparison, pinned endpoints have zero displacement; paths between them
can still pass through free sites. The proof retains the complete short
lists when estimating those paths.
