module

public import Excitation.Effectivity
public import Excitation.Unrestricted
public import Excitation.HalfLine
public import Analysis46.Saturation
public import Analysis46.ListConvergence
public import Analysis46.Reindex

public theorem Excitation.theorem_1_1 : Excitation.MainResult :=
  ⟨Excitation.gamma, Excitation.lossLimit, Excitation.critical_gamma,
    Excitation.loss_gt_one, Excitation.loss_limit, Excitation.effective_certificate⟩

public theorem Excitation.theorem_1_1_literal : Excitation.LiteralResult :=
  Excitation.theorem_1_1.literal

public theorem Excitation.theorem_1_1_matrix : Excitation.MatrixResult :=
  Excitation.main_iff_matrix.mp Excitation.theorem_1_1

public theorem Excitation.theorem_1_1_half_line : Excitation.HalfLineResult :=
  Excitation.main_iff_half_line.mp Excitation.theorem_1_1

#print axioms Excitation.signal_iff_completed
#print axioms Excitation.pe_nonempty
#print axioms Excitation.rate_nonempty
#print axioms Excitation.transition_comp
#print axioms Excitation.weighted_equivalence
#print axioms Excitation.threshold_iff
#print axioms Excitation.threshold_ceiling
#print axioms Excitation.trajectory_iff_ode
#print axioms Excitation.trajectory_exists
#print axioms Excitation.trajectory_unique
#print axioms Excitation.attainable_iff_operator
#print axioms Excitation.fast_iff_unbounded
#print axioms Excitation.finite_ceiling_iff
#print axioms Excitation.rateSup_eq_top_iff
#print axioms Excitation.rateSup_threshold
#print axioms Excitation.rateSup_at_threshold
#print axioms Excitation.rateSup_finite_iff
#print axioms Excitation.critical_iff_sup
#print axioms Excitation.positive_representation
#print axioms Excitation.Effective.rational
#print axioms Excitation.effective_iff_rational
#print axioms Excitation.main_iff_literal
#print axioms Excitation.critical_gamma
#print axioms Excitation.flowCap_iff
#print axioms Excitation.feasible_iff_priced
#print axioms Excitation.normalized_price
#print axioms Excitation.pairMargin_price
#print axioms Excitation.normalized_rate_test
#print axioms Excitation.chainNorm_iff
#print axioms Excitation.common_price
#print axioms Excitation.common_test
#print axioms Excitation.switched_exists
#print axioms Excitation.switched_unique
#print axioms Excitation.Runs.switched
#print axioms Excitation.unrestricted_iff_common
#print axioms Excitation.unrestricted_test
#print axioms Excitation.unrestricted_price
#print axioms Excitation.Priced.bound
#print axioms Excitation.priced_of_gt
#print axioms Excitation.Ticket.bound
#print axioms Excitation.ticket_of_high
#print axioms Excitation.unitPrice_floor
#print axioms Excitation.unitPrice_cap
#print axioms Excitation.robust_ticket
#print axioms Excitation.Safe.impulse_error
#print axioms Excitation.Profile.count
#print axioms Excitation.Adjustment.charge
#print axioms Excitation.resize_poly
#print axioms Excitation.Shield.realize
#print axioms Excitation.Shrunk.transplant
#print axioms Excitation.price_comparison
#print axioms Excitation.loss_comparison
#print axioms Excitation.loss_limit
#print axioms Excitation.loss_gt_one
#print axioms Excitation.loss_tail
#print axioms Excitation.Block.ticket
#print axioms Excitation.Accepts.not_rejected
#print axioms Excitation.exclusion_eventually
#print axioms Excitation.grid_round
#print axioms Excitation.checkBlock_iff
#print axioms Excitation.checkReject_iff
#print axioms Excitation.prim_verifyCandidate
#print axioms Excitation.validate_sound
#print axioms Excitation.validate_exists
#print axioms Excitation.search_terminates
#print axioms Excitation.computable_searchIndex
#print axioms Excitation.searchIndex_valid
#print axioms Excitation.computable_algorithm
#print axioms Excitation.algorithm_correct
#print axioms Excitation.rationalInterval_correct
#print axioms Excitation.effective_certificate
#print axioms Excitation.controllable_iff_kalman
#print axioms Excitation.rowOf_entriesOf
#print axioms Excitation.entriesOf_rowOf
#print axioms Excitation.rowOf_apply
#print axioms Excitation.matrix_closed_loop
#print axioms Excitation.matrix_trajectory_iff
#print axioms Excitation.matrix_endpoint
#print axioms Excitation.matrix_transition_norm
#print axioms Excitation.matrix_transition_spec
#print axioms Excitation.attainable_iff_matrix
#print axioms Excitation.rateSup_matrix
#print axioms Excitation.critical_iff_matrix
#print axioms Excitation.main_iff_matrix
#print axioms Excitation.extend_agrees
#print axioms Excitation.restrict_agrees
#print axioms Excitation.Agrees.measurable
#print axioms Excitation.Agrees.window_integral
#print axioms Excitation.Agrees.pe
#print axioms Excitation.Agrees.transition_eq
#print axioms Excitation.half_line_ae_iff
#print axioms Excitation.half_line_transition_spec
#print axioms Excitation.matrix_iff_half_line
#print axioms Excitation.matrix_sup_half_line
#print axioms Excitation.matrix_critical_half_line
#print axioms Excitation.main_iff_half_line
#print axioms Excitation.theorem_1_1_half_line
#print axioms Excitation.theorem_1_1_matrix
#print axioms Excitation.theorem_1_1_literal
#print axioms Excitation.theorem_1_1


/-- Haibo Lu, Theorem 4.6. The complete variational formula and its price limit. -/
public theorem Pricing.theorem_4_6 : Pricing.Theorem46 :=
  Pricing.variational_formula

/-- Haibo Lu, Theorem 9.3. The minimum, equivalence, realization, and rigidity. -/
public theorem Pricing.theorem_9_3 : Pricing.Theorem93 :=
  Pricing.optimal_profiles

#print axioms Pricing.theorem_4_6
#print axioms Pricing.theorem_9_3
