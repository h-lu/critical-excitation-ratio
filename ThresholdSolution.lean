module

public import Excitation.Semantics

public theorem Excitation.theorem_1_1_threshold : Excitation.Threshold := by
  refine ⟨Excitation.gamma, Excitation.gamma_one, fun dim positive => ?_⟩
  obtain ⟨range, nonzero⟩ := Excitation.gamma_spec dim
  exact ⟨range, nonzero, fun _ _ controlled _ hw =>
    ⟨fun _ allowed => Excitation.threshold_iff positive controlled hw allowed,
      Excitation.threshold_ceiling positive controlled hw⟩⟩

#print axioms Excitation.trajectory_iff_ode
#print axioms Excitation.trajectory_exists
#print axioms Excitation.trajectory_unique
#print axioms Excitation.attainable_iff_operator
#print axioms Excitation.fast_iff_unbounded
#print axioms Excitation.finite_ceiling_iff
#print axioms Excitation.gamma_spec
#print axioms Excitation.gamma_one
#print axioms Excitation.rate_of_zero_ratio
#print axioms Excitation.threshold_dim_one
#print axioms Excitation.above_threshold
#print axioms Excitation.optimal_exists
#print axioms Excitation.Optimal.balance
#print axioms Excitation.Control.Cycle.pe
#print axioms Excitation.Balanced.close
#print axioms Excitation.Runs.realize
#print axioms Excitation.Decay.tests
#print axioms Excitation.test_weighted
#print axioms Excitation.choose_scale
#print axioms Excitation.uniform_connections
#print axioms Excitation.weighted_equivalence
#print axioms Excitation.threshold_ceiling
#print axioms Excitation.signal_iff_completed
#print axioms Excitation.pe_nonempty
#print axioms Excitation.rate_nonempty
#print axioms Excitation.rateSup_eq_top_iff
#print axioms Excitation.rateSup_threshold
#print axioms Excitation.rateSup_at_threshold
#print axioms Excitation.theorem_1_1_threshold
