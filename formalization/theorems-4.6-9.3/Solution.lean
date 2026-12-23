module

public import Analysis46.Saturation
public import Analysis46.ListConvergence
public import Analysis46.Reindex

/-- Haibo Lu, Theorem 4.6. The complete variational formula and its price limit. -/
public theorem Pricing.theorem_4_6 : Pricing.Theorem46 :=
  Pricing.variational_formula

/-- Haibo Lu, Theorem 9.3. The minimum, equivalence, realization, and rigidity. -/
public theorem Pricing.theorem_9_3 : Pricing.Theorem93 :=
  Pricing.optimal_profiles

#print axioms Pricing.theorem_4_6
#print axioms Pricing.theorem_9_3
