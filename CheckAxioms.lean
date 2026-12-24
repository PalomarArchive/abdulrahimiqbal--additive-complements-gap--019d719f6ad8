module

public import AdditiveComplementsGap

/-!
# Axiom Audit for `AdditiveComplementsGap`

Every headline theorem across all 6 modules is audited via `#print axioms`.
CI checks that every printed axiom belongs strictly to the standard Lean 4 core set
`[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
and ZERO custom axioms.
-/

-- Module 1: Basic definitions, shift normalization, and converse sharpness
#print axioms AdditiveComplementsGap.count_mul_eq_sum_rep_add_crossing
#print axioms AdditiveComplementsGap.eventual_unique_rep
#print axioms AdditiveComplementsGap.exists_minExcess_spec
#print axioms AdditiveComplementsGap.upperRatio_le_two
#print axioms AdditiveComplementsGap.shift_isAlmostPerfect
#print axioms AdditiveComplementsGap.shift_upperRatio_eq
#print axioms AdditiveComplementsGap.upperRatio_ebin_eq_three_halves
#print axioms AdditiveComplementsGap.modBinary_properties

-- Module 2: Zhang's gap propagation, counting relations, and coarse localization
#print axioms AdditiveComplementsGap.zhang_gap_propagation
#print axioms AdditiveComplementsGap.zhang_relations
#print axioms AdditiveComplementsGap.sum_maxBelow_bounds
#print axioms AdditiveComplementsGap.coarse_endpoint_bounds

-- Module 3: UFD divisibility and discrete Parseval–AM-GM polynomial rigidity
#print axioms AdditiveComplementsGap.discrete_parseval_shifted
#print axioms AdditiveComplementsGap.pure_polynomial_rigidity

-- Module 4: Quantitative differences, polynomial doubling, and K-fold iteration
#print axioms AdditiveComplementsGap.diff_exceptional_bound
#print axioms AdditiveComplementsGap.F_poly_eq_X_pow_sub
#print axioms AdditiveComplementsGap.step2_gap_and_y_bound
#print axioms AdditiveComplementsGap.step3_polynomial_doubling
#print axioms AdditiveComplementsGap.minExcess_ge_one_of_doubling
#print axioms AdditiveComplementsGap.iterated_polynomial_doubling

-- Module 5: Helly compactness, Fejér uniqueness, binary splitting, and exact endpoints
#print axioms AdditiveComplementsGap.helly_diagonal_extraction
#print axioms AdditiveComplementsGap.fejer_uniqueness
#print axioms AdditiveComplementsGap.binary_splitting_step
#print axioms AdditiveComplementsGap.binary_endpoint_eq_one_third
#print axioms AdditiveComplementsGap.exact_endpoint_asymptotics

-- Module 6: Global structural rigidity, main theorem, spectral gap, and iff characterization
#print axioms AdditiveComplementsGap.rigidity_at_large_level
#print axioms AdditiveComplementsGap.global_structural_rigidity_normalized
#print axioms AdditiveComplementsGap.main_theorem
#print axioms AdditiveComplementsGap.spectral_gap_theorem
#print axioms AdditiveComplementsGap.characterization_iff
