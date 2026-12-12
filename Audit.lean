import ZTower

-- Basic.lean
#print ZTower.total
#print ZTower.Diff
#print ZTower.layer
#print ZTower.Zum
#print ZTower.Half
#check @ZTower.total_def
#print axioms ZTower.total_def
#check @ZTower.layer_def
#print axioms ZTower.layer_def

-- Blocks.lean
#check @ZTower.layer_split
#print axioms ZTower.layer_split
#check @ZTower.blocks_disjoint
#print axioms ZTower.blocks_disjoint
#check @ZTower.blocks_total
#print axioms ZTower.blocks_total
#check @ZTower.diff_blocks
#print axioms ZTower.diff_blocks
#check @ZTower.diff_step
#print axioms ZTower.diff_step

-- Carries.lean
#print ZTower.scale
#print ZTower.weight
#print ZTower.states
#print ZTower.State
#check @ZTower.scale_pos
#print axioms ZTower.scale_pos
#check @ZTower.scale_weight
#print axioms ZTower.scale_weight
#check @ZTower.weight_pos
#print axioms ZTower.weight_pos
#check @ZTower.state_bound
#print axioms ZTower.state_bound
#check @ZTower.one_state
#print axioms ZTower.one_state
#print ZTower.start
#print ZTower.value
#print ZTower.Edge
#check @ZTower.value_start
#print axioms ZTower.value_start
#check @ZTower.folded_step
#print axioms ZTower.folded_step
#check @ZTower.carry_walk
#print axioms ZTower.carry_walk
#check @ZTower.balance_walk
#print axioms ZTower.balance_walk

-- Center.lean
#print ZTower.Realized
#check @ZTower.central_criterion
#print axioms ZTower.central_criterion
#check @ZTower.interval_criterion
#print axioms ZTower.interval_criterion
#check @ZTower.single_hole
#print axioms ZTower.single_hole

-- Checker.lean
#print ZTower.excesses
#check @ZTower.mem_excesses
#print axioms ZTower.mem_excesses
#print ZTower.back
#print ZTower.accepting
#check @ZTower.accepting_spec
#print axioms ZTower.accepting_spec
#print ZTower.checkPrime
#check @ZTower.checkPrime_correct
#print axioms ZTower.checkPrime_correct
#print ZTower.checkBase
#check @ZTower.checkBase_correct
#print axioms ZTower.checkBase_correct

-- Coreful.lean
#print ZTower.Coreful.core
#print ZTower.Coreful.proper
#print ZTower.Coreful.splitEqual
#print ZTower.Coreful.Z
#print ZTower.Coreful.H
#print ZTower.Coreful.rad
#print ZTower.Coreful.quotient
#check @ZTower.Coreful.full_iff
#print axioms ZTower.Coreful.full_iff
#check @ZTower.Coreful.proper_iff
#print axioms ZTower.Coreful.proper_iff
#check @ZTower.Coreful.odd_exclusion
#print axioms ZTower.Coreful.odd_exclusion
#check @ZTower.Coreful.fresh_prime
#print axioms ZTower.Coreful.fresh_prime
#check @ZTower.Coreful.full_only
#print axioms ZTower.Coreful.full_only
#check @ZTower.Coreful.proper_only
#print axioms ZTower.Coreful.proper_only
#check @ZTower.Coreful.even_examples
#print axioms ZTower.Coreful.even_examples
#check @ZTower.Coreful.even_unbounded
#print axioms ZTower.Coreful.even_unbounded
#check @ZTower.Coreful.refutation
#print axioms ZTower.Coreful.refutation
#check @ZTower.Coreful.quotient_even
#print axioms ZTower.Coreful.quotient_even
#check @ZTower.Coreful.clark_iff
#print axioms ZTower.Coreful.clark_iff

-- Defect.lean
#check @ZTower.defect_raises_bound
#print axioms ZTower.defect_raises_bound
#check @ZTower.practical_defect_bound
#print axioms ZTower.practical_defect_bound
#check @ZTower.tower_defect_bound
#print axioms ZTower.tower_defect_bound
#check @ZTower.window_defect_bound
#print axioms ZTower.window_defect_bound

-- Delays.lean
#check @ZTower.delay_family
#print axioms ZTower.delay_family
#check @ZTower.delay_unbounded
#print axioms ZTower.delay_unbounded

-- FiveSeven.lean
#print ZTower.FiveSeven.TwoHoles
#print ZTower.FiveSeven.base
#check @ZTower.FiveSeven.spectrum
#print axioms ZTower.FiveSeven.spectrum
#check @ZTower.FiveSeven.odd_sum
#print axioms ZTower.FiveSeven.odd_sum
#check @ZTower.FiveSeven.tower
#print axioms ZTower.FiveSeven.tower
#check @ZTower.FiveSeven.raises_iff
#print axioms ZTower.FiveSeven.raises_iff
#check @ZTower.FiveSeven.counter_bound
#print axioms ZTower.FiveSeven.counter_bound
#check @ZTower.FiveSeven.missing_prime
#print axioms ZTower.FiveSeven.missing_prime

-- Prefix.lean
#print ZTower.QuasiPractical
#print ZTower.Raises
#check @ZTower.total_mono_sub
#print axioms ZTower.total_mono_sub
#check @ZTower.total_scale
#print axioms ZTower.total_scale
#check @ZTower.total_proper_add
#print axioms ZTower.total_proper_add
#check @ZTower.raises_mul
#print axioms ZTower.raises_mul
#check @ZTower.counter_bound_of_raises
#print axioms ZTower.counter_bound_of_raises
#check @ZTower.QuasiPractical.raises
#print axioms ZTower.QuasiPractical.raises
#check @ZTower.practical_divisor_bound
#print axioms ZTower.practical_divisor_bound

-- PrimeLimit.lean
#check @ZTower.sigma_square_bound
#print axioms ZTower.sigma_square_bound
#check @ZTower.practical_prime_limit
#print axioms ZTower.practical_prime_limit

-- Primes.lean
#check @ZTower.QuasiPractical.sigma_lower
#print axioms ZTower.QuasiPractical.sigma_lower
#check @ZTower.scaled_divisors_subset
#print axioms ZTower.scaled_divisors_subset
#check @ZTower.outside_mass
#print axioms ZTower.outside_mass
#check @ZTower.practical_prime_bound
#print axioms ZTower.practical_prime_bound
#check @ZTower.practical_prime_count
#print axioms ZTower.practical_prime_count

-- Reduction.lean
#check @ZTower.weight_le
#print axioms ZTower.weight_le
#check @ZTower.large_prime
#print axioms ZTower.large_prime
#check @ZTower.base_test
#print axioms ZTower.base_test
#check @ZTower.window_obstruction
#print axioms ZTower.window_obstruction
#check @ZTower.propagate
#print axioms ZTower.propagate

-- Signs.lean
#check @ZTower.total_split
#print axioms ZTower.total_split
#check @ZTower.diff_neg
#print axioms ZTower.diff_neg
#check @ZTower.diff_bounds
#print axioms ZTower.diff_bounds
#check @ZTower.diff_flip
#print axioms ZTower.diff_flip
#check @ZTower.diff_abs
#print axioms ZTower.diff_abs

-- Spectrum.lean
#print ZTower.Holds
#check @ZTower.odd_tower
#print axioms ZTower.odd_tower
#check @ZTower.short_exponent
#print axioms ZTower.short_exponent
#check @ZTower.first_bound
#print axioms ZTower.first_bound
#check @ZTower.return_walk
#print axioms ZTower.return_walk
#check @ZTower.prepend
#print axioms ZTower.prepend
#check @ZTower.extend_by
#print axioms ZTower.extend_by
#check @ZTower.residue_test
#print axioms ZTower.residue_test
#check @ZTower.periodic_after
#print axioms ZTower.periodic_after
#check @ZTower.agree_after
#print axioms ZTower.agree_after
#check @ZTower.tower_dichotomy
#print axioms ZTower.tower_dichotomy
#check @ZTower.tower_test
#print axioms ZTower.tower_test

-- Transfer.lean
#check @ZTower.diff_transfer
#print axioms ZTower.diff_transfer
#check @ZTower.half_zum
#print axioms ZTower.half_zum

-- Walk.lean
#print ZTower.Walk
#check @ZTower.walk_zero
#print axioms ZTower.walk_zero
#check @ZTower.walk_zero_iff
#print axioms ZTower.walk_zero_iff
#check @ZTower.walk_succ_iff
#print axioms ZTower.walk_succ_iff
#check @ZTower.walk_append
#print axioms ZTower.walk_append
#check @ZTower.walk_short
#print axioms ZTower.walk_short

-- Window.lean
#check @ZTower.repeat_pair
#print axioms ZTower.repeat_pair
#check @ZTower.zum_window
#print axioms ZTower.zum_window
#check @ZTower.half_window
#print axioms ZTower.half_window
#check @ZTower.total_factor
#print axioms ZTower.total_factor
#check @ZTower.tower_parity
#print axioms ZTower.tower_parity
