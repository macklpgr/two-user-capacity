import Transfer
import Examples

/-! Logical dependencies of the theorems and the two search procedures. -/

-- Model.lean
#print axioms ZCorner.ball_finite
#print axioms ZCorner.empty_mem
#print axioms ZCorner.Game.m_pos
#print axioms ZCorner.Game.size_pos
#print axioms ZCorner.Game.size_dvd

-- Code.lean
#print axioms ZCorner.cosets
#print axioms ZCorner.Assignment.at_centre
#print axioms ZCorner.Assignment.at_shift
#print axioms ZCorner.Assignment.height_pos
#print axioms ZCorner.Assignment.at_base
#print axioms ZCorner.Assignment.pass_good
#print axioms ZCorner.Assignment.readings
#print axioms ZCorner.Assignment.first_verbatim
#print axioms ZCorner.Assignment.field_cancel
#print axioms ZCorner.Assignment.ternary
#print axioms ZCorner.Assignment.cyclic
#print axioms ZCorner.Assignment.zero_error

-- Rates.lean
#print axioms ZCorner.bits_mul
#print axioms ZCorner.bits_pow
#print axioms ZCorner.bits_prod
#print axioms ZCorner.bits_one
#print axioms ZCorner.bits_two
#print axioms ZCorner.Game.bonus_ratio
#print axioms ZCorner.Game.visible_count
#print axioms ZCorner.Game.visible_bits
#print axioms ZCorner.Assignment.full_bits
#print axioms ZCorner.Assignment.packet_count
#print axioms ZCorner.Assignment.packet_pos
#print axioms ZCorner.Assignment.message_pos
#print axioms ZCorner.Assignment.packet_bits
#print axioms ZCorner.Assignment.message_bits
#print axioms ZCorner.Assignment.product_bits

-- Blocks.lean
#print axioms ZCorner.FullCode.onto
#print axioms ZCorner.FullCode.pad_first
#print axioms ZCorner.FullCode.pad_second
#print axioms ZCorner.FullCode.pad_bits

-- Corner.lean
#print axioms ZCorner.verbatim_rate
#print axioms ZCorner.assignment_rate
#print axioms ZCorner.repeated_rate
#print axioms ZCorner.repeated_limit
#print axioms ZCorner.padding_limit
#print axioms ZCorner.assignment_limit
#print axioms ZCorner.full_corner

-- Region.lean
#print axioms ZCorner.Channel.Pair.first_bound
#print axioms ZCorner.Channel.Pair.second_bound
#print axioms ZCorner.Channel.copied
#print axioms ZCorner.Channel.Pair.achievable
#print axioms ZCorner.achievable_corner

-- Search.lean
#print axioms ZCorner.Channel.search
#print axioms ZCorner.Channel.Pair.tables
#print axioms ZCorner.Channel.search_spec

-- Cut.lean
#print axioms ZCorner.bits_mono
#print axioms ZCorner.rate_bound
#print axioms ZCorner.rate_test
#print axioms ZCorner.Channel.finite_witness
#print axioms ZCorner.Channel.sums_bounded
#print axioms ZCorner.Channel.sums_nonempty
#print axioms ZCorner.Channel.strict_lower_cut
#print axioms ZCorner.capacity_lower_bound

-- Errors.lean
#print axioms ZCorner.Channel.Scheme.success_bound
#print axioms ZCorner.Channel.Scheme.first_estimate
#print axioms ZCorner.Channel.Pair.perfect
#print axioms ZCorner.Channel.Pair.no_error
#print axioms ZCorner.Channel.Achievable.average
#print axioms ZCorner.Channel.maximal_iff

-- Converse.lean
#print axioms ZCorner.Channel.overhead
#print axioms ZCorner.Channel.small
#print axioms ZCorner.Channel.Average.first
#print axioms ZCorner.Channel.BlockBound.normalized
#print axioms ZCorner.Channel.bits_nonneg
#print axioms ZCorner.Channel.Average.sum_bound
#print axioms ZCorner.Channel.maximal_eq
#print axioms ZCorner.Channel.exact_sums
#print axioms ZCorner.Channel.Average.support
#print axioms ZCorner.Channel.Average.unique

-- Cyclic.lean
#print axioms ZCorner.Game.rest_pos
#print axioms ZCorner.Game.factor
#print axioms ZCorner.Game.same_interference
#print axioms ZCorner.Game.cyclic_count

-- Fibre.lean
#print axioms ZCorner.Game.subtract
#print axioms ZCorner.Game.bad_iff
#print axioms ZCorner.Game.recover_bit
#print axioms ZCorner.Game.recover
#print axioms ZCorner.Game.compatible_count
#print axioms ZCorner.Game.record_count
#print axioms ZCorner.Game.record_pos
#print axioms ZCorner.Game.record_bits
#print axioms ZCorner.Game.fibre_bits

-- Approximation.lean
#print axioms ZCorner.Channel.candidate_zero
#print axioms ZCorner.Channel.lower
#print axioms ZCorner.Channel.lower_mem
#print axioms ZCorner.Channel.candidate_iff
#print axioms ZCorner.Channel.lower_monotone
#print axioms ZCorner.Channel.capacity_nonneg
#print axioms ZCorner.Channel.lower_le
#print axioms ZCorner.Channel.lower_limit

-- Transfer.lean
#print axioms ZCorner.support_of_block_bound
#print axioms ZCorner.sums_of_block_bound
#print axioms ZCorner.limit_of_block_bound
