import YangMillsAdjointCavity
import YangMillsAdjointResponse
import YangMillsAdjointSlot
import YangMillsAdjointStep
import YangMillsBoxPrimitive
import YangMillsCompactFilling
import YangMillsCubicalPrimitive
import YangMillsLiftOS
import YangMillsLiftSwitch
import YangMillsLiftTail

open YangMillsCubicalPrimitive

example (L : List ℕ) (z : Chain (ZMod 2)) (loc : supported L z)
    (deg : homogeneous 2 z) (closed : ∀ f, z (d f) = 0) :
    ∃ b : Chain (ZMod 2), supported L b ∧ homogeneous 3 b ∧ ∀ f, b (d f) = z f :=
  compact_filling L 1 z loc deg closed

example (x : ℝ) : YangMillsAdjointResponse.factor x = (4 + 2 * Real.cos x)/6 := rfl
#check @YangMillsCenterSheet.action_flip

#print axioms YangMillsAdjointCavity.character_sum_nonneg
#print axioms YangMillsAdjointCavity.tilted_moment
#print axioms YangMillsAdjointCavity.plus_partition
#print axioms YangMillsAdjointCavity.all_plus
#print axioms YangMillsAdjointCavity.boltzmann_character
#print axioms YangMillsAdjointCavity.tilted_axes
#print axioms YangMillsAdjointResponse.average_derivative
#print axioms YangMillsAdjointResponse.transverse_wave
#print axioms YangMillsAdjointResponse.deficit
#print axioms YangMillsAdjointResponse.long_wave
#print axioms YangMillsAdjointSlot.mixed_readings
#print axioms YangMillsAdjointSlot.same_selected_value
#print axioms YangMillsAdjointStep.staples_close
#print axioms YangMillsAdjointStep.six_staple_length
#print axioms YangMillsAdjointStep.mixture_error
#print axioms YangMillsCubicalPrimitive.h_local
#print axioms YangMillsCubicalPrimitive.box_primitive
#print axioms YangMillsCubicalPrimitive.h_add
#print axioms YangMillsCubicalPrimitive.h_dim
#print axioms YangMillsCubicalPrimitive.positive_of_dim
#print axioms YangMillsCubicalPrimitive.compact_filling
#print axioms YangMillsCubicalPrimitive.d_add
#print axioms YangMillsCubicalPrimitive.d_zero
#print axioms YangMillsCubicalPrimitive.contraction
#print axioms YangMillsCubicalPrimitive.corner_positive
#print axioms YangMillsCubicalPrimitive.h_zero
#print axioms YangMillsCubicalPrimitive.closed_primitive
#print axioms YangMillsLiftOS.os_norm
#print axioms YangMillsLiftOS.projected_error
#print axioms YangMillsLiftOS.limit_state
#print axioms YangMillsLiftSwitch.paired_action
#print axioms YangMillsLiftSwitch.component_flux
#print axioms YangMillsLiftSwitch.free_component
#print axioms YangMillsLiftSwitch.exterior_error
#print axioms YangMillsLiftTail.rarity_budget
#print axioms YangMillsLiftTail.animal_budget
#print axioms YangMillsLiftTail.tail_sum
#print axioms YangMillsLiftTail.fixed_buffer
#print axioms YangMillsCenterSheet.action_flip
