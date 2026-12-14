import Navier.PoloidalCompleteWorkSource.Funs
import Navier.CompleteWorkSource.Funs
import Navier.FreeSurface.ResidualArithmetic

/-! Every emitted arithmetic function body remains byte-for-byte in Funs.
These full-function equalities are kernel-checked definitional reductions,
including the loop wrappers and bodies; no function is replaced by an alias. -/
namespace Navier.PoloidalCompleteWork.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem limbs_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.LIMBS =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.LIMBS := by
  with_unfolding_all rfl

theorem register_from_limbs_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.from_limbs =
      @NavierArithmeticSource.reference.Register.from_limbs := by
  with_unfolding_all rfl

theorem natural_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.natural =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.natural := by
  with_unfolding_all rfl

theorem register_limbs_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.impl.limbs =
      @NavierArithmeticSource.reference.Register.impl.limbs := by
  with_unfolding_all rfl

theorem compare_loop_body_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.compare_loop.body =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.compare_loop.body := by
  with_unfolding_all rfl

theorem compare_loop_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.compare_loop =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.compare_loop := by
  with_unfolding_all rfl

theorem compare_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.compare =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.compare := by
  with_unfolding_all rfl

theorem register_overflowing_add_loop_body_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.overflowing_add_loop.body =
      @NavierArithmeticSource.reference.Register.overflowing_add_loop.body := by
  with_unfolding_all rfl

theorem register_overflowing_add_loop_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.overflowing_add_loop =
      @NavierArithmeticSource.reference.Register.overflowing_add_loop := by
  with_unfolding_all rfl

theorem register_overflowing_add_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.overflowing_add =
      @NavierArithmeticSource.reference.Register.overflowing_add := by
  with_unfolding_all rfl

theorem register_clone_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.Insts.CoreCloneClone.clone =
      @NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone := by
  with_unfolding_all rfl

theorem add_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.add =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.add := by
  with_unfolding_all rfl

theorem subtract_loop_body_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.subtract_loop.body =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.subtract_loop.body := by
  with_unfolding_all rfl

theorem subtract_loop_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.subtract_loop =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.subtract_loop := by
  with_unfolding_all rfl

theorem subtract_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.subtract =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.subtract := by
  with_unfolding_all rfl

theorem register_mul_word_loop_body_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.mul_word_loop.body =
      @NavierArithmeticSource.reference.Register.mul_word_loop.body := by
  with_unfolding_all rfl

theorem register_mul_word_loop_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.mul_word_loop =
      @NavierArithmeticSource.reference.Register.mul_word_loop := by
  with_unfolding_all rfl

theorem register_mul_word_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.mul_word =
      @NavierArithmeticSource.reference.Register.mul_word := by
  with_unfolding_all rfl

theorem mul_word_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.mul_word =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.mul_word := by
  with_unfolding_all rfl

theorem register_is_zero_loop_body_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.is_zero_loop.body =
      @NavierArithmeticSource.reference.Register.is_zero_loop.body := by
  with_unfolding_all rfl

theorem register_is_zero_loop_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.is_zero_loop =
      @NavierArithmeticSource.reference.Register.is_zero_loop := by
  with_unfolding_all rfl

theorem register_is_zero_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.is_zero =
      @NavierArithmeticSource.reference.Register.is_zero := by
  with_unfolding_all rfl

theorem register_zero_eq :
    @NavierPoloidalCompleteWorkSource.reference.Register.ZERO =
      @NavierArithmeticSource.reference.Register.ZERO := by
  with_unfolding_all rfl

theorem multiply_loop0_loop0_body_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop0_loop0.body =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0_loop0.body := by
  with_unfolding_all rfl

theorem multiply_loop0_loop0_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop0_loop0 =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0_loop0 := by
  with_unfolding_all rfl

theorem multiply_loop0_body_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop0.body =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0.body := by
  with_unfolding_all rfl

theorem multiply_loop0_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop0 =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0 := by
  with_unfolding_all rfl

theorem multiply_loop1_body_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop1.body =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop1.body := by
  with_unfolding_all rfl

theorem multiply_loop1_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply_loop1 =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop1 := by
  with_unfolding_all rfl

theorem multiply_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.multiply =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply := by
  with_unfolding_all rfl

theorem signed_clone_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.Insts.CoreCloneClone.clone =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.Insts.CoreCloneClone.clone := by
  with_unfolding_all rfl

theorem signed_zero_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.ZERO =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.ZERO := by
  with_unfolding_all rfl

theorem signed_positive_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.positive =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.positive := by
  with_unfolding_all rfl

theorem signed_magnitude_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.impl.magnitude =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.impl.magnitude := by
  with_unfolding_all rfl

theorem signed_is_negative_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.is_negative =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.is_negative := by
  with_unfolding_all rfl

theorem signed_negate_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.negate =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.negate := by
  with_unfolding_all rfl

theorem signed_add_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.add =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.add := by
  with_unfolding_all rfl

theorem signed_scale_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.scale =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale := by
  with_unfolding_all rfl

theorem signed_scale_word_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.scale_word =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word := by
  with_unfolding_all rfl

theorem signed_multiply_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.multiply =
      @NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.multiply := by
  with_unfolding_all rfl

theorem nonzero_register_new_eq :
    @NavierPoloidalCompleteWorkSource.reference.NonZeroRegister.new =
      @NavierArithmeticSource.reference.NonZeroRegister.new := by
  with_unfolding_all rfl

theorem signed_from_parts_eq :
    @NavierPoloidalCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.from_parts =
      @NavierCompleteWorkSource.free_surface.complete_work.arithmetic.Signed.from_parts := by
  with_unfolding_all rfl

end Navier.PoloidalCompleteWork.Arithmetic

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.limbs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.limbs_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_from_limbs_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_from_limbs_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.natural_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.natural_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_limbs_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_limbs_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.compare_loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.compare_loop_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.compare_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.compare_loop_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.compare_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_loop_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_loop_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_overflowing_add_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_clone_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_clone_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.add_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.subtract_loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.subtract_loop_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.subtract_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.subtract_loop_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.subtract_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.subtract_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_loop_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_loop_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_mul_word_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.mul_word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.mul_word_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_loop_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_loop_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_is_zero_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.register_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.register_zero_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_loop0_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_loop0_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_loop0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_loop0_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop0_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop1_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop1_body_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_loop1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_loop1_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.multiply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.multiply_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_clone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_clone_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_zero_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_positive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_positive_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_magnitude_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_magnitude_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_is_negative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_is_negative_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_negate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_negate_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_add_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_scale_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_scale_word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_scale_word_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.signed_multiply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.signed_multiply_eq

/-- info: 'Navier.PoloidalCompleteWork.Arithmetic.nonzero_register_new_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PoloidalCompleteWork.Arithmetic.nonzero_register_new_eq
