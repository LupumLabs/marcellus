import Navier.MomentumStepSource.Funs
import Navier.Grid3.MomentumCapture
import Navier.Arithmetic.RowSquares

/-! Each duplicated emitted callee is the existing canonical source function. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumStep.Shared

theorem binary64_Nonnegative_from_bits_shared :
    @NavierMomentumStepSource.binary64.Nonnegative.from_bits =
      @NavierArithmeticSource.binary64.Nonnegative.from_bits := by
  rfl

theorem binary64_Nonnegative_parts_shared :
    @NavierMomentumStepSource.binary64.Nonnegative.parts =
      @NavierArithmeticSource.binary64.Nonnegative.parts := by
  rfl

theorem binary64_Finite_ZERO_shared :
    @NavierMomentumStepSource.binary64.Finite.ZERO =
      @NavierArithmeticSource.binary64.Finite.ZERO := by
  unfold NavierMomentumStepSource.binary64.Finite.ZERO NavierArithmeticSource.binary64.Finite.ZERO
  rfl

theorem binary64_Finite_from_bits_shared :
    @NavierMomentumStepSource.binary64.Finite.from_bits =
      @NavierArithmeticSource.binary64.Finite.from_bits := by
  rfl

theorem binary64_Finite_impl_magnitude_shared :
    @NavierMomentumStepSource.binary64.Finite.impl.magnitude =
      @NavierArithmeticSource.binary64.Finite.impl.magnitude := by
  rfl

theorem binary64_Finite_is_negative_shared :
    @NavierMomentumStepSource.binary64.Finite.is_negative =
      @NavierArithmeticSource.binary64.Finite.is_negative := by
  rfl

theorem cartesian_grid3_layout_Layout3_impl_cells_shared :
    @NavierMomentumStepSource.cartesian.grid3.layout.Layout3.impl.cells =
      @NavierGrid3Source.cartesian.grid3.layout.Layout3.impl.cells := by
  rfl

theorem cartesian_grid3_layout_Layout3_face_count_shared :
    @NavierMomentumStepSource.cartesian.grid3.layout.Layout3.face_count =
      @NavierGrid3Source.cartesian.grid3.layout.Layout3.face_count := by
  rfl

theorem cartesian_grid3_layout_Layout3_cell_index_shared :
    @NavierMomentumStepSource.cartesian.grid3.layout.Layout3.cell_index =
      @NavierGrid3Source.cartesian.grid3.layout.Layout3.cell_index := by
  rfl

theorem cartesian_grid3_layout_Layout3_coordinates_shared :
    @NavierMomentumStepSource.cartesian.grid3.layout.Layout3.coordinates =
      @NavierGrid3Source.cartesian.grid3.layout.Layout3.coordinates := by
  rfl

theorem cartesian_grid3_Axis3_index_shared :
    @NavierMomentumStepSource.cartesian.grid3.Axis3.index =
      @NavierGrid3Source.cartesian.grid3.Axis3.index := by
  rfl

theorem cartesian_grid3_layout_Layout3_neighbor_shared :
    @NavierMomentumStepSource.cartesian.grid3.layout.Layout3.neighbor =
      @NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_new_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.new =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_face_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.face =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.face := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_component_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.component =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.component := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_tail_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.tail =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.tail := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_head_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.head =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.head := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_ahead_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.ahead =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.ahead := by
  rfl

theorem cartesian_grid3_stencil_MomentumStencil3_impl_back_shared :
    @NavierMomentumStepSource.cartesian.grid3.stencil.MomentumStencil3.impl.back =
      @NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.back := by
  rfl

theorem cartesian_stokes3_momentum_capture_MomentumFields3_words_shared :
    @NavierMomentumStepSource.cartesian.stokes3.momentum.capture.MomentumFields3.words =
      @NavierMomentumCaptureSource.cartesian.stokes3.momentum.capture.MomentumFields3.words := by
  rfl

theorem reference_squares_RowSquares_impl_limit_shared :
    @NavierMomentumStepSource.reference.squares.RowSquares.impl.limit =
      @NavierArithmeticSource.reference.squares.RowSquares.impl.limit := by
  rfl

theorem reference_squares_RowSquares_impl_count_shared :
    @NavierMomentumStepSource.reference.squares.RowSquares.impl.count =
      @NavierArithmeticSource.reference.squares.RowSquares.impl.count := by
  rfl

theorem reference_Register_subtract_loop_body_shared :
    @NavierMomentumStepSource.reference.Register.subtract_loop.body =
      @NavierArithmeticSource.reference.Register.subtract_loop.body := by
  rfl

theorem reference_Register_subtract_loop_shared :
    @NavierMomentumStepSource.reference.Register.subtract_loop =
      @NavierArithmeticSource.reference.Register.subtract_loop := by
  rfl

theorem reference_Register_subtract_shared :
    @NavierMomentumStepSource.reference.Register.subtract =
      @NavierArithmeticSource.reference.Register.subtract := by
  rfl

theorem reference_Register_compare_loop_body_shared :
    @NavierMomentumStepSource.reference.Register.compare_loop.body =
      @NavierArithmeticSource.reference.Register.compare_loop.body := by
  rfl

theorem reference_Register_compare_loop_shared :
    @NavierMomentumStepSource.reference.Register.compare_loop =
      @NavierArithmeticSource.reference.Register.compare_loop := by
  rfl

theorem reference_Register_compare_shared :
    @NavierMomentumStepSource.reference.Register.compare =
      @NavierArithmeticSource.reference.Register.compare := by
  rfl

theorem reference_Register_ZERO_shared :
    @NavierMomentumStepSource.reference.Register.ZERO =
      @NavierArithmeticSource.reference.Register.ZERO := by
  unfold NavierMomentumStepSource.reference.Register.ZERO NavierArithmeticSource.reference.Register.ZERO
  rfl

theorem reference_triple_SignedSum_finish_shared :
    @NavierMomentumStepSource.reference.triple.SignedSum.finish =
      @NavierArithmeticSource.reference.triple.SignedSum.finish := by
  unfold NavierMomentumStepSource.reference.triple.SignedSum.finish NavierArithmeticSource.reference.triple.SignedSum.finish
  simp only [reference_Register_ZERO_shared]
  all_goals rfl

theorem reference_Register_overflowing_add_loop_body_shared :
    @NavierMomentumStepSource.reference.Register.overflowing_add_loop.body =
      @NavierArithmeticSource.reference.Register.overflowing_add_loop.body := by
  rfl

theorem reference_Register_overflowing_add_loop_shared :
    @NavierMomentumStepSource.reference.Register.overflowing_add_loop =
      @NavierArithmeticSource.reference.Register.overflowing_add_loop := by
  rfl

theorem reference_Register_overflowing_add_shared :
    @NavierMomentumStepSource.reference.Register.overflowing_add =
      @NavierArithmeticSource.reference.Register.overflowing_add := by
  rfl

theorem reference_triple_add_shared :
    @NavierMomentumStepSource.reference.triple.add =
      @NavierArithmeticSource.reference.triple.add := by
  rfl

theorem reference_Register_shifted_limb_shared :
    @NavierMomentumStepSource.reference.Register.shifted_limb =
      @NavierArithmeticSource.reference.Register.shifted_limb := by
  rfl

theorem reference_Register_mul_word_loop_body_shared :
    @NavierMomentumStepSource.reference.Register.mul_word_loop.body =
      @NavierArithmeticSource.reference.Register.mul_word_loop.body := by
  rfl

theorem reference_Register_mul_word_loop_shared :
    @NavierMomentumStepSource.reference.Register.mul_word_loop =
      @NavierArithmeticSource.reference.Register.mul_word_loop := by
  rfl

theorem reference_Register_mul_word_shared :
    @NavierMomentumStepSource.reference.Register.mul_word =
      @NavierArithmeticSource.reference.Register.mul_word := by
  rfl

theorem reference_Register_from_limbs_shared :
    @NavierMomentumStepSource.reference.Register.from_limbs =
      @NavierArithmeticSource.reference.Register.from_limbs := by
  rfl

theorem reference_triple_product_loop_body_shared :
    @NavierMomentumStepSource.reference.triple.product_loop.body =
      @NavierArithmeticSource.reference.triple.product_loop.body := by
  rfl

theorem reference_triple_product_loop_shared :
    @NavierMomentumStepSource.reference.triple.product_loop =
      @NavierArithmeticSource.reference.triple.product_loop := by
  rfl

theorem reference_triple_product_shared :
    @NavierMomentumStepSource.reference.triple.product =
      @NavierArithmeticSource.reference.triple.product := by
  rfl

theorem reference_triple_SignedSum_term_shared :
    @NavierMomentumStepSource.reference.triple.SignedSum.term =
      @NavierArithmeticSource.reference.triple.SignedSum.term := by
  rfl

theorem reference_triple_Admitted_sum_loop_body_shared :
    @NavierMomentumStepSource.reference.triple.Admitted.sum_loop.body =
      @NavierArithmeticSource.reference.triple.Admitted.sum_loop.body := by
  unfold NavierMomentumStepSource.reference.triple.Admitted.sum_loop.body NavierArithmeticSource.reference.triple.Admitted.sum_loop.body
  simp only [reference_triple_SignedSum_finish_shared]
  all_goals rfl

theorem reference_triple_Admitted_sum_loop_shared :
    @NavierMomentumStepSource.reference.triple.Admitted.sum_loop =
      @NavierArithmeticSource.reference.triple.Admitted.sum_loop := by
  unfold NavierMomentumStepSource.reference.triple.Admitted.sum_loop NavierArithmeticSource.reference.triple.Admitted.sum_loop
  simp only [reference_triple_Admitted_sum_loop_body_shared]

theorem reference_triple_Admitted_sum_shared :
    @NavierMomentumStepSource.reference.triple.Admitted.sum =
      @NavierArithmeticSource.reference.triple.Admitted.sum := by
  unfold NavierMomentumStepSource.reference.triple.Admitted.sum NavierArithmeticSource.reference.triple.Admitted.sum
  simp only [reference_triple_Admitted_sum_loop_shared]

theorem reference_triple_finite_shared :
    @NavierMomentumStepSource.reference.triple.finite =
      @NavierArithmeticSource.reference.triple.finite := by
  rfl

theorem reference_triple_decode_shared :
    @NavierMomentumStepSource.reference.triple.decode =
      @NavierArithmeticSource.reference.triple.decode := by
  rfl

theorem reference_triple_Decoded_ZERO_shared :
    @NavierMomentumStepSource.reference.triple.Decoded.ZERO =
      @NavierArithmeticSource.reference.triple.Decoded.ZERO := by
  unfold NavierMomentumStepSource.reference.triple.Decoded.ZERO NavierArithmeticSource.reference.triple.Decoded.ZERO
  simp only [binary64_Finite_ZERO_shared]

theorem reference_triple_admit_loop_body_shared :
    @NavierMomentumStepSource.reference.triple.admit_loop.body =
      @NavierArithmeticSource.reference.triple.admit_loop.body := by
  rfl

theorem reference_triple_admit_loop_shared :
    @NavierMomentumStepSource.reference.triple.admit_loop =
      @NavierArithmeticSource.reference.triple.admit_loop := by
  rfl

theorem reference_triple_admit_shared :
    @NavierMomentumStepSource.reference.triple.admit =
      @NavierArithmeticSource.reference.triple.admit := by
  unfold NavierMomentumStepSource.reference.triple.admit NavierArithmeticSource.reference.triple.admit
  simp only [reference_triple_Decoded_ZERO_shared]
  all_goals rfl

theorem reference_triple_evaluate_shared :
    @NavierMomentumStepSource.reference.triple.evaluate =
      @NavierArithmeticSource.reference.triple.evaluate := by
  unfold NavierMomentumStepSource.reference.triple.evaluate NavierArithmeticSource.reference.triple.evaluate
  simp only [reference_triple_Admitted_sum_shared, reference_triple_admit_shared]
  all_goals rfl

theorem reference_Register_Insts_CoreCloneClone_clone_shared :
    @NavierMomentumStepSource.reference.Register.Insts.CoreCloneClone.clone =
      @NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone := by
  rfl

theorem reference_triple_Row_impl_numerator_shared :
    @NavierMomentumStepSource.reference.triple.Row.impl.numerator =
      @NavierArithmeticSource.reference.triple.Row.impl.numerator := by
  rfl

theorem reference_square_square99_loop0_loop0_body_shared :
    @NavierMomentumStepSource.reference.square.square99_loop0_loop0.body =
      @NavierArithmeticSource.reference.square.square99_loop0_loop0.body := by
  rfl

theorem reference_square_square99_loop0_loop0_shared :
    @NavierMomentumStepSource.reference.square.square99_loop0_loop0 =
      @NavierArithmeticSource.reference.square.square99_loop0_loop0 := by
  rfl

theorem reference_square_square99_loop0_body_shared :
    @NavierMomentumStepSource.reference.square.square99_loop0.body =
      @NavierArithmeticSource.reference.square.square99_loop0.body := by
  rfl

theorem reference_square_square99_loop0_shared :
    @NavierMomentumStepSource.reference.square.square99_loop0 =
      @NavierArithmeticSource.reference.square.square99_loop0 := by
  rfl

theorem reference_square_square99_shared :
    @NavierMomentumStepSource.reference.square.square99 =
      @NavierArithmeticSource.reference.square.square99 := by
  rfl

theorem reference_squares_RowSquares_push_shared :
    @NavierMomentumStepSource.reference.squares.RowSquares.push =
      @NavierArithmeticSource.reference.squares.RowSquares.push := by
  rfl

theorem reference_momentum_ONE_shared :
    @NavierMomentumStepSource.reference.momentum.ONE =
      @NavierArithmeticSource.reference.momentum.ONE := by
  unfold NavierMomentumStepSource.reference.momentum.ONE NavierArithmeticSource.reference.momentum.ONE
  rfl

theorem reference_momentum_MomentumWords_terms_shared :
    @NavierMomentumStepSource.reference.momentum.MomentumWords.terms =
      @NavierArithmeticSource.reference.momentum.MomentumWords.terms := by
  unfold NavierMomentumStepSource.reference.momentum.MomentumWords.terms NavierArithmeticSource.reference.momentum.MomentumWords.terms
  simp only [reference_momentum_ONE_shared]

end Navier.Grid3.MomentumStep.Shared

/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Nonnegative_from_bits_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Nonnegative_from_bits_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Nonnegative_parts_shared' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Nonnegative_parts_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Finite_ZERO_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Finite_ZERO_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Finite_from_bits_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Finite_from_bits_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Finite_impl_magnitude_shared' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Finite_impl_magnitude_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.binary64_Finite_is_negative_shared' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.binary64_Finite_is_negative_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_impl_cells_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_impl_cells_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_face_count_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_face_count_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_cell_index_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_cell_index_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_coordinates_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_coordinates_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_Axis3_index_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_Axis3_index_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_neighbor_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_layout_Layout3_neighbor_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_new_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_new_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_face_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_face_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_component_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_component_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_tail_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_tail_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_head_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_head_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_ahead_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_ahead_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_back_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_grid3_stencil_MomentumStencil3_impl_back_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.cartesian_stokes3_momentum_capture_MomentumFields3_words_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.cartesian_stokes3_momentum_capture_MomentumFields3_words_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_impl_limit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_impl_limit_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_impl_count_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_impl_count_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_subtract_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_compare_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_compare_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_compare_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_compare_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_compare_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_compare_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_ZERO_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_ZERO_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_SignedSum_finish_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_SignedSum_finish_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_overflowing_add_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_add_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_add_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_shifted_limb_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_shifted_limb_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_mul_word_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_from_limbs_shared' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_from_limbs_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_product_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_product_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_product_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_product_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_product_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_product_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_SignedSum_term_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_SignedSum_term_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_Admitted_sum_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_finite_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_finite_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_decode_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_decode_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_Decoded_ZERO_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_Decoded_ZERO_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_admit_loop_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_admit_loop_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_admit_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_admit_loop_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_admit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_admit_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_evaluate_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_evaluate_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_Register_Insts_CoreCloneClone_clone_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_Register_Insts_CoreCloneClone_clone_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_triple_Row_impl_numerator_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_triple_Row_impl_numerator_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_loop0_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_loop0_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_loop0_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_loop0_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_body_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_square_square99_loop0_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_square_square99_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_square_square99_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_push_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_squares_RowSquares_push_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_momentum_ONE_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_momentum_ONE_shared
/-- info: 'Navier.Grid3.MomentumStep.Shared.reference_momentum_MomentumWords_terms_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStep.Shared.reference_momentum_MomentumWords_terms_shared
