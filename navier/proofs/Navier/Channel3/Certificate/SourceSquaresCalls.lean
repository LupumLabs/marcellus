import Navier.Channel3SquaresSource.Funs
import Navier.Channel3.Certificate.SourceHost
import Navier.Arithmetic.QuarticSquares

/-! Concrete equalities for freshly emitted, unchanged shared call bodies. -/

namespace Navier.Channel3.Certificate.SourceSquaresCalls

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem call_0 :
    @NavierChannel3SquaresSource.binary64.Nonnegative.from_bits =
      @NavierQuarticSource.binary64.Nonnegative.from_bits := by
  unfold NavierChannel3SquaresSource.binary64.Nonnegative.from_bits NavierQuarticSource.binary64.Nonnegative.from_bits
  rfl

theorem call_1 :
    @NavierChannel3SquaresSource.binary64.Nonnegative.parts =
      @NavierQuarticSource.binary64.Nonnegative.parts := by
  unfold NavierChannel3SquaresSource.binary64.Nonnegative.parts NavierQuarticSource.binary64.Nonnegative.parts
  rfl

theorem call_2 :
    @NavierChannel3SquaresSource.binary64.Finite.ZERO =
      @NavierQuarticSource.binary64.Finite.ZERO := by
  unfold NavierChannel3SquaresSource.binary64.Finite.ZERO NavierQuarticSource.binary64.Finite.ZERO
  rfl

theorem call_3 :
    @NavierChannel3SquaresSource.binary64.Finite.from_bits =
      @NavierQuarticSource.binary64.Finite.from_bits := by
  unfold NavierChannel3SquaresSource.binary64.Finite.from_bits NavierQuarticSource.binary64.Finite.from_bits
  simp only [call_0, call_1]
  rfl

theorem call_4 :
    @NavierChannel3SquaresSource.binary64.Finite.impl.magnitude =
      @NavierQuarticSource.binary64.Finite.impl.magnitude := by
  unfold NavierChannel3SquaresSource.binary64.Finite.impl.magnitude NavierQuarticSource.binary64.Finite.impl.magnitude
  rfl

theorem call_5 :
    @NavierChannel3SquaresSource.binary64.Finite.is_negative =
      @NavierQuarticSource.binary64.Finite.is_negative := by
  unfold NavierChannel3SquaresSource.binary64.Finite.is_negative NavierQuarticSource.binary64.Finite.is_negative
  rfl

theorem call_6 :
    @NavierChannel3SquaresSource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq =
      @NavierChannel3AccuracySource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq := by
  unfold NavierChannel3SquaresSource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq NavierChannel3AccuracySource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq
  rfl

theorem call_7 :
    @NavierChannel3SquaresSource.cartesian.grid3.Axis3.index =
      @NavierChannel3AccuracySource.cartesian.grid3.Axis3.index := by
  unfold NavierChannel3SquaresSource.cartesian.grid3.Axis3.index NavierChannel3AccuracySource.cartesian.grid3.Axis3.index
  rfl

theorem call_8 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.coordinates =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.coordinates := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.coordinates NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.coordinates
  rfl

theorem call_9 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.cell_index =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.cell_index := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.cell_index NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.cell_index
  rfl

theorem call_10 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face
  simp only [call_8, call_9]
  rfl

theorem call_11 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face_index =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_index := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face_index NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_index
  simp only [call_8]
  rfl

theorem call_12 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.component_neighbor =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.component_neighbor := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.component_neighbor NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.component_neighbor
  simp only [call_6, call_7, call_8, call_9, call_10, call_11]
  rfl

theorem call_13 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.impl.shape =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.impl.shape := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.impl.shape NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.impl.shape
  rfl

theorem call_14 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.head =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.head := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.head NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.head
  rfl

theorem call_15 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.tail =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.tail := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.tail NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.tail
  rfl

theorem call_16 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.axis =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.axis := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelFace3.impl.axis NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.axis
  rfl

theorem call_17 :
    @NavierChannel3SquaresSource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary =
      @NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary
  simp only [call_6, call_8, call_10, call_11, call_12, call_13, call_14, call_15, call_16]
  rfl

theorem call_18 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face_count =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_count := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face_count NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_count
  rfl

theorem call_19 :
    @NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.wall =
      @NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.wall := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.wall NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.wall
  simp only [call_6, call_8, call_10]
  rfl

theorem call_20 :
    @NavierChannel3SquaresSource.cartesian.channel3.temporal.ChannelMethod3.descriptor =
      @NavierChannel3AccuracySource.cartesian.channel3.temporal.ChannelMethod3.descriptor := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.temporal.ChannelMethod3.descriptor NavierChannel3AccuracySource.cartesian.channel3.temporal.ChannelMethod3.descriptor
  rfl

theorem call_21 :
    @NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.stages =
      @NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.stages := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.stages NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.stages
  rfl

theorem call_22 :
    @NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.scale =
      @NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.scale := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.scale NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.scale
  rfl

theorem call_23 :
    @NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.coefficient =
      @NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.coefficient := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.coefficient NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.coefficient
  rfl

theorem call_24 :
    @NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.source =
      @NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.source := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.source NavierChannel3AccuracySource.cartesian.channel3.temporal.Temporal3.impl.source
  rfl

theorem call_25 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.ONE =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.ONE := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.ONE NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.ONE
  rfl

theorem call_26 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.AXES =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.AXES := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.AXES NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.AXES
  rfl

theorem call_27 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.QuarticTerm3.ZERO =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.QuarticTerm3.ZERO := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.QuarticTerm3.ZERO NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.QuarticTerm3.ZERO
  rfl

theorem call_28 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.impl.flux =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.impl.flux := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.impl.flux NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.impl.flux
  simp only [call_17]
  rfl

theorem call_29 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0.body =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0.body := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0.body NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0.body
  simp only [call_19]
  rfl

theorem call_30 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0 =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0 := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0 NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0_loop0
  simp only [call_29]

theorem call_31 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0.body =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0.body := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0.body NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0.body
  simp only [call_7, call_12, call_14, call_15, call_16, call_26, call_28, call_30]
  rfl

theorem call_32 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0 =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0 := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0 NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture_loop0
  simp only [call_31]

theorem call_33 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.capture
  simp only [call_10, call_32]
  rfl

theorem call_34 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0.body =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0.body := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0.body NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0.body
  simp only [call_25]
  rfl

theorem call_35 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0 =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0 := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0 NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0_loop0
  simp only [call_34]

theorem call_36 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0.body =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0.body := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0.body NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0.body
  simp only [call_35]

theorem call_37 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0 =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0 := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0 NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms_loop0
  simp only [call_36]

theorem call_38 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms
  simp only [call_22, call_23, call_24, call_25, call_27, call_37]

theorem call_39 :
    @NavierChannel3SquaresSource.reference.Register.ZERO =
      @NavierQuarticSource.reference.Register.ZERO := by
  unfold NavierChannel3SquaresSource.reference.Register.ZERO NavierQuarticSource.reference.Register.ZERO
  rfl

theorem call_40 :
    @NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.new =
      @NavierQuarticSource.reference.quartic_squares.RowSquares.new := by
  unfold NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.new NavierQuarticSource.reference.quartic_squares.RowSquares.new
  simp only [call_39]

theorem call_41 :
    @NavierChannel3SquaresSource.cartesian.channel3.ChannelForcing3.method =
      @NavierChannel3AccuracySource.cartesian.channel3.ChannelForcing3.method := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.ChannelForcing3.method NavierChannel3AccuracySource.cartesian.channel3.ChannelForcing3.method
  rfl

theorem call_42 :
    @NavierChannel3SquaresSource.reference.Register.overflowing_add_loop.body =
      @NavierQuarticSource.reference.Register.overflowing_add_loop.body := by
  unfold NavierChannel3SquaresSource.reference.Register.overflowing_add_loop.body NavierQuarticSource.reference.Register.overflowing_add_loop.body
  rfl

theorem call_43 :
    @NavierChannel3SquaresSource.reference.Register.overflowing_add_loop =
      @NavierQuarticSource.reference.Register.overflowing_add_loop := by
  unfold NavierChannel3SquaresSource.reference.Register.overflowing_add_loop NavierQuarticSource.reference.Register.overflowing_add_loop
  simp only [call_42]

theorem call_44 :
    @NavierChannel3SquaresSource.reference.Register.overflowing_add =
      @NavierQuarticSource.reference.Register.overflowing_add := by
  unfold NavierChannel3SquaresSource.reference.Register.overflowing_add NavierQuarticSource.reference.Register.overflowing_add
  simp only [call_43]

theorem call_45 :
    @NavierChannel3SquaresSource.reference.Register.Insts.CoreCloneClone.clone =
      @NavierQuarticSource.reference.Register.Insts.CoreCloneClone.clone := by
  unfold NavierChannel3SquaresSource.reference.Register.Insts.CoreCloneClone.clone NavierQuarticSource.reference.Register.Insts.CoreCloneClone.clone
  rfl

theorem call_46 :
    @NavierChannel3SquaresSource.reference.quartic_square.square132_loop0_loop0.body =
      @NavierQuarticSource.reference.quartic_square.square132_loop0_loop0.body := by
  unfold NavierChannel3SquaresSource.reference.quartic_square.square132_loop0_loop0.body NavierQuarticSource.reference.quartic_square.square132_loop0_loop0.body
  rfl

theorem call_47 :
    @NavierChannel3SquaresSource.reference.quartic_square.square132_loop0_loop0 =
      @NavierQuarticSource.reference.quartic_square.square132_loop0_loop0 := by
  unfold NavierChannel3SquaresSource.reference.quartic_square.square132_loop0_loop0 NavierQuarticSource.reference.quartic_square.square132_loop0_loop0
  simp only [call_46]

theorem call_48 :
    @NavierChannel3SquaresSource.reference.quartic_square.square132_loop0.body =
      @NavierQuarticSource.reference.quartic_square.square132_loop0.body := by
  unfold NavierChannel3SquaresSource.reference.quartic_square.square132_loop0.body NavierQuarticSource.reference.quartic_square.square132_loop0.body
  simp only [call_47]

theorem call_49 :
    @NavierChannel3SquaresSource.reference.quartic_square.square132_loop0 =
      @NavierQuarticSource.reference.quartic_square.square132_loop0 := by
  unfold NavierChannel3SquaresSource.reference.quartic_square.square132_loop0 NavierQuarticSource.reference.quartic_square.square132_loop0
  simp only [call_48]

theorem call_50 :
    @NavierChannel3SquaresSource.reference.quartic_square.square132 =
      @NavierQuarticSource.reference.quartic_square.square132 := by
  unfold NavierChannel3SquaresSource.reference.quartic_square.square132 NavierQuarticSource.reference.quartic_square.square132
  simp only [call_49]

theorem call_51 :
    @NavierChannel3SquaresSource.reference.quartic.Row.impl.numerator =
      @NavierQuarticSource.reference.quartic.Row.impl.numerator := by
  unfold NavierChannel3SquaresSource.reference.quartic.Row.impl.numerator NavierQuarticSource.reference.quartic.Row.impl.numerator
  rfl

theorem call_52 :
    @NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.push =
      @NavierQuarticSource.reference.quartic_squares.RowSquares.push := by
  unfold NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.push NavierQuarticSource.reference.quartic_squares.RowSquares.push
  simp only [call_44, call_45, call_50, call_51]

theorem call_53 :
    @NavierChannel3SquaresSource.reference.Register.subtract_loop.body =
      @NavierQuarticSource.reference.Register.subtract_loop.body := by
  unfold NavierChannel3SquaresSource.reference.Register.subtract_loop.body NavierQuarticSource.reference.Register.subtract_loop.body
  rfl

theorem call_54 :
    @NavierChannel3SquaresSource.reference.Register.subtract_loop =
      @NavierQuarticSource.reference.Register.subtract_loop := by
  unfold NavierChannel3SquaresSource.reference.Register.subtract_loop NavierQuarticSource.reference.Register.subtract_loop
  simp only [call_53]

theorem call_55 :
    @NavierChannel3SquaresSource.reference.Register.subtract =
      @NavierQuarticSource.reference.Register.subtract := by
  unfold NavierChannel3SquaresSource.reference.Register.subtract NavierQuarticSource.reference.Register.subtract
  simp only [call_54]

theorem call_56 :
    @NavierChannel3SquaresSource.reference.Register.compare_loop.body =
      @NavierQuarticSource.reference.Register.compare_loop.body := by
  unfold NavierChannel3SquaresSource.reference.Register.compare_loop.body NavierQuarticSource.reference.Register.compare_loop.body
  rfl

theorem call_57 :
    @NavierChannel3SquaresSource.reference.Register.compare_loop =
      @NavierQuarticSource.reference.Register.compare_loop := by
  unfold NavierChannel3SquaresSource.reference.Register.compare_loop NavierQuarticSource.reference.Register.compare_loop
  simp only [call_56]

theorem call_58 :
    @NavierChannel3SquaresSource.reference.Register.compare =
      @NavierQuarticSource.reference.Register.compare := by
  unfold NavierChannel3SquaresSource.reference.Register.compare NavierQuarticSource.reference.Register.compare
  simp only [call_57]

theorem call_59 :
    @NavierChannel3SquaresSource.reference.quartic.SignedSum.finish =
      @NavierQuarticSource.reference.quartic.SignedSum.finish := by
  unfold NavierChannel3SquaresSource.reference.quartic.SignedSum.finish NavierQuarticSource.reference.quartic.SignedSum.finish
  simp only [call_39, call_55, call_58]
  rfl

theorem call_60 :
    @NavierChannel3SquaresSource.reference.quartic.add =
      @NavierQuarticSource.reference.quartic.add := by
  unfold NavierChannel3SquaresSource.reference.quartic.add NavierQuarticSource.reference.quartic.add
  simp only [call_44]

theorem call_61 :
    @NavierChannel3SquaresSource.reference.Register.shifted_limb =
      @NavierQuarticSource.reference.Register.shifted_limb := by
  unfold NavierChannel3SquaresSource.reference.Register.shifted_limb NavierQuarticSource.reference.Register.shifted_limb
  rfl

theorem call_62 :
    @NavierChannel3SquaresSource.reference.Register.mul_word_loop.body =
      @NavierQuarticSource.reference.Register.mul_word_loop.body := by
  unfold NavierChannel3SquaresSource.reference.Register.mul_word_loop.body NavierQuarticSource.reference.Register.mul_word_loop.body
  rfl

theorem call_63 :
    @NavierChannel3SquaresSource.reference.Register.mul_word_loop =
      @NavierQuarticSource.reference.Register.mul_word_loop := by
  unfold NavierChannel3SquaresSource.reference.Register.mul_word_loop NavierQuarticSource.reference.Register.mul_word_loop
  simp only [call_62]

theorem call_64 :
    @NavierChannel3SquaresSource.reference.Register.mul_word =
      @NavierQuarticSource.reference.Register.mul_word := by
  unfold NavierChannel3SquaresSource.reference.Register.mul_word NavierQuarticSource.reference.Register.mul_word
  simp only [call_63]

theorem call_65 :
    @NavierChannel3SquaresSource.reference.Register.from_limbs =
      @NavierQuarticSource.reference.Register.from_limbs := by
  unfold NavierChannel3SquaresSource.reference.Register.from_limbs NavierQuarticSource.reference.Register.from_limbs
  rfl

theorem call_66 :
    @NavierChannel3SquaresSource.reference.quartic.product_loop.body =
      @NavierQuarticSource.reference.quartic.product_loop.body := by
  unfold NavierChannel3SquaresSource.reference.quartic.product_loop.body NavierQuarticSource.reference.quartic.product_loop.body
  simp only [call_61]

theorem call_67 :
    @NavierChannel3SquaresSource.reference.quartic.product_loop =
      @NavierQuarticSource.reference.quartic.product_loop := by
  unfold NavierChannel3SquaresSource.reference.quartic.product_loop NavierQuarticSource.reference.quartic.product_loop
  simp only [call_66]

theorem call_68 :
    @NavierChannel3SquaresSource.reference.quartic.product =
      @NavierQuarticSource.reference.quartic.product := by
  unfold NavierChannel3SquaresSource.reference.quartic.product NavierQuarticSource.reference.quartic.product
  simp only [call_1, call_64, call_65, call_67]

theorem call_69 :
    @NavierChannel3SquaresSource.reference.quartic.SignedSum.term =
      @NavierQuarticSource.reference.quartic.SignedSum.term := by
  unfold NavierChannel3SquaresSource.reference.quartic.SignedSum.term NavierQuarticSource.reference.quartic.SignedSum.term
  simp only [call_4, call_5, call_60, call_68]

theorem call_70 :
    @NavierChannel3SquaresSource.reference.quartic.Admitted.sum_loop.body =
      @NavierQuarticSource.reference.quartic.Admitted.sum_loop.body := by
  unfold NavierChannel3SquaresSource.reference.quartic.Admitted.sum_loop.body NavierQuarticSource.reference.quartic.Admitted.sum_loop.body
  simp only [call_59, call_69]
  rfl

theorem call_71 :
    @NavierChannel3SquaresSource.reference.quartic.Admitted.sum_loop =
      @NavierQuarticSource.reference.quartic.Admitted.sum_loop := by
  unfold NavierChannel3SquaresSource.reference.quartic.Admitted.sum_loop NavierQuarticSource.reference.quartic.Admitted.sum_loop
  simp only [call_70]

theorem call_72 :
    @NavierChannel3SquaresSource.reference.quartic.Admitted.sum =
      @NavierQuarticSource.reference.quartic.Admitted.sum := by
  unfold NavierChannel3SquaresSource.reference.quartic.Admitted.sum NavierQuarticSource.reference.quartic.Admitted.sum
  simp only [call_71]

theorem call_73 :
    @NavierChannel3SquaresSource.reference.quartic.finite =
      @NavierQuarticSource.reference.quartic.finite := by
  unfold NavierChannel3SquaresSource.reference.quartic.finite NavierQuarticSource.reference.quartic.finite
  simp only [call_3]
  rfl

theorem call_74 :
    @NavierChannel3SquaresSource.reference.quartic.decode =
      @NavierQuarticSource.reference.quartic.decode := by
  unfold NavierChannel3SquaresSource.reference.quartic.decode NavierQuarticSource.reference.quartic.decode
  simp only [call_73]
  rfl

theorem call_75 :
    @NavierChannel3SquaresSource.reference.quartic.Decoded.ZERO =
      @NavierQuarticSource.reference.quartic.Decoded.ZERO := by
  unfold NavierChannel3SquaresSource.reference.quartic.Decoded.ZERO NavierQuarticSource.reference.quartic.Decoded.ZERO
  simp only [call_2]

theorem call_76 :
    @NavierChannel3SquaresSource.reference.quartic.admit_loop.body =
      @NavierQuarticSource.reference.quartic.admit_loop.body := by
  unfold NavierChannel3SquaresSource.reference.quartic.admit_loop.body NavierQuarticSource.reference.quartic.admit_loop.body
  simp only [call_74]
  rfl

theorem call_77 :
    @NavierChannel3SquaresSource.reference.quartic.admit_loop =
      @NavierQuarticSource.reference.quartic.admit_loop := by
  unfold NavierChannel3SquaresSource.reference.quartic.admit_loop NavierQuarticSource.reference.quartic.admit_loop
  simp only [call_76]

theorem call_78 :
    @NavierChannel3SquaresSource.reference.quartic.admit =
      @NavierQuarticSource.reference.quartic.admit := by
  unfold NavierChannel3SquaresSource.reference.quartic.admit NavierQuarticSource.reference.quartic.admit
  simp only [call_75, call_77]

theorem call_79 :
    @NavierChannel3SquaresSource.reference.quartic.evaluate =
      @NavierQuarticSource.reference.quartic.evaluate := by
  unfold NavierChannel3SquaresSource.reference.quartic.evaluate NavierQuarticSource.reference.quartic.evaluate
  simp only [call_72, call_78]
  rfl

theorem call_80 :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row := by
  unfold NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row
  simp only [call_18, call_20, call_21, call_33, call_38, call_41]
  rfl

theorem capture_root_call :
    @NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row =
      @NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row := call_80

theorem evaluate_root_call :
    @NavierChannel3SquaresSource.reference.quartic.evaluate =
      @NavierQuarticSource.reference.quartic.evaluate := call_79

theorem push_root_call :
    @NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.push =
      @NavierQuarticSource.reference.quartic_squares.RowSquares.push := call_52

theorem new_root_call :
    @NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.new =
      @NavierQuarticSource.reference.quartic_squares.RowSquares.new := call_40

end Navier.Channel3.Certificate.SourceSquaresCalls
