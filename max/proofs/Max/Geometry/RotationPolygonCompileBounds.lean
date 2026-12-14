import Max.BackwardEuler.AttenuatedGridRowSelection
import Max.Geometry.RotationPolygonCompile
import Max.Geometry.RotationPolygonCompileArithmeticRows

/-! # Shared-denominator bounds for the compiled wire rows -/

namespace Max.RotationPolygonCompile

open Aeneas Aeneas.Std Result
open MaxRotationPolygonSource.rotation_polygon
open MaxRotationPolygonSource.rotation_polygon.compiler
open RotationPolygonCompileArithmetic (TargetFits VertexFits gridWeightsValue gridWideValue
  targetPoint targetScale target_transport_spec triangle_weights_spec grid_positive_spec grid_negative_spec
  GridSupport EncodesRow weightFields compile_row_spec)
open AttenuatedGridRow (InBox delta det factor triangle selectSupport)
open RotationPolygonWords (wordValue)

set_option autoImplicit false

private theorem vertex_fits_of_box (D : U64) (v : GridVertex) (box : InBox (D.val : ℤ) (pickedPoint v)) :
    VertexFits v := by
  have upper : (D.val : ℤ) < 18446744073709551616 := by exact_mod_cast D.hmax
  rcases box with ⟨x, y⟩
  dsimp [pickedPoint] at x y
  exact ⟨by change |v.x.val| < 4611686018427387904; omega,
    by change |v.y.val| < 4611686018427387904; omega⟩

private theorem compile_row_guards {t : GridTarget} {a b c : GridVertex} {row : PolygonRotationRow}
    (ht : TargetFits t) (ha : VertexFits a) (hb : VertexFits b) (hc : VertexFits c)
    (hL : 0 < targetScale t) (run : compile_row t a b c = ok (some row)) :
    0 < det (delta (pickedPoint b) (pickedPoint a)) (delta (pickedPoint c) (pickedPoint a)) ∧
      (triangle (targetScale t) (targetPoint t) (pickedPoint a) (pickedPoint b) (pickedPoint c)).Feasible := by
  obtain ⟨raw, rawRun, rawValue⟩ := triangle_weights_spec t a b c ht ha hb hc
  change gridWeightsValue raw =
    triangle (targetScale t) (targetPoint t) (pickedPoint a) (pickedPoint b) (pickedPoint c) at rawValue
  simp only [compile_row, rawRun, grid_positive_spec, grid_negative_spec, bind_tc_ok,
    decide_eq_true_eq] at run
  have positive : 0 < gridWideValue raw.den := by
    by_contra missing
    simp [missing] at run
  have n0 : 0 ≤ gridWideValue raw.n0 := by
    by_contra! negative
    simp [positive, negative] at run
  have n1 : 0 ≤ gridWideValue raw.n1 := by
    by_contra! negative
    simp [positive, not_lt_of_ge n0, negative] at run
  have n2 : 0 ≤ gridWideValue raw.n2 := by
    by_contra! negative
    simp [positive, not_lt_of_ge n0, not_lt_of_ge n1, negative] at run
  have den : 0 < (triangle (targetScale t) (targetPoint t)
      (pickedPoint a) (pickedPoint b) (pickedPoint c)).den := by
    rw [← rawValue]
    exact positive
  refine ⟨(mul_pos_iff_of_pos_left hL).mp den, ?_⟩
  rw [← rawValue]
  exact ⟨n0, n1, n2⟩

/-- Bounds on the unreduced wire fields, including the sharper edge and corner cases. -/
structure RowWidth (b : ℕ) (D : ℤ) (row : PolygonRotationRow) : Prop where
  positive : 0 < wordValue row.denominator
  determinant_bound : 2 * (wordValue row.denominator : ℤ) ≤ factor b * D ^ 2
  point_denominator : row.term_count.val = 1 → wordValue row.denominator = 1
  segment_denominator : row.term_count.val = 2 → 2 * (wordValue row.denominator : ℤ) ≤ factor b * D
  denominator_bits : (wordValue row.denominator).size ≤ b + 2 * D.natAbs.size + 2
  numerator_bound : ∀ term ∈ row.terms.val.take row.term_count.val,
    term.numerator.negative = false ∧ wordValue term.numerator.magnitude ≤ wordValue row.denominator

theorem RowWidth.numerator_bits {b : ℕ} {D : ℤ} {row : PolygonRotationRow} (h : RowWidth b D row)
    {term : PolygonWeight} (used : term ∈ row.terms.val.take row.term_count.val) :
    (wordValue term.numerator.magnitude).size ≤ b + 2 * D.natAbs.size + 2 :=
  (Nat.size_le_size (h.numerator_bound term used).2).trans h.denominator_bits

theorem RowWidth.native_bits {b : ℕ} {D : U64} {row : PolygonRotationRow}
    (h : RowWidth b (D.val : ℤ) row) (precision : b ≤ 32) :
    (wordValue row.denominator).size ≤ 162 ∧
      ∀ term ∈ row.terms.val.take row.term_count.val, (wordValue term.numerator.magnitude).size ≤ 162 := by
  have grid : D.val.size ≤ 64 := Nat.size_le.mpr D.hmax
  have limit : b + 2 * (D.val : ℤ).natAbs.size + 2 ≤ 162 := by
    rw [Int.natAbs_natCast]
    omega
  exact ⟨h.denominator_bits.trans limit, fun _ used => (h.numerator_bits used).trans limit⟩

private theorem row_width_of_support {b : ℕ} {D : ℤ} {t : GridTarget} {s : GridSupport}
    {row : PolygonRotationRow} (hD : 0 < D) (scale : targetScale t = factor b)
    (valid : s.geometry.Valid (factor b) (targetPoint t)) (box : s.geometry.InBox D)
    (encoding : EncodesRow row (s.weights t).den (s.entries t)) : RowWidth b D row := by
  have computed : s.weights t = s.geometry.weights (factor b) (targetPoint t) := by
    simp only [GridSupport.weights, scale]
  have bound : AttenuatedGridRow.OutputBound b D (s.weights t) := by
    rw [computed]
    exact valid.outputBound hD box
  have bits := bound.fits_bits.den_size
  rw [← encoding.denominator, Int.natAbs_natCast] at bits
  refine ⟨?_, ?_, ?_, ?_, bits, ?_⟩
  · exact_mod_cast (encoding.denominator ▸ bound.den_pos)
  · rw [encoding.denominator]
    exact bound.den_twice_le
  · intro one
    have count := encoding.term_count
    cases s with
    | vertex p =>
      have value : (wordValue row.denominator : ℤ) = 1 := encoding.denominator
      exact_mod_cast value
    | edge a b =>
      simp only [GridSupport.entries, List.length_cons, List.length_nil] at count
      omega
    | face a b c =>
      simp only [GridSupport.entries, List.length_cons, List.length_nil] at count
      omega
  · intro two
    have count := encoding.term_count
    cases s with
    | vertex p =>
      simp only [GridSupport.entries, List.length_cons, List.length_nil] at count
      omega
    | edge a p =>
      obtain ⟨hne, _, lower, upper⟩ := valid
      have limits := AttenuatedGridRow.segment_bounds (AttenuatedGridRow.factor_pos b) box.1 box.2 hne
        ⟨sub_nonneg.mpr upper.le, lower.le, le_rfl⟩
      rw [encoding.denominator, computed]
      exact limits.2
    | face a p c =>
      simp only [GridSupport.entries, List.length_cons, List.length_nil] at count
      omega
  · intro term used
    have member : weightFields term ∈ (row.terms.val.take row.term_count.val).map weightFields :=
      List.mem_map.mpr ⟨term, used, rfl⟩
    rw [encoding.terms] at member
    obtain ⟨⟨id, numerator⟩, found, fields⟩ := List.mem_map.mp member
    simp only [weightFields, Prod.mk.injEq] at fields
    obtain ⟨_, sign, digits⟩ := fields
    have upper := (s.entries_bounded t bound.toBounded _ found).2
    rw [digits, ← encoding.denominator] at upper
    change (wordValue term.numerator.magnitude : ℤ) ≤ wordValue row.denominator at upper
    exact ⟨sign.symm, by exact_mod_cast upper⟩

/-- Every emitted row satisfies the bound at the registered precision and the
encoded denominator of the original grid. This applies to the actual returned
row words before any reduction. -/
theorem compiled_grid_row_width {checker : RotationResetPolygon} {registration : PolygonRegistration}
    {limits : PolygonLimits} {grid : Slice (I64 × I64)} {D : U64}
    {directory : alloc.vec.Vec PolygonVertex} {hull : Slice Usize} {output : CompiledPolygonWitness}
    (registered : RotationResetPolygon.register registration limits = ok (.Ok checker))
    (encoded : encode_grid grid D = ok directory)
    (compiled : compile_on_hull checker grid directory hull = ok (.Ok output))
    (i : Usize) (inside : i.val < output.rotation.val.length) :
    RowWidth registration.precision.val (D.val : ℤ) (output.rotation.val[i.val]'inside) := by
  obtain ⟨directoryEntries, accepted⟩ := compiled_grid_accepted registered encoded compiled
  obtain ⟨positive, allInBox⟩ := accepted_grid_bounds directoryEntries accepted
  have rowCount : output.rotation.val.length = grid.length :=
    accepted.scans.row_count.trans directoryEntries.length
  have inGrid : i.val < grid.length := rowCount ▸ inside
  obtain ⟨_, produced⟩ := (compile_on_hull_sound compiled).2.2 i inGrid
  obtain ⟨source, a, b, c, target, _, sourcePick, aPick, bPick, cPick, targetRun, native⟩ :=
    find_row_sound produced
  have box {v : GridVertex} (member : GridPick grid v) : InBox (D.val : ℤ) (pickedPoint v) := by
    rw [member.coordinates]
    exact allInBox ⟨v.vertex.val, member.inside⟩
  have fit {v : GridVertex} (member : GridPick grid v) : VertexFits v := vertex_fits_of_box D v (box member)
  let admitted := accepted.admitted
  have maxPrecision : registration.precision.val ≤ 32 :=
    admitted.precision.2.trans admitted.profile.precision.2
  obtain ⟨transported, actuallyTransported, targetFits, _, scale⟩ :=
    target_transport_spec source checker.damping registration.precision.val maxPrecision (fit sourcePick)
      admitted.numerator admitted.rotation_denominator
  have sameTarget : transported = target := ok.inj (actuallyTransported.symm.trans targetRun)
  subst transported
  have scalePositive : 0 < targetScale target := by rw [scale]; exact AttenuatedGridRow.factor_pos _
  obtain ⟨ccw, feasible⟩ := compile_row_guards targetFits (fit aPick) (fit bPick) (fit cPick) scalePositive native
  obtain ⟨row, support, computed, geometry, _, rowEncoding⟩ :=
    compile_row_spec target a b c targetFits (fit aPick) (fit bPick) (fit cPick) scalePositive ccw feasible
  have sameRow : row = output.rotation.val[i.val]'inside := Option.some.inj (ok.inj (computed.symm.trans native))
  subst row
  have supportValid : support.geometry.Valid (factor registration.precision.val) (targetPoint target) := by
    rw [← scale, geometry]
    exact AttenuatedGridRow.selectSupport_valid scalePositive ccw feasible
  have supportBox : support.geometry.InBox (D.val : ℤ) := by
    rw [geometry]
    exact AttenuatedGridRow.selectSupport_all (box aPick) (box bPick) (box cPick)
  exact row_width_of_support positive scale supportValid supportBox rowEncoding

end Max.RotationPolygonCompile

/-- info: 'Max.RotationPolygonCompile.compiled_grid_row_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.compiled_grid_row_width
