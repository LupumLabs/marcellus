import Navier.Grid3.Indexing

/-!
Correspondence for the selected production `Layout3::new` body and its local
axis-limit initializer. Successful construction establishes the integer premise
used by the indexing proofs; refusal is an ordinary `ok none`, not an outer
Aeneas failure. The proof uses Aeneas's modeled `Usize.checked_mul` primitive.
It does not establish geometry, floating arithmetic, allocation limits, or a
numerical-step contract.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3

/-- Exactly the shape and integer-word bounds enforced by the constructor. -/
structure ShapeAdmitted (shape : Triple) : Prop where
  x_min : 3 ≤ (component shape 0).val
  x_max : (component shape 0).val ≤ 2 ^ 53
  y_min : 3 ≤ (component shape 1).val
  y_max : (component shape 1).val ≤ 2 ^ 53
  z_min : 3 ≤ (component shape 2).val
  z_max : (component shape 2).val ≤ 2 ^ 53
  count_safe : 3 * ((component shape 0).val * (component shape 1).val *
    (component shape 2).val) ≤ Usize.max

/-- The extracted local constant succeeds and is exactly the Rust axis limit. -/
theorem max_exact_axis_count_spec :
    Layout3.new.MAX_EXACT_AXIS_COUNT = ok (9007199254740992#u128) := by
  unfold Layout3.new.MAX_EXACT_AXIS_COUNT
  rfl

private theorem read_shape_component (values : Triple) (index : Std.Usize)
    (inside : index.val < 3) :
    Std.Array.index_usize values index = ok (component values index.val) := by
  have within : index.val < values.val.length := by simpa using inside
  obtain ⟨word, read, same⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values index within)
  have value : word = component values index.val := by
    simp only [component, getElem!_pos values.val index.val within, same]
  simpa only [value] using read

private theorem widen_usize_val (word : Usize) :
    (UScalar.cast .U128 word).val = word.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  cases System.Platform.numBits_eq <;> simp [*]

private theorem checked_mul_some (left right product : Usize)
    (called : Usize.checked_mul left right = some product) :
    product.val = left.val * right.val := by
  have spec := Usize.checked_mul_bv_spec left right
  rw [called] at spec
  exact spec.2.1

private theorem checked_mul_none (left right : Usize)
    (called : Usize.checked_mul left right = none) :
    Usize.max < left.val * right.val := by
  have spec := Usize.checked_mul_bv_spec left right
  simpa only [called] using spec

/-- Logical classification of the actual result, with no executable substitute. -/
def ConstructorOutcome (shape : Triple) (result : Option Layout3) : Prop :=
  match result with
  | none => ¬ShapeAdmitted shape
  | some grid => ShapeAdmitted shape ∧ grid.shape = shape ∧ AdmittedIntegerLayout grid

/-- The constructor is total: every shape returns an exact admitted layout or an
ordinary refusal, and never an outer failure. -/
theorem layout_new_total (shape : Triple) :
    ∃ result : Option Layout3,
      Layout3.new shape = ok result ∧ ConstructorOutcome shape result := by
  simp only [Layout3.new,
    read_shape_component shape 0#usize (by simp),
    read_shape_component shape 1#usize (by simp),
    read_shape_component shape 2#usize (by simp),
    max_exact_axis_count_spec, lift, bind_tc_ok, UScalar.lt_equiv,
    UScalar.ofNatCore_val_eq, widen_usize_val]
  split <;> rename_i hx_min
  · refine ⟨none, rfl, ?_⟩
    intro admitted
    have := admitted.x_min
    omega
  · split <;> rename_i hx_max
    · refine ⟨none, rfl, ?_⟩
      intro admitted
      have := admitted.x_max
      norm_num at this
      omega
    · split <;> rename_i hy_min
      · refine ⟨none, rfl, ?_⟩
        intro admitted
        have := admitted.y_min
        omega
      · split <;> rename_i hy_max
        · refine ⟨none, rfl, ?_⟩
          intro admitted
          have := admitted.y_max
          norm_num at this
          omega
        · split <;> rename_i hz_min
          · refine ⟨none, rfl, ?_⟩
            intro admitted
            have := admitted.z_min
            omega
          · split <;> rename_i hz_max
            · refine ⟨none, rfl, ?_⟩
              intro admitted
              have := admitted.z_max
              norm_num at this
              omega
            · have hx : 3 ≤ (component shape 0).val := by omega
              have hy : 3 ≤ (component shape 1).val := by omega
              have hz : 3 ≤ (component shape 2).val := by omega
              cases hxy : Usize.checked_mul (component shape 0) (component shape 1) with
              | none =>
                refine ⟨none, rfl, ?_⟩
                intro admitted
                have overflow := checked_mul_none _ _ hxy
                have partial_bound : (component shape 0).val * (component shape 1).val ≤
                    3 * ((component shape 0).val * (component shape 1).val *
                      (component shape 2).val) := by nlinarith
                have := admitted.count_safe
                omega
              | some xy =>
                have xy_value := checked_mul_some _ _ _ hxy
                cases hc : Usize.checked_mul xy (component shape 2) with
                | none =>
                  refine ⟨none, by simp only [hc], ?_⟩
                  intro admitted
                  have overflow := checked_mul_none _ _ hc
                  have := admitted.count_safe
                  rw [xy_value] at overflow
                  nlinarith
                | some cells =>
                  have cells_value := checked_mul_some _ _ _ hc
                  cases hf : Usize.checked_mul cells 3#usize with
                  | none =>
                    refine ⟨none, by simp only [hc, hf], ?_⟩
                    intro admitted
                    have overflow := checked_mul_none _ _ hf
                    have := admitted.count_safe
                    simp only [cells_value, xy_value, UScalar.ofNatCore_val_eq] at overflow
                    nlinarith
                  | some faces =>
                    have faces_value := checked_mul_some _ _ _ hf
                    let grid : Layout3 := ⟨shape, cells, faces⟩
                    have integer_admitted : AdmittedIntegerLayout grid := by
                      apply admitted_of_counts
                      · exact hx
                      · exact hy
                      · exact hz
                      · simpa only [grid, nx, ny, nz, xy_value] using cells_value
                      · simpa only [grid, UScalar.ofNatCore_val_eq, Nat.mul_comm] using faces_value
                    refine ⟨some grid, by simp only [hc, hf]; rfl, ?_⟩
                    refine ⟨?_, rfl, integer_admitted⟩
                    refine ⟨hx, ?_, hy, ?_, hz, ?_, ?_⟩
                    · norm_num
                      omega
                    · norm_num
                      omega
                    · norm_num
                      omega
                    · exact integer_admitted.count_safe

/-- Admitted shapes construct successfully with the original shape and exact
cell/face counts supplied by `AdmittedIntegerLayout`. -/
theorem layout_new_spec (shape : Triple) (admitted : ShapeAdmitted shape) :
    ∃ grid : Layout3, Layout3.new shape = ok (some grid) ∧
      grid.shape = shape ∧ AdmittedIntegerLayout grid := by
  obtain ⟨result, called, outcome⟩ := layout_new_total shape
  cases result with
  | none => exact False.elim (outcome admitted)
  | some grid => exact ⟨grid, called, outcome.2⟩

/-- Inversion of an actual successful source return, including the input bounds. -/
theorem layout_new_success_inv (shape : Triple) (grid : Layout3)
    (called : Layout3.new shape = ok (some grid)) :
    ShapeAdmitted shape ∧ grid.shape = shape ∧ AdmittedIntegerLayout grid := by
  obtain ⟨result, run, outcome⟩ := layout_new_total shape
  have same : result = some grid := Result.ok.inj (run.symm.trans called)
  simpa only [same, ConstructorOutcome] using outcome

/-- A shape outside the admission predicate returns ordinary `None`. -/
theorem layout_new_refuses (shape : Triple) (outside : ¬ShapeAdmitted shape) :
    Layout3.new shape = ok none := by
  obtain ⟨result, called, outcome⟩ := layout_new_total shape
  cases result with
  | none => exact called
  | some grid => exact False.elim (outside outcome.1)

/-- Ordinary refusal is exactly failure of the declared shape/word-count bounds. -/
theorem layout_new_refusal_iff (shape : Triple) :
    Layout3.new shape = ok none ↔ ¬ShapeAdmitted shape := by
  constructor
  · intro called
    obtain ⟨result, run, outcome⟩ := layout_new_total shape
    have same : result = none := Result.ok.inj (run.symm.trans called)
    simpa only [same, ConstructorOutcome] using outcome
  · exact layout_new_refuses shape

private theorem integer_layout_unique (left right : Layout3)
    (shape_same : left.shape = right.shape)
    (left_admitted : AdmittedIntegerLayout left)
    (right_admitted : AdmittedIntegerLayout right) : left = right := by
  have cells_same : left.cells = right.cells := by
    apply UScalar.eq_of_val_eq
    rw [left_admitted.cells_exact, right_admitted.cells_exact]
    simp only [nx, ny, nz, shape_same]
  have faces_same : left.faces = right.faces := by
    apply UScalar.eq_of_val_eq
    rw [left_admitted.faces_exact, right_admitted.faces_exact, cells_same]
  cases left
  cases right
  simp_all

/-- Exact success characterization, so the specification identifies the entire
returned integer layout rather than only its existence. -/
theorem layout_new_success_iff (shape : Triple) (grid : Layout3) :
    Layout3.new shape = ok (some grid) ↔
      ShapeAdmitted shape ∧ grid.shape = shape ∧ AdmittedIntegerLayout grid := by
  constructor
  · exact layout_new_success_inv shape grid
  · rintro ⟨admitted, shape_same, integer_admitted⟩
    obtain ⟨built, called, built_shape, built_admitted⟩ := layout_new_spec shape admitted
    have same : built = grid := integer_layout_unique built grid
      (built_shape.trans shape_same.symm) built_admitted integer_admitted
    simpa only [same] using called

/-- Invalid axes are refused before multiplication; both endpoints of each
closed admission interval are represented explicitly. -/
theorem layout_new_invalid_shape (shape : Triple)
    (outside : (component shape 0).val < 3 ∨ 2 ^ 53 < (component shape 0).val ∨
      (component shape 1).val < 3 ∨ 2 ^ 53 < (component shape 1).val ∨
      (component shape 2).val < 3 ∨ 2 ^ 53 < (component shape 2).val) :
    Layout3.new shape = ok none := by
  apply layout_new_refuses
  intro admitted
  have := admitted.x_min
  have := admitted.x_max
  have := admitted.y_min
  have := admitted.y_max
  have := admitted.z_min
  have := admitted.z_max
  omega

/-- The full face count exceeding the machine word is ordinary refusal. This
includes overflow at either prefix multiplication as well as the final factor. -/
theorem layout_new_product_overflow (shape : Triple)
    (overflow : Usize.max < 3 * ((component shape 0).val *
      (component shape 1).val * (component shape 2).val)) :
    Layout3.new shape = ok none := by
  apply layout_new_refuses
  intro admitted
  have := admitted.count_safe
  omega

/-- The noncubic layout used by the existing indexing proofs is an actual
successful production-constructor result. -/
theorem noncubic_layout_constructed :
    Layout3.new noncubicLayout.shape = ok (some noncubicLayout) := by
  apply (layout_new_success_iff _ _).mpr
  refine ⟨?_, rfl, noncubic_layout_admitted⟩
  constructor
  all_goals norm_num [noncubicLayout, component, Std.Array.make]
  simpa [nx, ny, nz, noncubicLayout, component, Std.Array.make] using
    noncubic_layout_admitted.count_safe

/-- Concrete composition: construction of [3,4,5] and encoding [2,3,4] returns
cell 59 of the exact 60-cell layout. -/
theorem noncubic_constructor_to_indexing :
    ∃ grid : Layout3,
      Layout3.new (Std.Array.make 3#usize [3#usize, 4#usize, 5#usize]) = ok (some grid) ∧
      grid.cells.val = 60 ∧ grid.faces.val = 180 ∧
      Layout3.cell_index grid (Std.Array.make 3#usize [2#usize, 3#usize, 4#usize]) =
        ok (some 59#usize) := by
  let coordinates : Triple := Std.Array.make 3#usize [2#usize, 3#usize, 4#usize]
  have inside : CoordinatesInRange noncubicLayout coordinates := by
    norm_num [CoordinatesInRange, noncubicLayout, coordinates, nx, ny, nz,
      component, Std.Array.make]
  obtain ⟨cell, called, value, _⟩ :=
    cell_index_spec noncubicLayout noncubic_layout_admitted coordinates inside
  have cell_value : cell.val = 59 := by
    simpa [encode, noncubicLayout, coordinates, nx, ny, component, Std.Array.make] using value
  have same : cell = 59#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [UScalar.ofNatCore_val_eq] using cell_value
  refine ⟨noncubicLayout, noncubic_layout_constructed, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simpa only [same, coordinates] using called

/-- info: 'Navier.Grid3.max_exact_axis_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.max_exact_axis_count_spec

/-- info: 'Navier.Grid3.layout_new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_total

/-- info: 'Navier.Grid3.layout_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_spec

/-- info: 'Navier.Grid3.layout_new_success_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_success_inv

/-- info: 'Navier.Grid3.layout_new_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_refuses

/-- info: 'Navier.Grid3.layout_new_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_refusal_iff

/-- info: 'Navier.Grid3.layout_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_success_iff

/-- info: 'Navier.Grid3.layout_new_invalid_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_invalid_shape

/-- info: 'Navier.Grid3.layout_new_product_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.layout_new_product_overflow

/-- info: 'Navier.Grid3.noncubic_layout_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.noncubic_layout_constructed

/-- info: 'Navier.Grid3.noncubic_constructor_to_indexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.noncubic_constructor_to_indexing

end Navier.Grid3
