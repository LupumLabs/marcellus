import Navier.Channel3.Indexing

/-!
Correspondence for the selected production `ChannelLayout3::new` body and its local
axis-limit initializer. Successful construction establishes the integer premise
used by the indexing proofs; refusal is an ordinary `ok none`, not an outer
Aeneas failure. The proof uses Aeneas's modeled checked multiplication and addition.
It does not establish geometry, floating arithmetic, allocation limits, or a
numerical-step contract.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

/-- Exactly the shape and integer-word bounds enforced by the constructor. -/
structure ShapeAdmitted (shape : Triple) : Prop where
  x_min : 3 ≤ (component shape 0).val
  x_max : (component shape 0).val ≤ 2 ^ 53
  y_min : 1 ≤ (component shape 1).val
  y_max : (component shape 1).val ≤ 2 ^ 53
  z_min : 3 ≤ (component shape 2).val
  z_max : (component shape 2).val ≤ 2 ^ 53
  count_safe : (component shape 0).val * (component shape 1).val * (component shape 2).val +
    (component shape 0).val * ((component shape 1).val - 1) * (component shape 2).val +
    (component shape 0).val * (component shape 1).val * (component shape 2).val ≤ Usize.max

/-- The extracted local constant succeeds and is exactly the Rust axis limit. -/
theorem max_exact_axis_count_spec :
    ChannelLayout3.new.MAX_EXACT_AXIS_COUNT = ok (9007199254740992#u128) := by
  unfold ChannelLayout3.new.MAX_EXACT_AXIS_COUNT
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

theorem checked_mul_some (left right product : Usize)
    (called : Usize.checked_mul left right = some product) :
    product.val = left.val * right.val := by
  have spec := Usize.checked_mul_bv_spec left right
  rw [called] at spec
  exact spec.2.1

theorem checked_mul_none (left right : Usize)
    (called : Usize.checked_mul left right = none) :
    Usize.max < left.val * right.val := by
  have spec := Usize.checked_mul_bv_spec left right
  simpa only [called] using spec


private theorem checked_add_some (left right total : Usize)
    (called : Usize.checked_add left right = some total) :
    total.val = left.val + right.val := by
  have spec := Usize.checked_add_bv_spec left right
  rw [called] at spec
  exact spec.2.1

private theorem checked_add_none (left right : Usize)
    (called : Usize.checked_add left right = none) :
    Usize.max < left.val + right.val := by
  have spec := Usize.checked_add_bv_spec left right
  simpa only [called] using spec

/-- Logical classification of the actual result, with no executable substitute. -/
def ConstructorOutcome (shape : Triple) (result : Option ChannelLayout3) : Prop :=
  match result with
  | none => ¬ShapeAdmitted shape
  | some grid => ShapeAdmitted shape ∧ grid.shape = shape ∧ AdmittedIntegerLayout grid

/-- The constructor is total: every shape returns an exact admitted layout or an
ordinary refusal, and never an outer failure. -/
theorem layout_new_total (shape : Triple) :
    ∃ result : Option ChannelLayout3,
      ChannelLayout3.new shape = ok result ∧ ConstructorOutcome shape result := by
  simp only [ChannelLayout3.new,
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
              have hy : 1 ≤ (component shape 1).val := by omega
              have hz : 3 ≤ (component shape 2).val := by omega
              obtain ⟨rows, sub_rows, rows_spec⟩ := spec_imp_exists
                (Usize.sub_spec (x := component shape 1) (y := 1#usize) (by scalar_tac))
              have rows_value : rows.val = (component shape 1).val - 1 := by
                simpa only [UScalar.ofNatCore_val_eq] using rows_spec.1
              simp only [sub_rows, bind_tc_ok]
              cases hxy : Usize.checked_mul (component shape 0) (component shape 1) with
              | none =>
                refine ⟨none, rfl, ?_⟩
                intro admitted
                have overflow := checked_mul_none _ _ hxy
                have := admitted.count_safe
                have part : (component shape 0).val * (component shape 1).val ≤
                    (component shape 0).val * (component shape 1).val * (component shape 2).val :=
                  Nat.le_mul_of_pos_right _ (by omega)
                omega
              | some xy =>
                have xy_value := checked_mul_some _ _ _ hxy
                cases hc : Usize.checked_mul xy (component shape 2) with
                | none =>
                  refine ⟨none, by simp only [hc], ?_⟩
                  intro admitted
                  have overflow := checked_mul_none _ _ hc
                  rw [xy_value] at overflow
                  have := admitted.count_safe
                  omega
                | some cells =>
                  have cells_value := checked_mul_some _ _ _ hc
                  cases hxv : Usize.checked_mul (component shape 0) rows with
                  | none =>
                    refine ⟨none, by simp only [hc], ?_⟩
                    intro admitted
                    have overflow := checked_mul_none _ _ hxv
                    rw [rows_value] at overflow
                    have bound : (component shape 0).val * ((component shape 1).val - 1) ≤
                        (component shape 0).val * ((component shape 1).val - 1) * (component shape 2).val :=
                      Nat.le_mul_of_pos_right _ (by omega)
                    have := admitted.count_safe
                    omega
                  | some xv =>
                    have xv_value := checked_mul_some _ _ _ hxv
                    cases hv : Usize.checked_mul xv (component shape 2) with
                    | none =>
                      refine ⟨none, by simp only [hc, hv], ?_⟩
                      intro admitted
                      have overflow := checked_mul_none _ _ hv
                      rw [xv_value, rows_value] at overflow
                      have := admitted.count_safe
                      omega
                    | some normal =>
                      have normal_value := checked_mul_some _ _ _ hv
                      cases hcv : Usize.checked_add cells normal with
                      | none =>
                        refine ⟨none, by simp only [hc, hv, hcv], ?_⟩
                        intro admitted
                        have overflow := checked_add_none _ _ hcv
                        rw [cells_value, xy_value, normal_value, xv_value, rows_value] at overflow
                        have := admitted.count_safe
                        omega
                      | some combined =>
                        have combined_value := checked_add_some _ _ _ hcv
                        cases hf : Usize.checked_add combined cells with
                        | none =>
                          refine ⟨none, by simp only [hc, hv, hcv, hf], ?_⟩
                          intro admitted
                          have overflow := checked_add_none _ _ hf
                          rw [combined_value, cells_value, xy_value, normal_value, xv_value, rows_value] at overflow
                          exact False.elim (Nat.not_lt_of_ge admitted.count_safe overflow)
                        | some faces =>
                          have faces_value := checked_add_some _ _ _ hf
                          let grid : ChannelLayout3 := ⟨shape, cells, normal, faces⟩
                          have integer_admitted : AdmittedIntegerLayout grid := by
                            apply admitted_of_counts
                            · exact hx
                            · exact hy
                            · exact hz
                            · simpa only [grid, nx, ny, nz, xy_value] using cells_value
                            · simpa only [grid, nx, ny, nz, xv_value, rows_value] using normal_value
                            · simpa only [grid, combined_value] using faces_value
                          refine ⟨some grid, by simp only [hc, hv, hcv, hf]; rfl, ?_⟩
                          refine ⟨?_, rfl, integer_admitted⟩
                          refine ⟨hx, ?_, hy, ?_, hz, ?_, ?_⟩
                          · norm_num
                            omega
                          · norm_num
                            omega
                          · norm_num
                            omega
                          · have bound : faces.val ≤ Usize.max := by scalar_tac
                            simpa only [faces_value, combined_value, cells_value, xy_value,
                              normal_value, xv_value, rows_value] using bound

/-- Admitted shapes construct successfully with the original shape and exact
cell/face counts supplied by `AdmittedIntegerLayout`. -/
theorem layout_new_spec (shape : Triple) (admitted : ShapeAdmitted shape) :
    ∃ grid : ChannelLayout3, ChannelLayout3.new shape = ok (some grid) ∧
      grid.shape = shape ∧ AdmittedIntegerLayout grid := by
  obtain ⟨result, called, outcome⟩ := layout_new_total shape
  cases result with
  | none => exact False.elim (outcome admitted)
  | some grid => exact ⟨grid, called, outcome.2⟩

/-- Inversion of an actual successful source return, including the input bounds. -/
theorem layout_new_success_inv (shape : Triple) (grid : ChannelLayout3)
    (called : ChannelLayout3.new shape = ok (some grid)) :
    ShapeAdmitted shape ∧ grid.shape = shape ∧ AdmittedIntegerLayout grid := by
  obtain ⟨result, run, outcome⟩ := layout_new_total shape
  have same : result = some grid := Result.ok.inj (run.symm.trans called)
  simpa only [same, ConstructorOutcome] using outcome

/-- A shape outside the admission predicate returns ordinary `None`. -/
theorem layout_new_refuses (shape : Triple) (outside : ¬ShapeAdmitted shape) :
    ChannelLayout3.new shape = ok none := by
  obtain ⟨result, called, outcome⟩ := layout_new_total shape
  cases result with
  | none => exact called
  | some grid => exact False.elim (outside outcome.1)

/-- Ordinary refusal is exactly failure of the declared shape/word-count bounds. -/
theorem layout_new_refusal_iff (shape : Triple) :
    ChannelLayout3.new shape = ok none ↔ ¬ShapeAdmitted shape := by
  constructor
  · intro called
    obtain ⟨result, run, outcome⟩ := layout_new_total shape
    have same : result = none := Result.ok.inj (run.symm.trans called)
    simpa only [same, ConstructorOutcome] using outcome
  · exact layout_new_refuses shape


/-- Counts and shape uniquely determine the actual admitted source record. -/
theorem integer_layout_unique (first second : ChannelLayout3)
    (left : AdmittedIntegerLayout first) (right : AdmittedIntegerLayout second)
    (shape : first.shape = second.shape) : first = second := by
  have cells : first.cells = second.cells := by
    apply UScalar.eq_of_val_eq
    rw [left.cells_exact, right.cells_exact]
    simp only [nx, ny, nz, shape]
  have normal : first.normal_faces = second.normal_faces := by
    apply UScalar.eq_of_val_eq
    rw [left.normal_exact, right.normal_exact]
    simp only [nx, ny, nz, shape]
  have faces : first.faces = second.faces := by
    apply UScalar.eq_of_val_eq
    rw [left.faces_exact, right.faces_exact, cells, normal]
  cases first; cases second
  simp_all only

theorem layout_constructed (grid : ChannelLayout3) (integer : AdmittedIntegerLayout grid)
    (shape : ShapeAdmitted grid.shape) : ChannelLayout3.new grid.shape = ok (some grid) := by
  obtain ⟨returned, source, same_shape, admitted⟩ := layout_new_spec grid.shape shape
  rw [integer_layout_unique returned grid admitted integer same_shape] at source
  exact source

end Navier.Channel3
