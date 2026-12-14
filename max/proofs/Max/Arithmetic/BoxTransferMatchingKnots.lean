import Max.Arithmetic.BoxTransferConstructor

/-! Exact equality of the registered knot lists and the unit grids used on overflow. -/

namespace Max.BoxTransferConstructor

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferAssembly Max.BoxTransferWidth

set_option autoImplicit false

private def EqualFrom (c f : Slice U16) (i : Nat) : Prop :=
  ∀ k, i ≤ k → k < c.length → tick c k = tick f k

open scoped Classical in
private theorem same_knots_loop_execution (c f : Slice U16) (i : Usize)
    (lengths : c.length = f.length) :
    same_knots_loop c f i = ok (if EqualFrom c f i.val then true else false) := by
  classical
  by_cases active : i.val < c.length
  · have fieldBound : i.val < f.length := lengths ▸ active
    have cRead := index_read c i active
    have fRead := index_read f i fieldBound
    by_cases agrees : c.val[i.val] = f.val[i.val]
    · obtain ⟨j, jRun, jVal⟩ := successor i active c.length_ineq
      have current : tick c i.val = tick f i.val := by
        rw [← tick_get c i active, ← tick_get f i fieldBound, agrees]
      have remaining : EqualFrom c f i.val ↔ EqualFrom c f j.val := by
        constructor
        · intro h k lower bound
          exact h k (by omega) bound
        · intro h k lower bound
          by_cases atIndex : k = i.val
          · simpa only [atIndex] using current
          · exact h k (by omega) bound
      have step : same_knots_loop.body c f i = ok (cont j) := by
        simp [same_knots_loop.body, active, cRead, fRead, agrees, jRun]
      change loop _ i = _
      rw [loop.eq_1, step]
      simpa only [same_knots_loop, remaining] using same_knots_loop_execution c f j lengths
    · have different : tick c i.val ≠ tick f i.val := by
        rw [← tick_get c i active, ← tick_get f i fieldBound]
        exact fun h => agrees (UScalar.eq_of_val_eq h)
      have noRest : ¬ EqualFrom c f i.val := fun h => different (h i.val le_rfl active)
      change loop _ i = _
      rw [loop.eq_1]
      have unequal : c.val[i.val].val ≠ f.val[i.val].val := fun h => agrees (UScalar.eq_of_val_eq h)
      simp [same_knots_loop.body, active, cRead, fRead, unequal, noRest]
  · have all : EqualFrom c f i.val := by intro k low bound; omega
    change loop _ i = _
    rw [loop.eq_1]
    simp [same_knots_loop.body, active, all]
termination_by c.length - i.val
decreasing_by omega

/-- The actual comparison tests every tick and the length. -/
theorem same_knots_execution (c f : Slice U16) :
    same_knots c f = ok (decide (c = f)) := by
  classical
  by_cases lengths : c.length = f.length
  · have lenEq : Slice.len c = Slice.len f := UScalar.eq_of_val_eq lengths
    have all : EqualFrom c f 0 ↔ c = f := by
      refine ⟨fun h => Slice.ext_getElem lengths ?_, ?_⟩
      · intro i hc hf
        apply UScalar.eq_of_val_eq
        change c.val[i].val = f.val[i].val
        simpa [tick, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hf] using
          h i (Nat.zero_le _) hc
      · rintro rfl k _ _
        rfl
    have result := same_knots_loop_execution c f 0#usize lengths
    change same_knots_loop c f 0#usize = ok (if EqualFrom c f 0 then true else false) at result
    calc
      same_knots c f = same_knots_loop c f 0#usize := by simp [same_knots, lenEq]
      _ = ok (if EqualFrom c f 0 then true else false) := result
      _ = ok (decide (c = f)) := by rw [all]; split <;> simp_all
  · have lenNe : Slice.len c ≠ Slice.len f := fun h => lengths (congrArg UScalar.val h)
    have ne : c ≠ f := fun h => lengths (h ▸ rfl)
    simp [same_knots, lenNe, ne]

/-- The three comparisons that guard the reduced registration. -/
def Matching (x y z : AxisInput) : Prop :=
  x.conductor = x.field ∧ y.conductor = y.field ∧ z.conductor = z.field

instance (x y z : AxisInput) : Decidable (Matching x y z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem table_length : BoxTransfer.matching_grid.TICKS.val.length = 64 :=
  BoxTransfer.matching_grid.TICKS.property

/-- The exact prefix returned by indexing the native table of 64 unit ticks. -/
def unitGrid (length : Usize) : Slice U16 :=
  ⟨BoxTransfer.matching_grid.TICKS.val.take length.val, by
    simp only [List.length_take]
    exact (min_le_left ..).trans (by scalar_tac)⟩

theorem unit_length (n : Usize) (bound : n.val ≤ 64) : (unitGrid n).length = n.val := by
  change (BoxTransfer.matching_grid.TICKS.val.take n.val).length = n.val
  rw [List.length_take]
  rw [table_length, min_eq_left bound]

private theorem unit_prefix (n : Usize) (bound : n.val ≤ 64) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U16))
      BoxTransfer.matching_grid.TICKS { «end» := n } = ok (unitGrid n) := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n }
    (Array.to_slice BoxTransfer.matching_grid.TICKS) = _
  obtain ⟨out, ran, val, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := n } (Array.to_slice BoxTransfer.matching_grid.TICKS)
      (by change n.val ≤ BoxTransfer.matching_grid.TICKS.val.length; rwa [table_length]))
  have eq : out = unitGrid n := by
    apply Subtype.ext
    simpa [unitGrid, List.slice] using val
  simpa only [eq] using ran

theorem unit_tick (n : Usize) (bound : n.val ≤ 64) {i : Nat} (inside : i < n.val) :
    tick (unitGrid n) i = i := by
  have length : i < (unitGrid n).length := (unit_length n bound).symm ▸ inside
  have inTable : i < BoxTransfer.matching_grid.TICKS.val.length := by
    rw [table_length]; exact inside.trans_le bound
  have listed : BoxTransfer.matching_grid.TICKS.val.map UScalar.val = List.range 64 := by
    rw [BoxTransfer.matching_grid.TICKS.eq_1]
    decide
  have entry := congrArg (fun l : List Nat => l[i]?) listed
  simp only [List.getElem?_map, List.getElem?_eq_getElem inTable, Option.map_some,
    List.getElem?_range (inside.trans_le bound)] at entry
  unfold tick
  rw [List.getElem?_eq_getElem length]
  simpa only [Option.getD_some, unitGrid, List.getElem_take] using Option.some.inj entry

theorem unit_valid (n : Usize) (size : 2 ≤ n.val ∧ n.val ≤ 64) : ValidGrid (unitGrid n) := by
  have bound := size.2
  have top := unit_length n bound
  refine ⟨top.symm ▸ size, ?_⟩
  intro i inside
  rw [top] at inside
  rw [unit_tick n bound (by omega : i < n.val), unit_tick n bound inside]
  omega

theorem unit_width (n : Usize) (size : 2 ≤ n.val ∧ n.val ≤ 64) : widthLCM (unitGrid n) = 1 := by
  apply Nat.dvd_one.mp
  apply (widthLCM_dvd_iff _ _).mpr
  intro i inside
  rw [unit_length n size.2] at inside
  rw [unit_tick n size.2 inside, unit_tick n size.2 (by omega)]
  simp

def canonicalAxis (a : AxisInput) : AxisInput :=
  let unit := unitGrid (Slice.len a.conductor)
  ⟨unit, unit⟩

theorem canonical_admitted (a : AxisInput) (h : Admitted a) : Admitted (canonicalAxis a) := by
  have valid := unit_valid (Slice.len a.conductor) h.conductor.size
  exact ⟨valid, valid, rfl, rfl⟩

theorem canonical_scale (a : AxisInput) (h : Admitted a) : (canonicalAxis a).scale = 2 := by
  change 2 * widthLCM (unitGrid (Slice.len a.conductor)) *
      widthLCM (unitGrid (Slice.len a.conductor)) = 2
  rw [unit_width (Slice.len a.conductor) h.conductor.size]

theorem matching_grid_execution (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) :
    BoxTransfer.matching_grid allocation (Slice.len x.conductor) (Slice.len y.conductor)
      (Slice.len z.conductor) = widthRun allocation (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) := by
  simp only [BoxTransfer.matching_grid, unit_prefix (Slice.len x.conductor) hx.conductor.size.2, unit_prefix (Slice.len y.conductor) hy.conductor.size.2,
    unit_prefix (Slice.len z.conductor) hz.conductor.size.2, bind_tc_ok]
  rfl

end Max.BoxTransferConstructor
