import Max.Generated.HeatDispatchSource.Funs

/-! The public port scan uses the original order and ignores both encodings of
numerical zero. -/

namespace Max.HeatDispatch

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open MaxHeatDispatchSource.heat

set_option autoImplicit false

def AllZeroPorts (ports : Slice U64) : Prop :=
  ∀ cell : Fin ports.length, valueUnits ports.val[cell.val] = 0

/-- All scanned entries before the reported index are numerical zeros. -/
def FirstNonzeroFrom (ports : Slice U64) (start : Nat) : Option Usize → Prop
  | none => ∀ cell : Fin ports.length, start ≤ cell.val → valueUnits ports.val[cell.val] = 0
  | some found =>
    ∃ bound : found.val < ports.length,
      start ≤ found.val ∧ valueUnits ports.val[found.val] ≠ 0 ∧
      ∀ cell : Fin ports.length, start ≤ cell.val → cell.val < found.val →
        valueUnits ports.val[cell.val] = 0

theorem dispatch_nonzero_value (word : U64) :
    dispatch_nonzero word = ok (decide (valueUnits word ≠ 0)) := by
  simp [dispatch_nonzero, valueUnits_zero_iff]

private theorem read_port (ports : Slice U64) (cell : Usize) (bound : cell.val < ports.length) :
    Slice.index_usize ports cell = ok ports.val[cell.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem scan_loop (ports : Slice U64) (cell : Usize) :
    ∃ returned, first_nonzero_port_loop ports cell = ok returned ∧
      FirstNonzeroFrom ports cell.val returned := by
  by_cases bound : cell.val < ports.length
  · have branch : cell < Slice.len ports := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using bound
    have read := read_port ports cell bound
    by_cases zero : valueUnits ports.val[cell.val] = 0
    · have advance : ∃ next : Usize, cell + 1#usize = ok next ∧ next.val = cell.val + 1 := by
        apply spec_imp_exists
        apply Usize.add_spec
        change cell.val + 1 ≤ Usize.max
        have lengthBound : ports.length ≤ Usize.max := ports.length_ineq
        omega
      obtain ⟨next, step, nextVal⟩ := advance
      have test : dispatch_nonzero ports.val[cell.val] = ok false := by
        simp [dispatch_nonzero_value, zero]
      have body : first_nonzero_port_loop.body ports cell = ok (cont next) := by
        obtain ⟨word, hit, compared⟩ : ∃ word, Slice.index_usize ports cell = ok word ∧
            dispatch_nonzero word = ok false := ⟨_, read, test⟩
        simp only [first_nonzero_port_loop.body, branch, if_true, hit, bind_tc_ok, compared,
          Bool.false_eq_true, if_false, step]
      obtain ⟨returned, executed, valid⟩ := scan_loop ports next
      refine ⟨returned, ?_, ?_⟩
      · change loop _ _ = _
        rw [loop.eq_1]
        simpa only [first_nonzero_port_loop, body, bind_tc_ok] using executed
      · have earlier (i : Fin ports.length) (inRange : cell.val ≤ i.val)
            (rest : next.val ≤ i.val → valueUnits ports.val[i.val] = 0) :
            valueUnits ports.val[i.val] = 0 := by
          by_cases same : i.val = cell.val
          · have sameIndex : i = ⟨cell.val, bound⟩ := Fin.ext same
            subst i
            exact zero
          · exact rest (by omega)
        cases returned with
        | none => exact fun i accepted => earlier i accepted (valid i)
        | some found =>
          obtain ⟨validIndex, after, nonzero, previous⟩ := valid
          exact ⟨validIndex, by omega, nonzero,
            fun i accepted before => earlier i accepted (fun later => previous i later before)⟩
    · have test : dispatch_nonzero ports.val[cell.val] = ok true := by
        simp [dispatch_nonzero_value, zero]
      have body : first_nonzero_port_loop.body ports cell = ok (done (some cell)) := by
        obtain ⟨word, hit, compared⟩ : ∃ word, Slice.index_usize ports cell = ok word ∧
            dispatch_nonzero word = ok true := ⟨_, read, test⟩
        simp only [first_nonzero_port_loop.body, branch, if_true, hit, bind_tc_ok, compared]
      refine ⟨some cell, ?_, bound, le_rfl, zero, fun _ after before => ?_⟩
      · change loop _ _ = _
        rw [loop.eq_1, body]
      · omega
  · have branch : ¬ cell < Slice.len ports := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using bound
    refine ⟨none, ?_, fun i after => ?_⟩
    · change loop _ _ = _
      rw [loop.eq_1]
      simp [first_nonzero_port_loop.body, branch]
    · have := i.isLt
      omega
termination_by ports.length - cell.val
decreasing_by omega

theorem first_nonzero_port_execution (ports : Slice U64) :
    ∃ returned, first_nonzero_port ports = ok returned ∧ FirstNonzeroFrom ports 0 returned := by
  obtain ⟨returned, ran, valid⟩ := scan_loop ports 0#usize
  exact ⟨returned, ran, valid⟩

theorem first_nonzero_port_report {ports : Slice U64} {returned : Option Usize}
    (ran : first_nonzero_port ports = ok returned) : FirstNonzeroFrom ports 0 returned := by
  obtain ⟨actual, scan, valid⟩ := first_nonzero_port_execution ports
  rw [ran] at scan
  exact (Result.ok.inj scan).symm ▸ valid

theorem first_nonzero_port_none {ports : Slice U64} (ran : first_nonzero_port ports = ok none) :
    AllZeroPorts ports :=
  fun cell => first_nonzero_port_report ran cell (Nat.zero_le _)

theorem first_nonzero_port_none_iff (ports : Slice U64) :
    first_nonzero_port ports = ok none ↔ AllZeroPorts ports := by
  refine ⟨first_nonzero_port_none, ?_⟩
  intro zero
  obtain ⟨found, ran, report⟩ := first_nonzero_port_execution ports
  cases found with
  | none => exact ran
  | some cell =>
    obtain ⟨bound, _, nonzero, _⟩ := report
    exact (nonzero (zero ⟨cell.val, bound⟩)).elim

private def zeroPorts : Slice U64 :=
  (Array.make 2#usize [0#u64, 0x8000000000000000#u64]).to_slice

private def tinyPort : Slice U64 :=
  (Array.make 3#usize [0x8000000000000000#u64, 0x8000000000000001#u64, 1#u64]).to_slice

/-- Positive and negative zero both continue the scan. The negative least
subnormal is still reported before the later positive port. -/
theorem signed_zero_and_subnormal_ports :
    first_nonzero_port zeroPorts = ok none ∧ first_nonzero_port tinyPort = ok (some 1#usize) := by
  constructor
  · obtain ⟨found, ran, report⟩ := first_nonzero_port_execution zeroPorts
    cases found with
    | none => exact ran
    | some cell =>
      obtain ⟨bound, _, nonzero, _⟩ := report
      have member := List.getElem_mem (l := zeroPorts.val) bound
      have either : zeroPorts.val[cell.val] = 0#u64 ∨
          zeroPorts.val[cell.val] = 0x8000000000000000#u64 := by
        change zeroPorts.val[cell.val] ∈ [0#u64, 0x8000000000000000#u64] at member
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
      rcases either with h | h <;> rw [h] at nonzero <;> exact (nonzero rfl).elim
  · obtain ⟨found, ran, report⟩ := first_nonzero_port_execution tinyPort
    have nonzero : valueUnits tinyPort.val[1] ≠ 0 := by decide
    cases found with
    | none => exact (nonzero (report ⟨1, by decide⟩ (by decide))).elim
    | some cell =>
      obtain ⟨bound, _, reported, previous⟩ := report
      have later : ¬ 1 < cell.val := fun past => nonzero (previous ⟨1, by decide⟩ (by decide) past)
      have earlier : ¬ cell.val < 1 := by
        intro before
        have zero : cell = 0#usize := UScalar.eq_of_val_eq (by change cell.val = 0; omega)
        subst cell
        have headZero : valueUnits (0x8000000000000000#u64 : U64) = 0 := by decide
        exact reported (by simpa [tinyPort, Array.val_to_slice, Array.make] using headZero)
      have same : cell = 1#usize := UScalar.eq_of_val_eq (by change cell.val = 1; omega)
      exact same ▸ ran

end Max.HeatDispatch

/-- info: 'Max.HeatDispatch.first_nonzero_port_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatDispatch.first_nonzero_port_report
