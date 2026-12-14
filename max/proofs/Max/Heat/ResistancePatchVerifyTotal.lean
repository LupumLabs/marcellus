import Max.Heat.ResistancePatchReadout

/-! Totality of the captured coupled verifier, including witnesses that it rejects. -/

namespace Max.ResistancePatchVerifyTotal

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxResistancePatchSource.resistance_patch
open ResistancePatchAdmission ResistancePatchCircuit ResistancePatchCoupled
open ResistancePatchReadout (product i32_wide u32_wide correction_total base_bound)
open CertificateReplayArithmetic (widen_u32)

set_option autoImplicit false

variable {p : PreparedResistancePatch} {cells electrodes : Usize} {words : Slice U64}

private theorem sum_word (x y : I128) {a b : ℕ}
    (hx : x.val.natAbs ≤ a) (hy : y.val.natAbs ≤ b) (upper : a + b < 2 ^ 127) :
    ∃ z : I128, x + y = ok z := by
  have mag := ((Int.natAbs_add_le x.val y.val).trans (Nat.add_le_add hx hy)).trans_lt upper
  have bound : ((x.val + y.val).natAbs : ℤ) < 2 ^ 127 := by exact_mod_cast mag
  rw [Int.natCast_natAbs, abs_lt] at bound
  obtain ⟨z, run, _⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y) (by rw [I128.min_eq]; omega)
    (by rw [I128.max_eq]; omega))
  exact ⟨z, run⟩

private theorem conductance_mag (h : Admitted p cells electrodes words) (g : I128)
    (hg : g.val = conductanceScale p) : g.val.natAbs ≤ 2 ^ 31 := by
  rw [hg, conductanceScale, Int.natAbs_pow]
  exact Nat.pow_le_pow_right (by decide) h.fraction_bits

private theorem next_slot (w : ResistancePatchWitness) (i : Usize) (hi : i.val < w.edits.length) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have cap : w.edits.length ≤ Usize.max := w.edits.length_ineq
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem scan_total {α : Type} (n : ℕ) (body : Usize → Result (ControlFlow Usize α))
    (step : ∀ i : Usize, i.val < n → ∃ flow, body i = ok flow ∧
      match flow with | cont j => j.val = i.val + 1 | done _ => True)
    (endStep : ∀ i : Usize, n ≤ i.val → ∃ x, body i = ok (done x)) :
    ∃ x, loop body 0#usize = ok x := by
  have execution : loop body 0#usize ⦃ _ => True ⦄ := by
    apply loop.spec_decr_nat (fun i : Usize => n - i.val) (fun i => i.val ≤ n)
    · intro i inside
      by_cases more : i.val < n
      · obtain ⟨flow, run, advances⟩ := step i more
        rw [run, WP.spec_ok]
        cases flow with
        | cont j => change j.val ≤ n ∧ n - j.val < n - i.val; omega
        | done _ => trivial
      · obtain ⟨x, stopped⟩ := endStep i (Nat.le_of_not_gt more)
        rw [stopped, WP.spec_ok]
        trivial
    · exact Nat.zero_le _
  obtain ⟨x, ran, _⟩ := spec_imp_exists execution
  exact ⟨x, ran⟩

private theorem check_edits_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (g : I128) (hg : g.val = conductanceScale p) :
    ∃ verdict, kernel.check_edits p w.edits g (UScalar.hcast .I128 w.resistance_denominator) = ok verdict := by
  let d := UScalar.hcast .I128 w.resistance_denominator
  let body := kernel.check_edits_loop.body p.load.conductance_numerators p.units.face_ids w.edits g d
  obtain ⟨gd, gdRun, gdMag⟩ := product g d (conductance_mag h g hg)
    (u32_wide w.resistance_denominator) (by decide)
  apply scan_total w.edits.length body
  · intro i hi
    let j : Fin p.units.face_ids.length := ⟨i.val, shape ▸ hi⟩
    let e := editAt w i.val
    have readEdit : w.edits.index_usize i = ok e := read_word _ _ _ hi
    have readFace : p.units.face_ids.index_usize i = ok (unitFace p j) := read_word _ _ _ j.isLt
    by_cases same : e.face = unitFace p j
    · have inG : e.face.val < p.load.conductance_numerators.length := by
        rw [h.conductance_shape, same]
        exact h.unit_face j
      let weight := u32At p.load.conductance_numerators e.face.val
      have readG : p.load.conductance_numerators.index_usize e.face = ok weight := read_word _ _ _ inG
      obtain ⟨dw, dwRun, dwMag⟩ := product _ _ (i32_wide e.resistance_delta) (u32_wide weight) (by decide)
      obtain ⟨margin, marginRun⟩ := sum_word gd dw gdMag dwMag (by decide)
      by_cases refused : margin ≤ 0#i128
      · refine ⟨done (.Err (.NonpositiveResistance i)), ?_, trivial⟩
        simp only [body, kernel.check_edits_loop.body, UScalar.lt_equiv, Slice.len_val, hi, if_true,
          readEdit, readFace, bind_tc_ok, bne_iff_ne, if_neg (not_ne_iff.mpr same),
          readG, gdRun, lift, dwRun, marginRun, if_pos refused]
      · obtain ⟨next, inc, val⟩ := next_slot w i hi
        refine ⟨cont next, ?_, val⟩
        simp only [body, kernel.check_edits_loop.body, UScalar.lt_equiv, Slice.len_val, hi, if_true,
          readEdit, readFace, bind_tc_ok, bne_iff_ne, if_neg (not_ne_iff.mpr same),
          readG, gdRun, lift, dwRun, marginRun, if_neg refused, inc]
    · refine ⟨done (.Err (.EditFace i)), ?_, trivial⟩
      simp only [body, kernel.check_edits_loop.body, UScalar.lt_equiv, Slice.len_val, hi, if_true,
        readEdit, readFace, bind_tc_ok, bne_iff_ne, if_pos same]
  · intro i past
    exact ⟨.Ok (), by simp [body, kernel.check_edits_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr past]⟩

/-- Every reached coupled row terminates. In particular even an incorrect current can combine the
largest first term (at most 2^126) with a correction of magnitude at most 2^124 inside i128. -/
theorem coupled_row_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (i : Usize) (hi : i.val < w.edits.length)
    (inside : (editAt w i.val).face.val < p.faces.length) :
    ∃ matched, kernel.coupled_row_matches p w i = ok matched := by
  let e := editAt w i.val
  have read : w.edits.index_usize i = ok e := read_word _ _ _ hi
  obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
  obtain ⟨xd, mulD, xdMag⟩ := product _ _ (i32_wide e.current) (u32_wide w.resistance_denominator) (by decide)
  obtain ⟨xdg, mulG, xdgMag⟩ := product xd g xdMag (conductance_mag h g gVal) (by decide)
  obtain ⟨xdgv, mulV, xdgvMag⟩ := product xdg _ xdgMag (u32_wide p.load.voltage_denominator) (by decide)
  obtain ⟨corr, corrRun, corrMag⟩ := correction_total h w shape e.face inside
  obtain ⟨lhs, added⟩ := sum_word xdgv corr xdgvMag corrMag (by decide)
  obtain ⟨b, bRun, bVal⟩ := base_current_numerator_spec h e.face inside
  obtain ⟨bd, rhsD, bdMag⟩ := product b _ (bVal ▸ base_bound h ⟨_, inside⟩)
    (u32_wide w.resistance_denominator) (by decide)
  obtain ⟨rhs, rhsX, _⟩ := product bd _ bdMag (u32_wide w.current_denominator) (by decide)
  refine ⟨decide (lhs = rhs), ?_⟩
  simp [kernel.coupled_row_matches, read, gRun, lift, mulD, mulG, mulV, corrRun, added, bRun, rhsD, rhsX]

private theorem check_equations_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length)
    (ids : ∀ j : Fin p.units.face_ids.length, (editAt w j.val).face = unitFace p j) :
    ∃ verdict, kernel.check_equations p w = ok verdict := by
  let body := kernel.check_equations_loop.body p.faces p.load.conductance_fraction_bits
    p.load.conductance_numerators p.load.voltage_denominator p.load.base_potential p.load.electrode_potential
    p.load.motional_voltage p.load.port_inflow p.units.face_ids p.units.potential_deltas w.edits
    w.resistance_denominator w.current_denominator
  apply scan_total w.edits.length body
  · intro i hi
    let j : Fin p.units.face_ids.length := ⟨i.val, shape ▸ hi⟩
    have inside : (editAt w i.val).face.val < p.faces.length := by rw [ids j]; exact h.unit_face j
    obtain ⟨b, row⟩ := coupled_row_total h w shape i hi inside
    cases b with
    | true =>
      obtain ⟨next, inc, val⟩ := next_slot w i hi
      refine ⟨cont next, ?_, val⟩
      simp [body, kernel.check_equations_loop.body, UScalar.lt_equiv, hi, row, inc]
    | false =>
      refine ⟨done (.Err (.Coupling i)), ?_, trivial⟩
      simp [body, kernel.check_equations_loop.body, UScalar.lt_equiv, hi, row]
  · intro i past
    exact ⟨.Ok (), by simp [body, kernel.check_equations_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr past]⟩

/-- The verifier always returns its typed success or refusal for every witness on an admitted preparation. -/
theorem verify_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness) :
    ∃ verdict, kernel.verify p w = ok verdict := by
  by_cases shape : w.edits.len = p.units.face_ids.len
  · have sizes : w.edits.length = p.units.face_ids.length := congrArg UScalar.val shape
    by_cases d0 : w.resistance_denominator = 0#u32
    · exact ⟨.Err .WitnessScale, by simp [kernel.verify, shape, d0]⟩
    · by_cases x0 : w.current_denominator = 0#u32
      · exact ⟨.Err .WitnessScale, by simp [kernel.verify, shape, d0, x0]⟩
      · obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
        obtain ⟨first, editsRun⟩ := check_edits_total h w sizes g gVal
        cases first with
        | Err err => exact ⟨.Err err, by simp [kernel.verify, shape, d0, x0, gRun, lift, editsRun]⟩
        | Ok u =>
          have ids := check_edits_faces h w sizes g _ gVal (widen_u32 _) editsRun
          obtain ⟨out, scan⟩ := check_equations_total h w sizes ids
          exact ⟨out, by simp [kernel.verify, shape, d0, x0, gRun, lift, editsRun, scan]⟩
  · exact ⟨.Err .WitnessShape, by simp [kernel.verify, shape]⟩

/-- The public verifier returns a typed witness or a typed refusal on every admitted preparation. -/
theorem public_verify_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness) :
    ∃ verdict, p.verify w = ok verdict := by
  obtain ⟨result, ran⟩ := verify_total h w
  cases result with
  | Err err => exact ⟨.Err err, by simp [PreparedResistancePatch.verify, ran]⟩
  | Ok u => exact ⟨.Ok ⟨p, w⟩, by simp [PreparedResistancePatch.verify, ran]⟩

end Max.ResistancePatchVerifyTotal

/-- info: 'Max.ResistancePatchVerifyTotal.verify_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchVerifyTotal.verify_total

/-- info: 'Max.ResistancePatchVerifyTotal.public_verify_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchVerifyTotal.public_verify_total
