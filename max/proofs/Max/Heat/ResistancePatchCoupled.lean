import Max.Heat.ResistancePatchCircuit
import Max.Frontiers.CertificateReplayArithmetic
import Max.Heat.SteadyResistancePatch

/-! Exact integer rows and full-field reconstruction for the captured sparse resistance verifier. -/

namespace Max.ResistancePatchCoupled

open CurrentCertificate (Circuit)
open SteadyResistanceUpdate (resistance unitResponse)
open SteadyResistancePatch (Patch)
open scoped BigOperators

set_option autoImplicit false

/-- All three numerators in a correction use their own common denominator. -/
private theorem reconstruction_fraction {k : Nat} (d x u : Fin k → ℤ) (b D X S : ℤ)
    (hD : 0 < D) (hX : 0 < X) (hS : 0 < S) :
    ((b * D * X - ∑ i, d i * x i * u i : ℤ) : ℚ) / ((S * D * X : ℤ) : ℚ) =
      (b : ℚ) / S - ∑ i, ((d i : ℚ) / D * ((x i : ℚ) / X)) * ((u i : ℚ) / S) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hX' : (X : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hX
  have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  push_cast
  field_simp
  simp_rw [div_eq_mul_inv _ ((D : ℚ) * X * S)]
  rw [← Finset.sum_mul]
  field_simp

/-- The coupled integer row is equivalent to its rational circuit-coordinate equation. -/
private theorem row_fraction {k : Nat} (d x u : Fin k → ℤ) (j : Fin k) (b D X S : ℤ)
    (hD : 0 < D) (hX : 0 < X) (hS : 0 < S)
    (row : x j * D * S + ∑ i, d i * x i * u i = b * D * X) :
    (x j : ℚ) / X + ∑ i, ((d i : ℚ) / D * ((x i : ℚ) / X)) * ((u i : ℚ) / S) =
      (b : ℚ) / S := by
  have eq : b * D * X - ∑ i, d i * x i * u i = x j * D * S := by omega
  have frac := reconstruction_fraction d x u b D X S hD hX hS
  rw [eq] at frac
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hX' : (X : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hX
  have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  have collapse : ((x j * D * S : ℤ) : ℚ) / ((S * D * X : ℤ) : ℚ) = (x j : ℚ) / X := by
    push_cast
    field_simp
  rw [collapse] at frac
  linarith only [frac]

private theorem positive_fraction (G g D d : ℤ) (hg : 0 < g) (hD : 0 < D)
    (h : 0 < G * D + g * d) : 0 < ((g : ℚ) / G)⁻¹ + (d : ℚ) / D := by
  have hg' : (0 : ℚ) < g := by exact_mod_cast hg
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have positive : (0 : ℚ) < G * D + g * d := by exact_mod_cast h
  rw [inv_div, div_add_div _ _ (ne_of_gt hg') (ne_of_gt hD')]
  exact div_pos (by linarith only [positive]) (mul_pos hg' hD')



open Aeneas Aeneas.Std Result ControlFlow

private theorem bind_success {α β : Type} {first : Result α} {next : α → Result β} {answer : β} :
    (first >>= next) = ok answer ↔ ∃ value, first = ok value ∧ next value = ok answer := by
  cases first <;> simp

private theorem signed_word {ty : IScalarTy} (z : ℤ) (answer : IScalar ty)
    (run : IScalar.tryMk ty z = ok answer) : answer.val = z := by
  have spec := IScalar.tryMk_eq ty z
  rw [run] at spec
  exact spec.1

private theorem unsigned_word {ty : UScalarTy} (z : ℕ) (answer : UScalar ty)
    (run : UScalar.tryMk ty z = ok answer) : answer.val = z := by
  have spec := UScalar.tryMk_eq ty z
  rw [run] at spec
  exact spec.1

private theorem signed_mul {x y z : I128} (run : x * y = ok z) : z.val = x.val * y.val :=
  signed_word _ _ run

private theorem signed_add {x y z : I128} (run : x + y = ok z) : z.val = x.val + y.val :=
  signed_word _ _ run

private theorem signed_sub {x y z : I128} (run : x - y = ok z) : z.val = x.val - y.val :=
  signed_word _ _ run

private theorem unsigned_mul {x y z : U128} (run : x * y = ok z) : z.val = x.val * y.val :=
  unsigned_word _ _ run

private theorem next_index {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 :=
  unsigned_word _ _ run


open MaxResistancePatchSource.resistance_patch
open ResistancePatchAdmission ResistancePatchCircuit
open Max.CertificateReplayArithmetic (widen_i32 widen_u32)

variable {p : PreparedResistancePatch} {cells electrodes : Usize} {words : Slice U64}

def editAt (w : ResistancePatchWitness) (j : ℕ) : ResistanceEdit :=
  w.edits.val[j]?.getD ⟨0#usize, 0#i32, 0#i32⟩

def resistanceScale (w : ResistancePatchWitness) : ℤ := w.resistance_denominator.val

def editCurrentScale (w : ResistancePatchWitness) : ℤ := w.current_denominator.val

def deltaWord (w : ResistancePatchWitness) (j : ℕ) : ℤ := (editAt w j).resistance_delta.val

def currentWord (w : ResistancePatchWitness) (j : ℕ) : ℤ := (editAt w j).current.val

def delta (w : ResistancePatchWitness) (i : Fin p.units.face_ids.length) : ℚ :=
  (deltaWord w i.val : ℚ) / resistanceScale w

def editedCurrent (w : ResistancePatchWitness) (i : Fin p.units.face_ids.length) : ℚ :=
  (currentWord w i.val : ℚ) / editCurrentScale w

/-- Every original row of the reduced system in the integer units that the native scans check. -/
structure Checked (h : Admitted p cells electrodes words) (w : ResistancePatchWitness) : Prop where
  shape : w.edits.length = p.units.face_ids.length
  resistance_pos : 0 < resistanceScale w
  current_pos : 0 < editCurrentScale w
  face : ∀ i : Fin p.units.face_ids.length, (editAt w i.val).face = (unitFace p i)
  positive : ∀ i : Fin p.units.face_ids.length, 0 < conductanceScale p * resistanceScale w +
    ((u32At p.load.conductance_numerators (index h i).val).val : ℤ) * deltaWord w i.val
  row : ∀ j : Fin p.units.face_ids.length,
    currentWord w j.val * resistanceScale w * currentScale p +
      ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val *
        unitCurrentNumerator p i (index h j) =
      baseCurrentNumerator p (index h j) * resistanceScale w * editCurrentScale w

variable {h : Admitted p cells electrodes words} {w : ResistancePatchWitness}

/-- The simultaneous edit uses the checked original face coordinates and signed resistance words. -/
def Checked.patch (checked : Checked h w) : Patch (circuit h) p.units.face_ids.length where
  index := index h
  delta := delta w
  positive i := by
    have pos := positive_fraction (conductanceScale p)
      ((u32At p.load.conductance_numerators (index h i).val).val : ℤ) (resistanceScale w)
      (deltaWord w i.val) (by exact_mod_cast h.conductance_pos (index h i))
      checked.resistance_pos (checked.positive i)
    simpa only [delta, resistance, circuit, Int.cast_natCast] using pos

/-- The admitted full cell rows and the native coupled rows discharge the mathematical verifier. -/
theorem Checked.verified (checked : Checked h w) :
    checked.patch.verify (base p) (column p) (editedCurrent w) = true := by
  apply checked.patch.verify_iff.mpr
  refine ⟨base_steady h, column_steady h, ?_⟩
  funext j
  simp only [Patch.systemAction, Patch.systemRhs, Checked.patch, unit_response h, base_replay h]
  exact row_fraction (fun i => deltaWord w i.val) (fun i => currentWord w i.val)
    (fun i => unitCurrentNumerator p i (index h j)) j _ _ _ _ checked.resistance_pos
    checked.current_pos (currentScale_pos h) (checked.row j)

private theorem current_fraction (checked : Checked h w) (f : Fin p.faces.length) :
    ((baseCurrentNumerator p f * resistanceScale w * editCurrentScale w -
      ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val *
        unitCurrentNumerator p i f : ℤ) : ℚ) /
        ((currentScale p * resistanceScale w * editCurrentScale w : ℤ) : ℚ) =
      checked.patch.current (base p) (column p) (editedCurrent w) f := by
  simp only [Patch.current, Checked.patch, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, base_replay h, unit_response h]
  exact reconstruction_fraction (fun i => deltaWord w i.val) (fun i => currentWord w i.val)
    (fun i => unitCurrentNumerator p i f) _ _ _ _ checked.resistance_pos checked.current_pos
    (currentScale_pos h)

private theorem potential_fraction (checked : Checked h w) (v : Fin cells.val) :
    (((i32At p.load.base_potential v.val).val * resistanceScale w * editCurrentScale w -
      ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val *
        (unitDelta p i v.val).val : ℤ) : ℚ) /
        ((voltageScale p * resistanceScale w * editCurrentScale w : ℤ) : ℚ) =
      checked.patch.potential (base p) (column p) (editedCurrent w) v := by
  simp only [Patch.potential, Checked.patch, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, column, add_sub_cancel_left]
  exact reconstruction_fraction (fun i => deltaWord w i.val) (fun i => currentWord w i.val)
    (fun i => (unitDelta p i v.val).val) _ _ _ _ checked.resistance_pos
    checked.current_pos (voltageScale_pos h)

private def prefixSum {n : ℕ} (term : Fin n → ℤ) (endIndex : ℕ) : ℤ :=
  ∑ j ∈ Finset.range endIndex, if h : j < n then term ⟨j, h⟩ else 0

private theorem prefixSum_step {n j : ℕ} (term : Fin n → ℤ) (h : j < n) :
    prefixSum term (j + 1) = prefixSum term j + term ⟨j, h⟩ := by
  simp only [prefixSum, Finset.sum_range_succ, dif_pos h]

private theorem prefixSum_full {n : ℕ} (term : Fin n → ℤ) :
    prefixSum term n = ∑ i, term i := by
  rw [prefixSum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt

private theorem sum_loop {n : ℕ} (term : Fin n → ℤ)
    (body : I128 × Usize → Result (ControlFlow (I128 × Usize) I128))
    (inside : ∀ acc i (hi : i.val < n) flow, body (acc, i) = ok flow →
      ∃ acc' next, flow = cont (acc', next) ∧
        acc'.val = acc.val + term ⟨i.val, hi⟩ ∧ next.val = i.val + 1)
    (outside : ∀ acc i, n ≤ i.val → body (acc, i) = ok (done acc))
    (initial answer : I128) (run : loop body (initial, 0#usize) = ok answer) :
    answer.val = initial.val + ∑ j, term j := by
  let inv (s : I128 × Usize) := s.2.val ≤ n ∧ s.1.val = initial.val + prefixSum term s.2.val
  let post (a : I128) := a.val = initial.val + ∑ j, term j
  refine loop_sound body inv post ?_ (initial, 0#usize) ?_ answer run
  · rintro ⟨acc, i⟩ ⟨bounded, value⟩ flow step
    by_cases hi : i.val < n
    · obtain ⟨acc', next, rfl, update, inc⟩ := inside acc i hi flow step
      change next.val ≤ n ∧ acc'.val = initial.val + prefixSum term next.val
      rw [inc, update, value, prefixSum_step _ hi, add_assoc]
      exact ⟨hi, rfl⟩
    · have finish : i.val = n := Nat.le_antisymm bounded (Nat.le_of_not_gt hi)
      rw [outside acc i (Nat.le_of_not_gt hi), ok.injEq] at step
      subst flow
      change acc.val = initial.val + ∑ j, term j
      change acc.val = initial.val + prefixSum term i.val at value
      rwa [finish, prefixSum_full] at value
  · simp [inv, prefixSum]

private theorem checked_slots {α : Type} {n : ℕ} (valid : Fin n → Prop)
    (body : Usize → Result (ControlFlow Usize α)) (accepted : α)
    (inside : ∀ i (hi : i.val < n) flow, body i = ok flow →
      match flow with
      | cont next => next.val = i.val + 1 ∧ valid ⟨i.val, hi⟩
      | done result => result ≠ accepted)
    (outside : ∀ i, n ≤ i.val → body i = ok (done accepted))
    (run : loop body 0#usize = ok accepted) : ∀ j, valid j := by
  let inv (i : Usize) := ∀ j : Fin n, j.val < i.val → valid j
  let post (r : α) := r = accepted → ∀ j, valid j
  refine loop_sound body inv post ?_ 0#usize (by simp [inv]) accepted run rfl
  intro i past flow step
  by_cases hi : i.val < n
  · have result := inside i hi flow step
    cases flow with
    | done r => exact fun eq => False.elim (result eq)
    | cont next =>
      obtain ⟨inc, here⟩ := result
      intro j before
      by_cases same : j.val = i.val
      · exact (Fin.ext same : j = ⟨i.val, hi⟩) ▸ here
      · exact past j (by omega)
  · rw [outside i (Nat.le_of_not_gt hi), ok.injEq] at step
    subst flow
    exact fun _ j => past j (j.isLt.trans_le (Nat.le_of_not_gt hi))

private theorem read_edit (w : ResistancePatchWitness) (i : Usize) (hi : i.val < w.edits.length) :
    w.edits.index_usize i = ok (editAt w i.val) := read_word _ _ _ hi

theorem signed_to_unsigned (x : I128) (nonneg : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have upper := x.hmax
  have bound : x.val ≤ (UScalar.max .U128 : ℤ) := by
    change x.val < 2 ^ 127 at upper
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using IScalar.hcast_inBounds_spec .U128 x ⟨nonneg, bound⟩

theorem widen_unsigned (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  have bound : x.val ≤ UScalar.max .U128 := by
    have hx := x.bv.isLt
    change x.val < 2 ^ 32 at hx
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.cast_inBounds_spec .U128 x bound

private def editPositive (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (i : Fin p.units.face_ids.length) : Prop :=
  (editAt w i.val).face = unitFace p i ∧ 0 < conductanceScale p * resistanceScale w +
    ((u32At p.load.conductance_numerators (index h i).val).val : ℤ) * deltaWord w i.val

private theorem check_edits_sound (h : Admitted p cells electrodes words)
    (w : ResistancePatchWitness) (shape : w.edits.length = p.units.face_ids.length)
    (g d : I128) (hg : g.val = conductanceScale p) (hd : d.val = resistanceScale w)
    (run : kernel.check_edits p w.edits g d = ok (.Ok ())) : ∀ j, editPositive h w j := by
  let body := kernel.check_edits_loop.body p.load.conductance_numerators p.units.face_ids w.edits g d
  apply checked_slots (editPositive h w) body (.Ok ()) _ _ run
  · intro i hi flow step
    let j : Fin p.units.face_ids.length := ⟨i.val, hi⟩
    let e := editAt w i.val
    have he : i.val < w.edits.length := shape ▸ hi
    have faceRead : p.units.face_ids.index_usize i = ok (unitFace p j) := read_word _ _ 0#usize hi
    simp only [body, kernel.check_edits_loop.body, UScalar.lt_equiv, Slice.len_val, he, if_true,
      read_edit w i he, faceRead, bind_tc_ok, bne_iff_ne, lift] at step
    change (if e.face ≠ unitFace p j then _ else _) = _ at step
    split at step
    · cases step
      simp
    · rename_i kept
      have faceEq := not_ne_iff.mp kept
      have inG : e.face.val < p.load.conductance_numerators.length := by
        rw [h.conductance_shape, faceEq]
        exact h.unit_face j
      rw [read_word _ e.face 0#u32 inG] at step
      simp only [bind_tc_ok] at step
      obtain ⟨gd, mulGD, step⟩ := bind_success.mp step
      obtain ⟨dg, mulDG, step⟩ := bind_success.mp step
      obtain ⟨margin, added, step⟩ := bind_success.mp step
      split at step
      · cases step
        simp
      · rename_i positive
        obtain ⟨next, inc, eq⟩ := bind_success.mp step
        cases eq
        refine ⟨next_index inc, faceEq, ?_⟩
        have pos : 0 < margin.val := by
          change ¬ margin.val ≤ (0 : ℤ) at positive
          omega
        rw [signed_add added, signed_mul mulGD, signed_mul mulDG, hg, hd, widen_i32, widen_u32] at pos
        change 0 < conductanceScale p * resistanceScale w +
          ((u32At p.load.conductance_numerators (unitFace p j).val).val : ℤ) * e.resistance_delta.val
        rw [← faceEq, mul_comm ((u32At _ _).val : ℤ)]
        exact pos
  · intro i past
    simp [body, kernel.check_edits_loop.body, UScalar.lt_equiv, shape, Nat.not_lt.mpr past]

/-- The first native scan binds every later row to an in-range original face before coupling is tested. -/
theorem check_edits_faces (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (g d : I128)
    (hg : g.val = conductanceScale p) (hd : d.val = resistanceScale w)
    (run : kernel.check_edits p w.edits g d = ok (.Ok ())) :
    ∀ i : Fin p.units.face_ids.length, (editAt w i.val).face = unitFace p i :=
  fun i => (check_edits_sound h w shape g d hg hd run i).1

private theorem correction_term (h : Admitted p cells electrodes words) (e : ResistanceEdit)
    (i face : Usize) (hi : i.val < p.units.face_ids.length) (hf : face.val < p.faces.length)
    (out : I128) (run : kernel.current_correction_term p e i face = ok out) :
    out.val = e.resistance_delta.val * e.current.val *
      unitCurrentNumerator p ⟨i.val, hi⟩ ⟨face.val, hf⟩ := by
  obtain ⟨u, unitRun, unitValue⟩ := unit_current_numerator_spec h i hi face hf
  simp only [kernel.current_correction_term, unitRun, lift, bind_tc_ok] at run
  obtain ⟨a, product, run⟩ := bind_success.mp run
  rw [signed_mul run, signed_mul product, widen_i32, widen_i32, unitValue]

private theorem correction_sum (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (face : Usize) (hf : face.val < p.faces.length)
    (out : I128) (run : kernel.current_correction p w.edits face = ok out) :
    out.val = ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val *
      unitCurrentNumerator p i ⟨face.val, hf⟩ := by
  let term (i : Fin p.units.face_ids.length) :=
    deltaWord w i.val * currentWord w i.val * unitCurrentNumerator p i ⟨face.val, hf⟩
  let body (s : I128 × Usize) := kernel.current_correction_loop.body p.faces
    p.load.conductance_fraction_bits p.load.conductance_numerators p.load.voltage_denominator
    p.load.base_potential p.load.electrode_potential p.load.motional_voltage p.load.port_inflow
    p.units.face_ids p.units.potential_deltas w.edits face s.1 s.2
  suffices exactSum : out.val = (0#i128 : I128).val + ∑ i, term i by simpa [term] using exactSum
  apply sum_loop term body _ _ (0#i128) out run
  · intro acc i hi flow step
    have fits : i.val < w.edits.length := shape ▸ hi
    simp only [body, kernel.current_correction_loop.body, UScalar.lt_equiv, Slice.len_val, fits,
      if_true, read_edit w i fits, bind_tc_ok] at step
    obtain ⟨t, trun, step⟩ := bind_success.mp step
    obtain ⟨nextAcc, added, step⟩ := bind_success.mp step
    obtain ⟨next, inc, eq⟩ := bind_success.mp step
    cases eq
    exact ⟨nextAcc, next, rfl, (signed_add added).trans (congrArg (acc.val + ·)
      (correction_term h (editAt w i.val) i face hi hf t trun)), next_index inc⟩
  · intro acc i past
    simp [body, kernel.current_correction_loop.body, UScalar.lt_equiv, shape, Nat.not_lt.mpr past]

private def coupledRow (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (j : Fin p.units.face_ids.length) : Prop :=
  currentWord w j.val * resistanceScale w * currentScale p +
    ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val *
      unitCurrentNumerator p i (index h j) =
    baseCurrentNumerator p (index h j) * resistanceScale w * editCurrentScale w

private theorem coupled_row_sound (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (slot : Usize)
    (hi : slot.val < p.units.face_ids.length) (idEq : (editAt w slot.val).face = unitFace p ⟨_, hi⟩)
    (run : kernel.coupled_row_matches p w slot = ok true) : coupledRow h w ⟨slot.val, hi⟩ := by
  let j : Fin p.units.face_ids.length := ⟨slot.val, hi⟩
  let e := editAt w slot.val
  have selected : e.face.val < p.faces.length := by change (editAt w slot.val).face.val < _; rw [idEq]; exact h.unit_face j
  obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
  obtain ⟨b, bRun, bVal⟩ := base_current_numerator_spec h e.face selected
  dsimp only [e] at bRun
  simp only [kernel.coupled_row_matches, read_edit w slot (shape ▸ hi), bind_tc_ok, lift, gRun,
    bRun] at run
  obtain ⟨xd, mulXD, run⟩ := bind_success.mp run
  obtain ⟨xdg, mulG, run⟩ := bind_success.mp run
  obtain ⟨xdgv, mulV, run⟩ := bind_success.mp run
  obtain ⟨corr, corrRun, run⟩ := bind_success.mp run
  obtain ⟨lhs, add, run⟩ := bind_success.mp run
  obtain ⟨bd, mulD, run⟩ := bind_success.mp run
  obtain ⟨rhs, mulX, run⟩ := bind_success.mp run
  simp only [ok.injEq, decide_eq_true_eq, IScalar.eq_equiv] at run
  have corrVal := correction_sum h w shape e.face selected corr corrRun
  rw [signed_add add, signed_mul mulV, signed_mul mulG, signed_mul mulXD, signed_mul mulX,
    signed_mul mulD, corrVal, bVal, gVal, widen_u32, widen_u32, widen_u32, widen_i32] at run
  have faceEq : (⟨e.face.val, selected⟩ : Fin p.faces.length) = index h j := by
    apply Fin.ext
    exact congrArg UScalar.val idEq
  rw [faceEq] at run
  simpa only [coupledRow, currentWord, currentScale, voltageScale, conductanceScale,
    resistanceScale, editCurrentScale, ← mul_assoc] using run

private theorem check_equations_sound (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length)
    (ids : ∀ i : Fin p.units.face_ids.length, (editAt w i.val).face = unitFace p i)
    (run : kernel.check_equations p w = ok (.Ok ())) : ∀ j, coupledRow h w j := by
  let body := kernel.check_equations_loop.body p.faces p.load.conductance_fraction_bits
    p.load.conductance_numerators p.load.voltage_denominator p.load.base_potential p.load.electrode_potential
    p.load.motional_voltage p.load.port_inflow p.units.face_ids p.units.potential_deltas w.edits
    w.resistance_denominator w.current_denominator
  apply checked_slots (coupledRow h w) body (.Ok ()) _ _ run
  · intro i hi flow step
    have fits := shape ▸ hi
    simp only [body, kernel.check_equations_loop.body, UScalar.lt_equiv, Slice.len_val,
      fits, if_true] at step
    obtain ⟨answer, rowRun, step⟩ := bind_success.mp step
    cases answer with
    | false => cases step; simp
    | true =>
      obtain ⟨next, inc, eq⟩ := bind_success.mp step
      cases eq
      exact ⟨next_index inc, coupled_row_sound h w shape i hi (ids ⟨_, hi⟩) rowRun⟩
  · intro i past
    simp [body, kernel.check_equations_loop.body, UScalar.lt_equiv, shape, Nat.not_lt.mpr past]

/-- Success of the captured verifier checks the perturbations and every coupled row in the
original face frame. -/
theorem verify_checked (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (run : kernel.verify p w = ok (.Ok ())) : Checked h w := by
  obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
  by_cases shape : w.edits.len = p.units.face_ids.len
  · have sizes : w.edits.length = p.units.face_ids.length := congrArg UScalar.val shape
    by_cases d0 : w.resistance_denominator = 0#u32
    · simp [kernel.verify, shape, d0] at run
    · by_cases x0 : w.current_denominator = 0#u32
      · simp [kernel.verify, shape, d0, x0] at run
      · simp [kernel.verify, shape, d0, x0, gRun, lift] at run
        obtain ⟨result, editsRun, rest⟩ := bind_success.mp run
        cases result with
        | Err err => cases rest
        | Ok u =>
          have edits := check_edits_sound h w sizes g (UScalar.hcast .I128 w.resistance_denominator)
            gVal (widen_u32 _) editsRun
          have dpos : 0 < resistanceScale w := by
            unfold resistanceScale
            exact_mod_cast Nat.pos_of_ne_zero (fun eq => d0 (UScalar.eq_imp _ _ eq))
          have xpos : 0 < editCurrentScale w := by
            unfold editCurrentScale
            exact_mod_cast Nat.pos_of_ne_zero (fun eq => x0 (UScalar.eq_imp _ _ eq))
          exact ⟨sizes, dpos, xpos, fun i => (edits i).1, fun i => (edits i).2,
            check_equations_sound h w sizes (fun i => (edits i).1) rest⟩
  · simp [kernel.verify, shape] at run

/-- The public accepted witness reconstructs a steady field, all constitutive face currents,
and the supplied current on every edited original face. -/
theorem verify_sound (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (v : VerifiedResistancePatch) (run : p.verify w = ok (.Ok v)) :
    v = ⟨p, w⟩ ∧ ∃ checked : Checked h w,
      checked.patch.circuit.Steady (checked.patch.potential (base p) (column p) (editedCurrent w)) ∧
      checked.patch.circuit.replay (checked.patch.potential (base p) (column p) (editedCurrent w)) =
        checked.patch.current (base p) (column p) (editedCurrent w) ∧
      ∀ i, checked.patch.circuit.replay (checked.patch.potential (base p) (column p) (editedCurrent w))
        (index h i) = editedCurrent w i := by
  unfold PreparedResistancePatch.verify at run
  obtain ⟨r, verified, rest⟩ := bind_success.mp run
  cases r with
  | Err err => cases rest
  | Ok u =>
    have checked := verify_checked h w verified
    cases rest
    exact ⟨rfl, checked, checked.patch.verify_sound checked.verified⟩

/-- Decode the signed numerator and unsigned denominator returned by the native getters. -/
def value (a : ExactResistanceValue) : ℚ := (a.numerator.val : ℚ) / (a.denominator.val : ℚ)

theorem recast_scale (r : U32) :
    ((IScalar.hcast .U128 (UScalar.hcast .I128 r)).val : ℤ) = (r.val : ℤ) := by
  rw [signed_to_unsigned _ (by rw [widen_u32]; exact Int.natCast_nonneg _), widen_u32]

private theorem fraction_of_words {a : ExactResistanceValue} {z den : ℤ}
    (num : a.numerator.val = z) (scale : (a.denominator.val : ℤ) = den) :
    value a = (z : ℚ) / (den : ℚ) := by
  rw [value, num, ← scale, Int.cast_natCast]

/-- A returned full-face current is the constitutive replay of the reconstructed steady potential. -/
theorem current_sound (checked : Checked h w) (face : Usize) (hf : face.val < p.faces.length)
    (out : ExactResistanceValue) (run : kernel.current p w face = ok out) :
    0 < out.denominator.val ∧ value out =
      checked.patch.circuit.replay (checked.patch.potential (base p) (column p) (editedCurrent w))
        ⟨face.val, hf⟩ := by
  let f : Fin p.faces.length := ⟨face.val, hf⟩
  obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
  obtain ⟨b, bRun, bVal⟩ := base_current_numerator_spec h face hf
  simp only [kernel.current, gRun, bRun, lift, bind_tc_ok] at run
  obtain ⟨bd, mulD, run⟩ := bind_success.mp run
  obtain ⟨bdx, mulX, run⟩ := bind_success.mp run
  obtain ⟨corr, corrRun, run⟩ := bind_success.mp run
  obtain ⟨num, minus, run⟩ := bind_success.mp run
  obtain ⟨gv, mulGV, run⟩ := bind_success.mp run
  obtain ⟨gvd, mulGVD, run⟩ := bind_success.mp run
  obtain ⟨den, mulGVDX, eq⟩ := bind_success.mp run
  cases eq
  have numVal : num.val = baseCurrentNumerator p f * resistanceScale w * editCurrentScale w -
      ∑ i : Fin p.units.face_ids.length, deltaWord w i.val * currentWord w i.val * unitCurrentNumerator p i f := by
    rw [signed_sub minus, signed_mul mulX, signed_mul mulD, bVal, widen_u32, widen_u32,
      correction_sum h w checked.shape face hf corr corrRun]
    rfl
  have gp : 0 ≤ g.val := gVal ▸ (conductanceScale_pos p).le
  have denVal : (den.val : ℤ) = currentScale p * resistanceScale w * editCurrentScale w := by
    rw [unsigned_mul mulGVDX, unsigned_mul mulGVD, unsigned_mul mulGV]
    push_cast
    rw [signed_to_unsigned g gp, widen_unsigned, recast_scale, recast_scale, gVal]
    rfl
  have positive := mul_pos (mul_pos (currentScale_pos h) checked.resistance_pos) checked.current_pos
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, ?_⟩
  · change den.val = 0 at zero
    rw [zero, Nat.cast_zero] at denVal
    exact (ne_of_gt positive) denVal.symm
  · rw [(checked.patch.verify_sound checked.verified).2.1]
    exact (fraction_of_words numVal denVal).trans (current_fraction checked f)

private theorem read_value {xs : Slice I32} {i : Usize} {x : I32} (run : xs.index_usize i = ok x) :
    x = i32At xs i.val := by
  cases eq : xs.val[i.val]? with
  | none => simp [Slice.index_usize, eq] at run
  | some word =>
    simp [Slice.index_usize, eq] at run
    simp [i32At, eq, run]

private theorem potential_term (w : ResistancePatchWitness) (i cell : Usize)
    (hi : i.val < p.units.face_ids.length) (out : I128)
    (run : kernel.potential_correction_term p (editAt w i.val) i cell = ok out) :
    out.val = deltaWord w i.val * currentWord w i.val * (unitDelta p ⟨i.val, hi⟩ cell.val).val := by
  simp only [kernel.potential_correction_term, lift, bind_tc_ok] at run
  obtain ⟨dx, mulDX, run⟩ := bind_success.mp run
  obtain ⟨t, valueRun, last⟩ := bind_success.mp run
  simp only [kernel.unit_potential_at] at valueRun
  obtain ⟨row, offset, valueRun⟩ := bind_success.mp valueRun
  obtain ⟨pos, address, valueRun⟩ := bind_success.mp valueRun
  obtain ⟨word, read, eq⟩ := bind_success.mp valueRun
  cases eq
  have indexEq : pos.val = i.val * p.load.base_potential.length + cell.val :=
    (unsigned_word _ _ address).trans (congrArg (· + cell.val) (unsigned_word _ _ offset))
  rw [signed_mul last, signed_mul mulDX, widen_i32, widen_i32, widen_i32, read_value read, indexEq]
  rfl

private abbrev potentialLoop (p : PreparedResistancePatch) (w : ResistancePatchWitness)
    (cell : Usize) (initial : I128) :=
  kernel.potential_loop p.faces p.load.conductance_fraction_bits p.load.conductance_numerators
    p.load.voltage_denominator p.load.base_potential p.load.electrode_potential p.load.motional_voltage
    p.load.port_inflow p.units.face_ids p.units.potential_deltas w.edits cell initial 0#usize

private theorem potential_sum (w : ResistancePatchWitness) (shape : w.edits.length = p.units.face_ids.length)
    (cell : Usize) (initial out : I128) (run : potentialLoop p w cell initial = ok out) :
    out.val = initial.val - ∑ i : Fin p.units.face_ids.length,
      deltaWord w i.val * currentWord w i.val * (unitDelta p i cell.val).val := by
  let term (i : Fin p.units.face_ids.length) := -(deltaWord w i.val * currentWord w i.val *
    (unitDelta p i cell.val).val)
  let body (s : I128 × Usize) := kernel.potential_loop.body p.faces
    p.load.conductance_fraction_bits p.load.conductance_numerators p.load.voltage_denominator
    p.load.base_potential p.load.electrode_potential p.load.motional_voltage p.load.port_inflow
    p.units.face_ids p.units.potential_deltas w.edits cell s.1 s.2
  suffices exactSum : out.val = initial.val + ∑ i, term i by
    simpa only [term, Finset.sum_neg_distrib, sub_eq_add_neg] using exactSum
  apply sum_loop term body _ _ initial out run
  · intro acc i hi flow step
    have fits : i.val < w.edits.length := shape ▸ hi
    simp only [body, kernel.potential_loop.body, UScalar.lt_equiv, Slice.len_val, fits, if_true,
      read_edit w i fits, bind_tc_ok] at step
    obtain ⟨t, trun, step⟩ := bind_success.mp step
    obtain ⟨nextAcc, minus, step⟩ := bind_success.mp step
    obtain ⟨next, inc, eq⟩ := bind_success.mp step
    cases eq
    refine ⟨nextAcc, next, rfl, ?_, next_index inc⟩
    rw [signed_sub minus, potential_term w i cell hi t trun, sub_eq_add_neg]
  · intro acc i past
    simp [body, kernel.potential_loop.body, UScalar.lt_equiv, shape, Nat.not_lt.mpr past]

/-- A returned cell voltage is the reconstructed steady potential on the original cell. -/
theorem potential_sound (checked : Checked h w) (cell : Usize) (hc : cell.val < cells.val)
    (out : ExactResistanceValue) (run : kernel.potential p w cell = ok out) :
    0 < out.denominator.val ∧ value out =
      checked.patch.potential (base p) (column p) (editedCurrent w) ⟨cell.val, hc⟩ := by
  have inside : cell.val < p.load.base_potential.length := by rwa [h.base_shape]
  have read : p.load.base_potential.index_usize cell = ok (i32At p.load.base_potential cell.val) :=
    read_word _ _ _ inside
  simp only [kernel.potential, lift, bind_tc_ok, read] at run
  obtain ⟨bd, mulD, run⟩ := bind_success.mp run
  obtain ⟨initial, mulX, run⟩ := bind_success.mp run
  obtain ⟨num, sum, run⟩ := bind_success.mp run
  obtain ⟨vd, mulVD, run⟩ := bind_success.mp run
  obtain ⟨den, mulVDX, eq⟩ := bind_success.mp run
  cases eq
  have numVal := potential_sum w checked.shape cell initial num sum
  rw [signed_mul mulX, signed_mul mulD, widen_i32, widen_u32, widen_u32] at numVal
  have denVal : (den.val : ℤ) = voltageScale p * resistanceScale w * editCurrentScale w := by
    rw [unsigned_mul mulVDX, unsigned_mul mulVD]
    push_cast
    rw [widen_unsigned, recast_scale, recast_scale]
    rfl
  have positive := mul_pos (mul_pos (voltageScale_pos h) checked.resistance_pos) checked.current_pos
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, ?_⟩
  · change den.val = 0 at zero
    rw [zero, Nat.cast_zero] at denVal
    exact (ne_of_gt positive) denVal.symm
  · exact (fraction_of_words numVal denVal).trans (potential_fraction checked ⟨cell.val, hc⟩)

end Max.ResistancePatchCoupled

/-- info: 'Max.ResistancePatchCoupled.verify_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCoupled.verify_checked

/-- info: 'Max.ResistancePatchCoupled.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCoupled.verify_sound

/-- info: 'Max.ResistancePatchCoupled.current_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCoupled.current_sound

/-- info: 'Max.ResistancePatchCoupled.potential_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCoupled.potential_sound
