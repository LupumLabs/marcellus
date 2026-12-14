import Max.Heat.ResistancePatchCoupled

/-! In-range reads of an accepted resistance patch terminate inside the native integer budgets. -/

namespace Max.ResistancePatchReadout

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxResistancePatchSource.resistance_patch
open ResistancePatchAdmission ResistancePatchCircuit ResistancePatchCoupled
open CertificateReplayArithmetic (i32_abs u32_abs widen_i32 widen_u32)

set_option autoImplicit false

variable {p : PreparedResistancePatch} {cells electrodes : Usize} {words : Slice U64}
variable {h : Admitted p cells electrodes words} {w : ResistancePatchWitness}

private theorem fits_signed (z : ℤ) (small : z.natAbs ≤ 2 ^ 126) : I128.min ≤ z ∧ z ≤ I128.max := by
  have mag : (z.natAbs : ℤ) ≤ 2 ^ 126 := by exact_mod_cast small
  rw [Int.natCast_natAbs, abs_le] at mag
  rw [I128.min_eq, I128.max_eq]
  omega

theorem product (x y : I128) {a b : ℕ} (left : x.val.natAbs ≤ a) (right : y.val.natAbs ≤ b)
    (safe : a * b ≤ 2 ^ 126) : ∃ z : I128, x * y = ok z ∧ z.val.natAbs ≤ a * b := by
  have mag : (x.val * y.val).natAbs ≤ a * b := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul left right
  have fits := fits_signed _ (mag.trans safe)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨z, run, value ▸ mag⟩

private theorem unsigned_product (x y : U128) {a b : ℕ} (left : x.val ≤ a) (right : y.val ≤ b)
    (safe : a * b ≤ 2 ^ 127) : ∃ z : U128, x * y = ok z ∧ z.val ≤ a * b := by
  have mag := Nat.mul_le_mul left right
  have fits : x.val * y.val ≤ U128.max := (mag.trans safe).trans (by rw [U128.max_eq]; decide)
  obtain ⟨z, run, value⟩ := spec_imp_exists (U128.mul_spec fits)
  exact ⟨z, run, value ▸ mag⟩

theorem i32_wide (x : I32) : (IScalar.cast .I128 x).val.natAbs ≤ 2 ^ 31 := by
  rw [widen_i32]
  exact i32_abs x

theorem u32_wide (x : U32) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 32 := by
  rw [widen_u32, Int.natAbs_natCast]
  exact u32_abs x

private theorem u32_unsigned (x : U32) : (UScalar.cast .U128 x).val ≤ 2 ^ 32 := by
  rw [widen_unsigned]
  exact u32_abs x

private theorem scale_unsigned (x : U32) : (IScalar.hcast .U128 (UScalar.hcast .I128 x)).val ≤ 2 ^ 32 := by
  have cast := recast_scale x
  have upper := u32_abs x
  omega

private theorem node_bound (l : ResistanceReplayLoad) (n : MaxResistancePatchSource.circuit.Node) :
    (nodePotential l n).natAbs ≤ 2 ^ 31 := by cases n <;> exact i32_abs _

private theorem unit_node_bound (i : Fin p.units.face_ids.length) (n : MaxResistancePatchSource.circuit.Node) :
    (unitNodePotential p i n).natAbs ≤ 2 ^ 31 := by
  cases n with
  | Cell _ => exact i32_abs _
  | Electrode _ => change (0 : ℤ).natAbs ≤ 2 ^ 31; decide

private theorem voltage_bound (a b e : ℤ) (ha : a.natAbs ≤ 2 ^ 31) (hb : b.natAbs ≤ 2 ^ 31)
    (he : e.natAbs ≤ 2 ^ 32) : (a - b + e).natAbs ≤ 2 ^ 33 := by
  have hdiff := Int.natAbs_sub_le a b
  have hsum := Int.natAbs_add_le (a - b) e
  omega

theorem base_bound (h : Admitted p cells electrodes words) (f : Fin p.faces.length) :
    (baseCurrentNumerator p f).natAbs ≤ 2 ^ 56 := by
  unfold baseCurrentNumerator currentNumerator
  dsimp only
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (h.conductance_bound f) (voltage_bound _ _ _
    (node_bound _ _) (node_bound _ _) ((i32_abs _).trans (by decide)))).trans_eq (by decide)

private theorem unit_bound (h : Admitted p cells electrodes words) (i : Fin p.units.face_ids.length)
    (f : Fin p.faces.length) : (unitCurrentNumerator p i f).natAbs ≤ 2 ^ 56 := by
  rw [unitCurrentNumerator_apply, Int.natAbs_mul, Int.natAbs_natCast]
  apply (Nat.mul_le_mul (h.conductance_bound f) (voltage_bound _ _ _ (unit_node_bound i _)
    (unit_node_bound i _) ?_)).trans_eq (by decide)
  split
  · exact u32_abs _
  · decide

private def foldBody (edits : Slice ResistanceEdit) (term : ResistanceEdit → Usize → Result I128)
    (subtract : Bool) (s : I128 × Usize) : Result (ControlFlow (I128 × Usize) I128) := do
  if s.2 < edits.len then
    let edit ← edits.index_usize s.2
    let t ← term edit s.2
    let next ← if subtract then s.1 - t else s.1 + t
    let j ← s.2 + 1#usize
    ok (cont (next, j))
  else ok (done s.1)

/-- The bound on each prefix controls both signed accumulation directions. -/
private theorem fold_total (w : ResistancePatchWitness) (term : ResistanceEdit → Usize → Result I128)
    (subtract : Bool) (initial : I128) (initialBound termBound : ℕ)
    (starts : initial.val.natAbs ≤ initialBound)
    (budget : initialBound + w.edits.length * termBound ≤ 2 ^ 126)
    (termRun : ∀ i : Usize, i.val < w.edits.length →
      ∃ t : I128, term (editAt w i.val) i = ok t ∧ t.val.natAbs ≤ termBound) :
    ∃ out : I128, loop (foldBody w.edits term subtract) (initial, 0#usize) = ok out ∧
      out.val.natAbs ≤ initialBound + w.edits.length * termBound := by
  let inv (s : I128 × Usize) := s.2.val ≤ w.edits.length ∧
    s.1.val.natAbs ≤ initialBound + s.2.val * termBound
  apply spec_imp_exists
  apply loop.spec_decr_nat (fun s : I128 × Usize => w.edits.length - s.2.val) inv
  · rintro ⟨acc, i⟩ ⟨inside, accSmall⟩
    change i.val ≤ w.edits.length at inside
    change acc.val.natAbs ≤ initialBound + i.val * termBound at accSmall
    by_cases more : i.val < w.edits.length
    · obtain ⟨t, trun, small⟩ := termRun i more
      have prefixBound : acc.val.natAbs + t.val.natAbs ≤ initialBound + (i.val + 1) * termBound := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.add_le_add accSmall small
      have whole : initialBound + (i.val + 1) * termBound ≤ initialBound + w.edits.length * termBound :=
        Nat.add_le_add_left (Nat.mul_le_mul_right termBound more) initialBound
      have update : ∃ next : I128,
          (if subtract then acc - t else acc + t : Result I128) = ok next ∧
            next.val.natAbs ≤ initialBound + (i.val + 1) * termBound := by
        cases subtract with
        | true =>
          have mag := (Int.natAbs_sub_le acc.val t.val).trans prefixBound
          have fits := fits_signed _ ((mag.trans whole).trans budget)
          obtain ⟨next, run, exactVal⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
          exact ⟨next, run, exactVal ▸ mag⟩
        | false =>
          have mag := (Int.natAbs_add_le acc.val t.val).trans prefixBound
          have fits := fits_signed _ ((mag.trans whole).trans budget)
          obtain ⟨next, run, exactVal⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
          exact ⟨next, run, exactVal ▸ mag⟩
      obtain ⟨next, nextRun, nextBound⟩ := update
      have cap : w.edits.length ≤ Usize.max := w.edits.length_ineq
      obtain ⟨j, inc, jVal⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by change i.val + 1 ≤ Usize.max; omega))
      have jEq : j.val = i.val + 1 := jVal
      have read : w.edits.index_usize i = ok (editAt w i.val) := read_word _ _ _ more
      simp only [foldBody, UScalar.lt_equiv, Slice.len_val, more, if_true, read, trun, nextRun, inc,
        bind_tc_ok, WP.spec_ok]
      exact ⟨⟨by change j.val ≤ _; omega, by change next.val.natAbs ≤ initialBound + j.val * _; rwa [jEq]⟩,
        by omega⟩
    · have stop : i.val = w.edits.length := Nat.le_antisymm inside (Nat.le_of_not_gt more)
      simp only [foldBody, UScalar.lt_equiv, Slice.len_val, more, if_false, WP.spec_ok]
      exact stop ▸ accSmall
  · simpa [inv] using starts

private theorem current_term_total (h : Admitted p cells electrodes words) (e : ResistanceEdit)
    (slot face : Usize) (hi : slot.val < p.units.face_ids.length) (hf : face.val < p.faces.length) :
    ∃ t : I128, kernel.current_correction_term p e slot face = ok t ∧ t.val.natAbs ≤ 2 ^ 118 := by
  obtain ⟨u, uRun, uVal⟩ := unit_current_numerator_spec h slot hi face hf
  obtain ⟨dx, dxRun, dxBound⟩ := product _ _ (i32_wide e.resistance_delta) (i32_wide e.current) (by decide)
  obtain ⟨t, tRun, tBound⟩ := product dx u dxBound (uVal ▸ unit_bound h ⟨_, hi⟩ ⟨_, hf⟩) (by decide)
  refine ⟨t, ?_, tBound⟩
  simp [kernel.current_correction_term, uRun, lift, dxRun, tRun]

/-- The captured weighted correction fits for every witness of the registered width. -/
theorem correction_total (h : Admitted p cells electrodes words) (w : ResistancePatchWitness)
    (shape : w.edits.length = p.units.face_ids.length) (face : Usize) (hf : face.val < p.faces.length) :
    ∃ corr : I128, kernel.current_correction p w.edits face = ok corr ∧ corr.val.natAbs ≤ 2 ^ 124 := by
  let term (e : ResistanceEdit) (i : Usize) := kernel.current_correction_term p e i face
  have n : w.edits.length ≤ 64 := shape ▸ h.unit_count
  have cap : w.edits.length * 2 ^ 118 ≤ 2 ^ 124 := by omega
  obtain ⟨out, run, mag⟩ := fold_total w term false 0#i128 0 (2 ^ 118) (by decide)
    (by omega) (fun i hi => current_term_total h _ i face (shape ▸ hi) hf)
  refine ⟨out, ?_, by omega⟩
  exact run

private theorem unsigned_conductance (h : Admitted p cells electrodes words) (g : I128)
    (hg : g.val = conductanceScale p) : (IScalar.hcast .U128 g).val ≤ 2 ^ 31 := by
  have positive : 0 ≤ g.val := hg ▸ (conductanceScale_pos p).le
  have count := signed_to_unsigned g positive
  have high : (2 : ℤ) ^ p.load.conductance_fraction_bits.val ≤ 2 ^ 31 :=
    pow_le_pow_right₀ (by decide) h.fraction_bits
  unfold conductanceScale at hg
  omega

private theorem current_total (checked : Checked h w) (face : Usize) (hf : face.val < p.faces.length) :
    ∃ out, kernel.current p w face = ok out := by
  obtain ⟨g, gRun, gVal⟩ := conductance_denominator_spec p.load h.fraction_bits
  obtain ⟨b, bRun, bVal⟩ := base_current_numerator_spec h face hf
  obtain ⟨bd, mulD, bdMag⟩ := product b _ (bVal ▸ base_bound h ⟨_, hf⟩)
    (u32_wide w.resistance_denominator) (by decide)
  obtain ⟨bdx, mulX, bdxMag⟩ := product bd _ bdMag (u32_wide w.current_denominator) (by decide)
  obtain ⟨corr, corrRun, corrMag⟩ := correction_total h w checked.shape face hf
  have diff := Int.natAbs_sub_le bdx.val corr.val
  have fits := fits_signed (bdx.val - corr.val) (by omega)
  obtain ⟨num, subtract, _⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  obtain ⟨gv, mulGV, gvMag⟩ := unsigned_product _ _ (unsigned_conductance h g gVal)
    (u32_unsigned p.load.voltage_denominator) (by decide)
  obtain ⟨gvd, mulGVD, gvdMag⟩ := unsigned_product gv _ gvMag (scale_unsigned w.resistance_denominator) (by decide)
  obtain ⟨den, mulGVDX, _⟩ := unsigned_product gvd _ gvdMag (scale_unsigned w.current_denominator) (by decide)
  refine ⟨⟨num, den⟩, ?_⟩
  simp [kernel.current, lift, gRun, bRun, mulD, mulX, corrRun, subtract, mulGV, mulGVD, mulGVDX]

private theorem unit_cell_total (h : Admitted p cells electrodes words) (slot cell : Usize)
    (hs : slot.val < p.units.face_ids.length) (hc : cell.val < cells.val) :
    ∃ v : I128, kernel.unit_potential_at p.units p.load.base_potential.len slot
        (.Cell cell) = ok v ∧ v.val.natAbs ≤ 2 ^ 31 := by
  let width := p.load.base_potential.len
  have widthVal : width.val = cells.val := h.base_shape
  have offsetBound := Nat.mul_le_mul_right cells.val hs
  rw [Nat.succ_mul] at offsetBound
  have position : slot.val * width.val + cell.val < p.units.potential_deltas.length := by
    rw [widthVal, h.unit_shape]
    omega
  have cap : p.units.potential_deltas.length ≤ Usize.max := p.units.potential_deltas.length_ineq
  obtain ⟨row, mul, rowVal⟩ := spec_imp_exists (Usize.mul_spec (x := slot) (y := width) (by omega))
  obtain ⟨pos, add, posVal⟩ := spec_imp_exists (Usize.add_spec (x := row) (y := cell) (by omega))
  have inside : pos.val < p.units.potential_deltas.length := by omega
  let word := i32At p.units.potential_deltas pos.val
  have read : p.units.potential_deltas.index_usize pos = ok word := read_word _ _ _ inside
  refine ⟨IScalar.cast .I128 word, ?_, i32_wide word⟩
  change kernel.unit_potential_at p.units width slot (.Cell cell) = _
  simp [kernel.unit_potential_at, mul, add, read]

private theorem potential_term_total (h : Admitted p cells electrodes words) (e : ResistanceEdit)
    (slot cell : Usize) (hi : slot.val < p.units.face_ids.length) (hc : cell.val < cells.val) :
    ∃ t : I128, kernel.potential_correction_term p e slot cell = ok t ∧ t.val.natAbs ≤ 2 ^ 93 := by
  obtain ⟨u, uRun, uMag⟩ := unit_cell_total h slot cell hi hc
  obtain ⟨dx, dxRun, dxMag⟩ := product _ _ (i32_wide e.resistance_delta) (i32_wide e.current) (by decide)
  obtain ⟨t, tRun, tMag⟩ := product dx u dxMag uMag (by decide)
  refine ⟨t, ?_, tMag⟩
  simp [kernel.potential_correction_term, lift, dxRun, uRun, tRun]

private theorem potential_total (checked : Checked h w) (cell : Usize) (hc : cell.val < cells.val) :
    ∃ out, kernel.potential p w cell = ok out := by
  let baseWord := i32At p.load.base_potential cell.val
  have hb : cell.val < p.load.base_potential.length := by rwa [h.base_shape]
  have read : p.load.base_potential.index_usize cell = ok baseWord := read_word _ _ _ hb
  obtain ⟨bd, mulD, bdMag⟩ := product _ _ (i32_wide baseWord) (u32_wide w.resistance_denominator) (by decide)
  obtain ⟨initial, mulX, bdxMag⟩ := product bd _ bdMag (u32_wide w.current_denominator) (by decide)
  have n : w.edits.length ≤ 64 := checked.shape ▸ h.unit_count
  let term (e : ResistanceEdit) (i : Usize) := kernel.potential_correction_term p e i cell
  obtain ⟨num, loopRun, _⟩ := fold_total w term true initial (2 ^ 95) (2 ^ 93) bdxMag
    (by omega) (fun slot hi => potential_term_total h _ slot cell (checked.shape ▸ hi) hc)
  have get : kernel.potential_loop p.faces p.load.conductance_fraction_bits p.load.conductance_numerators
      p.load.voltage_denominator p.load.base_potential p.load.electrode_potential p.load.motional_voltage
      p.load.port_inflow p.units.face_ids p.units.potential_deltas w.edits cell initial 0#usize = ok num := loopRun
  obtain ⟨vd, mulVD, vdMag⟩ := unsigned_product _ _ (u32_unsigned p.load.voltage_denominator)
    (scale_unsigned w.resistance_denominator) (by decide)
  obtain ⟨den, mulVDX, _⟩ := unsigned_product vd _ vdMag (scale_unsigned w.current_denominator) (by decide)
  refine ⟨⟨num, den⟩, ?_⟩
  simp [kernel.potential, lift, read, mulD, mulX, get, mulVD, mulVDX]

/-- Every in-range original face returns its exact steady current through the public Rust getter. -/
theorem current (checked : Checked h w) (face : Usize) (hf : face.val < p.faces.length) :
    ∃ out, VerifiedResistancePatch.current ⟨p, w⟩ face = ok (.Ok out) ∧ 0 < out.denominator.val ∧
      value out = checked.patch.circuit.replay (checked.patch.potential (base p) (column p) (editedCurrent w))
        ⟨face.val, hf⟩ := by
  obtain ⟨out, got⟩ := current_total checked face hf
  refine ⟨out, ?_, current_sound checked face hf out got⟩
  simp [VerifiedResistancePatch.current, UScalar.le_equiv, Nat.not_le.mpr hf, got]

/-- Every in-range original cell returns the exact reconstructed voltage through the public Rust getter. -/
theorem potential (checked : Checked h w) (cell : Usize) (hc : cell.val < cells.val) :
    ∃ out, VerifiedResistancePatch.potential ⟨p, w⟩ cell = ok (.Ok out) ∧ 0 < out.denominator.val ∧
      value out = checked.patch.potential (base p) (column p) (editedCurrent w) ⟨cell.val, hc⟩ := by
  obtain ⟨out, got⟩ := potential_total checked cell hc
  refine ⟨out, ?_, potential_sound checked cell hc out got⟩
  have inside : cell.val < p.load.base_potential.length := by rwa [h.base_shape]
  simp [VerifiedResistancePatch.potential, UScalar.le_equiv, Nat.not_le.mpr inside, got]

end Max.ResistancePatchReadout

/-- info: 'Max.ResistancePatchReadout.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchReadout.current

/-- info: 'Max.ResistancePatchReadout.potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchReadout.potential
