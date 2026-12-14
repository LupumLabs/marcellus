import Max.Heat.ResistancePatchConductance
import Max.Frontiers.CertificateReplayArithmetic

/-! Exact original-face and original-cell admission for the captured resistance patch. -/

namespace Max.ResistancePatchAdmission

open Aeneas Aeneas.Std Result WP ControlFlow
open MaxResistancePatchSource.circuit (Face Node)
open MaxResistancePatchSource.resistance_patch
open scoped BigOperators

set_option autoImplicit false

def u32At (xs : Slice U32) (i : ℕ) : U32 := xs.val[i]?.getD 0#u32
def u64At (xs : Slice U64) (i : ℕ) : U64 := xs.val[i]?.getD 0#u64
def i32At (xs : Slice I32) (i : ℕ) : I32 := xs.val[i]?.getD 0#i32
def i64At (xs : Slice I64) (i : ℕ) : I64 := xs.val[i]?.getD 0#i64

def faceAt (p : PreparedResistancePatch) (f : Fin p.faces.length) : Face := p.faces.val[f.val]

def unitFace (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length) : Usize :=
  p.units.face_ids.val[i.val]?.getD 0#usize

def unitDelta (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length) (v : ℕ) : I32 :=
  i32At p.units.potential_deltas (i.val * p.load.base_potential.length + v)

def NodeInBounds (cells electrodes : Usize) : Node → Prop
  | .Cell i => i.val < cells.val
  | .Electrode i => i.val < electrodes.val

def nodePotential (load : ResistanceReplayLoad) : Node → ℤ
  | .Cell i => (i32At load.base_potential i.val).val
  | .Electrode i => (i32At load.electrode_potential i.val).val

private def unitNodeValue (units : ResistanceUnitResponses) (width slot : ℕ) : Node → ℤ
  | .Cell i => (i32At units.potential_deltas (slot * width + i.val)).val
  | .Electrode _ => 0

def unitNodePotential (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length) : Node → ℤ :=
  unitNodeValue p.units p.load.base_potential.length i.val

/-- Exact integer numerator in the common conductance and voltage denominator. -/
def currentNumerator (load : ResistanceReplayLoad) (units : ResistanceUnitResponses)
    (slot : Option ℕ) (face : Face) (f : ℕ) : ℤ :=
  ((u32At load.conductance_numerators f).val : ℤ) *
    match slot with
    | none => nodePotential load face.tail - nodePotential load face.head +
        (i32At load.motional_voltage f).val
    | some i => unitNodeValue units load.base_potential.length i face.tail -
        unitNodeValue units load.base_potential.length i face.head +
        (if f = (units.face_ids.val[i]?.getD 0#usize).val then
          (load.voltage_denominator.val : ℤ) else 0)

def baseCurrentNumerator (p : PreparedResistancePatch) (f : Fin p.faces.length) : ℤ :=
  currentNumerator p.load p.units none (faceAt p f) f.val

def unitCurrentNumerator (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length)
    (f : Fin p.faces.length) : ℤ :=
  currentNumerator p.load p.units (some i.val) (faceAt p f) f.val

theorem unitCurrentNumerator_apply (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length)
    (f : Fin p.faces.length) :
    unitCurrentNumerator p i f = ((u32At p.load.conductance_numerators f.val).val : ℤ) *
      (unitNodePotential p i (faceAt p f).tail - unitNodePotential p i (faceAt p f).head +
        if f.val = (unitFace p i).val then (p.load.voltage_denominator.val : ℤ) else 0) := rfl

/-- The free incidence coefficient contributed by one endpoint before orientation. -/
def nodeIncidence (node : Node) (v : ℕ) : ℤ :=
  match node with
  | .Cell i => if i.val = v then 1 else 0
  | .Electrode _ => 0

/-- The complete original-cell outflow from the original directed face coordinates. -/
def rowBalance (p : PreparedResistancePatch) (current : Fin p.faces.length → ℤ) (v : ℕ) : ℤ :=
  ∑ f : Fin p.faces.length,
    (nodeIncidence (faceAt p f).tail v - nodeIncidence (faceAt p f).head v) * current f

structure ReplayShape (faces : Slice Face) (load : ResistanceReplayLoad)
    (cells electrodes : Usize) : Prop where
  base_shape : load.base_potential.length = cells.val
  electrode_shape : load.electrode_potential.length = electrodes.val
  motion_shape : load.motional_voltage.length = faces.length
  ports_shape : load.port_inflow.length = cells.val
  conductance_shape : load.conductance_numerators.length = faces.length

/-- Success binds the replay and every distinct unit to the entire original circuit. -/
structure Admitted (p : PreparedResistancePatch) (cells electrodes : Usize) (bits : Slice U64)
    : Prop extends ReplayShape p.faces p.load cells electrodes where
  bits_shape : bits.length = p.faces.length
  fraction_bits : p.load.conductance_fraction_bits.val ≤ 31
  denominator_pos : 0 < p.load.voltage_denominator.val
  unit_count : p.units.face_ids.length ≤ 64
  face_tail : ∀ f, NodeInBounds cells electrodes (faceAt p f).tail
  face_head : ∀ f, NodeInBounds cells electrodes (faceAt p f).head
  matched : ∀ f : Fin p.faces.length,
    conductance.matches (u64At bits f.val) (u32At p.load.conductance_numerators f.val)
      p.load.conductance_fraction_bits = ok true
  unit_shape : p.units.potential_deltas.length = p.units.face_ids.length * cells.val
  unit_face : ∀ i, (unitFace p i).val < p.faces.length
  distinct_units : Function.Injective (fun i => (unitFace p i).val)
  base : ∀ v : Fin cells.val, rowBalance p (baseCurrentNumerator p) v.val =
    (i64At p.load.port_inflow v.val).val
  unit : ∀ (i : Fin p.units.face_ids.length) (v : Fin cells.val),
    rowBalance p (unitCurrentNumerator p i) v.val = 0

theorem Admitted.conductance_pos {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) (f : Fin p.faces.length) :
    0 < (u32At p.load.conductance_numerators f.val).val :=
  (Max.ResistancePatchConductance.matches_bounds _ _ _ (h.matched f)).1

theorem Admitted.conductance_bound {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) (f : Fin p.faces.length) :
    (u32At p.load.conductance_numerators f.val).val ≤ 2 ^ 23 :=
  (Max.ResistancePatchConductance.matches_bounds _ _ _ (h.matched f)).2.1

/-- The selected original faces in response order, without a sortedness requirement. -/
def unitIndex (p : PreparedResistancePatch) {cells electrodes : Usize} {bits : Slice U64}
    (h : Admitted p cells electrodes bits) : Fin p.units.face_ids.length ↪ Fin p.faces.length where
  toFun i := ⟨(unitFace p i).val, h.unit_face i⟩
  inj' _ _ eq := h.distinct_units (congrArg (fun f : Fin p.faces.length => f.val) eq)

/-- A valid native slice read selects the word at its original index. -/
theorem read_slot {α : Type} (xs : Slice α) (i : Usize) (bound : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]'bound) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

/-- The fallback in a total mathematical accessor is unused on a valid native read. -/
theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (bound : i.val < xs.length) : xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem next_index {n : ℕ} (i : Usize) (inside : i.val < n) (cap : n ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

/-- A successful Aeneas loop exit satisfies the invariant's postcondition. -/
theorem loop_sound {S R : Type} (body : S → Result (ControlFlow S R))
    (inv : S → Prop) (post : R → Prop)
    (step : ∀ s, inv s → ∀ t, body s = ok t →
      match t with | .cont next => inv next | .done y => post y) :
    ∀ s, inv s → ∀ y, loop body s = ok y → post y := by
  apply loop.fixpoint_induct body (fun rec => ∀ s, inv s → ∀ a, rec s = ok a → post a)
  · refine Lean.Order.admissible_pi_apply (β := fun _ : S => Result R)
      (fun s r => inv s → ∀ a, r = ok a → post a) ?_
    intro x
    apply Lean.Order.admissible_flatOrder
    simp
  · intro f ih s hs y run
    cases h : body s with
    | fail | div => simp [h] at run
    | ok t =>
      cases t with
      | cont next => exact ih next (step s hs _ h) y (by simpa [h] using run)
      | done out =>
        have same : out = y := by simpa [h] using run
        exact same ▸ step s hs _ h

/-- A successful sequential scan certifies every index before its accepted limit. -/
theorem scan_sound {R : Type} (body : Usize → Result (ControlFlow Usize R))
    (start : Usize) (limit : ℕ) (p : ℕ → Prop) (accept : R)
    (advance : ∀ i next, body i = ok (.cont next) → next.val = i.val + 1 ∧ p i.val)
    (stop : ∀ i, body i = ok (.done accept) → limit ≤ i.val)
    (run : loop body start = ok accept) : ∀ k, start.val ≤ k → k < limit → p k := by
  let inv (i : Usize) := ∀ k, start.val ≤ k → k < i.val → p k
  let post (r : R) := r = accept → ∀ k, start.val ≤ k → k < limit → p k
  apply loop_sound body inv post _ start (by intro k hk hk'; omega) accept run rfl
  intro i past t transition
  cases t with
  | done r =>
    intro same k lo hk
    subst r
    exact past k lo (hk.trans_le (stop i transition))
  | cont next =>
    obtain ⟨value, here⟩ := advance i next transition
    intro k lo hk
    by_cases eq : k = i.val
    · exact eq ▸ here
    · exact past k lo (by omega)

private structure RowsRepresent (rows : Slice I128) (cells : ℕ) (m : ℕ → ℤ) : Prop where
  length : rows.length = cells
  row : ∀ i (hi : i < rows.length), (rows.val[i]'hi).val = m i

private theorem RowsRepresent.set {rows : Slice I128} {cells : ℕ} {m : ℕ → ℤ}
    (before : RowsRepresent rows cells m) (i : Usize) (x : I128) :
    RowsRepresent (rows.set i x) cells (fun v => if v = i.val then x.val else m v) := by
  have len : (rows.set i x).length = rows.length := by simp [Slice.length]
  refine ⟨len.trans before.length, ?_⟩
  intro v hv
  by_cases eq : v = i.val
  · subst v
    simp [Slice.set_val_eq]
  · simpa [Slice.set_val_eq, eq, Ne.symm eq] using before.row v (len ▸ hv)

/-- The original outflow after the indicated prefix of the face traversal. -/
def partialBalance (faces : Slice Face) (current : Fin faces.length → ℤ)
    (upto v : ℕ) : ℤ :=
  ∑ f ∈ Finset.range upto, if h : f < faces.length then
    let face := faces.val[f]'h
    (nodeIncidence face.tail v - nodeIncidence face.head v) * current ⟨f, h⟩
  else 0

private theorem partialBalance_step (faces : Slice Face) (current : Fin faces.length → ℤ)
    {f : ℕ} (hf : f < faces.length) (v : ℕ) :
    partialBalance faces current (f + 1) v = partialBalance faces current f v +
      (nodeIncidence faces.val[f].tail v - nodeIncidence faces.val[f].head v) * current ⟨f, hf⟩ := by
  simp only [partialBalance, Finset.sum_range_succ, dif_pos hf]

private theorem partialBalance_full (p : PreparedResistancePatch) (current : Fin p.faces.length → ℤ)
    (v : ℕ) : partialBalance p.faces current p.faces.length v = rowBalance p current v := by
  rw [partialBalance, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun f _ => by simp [faceAt, f.isLt]

open Max.CertificateReplayArithmetic (fits_i128 i32_abs u32_abs widen_i32 widen_u32)

private theorem nodePotential_abs (load : ResistanceReplayLoad) (node : Node) :
    (nodePotential load node).natAbs ≤ 2 ^ 31 := by
  cases node <;> exact i32_abs _

private theorem unitNodeValue_abs (units : ResistanceUnitResponses) (width slot : ℕ) (node : Node) :
    (unitNodeValue units width slot node).natAbs ≤ 2 ^ 31 := by
  cases node with
  | Cell i => exact i32_abs _
  | Electrode i => simp [unitNodeValue]

private theorem drop_abs (tail head drive : ℤ) (ht : tail.natAbs ≤ 2 ^ 31)
    (hh : head.natAbs ≤ 2 ^ 31) (hd : drive.natAbs < 2 ^ 32) :
    (tail - head + drive).natAbs < 2 ^ 33 := by
  have difference := (Int.natAbs_sub_le tail head).trans (Nat.add_le_add ht hh)
  exact (Int.natAbs_add_le _ _).trans_lt (by omega)

private theorem currentNumerator_abs (load : ResistanceReplayLoad) (units : ResistanceUnitResponses)
    (slot : Option ℕ) (face : Face) (f : ℕ)
    (gBound : (u32At load.conductance_numerators f).val ≤ 2 ^ 23) :
    (currentNumerator load units slot face f).natAbs < 2 ^ 56 := by
  unfold currentNumerator
  rw [Int.natAbs_mul, Int.natAbs_natCast,
    show (2 ^ 56 : ℕ) = 2 ^ 23 * 2 ^ 33 by decide]
  apply (Nat.mul_le_mul_right _ gBound).trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  cases slot with
  | none =>
    exact drop_abs _ _ _ (nodePotential_abs _ _) (nodePotential_abs _ _)
      ((i32_abs _).trans_lt (by decide))
  | some i =>
    apply drop_abs _ _ _ (unitNodeValue_abs _ _ _ _) (unitNodeValue_abs _ _ _ _)
    split
    · rw [Int.natAbs_natCast]
      exact load.voltage_denominator.bv.isLt
    · decide

theorem base_current_numerator_abs {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) (f : Fin p.faces.length) :
    (baseCurrentNumerator p f).natAbs < 2 ^ 56 :=
  currentNumerator_abs p.load p.units none (faceAt p f) f.val (h.conductance_bound f)

theorem unit_current_numerator_abs {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) (i : Fin p.units.face_ids.length)
    (f : Fin p.faces.length) : (unitCurrentNumerator p i f).natAbs < 2 ^ 56 :=
  currentNumerator_abs p.load p.units (some i.val) (faceAt p f) f.val (h.conductance_bound f)

private theorem nodeIncidence_abs (node : Node) (v : ℕ) :
    (nodeIncidence node v).natAbs ≤ 1 := by
  cases node with
  | Cell i => by_cases here : i.val = v <;> simp [nodeIncidence, here]
  | Electrode i => simp [nodeIncidence]

private theorem partialBalance_abs (faces : Slice Face) (current : Fin faces.length → ℤ)
    (bounded : ∀ f, (current f).natAbs < 2 ^ 56) (upto v : ℕ) :
    (partialBalance faces current upto v).natAbs ≤ upto * (2 * 2 ^ 56) := by
  unfold partialBalance
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range upto, (2 * 2 ^ 56 : ℕ) := by
      apply Finset.sum_le_sum
      intro f _
      split
      · rename_i hi
        rw [Int.natAbs_mul]
        have tail := nodeIncidence_abs (faces.val[f]'hi).tail v
        have head := nodeIncidence_abs (faces.val[f]'hi).head v
        have coefficient := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add tail head)
        exact Nat.mul_le_mul coefficient (bounded ⟨f, hi⟩).le
      · simp
    _ = _ := by simp

/-- The running outflow and the two intervening writes fit within the same signed budget. -/
structure ScatterBounds (faces : Slice Face) (current : Fin faces.length → ℤ) : Prop where
  subtotal : ∀ upto ≤ faces.length, ∀ v, (partialBalance faces current upto v).natAbs < 2 ^ 121
  tail : ∀ (f : Fin faces.length) v,
    (partialBalance faces current f.val v +
      nodeIncidence faces.val[f.val].tail v * current f).natAbs < 2 ^ 121
  head : ∀ (f : Fin faces.length) v,
    (partialBalance faces current f.val v + nodeIncidence faces.val[f.val].tail v * current f -
      nodeIncidence faces.val[f.val].head v * current f).natAbs < 2 ^ 121

/-- Each visited face performs at most two additions of a bounded current to an original row. -/
theorem scatter_bounds (faces : Slice Face) (current : Fin faces.length → ℤ)
    (bounded : ∀ f, (current f).natAbs < 2 ^ 56) : ScatterBounds faces current := by
  have cap : Usize.max < 2 ^ 64 := by
    rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  have room : faces.length * (2 * 2 ^ 56) < 2 ^ 121 :=
    (Nat.mul_lt_mul_of_pos_right (faces.length_ineq.trans_lt cap) (by decide)).trans_eq (by decide)
  have endpoint (node : Node) (v : ℕ) (f : Fin faces.length) :
      (nodeIncidence node v * current f).natAbs ≤ 2 ^ 56 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (nodeIncidence_abs node v) (bounded f).le).trans_eq (by decide)
  have tailBound (f : Fin faces.length) (v : ℕ) :
      (partialBalance faces current f.val v +
        nodeIncidence faces.val[f.val].tail v * current f).natAbs ≤ f.val * (2 * 2 ^ 56) + 2 ^ 56 :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (partialBalance_abs faces current bounded _ _)
      (endpoint _ _ _))
  have nextRoom (f : Fin faces.length) : f.val * (2 * 2 ^ 56) + 2 ^ 56 + 2 ^ 56 < 2 ^ 121 := by
    calc
      _ = (f.val + 1) * (2 * 2 ^ 56) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rfl
      _ ≤ _ := Nat.mul_le_mul_right (2 * 2 ^ 56) (Nat.succ_le_of_lt f.isLt)
      _ < _ := room
  refine ⟨fun upto h v => (partialBalance_abs faces current bounded upto v).trans_lt
    ((Nat.mul_le_mul_right _ h).trans_lt room), fun f v => ?_, fun f v => ?_⟩
  · exact (tailBound f v).trans_lt ((Nat.le_add_right _ _).trans_lt (nextRoom f))
  · exact (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (tailBound f v)
      (endpoint _ _ _)).trans_lt (nextRoom f))

theorem scatter_i128_fits (x : ℤ) (bound : x.natAbs < 2 ^ 121) :
    I128.min ≤ x ∧ x ≤ I128.max := by
  have h : (x.natAbs : ℤ) < (2 : ℤ) ^ 121 := by exact_mod_cast bound
  rw [Int.natCast_natAbs, abs_lt] at h
  rw [I128.min_eq, I128.max_eq]
  omega

/-- Successful conductance checks bound every row write before any continuity test. -/
theorem matched_scatter_bounds (faces : Slice Face) (load : ResistanceReplayLoad)
    (units : ResistanceUnitResponses) (slot : Option Usize) (bits : Slice U64)
    (matched : ∀ f : Fin faces.length,
      conductance.matches (u64At bits f.val) (u32At load.conductance_numerators f.val)
        load.conductance_fraction_bits = ok true) :
    ScatterBounds faces (fun f => currentNumerator load units (slot.map (·.val))
      faces.val[f.val] f.val) := by
  apply scatter_bounds
  intro f
  exact currentNumerator_abs _ _ _ _ _
    (Max.ResistancePatchConductance.matches_bounds _ _ _ (matched f)).2.1

theorem admitted_base_scatter_bounds {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) :
    ScatterBounds p.faces (baseCurrentNumerator p) :=
  scatter_bounds p.faces (baseCurrentNumerator p) (base_current_numerator_abs h)

theorem admitted_unit_scatter_bounds {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (h : Admitted p cells electrodes bits) (i : Fin p.units.face_ids.length) :
    ScatterBounds p.faces (unitCurrentNumerator p i) :=
  scatter_bounds p.faces (unitCurrentNumerator p i) (unit_current_numerator_abs h i)

private theorem base_potential_word (faces : Slice Face) (load : ResistanceReplayLoad)
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (node : Node) (valid : NodeInBounds cells electrodes node) :
    ∃ value, kernel.base_potential_at load node = ok value ∧
      value.val = nodePotential load node ∧ value.val.natAbs ≤ 2 ^ 31 := by
  cases node with
  | Cell i =>
    have inside : i.val < load.base_potential.length := shape.base_shape ▸ valid
    refine ⟨IScalar.cast .I128 (i32At load.base_potential i.val), ?_,
      widen_i32 _, by rw [widen_i32]; exact i32_abs _⟩
    simp [kernel.base_potential_at, i32At, read_word load.base_potential i 0#i32 inside]
  | Electrode i =>
    have inside : i.val < load.electrode_potential.length := shape.electrode_shape ▸ valid
    refine ⟨IScalar.cast .I128 (i32At load.electrode_potential i.val), ?_,
      widen_i32 _, by rw [widen_i32]; exact i32_abs _⟩
    simp [kernel.base_potential_at, i32At, read_word load.electrode_potential i 0#i32 inside]

private theorem unit_potential_word (units : ResistanceUnitResponses) {cells electrodes : Usize}
    (slot : Usize) (selected : slot.val < units.face_ids.length)
    (shape : units.potential_deltas.length = units.face_ids.length * cells.val)
    (node : Node) (valid : NodeInBounds cells electrodes node) :
    ∃ value, kernel.unit_potential_at units cells slot node = ok value ∧
      value.val = unitNodeValue units cells.val slot.val node ∧ value.val.natAbs ≤ 2 ^ 31 := by
  cases node with
  | Cell i =>
    have cellIn : i.val < cells.val := valid
    have inside : slot.val * cells.val + i.val < units.potential_deltas.length := by
      rw [shape]
      calc
        _ < slot.val * cells.val + cells.val := Nat.add_lt_add_left cellIn _
        _ = (slot.val + 1) * cells.val := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ selected
    have cap : units.potential_deltas.length ≤ Usize.max := units.potential_deltas.length_ineq
    have addressFits := inside.le.trans cap
    have startFits : slot.val * cells.val ≤ Usize.max :=
      (Nat.le_add_right _ _).trans addressFits
    obtain ⟨start, startRun, startVal⟩ := spec_imp_exists
      (Usize.mul_spec (x := slot) (y := cells) startFits)
    obtain ⟨address, nextRun, nextVal⟩ := spec_imp_exists
      (Usize.add_spec (x := start) (y := i) (by simpa only [startVal] using addressFits))
    have addressVal : address.val = slot.val * cells.val + i.val := by omega
    have read : units.potential_deltas.index_usize address =
        ok (i32At units.potential_deltas (slot.val * cells.val + i.val)) := by
      simpa only [i32At, addressVal] using
        read_word units.potential_deltas address 0#i32 (by omega)
    refine ⟨IScalar.cast .I128 (i32At units.potential_deltas (slot.val * cells.val + i.val)), ?_,
      widen_i32 _, by rw [widen_i32]; exact i32_abs _⟩
    simp [kernel.unit_potential_at, startRun, nextRun, read]
  | Electrode i =>
    exact ⟨0#i128, rfl, rfl, by decide⟩

private theorem current_arithmetic (g : U32) (tail head drive : I128)
    (ht : tail.val.natAbs ≤ 2 ^ 32) (hh : head.val.natAbs ≤ 2 ^ 32)
    (hd : drive.val.natAbs ≤ 2 ^ 32) :
    ∃ drop volts current : I128, tail - head = ok drop ∧ drop + drive = ok volts ∧
      UScalar.hcast .I128 g * volts = ok current ∧
      current.val = (g.val : ℤ) * (tail.val - head.val + drive.val) := by
  have dropBound : (tail.val - head.val).natAbs ≤ 2 ^ 33 :=
    (Int.natAbs_sub_le _ _).trans (by omega)
  have dropFits := fits_i128 _ (dropBound.trans (by decide))
  obtain ⟨drop, subtract, dropValue⟩ := spec_imp_exists (I128.sub_spec dropFits.1 dropFits.2)
  have voltsBound : (drop.val + drive.val).natAbs ≤ 2 ^ 34 :=
    (Int.natAbs_add_le _ _).trans (by rw [dropValue]; omega)
  have voltsFits := fits_i128 _ (voltsBound.trans (by decide))
  obtain ⟨volts, add, voltsValue⟩ := spec_imp_exists (I128.add_spec voltsFits.1 voltsFits.2)
  have currentBound : ((UScalar.hcast .I128 g).val * volts.val).natAbs ≤ 2 ^ 66 := by
    rw [Int.natAbs_mul, widen_u32, Int.natAbs_natCast, voltsValue]
    exact (Nat.mul_le_mul (u32_abs g) voltsBound).trans_eq (by decide)
  have currentFits := fits_i128 _ (currentBound.trans (by decide))
  obtain ⟨current, multiply, currentValue⟩ := spec_imp_exists (I128.mul_spec currentFits.1 currentFits.2)
  exact ⟨drop, volts, current, subtract, add, multiply, by
    rw [currentValue, widen_u32, voltsValue, dropValue]⟩

private theorem base_current_at {faces : Slice Face} {load : ResistanceReplayLoad}
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (units : ResistanceUnitResponses)
    (f : Usize) (inside : f.val < faces.length)
    (tailIn : NodeInBounds cells electrodes faces.val[f.val].tail)
    (headIn : NodeInBounds cells electrodes faces.val[f.val].head) :
    ∃ value, kernel.base_current_numerator faces load f = ok value ∧
      value.val = currentNumerator load units none faces.val[f.val] f.val := by
  obtain ⟨tail, readTail, tailVal, ht⟩ := base_potential_word faces load shape _ tailIn
  obtain ⟨head, readHead, headVal, hh⟩ := base_potential_word faces load shape _ headIn
  let g := u32At load.conductance_numerators f.val
  let m := i32At load.motional_voltage f.val
  have gIn : f.val < load.conductance_numerators.length := by rwa [shape.conductance_shape]
  have mIn : f.val < load.motional_voltage.length := by rwa [shape.motion_shape]
  have readG : load.conductance_numerators.index_usize f = ok g :=
    read_word _ _ _ gIn
  have readM : load.motional_voltage.index_usize f = ok m := read_word _ _ _ mIn
  have hm : (IScalar.cast .I128 m).val.natAbs ≤ 2 ^ 32 := by
    rw [widen_i32]
    exact (i32_abs _).trans (by decide)
  obtain ⟨drop, volts, value, subtract, add, multiply, exactValue⟩ :=
    current_arithmetic g tail head (IScalar.cast .I128 m)
      (ht.trans (by decide)) (hh.trans (by decide)) hm
  refine ⟨value, ?_, ?_⟩
  · simp [kernel.base_current_numerator, read_slot faces f inside, readTail, readHead,
      readG, readM, subtract, add, multiply, lift]
  · rw [exactValue, tailVal, headVal, widen_i32]
    rfl

private theorem unit_current_at {faces : Slice Face} {load : ResistanceReplayLoad}
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (units : ResistanceUnitResponses) (slot : Usize) (selected : slot.val < units.face_ids.length)
    (unitShape : units.potential_deltas.length = units.face_ids.length * cells.val)
    (f : Usize) (inside : f.val < faces.length)
    (tailIn : NodeInBounds cells electrodes faces.val[f.val].tail)
    (headIn : NodeInBounds cells electrodes faces.val[f.val].head) :
    ∃ value, kernel.unit_current_numerator faces load units slot f = ok value ∧
      value.val = currentNumerator load units (some slot.val) faces.val[f.val] f.val := by
  obtain ⟨tail, readTail, tailVal, ht⟩ := unit_potential_word units slot selected unitShape _ tailIn
  obtain ⟨head, readHead, headVal, hh⟩ := unit_potential_word units slot selected unitShape _ headIn
  let g := u32At load.conductance_numerators f.val
  let face := units.face_ids.val[slot.val]?.getD 0#usize
  let drive : I128 := if f = face then UScalar.hcast .I128 load.voltage_denominator else 0#i128
  have readId : units.face_ids.index_usize slot = ok face := read_word _ _ _ selected
  have cellLen : Slice.len load.base_potential = cells :=
    UScalar.eq_of_val_eq (by simpa using shape.base_shape)
  have gIn : f.val < load.conductance_numerators.length := by rwa [shape.conductance_shape]
  have readG : load.conductance_numerators.index_usize f = ok g := read_word _ _ _ gIn
  have driveVal : drive.val = if f.val = face.val then (load.voltage_denominator.val : ℤ) else 0 := by
    by_cases eq : f.val = face.val <;> simp [drive, UScalar.eq_equiv, eq, widen_u32]
  have hd : drive.val.natAbs ≤ 2 ^ 32 := by
    rw [driveVal]
    split
    · simpa only [Int.natAbs_natCast] using u32_abs load.voltage_denominator
    · decide
  obtain ⟨drop, volts, value, subtract, add, multiply, exactValue⟩ :=
    current_arithmetic g tail head drive (ht.trans (by decide)) (hh.trans (by decide)) hd
  refine ⟨value, ?_, ?_⟩
  · have driveRun :
        (if f = face then ok (UScalar.hcast .I128 load.voltage_denominator) else ok 0#i128) =
          ok drive := by
      by_cases eq : f = face <;> simp [drive, eq]
    simp [kernel.unit_current_numerator, read_slot faces f inside, cellLen, readTail, readHead,
      readId, driveRun, readG, subtract, add, multiply, lift]
  · rw [exactValue, tailVal, headVal, driveVal, ← shape.base_shape]
    rfl

/-- The actual base-current helper returns the integer numerator at this original face. -/
theorem base_current_numerator_spec {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (admitted : Admitted p cells electrodes bits) (f : Usize)
    (inside : f.val < p.faces.length) :
    ∃ value, kernel.base_current_numerator p.faces p.load f = ok value ∧
      value.val = baseCurrentNumerator p ⟨f.val, inside⟩ :=
  base_current_at admitted.toReplayShape p.units f inside (admitted.face_tail ⟨f.val, inside⟩)
    (admitted.face_head ⟨f.val, inside⟩)

/-- The actual unit-current helper returns the homogeneous response's numerator. -/
theorem unit_current_numerator_spec {p : PreparedResistancePatch} {cells electrodes : Usize}
    {bits : Slice U64} (admitted : Admitted p cells electrodes bits) (slot : Usize)
    (selected : slot.val < p.units.face_ids.length)
    (f : Usize) (inside : f.val < p.faces.length) :
    ∃ value, kernel.unit_current_numerator p.faces p.load p.units slot f = ok value ∧
      value.val = unitCurrentNumerator p ⟨slot.val, selected⟩ ⟨f.val, inside⟩ :=
  unit_current_at admitted.toReplayShape p.units slot selected admitted.unit_shape f inside
    (admitted.face_tail ⟨f.val, inside⟩) (admitted.face_head ⟨f.val, inside⟩)

theorem conductance_denominator_spec (load : ResistanceReplayLoad)
    (fits : load.conductance_fraction_bits.val ≤ 31) :
    ∃ value, kernel.conductance_denominator load = ok value ∧
      value.val = (2 : ℤ) ^ load.conductance_fraction_bits.val := by
  obtain ⟨value, shift, exactValue, _⟩ :=
    spec_imp_exists (I128.ShiftLeft_spec 1#i128 load.conductance_fraction_bits (by omega))
  refine ⟨value, shift, ?_⟩
  have bound : (2 : ℤ) ^ load.conductance_fraction_bits.val ≤ 2 ^ 31 :=
    pow_le_pow_right₀ (by norm_num) fits
  have pos : 0 < (2 : ℤ) ^ load.conductance_fraction_bits.val := pow_pos (by norm_num) _
  have one : (1#i128 : I128).val = 1 := rfl
  rw [exactValue, one, Int.shiftLeft_eq, one_mul]
  have exactShift := bmod_pow_numBits_eq_of_lt .I128 ((2 : ℤ) ^ load.conductance_fraction_bits.val)
    (by change -(2^127 : ℤ) ≤ _; omega)
    (by change _ < (2^127 : ℤ); omega)
  simpa only [I128.size, I128.numBits] using exactShift

private theorem reset_rows_sound {input output : Slice I128}
    (run : kernel.reset_rows input = ok output) :
    RowsRepresent output input.length (fun _ => 0) := by
  let before : ℕ → ℤ := fun v => (input.val[v]?.getD 0#i128).val
  let body := fun s : Slice I128 × Usize => kernel.reset_rows_loop.body s.1 s.2
  let inv := fun s : Slice I128 × Usize =>
    RowsRepresent s.1 input.length (fun v => if v < s.2.val then 0 else before v)
  have initial : inv (input, 0#usize) :=
    ⟨rfl, fun v hv => by simp [before, List.getElem?_eq_getElem hv]⟩
  apply loop_sound body inv (fun rows => RowsRepresent rows input.length (fun _ => 0))
    _ (input, 0#usize) initial output
    (by simpa only [kernel.reset_rows, kernel.reset_rows_loop, body] using run)
  intro ⟨rows, cell⟩ state t step
  by_cases inside : cell.val < rows.length
  · obtain ⟨updated, access, setEq⟩ :=
      spec_imp_exists (Slice.update_spec rows cell 0#i128 inside)
    obtain ⟨next, advance, nextVal⟩ := next_index cell inside rows.length_ineq
    have stepEq : body (rows, cell) = ok (.cont (updated, next)) := by
      simp [body, kernel.reset_rows_loop.body, inside, access, advance]
    rw [stepEq] at step
    cases step
    change inv (updated, next)
    have update := state.set cell 0#i128
    rw [← setEq] at update
    have h : (fun v => if v = cell.val then (0#i128 : I128).val
          else if v < cell.val then 0 else before v) =
        fun v => if v < next.val then 0 else before v := by
      funext v
      by_cases same : v = cell.val
      · simp [same, nextVal]
      · have range : (v < cell.val) ↔ v < next.val := by omega
        simp [same, range]
    rw [h] at update
    exact update
  · have stepEq : body (rows, cell) = ok (.done rows) := by
      simp [body, kernel.reset_rows_loop.body, inside]
    rw [stepEq] at step
    cases step
    refine ⟨state.length, fun v hv => ?_⟩
    have early : v < cell.val := hv.trans_le (Nat.le_of_not_gt inside)
    simpa only [early, if_true] using state.row v hv

private def scatterEndpoint (add : Bool) (rows : Slice I128) (node : Node) (current : I128) :
    Result (Slice I128) :=
  match node with
  | .Electrode _ => ok rows
  | .Cell i => do
    let old ← rows.index_usize i
    let next ← if add then old + current else old - current
    rows.update i next

private theorem scatterEndpoint_sound {cells electrodes : Usize} {rows next : Slice I128}
    {m : ℕ → ℤ} (add : Bool) (node : Node) (current : I128)
    (valid : NodeInBounds cells electrodes node)
    (before : RowsRepresent rows cells.val m)
    (run : scatterEndpoint add rows node current = ok next) :
    RowsRepresent next cells.val
      (fun v => m v + nodeIncidence node v * (if add then current.val else -current.val)) := by
  cases node with
  | Electrode i =>
    have eq : rows = next := by simpa [scatterEndpoint] using run
    simpa [← eq, nodeIncidence] using before
  | Cell i =>
    have inside : i.val < rows.length := before.length ▸ valid
    let word := rows.val[i.val]
    have access : rows.index_usize i = ok word := read_slot rows i inside
    simp only [scatterEndpoint, access, bind_tc_ok] at run
    obtain ⟨updated, arithRun, update⟩ := bind_success run
    have wordValue : word.val = m i.val := before.row i.val inside
    have updatedValue : updated.val = word.val + (if add then current.val else -current.val) := by
      cases add with
      | false =>
        have law := IScalar.sub_equiv word current
        rw [show word - current = ok updated from arithRun] at law
        exact law.2.1.trans (sub_eq_add_neg _ _)
      | true =>
        have law := IScalar.add_equiv word current
        rw [show word + current = ok updated from arithRun] at law
        exact law.2.1
    obtain ⟨out, updateRun, result⟩ := spec_imp_exists (Slice.update_spec rows i updated inside)
    rw [updateRun] at update
    cases update
    have exactRow : (fun v => if v = i.val then updated.val else m v) =
        fun v => m v + nodeIncidence (.Cell i) v * (if add then current.val else -current.val) := by
      funext v
      by_cases same : v = i.val
      · simp [same, nodeIncidence, updatedValue, wordValue]
      · simp [same, Ne.symm same, nodeIncidence]
    have rows := before.set i updated
    rwa [exactRow, ← result] at rows

private theorem scatter_face_sound {cells electrodes : Usize} {rows next : Slice I128}
    {m : ℕ → ℤ} (face : Face) (current : I128)
    (tailIn : NodeInBounds cells electrodes face.tail)
    (headIn : NodeInBounds cells electrodes face.head)
    (before : RowsRepresent rows cells.val m)
    (run : kernel.scatter_face rows face current = ok next) :
    RowsRepresent next cells.val (fun v => m v +
      (nodeIncidence face.tail v - nodeIncidence face.head v) * current.val) := by
  have expanded : kernel.scatter_face rows face current = (do
      let raised ← scatterEndpoint true rows face.tail current
      scatterEndpoint false raised face.head current) := by
    cases t : face.tail <;> cases h : face.head <;>
      simp [kernel.scatter_face, scatterEndpoint, t, h]
  rw [expanded] at run
  obtain ⟨raised, tailRun, headRun⟩ := bind_success run
  have raisedRep := scatterEndpoint_sound true face.tail current tailIn before tailRun
  have adjusted := scatterEndpoint_sound false face.head current headIn raisedRep headRun
  have total : (fun v => (m v + nodeIncidence face.tail v * (if true then current.val else -current.val)) +
          nodeIncidence face.head v * (if false then current.val else -current.val)) =
      fun v => m v + (nodeIncidence face.tail v - nodeIncidence face.head v) * current.val := by
    funext v
    rw [if_pos rfl, if_neg (by decide), sub_mul, mul_neg]
    omega
  rwa [total] at adjusted

private def replayAt (faces : Slice Face) (load : ResistanceReplayLoad)
    (units : ResistanceUnitResponses) (slot : Option Usize) (f : Fin faces.length) : ℤ :=
  currentNumerator load units (slot.map (·.val)) faces.val[f.val] f.val

private theorem scatter_rows_sound {faces : Slice Face} {load : ResistanceReplayLoad}
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (endpoints : ∀ f : Fin faces.length,
      NodeInBounds cells electrodes faces.val[f.val].tail ∧
      NodeInBounds cells electrodes faces.val[f.val].head)
    (units : ResistanceUnitResponses) (unit : Option Usize)
    (selected : ∀ u, unit = some u → u.val < units.face_ids.length)
    (unitShape : units.potential_deltas.length = units.face_ids.length * cells.val)
    {rows next : Slice I128} (before : RowsRepresent rows cells.val (fun _ => 0))
    (run : kernel.scatter_rows faces load units unit rows = ok next) :
    RowsRepresent next cells.val (partialBalance faces (replayAt faces load units unit) faces.length) := by
  let current := replayAt faces load units unit
  let body := fun s : Slice I128 × Usize => kernel.scatter_rows_loop.body faces
    load.conductance_fraction_bits load.conductance_numerators load.voltage_denominator
    load.base_potential load.electrode_potential load.motional_voltage load.port_inflow
    units.face_ids units.potential_deltas unit s.1 s.2
  let inv := fun s : Slice I128 × Usize =>
    s.2.val ≤ faces.length ∧ RowsRepresent s.1 cells.val (partialBalance faces current s.2.val)
  have initial : inv (rows, 0#usize) := ⟨Nat.zero_le _, by
    change RowsRepresent rows cells.val (partialBalance faces current 0)
    have empty : partialBalance faces current 0 = fun _ => 0 := by
      funext v
      simp [partialBalance]
    rw [empty]
    exact before⟩
  apply loop_sound body inv (fun out => RowsRepresent out cells.val (partialBalance faces current faces.length))
    _ (rows, 0#usize) initial next
    (by simpa only [kernel.scatter_rows, kernel.scatter_rows_loop, body] using run)
  intro ⟨scratch, i⟩ state t step
  have beforeI := state.2
  by_cases inside : i.val < faces.length
  · obtain ⟨tailIn, headIn⟩ := endpoints ⟨i.val, inside⟩
    obtain ⟨j, advance, nextVal⟩ := next_index i inside faces.length_ineq
    obtain ⟨value, valueRun, valueEq⟩ : ∃ value,
        (match unit with
        | none => kernel.base_current_numerator faces load i
        | some u => kernel.unit_current_numerator faces load units u i) = ok value ∧
          value.val = current ⟨i.val, inside⟩ := by
      cases hm : unit with
      | none =>
        simpa only [current, replayAt, hm, Option.map_none] using
          base_current_at shape units i inside tailIn headIn
      | some u =>
        simpa only [current, replayAt, hm, Option.map_some] using
          unit_current_at shape units u (selected u hm) unitShape
          i inside tailIn headIn
    have bodyRun :
        body (scratch, i) = (do
          let adjusted ← kernel.scatter_face scratch faces.val[i.val] value
          ok (.cont (adjusted, j))) := by
      have read := read_slot faces i inside
      cases hm : unit <;> simp [hm] at valueRun <;>
        simp [body, kernel.scatter_rows_loop.body, inside, hm, valueRun, read, advance]
    rw [bodyRun] at step
    obtain ⟨adjusted, scatterRun, step⟩ := bind_success step
    cases step
    have stepRep := scatter_face_sound faces.val[i.val] value tailIn headIn beforeI scatterRun
    have stepValue : (fun v => partialBalance faces current i.val v +
        (nodeIncidence faces.val[i.val].tail v - nodeIncidence faces.val[i.val].head v) *
          current ⟨i.val, inside⟩) = partialBalance faces current j.val := by
      funext v
      rw [nextVal, partialBalance_step faces current inside v]
    rw [valueEq, stepValue] at stepRep
    exact ⟨by rw [nextVal]; omega, stepRep⟩
  · have stop : body (scratch, i) = ok (.done scratch) := by
      simp [body, kernel.scatter_rows_loop.body, inside]
    rw [stop] at step
    cases step
    have atEnd : i.val = faces.length := Nat.le_antisymm state.1 (Nat.le_of_not_gt inside)
    simpa only [atEnd] using beforeI

private def expectedRow (load : ResistanceReplayLoad) (unit : Option Usize)
    (cell : ℕ) : ℤ :=
  match unit with
  | none => (i64At load.port_inflow cell).val
  | some _ => 0

private theorem first_bad_row_sound {load : ResistanceReplayLoad}
    (unit : Option Usize) {cells : Usize} {rows : Slice I128} {m : ℕ → ℤ}
    (portShape : load.port_inflow.length = cells.val) (represented : RowsRepresent rows cells.val m)
    (run : kernel.first_bad_row load unit rows = ok none) :
    ∀ v : Fin cells.val, m v.val = expectedRow load unit v.val := by
  let body := kernel.first_bad_row_loop.body load.port_inflow unit rows
  have traversed : loop body 0#usize = ok none := by
    simpa only [kernel.first_bad_row, kernel.first_bad_row_loop, body] using run
  have stepBody (i : Usize) (inside : i.val < rows.length) :
      ∃ next : Usize, next.val = i.val + 1 ∧
        body i = if m i.val = expectedRow load unit i.val then ok (.cont next)
          else ok (.done (some i)) := by
    have portIn : i.val < load.port_inflow.length := by
      rw [portShape, ← represented.length]
      exact inside
    obtain ⟨next, advance, nextVal⟩ := next_index i inside rows.length_ineq
    have readPort : load.port_inflow.index_usize i = ok (i64At load.port_inflow i.val) :=
      read_word _ _ _ portIn
    refine ⟨next, nextVal, ?_⟩
    cases hu : unit <;>
      simp [body, kernel.first_bad_row_loop.body, inside, read_slot rows i inside, hu,
        readPort, advance, expectedRow, represented.row i.val inside]
  have inspected : ∀ i, 0 ≤ i → i < rows.length → m i = expectedRow load unit i := by
    apply scan_sound body 0#usize rows.length (fun v => m v = expectedRow load unit v) none
      _ _ traversed
    · intro i j step
      by_cases inside : i.val < rows.length
      · obtain ⟨next, nextVal, ran⟩ := stepBody i inside
        by_cases same : m i.val = expectedRow load unit i.val
        · have eq : next = j := by simpa [ran, same] using step
          exact ⟨eq ▸ nextVal, same⟩
        · simp [ran, same] at step
      · simp [body, kernel.first_bad_row_loop.body, inside] at step
    · intro i stop
      by_contra! inside
      obtain ⟨next, _, ran⟩ := stepBody i inside
      by_cases same : m i.val = expectedRow load unit i.val <;> simp [ran, same] at stop
  intro v
  exact inspected v.val (Nat.zero_le _) (by rw [represented.length]; exact v.isLt)

private theorem check_rows_sound {faces : Slice Face} {load : ResistanceReplayLoad}
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (endpoints : ∀ f : Fin faces.length,
      NodeInBounds cells electrodes faces.val[f.val].tail ∧
      NodeInBounds cells electrodes faces.val[f.val].head)
    (units : ResistanceUnitResponses) (unit : Option Usize)
    (selected : ∀ u, unit = some u → u.val < units.face_ids.length)
    (unitShape : units.potential_deltas.length = units.face_ids.length * cells.val)
    {scratch final : Slice I128} (size : scratch.length = cells.val) {bad : Option Usize}
    (run : kernel.check_rows faces load units unit scratch = ok (bad, final)) :
    final.length = cells.val ∧
      (bad = none → ∀ v : Fin cells.val,
        partialBalance faces (replayAt faces load units unit) faces.length v.val =
          expectedRow load unit v.val) := by
  simp only [kernel.check_rows] at run
  obtain ⟨reset, resetRun, run⟩ := bind_success run
  have zero := reset_rows_sound resetRun
  rw [size] at zero
  obtain ⟨scatter, scatterRun, run⟩ := bind_success run
  have sums := scatter_rows_sound shape endpoints units unit selected unitShape zero scatterRun
  obtain ⟨found, compare, run⟩ := bind_success run
  have same : (found, scatter) = (bad, final) := by simpa using run
  cases same
  exact ⟨sums.length, fun accepted =>
    first_bad_row_sound unit shape.ports_shape sums (by simpa only [accepted] using compare)⟩

private instance nodeInBoundsDecidable (cells electrodes : Usize) (node : Node) :
    Decidable (NodeInBounds cells electrodes node) :=
  match node with
  | .Cell i => inferInstanceAs (Decidable (i.val < cells.val))
  | .Electrode i => inferInstanceAs (Decidable (i.val < electrodes.val))

private theorem node_in_bounds_word (node : Node) (cells electrodes : Usize) :
    kernel.node_in_bounds node cells electrodes = ok (decide (NodeInBounds cells electrodes node)) := by
  cases node <;> simp [kernel.node_in_bounds, NodeInBounds, UScalar.lt_equiv]

private def FaceChecked (faces : Slice Face) (bits : Slice U64) (load : ResistanceReplayLoad)
    (cells electrodes : Usize) (i : ℕ) : Prop :=
  ∀ hi : i < faces.length,
    NodeInBounds cells electrodes (faces.val[i]'hi).tail ∧
    NodeInBounds cells electrodes (faces.val[i]'hi).head ∧
    conductance.matches (u64At bits i) (u32At load.conductance_numerators i)
      load.conductance_fraction_bits = ok true

private theorem check_faces_sound {faces : Slice Face} {bits : Slice U64}
    {cells electrodes : Usize} {load : ResistanceReplayLoad}
    (shape : ReplayShape faces load cells electrodes) (bitShape : bits.length = faces.length)
    (run : kernel.check_faces faces bits cells electrodes load = ok (core.result.Result.Ok ())) :
    ∀ i : Fin faces.length, FaceChecked faces bits load cells electrodes i.val := by
  let body := kernel.check_faces_loop.body faces bits cells electrodes
    load.conductance_fraction_bits load.conductance_numerators
  have traversed : loop body 0#usize = ok (core.result.Result.Ok ()) := by
    simpa only [kernel.check_faces, kernel.check_faces_loop, body] using run
  have accepted : ∀ k, 0 ≤ k → k < faces.length → FaceChecked faces bits load cells electrodes k := by
    apply scan_sound body 0#usize faces.length (FaceChecked faces bits load cells electrodes)
      (core.result.Result.Ok ()) _ _ traversed
    · intro i next step
      by_cases inside : i.val < faces.length
      · have readFace := read_slot faces i inside
        have bitIn : i.val < bits.length := by rwa [bitShape]
        have gIn : i.val < load.conductance_numerators.length := by rwa [shape.conductance_shape]
        have readBits : bits.index_usize i = ok (u64At bits i.val) := read_word _ _ _ bitIn
        have readG : load.conductance_numerators.index_usize i = ok (u32At load.conductance_numerators i.val) :=
          read_word _ _ _ gIn
        by_cases tailIn : NodeInBounds cells electrodes faces.val[i.val].tail
        · by_cases headIn : NodeInBounds cells electrodes faces.val[i.val].head
          · obtain ⟨j, advance, indexVal⟩ := next_index i inside faces.length_ineq
            have branch : body i = (do
                let accepted ← conductance.matches (u64At bits i.val)
                  (u32At load.conductance_numerators i.val) load.conductance_fraction_bits
                if accepted then ok (.cont j)
                else ok (.done (core.result.Result.Err (.Conductance i)))) := by
              simp [body, kernel.check_faces_loop.body, inside, readFace, node_in_bounds_word,
                tailIn, headIn, readBits, readG, advance]
            rw [branch] at step
            obtain ⟨passes, matched, step⟩ := bind_success step
            cases passes with
            | false => simp at step
            | true =>
              simp only [if_true, Result.ok.injEq, ControlFlow.cont.injEq] at step
              subst next
              exact ⟨indexVal, fun _ => ⟨tailIn, headIn, matched⟩⟩
          · simp [body, kernel.check_faces_loop.body, inside, readFace, node_in_bounds_word,
              tailIn, headIn] at step
        · simp [body, kernel.check_faces_loop.body, inside, readFace, node_in_bounds_word,
            tailIn] at step
      · simp [body, kernel.check_faces_loop.body, inside] at step
    · intro i done
      by_contra! inside
      have readFace := read_slot faces i inside
      have bitIn : i.val < bits.length := by rwa [bitShape]
      have gIn : i.val < load.conductance_numerators.length := by rwa [shape.conductance_shape]
      have readBits : bits.index_usize i = ok (u64At bits i.val) := read_word _ _ _ bitIn
      have readG : load.conductance_numerators.index_usize i = ok (u32At load.conductance_numerators i.val) :=
        read_word _ _ _ gIn
      obtain ⟨j, advance, _⟩ := next_index i inside faces.length_ineq
      by_cases tailIn : NodeInBounds cells electrodes faces.val[i.val].tail <;>
        by_cases headIn : NodeInBounds cells electrodes faces.val[i.val].head <;>
        simp [body, kernel.check_faces_loop.body, inside, readFace, node_in_bounds_word,
          tailIn, headIn, readBits, readG, advance] at done
      obtain ⟨answer, _, done⟩ := bind_success done
      cases answer <;> simp at done
  exact fun i => accepted i.val (Nat.zero_le _) i.isLt

private theorem duplicate_unit_face_sound (ids : Slice Usize) (slot face : Usize)
    (inside : slot.val ≤ ids.length) (run : kernel.duplicate_unit_face ids slot face = ok false) :
    ∀ j : Fin ids.length, j.val < slot.val → ids.val[j.val].val ≠ face.val := by
  let body := kernel.duplicate_unit_face_loop.body ids slot face
  have traversed : loop body 0#usize = ok false := by
    simpa only [kernel.duplicate_unit_face, kernel.duplicate_unit_face_loop, body] using run
  have checked : ∀ k, 0 ≤ k → k < slot.val →
      ∀ hk : k < ids.length, (ids.val[k]'hk).val ≠ face.val := by
    apply scan_sound body 0#usize slot.val
      (fun k => ∀ hk : k < ids.length, (ids.val[k]'hk).val ≠ face.val) false
      _ _ traversed
    · intro i next step
      by_cases prior : i.val < slot.val
      · have existsI := prior.trans_le inside
        obtain ⟨j, advance, indexVal⟩ := next_index i existsI ids.length_ineq
        by_cases same : ids.val[i.val].val = face.val
        · simp [body, kernel.duplicate_unit_face_loop.body, UScalar.lt_equiv, prior,
            read_slot ids i existsI, UScalar.eq_equiv, same] at step
        · have nextRun : body i = ok (.cont j) := by
            simp [body, kernel.duplicate_unit_face_loop.body, UScalar.lt_equiv, prior,
              read_slot ids i existsI, UScalar.eq_equiv, same, advance]
          rw [nextRun] at step
          cases step
          exact ⟨indexVal, fun _ => same⟩
      · simp [body, kernel.duplicate_unit_face_loop.body, UScalar.lt_equiv, prior] at step
    · intro i stop
      by_contra! prior
      have existsI := prior.trans_le inside
      obtain ⟨j, advance, _⟩ := next_index i existsI ids.length_ineq
      by_cases same : ids.val[i.val].val = face.val <;>
        simp [body, kernel.duplicate_unit_face_loop.body, UScalar.lt_equiv, prior,
          read_slot ids i existsI, UScalar.eq_equiv, same, advance] at stop
  exact fun j earlier => checked j.val (Nat.zero_le _) earlier j.isLt

private abbrev NativeStatus := core.result.Result Unit ResistancePatchError

private def UnitChecked (faces : Slice Face) (load : ResistanceReplayLoad)
    (units : ResistanceUnitResponses) (cells : Usize) (i : Fin units.face_ids.length) : Prop :=
  let face := units.face_ids.val[i.val]?.getD 0#usize
  face.val < faces.length ∧
    (∀ j : Fin units.face_ids.length, j.val < i.val → units.face_ids.val[j.val].val ≠ face.val) ∧
    ∀ v : Fin cells.val,
      partialBalance faces (fun f => currentNumerator load units (some i.val) faces.val[f.val] f.val)
        faces.length v.val = 0

private theorem check_units_sound {faces : Slice Face} {load : ResistanceReplayLoad}
    {cells electrodes : Usize} (shape : ReplayShape faces load cells electrodes)
    (endpoints : ∀ f : Fin faces.length,
      NodeInBounds cells electrodes faces.val[f.val].tail ∧
      NodeInBounds cells electrodes faces.val[f.val].head)
    (units : ResistanceUnitResponses)
    (unitShape : units.potential_deltas.length = units.face_ids.length * cells.val)
    {initial output : Slice I128} (size : initial.length = cells.val)
    (run : kernel.check_units faces load units initial = ok (core.result.Result.Ok (), output)) :
    ∀ i : Fin units.face_ids.length, UnitChecked faces load units cells i := by
  let body := fun s : Slice I128 × Usize => kernel.check_units_loop.body faces
    load.conductance_fraction_bits load.conductance_numerators load.voltage_denominator
    load.base_potential load.electrode_potential load.motional_voltage load.port_inflow
    units.face_ids units.potential_deltas s.1 s.2
  let inv := fun s : Slice I128 × Usize => s.1.length = cells.val ∧
    ∀ i : Fin units.face_ids.length, i.val < s.2.val → UnitChecked faces load units cells i
  let post := fun r : NativeStatus × Slice I128 => r.1 = core.result.Result.Ok () →
    ∀ i : Fin units.face_ids.length, UnitChecked faces load units cells i
  have start : inv (initial, 0#usize) := ⟨size, fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  apply loop_sound body inv post _ (initial, 0#usize) start (core.result.Result.Ok (), output)
    (by simpa only [kernel.check_units, kernel.check_units_loop, body] using run) rfl
  intro ⟨scratch, slot⟩ state t step
  by_cases inside : slot.val < units.face_ids.length
  · let face := units.face_ids.val[slot.val]?.getD 0#usize
    have readFace : units.face_ids.index_usize slot = ok face := read_word _ _ _ inside
    by_cases bounded : face.val < faces.length
    · have below : ¬ faces.length ≤ face.val := Nat.not_le_of_lt bounded
      simp only [body, kernel.check_units_loop.body, UScalar.lt_equiv, Slice.len_val, inside,
        if_true, readFace, bind_tc_ok, ge_iff_le, UScalar.le_equiv, below, if_false] at step
      obtain ⟨duplicate, dupRun, step⟩ := bind_success step
      cases duplicate with
      | true =>
        simp only [if_true] at step
        cases step
        simp [post]
      | false =>
        simp only [Bool.false_eq_true, if_false] at step
        obtain ⟨⟨bad, scattered⟩, checked, step⟩ := bind_success step
        cases bad with
        | some cell =>
          cases step
          simp [post]
        | none =>
          obtain ⟨next, advance, nextVal⟩ := next_index slot inside units.face_ids.length_ineq
          simp only [advance, bind_tc_ok] at step
          cases step
          have rows := check_rows_sound shape endpoints units (some slot)
            (fun u same => (Option.some.inj same).symm ▸ inside) unitShape state.1 checked
          have unique := duplicate_unit_face_sound units.face_ids slot face inside.le dupRun
          have here : UnitChecked faces load units cells ⟨slot.val, inside⟩ := by
            refine ⟨bounded, unique, fun v => ?_⟩
            exact rows.2 rfl v
          refine ⟨rows.1, fun i earlier => ?_⟩
          change i.val < next.val at earlier
          by_cases same : i.val = slot.val
          · have index : i = ⟨slot.val, inside⟩ := Fin.ext same
            exact index ▸ here
          · have prior : i.val < slot.val := by omega
            exact state.2 i prior
    · have finish : body (scratch, slot) = ok (.done
          (core.result.Result.Err (.UnitFace slot), scratch)) := by
        simp [body, kernel.check_units_loop.body, UScalar.lt_equiv, UScalar.le_equiv,
          inside, readFace, Nat.le_of_not_gt bounded]
      rw [finish] at step
      cases step
      simp [post]
  · have finish : body (scratch, slot) = ok (.done (core.result.Result.Ok (), scratch)) := by
      simp [body, kernel.check_units_loop.body, inside]
    rw [finish] at step
    cases step
    intro _ i
    exact state.2 i (i.isLt.trans_le (Nat.le_of_not_gt inside))

private theorem units_cover_cells_sound (units : ResistanceUnitResponses) (cells : Usize)
    (run : kernel.units_cover_cells units cells = ok true) :
    units.potential_deltas.length = units.face_ids.length * cells.val := by
  let rows := Slice.len units.face_ids
  let words := Slice.len units.potential_deltas
  change words.val = rows.val * cells.val
  change (if rows = 0#usize then ok (decide (words = 0#usize)) else do
      let q ← words / rows
      if q = cells then
        let r ← words % rows
        ok (decide (r = 0#usize))
      else ok false) = ok true at run
  by_cases empty : rows.val = 0
  · have noRows : rows = 0#usize := UScalar.eq_of_val_eq empty
    have wordEmpty : words.val = 0 := by
      have zero : words = 0#usize := by simpa only [noRows, if_true, Result.ok.injEq,
        decide_eq_true_eq] using run
      exact congrArg UScalar.val zero
    rw [empty, wordEmpty, zero_mul]
  · have nonempty : rows ≠ 0#usize := fun h => empty (congrArg UScalar.val h)
    obtain ⟨cols, div, colVal⟩ := spec_imp_exists (Usize.div_spec words (y := rows) empty)
    by_cases same : cols = cells
    · obtain ⟨remainder, rem, remVal⟩ := spec_imp_exists (Usize.rem_spec words (y := rows) empty)
      have zero : remainder.val = 0 := by
        have h : remainder = 0#usize := by
          simpa only [nonempty, if_false, div, bind_tc_ok, same, if_true, rem,
            Result.ok.injEq, decide_eq_true_eq] using run
        exact congrArg UScalar.val h
      have exactCols : words.val / rows.val = cells.val := colVal.symm.trans (congrArg UScalar.val same)
      have exactRem : words.val % rows.val = 0 := remVal.symm.trans zero
      simpa only [exactCols, exactRem, zero_add] using (Nat.mod_add_div words.val rows.val).symm
    · simp only [nonempty, if_false, div, bind_tc_ok, same, Result.ok.injEq] at run
      cases run

private theorem preflight_sound {faces : Slice Face} {cells electrodes : Usize}
    {load : ResistanceReplayLoad} {units : ResistanceUnitResponses}
    (run : kernel.preflight faces.len cells electrodes load units = ok (.Ok ())) :
    ReplayShape faces load cells electrodes ∧
    load.conductance_fraction_bits.val ≤ 31 ∧ 0 < load.voltage_denominator.val ∧
    units.face_ids.length ≤ 64 ∧ units.potential_deltas.length = units.face_ids.length * cells.val := by
  simp only [kernel.preflight, bne_iff_ne, UScalar.eq_equiv, UScalar.lt_equiv, Slice.len_val,
    kernel.MAX_UNITS] at run
  by_cases baseShape : load.base_potential.length = cells.val <;> simp [baseShape] at run
  by_cases electrodeShape : load.electrode_potential.length = electrodes.val <;> simp [electrodeShape] at run
  by_cases motionShape : load.motional_voltage.length = faces.length <;> simp [motionShape] at run
  by_cases portShape : load.port_inflow.length = cells.val <;> simp [portShape] at run
  by_cases conductanceShape : load.conductance_numerators.length = faces.length <;> simp [conductanceShape] at run
  by_cases Vzero : load.voltage_denominator.val = 0 <;> simp [Vzero] at run
  by_cases qTooLarge : 31 < load.conductance_fraction_bits.val <;> simp [qTooLarge] at run
  by_cases tooMany : 64 < units.face_ids.length <;> simp [tooMany] at run
  have shape : ReplayShape faces load cells electrodes :=
    ⟨baseShape, electrodeShape, motionShape, portShape, conductanceShape⟩
  obtain ⟨covers, coversRun, run⟩ := bind_success run
  cases covers with
  | false => simp at run
  | true =>
    exact ⟨shape, Nat.le_of_not_gt qTooLarge, Nat.pos_of_ne_zero Vzero,
      Nat.le_of_not_gt tooMany, units_cover_cells_sound units cells coversRun⟩

/-- Successful native admission authenticates the referenced faces and every base and unit row. -/
theorem admit_sound {faces : Slice Face} {bits : Slice U64} {cells electrodes : Usize}
    {load : ResistanceReplayLoad} {units : ResistanceUnitResponses} {scratch final : Slice I128}
    {p : PreparedResistancePatch}
    (run : kernel.admit faces bits cells electrodes load units scratch =
      ok (.Ok p, final)) :
    p = ⟨faces, load, units⟩ ∧ Admitted p cells electrodes bits := by
  simp only [kernel.admit, bne_iff_ne] at run
  by_cases bitsShape : bits.length = faces.length <;> simp [bitsShape] at run
  by_cases size : scratch.length = cells.val <;> simp [size] at run
  obtain ⟨preflight, preflightRun, run⟩ := bind_success run
  cases preflight with
  | Err err => simp at run
  | Ok payload =>
    cases payload
    obtain ⟨shape, fraction, denominator, count, unitShape⟩ := preflight_sound preflightRun
    obtain ⟨faceStatus, facesRun, run⟩ := bind_success run
    cases faceStatus with
    | Err err => simp at run
    | Ok payload =>
      cases payload
      have checked := check_faces_sound shape bitsShape facesRun
      have endpoints (f : Fin faces.length) :
          NodeInBounds cells electrodes faces.val[f.val].tail ∧
          NodeInBounds cells electrodes faces.val[f.val].head :=
        ⟨(checked f f.isLt).1, (checked f f.isLt).2.1⟩
      obtain ⟨⟨bad, scratch1⟩, baseRun, run⟩ := bind_success run
      cases bad with
      | some cell => simp at run
      | none =>
        have rows := check_rows_sound shape endpoints units none (by simp) unitShape size baseRun
        obtain ⟨⟨unitStatus, scratch2⟩, unitRun, run⟩ := bind_success run
        cases unitStatus with
        | Err err => simp at run
        | Ok payload =>
          cases payload
          let original : PreparedResistancePatch := ⟨faces, load, units⟩
          have same : original = p := (Result.ok.inj run |> Prod.mk.inj).1 |> core.result.Result.Ok.inj
          subst p
          have admittedUnits := check_units_sound shape endpoints units unitShape rows.1 unitRun
          refine ⟨rfl, {
            toReplayShape := shape
            bits_shape := bitsShape
            fraction_bits := fraction
            denominator_pos := denominator
            unit_count := count
            face_tail := fun f => (endpoints f).1
            face_head := fun f => (endpoints f).2
            matched := fun f => (checked f f.isLt).2.2
            unit_shape := unitShape
            unit_face := fun i => (admittedUnits i).1
            distinct_units := ?_
            base := ?_
            unit := ?_
          }⟩
          · intro i j same
            apply Fin.ext
            rcases lt_trichotomy i.val j.val with less | eq | more
            · exact False.elim ((admittedUnits j).2.1 i less (by
                simpa [unitFace, List.getElem?_eq_getElem i.isLt] using same))
            · exact eq
            · exact False.elim ((admittedUnits i).2.1 j more (by
                simpa [unitFace, List.getElem?_eq_getElem j.isLt] using same.symm))
          · intro v
            rw [← partialBalance_full]
            exact rows.2 rfl v
          · intro i v
            rw [← partialBalance_full]
            exact (admittedUnits i).2.2 v

end Max.ResistancePatchAdmission

/-- info: 'Max.ResistancePatchAdmission.admit_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.admit_sound

/-- info: 'Max.ResistancePatchAdmission.base_current_numerator_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.base_current_numerator_spec

/-- info: 'Max.ResistancePatchAdmission.unit_current_numerator_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.unit_current_numerator_spec

/-- info: 'Max.ResistancePatchAdmission.conductance_denominator_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.conductance_denominator_spec

/-- info: 'Max.ResistancePatchAdmission.matched_scatter_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.matched_scatter_bounds

/-- info: 'Max.ResistancePatchAdmission.scatter_i128_fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchAdmission.scatter_i128_fits
