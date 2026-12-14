import Mhd.Replay.MidpointReplayArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The extracted midpoint accumulator and its exact ledger. -/

namespace Mhd.MidpointReplayLedger

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.Midpoint.midpoint_replay.kernel
open Mhd.MidpointReplayArithmetic
open scoped BigOperators

set_option autoImplicit false

/-- A total slice accessor for sums over natural indices. -/
def entry {α : Type} (xs : Slice α) (i : ℕ) (fallback : α) : α :=
  xs.val[i]?.getD fallback

private theorem read_entry {α : Type} (xs : Slice α) (i : Usize) (d : α)
    (inside : i.val < xs.length) : xs.index_usize i = ok (entry xs i.val d) := by
  simp [entry, Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem write_entry {α : Type} (xs : Slice α) (i : Usize) (x : α)
    (inside : i.val < xs.length) : xs.update i x = ok (xs.set i x) := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Slice.update_spec xs i x inside)
  exact run

private theorem entry_set {α : Type} (xs : Slice α) (i : Usize) (x d : α) (j : ℕ)
    (inside : i.val < xs.length) :
    entry (xs.set i x) j d = if i.val = j then x else entry xs j d := by
  by_cases same : i.val = j
  · subst j
    simp [entry, Slice.set, Slice.setAtNat, inside]
  · simp [entry, Slice.set, Slice.setAtNat, same]

def zeroRow : Row := ⟨0#i128, 0#u128⟩

def rowCharge (rows : Slice Row) (v : ℕ) : ℤ := (entry rows v zeroRow).charge.val

def rowHeat (rows : Slice Row) (v : ℕ) : ℕ := (entry rows v zeroRow).heat.val

def SignedFits (x : ℤ) : Prop := I128.min ≤ x ∧ x ≤ I128.max

/-- The five representability checks made before either row is written. -/
structure UpdateFits (tail head : Row) (gap : U128) (terms : Terms) : Prop where
  tailCharge : SignedFits (tail.charge.val - terms.delta.val)
  headCharge : SignedFits (head.charge.val + terms.delta.val)
  tailHeat : tail.heat.val + terms.owner.val ≤ U128.max
  headHeat : head.heat.val + terms.owner.val ≤ U128.max
  gap : gap.val + terms.gap.val ≤ U128.max

structure UpdateValues (tail head : Row) (gap : U128) (terms : Terms)
    (nextTail nextHead : Row) (nextGap : U128) : Prop where
  tailCharge : nextTail.charge.val = tail.charge.val - terms.delta.val
  headCharge : nextHead.charge.val = head.charge.val + terms.delta.val
  tailHeat : nextTail.heat.val = tail.heat.val + terms.owner.val
  headHeat : nextHead.heat.val = head.heat.val + terms.owner.val
  gap : nextGap.val = gap.val + terms.gap.val

/-- The extracted update succeeds exactly when every new word fits. -/
theorem apply_terms_spec (tail head : Row) (gap : U128) (terms : Terms) :
    apply_terms tail head gap terms ⦃ out =>
      match out with
      | none => ¬ UpdateFits tail head gap terms
      | some (t, h, w) => UpdateFits tail head gap terms ∧ UpdateValues tail head gap terms t h w ⦄ := by
  have tc := I128.checked_sub_bv_spec tail.charge terms.delta
  have th := U128.checked_add_bv_spec tail.heat terms.owner
  have hc := I128.checked_add_bv_spec head.charge terms.delta
  have hh := U128.checked_add_bv_spec head.heat terms.owner
  have gg := U128.checked_add_bv_spec gap terms.gap
  simp only [apply_terms, lift, bind_tc_ok]
  cases htc : I128.checked_sub tail.charge terms.delta with
  | none =>
    simp only [I128.checked_sub] at htc
    rw [htc] at tc
    exact (spec_ok _).mpr (fun fits => tc fits.tailCharge)
  | some tCharge =>
    simp only [I128.checked_sub] at htc
    rw [htc] at tc
    cases hth : U128.checked_add tail.heat terms.owner with
    | none =>
      rw [hth] at th
      exact (spec_ok _).mpr (fun fits => (not_le_of_gt th) fits.tailHeat)
    | some tHeat =>
      rw [hth] at th
      cases hhc : I128.checked_add head.charge terms.delta with
      | none =>
        simp only [I128.checked_add] at hhc
        rw [hhc] at hc
        exact (spec_ok _).mpr (fun fits => hc fits.headCharge)
      | some hCharge =>
        simp only [I128.checked_add] at hhc
        rw [hhc] at hc
        cases hhh : U128.checked_add head.heat terms.owner with
        | none =>
          rw [hhh] at hh
          exact (spec_ok _).mpr (fun fits => (not_le_of_gt hh) fits.headHeat)
        | some hHeat =>
          rw [hhh] at hh
          cases hgg : U128.checked_add gap terms.gap with
          | none =>
            rw [hgg] at gg
            exact (spec_ok _).mpr (fun fits => (not_le_of_gt gg) fits.gap)
          | some next =>
            rw [hgg] at gg
            exact (spec_ok _).mpr
              ⟨⟨⟨tc.1, tc.2.1⟩, ⟨hc.1, hc.2.1⟩, th.1, hh.1, gg.1⟩,
                ⟨tc.2.2.1, hc.2.2.1, th.2.1, hh.2.1, gg.2.1⟩⟩

/-- The face order and exact witness slices passed to the extracted accumulator. -/
structure Input where
  faces : Slice Face
  witness : WitnessWords

def Input.face (m : Input) (i : ℕ) : Face :=
  entry m.faces i ⟨0#usize, 0#usize, 0#i64, 0#u64⟩

def Input.trial (m : Input) (i : ℕ) : I64 := entry m.witness.f i 0#i64

def Input.gradient (m : Input) (i : ℕ) : I64 := entry m.witness.g i 0#i64

def Input.potential (m : Input) (v : ℕ) : I128 := entry m.witness.potential v 0#i128

def Input.delta (m : Input) (i : ℕ) : ℤ := (m.trial i).val - (m.face i).j.val

def Input.ownerTerm (m : Input) (i : ℕ) : ℕ :=
  (m.face i).r.val * (2 * (m.face i).j.val - (m.trial i).val - (m.gradient i).val).natAbs ^ 2

def Input.gapTerm (m : Input) (i : ℕ) : ℕ :=
  (m.face i).r.val * ((m.trial i).val - (m.gradient i).val).natAbs ^ 2

theorem Input.ownerTerm_int (m : Input) (i : ℕ) :
    (m.ownerTerm i : ℤ) = ((m.face i).r.val : ℤ) *
      (2 * (m.face i).j.val - (m.trial i).val - (m.gradient i).val) ^ 2 := by
  rw [Input.ownerTerm, Nat.cast_mul, Int.natCast_pow, Int.natAbs_pow_two]

theorem Input.gapTerm_int (m : Input) (i : ℕ) :
    (m.gapTerm i : ℤ) = ((m.face i).r.val : ℤ) * ((m.trial i).val - (m.gradient i).val) ^ 2 := by
  rw [Input.gapTerm, Nat.cast_mul, Int.natCast_pow, Int.natAbs_pow_two]

def Input.GradientAt (m : Input) (i : ℕ) : Prop :=
  (m.potential (m.face i).head.val).val - (m.potential (m.face i).tail.val).val =
    ((m.face i).r.val : ℤ) * (m.gradient i).val

def chargeTerm (tail head cell : ℕ) (delta : ℤ) : ℤ :=
  (if head = cell then delta else 0) - (if tail = cell then delta else 0)

def slotTerm (tail head cell q : ℕ) : ℕ :=
  (if tail = cell then q else 0) + (if head = cell then q else 0)

def Input.charge (m : Input) (n v : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, chargeTerm (m.face i).tail.val (m.face i).head.val v (m.delta i)

def Input.heat (m : Input) (n v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, slotTerm (m.face i).tail.val (m.face i).head.val v (m.ownerTerm i)

def Input.gap (m : Input) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, m.gapTerm i

private theorem charge_succ (m : Input) (n v : ℕ) : m.charge (n + 1) v =
    m.charge n v + chargeTerm (m.face n).tail.val (m.face n).head.val v (m.delta n) :=
  Finset.sum_range_succ ..

private theorem heat_succ (m : Input) (n v : ℕ) : m.heat (n + 1) v =
    m.heat n v + slotTerm (m.face n).tail.val (m.face n).head.val v (m.ownerTerm n) :=
  Finset.sum_range_succ ..

private theorem gap_succ (m : Input) (n : ℕ) : m.gap (n + 1) = m.gap n + m.gapTerm n :=
  Finset.sum_range_succ ..

/-- Shape and endpoint facts for the native ordered faces and cell slices. -/
structure Layout (m : Input) (cells : ℕ) : Prop where
  trial_count : m.witness.f.length = m.faces.length
  gradient_count : m.witness.g.length = m.faces.length
  potential_count : m.witness.potential.length = cells
  tail : ∀ i < m.faces.length, (m.face i).tail.val < cells
  head : ∀ i < m.faces.length, (m.face i).head.val < cells
  distinct : ∀ i < m.faces.length, (m.face i).tail.val ≠ (m.face i).head.val

/-- The exact bounds of the new endpoint rows and total gap for one face. -/
structure PrefixFits (m : Input) (i : ℕ) : Prop where
  tailCharge : SignedFits (m.charge (i + 1) (m.face i).tail.val)
  headCharge : SignedFits (m.charge (i + 1) (m.face i).head.val)
  tailHeat : m.heat (i + 1) (m.face i).tail.val ≤ U128.max
  headHeat : m.heat (i + 1) (m.face i).head.val ≤ U128.max
  gap : m.gap (i + 1) ≤ U128.max

def Input.FaceLimitAt (m : Input) (i : ℕ) : Prop :=
  FaceLimit (m.face i).j (m.trial i) (m.gradient i) (m.face i).r
    (m.potential (m.face i).tail.val) (m.potential (m.face i).head.val)

def Input.ReadyAt (m : Input) (i : ℕ) : Prop :=
  m.GradientAt i ∧ ¬ m.FaceLimitAt i ∧ PrefixFits m i

/-- At each prefix, the checked words represent the corresponding integer sums. -/
structure Ledger (m : Input) (cells n : ℕ) (rows : Slice Row) (w : U128) : Prop where
  row_count : rows.length = cells
  charge : ∀ v, rowCharge rows v = m.charge n v
  heat : ∀ v, rowHeat rows v = m.heat n v
  gap : w.val = m.gap n
  ready : ∀ i < n, m.ReadyAt i

theorem Ledger.gradient {m : Input} {cells n : ℕ} {rows : Slice Row} {w : U128}
    (ledger : Ledger m cells n rows w) (i : ℕ) (inside : i < n) : m.GradientAt i :=
  (ledger.ready i inside).1

private theorem prefix_fits_iff (m : Input) {cells n : ℕ} {rows : Slice Row} {w : U128}
    {terms : Terms} (ledger : Ledger m cells n rows w)
    (distinct : (m.face n).tail.val ≠ (m.face n).head.val)
    (delta : terms.delta.val = m.delta n) (owner : terms.owner.val = m.ownerTerm n)
    (gap : terms.gap.val = m.gapTerm n) :
    UpdateFits (entry rows (m.face n).tail.val zeroRow) (entry rows (m.face n).head.val zeroRow)
      w terms ↔ PrefixFits m n := by
  have tailCharge : m.charge (n + 1) (m.face n).tail.val =
      (entry rows (m.face n).tail.val zeroRow).charge.val - terms.delta.val := by
    rw [charge_succ, ← ledger.charge, ← delta]
    simp [chargeTerm, distinct.symm, rowCharge, sub_eq_add_neg]
  have headCharge : m.charge (n + 1) (m.face n).head.val =
      (entry rows (m.face n).head.val zeroRow).charge.val + terms.delta.val := by
    rw [charge_succ, ← ledger.charge, ← delta]
    simp [chargeTerm, distinct, rowCharge]
  have tailHeat : m.heat (n + 1) (m.face n).tail.val =
      (entry rows (m.face n).tail.val zeroRow).heat.val + terms.owner.val := by
    rw [heat_succ, ← ledger.heat, ← owner]
    simp [slotTerm, distinct.symm, rowHeat]
  have headHeat : m.heat (n + 1) (m.face n).head.val =
      (entry rows (m.face n).head.val zeroRow).heat.val + terms.owner.val := by
    rw [heat_succ, ← ledger.heat, ← owner]
    simp [slotTerm, distinct, rowHeat]
  have gapSum : m.gap (n + 1) = w.val + terms.gap.val := by
    rw [gap_succ, ← ledger.gap, ← gap]
  constructor
  · intro fits
    exact ⟨by simpa only [tailCharge] using fits.tailCharge,
      by simpa only [headCharge] using fits.headCharge,
      by simpa only [tailHeat] using fits.tailHeat,
      by simpa only [headHeat] using fits.headHeat,
      by simpa only [gapSum] using fits.gap⟩
  · intro fits
    exact ⟨by simpa only [← tailCharge] using fits.tailCharge,
      by simpa only [← headCharge] using fits.headCharge,
      by simpa only [← tailHeat] using fits.tailHeat,
      by simpa only [← headHeat] using fits.headHeat,
      by simpa only [← gapSum] using fits.gap⟩

private theorem ledger_succ (m : Input) {cells n : ℕ} {rows : Slice Row} {w next : U128}
    {terms : Terms} {tail head : Row} (ledger : Ledger m cells n rows w)
    (tailInside : (m.face n).tail.val < rows.length)
    (headInside : (m.face n).head.val < rows.length)
    (distinct : (m.face n).tail.val ≠ (m.face n).head.val)
    (delta : terms.delta.val = m.delta n) (owner : terms.owner.val = m.ownerTerm n)
    (gap : terms.gap.val = m.gapTerm n)
    (changed : UpdateValues (entry rows (m.face n).tail.val zeroRow)
      (entry rows (m.face n).head.val zeroRow) w terms tail head next)
    (ready : m.ReadyAt n) :
    Ledger m cells (n + 1) ((rows.set (m.face n).tail tail).set (m.face n).head head) next := by
  let f := m.face n
  let rs := (rows.set f.tail tail).set f.head head
  have n₁ : (rows.set f.tail tail).length = rows.length := Slice.set_length ..
  have n₂ : rs.length = (rows.set f.tail tail).length := Slice.set_length ..
  have entry_new (v : ℕ) : entry rs v zeroRow =
      if f.head.val = v then head else if f.tail.val = v then tail else entry rows v zeroRow := by
    change entry ((rows.set f.tail tail).set f.head head) v zeroRow = _
    rw [entry_set _ _ _ _ _ (n₁ ▸ headInside), entry_set _ _ _ _ _ tailInside]
  change Ledger m cells (n + 1) rs next
  refine ⟨n₂.trans (n₁.trans ledger.row_count), ?_, ?_, ?_, ?_⟩
  · intro v
    rw [rowCharge, entry_new, charge_succ, ← ledger.charge]
    change (if f.head.val = v then head else if f.tail.val = v then tail else entry rows v zeroRow).charge.val =
      rowCharge rows v + chargeTerm f.tail.val f.head.val v (m.delta n)
    by_cases h : f.head.val = v
    · subst v
      simp [chargeTerm, distinct, changed.headCharge, rowCharge, delta, f]
    · by_cases t : f.tail.val = v
      · subst v
        simp [chargeTerm, distinct.symm, changed.tailCharge, rowCharge, delta, f]
        omega
      · simp [chargeTerm, h, t, rowCharge]
  · intro v
    rw [rowHeat, entry_new, heat_succ, ← ledger.heat]
    change (if f.head.val = v then head else if f.tail.val = v then tail else entry rows v zeroRow).heat.val =
      rowHeat rows v + slotTerm f.tail.val f.head.val v (m.ownerTerm n)
    by_cases h : f.head.val = v
    · subst v
      simp [slotTerm, distinct, changed.headHeat, rowHeat, owner, f]
    · by_cases t : f.tail.val = v
      · subst v
        simp [slotTerm, distinct.symm, changed.tailHeat, rowHeat, owner, f]
      · simp [slotTerm, h, t, rowHeat]
  · rw [gap_succ, ← ledger.gap, ← gap]
    exact changed.gap
  · intro i inside
    by_cases last : i = n
    · exact last ▸ ready
    · exact ledger.ready i (by omega)

private abbrev State := Slice Row × Usize × U128
private abbrev Output := MidpointAccumulation × Slice Row

/-- A refusal preserves the exact prefix and identifies the failed check. -/
def Outcome (m : Input) (cells : ℕ) (out : MidpointAccumulation × Slice Row) : Prop :=
  match out.1 with
  | .Complete w => Ledger m cells m.faces.length out.2 w
  | .GradientMismatch i => i.val < m.faces.length ∧ (∃ w, Ledger m cells i.val out.2 w) ∧
      ¬ m.GradientAt i.val ∧ ¬ m.FaceLimitAt i.val
  | .ArithmeticLimit i => i.val < m.faces.length ∧ (∃ w, Ledger m cells i.val out.2 w) ∧
      (m.FaceLimitAt i.val ∨ (m.GradientAt i.val ∧ ¬ m.FaceLimitAt i.val ∧ ¬ PrefixFits m i.val))

private def Invariant (m : Input) (cells : ℕ) (state : State) : Prop :=
  state.2.1.val ≤ m.faces.length ∧ Ledger m cells state.2.1.val state.1 state.2.2

private def Step (m : Input) (cells : ℕ) (i : Usize) : ControlFlow State Output → Prop
  | .done out => Outcome m cells out
  | .cont s => Invariant m cells s ∧ m.faces.length - s.2.1.val < m.faces.length - i.val

private theorem accumulate_step (m : Input) {cells : ℕ} (layout : Layout m cells)
    (rows : Slice Row) (i : Usize) (w : U128) (atMost : i.val ≤ m.faces.length)
    (ledger : Ledger m cells i.val rows w) :
    accumulate_loop.body m.faces m.witness.f m.witness.g m.witness.potential rows i w
      ⦃ Step m cells i ⦄ := by
  by_cases inside : i.val < m.faces.length
  · let f := m.face i.val
    let trial := m.trial i.val
    let gradient := m.gradient i.val
    let tail := m.potential f.tail.val
    let head := m.potential f.head.val
    have readF : m.faces.index_usize i = ok f := read_entry _ _ _ inside
    have readTrial : m.witness.f.index_usize i = ok trial :=
      read_entry _ _ _ (layout.trial_count ▸ inside)
    have readGradient : m.witness.g.index_usize i = ok gradient :=
      read_entry _ _ _ (layout.gradient_count ▸ inside)
    have readTail : m.witness.potential.index_usize f.tail = ok tail :=
      read_entry _ _ _ (layout.potential_count ▸ layout.tail i.val inside)
    have readHead : m.witness.potential.index_usize f.head = ok head :=
      read_entry _ _ _ (layout.potential_count ▸ layout.head i.val inside)
    obtain ⟨verdict, prices, exactTerms⟩ := face_terms_spec f.j trial gradient f.r tail head
    have limitIff : face_terms f.j trial gradient f.r tail head = ok .ArithmeticLimit ↔
        m.FaceLimitAt i.val := face_limit_iff f.j trial gradient f.r tail head
    simp only [accumulate_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
      readF, readTrial, readGradient, readTail, readHead, bind_tc_ok, prices]
    cases verdict with
    | GradientMismatch =>
      have notLimit : ¬ m.FaceLimitAt i.val := by
        intro limit
        have eq := limitIff.mpr limit
        rw [prices] at eq
        cases eq
      exact (spec_ok _).mpr ⟨inside, ⟨w, ledger⟩, exactTerms.2, notLimit⟩
    | ArithmeticLimit =>
      exact (spec_ok _).mpr ⟨inside, ⟨w, ledger⟩, Or.inl (limitIff.mp prices)⟩
    | Terms terms =>
      have notLimit : ¬ m.FaceLimitAt i.val := by
        intro limit
        have eq := limitIff.mpr limit
        rw [prices] at eq
        cases eq
      have grad : m.GradientAt i.val := exactTerms.gradient
      have tInside : f.tail.val < rows.length := ledger.row_count ▸ layout.tail i.val inside
      have hInside : f.head.val < rows.length := ledger.row_count ▸ layout.head i.val inside
      have distinct : f.tail.val ≠ f.head.val := layout.distinct i.val inside
      let oldTail := entry rows f.tail.val zeroRow
      let oldHead := entry rows f.head.val zeroRow
      have readT : rows.index_usize f.tail = ok oldTail := read_entry _ _ _ tInside
      have readH : rows.index_usize f.head = ok oldHead := read_entry _ _ _ hInside
      have fits := prefix_fits_iff m ledger distinct exactTerms.delta exactTerms.owner exactTerms.gap
      obtain ⟨out, updates, updated⟩ := spec_imp_exists (apply_terms_spec oldTail oldHead w terms)
      simp only [readT, readH, bind_tc_ok, updates]
      cases out with
      | none =>
        exact (spec_ok _).mpr ⟨inside, ⟨w, ledger⟩,
          Or.inr ⟨grad, notLimit, fun bounded => updated (fits.mpr bounded)⟩⟩
      | some out =>
        obtain ⟨nextTail, nextHead, nextGap⟩ := out
        have cap : m.faces.length ≤ Usize.max := m.faces.length_ineq
        obtain ⟨nextI, advance, nextVal⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
          (by change i.val + 1 ≤ Usize.max; omega))
        let rs := rows.set f.tail nextTail
        have nr : rs.length = rows.length := Slice.set_length ..
        change (do
          let afterTail ← rows.update f.tail nextTail
          let afterHead ← afterTail.update f.head nextHead
          let k ← i + 1#usize
          ok (cont (afterHead, k, nextGap))) ⦃ Step m cells i ⦄
        simp only [write_entry rows f.tail nextTail tInside, bind_tc_ok,
          write_entry (rows.set f.tail nextTail) f.head nextHead (nr ▸ hInside), advance, spec_ok]
        change (nextI.val ≤ m.faces.length ∧ Ledger m cells nextI.val (rs.set f.head nextHead) nextGap) ∧ _
        have nextIndex : nextI.val = i.val + 1 := nextVal
        rw [nextIndex]
        exact ⟨⟨inside, ledger_succ m ledger tInside hInside distinct
          exactTerms.delta exactTerms.owner exactTerms.gap updated.2
          ⟨grad, notLimit, fits.mp updated.1⟩⟩, by omega⟩
  · have last : i.val = m.faces.length := by omega
    simp only [accumulate_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_false, spec_ok]
    change Ledger m cells m.faces.length rows w
    rwa [← last]

/-- The generated array fold terminates from zero scratch with a certified outcome. -/
theorem accumulate_spec (m : Input) (rows : Slice Row) (layout : Layout m rows.length)
    (zeroCharge : ∀ v, rowCharge rows v = 0) (zeroHeat : ∀ v, rowHeat rows v = 0) :
    accumulate m.faces m.witness rows ⦃ Outcome m rows.length ⦄ := by
  let body := fun s : State =>
    accumulate_loop.body m.faces m.witness.f m.witness.g m.witness.potential s.1 s.2.1 s.2.2
  change loop body (rows, 0#usize, 0#u128) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun s : State => m.faces.length - s.2.1.val)
    (Invariant m rows.length)
  · rintro ⟨rs, i, w⟩ ⟨atMost, ledger⟩
    apply spec_mono (accumulate_step m layout rs i w atMost ledger)
    rintro (next | done) h <;> exact h
  · refine ⟨Nat.zero_le _, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Input.charge] using zeroCharge
    · simpa [Input.heat] using zeroHeat
    · simp [Input.gap]
    · intro i inside
      exact (Nat.not_lt_zero i inside).elim

theorem ledger_of_complete (m : Input) (rows : Slice Row) (layout : Layout m rows.length)
    (zeroCharge : ∀ v, rowCharge rows v = 0) (zeroHeat : ∀ v, rowHeat rows v = 0)
    {w : U128} {rs : Slice Row} (completed : accumulate m.faces m.witness rows = ok (.Complete w, rs)) :
    Ledger m rows.length m.faces.length rs w := by
  have replay := accumulate_spec m rows layout zeroCharge zeroHeat
  rw [completed, spec_ok] at replay
  exact replay

/-- Completion is equivalent to passing every gradient and representability check. -/
theorem complete_iff (m : Input) (rows : Slice Row) (layout : Layout m rows.length)
    (zeroCharge : ∀ v, rowCharge rows v = 0) (zeroHeat : ∀ v, rowHeat rows v = 0) :
    (∃ w rs, accumulate m.faces m.witness rows = ok (.Complete w, rs)) ↔
      ∀ i < m.faces.length, m.ReadyAt i := by
  constructor
  · rintro ⟨w, rs, run⟩
    exact (ledger_of_complete m rows layout zeroCharge zeroHeat run).ready
  · intro ready
    obtain ⟨⟨out, rs⟩, run, outcome⟩ := spec_imp_exists (accumulate_spec m rows layout zeroCharge zeroHeat)
    cases out with
    | Complete w => exact ⟨w, rs, run⟩
    | GradientMismatch i =>
      obtain ⟨inside, _, mismatch, _⟩ := outcome
      exact False.elim (mismatch (ready i.val inside).1)
    | ArithmeticLimit i =>
      obtain ⟨inside, _, limit | ⟨_, _, updateLimit⟩⟩ := outcome
      · exact False.elim ((ready i.val inside).2.1 limit)
      · exact False.elim (updateLimit (ready i.val inside).2.2)

/-- info: 'Mhd.MidpointReplayLedger.apply_terms_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms apply_terms_spec

/-- info: 'Mhd.MidpointReplayLedger.accumulate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accumulate_spec

/-- info: 'Mhd.MidpointReplayLedger.ledger_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ledger_of_complete

/-- info: 'Mhd.MidpointReplayLedger.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete_iff

end Mhd.MidpointReplayLedger
