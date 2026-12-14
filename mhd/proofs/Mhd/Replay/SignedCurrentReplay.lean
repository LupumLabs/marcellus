import Mhd.Replay.SignedCurrentReplayScan
import Mhd.Replay.SignedCurrentReplayScale
import Mhd.Joule.SingleCurrentEvidence

/-!
# Exact signed-current replay

Charge is an oriented integer sum. Each owner slot receives one integer copy
of the face energy, measured in units of half the physical energy scale.
-/

namespace Mhd.SignedCurrentReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open Generated.SignedCurrent.signed_current_replay.kernel
open scoped BigOperators

/-- One unit in each of the three input mantissas, expressed in physical units. -/
structure Units where
  current : ℝ
  duration : ℝ
  resistance : ℝ
  current_pos : 0 < current
  duration_pos : 0 < duration
  resistance_pos : 0 < resistance

noncomputable def Units.heat (u : Units) : ℝ :=
  u.duration * u.resistance * u.current ^ 2 / 2

theorem Units.heat_pos (u : Units) : 0 < u.heat :=
  div_pos (mul_pos (mul_pos u.duration_pos u.resistance_pos) (pow_pos u.current_pos 2))
    (by norm_num)

noncomputable def Units.binary (c t r : I16) : Units where
  current := (2 : ℝ) ^ c.val
  duration := (2 : ℝ) ^ t.val
  resistance := (2 : ℝ) ^ r.val
  current_pos := zpow_pos (by norm_num) _
  duration_pos := zpow_pos (by norm_num) _
  resistance_pos := zpow_pos (by norm_num) _

/-- The captured exponent names the physical unit of the integer owner ledger. -/
theorem Units.binary_heat (c t r : I16) :
    ∃ exponent, heat_exponent c t r = ok exponent ∧
      (Units.binary c t r).heat = (2 : ℝ) ^ exponent.val := by
  obtain ⟨exponent, run, value⟩ := SignedCurrentReplayScale.heat_unit c t r
  refine ⟨exponent, run, ?_⟩
  rw [value]
  unfold Units.heat Units.binary
  ring

def chargeTerm {Cell : Type*} [DecidableEq Cell] (tail head cell : Cell) (j : ℤ) : ℤ :=
  (if head = cell then j else 0) - (if tail = cell then j else 0)

def faceEnergy (duration resistance : ℕ) (j : ℤ) : ℕ :=
  duration * resistance * j.natAbs ^ 2

def slotTerm {Owner : Type*} [DecidableEq Owner] (first second owner : Owner) (q : ℕ) : ℕ :=
  (if first = owner then q else 0) + (if second = owner then q else 0)

noncomputable def physicalFace {Cell Owner : Type*} (u : Units)
    (tail head : Cell) (first second : Owner) (resistance : ℕ) (positive : 0 < resistance) :
    SingleCurrentEvidence.Face Cell Owner where
  tail := tail
  head := head
  tailOwner := first
  headOwner := second
  tailShare := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
  resistance := ⟨u.resistance * resistance, mul_pos u.resistance_pos (by exact_mod_cast positive)⟩

section Physical

variable {Edge Cell Owner : Type*} [Fintype Edge] (u : Units)
    (tail head : Edge → Cell) (first second : Edge → Owner)
    (resistance : Edge → ℕ) (positive : ∀ e, 0 < resistance e)
    (current : Edge → ℤ)

theorem netInflow_mantissas [DecidableEq Cell] (cell : Cell) :
    SingleCurrentEvidence.netInflow
        (fun e => physicalFace u (tail e) (head e) (first e) (second e) _ (positive e))
        (fun e => u.current * current e) cell =
      u.current * (∑ e, chargeTerm (tail e) (head e) cell (current e) : ℤ) := by
  rw [SingleCurrentEvidence.netInflow, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases t : tail e = cell <;> by_cases h : head e = cell <;>
    simp [physicalFace, chargeTerm, t, h]

theorem ownerHeat_mantissas [DecidableEq Owner] (duration : ℕ) (owner : Owner) :
    SingleCurrentEvidence.ownerHeat
        (fun e => physicalFace u (tail e) (head e) (first e) (second e) _ (positive e))
        (u.duration * duration) (fun e => u.current * current e) owner =
      u.heat * (∑ e, slotTerm (first e) (second e) owner
        (faceEnergy duration (resistance e) (current e)) : ℕ) := by
  rw [SingleCurrentEvidence.ownerHeat, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases t : first e = owner <;> by_cases h : second e = owner <;>
    simp [physicalFace, SingleCurrentEvidence.Face.weight, t, h, slotTerm, faceEnergy,
      Units.heat] <;> ring

end Physical

/-- A total accessor for stating sums over natural-number prefixes. At a valid
index it selects the original slice entry. -/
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

def rowValue (rows : Slice I128) (v : ℕ) : ℤ := (entry rows v 0#i128).val
def heatValue (heats : Slice U128) (o : ℕ) : ℕ := (entry heats o 0#u128).val

private theorem current_widen (j : I64) : (IScalar.cast .I128 j).val = j.val :=
  IScalar.val_mod_pow_greater_numBits .I128 j (by decide)

private theorem current_bound (j : I64) : j.val.natAbs ≤ 2 ^ 63 := by
  have lo : -(2 : ℤ) ^ 63 ≤ j.val := j.hmin
  have hi : j.val < (2 : ℤ) ^ 63 := j.hmax
  have b : (j.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 63 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast b

/-- The two widening products always fit, including the square of the least
signed 64-bit input. Only the final product can refuse. -/
theorem slot_heat_spec (j : I64) (d r : U64) :
    ∃ out, slot_heat j d r = ok out ∧
      match out with
      | none => U128.max < faceEnergy d.val r.val j.val
      | some heat => heat.val = faceEnergy d.val r.val j.val := by
  have natSquare : (↑(j.val.natAbs ^ 2) : ℤ) = j.val * j.val := by
    rw [Int.natCast_pow, Int.natAbs_pow_two, pow_two]
  have small : j.val.natAbs ^ 2 ≤ 2 ^ 126 :=
    (Nat.pow_le_pow_left (current_bound j) 2).trans_eq (by decide)
  have signedSmall : (↑(j.val.natAbs ^ 2) : ℤ) ≤ 2 ^ 126 := by exact_mod_cast small
  have signedFit : I128.min ≤ (IScalar.cast .I128 j).val * (IScalar.cast .I128 j).val ∧
      (IScalar.cast .I128 j).val * (IScalar.cast .I128 j).val ≤ I128.max := by
    rw [current_widen, ← natSquare, I128.min_eq, I128.max_eq]
    omega
  obtain ⟨square, mulSquare, squareWord⟩ := spec_imp_exists (I128.mul_spec signedFit.1 signedFit.2)
  rw [current_widen, ← natSquare] at squareWord
  have unsignedFit : 0 ≤ square.val ∧ square.val ≤ UScalar.max .U128 := by
    rw [squareWord, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  have castWord : ((IScalar.hcast .U128 square).val : ℤ) = square.val := by
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U128 square unsignedFit
  have unsignedWord : (IScalar.hcast .U128 square).val = j.val.natAbs ^ 2 := by
    exact_mod_cast castWord.trans squareWord
  have wide (x : U64) : (UScalar.cast .U128 x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)
  have u64Bound (x : U64) : x.val ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt x.bv.isLt
  have coeffFit : (UScalar.cast .U128 d).val * (UScalar.cast .U128 r).val ≤ U128.max := by
    rw [wide, wide, U128.max_eq]
    exact (Nat.mul_le_mul (u64Bound d) (u64Bound r)).trans (by decide)
  obtain ⟨coeff, mulCoeff, coeffWord⟩ := spec_imp_exists (U128.mul_spec coeffFit)
  rw [wide, wide] at coeffWord
  let product := U128.checked_mul (IScalar.hcast .U128 square) coeff
  refine ⟨product, by simp only [slot_heat, lift, bind_tc_ok, mulSquare, mulCoeff, product], ?_⟩
  have spec := U128.checked_mul_bv_spec (IScalar.hcast .U128 square) coeff
  change (match product with | some w => _ | none => _) at spec
  cases h : product with
  | none =>
    rw [h] at spec
    simpa only [unsignedWord, coeffWord, faceEnergy, Nat.mul_comm (j.val.natAbs ^ 2)] using spec
  | some heat =>
    rw [h] at spec
    simpa only [unsignedWord, coeffWord, faceEnergy, Nat.mul_comm (j.val.natAbs ^ 2)]
      using spec.2.1

private theorem update_charge_fits (rows : Slice I128) (v : Usize) (j : I64) (incoming : Bool)
    (inside : v.val < rows.length)
    (fits : let n := rowValue rows v.val + (if incoming then j.val else -j.val)
            I128.min ≤ n ∧ n ≤ I128.max) :
    ∃ rows', update_charge rows v j incoming = ok (true, rows') ∧
      rows'.length = rows.length ∧ ∀ k,
        rowValue rows' k = rowValue rows k +
          (if v.val = k then (if incoming then j.val else -j.val) else 0) := by
  let old := entry rows v.val 0#i128
  have read : rows.index_usize v = ok old := read_entry rows v 0#i128 inside
  have finish (next : I128) (value : next.val = old.val + (if incoming then j.val else -j.val))
      (ran : update_charge rows v j incoming = ok (true, rows.set v next)) :
      ∃ rows', update_charge rows v j incoming = ok (true, rows') ∧ rows'.length = rows.length ∧
        ∀ k, rowValue rows' k = rowValue rows k +
          (if v.val = k then (if incoming then j.val else -j.val) else 0) := by
    refine ⟨_, ran, Slice.set_length .., fun k => ?_⟩
    rw [rowValue, entry_set _ _ _ _ _ inside]
    by_cases same : v.val = k
    · subst k
      simpa only [if_true, old, rowValue] using value
    · simp [same, rowValue]
  cases incoming with
  | true =>
    change I128.min ≤ old.val + j.val ∧ old.val + j.val ≤ I128.max at fits
    rw [← current_widen j] at fits
    obtain ⟨next, add, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
    have check : I128.checked_add old (IScalar.cast .I128 j) = some next := by
      change Option.ofResult (old + IScalar.cast .I128 j) = _
      rw [add]; rfl
    apply finish next (by simpa only [current_widen, if_true] using value)
    simp only [update_charge, read, lift, bind_tc_ok, if_true,
      check, write_entry rows v next inside]
  | false =>
    change I128.min ≤ old.val + -j.val ∧ old.val + -j.val ≤ I128.max at fits
    rw [← sub_eq_add_neg, ← current_widen j] at fits
    obtain ⟨next, sub, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
    have check : I128.checked_sub old (IScalar.cast .I128 j) = some next := by
      change Option.ofResult (old - IScalar.cast .I128 j) = _
      rw [sub]; rfl
    apply finish next (by simpa only [current_widen, sub_eq_add_neg, Bool.false_eq_true, if_false] using value)
    simp only [update_charge, read, lift, bind_tc_ok, Bool.false_eq_true, if_false,
      check, write_entry rows v next inside]

private theorem deposit_spec (heats : Slice U128) (o : Usize) (increment : U128)
    (inside : o.val < heats.length) :
    (∃ heats', deposit heats o increment = ok (true, heats') ∧ heats'.length = heats.length ∧
      ∀ k, heatValue heats' k = heatValue heats k + (if o.val = k then increment.val else 0)) ∨
    (deposit heats o increment = ok (false, heats) ∧ U128.max < heatValue heats o.val + increment.val) := by
  let old := entry heats o.val 0#u128
  have read : heats.index_usize o = ok old := read_entry heats o 0#u128 inside
  have spec := U128.checked_add_bv_spec old increment
  cases h : U128.checked_add old increment with
  | none =>
    rw [h] at spec
    exact Or.inr ⟨by simp only [deposit, read, lift, bind_tc_ok, h], spec⟩
  | some next =>
    rw [h] at spec
    refine Or.inl ⟨heats.set o next, ?_, Slice.set_length .., fun k => ?_⟩
    · simp only [deposit, read, lift, bind_tc_ok, h,
        write_entry heats o next inside]
    · rw [heatValue, entry_set _ _ _ _ _ inside]
      by_cases same : o.val = k
      · subst k
        simpa only [if_true, old, heatValue] using spec.2.1
      · simp [same, heatValue]

/-- The exact words shared by charge and heat in the captured call. -/
structure Input where
  faces : Slice ReplayFace
  currents : Slice I64
  duration : U64

def Input.face (m : Input) (i : ℕ) : ReplayFace :=
  entry m.faces i ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#u64⟩

def Input.current (m : Input) (i : ℕ) : I64 := entry m.currents i 0#i64

def Input.energy (m : Input) (i : ℕ) : ℕ :=
  faceEnergy m.duration.val (m.face i).resistance.val (m.current i).val

def Input.charge (m : Input) (n cell : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, chargeTerm (m.face i).tail.val (m.face i).head.val cell (m.current i).val

def Input.heat (m : Input) (n owner : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, slotTerm (m.face i).tail_owner.val (m.face i).head_owner.val owner (m.energy i)

/-- Range checks performed by the caller before entering the native accumulator. -/
structure Layout (m : Input) (cells owners : ℕ) : Prop where
  current_count : m.currents.length = m.faces.length
  tail : ∀ i < m.faces.length, (m.face i).tail.val < cells
  head : ∀ i < m.faces.length, (m.face i).head.val < cells
  first : ∀ i < m.faces.length, (m.face i).tail_owner.val < owners
  second : ∀ i < m.faces.length, (m.face i).head_owner.val < owners

private theorem charge_succ (m : Input) (n v : ℕ) : m.charge (n + 1) v =
    m.charge n v + chargeTerm (m.face n).tail.val (m.face n).head.val v (m.current n).val :=
  Finset.sum_range_succ ..

private theorem heat_succ (m : Input) (n o : ℕ) : m.heat (n + 1) o =
    m.heat n o + slotTerm (m.face n).tail_owner.val (m.face n).head_owner.val o (m.energy n) :=
  Finset.sum_range_succ ..

private theorem heat_mono (m : Input) {n k : ℕ} (before : n ≤ k) (o : ℕ) :
    m.heat n o ≤ m.heat k o :=
  Finset.sum_le_sum_of_subset (Finset.range_mono before)

private theorem face_le_owner (m : Input) (n : ℕ) (inside : n < m.faces.length) :
    m.energy n ≤ m.heat m.faces.length (m.face n).tail_owner.val := by
  apply le_trans _ (heat_mono m inside _)
  rw [heat_succ]
  simp only [slotTerm, if_true]
  omega

private theorem charge_prefix_bound (m : Input) (n v : ℕ) :
    |m.charge n v| ≤ (n : ℤ) * (2 ^ 63) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (2 : ℤ) ^ 63 := Finset.sum_le_sum fun i _ => by
      have bound : |(m.current i).val| ≤ (2 : ℤ) ^ 63 := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast current_bound (m.current i)
      by_cases t : (m.face i).tail.val = v <;> by_cases h : (m.face i).head.val = v <;>
        simp [chargeTerm, t, h] <;> exact bound
    _ = _ := by simp

private theorem charge_fits (m : Input) (n v : ℕ) (inside : n < m.faces.length)
    (j : I64) (incoming : Bool) :
    let x := m.charge n v + (if incoming then j.val else -j.val)
    I128.min ≤ x ∧ x ≤ I128.max := by
  have cap : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases Usize.bounds_eq with w | w <;> rw [w] <;> norm_num [U32.max_eq, U64.max_eq]
  have indexBound : n < 2 ^ 64 - 1 := inside.trans_le (m.faces.length_ineq.trans cap)
  have indexBoundZ : (n : ℤ) < 18446744073709551615 := by exact_mod_cast indexBound
  have p := abs_le.mp (charge_prefix_bound m n v)
  have lo : -(2 : ℤ) ^ 63 ≤ j.val := j.hmin
  have hi : j.val < (2 : ℤ) ^ 63 := j.hmax
  cases incoming <;> dsimp only <;> rw [I128.min_eq, I128.max_eq] <;> omega

/-- Each scratch slice agrees pointwise with the unbounded sum through index
`n`. Access beyond a slice returns its zero fallback. -/
structure Ledger (m : Input) (cells owners n : ℕ) (rows : Slice I128) (heats : Slice U128) :
    Prop where
  row_count : rows.length = cells
  owner_count : heats.length = owners
  charge : ∀ v, rowValue rows v = m.charge n v
  heat : ∀ o, heatValue heats o = m.heat n o

private abbrev State := Slice I128 × Slice U128 × Usize
private abbrev Output := Accumulation × Slice I128 × Slice U128

/-- Successful output agrees with the full unbounded ledger. Every arithmetic
refusal identifies an overflowing exact term or owner total. -/
def Outcome (m : Input) (cells owners : ℕ) (out : Accumulation × Slice I128 × Slice U128) :
    Prop :=
  match out.1 with
  | .Complete => Ledger m cells owners m.faces.length out.2.1 out.2.2
  | .FaceOverflow i => i.val < m.faces.length ∧ U128.max < m.energy i.val
  | .ChargeOverflow _ => False
  | .OwnerOverflow o => o.val < owners ∧ U128.max < m.heat m.faces.length o.val

private def Invariant (m : Input) (cells owners : ℕ) (s : State) : Prop :=
  s.2.2.val ≤ m.faces.length ∧ Ledger m cells owners s.2.2.val s.1 s.2.1

private def Step (m : Input) (cells owners : ℕ) (i : Usize) : ControlFlow State Output → Prop
  | .done out => Outcome m cells owners out
  | .cont s => Invariant m cells owners s ∧ m.faces.length - s.2.2.val < m.faces.length - i.val

/-- The duplicated tail of the captured loop body, after its charge updates. -/
private def writeSlots (rows : Slice I128) (heats : Slice U128) (f : ReplayFace)
    (increment : U128) (i : Usize) : Result (ControlFlow State Output) := do
  let (first, h₁) ← deposit heats f.tail_owner increment
  if first then
    let (second, h₂) ← deposit h₁ f.head_owner increment
    if second then
      let i' ← i + 1#usize
      ok (.cont (rows, h₂, i'))
    else ok (.done (.OwnerOverflow f.head_owner, rows, h₂))
  else ok (.done (.OwnerOverflow f.tail_owner, rows, h₁))

private theorem writeSlots_spec (m : Input) {cells owners : ℕ} (layout : Layout m cells owners)
    (i : Usize) (inside : i.val < m.faces.length) (increment : U128)
    (value : increment.val = m.energy i.val) (rows : Slice I128) (heats : Slice U128)
    (nr : rows.length = cells) (nh : heats.length = owners)
    (charge : ∀ k, rowValue rows k = m.charge (i.val + 1) k)
    (heat : ∀ k, heatValue heats k = m.heat i.val k) :
    writeSlots rows heats (m.face i.val) increment i ⦃ Step m cells owners i ⦄ := by
  let f := m.face i.val
  change writeSlots rows heats f increment i ⦃ _ ⦄
  have sum (k : ℕ) : m.heat (i.val + 1) k =
      heatValue heats k + (if f.tail_owner.val = k then increment.val else 0) +
        (if f.head_owner.val = k then increment.val else 0) := by
    rw [heat_succ, heat, value, add_assoc]
    rfl
  have bound (k : ℕ) : heatValue heats k +
      (if f.tail_owner.val = k then increment.val else 0) +
      (if f.head_owner.val = k then increment.val else 0) ≤ m.heat m.faces.length k := by
    rw [← sum]
    exact heat_mono m inside k
  have tailBound : f.tail_owner.val < owners := layout.first i.val inside
  have headBound : f.head_owner.val < owners := layout.second i.val inside
  rcases deposit_spec heats f.tail_owner increment (nh ▸ tailBound) with first | ⟨refused, overflow⟩
  · obtain ⟨h₁, firstRun, n₁, firstValue⟩ := first
    rcases deposit_spec h₁ f.head_owner increment (n₁.trans nh ▸ headBound) with
      second | ⟨refused, overflow⟩
    · obtain ⟨h₂, secondRun, n₂, secondValue⟩ := second
      have cap : m.faces.length ≤ Usize.max := m.faces.length_ineq
      obtain ⟨next, advance, nextVal⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by change i.val + 1 ≤ Usize.max; omega))
      have nextIndex : next.val = i.val + 1 := nextVal
      simp only [writeSlots, firstRun, secondRun, bind_tc_ok, uncurry_apply_pair, if_true,
        advance, spec_ok]
      change (next.val ≤ m.faces.length ∧ Ledger m cells owners next.val rows h₂) ∧ _
      rw [nextIndex]
      refine ⟨⟨inside, nr, n₂.trans (n₁.trans nh), charge, fun k => ?_⟩, by omega⟩
      rw [secondValue, firstValue, sum]
    · simp only [writeSlots, firstRun, refused, bind_tc_ok, uncurry_apply_pair, if_true, Bool.false_eq_true,
        if_false, spec_ok]
      refine ⟨headBound, ?_⟩
      rw [firstValue] at overflow
      exact overflow.trans_le (by simpa only [if_true] using bound f.head_owner.val)
  · simp only [writeSlots, refused, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
    refine ⟨tailBound, ?_⟩
    have b := bound f.tail_owner.val
    simp only [if_true] at b
    omega

private theorem accumulate_step (m : Input) {cells owners : ℕ} (layout : Layout m cells owners)
    (rows : Slice I128) (heats : Slice U128) (i : Usize)
    (atMost : i.val ≤ m.faces.length) (ledger : Ledger m cells owners i.val rows heats) :
    accumulate_faces_loop.body m.faces m.currents m.duration rows heats i ⦃ Step m cells owners i ⦄ := by
  by_cases inside : i.val < m.faces.length
  · let f := m.face i.val
    let j := m.current i.val
    have readF : m.faces.index_usize i = ok f := read_entry _ _ _ inside
    have readJ : m.currents.index_usize i = ok j :=
      read_entry _ _ _ (layout.current_count ▸ inside)
    obtain ⟨out, priced, exactHeat⟩ := slot_heat_spec j m.duration f.resistance
    simp only [accumulate_faces_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
      readF, readJ, bind_tc_ok, priced]
    cases out with
    | none => exact (spec_ok _).mpr ⟨inside, exactHeat⟩
    | some inc =>
      have pricedValue : inc.val = m.energy i.val := exactHeat
      by_cases same : f.tail = f.head
      · have branch : (f.tail != f.head) = false := by simp [same]
        simp only [branch, Bool.false_eq_true, if_false]
        apply writeSlots_spec m layout i inside inc pricedValue rows heats ledger.row_count ledger.owner_count
          _ ledger.heat
        intro k
        rw [ledger.charge, charge_succ]
        change _ = _ + chargeTerm f.tail.val f.head.val k _
        simp [chargeTerm, same]
      · have branch : (f.tail != f.head) = true := by simpa using same
        have distinct : f.tail.val ≠ f.head.val := fun h => same (UScalar.eq_of_val_eq h)
        have tFits := charge_fits m i.val f.tail.val inside j false
        rw [← ledger.charge] at tFits
        obtain ⟨r₁, firstRun, n₁, firstValue⟩ := update_charge_fits rows f.tail j false
          (ledger.row_count ▸ layout.tail i.val inside) tFits
        have headUnchanged : rowValue r₁ f.head.val = m.charge i.val f.head.val := by
          rw [firstValue, if_neg distinct, add_zero, ledger.charge]
        have hFits := charge_fits m i.val f.head.val inside j true
        rw [← headUnchanged] at hFits
        obtain ⟨r₂, secondRun, n₂, secondValue⟩ := update_charge_fits r₁ f.head j true
          (n₁.trans ledger.row_count ▸ layout.head i.val inside) hFits
        simp only [branch, if_true, firstRun, secondRun, bind_tc_ok, uncurry_apply_pair]
        apply writeSlots_spec m layout i inside inc pricedValue r₂ heats
          (n₂.trans (n₁.trans ledger.row_count)) ledger.owner_count _ ledger.heat
        intro k
        rw [secondValue, firstValue, ledger.charge, charge_succ]
        change _ = _ + chargeTerm f.tail.val f.head.val k j.val
        by_cases t : f.tail.val = k <;> by_cases h : f.head.val = k <;>
          simp [chargeTerm, t, h]
  · have last : i.val = m.faces.length := by omega
    simp only [accumulate_faces_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_false, spec_ok]
    change Ledger m cells owners m.faces.length rows heats
    rwa [← last]

/-- The extracted accumulator terminates on validated arrays, from zero scratch.
Its successful values and overflow reports refer to the same unbounded sums. -/
theorem accumulate_faces_spec (m : Input) (rows : Slice I128) (heats : Slice U128)
    (layout : Layout m rows.length heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0) :
    accumulate_faces m.faces m.currents m.duration rows heats ⦃ Outcome m rows.length heats.length ⦄ := by
  let body := fun s : State => accumulate_faces_loop.body m.faces m.currents m.duration s.1 s.2.1 s.2.2
  change loop body (rows, heats, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun s : State => m.faces.length - s.2.2.val)
    (Invariant m rows.length heats.length)
  · rintro ⟨rs, hs, i⟩ ⟨atMost, ledger⟩
    apply spec_mono (accumulate_step m layout rs hs i atMost ledger)
    rintro (next | done) h <;> exact h
  · refine ⟨Nat.zero_le _, rfl, rfl, fun v => ?_, fun o => ?_⟩
    · simpa [Input.charge] using zeroRows v
    · simpa [Input.heat] using zeroHeats o

theorem ledger_of_complete (m : Input) (rows : Slice I128) (heats : Slice U128)
    (layout : Layout m rows.length heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0)
    {rs hs} (completed : accumulate_faces m.faces m.currents m.duration rows heats =
      ok (.Complete, rs, hs)) : Ledger m rows.length heats.length m.faces.length rs hs := by
  have replay := accumulate_faces_spec m rows heats layout zeroRows zeroHeats
  rw [completed, spec_ok] at replay
  exact replay

private theorem u128_bound (x : U128) : x.val ≤ U128.max := by
  rw [U128.max_eq]
  exact Nat.le_pred_of_lt x.bv.isLt

/-- Bounding the full owner totals is both necessary and sufficient for the
captured arithmetic to complete. The nonnegative deposits bound every prefix. -/
theorem complete_iff_owner_totals_fit (m : Input) (rows : Slice I128) (heats : Slice U128)
    (layout : Layout m rows.length heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0) :
    (∃ rs hs, accumulate_faces m.faces m.currents m.duration rows heats = ok (.Complete, rs, hs)) ↔
      ∀ o < heats.length, m.heat m.faces.length o ≤ U128.max := by
  constructor
  · rintro ⟨rs, hs, run⟩ o _
    have ledger := ledger_of_complete m rows heats layout zeroRows zeroHeats run
    rw [← ledger.heat]
    exact u128_bound _
  · intro fits
    obtain ⟨⟨result, rs, hs⟩, run, verdict⟩ :=
      spec_imp_exists (accumulate_faces_spec m rows heats layout zeroRows zeroHeats)
    cases result with
    | Complete => exact ⟨rs, hs, run⟩
    | ChargeOverflow _ => exact False.elim verdict
    | OwnerOverflow o => exact False.elim (not_lt_of_ge (fits o.val verdict.1) verdict.2)
    | FaceOverflow i =>
      have owner := layout.first i.val verdict.1
      exact False.elim (not_lt_of_ge ((face_le_owner m i.val verdict.1).trans (fits _ owner)) verdict.2)

def intervalAt (bounds : Slice HeatInterval) (i : ℕ) : HeatInterval :=
  entry bounds i ⟨0#u128, 0#u128⟩

/-- Zero charge and closed owner intervals in the integer units of the receipt. -/
def ExactTarget (m : Input) (cells : ℕ) (bounds : Slice HeatInterval) : Prop :=
  (∀ v < cells, m.charge m.faces.length v = 0) ∧
    ∀ o < bounds.length, (intervalAt bounds o).lower.val ≤ m.heat m.faces.length o ∧
      m.heat m.faces.length o ≤ (intervalAt bounds o).upper.val

/-- Acceptance along the three calls made by the native wrapper. -/
def Accepted (m : Input) (rows : Slice I128) (heats : Slice U128) (bounds : Slice HeatInterval) :
    Prop :=
  ∃ rs hs, accumulate_faces m.faces m.currents m.duration rows heats = ok (.Complete, rs, hs) ∧
    first_unbalanced rs = ok none ∧ first_outside hs bounds = ok none

private theorem entry_valid {α : Type} (xs : Slice α) (i : ℕ) (x : α) (inside : i < xs.length) :
    entry xs i x = xs.val[i]'inside := by simp [entry, List.getElem?_eq_getElem inside]

private theorem scans_iff_target (m : Input) {cells owners : ℕ} (rs : Slice I128) (hs : Slice U128)
    (bounds : Slice HeatInterval) (length : bounds.length = owners)
    (ledger : Ledger m cells owners m.faces.length rs hs) :
    (first_unbalanced rs = ok none ∧ first_outside hs bounds = ok none) ↔
      ExactTarget m cells bounds := by
  have shape : bounds.length = hs.length := length.trans ledger.owner_count.symm
  rw [(SignedCurrentReplayScan.first_unbalanced_spec rs).2.1,
    (SignedCurrentReplayScan.first_outside_spec hs bounds shape).2.1]
  have charge (v : Fin rs.length) : (rs.val[v.val]).val = m.charge m.faces.length v.val := by
    rw [← ledger.charge, rowValue, entry_valid _ _ _ v.isLt]
  have interval (o : Fin hs.length) :
      SignedCurrentReplayScan.HeatInBounds hs bounds shape o ↔
        ((intervalAt bounds o.val).lower.val ≤ m.heat m.faces.length o.val ∧
         m.heat m.faces.length o.val ≤ (intervalAt bounds o.val).upper.val) := by
    have inside : o.val < bounds.length := o.isLt.trans_eq shape.symm
    rw [← ledger.heat, heatValue, entry_valid _ _ _ o.isLt,
      intervalAt, entry_valid _ _ _ inside]
    rfl
  constructor
  · rintro ⟨balanced, within⟩
    constructor
    · intro v hv
      let k : Fin rs.length := ⟨v, ledger.row_count ▸ hv⟩
      exact (charge k).symm.trans (balanced k)
    · intro o ho
      let k : Fin hs.length := ⟨o, shape ▸ ho⟩
      exact (interval k).mp (within k)
  · rintro ⟨balanced, within⟩
    exact ⟨fun k => (charge k).trans (balanced k.val (ledger.row_count ▸ k.isLt)),
      fun k => (interval k).mpr (within k.val (k.isLt.trans_eq shape.symm))⟩

/-- Representable upper endpoints already guarantee arithmetic capacity for
every candidate satisfying the exact target, including equality at an endpoint. -/
theorem accepted_iff_exact (m : Input) (rows : Slice I128) (heats : Slice U128)
    (bounds : Slice HeatInterval) (layout : Layout m rows.length heats.length)
    (length : bounds.length = heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0) :
    Accepted m rows heats bounds ↔ ExactTarget m rows.length bounds := by
  constructor
  · rintro ⟨rs, hs, completed, balance, box⟩
    have ledger := ledger_of_complete m rows heats layout zeroRows zeroHeats completed
    exact (scans_iff_target m rs hs bounds length ledger).mp ⟨balance, box⟩
  · intro target
    have fits (o : ℕ) (inside : o < heats.length) : m.heat m.faces.length o ≤ U128.max :=
      (target.2 o (length ▸ inside)).2.trans (u128_bound _)
    obtain ⟨rs, hs, completed⟩ :=
      (complete_iff_owner_totals_fit m rows heats layout zeroRows zeroHeats).mpr fits
    have ledger := ledger_of_complete m rows heats layout zeroRows zeroHeats completed
    exact ⟨rs, hs, completed, (scans_iff_target m rs hs bounds length ledger).mpr target⟩

noncomputable def Input.decodedFace (m : Input) (u : Units)
    (resistive : ∀ i : Fin m.faces.length, 0 < (m.face i).resistance.val)
    (i : Fin m.faces.length) : SingleCurrentEvidence.Face ℕ ℕ :=
  physicalFace u (m.face i).tail.val (m.face i).head.val (m.face i).tail_owner.val
    (m.face i).head_owner.val _ (resistive i)

noncomputable def Input.decodedCurrent (m : Input) (u : Units) (i : Fin m.faces.length) : ℝ :=
  u.current * (m.current i).val

theorem Input.netInflow_eq (m : Input) (u : Units)
    (resistive : ∀ i : Fin m.faces.length, 0 < (m.face i).resistance.val) (v : ℕ) :
    SingleCurrentEvidence.netInflow (m.decodedFace u resistive) (m.decodedCurrent u) v =
      u.current * (m.charge m.faces.length v : ℝ) := by
  unfold decodedFace decodedCurrent
  rw [netInflow_mantissas]
  apply congrArg (fun z : ℤ => u.current * z)
  exact Fin.sum_univ_eq_sum_range
    (fun i => chargeTerm (m.face i).tail.val (m.face i).head.val v (m.current i).val) m.faces.length

theorem Input.ownerHeat_eq (m : Input) (u : Units)
    (resistive : ∀ i : Fin m.faces.length, 0 < (m.face i).resistance.val) (o : ℕ) :
    SingleCurrentEvidence.ownerHeat (m.decodedFace u resistive) (u.duration * m.duration.val)
        (m.decodedCurrent u) o = u.heat * (m.heat m.faces.length o : ℝ) := by
  unfold decodedFace decodedCurrent
  rw [ownerHeat_mantissas]
  apply congrArg (fun n : ℕ => u.heat * n)
  exact Fin.sum_univ_eq_sum_range
    (fun i => slotTerm (m.face i).tail_owner.val (m.face i).head_owner.val o (m.energy i))
    m.faces.length

/-- The captured calls accept exactly the supplied signed current whose
physical incidence vanishes and whose heat lies in every owner's closed box. -/
theorem accepted_iff_physical (m : Input) (u : Units) (rows : Slice I128) (heats : Slice U128)
    (bounds : Slice HeatInterval) (layout : Layout m rows.length heats.length)
    (length : bounds.length = heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0)
    (resistive : ∀ i : Fin m.faces.length, 0 < (m.face i).resistance.val) :
    Accepted m rows heats bounds ↔
      (∀ v < rows.length, SingleCurrentEvidence.netInflow (m.decodedFace u resistive)
        (m.decodedCurrent u) v = 0) ∧
      ∀ o < bounds.length,
        SingleCurrentEvidence.ownerHeat (m.decodedFace u resistive) (u.duration * m.duration.val)
          (m.decodedCurrent u) o ∈ Set.Icc (u.heat * (intervalAt bounds o).lower.val)
            (u.heat * (intervalAt bounds o).upper.val) := by
  rw [accepted_iff_exact m rows heats bounds layout length zeroRows zeroHeats]
  simp only [ExactTarget, m.netInflow_eq, m.ownerHeat_eq, mul_eq_zero, u.current_pos.ne',
    false_or, Int.cast_eq_zero, Set.mem_Icc, mul_le_mul_iff_right₀ u.heat_pos, Nat.cast_le]

/-- For encoded binary units, use the native heat exponent at both interval endpoints. -/
theorem accepted_iff_binary (m : Input) (c t r : I16) (rows : Slice I128) (heats : Slice U128)
    (bounds : Slice HeatInterval) (layout : Layout m rows.length heats.length)
    (length : bounds.length = heats.length)
    (zeroRows : ∀ v, rowValue rows v = 0) (zeroHeats : ∀ o, heatValue heats o = 0)
    (resistive : ∀ i : Fin m.faces.length, 0 < (m.face i).resistance.val) :
    let u := Units.binary c t r
    ∃ exponent, heat_exponent c t r = ok exponent ∧
      (Accepted m rows heats bounds ↔
        (∀ v < rows.length, SingleCurrentEvidence.netInflow (m.decodedFace u resistive)
          (m.decodedCurrent u) v = 0) ∧
        ∀ o < bounds.length,
          SingleCurrentEvidence.ownerHeat (m.decodedFace u resistive) (u.duration * m.duration.val)
            (m.decodedCurrent u) o ∈ Set.Icc ((2 : ℝ) ^ exponent.val * (intervalAt bounds o).lower.val)
              ((2 : ℝ) ^ exponent.val * (intervalAt bounds o).upper.val)) := by
  obtain ⟨exponent, run, scale⟩ := Units.binary_heat c t r
  exact ⟨exponent, run, scale ▸ accepted_iff_physical m _ rows heats bounds layout length zeroRows
    zeroHeats resistive⟩

/-- info: 'Mhd.SignedCurrentReplay.slot_heat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slot_heat_spec

/-- info: 'Mhd.SignedCurrentReplay.accumulate_faces_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accumulate_faces_spec

/-- info: 'Mhd.SignedCurrentReplay.complete_iff_owner_totals_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete_iff_owner_totals_fit

/-- info: 'Mhd.SignedCurrentReplay.accepted_iff_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_iff_physical

/-- info: 'Mhd.SignedCurrentReplay.accepted_iff_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_iff_binary

end Mhd.SignedCurrentReplay
