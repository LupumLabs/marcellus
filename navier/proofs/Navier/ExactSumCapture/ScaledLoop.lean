import Navier.ExactSumCapture.ScaledDigit
import Navier.ExactSumCapture.Ledger

/-! The captured scaled-worker loop, including the zero digit branch.
A prefix accounts for all consumed digits at their original weights. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

open ControlFlow

/-- One unsigned product fits at its signed placement before addition. -/
def Placeable (p : Chunk) : Prop :=
  ∀ xs w, Valid xs w → placed xs w p ⦃ r => ∃ v : Window,
    r.1 = .Stored v ∧ Canonical r.2 v ∧
    (stored r.2 v : ℝ) = stored xs w + unitsAt p ⦄

theorem interior (p : Chunk) (low : -4352 ≤ p.exponent.val) (high : p.exponent.val ≤ 4095) :
    Placeable p := by
  intro xs w valid
  obtain ⟨r, run, v, tag, canon, eq⟩ := spec_imp_exists
    (insert_spec xs w p valid (by decide) low (by unfold position; scalar_tac))
  rw [run, spec_ok]
  exact ⟨v, tag, canon, by rw [eq, Int.cast_add, units_eq p low]⟩

def Ready (s : Scale) (xs : Storage) (w : Window) : Prop :=
  ∀ i : Usize, w.lo.val ≤ i.val → i.val ≤ w.hi.val → ∀ p : Chunk,
    kulisch.scaled_digit s xs w i = ok (some p) → Placeable p

/-- The low digit starts at or above the window floor and even the
extra digit from shifting the high product fits below the guard. -/
theorem ready (s : Scale) (xs : Storage) (w : Window)
    (hs : bounded s) (hw : Valid xs w)
    (lo : 0 ≤ s.exponent.val + 64 * (w.lo.val : ℤ))
    (hi : s.exponent.val + 64 * (w.hi.val : ℤ) ≤ 8447) : Ready s xs w := by
  intro i l h p call
  have spec := scaled_digit_spec s xs w i hs hw l h
  rw [call, spec_ok] at spec
  have power := spec.power p rfl
  exact interior p (by omega) (by omega)

private theorem new_guard (w : Window) (xs : Storage) (hw : Canonical xs w)
    (room : Room (stored xs w)) : Valid xs w ∧ UScalar.cast .Usize w.hi ≠ 135#usize := by
  have valid := (guard_iff xs w hw).mpr ((room_iff _).mp room)
  refine ⟨⟨hw, valid⟩, ?_⟩
  intro guard
  have eq := congrArg UScalar.val guard
  rw [index_cast] at eq
  exact valid.ne eq

theorem guard_index : kulisch.EXACT_WORDS - 1#usize = ok 135#usize := by
  obtain ⟨n, run, eq⟩ := spec_imp_exists
    (Usize.sub_spec (x := kulisch.EXACT_WORDS) (y := 1#usize)
      (by unfold kulisch.EXACT_WORDS; scalar_tac))
  rw [run]
  congr 1
  exact UScalar.eq_of_val_eq (by unfold kulisch.EXACT_WORDS at eq; scalar_tac)

private theorem iterate (s : Scale) (xs : Storage) (w : Window) (ys : Storage)
    (v : Window) (i last : Usize) (hs : bounded s) (hw : Valid xs w) (hv : Valid ys v)
    (prepared : Ready s xs w) (lo : w.lo.val ≤ i.val) (hi : i.val ≤ w.hi.val)
    (stop : last.val = w.hi.val) (z : ℝ)
    (eq : (stored ys v : ℝ) = z + scaled s xs w i.val)
    (room : Room (z + scaled s xs w (i.val+1))) :
    ∃ a u j, kulisch.add_scaled_loop.body xs w.lo w.hi w.sign_ext s last ys v i =
      ok (cont (a, u, j)) ∧ Valid a u ∧ j.val = i.val + 1 ∧
      (stored a u : ℝ) = z + scaled s xs w j.val := by
  have more : i ≤ last := by scalar_tac
  obtain ⟨j, inc, index⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by have := hw.2; scalar_tac))
  change j.val = i.val + 1 at index
  obtain ⟨o, call, result⟩ := spec_imp_exists (scaled_digit_spec s xs w i hs hw lo hi)
  have step := result.step lo
  induction o with
  | none =>
    refine ⟨ys, v, j, ?_, hv, index, ?_⟩
    · simp! only [kulisch.add_scaled_loop.body, if_pos more, call, inc, bind_tc_ok]
    · rw [index, step, contribution, add_zero, eq]
  | some p =>
    obtain ⟨⟨tag, a⟩, insert, u, storedTag, canon, sum⟩ :=
      spec_imp_exists (prepared i lo hi p call ys v hv)
    change tag = .Stored u at storedTag
    subst tag
    change (stored a u : ℝ) = _ at sum
    have next : (stored a u : ℝ) = z + scaled s xs w (i.val+1) := by
      rw [sum, step, contribution, eq, add_assoc]
    obtain ⟨valid, clear⟩ := new_guard u a canon (next.symm ▸ room)
    refine ⟨a, u, j, ?_, valid, index, by rw [index]; exact next⟩
    unfold placed at insert
    simp! only [kulisch.add_scaled_loop.body, if_pos more, call, lift, insert, guard_index,
      if_neg clear, inc, bind_tc_ok]

def Accumulated (z : ℝ) (r : kulisch.Insertion × Storage) : Prop :=
  ∃ v : Window, r.1 = .Stored v ∧ Valid r.2 v ∧ (stored r.2 v : ℝ) = z

theorem valid_room (xs : Storage) (w : Window) (hw : Valid xs w) :
    Room (stored xs w : ℝ) :=
  (room_iff _).mpr ((guard_iff xs w hw.1).mp hw.2)

theorem scan (s : Scale) (xs : Storage) (w : Window) (ys : Storage) (v : Window)
    (hs : bounded s) (hw : Valid xs w) (hv : Valid ys v)
    (live : w.lo.val ≤ w.hi.val) (prepared : Ready s xs w)
    (room : Room (stored ys v + total s xs w)) :
    kulisch.add_scaled ys v xs w s ⦃ r => Accumulated (stored ys v + total s xs w) r ⦄ := by
  let last := UScalar.cast .Usize w.hi
  have stop : last.val = w.hi.val := index_cast _
  simp only [kulisch.add_scaled, lift, bind_tc_ok, kulisch.add_scaled_loop]
  apply loop.spec_decr_nat
    (measure := fun t : Storage × Window × Usize => w.hi.val + 1 - t.2.2.val)
    (inv := fun t : Storage × Window × Usize => Valid t.1 t.2.1 ∧
      w.lo.val ≤ t.2.2.val ∧ t.2.2.val ≤ w.hi.val + 1 ∧
      (stored t.1 t.2.1 : ℝ) = stored ys v + scaled s xs w t.2.2.val)
  · rintro ⟨a, u, i⟩ ⟨valid, lo, hi, eq⟩
    dsimp only at valid lo hi eq ⊢
    by_cases more : i.val ≤ w.hi.val
    · have bound := prefix_room s xs w hw.1 live _ (valid_room ys v hv) room
        (i.val+1) (by omega) (by omega)
      obtain ⟨b, q, j, call, good, inc, next⟩ :=
        iterate s xs w a u i last hs hw valid prepared lo more stop _ eq bound
      dsimp only [last] at call
      simp only [call, spec_ok]
      exact ⟨⟨good, by omega, by omega, next⟩, by omega⟩
    · have done : ¬i ≤ UScalar.cast .Usize w.hi := by
        change ¬i ≤ last
        scalar_tac
      simp only [kulisch.add_scaled_loop.body, if_neg done, spec_ok]
      refine ⟨u, rfl, valid, ?_⟩
      rw [show i.val = w.hi.val+1 by omega, scaled_finish s xs w live] at eq
      exact eq
  · simp only [index_cast, scaled_start s xs w hw.1, add_zero]
    exact ⟨hv, le_rfl, by omega, trivial⟩

/-- Finite destination branch of `add_scaled_exact`. The single-word
case can update directly. A staged result must fit independently before
a destination of the opposite sign is allowed to cancel any of it. -/
def applyScale (s : Scale) (xs : Storage) (w : Window) (ys : Storage) (v : Window) :
    Result (Window × Storage) := do
  if w.lo.val > w.hi.val then ok (v, ys)
  else if w.lo.val < w.hi.val then
    let r ← kulisch.add_scaled zeroWords empty xs w s
    let (u, a) ← unpackInsertion r
    kulisch.merge ys v a u false
  else
    let r ← kulisch.add_scaled ys v xs w s
    unpackInsertion r

theorem apply_spec (s : Scale) (xs : Storage) (w : Window) (ys : Storage) (v : Window)
    (hs : bounded s) (hw : Valid xs w) (hv : Valid ys v) (prepared : Ready s xs w)
    (staged : Room (total s xs w)) (room : Room (stored ys v + total s xs w)) :
    applyScale s xs w ys v ⦃ r => Valid r.2 r.1 ∧
      (stored r.2 r.1 : ℝ) = stored ys v + total s xs w ⦄ := by
  rw [applyScale]
  by_cases live : w.lo.val ≤ w.hi.val
  · rw [if_neg (not_lt.mpr live)]
    by_cases multi : w.lo.val < w.hi.val
    · have safe : Room (stored zeroWords empty + total s xs w) := by
        simpa only [empty_value initial.1, Int.cast_zero, zero_add] using staged
      obtain ⟨⟨tag, a⟩, call, u, status, good, value⟩ := spec_imp_exists
        (scan s xs w zeroWords empty hs hw initial live prepared safe)
      change tag = .Stored u at status
      subst tag
      change (stored a u : ℝ) = _ at value
      rw [empty_value initial.1, Int.cast_zero, zero_add] at value
      obtain ⟨⟨b, out⟩, join, canonical, eq⟩ :=
        spec_imp_exists (merge_spec ys a v u false hv good)
      have exactValue : (stored out b : ℝ) = stored ys v + total s xs w := by
        change stored out b = _ at eq
        rw [eq, show direction false = 1 by rfl, one_mul, Int.cast_add, value]
      simp! only [if_pos multi, call, unpackInsertion, bind_tc_ok, join, spec_ok]
      exact ⟨(new_guard b out canonical (exactValue.symm ▸ room)).1, exactValue⟩
    · obtain ⟨⟨tag, a⟩, call, u, status, good, value⟩ :=
        spec_imp_exists (scan s xs w ys v hs hw hv live prepared room)
      change tag = .Stored u at status
      subst tag
      simp only [if_neg multi, call, unpackInsertion, bind_tc_ok, spec_ok]
      exact ⟨good, value⟩
  · have blank := hw.1.active.resolve_right (fun h => live h.1)
    rw [if_pos (lt_of_not_ge live), spec_ok]
    exact ⟨hv, by subst w; simp [total, empty_value hw.1]⟩

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.ready

/-- info: 'Navier.ExactSumCapture.Worker.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.scan

/-- info: 'Navier.ExactSumCapture.Worker.apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.apply_spec

end Navier.ExactSumCapture
