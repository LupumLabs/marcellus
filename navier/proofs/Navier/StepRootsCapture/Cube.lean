import Navier.StepRootsCapture.Square

/-! Cube root. Compare a three-limb product without a 159-bit machine type. -/

namespace Navier.StepRootsCapture

open Aeneas Aeneas.Std Result WP NavierStepRootsCapture roots
open Navier.StepReciprocalCapture
open Navier.StepSignificandCapture (digits)

set_option autoImplicit false

private abbrev limb : ℕ := 2 ^ 64

private theorem split_word (w : U128) :
    ∃ h, (w >>> 64#i32 : Result U128) = ok h ∧
      w.val = (UScalar.cast .U64 w).val + limb * h.val ∧ h.val < limb := by
  obtain ⟨h, sh, hv, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec w 64#i32 (by decide) (by decide))
  have top : h.val = w.val / limb := by simpa [Nat.shiftRight_eq_div_pow, limb] using hv
  have digits : (UScalar.cast .U64 w).val = w.val % limb := UScalar.cast_val_eq .U64 w
  refine ⟨h, sh, ?_, ?_⟩
  · rw [top, digits, Nat.mod_add_div]
  · rw [top, Nat.div_lt_iff_lt_mul (by decide)]
    unfold limb
    scalar_tac

private theorem limb_small (w : U64) : w.val < limb := by unfold limb; scalar_tac

private theorem cube_limbs (w : U128) (small : w.val ≤ 2 * bit) :
    ∃ sq a low b high c : U128,
      w * w = ok sq ∧ core.convert.num.FromU128U64.from (UScalar.cast .U64 sq) * w = ok low ∧
      (sq >>> 64#i32 : Result U128) = ok a ∧ a * w = ok b ∧
      (low >>> 64#i32 : Result U128) = ok c ∧ b + c = ok high ∧
      w.val ^ 3 = (UScalar.cast .U64 low).val + limb * high.val := by
  obtain ⟨sq, mul, hs⟩ := spec_imp_exists
    (U128.mul_spec (x := w) (y := w) ((Nat.mul_le_mul small small).trans (by unfold bit; scalar_tac)))
  obtain ⟨a, sh, split, bound⟩ := split_word sq
  have narrow := limb_small (UScalar.cast .U64 sq)
  obtain ⟨low, first, hl⟩ := spec_imp_exists
    (U128.mul_spec (x := core.convert.num.FromU128U64.from (UScalar.cast .U64 sq)) (y := w)
      (by rw [core.convert.num.FromU128U64.from_val_eq]
          exact (Nat.mul_le_mul narrow.le small).trans (by unfold limb bit; scalar_tac)))
  rw [core.convert.num.FromU128U64.from_val_eq] at hl
  have room := Nat.mul_le_mul bound.le small
  obtain ⟨b, second, hb⟩ := spec_imp_exists
    (U128.mul_spec (x := a) (y := w) (room.trans (by unfold limb bit; scalar_tac)))
  obtain ⟨c, sh', carry, fit⟩ := split_word low
  obtain ⟨high, add, hh⟩ := spec_imp_exists
    (U128.add_spec (x := b) (y := c) (by
      rw [hb]
      exact (Nat.add_le_add room fit.le).trans (by unfold limb bit; scalar_tac)))
  refine ⟨sq, a, low, b, high, c, mul, first, sh, second, sh', add, ?_⟩
  calc
    _ = sq.val * w.val := by rw [hs]; ring
    _ = low.val + limb * b.val := by rw [split, hl, hb]; ring
    _ = _ := by rw [carry, hh]; ring

private theorem compare (target : U128) (d : Direction) (x : U64) (small : x.val ≤ 2*bit) :
    ∃ b, roots.cube_enough x target d = ok b ∧
      (b = true ↔ enough d (target.val * limb) (x.val^3)) := by
  obtain ⟨sq, a, low, b, high, c, mul, first, sh, second, sh', add, eq⟩ :=
    cube_limbs (core.convert.num.FromU128U64.from x)
      (by rwa [core.convert.num.FromU128U64.from_val_eq])
  rw [core.convert.num.FromU128U64.from_val_eq] at eq
  have tail := limb_small (UScalar.cast .U64 low)
  simp only [roots.cube_enough, lift, mul, first, sh, second, sh', add, bind_tc_ok, eq]
  cases d with
  | Up =>
    simp [enough]
    unfold limb at *
    omega
  | Down =>
    by_cases above : high > target
    · simp only [if_pos above, enough]
      have gt : target.val < high.val := above
      exact ⟨true, rfl, iff_of_true rfl (by unfold limb at *; omega)⟩
    rw [if_neg above]
    by_cases equal : high = target
    · rw [if_pos equal, equal]
      simp [enough]
      unfold limb at *
      omega
    · have below : high.val < target.val := by scalar_tac
      rw [if_neg equal, enough]
      exact ⟨false, rfl, iff_of_false Bool.false_ne_true (by unfold limb at *; omega)⟩

private theorem test_cube (d : Direction) (target : U128) :
    Tests roots.cbrt.closure.Insts.CoreOpsFunctionFnTupleU64Bool (target,d)
      (fun x => enough d (target.val * limb) (x^3)) (bit-1) (2*bit) :=
  fun x _ top => compare target d x top
private def cubeCut (t : U128) (d : Direction) (hint : U64) :=
  roots.first roots.cbrt.closure.Insts.CoreOpsFunctionFnTupleU64Bool
    4503599627370495#u64 9007199254740992#u64 hint (t,d)

private def adjusted (r : U64) (d : Direction) : Result U64 :=
  match d with
  | .Up => ok r
  | .Down => r - 1#u64

private theorem target (s : U64) (m : ℕ) (h : Normal s m) (j : U32)
    (small : j.val < 3) (hint : U64) (d : Direction) :
    ∃ t : U128, t.val * limb = m * 2 ^ (104 + j.val) ∧
      bit ^ 3 ≤ t.val * limb ∧ t.val * limb < (2 * bit) ^ 3 ∧
      roots.cbrt s j hint d = (do
        let r ← cubeCut t d hint
        let a ← adjusted r d
        roots.pack a) := by
  obtain ⟨x, sub, hx⟩ := digits s m h
  obtain ⟨k, add, hk⟩ := spec_imp_exists
    (U32.add_spec (x := 40#u32) (y := j) (by scalar_tac))
  change k.val = 40 + j.val at hk
  obtain ⟨t, sh, ht, _⟩ := spec_imp_exists
    (U128.ShiftLeft_spec (core.convert.num.FromU128U64.from x) k (by omega))
  have fits := lt_of_le_of_lt (Nat.mul_le_mul h.high.le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k.val ≤ 42 by omega)))
    (by unfold bit; scalar_tac : 2*bit * 2^42 < U128.size)
  rw [Nat.shiftLeft_eq, hx, Nat.mod_eq_of_lt fits, hk] at ht
  have eq : t.val * limb = m * 2 ^ (104 + j.val) := by
    rw [ht, mul_assoc, show limb = 2^64 by rfl, ← pow_add]
    congr 2
    omega
  have lo := Nat.mul_le_mul h.low (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 104 ≤ 104 + j.val by omega))
  have hi := Nat.mul_lt_mul_of_pos_right h.high (by decide : 0 < 2 ^ 106)
  have atMost := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 104 + j.val ≤ 106 by omega))
  have bot : 4503599627370496#u64 - 1#u64 = ok 4503599627370495#u64 := by rfl
  have top : 2#u64 * 4503599627370496#u64 = ok 9007199254740992#u64 := by rfl
  refine ⟨t, eq, by rw [eq]; exact lo, by rw [eq]; exact atMost.trans_lt hi, ?_⟩
  simp only [roots.cbrt, bias, sub, lift, add, sh, one, bot, top, bind_tc_ok, cubeCut, adjusted]
  cases d <;> rfl
private theorem search (t : U128) (d : Direction) (hint : U64)
    (lo : bit^3 ≤ t.val * limb) (hi : t.val * limb < (2*bit)^3) :
    ∃ r m, cubeCut t d hint = ok r ∧ adjusted r d = ok m ∧
      bit ≤ m.val ∧ m.val ≤ 2 * bit ∧ Adjacent d 3 (t.val * limb) m.val := by
  have init : Bracket (fun x => enough d (t.val * limb) (x^3)) (bit-1) (2*bit)
      4503599627370495#u64 9007199254740992#u64 := by
    refine ⟨le_rfl, by decide, le_rfl, ?_, ?_⟩
    · change ¬enough d (t.val * limb) ((bit-1)^3)
      have strict : (bit-1)^3 < t.val * limb := lt_of_lt_of_le (by decide) lo
      cases d <;> simp only [enough] <;> omega
    · cases d
      · exact hi.le
      · exact hi
  obtain ⟨r, run, left, right, prev, now⟩ := spec_imp_exists
    (first_spec _ _ _ _ _ (test_cube d t) _ _ init hint)
  cases d with
  | Up => exact ⟨r, r, run, rfl, by unfold bit at *; omega, right, lt_of_not_ge prev, now⟩
  | Down =>
    obtain ⟨m, sub, hv, _⟩ := spec_imp_exists
      (U64.sub_spec (x := r) (y := 1#u64) (by unfold bit at left; scalar_tac))
    change m.val = r.val - 1 at hv
    have strict : bit < r.val := lt_of_not_ge fun h =>
      (Nat.pow_le_pow_left h 3).not_gt (lt_of_le_of_lt lo now)
    refine ⟨r, m, run, sub, by omega, by omega, ?_⟩
    rw [Adjacent, hv, Nat.sub_add_cancel (by omega)]
    exact ⟨le_of_not_gt prev, now⟩

/-- The input exponent is `3*e + j`. Rust supplies its Euclidean
remainder and an arbitrary library hint for the normalized root. -/
theorem cbrt_spec (s : U64) (m : ℕ) (h : Normal s m) (j : U32)
    (small : j.val < 3) (hint : U64) (d : Direction) :
    roots.cbrt s j hint d ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 1 ∧
      ∃ q, Normal p.1 q ∧ ∀ e : ℤ,
        Directed d 3 (rate m (3*e + j.val)) (rate q (e+p.2.val)) ⦄ := by
  obtain ⟨t, val, lo, hi, eval⟩ := target s m h j small hint d
  obtain ⟨r, a, cut, adj, left, right, cube⟩ := search t d hint lo hi
  obtain ⟨p, pack, low, high, q, norm, _, represents⟩ := spec_imp_exists
    (pack_spec a left (right.trans (by decide)))
  simp only [eval, cut, adj, bind_tc_ok, pack, spec_ok]
  refine ⟨low, high, q, norm, fun e => ?_⟩
  rw [(represents e).2 right]
  have directed := directed_of_adjacent d m a.val 3 (t.val*limb) e j.val val (by decide)
    (by omega) cube
  simpa only [Nat.cast_ofNat] using directed

/-- info: 'Navier.StepRootsCapture.cbrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cbrt_spec

end Navier.StepRootsCapture
