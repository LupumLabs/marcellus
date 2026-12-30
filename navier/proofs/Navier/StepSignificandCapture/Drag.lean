import Navier.StepSignificandCapture.Ceiling
import Navier.Arithmetic.Signed

/-! The drag fast path compares a rounded product of a rounded
difference with the largest rounded product over all held faces. -/

namespace Navier.StepSignificandCapture.Drag

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.SourceProofs.Word Navier.StepReciprocalCapture
open Navier.SourceProofs.Arithmetic.Signed (signedWord)

set_option autoImplicit false
noncomputable section

/-- `None` directs Rust to the per-face rescan. -/
theorem guard_spec (p : U64) :
    significand.drag_ceiling p ⦃ result =>
      match result with
      | none => p.val < bit ∨ infinity ≤ p.val + 2
      | some q => bit ≤ p.val ∧ q.val = p.val + 2 ∧ q.val < infinity ⦄ := by
  have inf : 2047#u64 * 4503599627370496#u64 = ok 9218868437227405312#u64 := by rfl
  have room : 9218868437227405312#u64 - 2#u64 = ok 9218868437227405310#u64 := by rfl
  simp only [significand.drag_ceiling, one, inf, room, bind_tc_ok]
  unfold infinity bit
  split
  · split
    · obtain ⟨q, step, eq⟩ := spec_imp_exists (U64.add_spec
        (x := p) (y := 2#u64) (by scalar_tac))
      simp only [step, bind_tc_ok, spec_ok]
      scalar_tac
    · rw [spec_ok]
      right
      scalar_tac
  · rw [spec_ok]
    left
    scalar_tac

def unit (i : ℕ) : ℝ := 2 ^ i * 2 ^ (-1074 : ℤ)

theorem unit_pos (i : ℕ) : 0 < unit i :=
  mul_pos (pow_pos (by norm_num) _) (zpow_pos (by norm_num) _)

/-- Nearest rounding of a nonnegative real to a finite word. Tie breaking
can go either way. The upper endpoint of the last binade is the virtual
successor 2^1024 used at the IEEE overflow midpoint. -/
structure Nearest (x : ℝ) (w : U64) : Prop where
  finite : w.val < infinity
  closest : ∀ i q : ℕ, i ≤ 2045 → (0 < i → bit ≤ q) → q ≤ 2 * bit →
    |x - seconds w| ≤ |x - q * unit i|

theorem on_grid {w : U64} {i q : ℕ} (eq : magnitude w = q * 2 ^ i) :
    seconds w = (q:ℝ) * unit i := by
  rw [seconds, eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, unit]

/-- The peak's successor beats any rounded word at or below the peak
if the exact value is above their midpoint. -/
theorem midpoint {x : ℝ} {w p : U64} (nearest : Nearest x w) (below : w.val ≤ p.val)
    {i q : ℕ} (word : p.val = i * bit + q) (hi : q < 2 * bit)
    (lo : 0 < i → bit ≤ q) (top : i ≤ 2045) :
    x ≤ ((q:ℝ) + 1 / 2) * unit i := by
  have upper : seconds w ≤ (q:ℝ) * unit i := by
    have bound := grid_le w nearest.finite i q lo hi.le (below.trans_eq word)
    have h := Nat.cast_le (α := ℝ) |>.mpr bound
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [seconds, unit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (zpow_pos (by norm_num) _).le
  have close := nearest.closest i (q+1) top (fun h => (lo h).trans (by omega)) hi
  rw [Nat.cast_add, Nat.cast_one, abs_le] at close
  by_contra! over
  rcases le_total x (((q:ℝ)+1) * unit i) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at close
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at close
    linarith [unit_pos i]


def velocity (w : U64) : ℝ := signedWord w * unit 0

theorem lattice (v u : U64) : ∃ n : ℕ, |velocity v - velocity u| = (n:ℝ) * unit 0 := by
  refine ⟨(signedWord v - signedWord u).natAbs, ?_⟩
  rw [velocity, velocity, ← sub_mul, abs_mul, abs_of_pos (unit_pos 0), ← Int.cast_sub]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Subnormal differences are already exact multiples of the spacing.
Above that binade, half a grid unit costs at most 2^-53 in relative error. -/
theorem difference (v u d : U64) (nearest : Nearest |velocity v - velocity u| d) :
    |velocity v - velocity u| ≤ (1 + 1 / 9007199254740992) * seconds d := by
  obtain ⟨i, q, raw, eq, hi, lo, top⟩ := decompose d nearest.finite
  have le := midpoint nearest le_rfl raw hi lo top
  rw [on_grid eq]
  by_cases lowest : i = 0
  · subst i
    obtain ⟨n, exactDiff⟩ := lattice v u
    rw [exactDiff] at le ⊢
    have range := le_of_mul_le_mul_right le (unit_pos 0)
    have before : n < q + 1 := by
      have lt : (n:ℝ) < (q:ℝ) + 1 := by linarith
      exact_mod_cast lt
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ before))
      (unit_pos 0).le) ?_
    exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (unit_pos 0).le) (by norm_num)
  have low : (4503599627370496:ℝ) ≤ q := by
    have h : 4503599627370496 ≤ q := lo (by omega)
    exact_mod_cast h
  apply le.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (unit_pos i).le

private theorem padding {q w t : ℝ} (size : q ≤ 9007199254740992)
    (pos : 0 ≤ w) (rounded : t ≤ (q + 1 / 2) * w) :
    (1 + 1 / 9007199254740992) * t ≤ (q + 2) * w := by
  refine (mul_le_mul_of_nonneg_left rounded (by norm_num :
    (0:ℝ) ≤ 1 + 1 / 9007199254740992)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) pos


/-- The larger step at the next binade can only help. -/
theorem two_successors {p b : U64} (two : b.val = p.val + 2) (live : b.val < infinity)
    {i q : ℕ} (raw : p.val = i * bit + q)
    (hi : q < 2 * bit) (lo : 0 < i → bit ≤ q) :
    ((q:ℝ) + 2) * unit i ≤ seconds b := by
  have gap : i * bit + (q + 1) < b.val := by omega
  have le := grid_gt b live i (q+1) (fun h => (lo h).trans (by omega)) hi gap
  have cast := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    add_assoc, one_add_one_eq_two] at cast
  rw [seconds, unit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right cast (zpow_pos (by norm_num) _).le

theorem upper {p b : U64} (two : b.val = p.val + 2) (live : b.val < infinity)
    (v u d r : U64) (k : ℝ) (positive : 0 ≤ k)
    (sub : Nearest |velocity v - velocity u| d)
    (mul : Nearest (k * seconds d) r) (peak : r.val ≤ p.val) :
    k * |velocity v - velocity u| ≤ seconds b ∧ seconds r ≤ seconds b := by
  obtain ⟨i, q, raw, _, hi, lo, top⟩ := decompose p (by omega)
  have room := two_successors two live raw hi lo
  have size : (q:ℝ) ≤ 9007199254740992 := by
    have h : q ≤ 9007199254740992 := hi.le
    exact_mod_cast h
  constructor
  · calc
      _ ≤ k * ((1 + 1 / 9007199254740992) * seconds d) :=
        mul_le_mul_of_nonneg_left (difference v u d sub) positive
      _ = (1 + 1 / 9007199254740992) * (k * seconds d) := mul_left_comm _ _ _
      _ ≤ ((q:ℝ) + 2) * unit i := padding size (unit_pos _).le (midpoint mul peak raw hi lo top)
      _ ≤ _ := room
  · have le := grid_le r mul.finite i q lo hi.le (peak.trans_eq raw)
    have cast := Nat.cast_le (α := ℝ) |>.mpr le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at cast
    refine le_trans ?_ room
    rw [seconds, unit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (cast.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      (zpow_pos (by norm_num) _).le

/-- The hypotheses are pointwise. The face that attains the maximum
of the rounded products need not maximize the exact acceleration. -/
theorem fast_path (p : U64) :
    significand.drag_ceiling p ⦃ result =>
      match result with
      | none => p.val < bit ∨ infinity ≤ p.val + 2
      | some b => b.val < infinity ∧ ∀ (v u d r : U64) (k : ℝ), 0 ≤ k →
          Nearest |velocity v - velocity u| d → Nearest (k * seconds d) r →
          r.val ≤ p.val → k * |velocity v - velocity u| ≤ seconds b ∧ seconds r ≤ seconds b ⦄ := by
  obtain ⟨result, run, spec⟩ := spec_imp_exists (guard_spec p)
  rw [run, spec_ok]
  cases result with
  | none => exact spec
  | some b => exact ⟨spec.2.2, upper spec.2.1 spec.2.2⟩

end
/-- info: 'Navier.StepSignificandCapture.Drag.guard_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard_spec

/-- info: 'Navier.StepSignificandCapture.Drag.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference

/-- info: 'Navier.StepSignificandCapture.Drag.two_successors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_successors

/-- info: 'Navier.StepSignificandCapture.Drag.fast_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fast_path

end Navier.StepSignificandCapture.Drag
