import Navier.StepRootsCapture.Search
import Navier.StepSignificandCapture.Arithmetic

/-! Square-root brackets in integer significand units. -/

namespace Navier.StepRootsCapture

open Aeneas Aeneas.Std Result WP NavierStepRootsCapture
open Navier.StepReciprocalCapture
open roots

set_option autoImplicit false

theorem one : roots.ONE = ok 4503599627370496#u64 := by unfold roots.ONE; rfl
theorem bias : roots.BIAS = ok 4602678819172646912#u64 := by unfold roots.BIAS roots.ONE; rfl

/-- Upper rounding accepts equality. Lower rounding takes the predecessor
of the first strictly larger power. -/
def enough (d : Direction) (n p : ℕ) : Prop :=
  match d with
  | .Up => n ≤ p
  | .Down => n < p

def Adjacent (d : Direction) (k n m : ℕ) : Prop :=
  match d with
  | .Up => (m-1)^k < n ∧ n ≤ m^k
  | .Down => m^k ≤ n ∧ n < (m+1)^k

private theorem test_square (d : Direction) (n : U128) :
    Tests roots.square.closure.Insts.CoreOpsFunctionFnTupleU64Bool (d,n)
      (fun x => enough d n.val (x^2)) (bit-1) (3*bit) := by
  intro x _ top
  have size := Nat.mul_le_mul top top
  obtain ⟨p, mul, hp⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := core.convert.num.FromU128U64.from x)
    (by rw [core.convert.num.FromU128U64.from_val_eq]; exact size.trans (by unfold bit; scalar_tac)))
  rw [core.convert.num.FromU128U64.from_val_eq, ← sq] at hp
  cases d <;>
    simp [roots.square.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call, lift, mul, enough, hp]

theorem square_spec (d : Direction) (n : U128) (hint : U64)
    (lo : bit ^ 2 ≤ n.val) (hi : n.val < (3*bit)^2) :
    roots.square n hint d ⦃ r => bit ≤ r.val ∧ r.val ≤ 3*bit ∧ Adjacent d 2 n.val r.val ⦄ := by
  have bot : 4503599627370496#u64 - 1#u64 = ok 4503599627370495#u64 := by rfl
  have top : 3#u64 * 4503599627370496#u64 = ok 13510798882111488#u64 := by rfl
  have init : Bracket (fun x => enough d n.val (x^2)) (bit-1) (3*bit)
      4503599627370495#u64 13510798882111488#u64 := by
    refine ⟨le_rfl, by decide, le_rfl, ?_, ?_⟩
    · change ¬enough d n.val ((bit - 1)^2)
      have strict : (bit - 1)^2 < n.val := lt_of_lt_of_le (by decide) lo
      cases d <;> simp only [enough] <;> omega
    · cases d
      · exact hi.le
      · exact hi
  obtain ⟨r, run, lower, upper, prev, now⟩ := spec_imp_exists
    (first_spec _ _ _ _ _ (test_square d n) _ _ init hint)
  simp only [roots.square, one, bot, top, run, bind_tc_ok]
  cases d
  · exact ⟨by unfold bit at *; omega, upper, lt_of_not_ge prev, now⟩
  · obtain ⟨out, sub, hv, _⟩ := spec_imp_exists
      (U64.sub_spec (x := r) (y := 1#u64) (by unfold bit at lower; scalar_tac))
    change out.val = r.val - 1 at hv
    have large : bit ≤ r.val - 1 := by
      have strict : bit < r.val := lt_of_not_ge fun h =>
        (Nat.pow_le_pow_left h 2).not_gt (lt_of_le_of_lt lo now)
      omega
    rw [sub, spec_ok, Adjacent, hv, Nat.sub_add_cancel (by unfold bit at lower; omega)]
    exact ⟨large, by omega, le_of_not_gt prev, now⟩

/-- Significand packing raises at most one low bit above the power of
two. At the power itself the exponent change is exact. -/
theorem pack_spec (m : U64) (lo : bit ≤ m.val) (hi : m.val ≤ 3 * bit) :
    roots.pack m ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 1 ∧
      ∃ q, Normal p.1 q ∧
        ((q = m.val ∧ p.2.val = 0) ∨ (q = (m.val+1)/2 ∧ p.2.val = 1 ∧ 2*bit ≤ m.val)) ∧
        ∀ e : ℤ, rate m.val e ≤ rate q (e + p.2.val) ∧
        (m.val ≤ 2 * bit → rate q (e + p.2.val) = rate m.val e) ⦄ := by
  have twice : 2#u64 * 4503599627370496#u64 = ok 9007199254740992#u64 := by rfl
  simp only [roots.pack, one, bias, twice, bind_tc_ok]
  by_cases small : m < 9007199254740992#u64
  · obtain ⟨s, add, eq⟩ := spec_imp_exists
      (U64.add_spec (x := 4602678819172646912#u64) (y := m) (by scalar_tac))
    have norm : Normal s m.val := ⟨lo, small, eq⟩
    simp only [if_pos small, add, bind_tc_ok, spec_ok]
    exact ⟨by decide, by decide, m.val, norm, .inl ⟨rfl, rfl⟩, fun e => by simp⟩
  have large : 2 * bit ≤ m.val := le_of_not_gt small
  obtain ⟨n, inc, hn⟩ := spec_imp_exists
    (U64.add_spec (x := m) (y := 1#u64) (by unfold bit at hi; scalar_tac))
  change n.val = m.val + 1 at hn
  obtain ⟨q, sh, val⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec n 1#i32 (by decide) (by decide))
  have half : q.val = (m.val+1)/2 := by simpa [Nat.shiftRight_eq_div_pow, hn] using val.1
  obtain ⟨s, add, eq⟩ := spec_imp_exists
    (U64.add_spec (x := 4602678819172646912#u64) (y := q) (by unfold bit at hi; scalar_tac))
  have norm : Normal s q.val := ⟨by omega, by unfold bit at *; omega, eq⟩
  simp only [if_neg small, inc, sh, add, bind_tc_ok, spec_ok]
  refine ⟨by decide, by decide, q.val, norm, .inr ⟨half, rfl, large⟩, fun e => ?_⟩
  have h : rate q.val (e + 1) = rate (2*q.val) e := by
    rw [rate, rate, show e+1-52 = e-52+1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [show (1#i32).val = 1 by rfl, h]
  constructor
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zpow_pos (by norm_num) _).le
  · intro bound
    rw [show 2*q.val = m.val by omega]
theorem adjacent_top (d : Direction) (k n m : ℕ) (small : n < (2*bit)^k)
    (h : Adjacent d k n m) : m ≤ 2 * bit := by
  by_contra! lt
  cases d with
  | Up =>
    exact (Nat.pow_le_pow_left (show 2*bit ≤ m-1 by omega) k).not_gt (h.1.trans small)
  | Down => exact (Nat.pow_le_pow_left lt.le k).not_gt (h.1.trans_lt small)

/-- The inequality is on exact powers so the same specification applies
to square and cube roots, without choosing a library root operation. -/
def Directed (d : Direction) (k : ℕ) (x y : ℝ) : Prop :=
  match d with
  | .Up => x ≤ y ^ k
  | .Down => y ^ k ≤ x

theorem directed_of_adjacent (d : Direction) (m r k n : ℕ) (e j : ℤ)
    (num : n = m * 2 ^ (52 * (k-1) + j.toNat)) (pos : 0 < k) (hj : 0 ≤ j)
    (h : Adjacent d k n r) :
    Directed d k (rate m (k*e+j)) (rate r e) := by
  have nz : (2:ℝ) ≠ 0 := by norm_num
  have scale := zpow_pos (show (0:ℝ) < 2 by norm_num) ((e - 52) * k)
  have input : rate m (k*e+j) = (n:ℝ) * 2 ^ ((e-52) * (k:ℤ)) := by
    rw [rate, num, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc,
      ← zpow_add₀ nz, Int.natCast_add, Int.natCast_mul, Int.natCast_sub pos, Int.natCast_one,
      Int.toNat_of_nonneg hj]
    congr 2
    push_cast
    ring
  rw [input, rate]
  have eq : ((r:ℝ) * 2 ^ (e-52)) ^ k = ((r^k : ℕ) : ℝ) * 2 ^ ((e-52)*(k:ℤ)) := by
    rw [mul_pow, Nat.cast_pow, zpow_mul, zpow_natCast]
  cases d with
  | Up =>
    rw [Directed, eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2) scale.le
  | Down =>
    rw [Directed, eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) scale.le

private theorem radicand (s : U64) (m : ℕ) (h : Normal s m) (odd : Bool)
    (hint : U64) (d : Direction) :
    ∃ n : U128, n.val = m * 2 ^ (52 + odd.toNat) ∧
      roots.sqrt s odd hint d = (do let r ← roots.square n hint d; roots.pack r) := by
  obtain ⟨a, sub, ha⟩ := StepSignificandCapture.digits s m h
  let u := core.convert.num.FromU128U64.from a
  let sh : I32 := if odd then 53#i32 else 52#i32
  have size : sh.val.toNat = 52 + odd.toNat := by cases odd <;> rfl
  obtain ⟨n, call, val, _⟩ := spec_imp_exists (U128.ShiftLeft_IScalar_spec u sh
    (by cases odd <;> decide +revert) (by cases odd <;> decide +revert))
  have fits : m * 2 ^ sh.val.toNat < U128.size := lt_of_le_of_lt
    (Nat.mul_le_mul h.high.le (Nat.pow_le_pow_right (by decide)
      (show sh.val.toNat ≤ 53 by rw [size]; cases odd <;> decide))) (by unfold bit; scalar_tac)
  have hu : u.val = m := ha
  rw [Nat.shiftLeft_eq, hu, Nat.mod_eq_of_lt fits, size] at val
  refine ⟨n, val, ?_⟩
  unfold u sh at call
  cases odd <;> simp only [roots.sqrt, bias, sub, lift, bind_tc_ok, Bool.false_eq_true, if_true,
    if_false] at call ⊢ <;> simp only [call, bind_tc_ok]
/-- A normalized input exponent is uniquely `2*e + odd`, also for
negative exponents. The exact real inequalities hold for any hint. -/
theorem sqrt_spec (s : U64) (m : ℕ) (h : Normal s m) (odd : Bool)
    (hint : U64) (d : Direction) :
    roots.sqrt s odd hint d ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 1 ∧
      ∃ q, Normal p.1 q ∧ ∀ e : ℤ,
        Directed d 2 (rate m (2*e + odd.toNat)) (rate q (e+p.2.val)) ⦄ := by
  obtain ⟨n, val, eval⟩ := radicand s m h odd hint d
  have lo : bit ^ 2 ≤ n.val := by
    have := h.low
    cases odd <;> norm_num [Bool.toNat, bit] at val this ⊢ <;> omega
  have hi : n.val < (2*bit)^2 := by
    have := h.high
    cases odd <;> norm_num [Bool.toNat, bit] at val this ⊢ <;> omega
  obtain ⟨r, run, left, right, adj⟩ := spec_imp_exists
    (square_spec d n hint lo (hi.trans (by decide)))
  obtain ⟨p, pack, h₁, h₂, q, norm, _, represents⟩ := spec_imp_exists (pack_spec r left right)
  simp only [eval, run, bind_tc_ok, pack, spec_ok]
  refine ⟨h₁, h₂, q, norm, fun e => ?_⟩
  rw [(represents e).2 (adjacent_top d 2 _ _ hi adj)]
  have directed := directed_of_adjacent d m r.val 2 n.val e odd.toNat val (by decide)
    (by omega) adj
  simpa only [Nat.cast_ofNat] using directed

/-- info: 'Navier.StepRootsCapture.square_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_spec

/-- info: 'Navier.StepRootsCapture.pack_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack_spec

/-- info: 'Navier.StepRootsCapture.sqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_spec

end Navier.StepRootsCapture
