import Navier.StatisticsCapture.Population
import Navier.ProbeCapture.Weights

/-! Bounds for the captured binary64 Welford update in scaled units.
The old sum is itself a candidate for nearest rounding. This bounds each
increment without compounding a relative error at every observation. -/

namespace Navier.StatisticsCapture.Binary

open Aeneas Aeneas.Std Result WP NavierStatisticsCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (Correct Op overflow overflow_eq integer)
open Navier.ProbeCapture (cp byte)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

abbrev FiniteWord := Navier.ProbeCapture.Finite

def mul : core.ops.arith.Mul U64 U64 U64 := ⟨fun x y => ok (Op.mul.word x y)⟩
def add : core.ops.arith.Add U64 U64 U64 := ⟨fun x y => ok (Op.add.word x y)⟩
def div : core.ops.arith.Div U64 U64 U64 := ⟨fun x y => ok (Op.div.word x y)⟩

def cmp : core.cmp.PartialOrd U64 U64 :=
  { Navier.ProbeCapture.compare with lt := fun x y => ok (decide (realValue x < realValue y)) }

def Bounded (x : U64) (limit : ℝ) := FiniteWord x ∧ 0 ≤ realValue x ∧ realValue x ≤ limit

private theorem positive {x : ℝ} {sign : Bool} {w : U64} (h : Correct x sign w)
    (lo : 0 ≤ x) (hi : x ≤ 2^900) : Bounded w (2 * x) := by
  have finite : FiniteWord w := h.finite.mpr (by
    rw [abs_of_nonneg lo, overflow_eq]
    exact hi.trans_lt (by norm_num))
  have err := h.cost_bound finite
  have close := abs_le.mp (err.trans (min_le_left _ _))
  rw [abs_of_nonneg lo] at close
  exact ⟨finite, by linarith, by linarith⟩

theorem square {d : U64} (fd : FiniteWord d) (hd : |realValue d| ≤ 2^400) :
    Bounded (Op.mul.word d d) (2^801) := by
  have le : realValue d * realValue d ≤ 2^800 := by
    rw [← abs_mul_abs_self]
    exact (mul_self_le_mul_self (abs_nonneg _) hd).trans_eq (by norm_num)
  have ok := positive (Op.mul.correct d d fd fd (.inl (by decide)))
    (mul_self_nonneg _) (le.trans (by norm_num))
  exact ⟨ok.1, ok.2.1, ok.2.2.trans ((mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by norm_num))⟩

theorem correction {d old new : U64} (fd : FiniteWord d) (hd : |realValue d| ≤ 2^400)
    (fo : FiniteWord old) (fn : FiniteWord new) (ho : 0 ≤ realValue old)
    (hn : 0 < realValue new) (order : realValue old ≤ realValue new) :
    Bounded (Op.mul.word (Op.mul.word d d) (Op.div.word old new)) (2^803) := by
  have sq := square fd hd
  have ratio := positive (Op.div.correct old new fo fn (.inr hn.ne')) (div_nonneg ho hn.le)
    (((div_le_one hn).mpr order).trans (by norm_num))
  have two : realValue (Op.div.word old new) ≤ 2 :=
    ratio.2.2.trans (mul_le_of_le_one_right (by norm_num) ((div_le_one hn).mpr order))
  have bound := mul_le_mul sq.2.2 two ratio.2.1 (by positivity)
  have h := positive (Op.mul.correct _ _ sq.1 ratio.1 (.inl (by decide)))
    (mul_nonneg sq.2.1 ratio.2.1) (bound.trans (by norm_num))
  exact ⟨h.1, h.2.1, h.2.2.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by norm_num))⟩

theorem accumulation {m v : U64} {n : ℕ} (room : n < 2^64)
    (hm : Bounded m (n * 2^804)) (hv : Bounded v (2^803)) :
    Bounded (Op.add.word m v) ((n+1:ℕ) * 2^804) := by
  have size : (n:ℝ) ≤ 2^64 := by exact_mod_cast room.le
  have upper := hm.2.2.trans (mul_le_mul_of_nonneg_right size (by positivity))
  have finite := (positive (Op.add.correct m v hm.1 hv.1 (.inl (by decide)))
    (add_nonneg hm.2.1 hv.2.1) ((add_le_add upper hv.2.2).trans (by norm_num))).1
  have error := (Op.add_error finite).trans (min_le_of_left_le (min_le_right _ _))
  rw [abs_of_nonneg hv.2.1] at error
  have close := abs_le.mp error
  rw [Bounded, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have twice : (2:ℝ) * 2^803 = 2^804 := by norm_num
  exact ⟨finite, by linarith [hm.2.1], by linarith [hm.2.2, hv.2.2]⟩

theorem update {m d old new : U64} {n : ℕ} (room : n < 2^64)
    (hm : Bounded m (n * 2^804)) (fd : FiniteWord d) (hd : |realValue d| ≤ 2^400)
    (fo : FiniteWord old) (fn : FiniteWord new) (ho : 0 ≤ realValue old)
    (hn : 0 < realValue new) (order : realValue old ≤ realValue new) :
    kernel.update cp mul add div m d old new ⦃ w => Bounded w ((n+1:ℕ) * 2^804) ⦄ := by
  simp only [kernel.update, mul, div, add, bind_tc_ok, spec_ok]
  exact accumulation room hm (correction fd hd fo fn ho hn order)

theorem clamp {x : U64} (hx : FiniteWord x) :
    kernel.nonnegative byte cmp x ⦃ w => FiniteWord w ∧ realValue w = max 0 (realValue x) ⦄ := by
  obtain ⟨fz, ez⟩ := integer (0#u8).val (by decide)
  rw [show (0#u8).val = 0 by rfl, Nat.cast_zero] at ez fz
  simp only [kernel.nonnegative, byte, cmp, bind_tc_ok, decide_eq_true_eq,
    show (0#u8).val = 0 by rfl, Nat.cast_zero, ez]
  split
  next neg => rw [spec_ok]; exact ⟨fz, ez.trans (max_eq_left neg.le).symm⟩
  next pos => rw [spec_ok]; exact ⟨hx, (max_eq_right (le_of_not_gt pos)).symm⟩

theorem variance {m count : U64} {n : ℕ} (room : n ≤ 2^64)
    (hm : Bounded m (n * 2^804)) (fc : FiniteWord count)
    (hc : realValue count = 0 ∨ 1 ≤ realValue count) :
    kernel.variance byte cmp div m count ⦃ w =>
      Bounded w (2^869) ∧ 0 ≤ Real.sqrt (realValue w) ⦄ := by
  obtain ⟨fz, ez⟩ := integer (0#u8).val (by decide)
  rw [show (0#u8).val = 0 by rfl, Nat.cast_zero] at ez fz
  have zero : realValue (Navier.ExactRoundCapture.nearestEven 0 false) = 0 := ez
  have eq (a b : U64) : cmp.partialEqInst.eq a b = ok (decide (realValue a = realValue b)) := rfl
  have first : byte.from 0#u8 = ok (Navier.ExactRoundCapture.nearestEven 0 false) := by
    simp [byte, show (0#u8).val = 0 by rfl]
  simp only [kernel.variance, eq, first, div, bind_tc_ok, zero, decide_eq_true_eq]
  split
  · rw [spec_ok]
    exact ⟨⟨fz, ez.ge, ez.trans_le (by positivity)⟩, Real.sqrt_nonneg _⟩
  next ne =>
    have pos := hc.resolve_left ne
    have size : (n:ℝ) ≤ 2^64 := by exact_mod_cast room
    have bound := (div_le_self hm.2.1 pos).trans
      (hm.2.2.trans (mul_le_mul_of_nonneg_right size (by positivity)))
    have result := positive (Op.div.correct m count hm.1 fc (.inr ne))
      (div_nonneg hm.2.1 (zero_le_one.trans pos)) (bound.trans (by norm_num))
    obtain ⟨w, run, fin, val⟩ := spec_imp_exists (clamp result.1)
    rw [max_eq_right result.2.1] at val
    rw [run, spec_ok]
    exact ⟨⟨fin, result.2.1.trans_eq val.symm, val.trans_le (result.2.2.trans
      ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)))⟩,
      Real.sqrt_nonneg _⟩

end
/-- info: 'Navier.StatisticsCapture.Binary.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms update

/-- info: 'Navier.StatisticsCapture.Binary.clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clamp

/-- info: 'Navier.StatisticsCapture.Binary.variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance

end Navier.StatisticsCapture.Binary
