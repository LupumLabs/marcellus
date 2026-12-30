import Max.Arithmetic.FastTwoSum
import Max.Generated.FieldEnergySource

/-! Rounding to a power-of-two flux quantum in minimum-subnormal units. -/

namespace Max.Field.Quantum

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.FastTwoSum

set_option autoImplicit false

/-- In units of the least subnormal. The constructor's square bounds
leave much more room than the shift needs. -/
structure Lattice where
  exponent : ℕ
  room : exponent ≤ 2044

namespace Lattice

def unit (q : Lattice) : ℤ := 2 ^ q.exponent

theorem positive (q : Lattice) : 0 < q.unit := by unfold unit; positivity

/-- The shift centers a binade with spacing one quantum. -/
def center : ℤ := 3 * 2^51

/-- Four edge caps plus a face of less than 2^49 quanta fit below 2^53. -/
def cap : ℤ := 15 * 2^47

variable (q : Lattice)

structure Whole (w : U64) (k : ℤ) : Prop where
  finite : FiniteWord w
  value : valueUnits w = k * q.unit

theorem exact_multiple {k : ℤ} (small : |k| < 2^53) (neg : Bool) :
    ∃ w, roundUnits (k * q.unit) neg = some w ∧ q.Whole w k := by
  obtain ⟨w, h, v⟩ := roundUnits_multiple (k := k)
    (by rw [Int.abs_eq_natAbs] at small; exact_mod_cast small) (q.room.trans (by decide)) neg
  exact ⟨w, h, (roundUnits_nearest h).finite, v⟩

set_option exponentiation.threshold 2200 in
private theorem in_range {x : ℤ} (h : |x| ≤ (center + cap) * q.unit) (neg : Bool) :
    ∃ w, roundUnits x neg = some w := by
  cases result : roundUnits x neg with
  | some w => exact ⟨w, rfl⟩
  | none =>
    have huge := roundUnits_none_iff.mp result
    have small : x.natAbs ≤ (3 * 2^51 + 15 * 2^47) * 2^q.exponent := by
      rw [Int.abs_eq_natAbs] at h
      unfold center cap unit at h
      exact_mod_cast h
    have bound := small.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) q.room))
    exact (not_lt_of_ge huge (lt_of_le_of_lt bound
      (Nat.mul_lt_mul_of_pos_right (by decide : (3 * 2^51 + 15 * 2^47 : ℕ) < 2^54 - 1)
        (Nat.two_pow_pos 2044)))).elim

private def copyWord : core.marker.Copy U64 := ⟨{ clone := ok }⟩

/-- Refuse overflow in the model. The proof rules it out in both primitives. -/
private def checked : Option U64 → Result U64
  | some w => ok w
  | none => fail .panic

private def runShift (add sub : U64 → U64 → Option U64) :=
  MaxFieldEnergySource.field.lattice.shifted copyWord
    ⟨fun x y => checked (add x y)⟩ ⟨fun x y => checked (sub x y)⟩

/-- The captured rounding sequence on an already evaluated product. -/
def quantize := runShift roundedAdd roundedSub

private theorem shifted_ok (add sub : U64 → U64 → Option U64) {x shift sum w : U64}
    (ha : add x shift = some sum) (hs : sub sum shift = some w) :
    runShift add sub x shift = ok w := by
  simp only [runShift, MaxFieldEnergySource.field.lattice.shifted, ha, hs, checked, bind_tc_ok]

structure Nearest (x k : ℤ) : Prop where
  bounded : |k| ≤ cap
  nearest : ∀ j : ℤ, |j| ≤ cap → |x - k * q.unit| ≤ |x - j * q.unit|
  even : ∀ j : ℤ, |j| ≤ cap → j ≠ k →
    |x - k * q.unit| = |x - j * q.unit| → k % 2 = 0

private theorem shifted {x shift : U64} (hs : q.Whole shift center)
    (hx : |valueUnits x| ≤ cap * q.unit) :
    ∃ w k, roundedAdd x shift = some w ∧ q.Whole w (center + k) ∧
      q.Nearest (valueUnits x) k := by
  have pos := q.positive
  have bounds := abs_le.mp hx
  have range : |valueUnits x + valueUnits shift| ≤ (center + cap) * q.unit := by
    rw [abs_le, hs.value, add_mul]
    unfold center cap at *
    omega
  obtain ⟨w, hw⟩ := q.in_range range (isNegative x && isNegative shift)
  have near := roundUnits_nearest hw
  have candidates (j : ℤ) (size : |j| ≤ cap) :
      ∃ u, q.Whole u (center + j) := by
    obtain ⟨u, _, hu⟩ := q.exact_multiple (k := center + j) (by
      rw [abs_lt]
      rw [abs_le] at size
      unfold center cap at *
      omega) false
    exact ⟨u, hu⟩
  obtain ⟨l, hl⟩ := candidates (-cap) (by decide)
  obtain ⟨r, hr⟩ := candidates cap (by decide)
  have lo := near.nearest l hl.finite
  have hi := near.nearest r hr.finite
  rw [hs.value, hl.value, add_mul, neg_mul] at lo
  rw [hs.value, hr.value, add_mul] at hi
  have lower : 0 ≤ valueUnits x + center * q.unit - (center * q.unit + -(cap * q.unit)) := by omega
  have upper : valueUnits x + center * q.unit - (center * q.unit + cap * q.unit) ≤ 0 := by omega
  rw [abs_of_nonneg lower, abs_le] at lo
  rw [abs_of_nonpos upper, abs_le] at hi
  have window : |valueUnits w - center * q.unit| ≤ cap * q.unit := by rw [abs_le]; omega
  obtain ⟨m, hm, bit⟩ := binade_index (w := w) (s := q.exponent)
    (by change 2^52 * q.unit ≤ _; unfold center cap at *; omega)
    (by change _ < 2^53 * q.unit; unfold center cap at *; omega)
  change valueUnits w = m * q.unit at hm
  let k := m - center
  have val : valueUnits w = (center + k) * q.unit := by simpa [k] using hm
  have kb : |k| ≤ cap := by
    rw [val, add_mul, add_sub_cancel_left, abs_mul, abs_of_pos pos] at window
    exact le_of_mul_le_mul_right window pos
  refine ⟨w, k, hw, ⟨near.finite, val⟩, kb, ?_, ?_⟩
  · intro j size
    obtain ⟨u, hu⟩ := candidates j size
    have near' := near.nearest u hu.finite
    rw [hs.value, val, hu.value, add_mul, add_mul] at near'
    simpa only [add_comm (valueUnits x) _, add_sub_add_left_eq_sub] using near'
  · intro j size ne tie
    obtain ⟨u, hu⟩ := candidates j size
    have parity := bit (near.evenAtTie u hu.finite (by
      rw [hu.value, val]
      intro eq
      exact ne (add_left_cancel (mul_right_cancel₀ pos.ne' eq))) (by
      rw [hs.value, val, hu.value, add_mul, add_mul]
      simpa only [add_comm (valueUnits x) _, add_sub_add_left_eq_sub] using tie))
    unfold k center
    omega

theorem rounded {x shift : U64} (hs : q.Whole shift center)
    (hx : |valueUnits x| ≤ cap * q.unit) :
    ∃ w k, quantize x shift = ok w ∧ q.Whole w k ∧ q.Nearest (valueUnits x) k := by
  obtain ⟨sum, k, add, hsum, near⟩ := q.shifted hs hx
  have size := near.bounded
  obtain ⟨w, sub, hw⟩ := q.exact_multiple (k := k) (by unfold cap at size; omega)
    (isNegative sum && isNegative (opposite shift))
  refine ⟨w, k, ?_, hw, near⟩
  have cancel : valueUnits sum + valueUnits (opposite shift) = k * q.unit := by
    rw [valueUnits_opposite, hsum.value, hs.value, add_mul]
    abel
  have hsub : roundedSub sum shift = some w := by
    rw [roundedSub, roundedAdd, cancel]
    exact sub
  exact shifted_ok roundedAdd roundedSub add hsub

theorem Nearest.unique {q : Lattice} {x i j : ℤ} (a : q.Nearest x i)
    (b : q.Nearest x j) : i = j := by
  by_contra ne
  have tie := le_antisymm (a.nearest j b.bounded) (b.nearest i a.bounded)
  have ei := a.even j b.bounded (Ne.symm ne) tie
  have ej := b.even i a.bounded ne tie.symm
  let mid := i / 2 + j / 2
  have twice : 2 * mid = i + j := by unfold mid; omega
  have inside : |mid| ≤ cap := by
    have hi := abs_le.mp a.bounded
    have hj := abs_le.mp b.bounded
    rw [abs_le]
    omega
  have apart : i * q.unit ≠ j * q.unit :=
    fun eq => ne (mul_right_cancel₀ q.positive.ne' eq)
  have sum : 2 * x = i * q.unit + j * q.unit := by
    rcases abs_cases (x - i * q.unit) with h | h <;>
      rcases abs_cases (x - j * q.unit) with g | g <;> omega
  have line := congrArg (fun k => k * q.unit) twice
  change (2 * mid) * q.unit = (i+j) * q.unit at line
  rw [mul_assoc, add_mul i j] at line
  have exactMid : x - mid * q.unit = 0 :=
    sub_eq_zero.mpr (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (sum.trans line.symm))
  have closer := a.nearest mid inside
  rw [exactMid, abs_zero, abs_nonpos_iff] at closer
  omega

/-- Negating the product also negates the rounded impulse, including at ties. -/
theorem Nearest.neg {q : Lattice} {x i : ℤ} (h : q.Nearest x i) :
    q.Nearest (-x) (-i) := by
  have flip (a : ℤ) : |-x - (-a) * q.unit| = |x - a * q.unit| := by
    rw [show -x - (-a) * q.unit = -(x - a * q.unit) by ring, abs_neg]
  refine ⟨by simpa using h.bounded, ?_, ?_⟩
  · intro j hj
    have le := h.nearest (-j) (by simpa using hj)
    rw [← flip i, ← flip (-j), neg_neg] at le
    exact le
  · intro j hj ne tie
    have eq : |x - i * q.unit| = |x - (-j) * q.unit| := by
      rw [← flip i, ← flip (-j), neg_neg]
      exact tie
    have parity := h.even (-j) (by simpa using hj) (by omega) eq
    omega


private theorem Nearest.upper {q : Lattice} {x k : ℤ} (h : q.Nearest x k)
    (hx : |x| ≤ cap * q.unit) : 2 * (x - k * q.unit) ≤ q.unit := by
  have hk := abs_le.mp h.bounded
  have pos := q.positive
  rcases lt_or_eq_of_le hk.2 with lt | eq
  · have le := h.nearest (k + 1) (by rw [abs_le]; omega)
    rw [add_mul, one_mul] at le
    rcases abs_cases (x - k * q.unit) with a | a <;>
      rcases abs_cases (x - (k * q.unit + q.unit)) with b | b <;> omega
  · rw [eq]
    have := (abs_le.mp hx).2
    omega

/-- The quantization error is at most half a quantum. -/
theorem Nearest.error {q : Lattice} {x k : ℤ} (h : q.Nearest x k)
    (hx : |x| ≤ cap * q.unit) : 2 * |x - k * q.unit| ≤ q.unit := by
  have hi := h.upper hx
  have lo := h.neg.upper (by simpa using hx)
  rw [neg_mul] at lo
  rcases abs_cases (x - k * q.unit) with a | a <;> omega

/-- The products must be opposites after multiplication. Their zero signs may differ. -/
theorem reversal {x y shift : U64} (hs : q.Whole shift center)
    (hx : |valueUnits x| ≤ cap * q.unit) (hy : valueUnits y = -valueUnits x) :
    ∃ a b k, quantize x shift = ok a ∧ quantize y shift = ok b ∧
      q.Whole a k ∧ q.Whole b (-k) ∧ |k| ≤ cap := by
  obtain ⟨a, i, ra, ha, sa⟩ := q.rounded hs hx
  obtain ⟨b, j, rb, hb, sb⟩ := q.rounded (x := y) hs (by rwa [hy, abs_neg])
  rw [hy] at sb
  rw [sb.unique sa.neg] at hb
  exact ⟨a, b, i, ra, rb, ha, hb, sa.bounded⟩

end Lattice
end Max.Field.Quantum

/-- info: 'Max.Field.Quantum.Lattice.rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.rounded

/-- info: 'Max.Field.Quantum.Lattice.Nearest.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.Nearest.error

/-- info: 'Max.Field.Quantum.Lattice.reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Quantum.Lattice.reversal
