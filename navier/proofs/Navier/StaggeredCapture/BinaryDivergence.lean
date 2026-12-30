import Navier.StaggeredCapture.BinaryGradient
import Navier.StaggeredCapture.DivergenceRow

/-! Divergence in binary64, including all intermediate axis sums. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op addCost overflow nearestEven)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open DivergenceRow

namespace BinaryDivergence

structure Axis where
  g : U64
  lo : U64
  hi : U64

def Axis.word (v : Axis) := BinaryGradient.gradient v.g v.lo v.hi

def Axis.exact (v : Axis) := difference (realValue v.g) (realValue v.lo) (realValue v.hi)

def sum (v : ℕ → Axis) := partialSum Op.add.word 0#u64 (fun a => (v a).word)

def byte : core.convert.From U64 U8 := ⟨fun i => ok (nearestEven i.val false)⟩

theorem init : byte.«from» 0#u8 = ok 0#u64 := by
  change ok (nearestEven (↑(0 : ℕ)) false) = _
  rw [Nat.cast_zero]
  have h := ExactRoundCapture.grid_value (x := 0) (zero := false) (s := 0) (n := 0)
    le_rfl (by simp [ExactRoundCapture.resultSign]) (by norm_num [ExactRoundCapture.overflow_eq])
    (by unfold Semantics.BinaryEncoding.Valid; decide) (Or.inl rfl)
    (by have := ExactRoundCapture.spacing_pos 0; positivity) (by constructor <;> norm_num)
  exact congrArg ok (UScalar.eq_of_val_eq h.1)

def run {d : Usize} (out : Slice U64) (g : Std.Array U64 d) (lo hi : Rows U64 d) :=
  stencil.divergence_row BinaryGradient.cp byte (plus Op.add.word)
    BinaryGradient.sub BinaryGradient.mul (access U64) out g (read lo hi)

/-- One cell of a completed row. The closure supplies its two faces
on each axis in the layout's order. -/
def Applied (n : ℕ) (v : ℕ → Axis) (y : U64) : Prop :=
  ∃ (d : Usize) (g : Std.Array U64 d) (lo hi : Rows U64 d) (out row : Slice U64) (i : ℕ),
    d.val = n ∧ covers lo out.val.length ∧ covers hi out.val.length ∧
    run out g lo hi = ok row ∧ i < out.val.length ∧ row.val[i]! = y ∧
    ∀ a < n, v a = ⟨g.val[a]!, face lo i a, face hi i a⟩

variable {v : ℕ → Axis} {n : ℕ} {y : U64}

theorem Applied.value (h : Applied n v y) : y = sum v n := by
  obtain ⟨d, g, lo, hi, out, row, i, rfl, left, right, call, inside, rfl, axes⟩ := h
  have full := DivergenceRow.map Op.add.word Op.sub.word Op.mul.word 0#u64 g lo hi
    BinaryGradient.cp byte init out left right
  change run out g lo hi ⦃ z => _ ⦄ at full
  rw [call, spec_ok] at full
  rw [full.2 i inside]
  suffices ∀ k ≤ d.val, partialSum Op.add.word 0#u64 (term Op.sub.word Op.mul.word g lo hi i) k =
      sum v k from this _ le_rfl
  intro k bound
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialSum, ih (by omega)]
    change _ = Op.add.word (sum v k) (v k).word
    rw [axes k bound]
    rfl

theorem Applied.same (h : Applied n v y) {z : U64} (other : Applied n v z) : y = z :=
  h.value.trans other.value.symm

/-- Overflow is checked before scaling or cancellation could hide it. -/
def Safe (v : ℕ → Axis) (a : ℕ) : Prop :=
  let t := v a
  exponent t.g < 2047 ∧ exponent t.hi < 2047 ∧ exponent t.lo < 2047 ∧
  |realValue t.hi - realValue t.lo| < overflow ∧
  |realValue t.g * realValue (BinaryGradient.jump t.lo t.hi)| < overflow ∧
  |realValue (sum v a) + realValue t.word| < overflow

theorem sum_succ (v : ℕ → Axis) (n : ℕ) :
    sum v (n+1) = Op.add.word (sum v n) (v n).word := rfl

private theorem next_finite :
    exponent (sum v (n+1)) < 2047 ↔ exponent (sum v n) < 2047 ∧ Safe v n := by
  rw [sum_succ, Op.finite_iff, Axis.word, BinaryGradient.gradient, Op.finite_iff,
    BinaryGradient.jump, Op.finite_iff]
  simp only [Op.exact, Op.eval, ne_eq, reduceCtorEq, not_false_eq_true, true_or, true_and,
    Safe, Axis.word, BinaryGradient.gradient, BinaryGradient.jump, and_assoc]

theorem Applied.finite_iff (h : Applied n v y) :
    exponent y < 2047 ↔ ∀ a < n, Safe v a := by
  rw [h.value]
  clear h
  induction n with
  | zero =>
    exact iff_of_true (by change exponent 0#u64 < 2047; decide)
      (fun a ha => False.elim (Nat.not_lt_zero a ha))
  | succ n ih =>
    rw [next_finite, ih]
    constructor
    · rintro ⟨prev, last⟩ a less
      obtain rfl | lt := eq_or_lt_of_le (Nat.le_of_lt_succ less)
      · exact last
      · exact prev a lt
    · exact fun all => ⟨fun a ha => all a (by omega), all n (by omega)⟩

def charge (v : ℕ → Axis) (a : ℕ) :=
  let t := v a
  addCost (realValue (sum v a)) (realValue t.word) +
    BinaryGradient.gradientCost t.g t.lo t.hi

/-- A finite final sum rules out every nonfinite intermediate. The
addition cost uses the actual rounded partial sum at each step. -/
theorem sum_error (finite : exponent (sum v n) < 2047) :
    |realValue (sum v n) - ∑ a ∈ Finset.range n, (v a).exact| ≤
      ∑ a ∈ Finset.range n, charge v a := by
  induction n with
  | zero =>
    have zero : realValue 0#u64 = 0 := by
      rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
      simp [ExactRoundCapture.signedBy]
    simp [sum, partialSum, zero]
  | succ n ih =>
    rw [sum_succ] at finite
    have prior := ih (Op.operands finite).1
    have axis : |realValue (v n).word - (v n).exact| ≤
        BinaryGradient.gradientCost (v n).g (v n).lo (v n).hi :=
      BinaryGradient.gradient_error (Op.operands finite).2
    rw [sum_succ, Finset.sum_range_succ, Finset.sum_range_succ, charge,
      add_left_comm]
    apply (abs_sub_le _ _ _).trans
    apply add_le_add (Op.add_error finite)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add prior axis)

theorem Applied.error (h : Applied n v y) (finite : exponent y < 2047) :
    |realValue y - ∑ a ∈ Finset.range n, (v a).exact| ≤
      ∑ a ∈ Finset.range n, charge v a := by
  rw [h.value] at finite ⊢
  exact sum_error finite

end BinaryDivergence

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Applied.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Applied.value

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Applied.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Applied.same

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Applied.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Applied.error

end
end Navier.StaggeredCapture
