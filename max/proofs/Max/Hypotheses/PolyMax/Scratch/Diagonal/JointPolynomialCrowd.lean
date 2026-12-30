import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCrowd
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialGate

/-! # The residual at linear depth after three spatial charges

At d equal to the largest power of two below or equal to n, every
light component containing at most n^51 original labels can be paid
within degree 55. Planes, the exceptional angles and annular faces
are charged on the very same sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialCrowd

open Electrostatics Level Challenge JointTailSlice JointWeakFloor
open JointTailPrice JointTailGrid JointTailDebit JointTailSparse JointTailRoster
open JointTailCrowd JointPolynomialPrice
open JointTailComponent JointTailTrace JointTailNamed
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {y : Space}

def bits (n : ℕ) := Nat.log 2 n
def level (n : ℕ) := bits n - 1
def rooms (n : ℕ) := n^51

def remaining (s : Sample p q 0 z) (τ : ℝ) :=
  left s τ (linear n) (bits n) (level n) (rooms n)

def rest (s : Sample p q 0 z) (τ : ℝ) := RayApart.charge p q (remaining s τ)

omit [NeZero n] in
theorem room (hn : 128 ≤ n) :
    7 ≤ bits n ∧ 128 ≤ linear n ∧ 2 ^ level n + 25 ≤ linear n := by
  have ht : 7 ≤ bits n := Nat.le_log_of_pow_le (by decide) hn
  have high : 128 ≤ linear n := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have e : linear n = 2 ^ level n * 2 := by
    rw [← pow_succ,level,Nat.sub_add_cancel (by omega)]
    rfl
  exact ⟨ht,high,by omega⟩

theorem large (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (mem : y ∈ remaining s τ) :
    n^51 < (roster z (cell p q (level n) y)).card ∧
      ∀ j, arrives s j y → path p q (z j) (field p q y) ⊆ cell p q (level n) y :=
  heavy hp hq h (room hn).2.2 s mem

theorem bounds :
    ∃ B : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space}, 128 ≤ n → (∃ i, q i ≠ 0) → ∀ s : Sample p q 0 z,
        JointTailCrowd.cost n (linear n) (bits n) (light s (level n) (rooms n)).card ≤
          B * n^55 := by
  obtain ⟨C,b⟩ := JointTailRoster.bound
  refine ⟨5*2^225 + 2*(2^130 + 4 + C),?_⟩
  intro n m _ p q z hn act s
  have pos := NeZero.pos n
  have dn := (JointPolynomialPrice.range n).1
  have lr := b act s (level n) (rooms n)
  have lt : 2 ^ level n + 1 ≤ n := by have := (room hn).2.2; omega
  have lc : (light s (level n) (rooms n)).card ≤ C*n^55 :=
    lr.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left lt 3))).trans_eq (by unfold rooms; ring))
  have grid : bill n (bits n) (bits n) ≤ 2^130 * n^55 := by
    apply (JointTailScale.price pos (Nat.log_le_self 2 n)).trans
    rw [mul_comm 6,pow_mul]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dn 6)).trans
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have earlier : JointTailFee.loss n (linear n) ≤ 5*2^225 * n^55 :=
    JointPolynomialPrice.cost (n := n) (d := linear n) (a := 1) (by rw [pow_one]; exact dn)
  have face := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right pos (show 2 ≤ 55 by decide))
  exact (Nat.add_le_add earlier (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.add_le_add grid face) lc))).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialCrowd
