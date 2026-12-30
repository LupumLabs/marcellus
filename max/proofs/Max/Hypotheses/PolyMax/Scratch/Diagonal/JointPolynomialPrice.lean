import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFee
import Max.Hypotheses.PolyMax.Challenge.Maximum

/-! # What the angular estimate pays at polynomial depth

All costs are uniform in the sample, real sites, charges and positive
tolerance satisfying Floor. No lower bound on the unpaid mass is used.
The last inequality is conditional only on the indicated upper bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialPrice

open Electrostatics Level Challenge JointTailSlice JointTailFee JointWeakFloor
open Set Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m d a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def price (n a : ℕ) := 5*2^225 * n^(49+6*a)

def linear (n : ℕ) := 2^(Nat.log 2 n)

theorem range (n : ℕ) [NeZero n] : linear n ≤ n ∧ n < 2 * linear n := by
  refine ⟨Nat.pow_log_le_self _ (NeZero.ne n),?_⟩
  simpa only [linear,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem cost (hd : d ≤ n^a) : loss n d ≤ price n a := by
  have hn := NeZero.pos n
  have hd' : d+1 ≤ 2*n^a := by have := Nat.one_le_pow a n hn; omega
  apply (JointTailFee.compare (n := n) d).trans
  unfold JointWeakArea.budget JointWeakPrice.budget price
  apply (Nat.mul_le_mul_left 5 (Nat.mul_le_mul (JointWeakRate.labels hn)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' 6)))).trans
  rw [pow_add,show 6*a = a*6 by omega,pow_mul]
  exact le_of_eq (by ring)

theorem estimate (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : d ≤ n^a) :
    (m : ℝ≥0∞) ≤ price n a + 2 * unpaid s τ d :=
  (total hn hp hq h s d).trans (add_le_add (by exact_mod_cast cost hd) le_rfl)

theorem quarter (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (d : ℕ)
    (cap : 4 * unpaid s τ d ≤ (m : ℝ≥0∞)) : m ≤ 2 * loss n d := by
  by_contra! high
  have le := JointTailFee.lower (r := 1) hn hp hq h s high
  norm_num at le
  exact le.not_ge cap

theorem explicit (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : d ≤ n^a)
    (cap : 4 * unpaid s τ d ≤ (m : ℝ≥0∞)) : m ≤ 10*2^225 * n^(49+6*a) := by
  apply (quarter hn hp hq h s d cap).trans
  exact (Nat.mul_le_mul_left 2 (cost hd)).trans_eq (by unfold price; ring)

theorem degree55 (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z)
    (cap : 4 * unpaid s τ (linear n) ≤ (m : ℝ≥0∞)) : m ≤ 10*2^225 * n^55 :=
  explicit hn hp hq h s (a := 1) (by simpa using (range n).1) cap

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialPrice
