import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetPrice

/-! # The price of testing a proposed list of transverse functions

Allow 2^β functions in a single shared chart, with β ≤ n. For a
uniform relative determinant cutoff 2^−(2^t+6n+12), testing the first
2^(t+7) powers on both axial scales suffices on a suitably sized subset.
The cost of choosing a chart is at most 2^(2⌈log₂ n⌉+82). This count
includes every source, even when weights vary without a ratio bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualSample

open Electrostatics LiftProject HeightAdaptiveShared HeightAdaptiveSelection
open HeightAdaptiveDualRows HeightAdaptiveDualBound HeightAdaptiveJetCost Finset

set_option autoImplicit false
noncomputable section

variable {n t β : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def overhead (n β : ℕ) := 2*Nat.clog 2 n + β + 84

def order (t : ℕ) := 2^(t+7)

def cap (n β t : ℕ) := 2^overhead n β * lists 0 t

theorem tax_le (n : ℕ) : tax n ≤ 2^(2*Nat.clog 2 n + 82) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : 0 < 2^Nat.clog 2 n := by positivity
  have h : 34*n+1 ≤ 2^Nat.clog 2 n * 2^6 := by omega
  unfold tax
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn h)).trans_eq
  rw [← mul_assoc,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

theorem cost (n β t : ℕ) : tax n * (2^β * width (order t)) ≤ cap n β t := by
  have le : width (order t) ≤ 2^(t+8) := by
    unfold width order
    rw [show t+8 = t+7+1 by omega,pow_succ 2 (t+7)]
    omega
  apply (Nat.mul_le_mul (tax_le n) (Nat.mul_le_mul_left _ le)).trans_eq
  unfold cap overhead lists
  rw [← pow_add,← pow_add,← pow_add]
  congr 1
  omega

theorem room (base : Nat.clog 2 n ≤ t) (size : β ≤ n) :
    73 + precision n t + (overhead n β + (t+6) + 1) ≤ 2*order t := by
  have hn : n ≤ 2^t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp base
  have ht := Nat.lt_two_pow_self (n := t)
  unfold precision overhead order
  rw [pow_add]
  omega

theorem pay {ι : Type} [Fintype ι] [DecidableEq ι]
    {x v : ι → Space} {z : ι → ℝ}
    (h : Chart p q x v z) (base : Nat.clog 2 n ≤ t) (size : β ≤ n)
    (rows : Fintype.card ι ≤ cap n β t + 1)
    (low : ∀ i, 1 ≤ (2:ℝ)^precision n t * |relative p q (x i)|) :
    Paid p q x v z (fun _ => 2^precision n t) (order t) := by
  refine ⟨low,?_⟩
  have many : (Fintype.card ι : ℝ) ≤ 2^(overhead n β + (t+6) + 1) := by
    have le : Fintype.card ι ≤ 2^(overhead n β + (t+6) + 1) := by
      apply rows.trans
      unfold cap lists
      rw [tsub_zero,← pow_add,pow_succ]
      have : 0 < 2^(overhead n β + (t+6)) := by positivity
      omega
    exact_mod_cast le
  have each (i : ι) : axial v z i ^ order t ≤ ((2:ℝ)^(2*order t))⁻¹ := by
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left ..))
      ((h.small i).trans_eq (by norm_num)) _
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (each i) (by positivity : 0 ≤ (2:ℝ)^precision n t))
      (by positivity : 0 ≤ (2:ℝ)^73)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right many (by positivity)) (by positivity)).trans
  have ok := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (room base size)
  rw [pow_add 2 (73 + precision n t),pow_add 2 73] at ok
  apply le_of_eq_of_le _ ((div_le_one (by positivity : 0 < (2:ℝ)^(2*order t))).mpr ok)
  rw [div_eq_mul_inv]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualSample
