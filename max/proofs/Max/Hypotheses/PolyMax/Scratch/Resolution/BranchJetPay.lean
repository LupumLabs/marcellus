import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMeasure
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCount

/-! # Paying for all nondominant coefficients

Let M be the winning amplitude at 192r. If every other initial amplitude
is at most M/(16D), then their total operator cost at radius r is at most
M/(8D). The same allowance covers the axial leakage and another covers
the entire tail. No extra factor n is needed for the initial sum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPay

open Finset BranchJetMeasure BranchJetFit BranchJetExpansion
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {D r M B : ℝ}

private theorem series (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^j ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ',← mul_sum]
    linarith

theorem decay (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (j : ℕ) :
    amp p q c r j * 3^j ≤ (1/2)^j * amp p q c (192*r) j := by
  rw [BranchJetMeasure.scale p q c r (by norm_num : (0:ℝ) ≤ 192),← mul_assoc,← mul_pow,
    mul_comm (amp p q c r j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (nonneg ..)

theorem others (dp : 0 < D) (mp : 0 ≤ M)
    (bd : ∀ j < n, j ≠ k → 16*D * amp p q c (192*r) j ≤ M) :
    8*D * (∑ j ∈ (range n).erase k, amp p q c r j * 3^j) ≤ M := by
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ (range n).erase k, (1/2)^j * (M/2) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      apply (mul_le_mul_of_nonneg_left (decay p q c r j) (by positivity)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [bd j (mem_range.mp mem) ne])
        (by positivity)
    _ ≤ ∑ j ∈ range n, (1/2)^j * (M/2) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
    _ ≤ M := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (series n) (by positivity : 0 ≤ M/2)).trans_eq
        (by ring)

theorem leak (dp : 0 < D) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r : ℝ) (k : ℕ) :
    8*D * (amp p q c r k * ((8*D)⁻¹*6^k)) ≤ amp p q c (192*r) k := by
  rw [BranchJetMeasure.scale p q c r (by norm_num : (0:ℝ) ≤ 192)]
  calc
    _ = 6^k * amp p q c r k := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (nonneg ..)

theorem total [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (r M η : ℝ) (k : ℕ) :
    (∑ i, error p q c r M η k i) =
      48*ratio p c r*M + (∑ j ∈ (range n).erase k, amp p q c r j * 3^j) +
        amp p q c r k * (η*6^k) := by
  simp only [error,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_comm (s := univ) (t := (range n).erase k)]
  simp only [amp,sum_mul]
  push_cast
  ring

theorem paid [NeZero n] (dp : 0 < D) (bp : 0 ≤ B)
    (small : 384*D * ratio p c r ≤ 1) (cap : B * amp p q c (192*r) k ≤ D)
    (bd : ∀ j < n, j ≠ k → 16*D * amp p q c (192*r) j ≤ amp p q c (192*r) k) :
    B * (∑ i, error p q c r (amp p q c (192*r) k) (8*D)⁻¹ k i) ≤ 1/2 := by
  let A := amp p q c (192*r) k
  have ap : 0 ≤ A := nonneg ..
  have sum : 8*D * (∑ i, error p q c r A (8*D)⁻¹ k i) ≤ 3*A := by
    rw [total]
    have a : 8*D * (48*ratio p c r*A) ≤ A := by
      linarith only [mul_le_mul_of_nonneg_right small ap]
    have b := others dp ap bd
    have z : 8*D * (amp p q c r k * ((8*D)⁻¹*6^k)) ≤ A := leak dp p q c r k
    linarith only [a,b,z]
  apply le_of_mul_le_mul_left _ (show 0 < 8*D by positivity)
  rw [mul_left_comm]
  change B * A ≤ D at cap
  exact (mul_le_mul_of_nonneg_left sum bp).trans (by linarith only [cap,dp])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPay
