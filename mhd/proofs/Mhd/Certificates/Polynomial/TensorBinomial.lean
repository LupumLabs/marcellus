import Mhd.Certificates.Polynomial.TensorSupport
import Mhd.Certificates.Polynomial.ComplementRule
import Mathlib.Algebra.Group.ForwardDiff

/-!
# The last interaction order before exact isolation

When each block omits just the highest interaction, its signed rule is
the alternating binomial sum. On the all-changed pattern the reciprocal
product of the punctured binary cube sizes is the sharp error, and the
normalized minimizer is globally unique.
-/

namespace Mhd.Certificates.Polynomial.Product
noncomputable section

open Finset Mhd.Certificates.Polynomial.SignedMoments

/-- Shell i has distance i+1 from the target. -/
def binomialWeight {n : ℕ} (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ i.val * n.choose (i.val+1)

theorem binomial_moments (k : ℕ) :
    Moments k (sample (n := k+1)) binomialWeight := by
  intro j
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) j.isLt) (1 - (k+1 : ℕ))
  rw [fwdDiff_iter_eq_sum_shift,← sum_range_reflect,sum_range_succ'] at h
  simp only [Nat.add_sub_cancel,tsub_zero,tsub_self,Nat.choose_self,pow_zero,
    Nat.cast_one,nsmul_eq_mul,mul_one,sub_add_cancel,one_pow,one_smul,Pi.zero_apply] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  have he : (∑ i : Fin (k+1), binomialWeight i * sample i ^ j.val) =
      -∑ i : Fin (k+1), ((-1 : ℤ) ^ (k+1-(k+1-(i.val+1))) *
        (k+1).choose (k+1-(i.val+1))) •
          (1 - ((k+1 : ℕ) : ℝ) + ↑(k+1-(i.val+1) : ℕ)) ^ j.val := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val + 1 ≤ k+1 := i.isLt
    rw [Nat.sub_sub_self hi,Nat.choose_symm hi,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_sub hi]
    rw [show (1 : ℝ) - ↑(k+1 : ℕ) + (↑(k+1 : ℕ) - ↑(i.val+1 : ℕ)) = sample i by
      unfold sample; ring]
    rw [pow_succ,binomialWeight]
    ring
  rw [he]
  linarith only [h]

theorem binomial_mass (n : ℕ) :
    mass (binomialWeight (n := n)) = (2 : ℝ)^n - 1 := by
  have h := Nat.sum_range_choose n
  rw [sum_range_succ',Nat.choose_zero_right] at h
  simp only [mass,binomialWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  rw [← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i => n.choose (i+1)) n,eq_sub_iff_add_eq]
  exact_mod_cast h

theorem blockError_succ (k : ℕ) :
    blockError (k+1) k = ((2 : ℝ)^(k+1) - 1)⁻¹ := by
  obtain ⟨S⟩ := shellSupport_nonempty (k+1) k
  have hs : S.shells.card = k+1 := by rw [S.card,min_self]
  have he := Exchange.moments_ext sample_injective (Exchange.rule_moments sample_injective hs)
    (binomial_moments k) (s := univ) (by simp) (by simp)
  rw [← S.optimum (Nat.lt_succ_self _),he,binomial_mass]

/-- Only the all-changed inputs are constrained, yet the function is
uniquely determined even where some blocks are still at the target. -/
theorem unique_binomial_pattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n k : ι → ℕ} {α : (i : ι) → Fin (n i) → Type*} [∀ i j, Nontrivial (α i j)]
    (z : ∀ i j, α i j) (hk : ∀ i, n i = k i + 1) :
    ∃! f, Separate k f ∧ f z = 1 ∧ ∀ x, (∀ i, x i ≠ z i) →
      |f x| ≤ ∏ i, ((2 : ℝ)^(n i) - 1)⁻¹ := by
  have he (i : ι) : ((2 : ℝ)^(n i) - 1)⁻¹ = blockError (n i) (k i) := by
    rw [hk,blockError_succ]
  simp_rw [he]
  exact unique_full_pattern z hk

end
end Mhd.Certificates.Polynomial.Product
