import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRing
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPick

/-! # A uniformly affordable first-order plane for the equatorial ring

The two rows in the horizontal plane are (2ε−6)X and 6−4ε.
Both Bézout multipliers have cost below one for 0 ≤ ε ≤ 1/4.
The dimensionless price stays below 4096 even at exact balance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingPrice

open Polynomial BranchJetRing BranchJetFrame BranchJetMeasure BranchJetPrice BranchJetMenu
open BranchJetPrimitive BranchJetTensor BranchJetResultant BranchFormSlice BranchFormPair

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

def plane : Frame where
  a := 0
  b := ![1,0]
  small := by simp
  short := by intro i; fin_cases i <;> norm_num
  clear := by norm_num

theorem term (ε : ℝ) (i : Fin 3) :
    jet p (q ε) 0 1 1 i = MvPolynomial.C (diag ε i) * MvPolynomial.X i := by
  apply MvPolynomial.funext
  intro x
  let u : Space := WithLp.toLp 2 x
  change MvPolynomial.eval u _ = MvPolynomial.eval u _
  rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,jet,evaluate,tensor,
    ContinuousMultilinearMap.smul_apply,iteratedFDeriv_one_apply]
  simpa using BranchJetRing.derivative ε u i

theorem size (lo : 0 ≤ ε) (hi : ε ≤ 1/4) :
    amp p (q ε) 0 1 1 = 12-4*ε := by
  simp only [amp,term,BranchJetMeasure.size_mul]
  simp only [BranchFormMass.size,MvPolynomial.support_X,
    Finset.sum_singleton,MvPolynomial.coeff_X_same,abs_one,mul_one]
  simp [Fin.sum_univ_three,diag,abs_of_nonpos (by linarith : 2*ε-6 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 6-4*ε),abs_of_nonneg (by linarith : 0 ≤ 2*ε)]
  ring

def slice (ε : ℝ) := sectionPoly (form p (q ε) 0 1 1) plane.a plane.b

theorem image (ε : ℝ) : slice ε = C (ε-3)*X^2 + C (3-2*ε) := by
  apply Polynomial.funext
  intro t
  rw [slice,eval_section]
  simp [plane,form,term,Fin.sum_univ_three,diag]
  ring

theorem rows (ε : ℝ) :
    Polynomial.derivative (slice ε) = C (2*ε-6)*X ∧ radial 1 (slice ε) = C (6-4*ε) := by
  rw [image,radial]
  norm_num [derivative_pow]
  constructor <;> apply Polynomial.funext <;> intro t <;> simp <;> ring

theorem pair (hi : ε ≤ 1/4) : Pair p (q ε) 0 1 1 plane 1 := by
  change Resolves 1 (Polynomial.derivative (slice ε)) (radial 1 (slice ε)) 1
  rw [(rows ε).1,(rows ε).2]
  refine ⟨by decide,(natDegree_C_mul_le _ _).trans (by simp),by rw [natDegree_C]; decide,?_,?_⟩
  · have pos : 1 ≤ 6-4*ε := by linarith
    refine ⟨0,C (6-4*ε)⁻¹,by simp,by rw [natDegree_C]; decide,?_,?_⟩
    · rw [mul_zero,zero_add,← map_mul,mul_inv_cancel₀ (by linarith),map_one,pow_zero]
    simpa [cost,abs_inv,abs_of_pos (by linarith : 0 < 6-4*ε)] using
      (inv_le_one_of_one_le₀ pos)
  have neg : 2*ε-6 ≤ -1 := by linarith
  refine ⟨C (2*ε-6)⁻¹,0,by rw [natDegree_C]; decide,by simp,?_,?_⟩
  · rw [mul_zero,add_zero,mul_right_comm,← map_mul,mul_inv_cancel₀ (by linarith),map_one,
      one_mul,show width 1 = 1 by decide,pow_one]
  simpa [cost,abs_inv] using
    inv_le_one_of_one_le₀ (show 1 ≤ |2*ε-6| by rw [abs_of_neg (by linarith)]; linarith)

theorem affordable (lo : 0 ≤ ε) (hi : ε ≤ 1/4) : Priced p (q ε) 0 1 4096 := by
  refine ⟨plane,1,pair hi,?_⟩
  rw [size lo hi]
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingPrice
