import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost
import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # Operator cost of the inverse-cube series

The scalar majorant for the power series controls every moment of a
signed sample after multiplication by the inverse-cube remainder.
This is stronger than a uniform pointwise error, which would leave the
unknown total variation of the annihilating measure in the estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatSeries

open Finset Conditioned.InvCube BranchFlatMoment BranchFlatCost

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {f z : ι → ℝ}
variable {A r : ℝ} {N : ℕ}

theorem series {g : ℕ → ι → ℝ} {b : ℕ → ℝ} (h : ∀ j, Cost v (g j) (b j))
    (s : ∀ i, HasSum (fun j => g j i) (f i)) (sb : HasSum b A) : Cost v f A := by
  refine ⟨sb.nonneg (fun j => (h j).pos),?_⟩
  intro u M hm hM d
  have sum := hasSum_sum (s := univ) fun i _ =>
    ((s i).mul_left (u i)).mul_right (mon d (v i))
  rw [← Real.norm_eq_abs]
  exact sum.norm_le_of_bounded (sb.mul_right M)
    (fun j => by rw [Real.norm_eq_abs]; exact (h j).control hm hM d)

private theorem half : value (1/2) ≤ 8 := by
  have pos : 0 < Real.sqrt (1-(1/2:ℝ)) := by norm_num
  have le : (1:ℝ)/2 ≤ Real.sqrt (1-1/2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [value,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) le 3]

theorem tail_cost (N : ℕ) (box : UnitBox v) (hz : Cost v z (9*r))
    (hr : 0 ≤ r) (tiny : 32*r ≤ 1) :
    Cost v (fun i => value (z i) - truncation N (z i)) ((18*r)^N * 8) := by
  have lt : 9*r < 1 := by linarith
  have term (j : ℕ) : Cost v (fun i => coeff (j+N) * (z i)^(j+N))
      (coeff (j+N) * (9*r)^(j+N)) := by
    simpa only [abs_of_pos (coeff_pos _)] using (hz.pow (j+N)).scale (coeff (j+N))
  have sum := series term (fun i => tail_abs N ((hz.point box i).trans_lt lt))
    (tail N (by positivity) lt)
  apply sum.mono
  apply (le_abs_self _).trans
  exact (tail_bound (x := 9*r) N (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by positivity : 0 ≤ 18*r) (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left half (by positivity))

theorem first_two (x : ℝ) : truncation 2 x = 1 + 3/2*x := by
  simp [truncation,coeff,Finset.sum_range_succ]

theorem first_three (x : ℝ) : truncation 3 x = 1 + 3/2*x + 15/8*x^2 := by
  have c : coeff 2 = 15/8 := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (3/2 : ℝ) 2
    norm_num [Nat.factorial,ascPochhammer_succ_right,Polynomial.smeval_mul,
      Polynomial.smeval_add,Polynomial.smeval_X,nsmul_eq_mul] at h
    unfold coeff
    linarith
  rw [truncation,sum_range_succ,c,← truncation,first_two]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatSeries
