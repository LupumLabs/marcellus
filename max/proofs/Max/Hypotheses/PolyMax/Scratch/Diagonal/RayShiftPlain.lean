import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftOrder

/-! # Exact antipodal cancellation on the unshifted cones

Every remote label has a mate with the same anchor distance and
observation distance. Their unshifted rows cancel at every order.
Only the two fourth-order strengths on the axis can contribute.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPlain

open RayRationalFrame RayTripleData RaySeriesDrift
set_option autoImplicit false
noncomputable section

variable {f : Chart 8} {δ : ℝ} {i j : Fin 8}

theorem opposite (fit : Fits (p δ) f 0) (m : ℕ) (k : Fin 3)
    (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (eq : p δ j = -p δ i) :
    kernel (p δ) f 0 k m j = -kernel (p δ) f 0 k m i := by
  have rr : dist 0 (p δ j) = dist 0 (p δ i) := by rw [eq,dist_zero_left,norm_neg,dist_zero_left]
  have rj : r δ j = r δ i := by simpa only [distance] using rr
  have a := RayTripleAnchor.cone fit
  have e : dist (p δ f.1) (p δ j) = dist (p δ f.1) (p δ i) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [RayTripleAnchor.dist_sq a hj,RayTripleAnchor.dist_sq a hi,rj]
  have l : lengthAt (p δ) f j 0 = lengthAt (p δ) f i 0 := by rw [lengthAt,lengthAt,e]
  rw [kernel,kernel,row,row,defect,defect,l,rr,eq,zero_sub,zero_sub,neg_neg,PiLp.neg_apply]
  ring

theorem unit (fit : Fits (p δ) f 0) (m : ℕ) (k : Fin 3) (i : Fin 8) :
    |kernel (p δ) f 0 k m i| ≤ 1 := by
  have a : |row (p δ) f 0 k i 3| ≤ 1 := by
    simpa only [one_pow,mul_one] using size fit one_pos (lower δ i) k 2
  have b := inside fit i
  rw [kernel,abs_mul,abs_pow,abs_of_pos b.1]
  exact mul_le_one₀ a (pow_nonneg b.1.le _)
    (pow_le_one₀ b.1.le (b.2.trans (by norm_num)))

theorem any (fit : Fits (p δ) f 0) (k : Fin 3) (m : ℕ) :
    |∑ i, q δ i * kernel (p δ) f 0 k m i| ≤ 2*δ^4 := by
  let w := kernel (p δ) f 0 k m
  have a : w 5 = -w 2 := opposite fit m k (by decide) (by decide) (by rfl)
  have b : w 6 = -w 3 := opposite fit m k (by decide) (by decide) (by rfl)
  have c : w 7 = -w 4 := opposite fit m k (by decide) (by decide) (by rfl)
  have e : ∑ i, q δ i * w i = δ^4 * (w 0 + w 1) := by
    simp only [Fin.sum_univ_succ]
    change δ^4*w 0 + (δ^4*w 1 + (1*w 2 + (-2*w 3 + (1*w 4 +
      (1*w 5 + (-2*w 6 + (1*w 7 + 0))))))) = _
    rw [a,b,c]
    ring
  rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ δ^4),mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans ((add_le_add
    (unit fit m k 0) (unit fit m k 1)).trans (by norm_num))) (by positivity)

theorem unshifted (fit : Fits (p δ) f 0) (r : RaySeriesFrame.Row 8) :
    |RaySeriesFrame.moment (p δ) (q δ) f r 0| ≤ 2*δ^4 := by
  rw [RaySeriesTransport.linear]
  exact any fit r.1 r.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPlain
