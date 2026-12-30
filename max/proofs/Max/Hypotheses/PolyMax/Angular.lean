import Max.Hypotheses.PolyMax.Angular.Forward

/-! # Physical doubling for real Coulomb fields

No restriction on the signs, separations or multiplicities of the sites
is required. The lower bound on clearance is measured from the center.
The argument first controls the initial contracted jets from the small
ball, then propagates them with the finite recurrence, and finally returns
to physical space by taking the circular average of the null series.
-/

namespace Max.Hypotheses.PolyMax.Angular

open Electrostatics Metric Set
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x b : Space}
  {r W : ℝ}

/-- A bound on the open ball propagates to the doubled closed ball. -/
theorem component_bound (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i))
    (small : ∀ y ∈ ball x r, |⟪b,field p q y⟫| ≤ W) :
    ∀ y ∈ closedBall x (2*r), |⟪b,field p q y⟫| ≤ (2^132)^Fintype.card ι * W := by
  intro y hy
  exact quadruple (x := x) (t := r/2) (by positivity) (fun i => by linarith [far i])
    (fun z hz => small z (mem_ball.mpr (by linarith))) y (by linarith [mem_closedBall.mp hy])

/-- For the norm, project onto the value at the point under consideration. -/
theorem field_bound (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i))
    (small : ∀ y ∈ ball x r, ‖field p q y‖ ≤ W) :
    ∀ y ∈ closedBall x (2*r), ‖field p q y‖ ≤ (2^132)^Fintype.card ι * W := by
  intro y hy
  have hW := (norm_nonneg _).trans (small x (mem_ball_self hr))
  by_cases h : field p q y = 0
  · rw [h,norm_zero]
    positivity
  let v := field p q y
  have start (z : Space) (hz : z ∈ ball x r) : |⟪v,field p q z⟫| ≤ ‖v‖ * W :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (small z hz) (norm_nonneg _))
  have hh := component_bound hr far start y hy
  change |⟪v,v⟫| ≤ _ at hh
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _), sq, mul_left_comm] at hh
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp hh

private theorem continuous_field (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i))
    (q : ι → ℝ) : ContinuousOn (field p q) (closedBall x r) := by
  apply continuousOn_finsetSum
  intro i _
  have ne (y : Space) (hy : y ∈ closedBall x r) : dist y (p i) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    apply dist_ne_zero.mpr
    rintro rfl
    have h := mem_closedBall.mp hy
    rw [dist_comm] at h
    linarith [far i]
  exact (continuousOn_const.div ((continuous_id.dist continuous_const).continuousOn.pow 3) ne).smul
    (continuousOn_id.sub continuousOn_const)

private theorem sup_bound {f : Space → ℝ} {C : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall x r))
    (step : ∀ A, (∀ y ∈ ball x r, f y ≤ A) → ∀ y ∈ closedBall x (2*r), f y ≤ C*A) :
    sSup (f '' ball x (2*r)) ≤ C * sSup (f '' ball x r) := by
  have bd := ((isCompact_closedBall x r).image_of_continuousOn hf).bddAbove
  have small := bd.mono (image_mono ball_subset_closedBall)
  apply csSup_le ((nonempty_ball.mpr (by positivity : 0 < 2*r)).image f)
  rintro _ ⟨y,hy,rfl⟩
  exact step _ (fun z hz => le_csSup small (mem_image_of_mem _ hz)) y (ball_subset_closedBall hy)

/-- Physical ball doubling for every real linear projection. -/
theorem component_doubling (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i))
    (q : ι → ℝ) (b : Space) :
    sSup ((fun y => |⟪b,field p q y⟫|) '' ball x (2*r)) ≤
      (2^132)^Fintype.card ι * sSup ((fun y => |⟪b,field p q y⟫|) '' ball x r) :=
  sup_bound hr (continuousOn_const.inner (continuous_field hr far q)).abs
    fun _ => component_bound hr far

/-- Physical ball doubling for the vector field norm. -/
theorem field_doubling (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i)) (q : ι → ℝ) :
    sSup ((fun y => ‖field p q y‖) '' ball x (2*r)) ≤
      (2^132)^Fintype.card ι * sSup ((fun y => ‖field p q y‖) '' ball x r) :=
  sup_bound hr (continuous_field hr far q).norm fun _ => field_bound hr far

end
end Max.Hypotheses.PolyMax.Angular
