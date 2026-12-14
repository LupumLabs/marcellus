import Mhd.Kyp.Hall.Locality.PhysicalAdjointBlock

/-!
# Feasible sample envelopes

Two directions in the second block give the coupled bounds for w
without a square root or a small-frequency division in the budget.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

variable {y u p w v : ℝ}

theorem Closed.diagonal (h : Closed y u p w v) (hy : 0 < y) :
    0 ≤ 4*y*(p-u)-1 ∧ 0 ≤ 4*y*u-1 ∧
      0 ≤ 7/5+4*y*v ∧ 0 ≤ 7/5-4*y*(p+v) :=
  ⟨h.1.1,h.2.1,nonneg_of_mul_nonneg_right h.1.2.1 hy,
    nonneg_of_mul_nonneg_right h.2.2.1 hy⟩

theorem Closed.coupled (h : Closed y u p w v) (hy : 0 < y) :
    2-9/5*y+(4*y*(p-u)-1) ≤ 4*y*w ∧ 4*y*w+(7/5+4*y*v) ≤ 14/5-y := by
  obtain ⟨hr,_,ha,_⟩ := h.diagonal hy
  have hl := h.2.quad 1 (-1)
  have hu := h.2.quad y 1
  dsimp only [B] at hl hu
  constructor
  · linarith only [hl,mul_nonneg hy.le (add_nonneg hr ha)]
  apply le_of_mul_le_mul_left _ hy
  linarith only [hu]

theorem envelope_strict (hy : 0 < y) (h : Test y u p w v) :
    1 < 4*y*u ∧ 4*y*u < 9/5 ∧ 2 < 4*y*p ∧ 4*y*p < 14/5 ∧
    2-9/5*y < 4*y*w ∧ 4*y*w < 14/5-y ∧ -7/5 < 4*y*v ∧ 4*y*v < -3/5 := by
  obtain ⟨ha,hb⟩ := (test_iff_pd hy).mp h
  have hr : 0 < 4*y*(p-u)-1 := ha.1
  have hs : 0 < 4*y*u-1 := hb.1
  have ht : 0 < 7/5+4*y*v := pos_of_mul_pos_right ha.right hy.le
  have hz : 0 < 7/5-4*y*(p+v) := pos_of_mul_pos_right hb.right hy.le
  obtain ⟨hl,hu⟩ := (closed_of_test hy h).coupled hy
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hr,hs,ht,hz,hl,hu]

theorem Closed.envelope (h : Closed y u p w v) (hy : 0 < y) :
    1 ≤ 4*y*u ∧ 4*y*u ≤ 9/5 ∧ 2 ≤ 4*y*p ∧ 4*y*p ≤ 14/5 ∧
    2-9/5*y ≤ 4*y*w ∧ 4*y*w ≤ 14/5-y ∧ -7/5 ≤ 4*y*v ∧ 4*y*v ≤ -3/5 := by
  obtain ⟨hr,hs,ht,hz⟩ := h.diagonal hy
  obtain ⟨hl,hu⟩ := h.coupled hy
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hr,hs,ht,hz,hl,hu]

private theorem charge {x b : ℝ} (z : ℝ) (h : |x| ≤ b) : z*x ≤ b*|z| := by
  rw [mul_comm b]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

theorem Closed.le_cost (h : Closed y u p w v) (hy : 0 < y) (hy' : y ≤ 1)
    (a b c d : ℝ) :
    a*(4*y*u) + b*(4*y*p) + c*(4*y*w) + d*(4*y*v) ≤ cost y a b c d := by
  obtain ⟨hu,hu',hp,hp',hw,hw',hv,hv'⟩ := h.envelope hy
  exact add_le_add (add_le_add (add_le_add
    (charge a (abs_le.mpr ⟨by linarith only [hu],hu'⟩))
    (charge b (abs_le.mpr ⟨by linarith only [hp],hp'⟩)))
    (charge c (abs_le.mpr ⟨by linarith only [hw,hy'],hw'⟩)))
    (charge d (abs_le.mpr ⟨by linarith only [hv],by linarith only [hv']⟩))

theorem cost_uniform (hy : 0 ≤ y) {e : ℝ} (hu : |u| ≤ e) (hp : |p| ≤ e)
    (hw : |w| ≤ e) (hv : |v| ≤ e) :
    cost y u p w v ≤ 44/5*e := by
  unfold cost
  linarith only [hu,hp,hw,hv,mul_nonneg hy (abs_nonneg w)]

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
