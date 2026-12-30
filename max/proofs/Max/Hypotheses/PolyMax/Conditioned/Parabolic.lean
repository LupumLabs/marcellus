import Max.Hypotheses.PolyMax.Field

/-! # Quadratic coordinates that clear a variable distance

The parametrization is proper and onto. Its exceptional fiber over
the negative axis is a circle. The polynomial peak bound needs neither
a choice of branch nor isolated lifted points.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Set Metric

set_option autoImplicit false
noncomputable section

namespace Parabolic

def square (z : Parameter) : Space :=
  WithLp.toLp 2 ![z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2, 2*z 0*z 1, 2*z 0*z 2]

def point (c : Space) (z : Parameter) := c + square z

theorem continuous (c : Space) : Continuous (point c) := by
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_))
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem distance (c : Space) (z : Parameter) :
    dist (point c z) c = ∑ i, z i ^ 2 := by
  rw [dist_eq_norm, point, add_sub_cancel_left]
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [square, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring

private theorem onto (v : Space) : ∃ z, square z = v := by
  have len : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]
  have h : 0 ≤ (‖v‖ + v 0)/2 := by nlinarith [norm_nonneg v, sq_nonneg (v 1), sq_nonneg (v 2)]
  rcases h.eq_or_lt with zero | pos
  · have eq : v 0 = -‖v‖ := by linarith
    have y : v 1 = 0 := by rw [eq] at len; nlinarith [sq_nonneg (v 2)]
    have z : v 2 = 0 := by rw [eq] at len; nlinarith [sq_nonneg (v 1)]
    refine ⟨![0,√‖v‖,0],?_⟩
    ext i
    fin_cases i <;> simp [square,Real.sq_sqrt (norm_nonneg v),eq,y,z]
  · let a := √((‖v‖ + v 0)/2)
    have ne : a ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
    have ax : a^2 = (‖v‖ + v 0)/2 := Real.sq_sqrt h
    refine ⟨![a, v 1/(2*a), v 2/(2*a)],?_⟩
    ext i
    fin_cases i <;> simp [square] <;> field_simp
    rw [show a^4 = (a^2)^2 by ring,ax]
    linarith

theorem surjective (c : Space) : Function.Surjective (point c) := by
  intro x
  obtain ⟨z,h⟩ := onto (x-c)
  exact ⟨z,by rw [point,h,add_sub_cancel]⟩

theorem proper {K : Set Space} (c : Space) (hk : IsCompact K) :
    IsCompact (point c ⁻¹' K) := by
  obtain ⟨R,sub⟩ := (isBounded_iff_subset_closedBall c).mp hk.isBounded
  refine (isCompact_closedBall (0 : Parameter) (|R|+1)).of_isClosed_subset
    (hk.isClosed.preimage (continuous c)) ?_
  intro z hz
  have h := mem_closedBall.mp (sub hz)
  rw [distance] at h
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have le := (Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (z i),le_abs_self R]

end Parabolic

end
end Max.Hypotheses.PolyMax.Conditioned
