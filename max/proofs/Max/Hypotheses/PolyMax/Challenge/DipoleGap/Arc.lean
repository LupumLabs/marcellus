import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Plane

/-! # A zero on each circular arc in the testing plane

The parameter t is exactly the common distance to the two inner sites.
Moving the second coordinate from zero to t/2 changes the scalar field
from negative to nonnegative once t⁴ ≥ 128 R³.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {R t a : ℝ}

private def height (t a : ℝ) := Real.sqrt (t^2-1-a^2)
private def point (t a : ℝ) : Space := !₂[0,a,height t a]

private theorem continuous_point (t : ℝ) : Continuous (point t) := by
  apply (PiLp.continuous_toLp 2 _).comp (f := fun a : ℝ => ![0,a,height t a])
  apply continuous_pi
  intro i
  fin_cases i <;> simp [height] <;> fun_prop

private theorem radius (ht : 2 ≤ t) (ha : a ∈ Icc 0 (t/2)) :
    ‖point t a-poles R 0‖ = t := by
  have h : 0 ≤ t^2-1-a^2 := by
    nlinarith only [pow_le_pow_left₀ ha.1 ha.2 2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 2]
  apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t)).mp
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,poles,point,
    Matrix.cons_val_two,height,Real.sq_sqrt h]

private theorem upper (R t a : ℝ) :
    ‖point t a-poles R 2‖^2 = R^2 + (a-R)^2 + (height t a - 1)^2 := by
  change ‖point t a-(!₂[R,R,1] : Space)‖^2 = _
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,point,Matrix.cons_val_two]

private theorem lower (R t a : ℝ) :
    ‖point t a-poles R 4‖^2 = R^2 + (a+R)^2 + (height t a - 1)^2 := by
  change ‖point t a-(!₂[R,-R,1] : Space)‖^2 = _
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,point,Matrix.cons_val_two]

private theorem turn {u v : ℝ} (hr : 0 < R) (ht : 0 < t)
    (hu : R ≤ u) (hv : v ≤ 2*R) (gap : v^2-u^2 = 2*R*t) (nv : 0 ≤ v)
    (large : 128*R^3 ≤ t^4) : 1/t^3 ≤ R*(1/u^3 - 1/v^3) := by
  have pu := hr.trans_le hu
  have uv : u ≤ v := le_of_sq_le_sq (by nlinarith [mul_pos hr ht]) nv
  have pv := pu.trans_le uv
  have low : t/2 ≤ v-u := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [gap,mul_nonneg (sub_nonneg.mpr uv)
      (show 0 ≤ 4*R-(u+v) by linarith)]
  have up : R^2 ≤ v^2+v*u+u^2 := by
    nlinarith only [pow_le_pow_left₀ hr.le hu 2,mul_pos pv pu,sq_nonneg v]
  have cube : t/2*R^2 ≤ v^3-u^3 := by
    refine (mul_le_mul low up (sq_nonneg _) (sub_nonneg.mpr uv)).trans_eq ?_
    ring
  have le : u^3*v^3 ≤ R*(v^3-u^3)*t^3 := by
    calc
      _ ≤ (2*R)^3*(2*R)^3 := by gcongr; exact uv.trans hv
      _ = (R^3/2) * (128*R^3) := by ring
      _ ≤ (R^3/2) * t^4 := by gcongr
      _ = R*(t/2*R^2)*t^3 := by ring
      _ ≤ _ := by gcongr
  field_simp
  nlinarith only [le]

private theorem endpoint (ht : 2 ≤ t) (le : t ≤ R) (large : 128*R^3 ≤ t^4) :
    0 ≤ score R (point t (t/2)) := by
  have hr : 0 < R := by linarith
  have hpos : 0 < t := by linarith
  have hsq : (height t (t/2))^2 = t^2-1-(t/2)^2 :=
    Real.sq_sqrt (by nlinarith)
  have hv : ‖point t (t/2)-poles R 4‖ ≤ 2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [lower]
    have hh : 0 ≤ height t (t/2) := Real.sqrt_nonneg _
    nlinarith only [hsq,hh,pow_le_pow_left₀ hpos.le le 2,mul_le_mul_of_nonneg_right le hr.le]
  have diff : ‖point t (t/2)-poles R 4‖^2 - ‖point t (t/2)-poles R 2‖^2 = 2*R*t := by
    rw [lower,upper]
    ring
  rw [score,radius ht (right_mem_Icc.mpr (by positivity)),sub_nonneg]
  exact turn hr hpos (plane_far hr rfl (by decide : (2:Fin 6) ∉ pair)) hv diff
    (norm_nonneg _) large

theorem on_arc (ht : 2 ≤ t) (le : t ≤ R) (large : 128*R^3 ≤ t^4) :
    ∃ x : Space, x 0 = 0 ∧ ‖x-poles R 0‖ = t ∧ score R x = 0 := by
  have hr : 0 < R := by linarith
  have pos : 0 < t := by linarith
  have lo : score R (point t 0) ≤ 0 := by
    have eq : ‖point t 0-poles R 2‖ = ‖point t 0-poles R 4‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [upper,lower]
      simp
    rw [score,eq,sub_self,mul_zero,zero_sub,neg_nonpos]
    positivity
  have cont : ContinuousOn (fun a => score R (point t a)) (Icc 0 (t/2)) :=
    fun a _ => ((score_continuous hr (show point t a 0 = 0 from rfl)).comp
      (continuous_point t).continuousAt).continuousWithinAt
  obtain ⟨a,ha,zero⟩ := intermediate_value_Icc (by positivity) cont
    (show (0:ℝ) ∈ Icc _ _ from ⟨lo,endpoint ht le large⟩)
  exact ⟨point t a,rfl,radius ht ha,zero⟩

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
