import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus

/-! # Locating a second stationary demand on the four-site chart

The physical axial eigenvalue factors into a positive multiplier and a
single scalar test. The derivative of this test is explicit. At a zero,
the two transverse eigenvalues have exactly the same normalized values
as at the rational fold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTurn

open Electrostatics ReplaySites ReplayAxis ReplayCalculus Filter Topology

set_option autoImplicit false
noncomputable section


variable {s : ℝ}

def turn (s : ℝ) := (1-3*s-2*s^2)*(1+2*s)^3 - radius s^5

def speed (s : ℝ) := (1+2*s)^2*(3-28*s-20*s^2) - 5*s*radius s^3

def scale (s : ℝ) := 6 / ((1-s)*(1+2*s)^3 * radius s^5)

theorem pos (h : Inside s) : 0 < scale s := by
  have a := sub_pos.mpr h.2
  have b : 0 < 1+2*s := by linarith [h.1]
  have c := radius_pos s
  unfold scale
  positivity

theorem factor (h : Inside s) : axial s (demand s) = scale s * turn s := by
  have a := sub_pos.mpr h.2
  have b : 0 < 1+2*s := by linarith [h.1]
  have c := radius_pos s
  unfold axial base demand background scale turn
  rw [show s+1/2 = (1+2*s)/2 by ring]
  field_simp
  linear_combination 24*(1-3*s)*(1+2*s)^3 * (radius_sq s)

theorem dt (s : ℝ) : HasDerivAt turn (speed s) s := by
  have x := hasDerivAt_id' s
  have a := ((x.const_mul 3).const_sub 1).sub ((x.pow 2).const_mul 2)
  have b := ((x.const_mul 2).const_add 1).pow 3
  have r := radius_pos s
  convert (a.mul b).sub ((dr s).pow 5) using 1 <;> try rfl
  simp only [speed,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem along (h : Inside s) (z : turn s = 0) :
    HasDerivAt (fun y => axial y (demand y)) (scale s * speed s) s := by
  have a := sub_pos.mpr h.2
  have b : 0 < 1+2*s := by linarith [h.1]
  have c := radius_pos s
  have r := (dr s).differentiableAt
  have d : DifferentiableAt ℝ scale s := by
    unfold scale
    fun_prop (disch := positivity)
  have e : HasDerivAt (fun y => scale y * turn y) (scale s * speed s) s := by
    simpa only [z,mul_zero,zero_add] using d.hasDerivAt.fun_mul (dt s)
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
  exact factor hy

theorem flat (h : Inside s) (z : turn s = 0) : axial s (demand s) = 0 := by
  rw [factor h,z,mul_zero]

theorem transverse {u : ℝ} (a : axial s u = 0) :
    side s u = -9/radius s^5 ∧ normal s u = 9/radius s^5 := by
  have r := radius_pos s
  have e : 6/radius s^3 = 6*(1+s^2)/radius s^5 := by
    rw [← radius_sq]
    field_simp
  unfold axial at a
  unfold side normal
  rw [e] at a ⊢
  constructor <;> field_simp at a ⊢ <;> linarith

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTurn
