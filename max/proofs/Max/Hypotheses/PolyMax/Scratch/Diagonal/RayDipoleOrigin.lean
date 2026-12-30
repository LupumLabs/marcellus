import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleSites

/-! # The signed scale stays comparable to the field

At the origin the ratio test for the opposite pair holds. Both outer
labels are much smaller but supply a fixed nonzero share of the field.
The unsigned gap times slope stays at least two while the field vanishes
in the limit. The observation direction is constant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrigin

open Electrostatics RayDipoleSites RayDipoleTest RayIntegral RaySplit RayEuler

set_option autoImplicit false
noncomputable section

variable {a u : ℝ}

theorem value (h : Shape a u) :
    field (sites a u) (charges u) 0 = !₂[8*u/5,6*u/5,u/8192] := by
  rw [field,Fin.sum_univ_four]
  simp only [Electrostatics.weight,length h]
  ext j
  fin_cases j <;> norm_num [sites,charges,radii,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    ring

theorem background (h : Shape a u) :
    restField (sites a u) (charges u) 0 {0,1} = !₂[0,0,u/8192] := by
  rw [restField,inside,show ({0,1} : Finset (Fin 4))ᶜ = {2,3} by decide,
    Finset.sum_pair (by decide : (2:Fin 4) ≠ 3)]
  simp only [force,Conditioned.WeakSite.source,← dist_eq_norm,length h]
  ext j
  fin_cases j <;> norm_num [sites,charges,radii,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem cost (h : Shape a u) :
    grade (sites a u) (charges u) (sites a u 0) {0,1} ≤ 2*u := by
  rw [grade,show ({0,1} : Finset (Fin 4))ᶜ = {2,3} by decide,
    Finset.sum_pair (by decide : (2:Fin 4) ≠ 3),mass,mass]
  have q2 : |charges u 2| = u/128 := by
    change |-u/128| = _
    rw [neg_div,abs_neg,abs_of_nonneg (by have := h.u_pos; positivity)]
  have q3 : |charges u 3| = u/16 := abs_of_nonneg (by
    change 0 ≤ u/16
    have := h.u_pos
    positivity)
  have d2 : 7 ≤ dist (sites a u 0) (sites a u 2) :=
    (show (7:ℝ) ≤ 8-1 by norm_num).trans (distance h 2)
  have d3 : 15 ≤ dist (sites a u 0) (sites a u 3) :=
    (show (15:ℝ) ≤ 16-1 by norm_num).trans (distance h 3)
  have up := h.u_pos
  rw [q2,q3]
  apply le_trans (b := 8192 * (u/128 / 7^3) + 8192 * (u/16 / 15^3))
  · gcongr
  linarith

theorem pair (h : Shape a u) : Strong (sites a u) (charges u) 0 0 1 := by
  have fee : RayDipoleTest.first (sites a u) (charges u) 0 0 1 = 2*u := by
    rw [RayDipoleTest.first,separation h,length h]
    norm_num [charges,radii]
  refine ⟨by decide,layout h,?_,?_⟩
  · rw [fee,background h]
    rw [show charges u 0 + charges u 1 = 0 from neg_add_cancel 1,abs_zero,zero_div,zero_add]
    have up := h.u_pos
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two,div_pow,mul_pow]
    nlinarith only [sq_nonneg u]
  rw [fee,length h,show radii 0 = 1 from rfl,one_mul]
  exact cost h

theorem small (h : Shape a u) : ‖field (sites a u) (charges u) 0‖ ≤ 3*u := by
  have up := h.u_pos
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [value h,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [Matrix.cons_val_two,div_pow,mul_pow]
  nlinarith only [sq_nonneg u]

theorem unsigned (h : Shape a u) :
    2 ≤ Resolution.SplitScale.gap (sites a u) 0 *
      Conditioned.slope (sites a u) (charges u) 0 := by
  have low := Finset.le_inf' Finset.univ_nonempty
    (f := fun i => dist 0 (sites a u i)) (fun i _ => RayDipoleSites.first h i)
  refine le_trans ?_ (le_mul_of_one_le_left ?_ low)
  · simp only [Conditioned.slope,Fin.sum_univ_four,length h]
    norm_num [charges,radii,Matrix.cons_val_two,Matrix.cons_val_three]
    linarith only [abs_nonneg (-u/128),abs_nonneg (u/16)]
  exact Finset.sum_nonneg fun _ _ => by positivity

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrigin
