import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasBarrier

/-! # A fixed regular start degenerating to a fold

Five distinct sites with positive strengths. Vary only the two unit
axial charges, by the same amount. The origin remains a zero. Its
Jacobian is diagonal, and only its last eigenvalue tends to zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasSites

open Electrostatics Level Resolution.BranchMoment
open RayDipoleCritical RayDipoleAxis
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def sites : Fin 5 → Space :=
  ![!₂[1,0,0],!₂[-1,0,0],!₂[0,0,-1],!₂[0,0,-2],!₂[0,0,1]]

def charges (t : ℝ) : Fin 5 → ℝ := ![1,1,5/16-t,1,9/16-t]

def radii : Fin 5 → ℝ := ![1,1,1,2,1]

variable {t : ℝ}

theorem varying : Continuous charges := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [charges] <;> fun_prop

theorem lower (short : t < 1/16) (i : Fin 5) : 1/4 ≤ charges t i := by
  fin_cases i <;> norm_num [charges] <;> linarith

theorem pos (short : t < 1/16) (i : Fin 5) : 0 < charges t i :=
  lt_of_lt_of_le (by norm_num) (lower short i)

theorem inj : Function.Injective sites := by
  intro i j eq
  have a := congrArg (fun v : Space => v 0) eq
  have b := congrArg (fun v : Space => v 2) eq
  fin_cases i <;> fin_cases j <;>
    first | rfl | (norm_num [sites] at a; done) | norm_num [sites,Matrix.cons_val_two] at b

theorem radius (i : Fin 5) : dist 0 (sites i) = radii i := by
  apply (sq_eq_sq₀ dist_nonneg (by fin_cases i <;> norm_num [radii])).mp
  rw [dist_zero_left,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> norm_num [sites,radii,Matrix.cons_val_two]

theorem off (i : Fin 5) : (0:Space) ≠ sites i := by
  apply dist_pos.mp
  rw [radius]
  fin_cases i <;> norm_num [radii]

theorem zero (t : ℝ) : field sites (charges t) 0 = 0 := by
  rw [field,Fin.sum_univ_five]
  simp only [weight,radius]
  ext j
  fin_cases j <;> norm_num [sites,charges,radii,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four]
  ring

theorem matrix (t : ℝ) (v : Space) :
    fderiv ℝ (field sites (charges t)) 0 v = !₂[(-3-2*t)*v 0,(3-2*t)*v 1,4*t*v 2] := by
  rw [fderiv_field off,jacobian_apply,Fin.sum_univ_five]
  simp only [radius]
  ext j
  fin_cases j <;> norm_num [sites,charges,radii,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] <;> ring!

theorem sample (tp : 0 < t) (short : t < 1/16) :
    Sample sites (charges t) 0 (fun _ : Fin 1 => 0) := by
  have inj : Function.Injective (fderiv ℝ (field sites (charges t)) 0) := by
    intro v w eq
    rw [matrix,matrix] at eq
    have c (i : Fin 3) := congrArg (fun z : Space => z i) eq
    ext i
    fin_cases i
    · exact mul_left_cancel₀ (by linarith : -3-2*t ≠ 0) (c 0)
    · exact mul_left_cancel₀ (by linarith : 3-2*t ≠ 0) (c 1)
    exact mul_left_cancel₀ (by linarith : 4*t ≠ 0) (c 2)
  refine ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨off,zero t,inj,?_⟩⟩
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field sites (charges t)) 0).toLinearMap)).mp inj

theorem curvature :
    (fderiv ℝ (fderiv ℝ (field sites (charges 0))) 0 axis axis) 2 = -9/8 := by
  rw [← third]
  change SignSpread.FoldDetRate.cubic sites (charges 0) 0 axis = _
  rw [physical off,axial _ _ _ unit,Fin.sum_univ_five]
  simp only [radius,NormedSpace.normalize,← dist_eq_norm,real_inner_comm axis,third]
  norm_num [sites,charges,radii,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasSites
