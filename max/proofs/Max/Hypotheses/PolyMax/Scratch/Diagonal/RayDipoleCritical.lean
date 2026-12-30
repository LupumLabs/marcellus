import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrigin

/-! # Transverse critical positions missed by the unsigned scale

The same direction in the open square works throughout the family.
For every threshold the unsigned scale fails there while the signed
opposite-pair estimate applies. This is a statement on the physical
critical locus, without a claim of continuation from a zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleCritical

open Electrostatics RayAtlas RayTransverse RayDipoleSites RayDipoleOrigin
open RayBudget RayAngle RayIntegral

set_option autoImplicit false
noncomputable section

variable {a u B : ℝ}

def axis : Space := !₂[0,0,1]
def target : RaySurface.Plane := (3/4,5/65536)
def J (a u : ℝ) := fderiv ℝ (field (sites a u) (charges u)) 0

theorem inside : target ∈ square := by norm_num [target,square]

theorem bearing_eq (h : Shape a u) : bearing (sites a u) (charges u) 0 = target := by
  rw [bearing,Function.comp_apply,value h]
  have := h.u_pos
  ext <;> norm_num [angle,target,Matrix.cons_val_two] <;> field_simp <;> ring

theorem matrix (h : Shape a u) (v : Space) :
    J a u v = (6*a*u/25) • !₂[24*v 0-7*v 1,-7*v 0-24*v 1,0] := by
  rw [J,fderiv_field (away h),jacobian_apply,Fin.sum_univ_four]
  simp only [length h]
  ext j
  fin_cases j <;>
    norm_num [sites,charges,radii,PiLp.inner_apply,Fin.sum_univ_three,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem kill (h : Shape a u) : J a u axis = 0 := by
  rw [matrix h]
  ext j
  fin_cases j <;> simp [axis]

theorem domain (h : Shape a u) : (0:Space) ∈ Domain (sites a u) (charges u) := by
  refine ⟨⟨away h,?_⟩,?_⟩
  · by_contra nz
    have eq : axis = 0 := ((det_ne_iff_bijective (J a u)).mp nz).1
      ((kill h).trans (map_zero _).symm)
    exact one_ne_zero (congrArg (fun v : Space => v 2) eq)
  rw [value h]
  change 0 < 8*u/5
  have := h.u_pos
  positivity

theorem transverse (h : Shape a u) :
    Transverse (sites a u) (charges u) (dir target) 0 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
  let A := J a u + L.smulRight (dir target)
  have formula (v : Space) : A v = J a u v + v 2 • dir target := rfl
  have pos : 0 < 6*a*u/25 := by have := h.a_pos; have := h.u_pos; positivity
  have inj : Function.Injective A := by
    intro v w eq
    rw [formula,formula,matrix h,matrix h] at eq
    have z := congrArg (fun y : Space => y 2) eq
    norm_num [dir,target,Matrix.cons_val_two] at z
    have zz : v 2 = w 2 := by linarith
    rw [zz,add_left_inj] at eq
    have flat := smul_right_injective _ pos.ne' eq
    have e0 := congrArg (fun y : Space => y 0) flat
    have e1 := congrArg (fun y : Space => y 1) flat
    simp at e0 e1
    ext j
    fin_cases j <;> simp <;> linarith
  exact ⟨L,inj,show Function.Surjective A.toLinearMap from
    LinearMap.injective_iff_surjective.mp inj⟩

theorem example_family (b : 1 ≤ B) :
    ∃ (p : Fin 4 → Space) (q : Fin 4 → ℝ), Function.Injective p ∧
      (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧ (0:Space) ∈ Domain p q ∧
      bearing p q 0 = target ∧ Transverse p q (dir target) 0 ∧
      RayDipoleTest.Strong p q 0 0 1 ∧
      B * ‖field p q 0‖ < Resolution.SplitScale.gap p 0 * Conditioned.slope p q 0 := by
  let u := 1/(3*B)
  have bp := zero_lt_one.trans_le b
  have pos : 0 < u := by unfold u; positivity
  have hi : u < 1 := by rw [show u = _ from rfl,div_lt_one (by positivity)]; linarith
  let a := Real.sqrt (1-u^2)
  have sq : 0 < 1-u^2 := by nlinarith
  have h : Shape a u :=
    ⟨Real.sqrt_pos.mpr sq,pos,by rw [show a^2 = _ from Real.sq_sqrt sq.le]; ring⟩
  refine ⟨_,_,injective h,live h,nonneutral h,domain h,bearing_eq h,transverse h,pair h,?_⟩
  apply lt_of_lt_of_le _ (unsigned h)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small h) bp.le)
  rw [show B*(3*u) = 1 by unfold u; field_simp]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleCritical
