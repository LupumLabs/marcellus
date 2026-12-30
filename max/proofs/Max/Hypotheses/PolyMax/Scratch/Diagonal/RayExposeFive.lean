import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal
import Max.Hypotheses.PolyMax.Resolution.BranchCuspQuartic

/-! # The limiting two-jet of the five positive sources

The second derivative projected to the unit axial kernel has
eigenvalues 9/16, 9/16 and −9/8. Its mixed contraction with the
kernel cuts out precisely the transverse plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive

open Electrostatics Resolution Resolution.BranchCuspImplicit
open RayBiasSites RayDipoleAxis Filter Topology
open RayDipoleCritical (axis)
open RayExposeFrame (Model)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem projection {n : ℕ} {p : Fin n → Space} {x : Space}
    (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u w : Space) :
    ⟪w,H p q x u u⟫ = BranchMoment.moment p q x u w := by
  have init : ∀ i, x + (0:ℝ) • u ≠ p i := by simpa
  have h := RayExposeChord.second init q w u
  have eq : (fun s : ℝ => ⟪w,J p q (x + s • u) u⟫) =ᶠ[𝓝 0]
      (fun s => BranchMoment.first p q (x + s • u) u w) := by
    have path := (RayExposeChord.path x u 0).continuousAt
    have near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, x + s • u ≠ p i :=
      eventually_all.mpr fun i => path.eventually_ne (init i)
    filter_upwards [near] with s hs using (BranchMoment.first_eq hs q u w).symm
  simpa only [zero_smul,add_zero] using h.unique
    ((BranchMoment.second init q w).congr_of_eventuallyEq eq)

theorem quadratic (v : Space) :
    ⟪axis,H sites (charges 0) 0 v v⟫ = 9/16 * (‖v‖^2 - 3*(v 2)^2) := by
  rw [projection off,BranchMoment.moment,Fin.sum_univ_five]
  simp only [radius,BranchMoment.angular,NormedSpace.normalize,← dist_eq_norm,
    third,real_inner_smul_left]
  norm_num [sites,charges,radii,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  ring

theorem mixed (v : Space) : ⟪axis,H sites (charges 0) 0 v axis⟫ = -9/8 * v 2 := by
  have h := quadratic (v+axis)
  rw [map_add (H sites (charges 0) 0),_root_.add_apply,map_add,map_add,
    BranchCuspQuartic.symmetric off (charges 0) v axis,inner_add_right,
    inner_add_right,inner_add_right,quadratic,quadratic,norm_add_sq_real,
    real_inner_comm axis v,third v,unit] at h
  have e : (v+axis) 2 = v 2 + 1 := rfl
  rw [e] at h
  rw [show axis 2 = 1 from rfl] at h
  linarith only [h]

theorem definite (v : Space) (one : ‖v‖ = 1)
    (cut : |⟪axis,H sites (charges 0) 0 v axis⟫| ≤ 1/8) :
    2*(1/8) ≤ ⟪axis,H sites (charges 0) 0 v v⟫ := by
  rw [mixed,abs_le] at cut
  rw [quadratic,one]
  nlinarith only [mul_nonneg (sub_nonneg.mpr cut.2) (sub_nonneg.mpr cut.1)]

def model : Model where
  A := J sites (charges 0) 0
  K := H sites (charges 0) 0
  e := axis
  b := 1/8
  α := (1/8) / (4*(‖H sites (charges 0) 0‖ + 1))
  symmetric := symmetric_fderiv_field off (charges 0)
  trace := trace_fderiv_field off (charges 0)
  live := by
    apply norm_pos_iff.mpr
    intro eq
    have h := DFunLike.congr_fun eq (axis + sites 0)
    rw [J,RayBiasSites.matrix] at h
    have x := congrArg (fun v : Space => v 0) h
    norm_num [sites,axis] at x
  unit := unit
  kill := by
    rw [J,RayBiasSites.matrix]
    ext i
    fin_cases i <;> norm_num [axis,Matrix.cons_val_two]
  pos := by norm_num
  aperture := by positivity
  small := by
    have pos : 0 < 4*(‖H sites (charges 0) 0‖ + 1) := by positivity
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith
  form := definite

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive
