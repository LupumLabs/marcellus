import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! # The five-dimensional space of sphere and plane equations

The coefficients (a,v,b) represent a ‖x‖² − 2 ⟪v,x⟫ + b. The point
lift gives squared distance. Three distinct point lifts are linearly
independent, even for three collinear points.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open EuclideanGeometry Module Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Form := ℝ × Space × ℝ

def value (x : Space) : Form →ₗ[ℝ] ℝ where
  toFun h := h.1 * ‖x‖^2 - 2 * ⟪h.2.1,x⟫ + h.2.2
  map_add' h k := by simp only [Prod.fst_add,Prod.snd_add,inner_add_left]; ring
  map_smul' t h := by
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
    ring

def site (p : Space) : Form := (1,p,‖p‖^2)

@[simp] theorem value_site (x p : Space) : value x (site p) = dist x p ^ 2 := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real]
  change 1 * ‖x‖^2 - 2 * ⟪p,x⟫ + ‖p‖^2 = _
  ring

theorem independent {x y z : Space} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    LinearIndependent ℝ ![site x,site y,site z] := by
  rw [Fintype.linearIndependent_iff]
  intro t h
  have test (u : Space) :
      t 0 * dist u x ^ 2 + t 1 * dist u y ^ 2 + t 2 * dist u z ^ 2 = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using congrArg (value u) h
  have a := test x
  have b := test y
  have c := test z
  simp [dist_comm y x,dist_comm z x,dist_comm z y] at a b c
  have zero : t 0 = 0 := by
    apply (mul_eq_zero.mp (show (2 * dist x y ^ 2 * dist x z ^ 2) * t 0 = 0 by
      linear_combination dist x z ^ 2 * b + dist x y ^ 2 * c - dist y z ^ 2 * a)).resolve_left
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr xy)))
      (pow_ne_zero _ (dist_ne_zero.mpr xz))
  rw [zero,zero_mul,zero_add] at b c
  have one := (mul_eq_zero.mp c).resolve_right (pow_ne_zero _ (dist_ne_zero.mpr yz))
  have two := (mul_eq_zero.mp b).resolve_right (pow_ne_zero _ (dist_ne_zero.mpr yz))
  intro i
  fin_cases i
  · exact zero
  · exact one
  · exact two

/-- Rank of the real subspace determined by any three different sites. -/
theorem rank_three {x y z : Space} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    finrank ℝ (Submodule.span ℝ ({site x,site y,site z} : Set Form)) = 3 := by
  have eq : range ![site x,site y,site z] = {site x,site y,site z} := by
    ext w
    simp; tauto
  rw [← eq]
  simpa only [Fintype.card_fin] using finrank_span_eq_card (independent xy xz yz)

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier
