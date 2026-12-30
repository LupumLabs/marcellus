import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Ptolemy
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Graph

/-! # A Ptolemy numerator in the graph coordinates -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift Distance Moments Sheet

variable {n : ℕ}

private def atSite (a : Space) : Ambient →L[ℂ] ℂ :=
  (gap (coords a)).toContinuousLinearMap

private theorem atSite_apply (x a : Space) :
    atSite a (lift (coords x)) = (dist x a : ℂ)^2 := by
  change gap (coords a) (lift (coords x)) = _
  rw [gap_symm,gap_site,dist_eq_norm]
  exact quad_physical (fun _ : Fin 1 => a) x 0

/-- The constants involve only the two sites and the chosen center. -/
def form (y a b : Space) : Ambient →L[ℂ] ℂ :=
  (2 * (dist y a : ℂ) * (dist y b : ℂ))⁻¹ •
    ((dist y b : ℂ)^2 • atSite a + (dist y a : ℂ)^2 • atSite b -
      (dist a b : ℂ)^2 • atSite y)

theorem form_ratio (x y a b : Space) :
    form y a b (lift (coords x)) / ((dist x a : ℂ) * (dist x b : ℂ)) =
      (cosine x y a b : ℂ) := by
  simp only [form,smul_apply,sub_apply,
    add_apply,smul_eq_mul,atSite_apply,cosine_eq]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

def forms (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (y : Space) (i : Fin n) :=
  form y (p (e i)) (p (e (finRotate n i)))

def angle (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x y : Space) (i : Fin n) :=
  cosine x y (p (e i)) (p (e (finRotate n i)))

theorem at_physical (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x y : Space) (i : Fin n) :
    graphEdge e (forms p e y) (physical p x) i = (angle p e x y i : ℂ) := by
  have spatial : physical p x ∘ Sum.inl = coords x := rfl
  simp only [graphEdge,Moments.pair,forms,radii,spatial,physical_right,inv_inv]
  simpa only [angle,dist_eq_norm] using form_ratio x y (p (e i)) (p (e (finRotate n i)))

theorem at_signed (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x y : Space)
    (s : Signs n) (i : Fin n) :
    graphEdge e (forms p e y) (signed p s x) i =
      ((polarity (s (e i)) * polarity (s (e (finRotate n i))) * angle p e x y i : ℝ) : ℂ) := by
  push_cast
  rw [← at_physical]
  have spatial : signed p s x ∘ Sum.inl = physical p x ∘ Sum.inl := rfl
  have rs : radii (signed p s x) = Path.flip s (radii (physical p x)) := radii_sign _ _
  simp only [graphEdge,Moments.pair,spatial,rs,Path.flip,polarity]
  cases s (e i) <;> cases s (e (finRotate n i)) <;>
    simp [div_neg_eq_neg_div,-finRotate_apply]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
