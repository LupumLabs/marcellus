import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Axis
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Direction

/-! # Common Gram coordinates for all Ptolemy edges -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {x y a b : Space}

def pole := EuclideanSpace.basisFun (Fin 3) ℝ 0

@[simp] theorem norm_pole : ‖pole‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _

/-- Invert at the center and interchange the roles of the site pair
and position pair. At coincidence all directions can use one pole. -/
def ray (x y a : Space) := if x = y then pole else Angular.direction a y x

@[simp] theorem ray_self (x a : Space) : ray x x a = pole := by simp [ray]

theorem ray_unit (xa : x ≠ a) (ya : y ≠ a) : ‖ray x y a‖ = 1 := by
  by_cases eq : x = y
  · simp [eq]
  rw [ray,if_neg eq]
  exact Angular.unit (Ne.symm eq) (Ne.symm ya) (Ne.symm xa)

theorem ray_inner (xa : x ≠ a) (xb : x ≠ b) :
    ⟪ray x y a,ray x y b⟫ = Angular.cosine x y a b := by
  by_cases eq : x = y
  · subst y
    rw [ray_self,ray_self,real_inner_self_eq_norm_sq,norm_pole,one_pow,
      Angular.cosine_self xa xb]
  rw [ray,ray,if_neg eq,if_neg eq,Angular.direction_inner (Ne.symm eq),
    Angular.cosine_eq,Angular.cosine_eq,dist_comm a y,dist_comm a x,
    dist_comm b y,dist_comm b x,dist_comm y x]
  ring

def directions (p : Fin n → Space) (x y : Space) (u : Sheet.Signs n) (i : Fin n) :=
  Sheet.polarity (u i) • ray x y (p i)

theorem directions_unit (off : ∀ i, x ≠ p i) (away : ∀ i, y ≠ p i)
    (u : Sheet.Signs n) (i : Fin n) : ‖directions p x y u i‖ = 1 := by
  rw [directions,norm_smul,ray_unit (off _) (away _)]
  cases u i <;> simp [Sheet.polarity]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
