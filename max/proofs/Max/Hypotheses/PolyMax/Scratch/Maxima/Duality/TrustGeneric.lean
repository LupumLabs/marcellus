import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMove

/-! # A generic one-parameter problem equivalent to full separation

Every configuration needs at most four affine edges and one real parameter
in a fixed compact interval, provided the interpolation determinant and the
three radius differences are nonzero. The universal statement on this locus
is equivalent to unrestricted source separation because failure is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustGeneric

open Jet Cone Exclusion Inversion WindowBlock WindowChart WindowSolve
open TrustRadial TrustOffset TrustPath TrustSolve

set_option autoImplicit false
noncomputable section

variable {x y z a b : V} {p : Pair}

theorem valid (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) : Valid (coordRay x y z) :=
  ⟨TrustRay.interior (ratio_pos zx zy),Angular.unit (Rectangle.unit xy zx zy)⟩

theorem generic (h : witness p ≠ 0) (f : Valid p.1) (g : Valid p.2) :
    Regular p ∧ Function.Injective (system p) := by
  simp only [witness, ne_eq, mul_eq_zero, not_or, sub_eq_zero] at h
  refine ⟨⟨f,g,h.1.1.1,h.1.1.2,h.1.2⟩,?_⟩
  have u := isUnit_iff_ne_zero.mpr h.2
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit] at u
  intro W U e
  apply u
  simp only [coeff, LinearMap.toMatrix'_mulVec, e]

/-- On the specified locus, feasibility and existence of a dual coincide. -/
theorem fixed (opp : Opposite a b x y) (h : witness (params x y a b) ≠ 0) :
    (∃ L, Certificate x y a b L) ↔ Feasible (params x y a b) := by
  obtain ⟨xy,ax,ay,bx,by'⟩ := distinct opp
  obtain ⟨reg,inj⟩ := generic h (valid xy ax ay) (valid xy bx by')
  exact (TrustProblem.exists_iff opp).trans (feasible_iff reg inj).symm

/-- The open one-parameter problem. A pointwise multiplier is allowed at each
radius. No polynomial degree bound for such multipliers is assumed. -/
def Edges : Prop := ∀ a b x y, a ≠ b → Opposite a b x y →
  witness (params x y a b) ≠ 0 → Feasible (params x y a b)

/-- Singular interpolation and coincident radii do not need separate proof
for the universal conjecture. They are reached through openness of failure. -/
theorem separates_iff : Separates ↔ Edges := by
  refine ⟨fun h a b x y ab opp nz => (fixed opp nz).mp (h a b x y ab opp), ?_⟩
  intro h
  by_contra no
  obtain ⟨a,b,x,y,f,nz⟩ := TrustMove.failure no
  exact f.fail ((fixed f.opp nz).mpr (h a b x y f.ne f.opp nz))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustGeneric
