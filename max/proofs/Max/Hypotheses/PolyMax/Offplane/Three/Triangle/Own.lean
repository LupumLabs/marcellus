import Max.Hypotheses.PolyMax.Lone.Dual.Well
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cover

/-! # The own potential near the point of a parameter

Three sites s of space, not on one line, lie in the plane ⟪v, x⟫ = b
with v a unit vector. For x in the region the point of x is an
equilibrium of the charges of x, their potential there is 1, and the
second derivative of their potential there is positive on the nonzero
vectors orthogonal to v (`Triangle.equilibrium`, `Triangle.unit`,
`Triangle.hessian_pos`). By `Dual.well` the potential is at least 1 at
the points of the plane near the point of x. The point is continuous in
the parameters, and the points of all parameters lie in the plane, so
the potential of the charges of x is at least 1 at the points of the
parameters near x (`Triangle.own`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ} {x : ℝ × ℝ}

/-- For sites not on one line and x in the region, the potential of the charges of x is at
least 1 at the points of the parameters near x. -/
theorem own (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ region s) :
    ∀ᶠ y in 𝓝 x, 1 ≤ Kelvin.potential s (charge s x) (point s y) := by
  have w := Lone.Dual.well (S := (ℝ ∙ v)ᗮ) (equilibrium line hx.1) fun a ha a0 =>
    hessian_pos hv level line hx a (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha) a0
  have lim : Tendsto (fun y => point s y - point s x) (𝓝 x) (𝓝 0) := by
    simpa using ((cont_point (s := s)).tendsto x).sub_const (point s x)
  refine (lim.eventually w).mono fun y hy => ?_
  have mem : point s y - point s x ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,on level,on level,
      sub_self]
  have h := hy mem
  rwa [add_sub_cancel,unit (power_pos_of_pos line hx.1).ne'] at h

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
