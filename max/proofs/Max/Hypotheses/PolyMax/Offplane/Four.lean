import Max.Hypotheses.PolyMax.Balance.PowerKernel.Cut
import Max.Hypotheses.PolyMax.Offplane.Dependence
import Max.Hypotheses.PolyMax.Offplane.Field
import Max.Hypotheses.PolyMax.Offplane.Position

/-! # Four coplanar charges

Two affine dependencies of four sites that are not on one line are
proportional. The weights of two equilibria off the plane are therefore
proportional, and so are their squared distances to the sites. Unless
the sites are on one circle, two such points on one side of the plane
coincide.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {v : Space} {b : ℝ}

private theorem four_side (nz : ∀ j, q j ≠ 0) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (sphere : ¬Cospherical (Set.range p)) (s : ℝ) :
    (side p q v b s).encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun x x' hx hx' => ?_
  have wx := (equilibrium_iff level (side_off hx)).mp hx.1
  have wx' := (equilibrium_iff level (side_off hx')).mp hx'.1
  obtain ⟨m,prop⟩ := proportional line wx.1 wx.2 wx'.1 wx'.2
  have pos (z : Space) (hz : z ∈ side p q v b s) (j) : 0 < dist z (p j) ^ 2 :=
    pow_pos (dist_pos.mpr ((mem_iff.mp hz.1).1 j)) 2
  have wne : weight p q x' m ≠ 0 := by
    rw [weight_eq]
    exact div_ne_zero (nz m) (Real.rpow_pos_of_pos (pos x' hx' m) _).ne'
  have ratio : 0 < weight p q x m / weight p q x' m := by
    have a := Real.rpow_pos_of_pos (pos x hx m) (3/2)
    have a' := Real.rpow_pos_of_pos (pos x' hx' m) (3/2)
    have qm := nz m
    have ne := a.ne'
    have ne' := a'.ne'
    have eq : weight p q x m / weight p q x' m =
        (dist x' (p m) ^ 2) ^ (3/2 : ℝ) / (dist x (p m) ^ 2) ^ (3/2 : ℝ) := by
      rw [weight_eq,weight_eq]
      field_simp
    rw [eq]
    exact div_pos a' a
  refine eq_of_ratio hv level line sphere (same_side hx hx')
    (κ := (weight p q x m / weight p q x' m) ^ (-(1/(3/2 : ℝ)))) fun j => ?_
  refine PowerKernel.scale (by norm_num) (nz j) (pos x hx j) (pos x' hx' j) ratio ?_
  rw [← weight_eq,← weight_eq,div_mul_eq_mul_div,eq_div_iff wne]
  linarith [prop j]

/-- Four nonzero charges at coplanar sites that are not on one line or one
circle have at most two equilibria off the plane of the sites. -/
theorem four_bound (nz : ∀ j, q j ≠ 0) (plane : Coplanar ℝ (Set.range p))
    (line : ¬Collinear ℝ (Set.range p)) (circle : ¬Concyclic (Set.range p)) :
    (outside p q).encard ≤ 2 := by
  obtain ⟨v,hv,b,level⟩ := Planar.normal plane
  have sites : ∀ j, ⟪v, p j⟫ = b := fun j => level _ (Set.mem_range_self j)
  have h := outside_le hv sites (four_side nz hv sites line fun h => circle ⟨h,plane⟩)
  rwa [mul_one] at h

end
end Max.Hypotheses.PolyMax.Offplane
