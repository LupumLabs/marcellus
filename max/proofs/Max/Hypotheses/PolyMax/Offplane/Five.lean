import Max.Hypotheses.PolyMax.Balance.PowerKernel.Cut
import Max.Hypotheses.PolyMax.Offplane.Dependence
import Max.Hypotheses.PolyMax.Offplane.Field
import Max.Hypotheses.PolyMax.Offplane.Position
import Max.Hypotheses.PolyMax.Projective.Moments.Generic

/-! # Five coplanar charges

No nonzero affine dependency of five sites, no three on one line, vanishes
at two of them. When the sites are coplanar, some nonzero affine dependency
also kills their squared norms, and so gives a linear condition on the
squared distances from any point. `PowerKernel.cut` then leaves at most
four equilibria on each side of the plane, unless the sites are on one
circle.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 5 → Space} {q : Fin 5 → ℝ} {v : Space} {b : ℝ}

private theorem five_side (nz : ∀ j, q j ≠ 0) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (three : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬Collinear ℝ {p i, p j, p l})
    (sphere : ¬Cospherical (Set.range p)) (s : ℝ) : (side p q v b s).encard ≤ 4 := by
  obtain ⟨A,ne,mass,mom,norms⟩ := dependent hv level
  have line : ¬Collinear ℝ (Set.range p) := fun h =>
    three 0 1 2 (by decide) (by decide) (by decide) (h.subset (by
      rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _))
  have bound : (side p q v b s).encard ≤ ((3+1 : ℕ) : ℕ∞) := by
    refine Projective.Moments.encard_of_samples fun T sub => ?_
    refine PowerKernel.cut (k := 3) (K := relations p) (c := q) (A := A)
      (y := fun x j => dist x (p j) ^ 2)
      (fun w hw j l jl zj zl => thin three hw.1 hw.2 jl zj zl)
      nz (by norm_num : (0:ℝ) < 3/2) ne T
      (fun x hx j => pow_pos (dist_pos.mpr ((mem_iff.mp (sub x hx).1).1 j)) 2)
      (fun x hx => ?_) (fun x hx => ?_)
      fun x hx x' hx' κ h =>
        eq_of_ratio hv level line sphere (same_side (sub x hx) (sub x' hx')) h
    · have w := (equilibrium_iff level (side_off (sub x hx))).mp (sub x hx).1
      have eq : weight p q x = fun j => q j / (dist x (p j) ^ 2) ^ (3/2 : ℝ) :=
        funext (weight_eq p q x)
      rwa [eq] at w
    · rw [moment ⟨mass,mom⟩ x]
      exact norms
  exact bound.trans (by norm_num)

/-- Five nonzero charges at coplanar sites, no three on one line and not all
on one circle, have at most eight equilibria off the plane of the sites. -/
theorem five_bound (nz : ∀ j, q j ≠ 0) (plane : Coplanar ℝ (Set.range p))
    (three : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬Collinear ℝ {p i, p j, p l})
    (circle : ¬Concyclic (Set.range p)) : (outside p q).encard ≤ 8 := by
  obtain ⟨v,hv,b,level⟩ := Planar.normal plane
  have sites : ∀ j, ⟪v, p j⟫ = b := fun j => level _ (Set.mem_range_self j)
  have h := outside_le hv sites (five_side nz hv sites three fun h => circle ⟨h,plane⟩)
  exact h.trans (by norm_num)

end
end Max.Hypotheses.PolyMax.Offplane
