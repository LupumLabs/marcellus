import Max.Hypotheses.PolyMax.Offplane.Three.Crest
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cover
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Minimum

/-! # The triangle of three like charges: rigidity from the frontier

Three sites s of space, not on one line. With λᵢ the weights and rᵢ the
distances of the point of a parameter from the sites, the inequality on
the frontier (`Triangle.Edge`) says: for x on the frontier of the region
and y in the region,

  Σ λᵢ(x) rᵢ(x)² ≤ Σ λᵢ(x) rᵢ(x)³ / rᵢ(y).

Dividing by the power of x, which is positive on the closure of the
region, this is 1 ≤ U_{charge x}(point y).

The inequality on the frontier makes the sites rigid on their plane
(`Triangle.rigid`): `Frontier.rigid` with the cover, the compactness
and the continuity of `Triangle.cover`, `Triangle.region_compact` and
`Triangle.continuous`, and with `Triangle.minimum` for the absence of
other local minima. Rigidity passes to relabelled sites
(`Dual.rigid_comp`).

So three charges at sites not on one line, one positive at site k and
two negative, have at most one equilibrium with weights of nonpositive
sum at which the second derivative of the potential is negative on the
plane, if the inequality on the frontier holds for the images of the
sites under inversion in the unit sphere about site k
(`Triangle.crest`). The inversion keeps the plane and keeps the sites
off a line.

The library proves the inequality on the frontier for no triangle.
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics

set_option autoImplicit false

/-- Rigidity does not depend on the labels of the sites. -/
theorem rigid_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {s : ι → Space}
    {S : Submodule ℝ Space} (rigid : Rigid s S) : Rigid (s ∘ e) S := by
  intro t t' z y pt pt' ez ey hz hy ne
  have ht : (t ∘ e.symm) ∘ e = t := funext fun i => by simp
  have ht' : (t' ∘ e.symm) ∘ e = t' := funext fun i => by simp
  rw [← ht] at ez hz ⊢
  rw [← ht'] at ey hy
  rw [potential_comp] at hz hy ⊢
  exact rigid (t ∘ e.symm) (t' ∘ e.symm) z y (fun i => pt _) (fun i => pt' _)
    ((equilibrium_comp e s _ z).mp ez) ((equilibrium_comp e s _ y).mp ey) hz hy ne

end Max.Hypotheses.PolyMax.Lone.Dual

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ}

/-- The inequality on the frontier: for x on the frontier of the region and y in the region,
the power of x is at most the sum of the weights of x times the cubed distances of the point
of x from the sites, divided by the distances of the point of y. -/
def Edge (s : Fin 3 → Space) : Prop :=
  ∀ x ∈ frontier (region s), ∀ y ∈ region s,
    power s x ≤ ∑ i, weights x i * dist (point s x) (s i) ^ 3 / dist (point s y) (s i)

/-- For sites not on one line, the direction of nonzero parameters is not zero. -/
private theorem dir_zero (line : ¬Collinear ℝ (Set.range s)) {α : ℝ × ℝ} (h : dir s α = 0) :
    α = 0 := by
  have e : point s α = s 0 + dir s α := by
    simp only [point,dir,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_smul,smul_sub,one_smul]
    abel
  have z : point s 0 = s 0 := by
    simp [point,weights,Fin.sum_univ_three]
  exact point_injective line (by rw [e,h,add_zero,z])

/-- The directions are orthogonal to the normal of each plane through the sites. -/
private theorem dir_perp (level : ∀ i, ⟪v, s i⟫ = b) (α : ℝ × ℝ) : ⟪v, dir s α⟫ = 0 := by
  simp only [dir,inner_add_right,real_inner_smul_right,inner_sub_right,level]
  ring

/-- Three sites not on one line, in the plane where the inner product with the unit vector v
is b, for which the inequality on the frontier holds, are rigid on the vectors orthogonal to
v. -/
theorem rigid (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (edge : Edge s) : Dual.Rigid s (ℝ ∙ v)ᗮ := by
  refine Frontier.rigid (e := point s) (c := charge s) (region_open line) (region_compact line)
    (fun t z pos eq hess => cover hv level line pos eq hess)
    (fun x hx => unit (power_pos_of_pos line hx.1).ne') (fun y _ => continuous line y)
    (fun y hy x hx loc => ?_) fun y hy x hx => ?_
  · refine point_injective line (minimum hx.1 hy.1 (away line hx.1) (away line hy.1)
      (fun α hα => ?_) loc)
    by_contra α0
    exact (hessian_pos hv level line hx (dir s α) (dir_perp level α)
      fun h => α0 (dir_zero line h)).ne' (hα α)
  · have hP := power_pos line (frontier_subset_closure hx)
    rw [potential_charge,le_div_iff₀ hP,one_mul]
    exact edge x hx y hy

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k : Fin 3}

/-- Inversion about a site keeps the sites off a line. -/
theorem line_inversion (line : ¬Collinear ℝ (Set.range p)) :
    ¬Collinear ℝ (Set.range (inversion (p k) 1 ∘ p)) := by
  intro h
  have mem : p k ∈ Set.range (inversion (p k) 1 ∘ p) := ⟨k,inversion_self _ _⟩
  obtain ⟨w,hw⟩ := (collinear_iff_of_mem mem).mp h
  refine line ((collinear_iff_of_mem (Set.mem_range_self k)).mpr ⟨w,?_⟩)
  rintro _ ⟨j,rfl⟩
  obtain ⟨r,hr⟩ := hw _ ⟨j,rfl⟩
  refine ⟨(1 / dist (inversion (p k) 1 (p j)) (p k)) ^ 2 * r,?_⟩
  rw [Function.comp_apply] at hr
  have d : inversion (p k) 1 (p j) -ᵥ p k = r • w := by rw [hr,vadd_vsub]
  calc p j = inversion (p k) 1 (inversion (p k) 1 (p j)) :=
        (inversion_inversion (p k) (one_ne_zero (α := ℝ)) (p j)).symm
    _ = (1 / dist (inversion (p k) 1 (p j)) (p k)) ^ 2 •
          (inversion (p k) 1 (p j) -ᵥ p k) +ᵥ p k := rfl
    _ = _ := by rw [d,smul_smul]

/-- Inversion about a site keeps each plane through the sites. -/
private theorem level_inversion (level : ∀ j, ⟪v, p j⟫ = b) (j : Fin 3) :
    ⟪v, (inversion (p k) 1 ∘ p) j⟫ = b := by
  rw [Function.comp_apply,inversion,vsub_eq_sub,vadd_eq_add,inner_add_right,
    real_inner_smul_right,inner_sub_right,level,level,sub_self,mul_zero,zero_add]

/-- Three sites not on one line, in the plane where the inner product with the unit vector v
is b, carry a positive charge at site k and negative charges at the other two. If the
inequality on the frontier holds for the images of the three sites under inversion in the unit
sphere about site k, then at most one equilibrium has weights of nonpositive sum and second
derivative of the potential negative on the nonzero vectors orthogonal to v. -/
theorem crest (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (edge : Edge (inversion (p k) 1 ∘ p)) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton := by
  have sites : correctedSites (p ∘ (finSuccEquiv' k).symm) =
      (inversion (p k) 1 ∘ p) ∘ (finSuccEquiv' k).symm := by
    funext i
    simp [correctedSites]
  refine three_crest hv level line hk neg ?_
  rw [sites]
  exact Dual.rigid_comp _ (rigid hv (level_inversion level) (line_inversion line) edge)

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
