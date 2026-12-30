import Max.Hypotheses.PolyMax.Scratch.SignSpread.Polar

/-! # Every generic fold has a radial kernel component

The derivative in the free strength is exactly the one-site ray.
Surjectivity of the force derivative at a simple fold and symmetry of
the Jacobian force a nonzero projection of the kernel onto this ray.
The radius therefore changes at first order along the critical
direction, although the demanded increment is stationary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarRegular

open Electrostatics Challenge Folds Prepared Polar

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Filter Topology

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u : ℝ}

theorem axial (off : ∀ j, x ≠ p j) (u : ℝ) :
    fderiv ℝ (force (line p q i)) (u,x) (1,0) = ray p i x := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have away : ∀ j, x ≠ (line p q i u).1 j := by simpa only [line,Generic.sites] using off
  have diff := (smooth_force sm away).differentiableAt one_ne_zero
  have curve : HasDerivAt (fun t : ℝ => (t,x)) (1,0) u :=
    (hasDerivAt_id' u).prodMk (hasDerivAt_const u x)
  have rhs : HasDerivAt (fun t : ℝ => force (line p q i) (t,x)) (ray p i x) u := by
    simp only [force,Polar.add]
    simpa using ((hasDerivAt_id' u).smul_const (ray p i x)).const_add (field p q x)
  have got := diff.hasFDerivAt.comp_hasDerivAt u curve
  exact got.unique rhs

theorem projection (crit : Critical (line p q i u) x v)
    (d : ℝ) (w : Space) :
    ⟪fderiv ℝ (force (line p q i)) (u,x) (d,w),v⟫ = d * ⟪ray p i x,v⟫ := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using crit.root.1
  have pair : (d,w) = d • ((1:ℝ),(0:Space)) + ((0:ℝ),w) := by simp
  rw [pair,map_add,map_smul,axial off,force_fixed sm crit.root.1,inner_add_left,
    jacobian_symm _ _ crit.root.1,crit.ker,inner_zero_right,add_zero,real_inner_smul_left]

theorem radial (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v) :
    ⟪x - p i,v⟫ ≠ 0 := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  obtain ⟨⟨d,w⟩,eq⟩ := fold.onto_force sm crit.root.1 v
  have e := projection crit d w
  intro bad
  rw [eq,ray,real_inner_smul_left,bad,mul_zero,mul_zero,real_inner_self_eq_norm_sq,
    crit.unit] at e
  exact one_ne_zero e

theorem stationary (crit : Critical (line p q i u) x v) :
    DifferentiableAt ℝ (increment p q i) x ∧ fderiv ℝ (increment p q i) x v = 0 := by
  let a (y : Space) := -dist y (p i)
  let b (y : Space) := y - p i
  let F (y : Space) := field (line p q i u).1 (line p q i u).2 y
  have ident : increment p q i =ᶠ[𝓝 x] fun y => a y * ⟪b y,F y⟫ + u := by
    have off : x ≠ p i := by simpa only [line,Generic.sites] using crit.root.1 i
    filter_upwards [continuousAt_id.eventually_ne off] with y hy
    have nz := dist_ne_zero.mpr (show y ≠ p i from hy)
    simp only [F,a,b,increment,Polar.add,ray,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,← dist_eq_norm]
    field_simp
    ring
  have da : DifferentiableAt ℝ a x := by
    have off : x ≠ p i := by simpa only [line,Generic.sites] using crit.root.1 i
    exact (differentiableAt_id.dist ℝ (differentiableAt_const _) off).neg
  have db : DifferentiableAt ℝ b x := differentiableAt_id.sub (differentiableAt_const _)
  have df : HasFDerivAt F (jacobian (line p q i u).1 (line p q i u).2 x) x :=
    (hasStrictFDerivAt_field crit.root.1).hasFDerivAt
  have der := (da.hasFDerivAt.mul (db.hasFDerivAt.inner ℝ df)).add_const u
  simp only [Pi.mul_apply] at der
  refine ⟨der.differentiableAt.congr_of_eventuallyEq ident,?_⟩
  rw [ident.fderiv_eq,der.fderiv]
  simp [show F x = 0 from crit.root.2,crit.ker]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarRegular
