import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldNull
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAngle

/-! # The spatial derivative plus one radial correction

At a singular equilibrium the three adjusted force derivatives form
D² times the spatial derivative of the field plus a multiple of the
unit site direction. That multiple is the derivative of the demanded
increment, evaluated on the same physical displacement.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldResponse

open Electrostatics Challenge Folds Prepared Polar EventModel EventPhysical FoldSection

set_option autoImplicit false
noncomputable section

open FoldScale FoldControl Resolution.SplitScale Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x v : Space}

def direction (p : Fin n → Space) (i : Fin n) (x : Space) :=
  r2 x (p i) • ray p i x

theorem unit (off : x ≠ p i) : ‖direction p i x‖ = 1 := by
  have d := dist_pos.mpr off
  rw [direction,ray,smul_smul,norm_smul,Real.norm_eq_abs,r2,abs_of_pos (by positivity),
    ← dist_eq_norm]
  field_simp

def update (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (y : Space) :=
  force (line p q i) (increment p q i y,y)

theorem derivative (crit : Critical (height p q i x) x v) :
    DifferentiableAt ℝ (update p q i) x ∧ ∀ w,
      fderiv ℝ (update p q i) x w = jacobian p (adjusted p q i x) x w +
        fderiv ℝ (increment p q i) x w • ray p i x := by
  have sm : ContDiff ℝ 1 (line p q i) := contDiff_const.add (Generic.smooth i)
  have off : ∀ j, x ≠ p j := by simpa only [FoldSection.shifted] using crit.root.1
  have di := (PolarRegular.stationary crit).1
  have outer : HasFDerivAt (force (line p q i))
      (fderiv ℝ (force (line p q i)) (increment p q i x,x)) (increment p q i x,x) :=
    ((smooth_force sm crit.root.1).differentiableAt one_ne_zero).hasFDerivAt
  have h := outer.comp (f := fun y => (increment p q i y,id y)) x
    (di.hasFDerivAt.prodMk (hasFDerivAt_id x))
  refine ⟨h.differentiableAt,?_⟩
  intro w
  let r := fderiv ℝ (increment p q i) x w
  change fderiv ℝ (force (line p q i) ∘ (fun y => (increment p q i y,id y))) x w = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  change fderiv ℝ (force (line p q i)) (increment p q i x,x) (r,w) = _
  rw [show (r,w) = ((0:ℝ),w) + r • ((1:ℝ),(0:Space)) by simp,map_add,map_smul,
    PolarRegular.axial off,force_fixed sm crit.root.1]
  simp only [adjusted,line,Generic.sites,r]

variable [NeZero n]

theorem row (crit : Critical (height p q i x) x v) (a : Axis) (u : Space) :
    fderiv ℝ (value p q i x a) 0 u =
      r2 x (p i) * fderiv ℝ (update p q i) x (gap p x • u) a := by
  have off : ∀ j, x ≠ p j := by simpa only [FoldSection.shifted] using crit.root.1
  have eq : (fun y => EventModel.residual p q i y (exactInput p y) a) =ᶠ[𝓝 x]
      fun y => r2 y (p i) * (update p q i y) a := by
    have h : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
      eventually_all.mpr fun j => continuousAt_id.eventually_ne (off j)
    filter_upwards [h] with y hy
    rw [EventPhysical.force hy]
    simp only [update,Folds.force,adjusted,line,Generic.sites]
  have d := (differentiableAt_id.dist ℝ (differentiableAt_const _) (off i)).pow 2
  have slot := (EuclideanSpace.proj a : Space →L[ℝ] ℝ).hasFDerivAt.comp x
    (derivative crit).1.hasFDerivAt
  have h := (d.hasFDerivAt.fun_mul slot).congr_of_eventuallyEq eq
  have at0 {f : Space → ℝ} {L : Space →L[ℝ] ℝ} (k : HasFDerivAt f L x) :
      HasFDerivAt f L (point p x 0) := by
    rwa [FoldNull.base]
  have route := (at0 h).comp 0 (FoldNull.diff p x)
  have z : update p q i x = 0 := crit.root.2
  unfold value
  unfold Function.comp at route
  rw [route.fderiv,ContinuousLinearMap.comp_apply,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,z]
  simp [r2]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldResponse
