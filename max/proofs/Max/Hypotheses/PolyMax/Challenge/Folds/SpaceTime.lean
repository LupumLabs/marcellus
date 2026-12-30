import Max.Hypotheses.PolyMax.Challenge.Folds.Rank

/-! # The space-time derivative on a critical branch -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path ContinuousLinearMap

variable {n : ℕ} {x v : Space} {t : ℝ} {path : ℝ → P n}

def force (path : ℝ → P n) (u : ℝ × Space) : Space :=
  field (path u.1).1 (path u.1).2 u.2

theorem smooth_force (sm : ContDiff ℝ 1 path) (away : ∀ i, x ≠ (path t).1 i) :
    ContDiffAt ℝ 1 (force path) (t,x) :=
  smooth_field (f := fun z : ℝ × Space => path z.1)
    (sm.contDiffAt.comp _ contDiffAt_fst) contDiffAt_snd away

theorem force_fixed (sm : ContDiff ℝ 1 path) (away : ∀ i, x ≠ (path t).1 i) (w : Space) :
    fderiv ℝ (force path) (t,x) (0,w) = jacobian (path t).1 (path t).2 x w := by
  have h := ((smooth_force sm away).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  exact DFunLike.congr_fun (h.unique
    (hasStrictFDerivAt_field (q := (path t).2) away).hasFDerivAt) w

def forcePart : State →L[ℝ] Space :=
  (fst ℝ Space Space).comp (snd ℝ ℝ (Space × Space))

def basePart : State →L[ℝ] ℝ × Space := (fst ℝ ℝ (Space × Space)).prod forcePart

theorem system_force (sm : ContDiff ℝ 1 path) (away : ∀ i, x ≠ (path t).1 i)
    (v : Space) (w : State) :
    forcePart (fderiv ℝ (system path) (t,x,v) w) =
      fderiv ℝ (force path) (t,x) (basePart w) := by
  have hd := ((smooth_system sm (s := (t,x,v)) away).differentiableAt one_ne_zero).hasFDerivAt
  have hf := ((smooth_force sm away).differentiableAt one_ne_zero).hasFDerivAt
  have left := forcePart.hasFDerivAt.comp (t,x,v) hd
  have right : HasFDerivAt (force path ∘ basePart)
      ((fderiv ℝ (force path) (t,x)).comp basePart) (t,x,v) :=
    HasFDerivAt.comp (t,x,v) (g := force path) (f := basePart) hf basePart.hasFDerivAt
  exact DFunLike.congr_fun (left.unique right) w

theorem Fold.onto_force (fold : Fold path t x v) (sm : ContDiff ℝ 1 path)
    (away : ∀ i, x ≠ (path t).1 i) :
    Function.Surjective (fderiv ℝ (force path) (t,x)) := by
  intro u
  obtain ⟨w,hw⟩ := fold.2 (0,u,0)
  exact ⟨basePart w,(system_force sm away v w).symm.trans (congrArg forcePart hw)⟩

theorem Fold.normal (fold : Fold path t x v) (sm : ContDiff ℝ 1 path)
    (crit : Critical (path t) x v) (φ : State →L[ℝ] ℝ)
    (hφ : ∀ u : Space × Space, φ (fderiv ℝ (system path) (t,x,v) (0,u)) = 0) :
    ∃ c : ℝ, ∀ w : State, φ w = c * ⟪forcePart w,v⟫ := by
  let ψ := (innerSL ℝ v).comp forcePart
  have ne : ∃ w, ψ w ≠ 0 := ⟨(0,v,0), fun e => crit.ne (inner_self_eq_zero.mp e)⟩
  have hψ (u : Space × Space) : ψ (fderiv ℝ (system path) (t,x,v) (0,u)) = 0 := by
    change ⟪v,forcePart _⟫ = 0
    rw [system_force sm crit.root.1,show basePart (0,u) = (0,u.1) from rfl,
      force_fixed sm crit.root.1,← jacobian_symm _ _ crit.root.1,crit.ker,inner_zero_left]
  obtain ⟨c,hc⟩ := proportional fold.2 ne hφ hψ
  exact ⟨c,fun w => (hc w).trans (congrArg (c * ·) (real_inner_comm (forcePart w) v))⟩

end
end Max.Hypotheses.PolyMax.Challenge.Folds
