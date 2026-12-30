import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Commuting the input variation with any number of height derivatives

All derivatives are taken on the product of input and real height.
Analyticity is only required at the reference point. A common
neighborhood then supplies the mixed derivatives used below.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMixed

open Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}
  {x : E × ℝ} {a : E} {t : ℝ}

def directional (v : E × ℝ) (f : E × ℝ → ℝ) (x : E × ℝ) := fderiv ℝ f x v

def vertical (f : E × ℝ → ℝ) : ℕ → E × ℝ → ℝ
  | 0 => f
  | k+1 => directional (0,1) (vertical f k)

theorem smooth (h : ContDiffAt ℝ ω f x) (v : E × ℝ) :
    ContDiffAt ℝ ω (directional v f) x :=
  (h.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const

theorem mixed (h : ContDiffAt ℝ ω f x) (v w : E × ℝ) :
    directional v (directional w f) x = directional w (directional v f) x := by
  have hd := (h.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.isSymmSndFDerivAt_of_omega v w

theorem regular (h : ContDiffAt ℝ ω f x) (k : ℕ) :
    ContDiffAt ℝ ω (vertical f k) x := by
  induction k with
  | zero => exact h
  | succ k ih => exact smooth ih _

theorem commute (h : ContDiffAt ℝ ω f x) (v : E × ℝ) (k : ℕ) :
    directional v (vertical f k) x = vertical (directional v f) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have eq : directional v (vertical f k) =ᶠ[𝓝 x] vertical (directional v f) k :=
      (h.eventually (by simp)).mono fun _ hy => ih hy
    rw [vertical,vertical,mixed (regular h k)]
    exact DFunLike.congr_fun eq.fderiv_eq (0,1)

theorem line (h : ContDiffAt ℝ ω f (a,t)) :
    HasDerivAt (fun r => f (a,r)) (directional (0,1) f (a,t)) t := by
  have d : HasDerivAt (fun r : ℝ => (a,r)) (0,1) t :=
    (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d

theorem value (h : ContDiffAt ℝ ω f (a,t)) (k : ℕ) :
    vertical f k (a,t) = iteratedDeriv k (fun r => f (a,r)) t := by
  induction k generalizing t with
  | zero => simp [vertical]
  | succ k ih =>
    have c : Tendsto (fun r => (a,r)) (𝓝 t) (𝓝 (a,t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have eq : (fun r => vertical f k (a,r)) =ᶠ[𝓝 t] iteratedDeriv k (fun r => f (a,r)) :=
      (c.eventually (h.eventually (by simp))).mono fun _ hr => ih hr
    rw [vertical,iteratedDeriv_succ,← eq.deriv_eq]
    exact (line (regular h k)).deriv.symm

theorem identity (h : ContDiffAt ℝ ω f (a,t)) (d : E) (k : ℕ) :
    fderiv ℝ (vertical f k) (a,t) (d,0) =
      iteratedDeriv k (fun r => fderiv ℝ f (a,r) (d,0)) t :=
  (commute h (d,0) k).trans (value (smooth h (d,0)) k)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMixed
