import Max.Hypotheses.PolyMax.Challenge.Folds.Double
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Symmetric trace-free spatial derivatives of multipoles -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev EndSpace := Space →L[ℝ] Space

/-- The two derivative identities needed to extract a pair of rows. -/
structure Balanced (L : EndSpace) : Prop where
  symm : ∀ u w, ⟪L u,w⟫ = ⟪u,L w⟫
  trace : LinearMap.trace ℝ Space L.toLinearMap = 0

variable {L M : EndSpace}

theorem Balanced.add (h : Balanced L) (g : Balanced M) : Balanced (L+M) := by
  constructor
  · intro u w
    simp only [add_apply,inner_add_left,inner_add_right,h.symm,g.symm]
  change LinearMap.trace ℝ Space (L.toLinearMap + M.toLinearMap) = 0
  rw [map_add,h.trace,g.trace,add_zero]

theorem Balanced.neg (h : Balanced L) : Balanced (-L) := by
  constructor
  · intro u w
    simp only [neg_apply,inner_neg_left,inner_neg_right,h.symm]
  change LinearMap.trace ℝ Space (-L.toLinearMap) = 0
  rw [map_neg,h.trace,neg_zero]

/-- Analytic gradients of harmonic functions on punctured space. -/
structure Source (f : Space → Space) : Prop where
  analytic : ∀ {X}, X ≠ 0 → AnalyticAt ℝ f X
  balanced : ∀ {X}, X ≠ 0 → Balanced (fderiv ℝ f X)

private theorem lin_deriv (J : Space → EndSpace) {X : Space} (d : DifferentiableAt ℝ J X)
    (near : ∀ᶠ Y in 𝓝 X, Balanced (J Y)) (v : Space) : Balanced (fderiv ℝ J X v) := by
  have kills (A : EndSpace →L[ℝ] ℝ) (h : ∀ L, Balanced L → A L = 0) :
      A (fderiv ℝ J X v) = 0 := by
    have near0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 X] A ∘ J :=
      near.mono fun _ hy => (h _ hy).symm
    exact DFunLike.congr_fun (((A.hasFDerivAt.comp X d.hasFDerivAt).congr_of_eventuallyEq
      near0).unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) X)) v
  constructor
  · intro u w
    let A := fun u w : Space => (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ Space w)
    have eq := kills (A u w - A w u) (fun T h =>
      sub_eq_zero.mpr ((h.symm u w).symm.trans (real_inner_comm w (T u))))
    exact (real_inner_comm w _).trans (sub_eq_zero.mp eq).symm
  exact kills ((LinearMap.trace ℝ Space).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
    (fun _ h => h.trace)

def column (f : Space → Space) (v X : Space) := fderiv ℝ f X v

theorem Source.at_column {f : Space → Space} (h : Source f) (v : Space) :
    Source (column f v) := by
  have an {X : Space} (hx : X ≠ 0) := (h.analytic hx).fderiv
  let A := ContinuousLinearMap.apply ℝ Space v
  constructor
  · exact fun hx => (A.analyticAt _).comp (an hx)
  intro X hx
  have eq : fderiv ℝ (column f v) X = fderiv ℝ (fderiv ℝ f) X v := by
    have d := A.hasFDerivAt.comp X (an hx).differentiableAt.hasFDerivAt
    change fderiv ℝ (A ∘ fderiv ℝ f) X = _
    rw [d.fderiv]
    exact ContinuousLinearMap.ext fun u =>
      (h.analytic hx).contDiffAt.isSymmSndFDerivAt_of_omega.eq u v
  rw [eq]
  exact lin_deriv _ (an hx).differentiableAt ((eventually_ne_nhds hx).mono
    fun _ hy => h.balanced hy) v

def tidal (v X : Space) := action X v

def quad (v b : Space) := column (tidal v) b

theorem tidal_source (v : Space) : Source (tidal v) := by
  let p : Fin 1 → Space := fun _ => 0
  let q : Fin 1 → ℝ := fun _ => 1
  have base : Source (field p q) :=
    ⟨fun h => analyticAt_field (fun _ => h) q,fun h =>
      ⟨symmetric_fderiv_field (fun _ => h) q,trace_fderiv_field (fun _ => h) q⟩⟩
  have eq {X : Space} (hx : X ≠ 0) :
      tidal v =ᶠ[𝓝 X] column (field p q) v := by
    filter_upwards [eventually_ne_nhds hx] with Y hy
    rw [column,fderiv_field (p := p) (fun _ => hy),jacobian_apply]
    simp only [p,q,Finset.univ_unique,Finset.sum_singleton,sub_zero,dist_zero_right,
      tidal,action,dipole,one_div]
    congr 2
    ring
  constructor
  · exact fun h => ((base.at_column v).analytic h).congr (eq h).symm
  intro X h
  rw [(eq h).fderiv_eq]
  exact (base.at_column v).balanced h

theorem quad_source (v b : Space) : Source (quad v b) := (tidal_source v).at_column b

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
