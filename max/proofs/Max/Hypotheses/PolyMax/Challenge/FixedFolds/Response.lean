import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Block
import Max.Hypotheses.PolyMax.Challenge.Folds.System
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A family of simultaneous critical-site conditions -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Profile := Block → Space → Space

variable {n : ℕ} {p a : Sites n} {q : Fin n → ℝ} {z : Block} {G : Profile}
  {path : ℝ → Sites n} {t : ℝ}

structure Hit (p : Sites n) (q : Fin n → ℝ) (G : Profile) (z : Block) : Prop where
  root : Equilibrium p q z.1
  norm : ‖z.2.1‖^2 = 1
  zero : ∀ i, G z (p i) = 0
  smooth : ∀ i, ContDiffAt ℝ 1 (Function.uncurry G) (z,p i)
  rank : ∀ i, ∃ c, Function.Surjective (rows c ∘ fderiv ℝ (G z) (p i))

def response (path : ℝ → Sites n) (q : Fin n → ℝ) (G : Profile)
    (u : Input n) : Response n :=
  let p := u.1 + path u.2.1
  let z := u.2.2
  (‖z.2.1‖^2-1,field p q z.1,fun i => G z (p i))

theorem Hit.smooth_response (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z) :
    ContDiffAt ℝ 1 (response path q G) (a,t,z) := by
  let u := (a,t,z)
  have pos : ContDiffAt ℝ 1 (fun w : Input n => w.1 + path w.2.1) u :=
    contDiffAt_fst.add (sm.contDiffAt.comp u contDiffAt_snd.fst)
  refine ((contDiffAt_snd.snd.snd.fst.norm_sq ℝ).sub contDiffAt_const).prodMk
    ((smooth_field (f := fun w : Input n => (w.1 + path w.2.1,q))
      (pos.prodMk contDiffAt_const) contDiffAt_snd.snd.fst hit.root.1).prodMk ?_)
  refine contDiffAt_pi.mpr fun i => ?_
  exact (hit.smooth i).comp u (contDiffAt_snd.snd.prodMk
    ((contDiff_apply ℝ Space i).contDiffAt.comp u pos))

theorem fixed_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a w : E) : HasDerivAt (fun r : ℝ => a + r • w) w 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add a

theorem frozen_slope (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z) (h : Sites n) :
    HasDerivAt (fun r : ℝ => response path q G (a+r • h,t,z))
      (fderiv ℝ (response path q G) (a,t,z) (freeze h)) 0 := by
  have d : HasFDerivAt (response path q G) (fderiv ℝ (response path q G) (a,t,z))
      (a+(0 : ℝ) • h,t,z) := by
    simpa using ((hit.smooth_response sm).differentiableAt one_ne_zero).hasFDerivAt
  exact d.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk (fixed_line a h) (hasDerivAt_const 0 (t,z)))

theorem last_slope (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z)
    (h : Sites n) (i : Fin n) :
    (fderiv ℝ (response path q G) (a,t,z) (freeze h)).2.2 i =
      fderiv ℝ (G z) ((a+path t) i) (h i) := by
  let L : Response n →L[ℝ] Space := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ Space (Sites n)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space × Sites n)))
  have dl := L.hasFDerivAt.comp_hasDerivAt 0 (frozen_slope sm hit h)
  have d : DifferentiableAt ℝ (G z) ((a+path t) i) :=
    ((hit.smooth i).differentiableAt one_ne_zero).comp _ (hasFDerivAt_prodMk_right z _).differentiableAt
  have d' : HasFDerivAt (G z) (fderiv ℝ (G z) ((a+path t) i)) ((a+path t) i+(0 : ℝ) • h i) := by
    simpa using d.hasFDerivAt
  refine dl.unique ((d'.comp_hasDerivAt _ (fixed_line ((a+path t) i) (h i))).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun r => ?_
  change G z ((a+r • h+path t) i) = G z ((a+path t) i+r • h i)
  rw [add_right_comm]
  rfl

theorem first_motion (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z) :
    ∃ u, (fderiv ℝ (response path q G) (a,t,z) u).1 ≠ 0 := by
  let u : Input n := (0,0,0,z.2.1,0)
  let w := (a,t,z)
  have d : HasFDerivAt (response path q G) (fderiv ℝ (response path q G) w) (w+(0:ℝ) • u) := by
    simpa using ((hit.smooth_response sm).differentiableAt one_ne_zero).hasFDerivAt
  let L := ContinuousLinearMap.fst ℝ ℝ (Space × Sites n)
  have dl := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (d.comp_hasDerivAt (0:ℝ) (fixed_line w u))
  have dr := ((fixed_line z.2.1 z.2.1).norm_sq).sub_const 1
  have e : (fderiv ℝ (response path q G) (a,t,z) u).1 =
      2*⟪z.2.1+(0:ℝ) • z.2.1,z.2.1⟫ := dl.unique dr
  exact ⟨u, by rw [e,zero_smul,add_zero,real_inner_self_eq_norm_sq,hit.norm]; norm_num⟩

theorem first_fixed (sm : ContDiff ℝ 1 path) (hit : Hit (a+path t) q G z) (h : Sites n) :
    (fderiv ℝ (response path q G) (a,t,z) (freeze h)).1 = 0 :=
  (((ContinuousLinearMap.fst ℝ ℝ (Space × Sites n)).hasFDerivAt).comp_hasDerivAt (0:ℝ)
    (frozen_slope sm hit h)).unique (hasDerivAt_const 0 (‖z.2.1‖^2-1))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
