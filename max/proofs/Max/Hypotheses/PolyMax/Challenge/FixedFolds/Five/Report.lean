import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Physical

/-! # The enlarged incidence map -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap

variable {n : ℕ} {p a : Sites n} {q : Fin n → ℝ} {z : Block} {G : Profile}
  {path : ℝ → Sites n} {t : ℝ}

/-- A stationary-site profile at a singular root. The two variations
are supplied by the auxiliary vectors of each concrete profile. -/
structure Valid (p : Sites n) (q : Fin n → ℝ) (G : Profile) (z : Block) : Prop extends
    Hit p q G z where
  span : affineSpan ℝ (Set.range p) = ⊤
  kernel : jacobian p q z.1 z.2.1 = 0
  free : ∀ i r, ∃ g : ℝ → Block, g 0 = z ∧ DifferentiableAt ℝ g 0 ∧
    ∀ s, G (g s) (p i) = s • r
  radial : ∃ g : ℝ → Block, g 0 = z ∧ DifferentiableAt ℝ g 0 ∧
    ∀ᶠ s in 𝓝 0, (g s).1 = z.1 ∧ (g s).2.1 = (1+s) • z.2.1 ∧ ∀ i, G (g s) (p i) = 0

def report (path : ℝ → Sites n) (q : Fin n → ℝ) (G : Profile) (u : Input n) : Reading n :=
  let p := u.1 + path u.2.1
  let z := u.2.2
  (‖z.2.1‖^2-1,physical p q z.1 z.2.1,fun i => G z (p i))

abbrev D (path : ℝ → Sites n) (q : Fin n → ℝ) (G : Profile) (u : Input n) :=
  fderiv ℝ (report path q G) u

theorem Valid.smooth_report (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z) :
    ContDiffAt ℝ 1 (report path q G) (a,t,z) := by
  have first : ContDiffAt ℝ 1 (fun u : Input n =>
      test (u.1 + path u.2.1,q) u.2.2.1 u.2.2.2.1) (a,t,z) :=
    smooth_test (f := fun u : Input n => (u.1 + path u.2.1,q))
      ((contDiffAt_fst.add (sm.contDiffAt.comp _ contDiffAt_snd.fst)).prodMk contDiffAt_const)
      contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd.fst hit.root.1
  exact first.fst.prodMk (first.snd.prodMk (hit.toHit.smooth_response sm).snd.snd)

theorem Valid.zero_report (hit : Valid (a+path t) q G z) :
    report path q G (a,t,z) = 0 := by
  change (‖z.2.1‖^2-1,(field (a+path t) q z.1,jacobian (a+path t) q z.1 z.2.1),
    fun i => G z ((a+path t) i)) = 0
  rw [hit.norm,sub_self,hit.root.2,hit.kernel,funext hit.zero]
  rfl

theorem Valid.last (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z)
    (h : Sites n) (i : Fin n) :
    (D path q G (a,t,z) (freeze h)).2.2 i = fderiv ℝ (G z) ((a+path t) i) (h i) := by
  let L := (snd ℝ Signal (Sites n)).comp (snd ℝ ℝ (Signal × Sites n))
  let M := (snd ℝ Space (Sites n)).comp (snd ℝ ℝ (Space × Sites n))
  have dl := L.hasFDerivAt.comp (a,t,z)
    ((hit.smooth_report sm).differentiableAt one_ne_zero).hasFDerivAt
  have dm := M.hasFDerivAt.comp (a,t,z)
    ((hit.toHit.smooth_response sm).differentiableAt one_ne_zero).hasFDerivAt
  have eq := DFunLike.congr_fun (dl.unique dm) (freeze h)
  exact (congrFun eq i).trans (last_slope sm hit.toHit h i)

theorem Valid.pair (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z)
    (i : Fin n) (w : Space) :
    (D path q G (a,t,z) (speed i w)).2.1 = q i • signal (z.1-(a+path t) i) z.2.1 w := by
  let L := (fst ℝ Signal (Sites n)).comp (snd ℝ ℝ (Signal × Sites n))
  let h := -(Pi.single i w : Sites n)
  have d : HasFDerivAt (report path q G) (D path q G (a,t,z)) (a+(0:ℝ) • h,t,z) := by
    simpa using ((hit.smooth_report sm).differentiableAt one_ne_zero).hasFDerivAt
  have dl := L.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (d.comp_hasDerivAt (0:ℝ) (HasDerivAt.prodMk (fixed_line a h) (hasDerivAt_const 0 (t,z))))
  refine dl.unique ((physical_slope (hit.root.1 i) q z.2.1 w).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun r => ?_
  change physical (a+r • h+path t) q z.1 z.2.1 = physical (a+path t+r • h) q z.1 z.2.1
  rw [add_right_comm]

theorem Valid.vary (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z)
    {g : ℝ → Block} (eq : g 0 = z) (dg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun s => report path q G (a,t,g s))
      (D path q G (a,t,z) (0,0,deriv g 0)) 0 := by
  have d : HasFDerivAt (report path q G) (D path q G (a,t,z)) (a,t,g 0) := by
    rw [eq]
    exact ((hit.smooth_report sm).differentiableAt one_ne_zero).hasFDerivAt
  exact d.comp_hasDerivAt (0:ℝ) (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) a)
    (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) t) dg.hasDerivAt))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
