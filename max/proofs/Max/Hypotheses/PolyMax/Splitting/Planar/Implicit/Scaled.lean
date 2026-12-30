import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit.Stability
import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit.Joint
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The implicit equation on a subspace at signed spatial scale

At scale `s`, test the projection of `f(x+s v)/s^k + g(x+s v)`.
The limiting equation is the projection of `H(v) + g(x)`.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ} {E : Submodule ℝ Space}

variable {g : Space → Space}

private def test (E : Submodule ℝ Space) (f g : Space → Space) (x : Space)
    (k : ℕ) (s : ℝ) (v : E) :=
  E.orthogonalProjectionOnto ((s ^ k)⁻¹ • f (x + s • (v : Space)) + g (x + s • (v : Space)))

private def restrictMap (E : Submodule ℝ Space) (A : Space →L[ℝ] Space) :=
  E.orthogonalProjectionOnto.comp (A.comp E.subtypeL)

private theorem test_deriv {s : ℝ} {v : E} (hs : s ≠ 0)
    (d : DifferentiableAt ℝ f (x + s • (v : Space)))
    (d' : DifferentiableAt ℝ g (x + s • (v : Space))) (k : ℕ) :
    HasFDerivAt (test E f g x (k+1) s)
      (restrictMap E ((s ^ k)⁻¹ • fderiv ℝ f (x + s • (v : Space)) +
        s • fderiv ℝ g (x + s • (v : Space)))) v := by
  have h := (E.subtypeL.hasFDerivAt (x := v) (𝕜 := ℝ)).const_smul s
  have t := h.const_add x
  have main := ((d.hasFDerivAt.comp v t).const_smul ((s ^ (k+1))⁻¹)).add
    (d'.hasFDerivAt.comp v t)
  convert! E.orthogonalProjectionOnto.hasFDerivAt.comp v main using 1
  ext w
  simp only [restrictMap,ContinuousLinearMap.comp_apply,add_apply,
    smul_apply,map_smul,smul_smul,pow_succ,mul_inv_rev]
  rw [show s⁻¹ * (s ^ k)⁻¹ * s = (s ^ k)⁻¹ by field_simp]

/-- A regular zero of the limiting projected equation persists at every
sufficiently small nonzero scale with any prescribed local property. -/
theorem scaled {u : E} (a : Principal f x H k)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hit : H u + g x = 0)
    (reg : Function.Bijective (fderiv ℝ (fun v : E => E.orthogonalProjectionOnto (H v)) u))
    {P : ℝ → E → Prop} (near : ∀ᶠ z in 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 u, P z.1 z.2) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∃ v, P s v ∧
      E.orthogonalProjectionOnto ((s ^ k)⁻¹ • f (x + s • (v : Space)) +
        g (x + s • (v : Space))) = 0 := by
  rcases k with _ | k
  · exact (Nat.lt_irrefl _ a.pos).elim
  let l := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 u
  have hs : Tendsto Prod.fst l (𝓝[≠] (0 : ℝ)) := tendsto_fst
  have hv : Tendsto (fun z : ℝ × E => (z.2 : Space)) l (𝓝 (u : Space)) :=
    (E.subtypeL.continuous.tendsto u).comp tendsto_snd
  let point (z : ℝ × E) := x + z.1 • (z.2 : Space)
  have hx : Tendsto point l (𝓝 x) := by
    simpa [point] using! (((hs.mono_right nhdsWithin_le_nhds).smul hv).const_add x)
  have d := (a.analytic u).differentiableAt.hasFDerivAt.comp u E.subtypeL.hasFDerivAt
  rw [show fderiv ℝ (fun v : E => E.orthogonalProjectionOnto (H v)) u = _ from
    (E.orthogonalProjectionOnto.hasFDerivAt.comp u d).fderiv] at reg
  have eq := (hs.eventually self_mem_nhdsWithin).and
    (hx.eventually (hf.eventually_analyticAt.and hg.eventually_analyticAt))
  apply persists (F := test E f g x (k+1)) reg _ _ _ near
  · have ht : Tendsto (fun s : ℝ => x + s • (u : Space)) (𝓝[≠] 0) (𝓝 x) := by
      simpa using! (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0)).smul
          (tendsto_const_nhds (x := (u : Space)))).const_add x)
    have main := joint hf a.rescale (tendsto_id : Tendsto id (𝓝[≠] (0 : ℝ)) _)
      (tendsto_const_nhds (x := (u : Space)))
    have sum := main.add (hg.continuousAt.tendsto.comp ht)
    rw [hit] at sum
    simpa only [map_zero] using! (E.orthogonalProjectionOnto.continuous.tendsto _).comp sum
  · filter_upwards [eq] with z hz
    exact (test_deriv (v := z.2) (s := z.1) hz.1 hz.2.1.differentiableAt
      hz.2.2.differentiableAt k).differentiableAt
  · have main := joint hf.fderiv a.deriv hs hv
    have low := (hs.mono_right nhdsWithin_le_nhds).smul (hg.fderiv.continuousAt.tendsto.comp hx)
    have sum := main.add low
    rw [zero_smul,add_zero] at sum
    have cont : Continuous (restrictMap E) := by unfold restrictMap; fun_prop
    apply ((cont.tendsto _).comp sum).congr'
    filter_upwards [eq] with z hz
    exact (test_deriv (v := z.2) (s := z.1) hz.1 hz.2.1.differentiableAt
      hz.2.2.differentiableAt k).fderiv.symm

end
end Max.Hypotheses.PolyMax.PlaneTarget
