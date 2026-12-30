import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTangent
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleVariation

/-! # Differentiation at a rationally parameterized equilibrium

The chart height is t/H, not the rational parameter t. The one
physical tangent cancels all derivatives of the lifted observer under
an arbitrary joint perturbation of the positions and the strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcVariation

open Electrostatics BranchArcFrame BranchArcTangent BranchCircleInverse BranchCirclePath
open BranchCircleMove BranchCircleVariation Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e v : Space} {a b : ℝ} {C : BranchChartLine.Param p q x e L M} (D : Chart C)

theorem axial_zero (v : Space) : Tendsto (axial v) (𝓝 0) (𝓝 0) := by
  have ct : Continuous (axial v) :=
    continuous_id.div (by unfold H; fun_prop) (fun t => (Hpos v t).ne')
  simpa [axial] using ct.tendsto 0

theorem step_zero (x e v : Space) : Tendsto (point x e v) (𝓝 0) (𝓝 x) := by
  have scalar : Continuous (fun t => (H v t)⁻¹) :=
    Continuous.inv₀ (by unfold H; fun_prop) fun t => (Hpos v t).ne'
  have ct : Continuous (point x e v) := by unfold point step; fun_prop
  simpa [point,step] using ct.tendsto 0

theorem curve (h : Frame p x e v a b) (zero : ∑ i, weight p q x i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), path D ((p,q),axial v t) = point x e v t := by
  have lim : Tendsto (fun t => ((p,q),point x e v t)) (𝓝 0) (𝓝 ((p,q),x)) :=
    tendsto_const_nhds.prodMk_nhds (step_zero x e v)
  filter_upwards [lim.eventually (D.P.open_source.mem_nhds D.src)] with t src
  simpa only [height h] using (recover D src (equilibrium h C.root zero t).2).1

theorem identity (h : Frame p x e v a b) (zero : ∑ i, weight p q x i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ d : Data n, (1-‖v‖^2*t^2)*variation D d (axial v t) =
      motion p q (point x e v t) (T e v t) d := by
  have c : Tendsto (fun t => ((p,q),axial v t)) (𝓝 0) (𝓝 ((p,q),0)) :=
    tendsto_const_nhds.prodMk_nhds (axial_zero v)
  filter_upwards [c.eventually ((analytic D).eventually (by simp)),
    c.eventually ((BranchCirclePath.smooth D).eventually (by simp)),
    c.eventually (lifted D).eventually_nhds,curve D h zero] with t ht hp hl hc
  intro d
  let line := fun s : ℝ => ((p,q)+s • d,axial v t)
  have eq : line 0 = ((p,q),axial v t) := by simp [line]
  have dl : HasDerivAt line (d,0) 0 := by
    simpa [line] using! ((((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (p,q)).prodMk
      (hasDerivAt_const 0 (axial v t)))
  rw [← eq] at ht hp hl
  have dy := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  have dr := (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  have at0 : (path D ∘ line) 0 = point x e v t := by rw [Function.comp_apply,eq,hc]
  have deriv := BranchCircleMove.derivative (away h t) at0 dy q (T e v t) d
  rw [← symmetric_fderiv_field (away h t) q,kill h C.root zero t,
    inner_zero_left,zero_add] at deriv
  have other := dr.const_mul (1-‖v‖^2*t^2)
  rw [eq] at other
  apply other.unique
  apply deriv.congr_of_eventuallyEq
  filter_upwards [dl.continuousAt.tendsto.eventually hl] with s hs
  change (1-‖v‖^2*t^2)*response D (line s) =
    ⟪T e v t,field (line s).1.1 (line s).1.2 (path D (line s))⟫
  rw [hs,real_inner_smul_right,along h,mul_comm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcVariation
