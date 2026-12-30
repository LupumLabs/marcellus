import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMove
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCirclePath
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTangent

/-! # First variation of the actual reduced scalar

The unknown motion of the lifted path cancels against the kernel
tangent. The remaining term is the physical source motion at the
unperturbed point. The equation uses the same inverse chart for
all velocities of the sites and charges.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleVariation

open Electrostatics BranchCircleInverse BranchCircleFrame BranchCirclePath
open BranchCircleTangent BranchCircleMove Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {C : BranchChartLine.Param p q x e L M} (H : Chart C)

def variation (d : Data n) (t : ℝ) :=
  fderiv ℝ (response H) ((p,q),t) (d,0)

theorem identity (h : Frame p x e u) (zero : BranchCircleField.value p q x = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ d : Data n, (1-8*bump t)*variation H d t =
      motion p q (point x e u t) (tangent e u t) d := by
  have c : Tendsto (fun t : ℝ => ((p,q),t)) (𝓝 0) (𝓝 ((p,q),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [c.eventually ((analytic H).eventually (by simp)),
    c.eventually ((smooth H).eventually (by simp)),c.eventually (lifted H).eventually_nhds,
    circle H h zero,eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num),
    eventually_gt_nhds (show (-1:ℝ)/8 < 0 by norm_num)] with t ht hp hl hc hi lo
  have near : |t| ≤ 1/8 := abs_le.mpr ⟨by linarith,hi.le⟩
  intro d
  let line := fun s : ℝ => ((p,q)+s • d,t)
  have eq : line 0 = ((p,q),t) := by simp [line]
  have dl : HasDerivAt line (d,0) 0 := by
    simpa [line] using! ((((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (p,q)).prodMk
      (hasDerivAt_const 0 t))
  rw [← eq] at ht hp hl
  have dy := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  have dr := (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  let T := tangent e u t
  have at0 : (path H ∘ line) 0 = point x e u t := by rw [Function.comp_apply,eq,hc.1]
  have deriv := BranchCircleMove.derivative (BranchCircleField.away h near) at0 dy q T d
  have val := kernel h C.root zero near
  rw [val,zero_add] at deriv
  have other := dr.const_mul (1-8*bump t)
  rw [eq] at other
  apply other.unique
  apply deriv.congr_of_eventuallyEq
  filter_upwards [dl.continuousAt.tendsto.eventually hl] with s hs
  change (1-8*bump t)*response H (line s) =
    ⟪T,field (line s).1.1 (line s).1.2 (path H (line s))⟫
  rw [hs,real_inner_smul_right,BranchCircleTangent.axis h,mul_comm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleVariation
