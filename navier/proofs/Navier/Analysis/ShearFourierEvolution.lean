import Navier.Analysis.ShearFourierPairing
import Navier.Analysis.ShearFourierRegular

/-!
# Physical realization of the nonlinear shear operators

The reference solver acts on the two-dimensional Fourier lattice.
Every weak pairing is in the full three-dimensional form domain.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

theorem clamp_zero : clamp hT 0 = heatTime hT false := clamp_mem hT (left_mem_Icc.mpr
  (by linarith [hT.1]))

theorem clamp_terminal : clamp hT T = heatTime hT true := clamp_mem hT (right_mem_Icc.mpr
  (by linarith [hT.1]))

theorem eval_norm (x : Trajectory T) (t : ℝ) :
    ‖eval hT t x‖ = ‖observe (clamp hT t) x‖ := insert_norm _ _

private theorem eval_eq (x y : Trajectory T) (t : ℝ)
    (h : observe (clamp hT t) x = observe (clamp hT t) y) :
    eval hT t x = eval hT t y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, eval_norm, map_sub, h, sub_self, norm_zero]

def fullSeed : Propagation (Trajectory T) FullEnergy where
  trace := eval hT 0
  free := (seed hT).free
  p := (seed hT).p
  trace_le x := (eval_norm hT x 0).le.trans (readout_le _ _)
  initial x := eval_eq hT _ _ 0 (by rw [clamp_zero]; exact (seed hT).initial x)
  free_le := (seed hT).free_le
  size := (seed hT).size
  seed := (seed hT).seed
  energy := by rw [eval_norm, clamp_zero]; exact (seed hT).energy

theorem launch_eq : (fullSeed hT).launch = (seed hT).launch := by
  funext x
  change ‖eval hT 0 x‖⁻¹ • (seed hT).free x =
    ‖observe (heatTime hT false) x‖⁻¹ • (seed hT).free x
  rw [eval_norm, clamp_zero]

include hT in
private theorem smooth_floor : 18 ≤ ∫ s in (0 : ℝ)..T, smoothing s := by
  rw [smoothing_integral_eq]
  have h : (0.5 : ℝ) ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    linarith [hT.1]
  linarith [hT.1]

private theorem free_graph (x : Trajectory T) :
    ((seed hT).free x, fun s => diffusion (atTime hT s ((seed hT).free x))) ∈ graph hT := by
  refine equation_mem hT (y := (seed hT).free x) (b := false) (f := 0) ?_ ?_
  · exact linear_equation hT false x.val
  intro u s
  unfold atTime
  rw [clamp_mem hT s.property]
  exact diffusion_forward u ((seed hT).free x) s

private theorem B_graph (x y : Trajectory T) :
    (interaction hT false x y, fun s => diffusion (atTime hT s (interaction hT false x y)) +
      transport (atTime hT s x) (atTime hT s y)) ∈ graph hT := by
  refine equation_mem hT (y := interaction hT false x y) (b := false) (f := pressure (B x.val y.val)) ?_ ?_
  · exact duhamel_equation hT false (B x.val y.val)
  intro u s
  unfold atTime
  rw [clamp_mem hT s.property, LinearMap.add_apply]
  refine ((diffusion_forward u (interaction hT false x y) s).add
    (transport_forward u x y s)).congr_fun fun k => ?_
  simp only [dtRow, rate, ContinuousMap.smul_apply, ContinuousMap.add_apply, heatDir,
    Bool.false_eq_true, ↓reduceIte, one_smul, lp.coeFn_zero, Pi.zero_apply,
    add_zero, inner_add_right]
  ring

private theorem p_graph :
    ((seed hT).p, fun s => forms.adjoint 0 (atTime hT s (seed hT).p)) ∈ graph hT := by
  refine equation_mem hT (y := (seed hT).p) (b := true) (f := 0) ?_ ?_
  · exact detector_equation hT
  intro x s
  unfold atTime
  rw [clamp_mem hT s.property]
  simp only [EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
    LinearMap.zero_apply, add_zero]
  exact diffusion_backward x (seed hT).p s

private theorem A_graph (x y : Trajectory T) :
    (interaction hT true x y, fun s => forms.adjoint 0 (atTime hT s (interaction hT true x y)) +
      (forms.adjoint (atTime hT s x) (atTime hT s y) - forms.adjoint 0 (atTime hT s y))) ∈
      graph hT := by
  refine equation_mem hT (y := interaction hT true x y) (b := true) (f := pressure (A x.val y.val)) ?_ ?_
  · exact duhamel_equation hT true (A x.val y.val)
  intro u s
  unfold atTime
  rw [clamp_mem hT s.property]
  have eq (a w p : Form) :
      (forms.adjoint 0 a + (forms.adjoint w p - forms.adjoint 0 p)) u =
        -diffusion u a - (transport w u p + transport u w p) := by
    simp only [forms, EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.sub_apply, map_zero, LinearMap.zero_apply]
    ring
  rw [eq]
  refine ((diffusion_backward u (interaction hT true x y) s).sub
    (transport_backward u x y s)).congr_fun fun k => ?_
  simp only [dtRow, rate, ContinuousMap.neg_apply, ContinuousMap.add_apply, heatDir,
    ↓reduceIte, neg_smul, one_smul, lp.coeFn_zero, Pi.zero_apply,
    add_zero, inner_neg_right, inner_add_right]
  ring

/-- All fields of the operator contract follow from the signed Fourier equations. -/
def evolution : Evolution (Trajectory T) forms T where
  seed := fullSeed hT
  eval := eval hT
  form := atTime hT
  initial := rfl
  B := interaction hT false
  A := interaction hT true
  B_zero x y := by
    change eval hT 0 _ = 0
    rw [← norm_eq_zero, eval_norm, clamp_zero, interaction_zero, norm_zero]
  A_zero x y := by
    rw [← norm_eq_zero, eval_norm, clamp_terminal, interaction_zero, norm_zero]
  B_le x y := (forward_le hT x y).trans (by gcongr; exact smooth_floor hT)
  A_le x y := (backward_le hT x y).trans (by gcongr; linarith only [smooth_floor hT])
  graph := graph hT
  regular := regular hT
  free_eq := free_graph hT
  B_eq := B_graph hT
  p_eq := p_graph hT
  A_eq := A_graph hT
  linear := linear_bound
  gradient := Filter.Eventually.of_forall fun t y x => gradient y (clamp hT t) x

theorem system_eq : (evolution hT).system = system hT := by
  change MildSystem.mk (seed hT).p (fullSeed hT).launch _ _ = _
  rw [launch_eq]
  rfl

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.evolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.evolution

/-- info: 'Navier.Shear.Nonlinear.Fourier.system_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.system_eq
