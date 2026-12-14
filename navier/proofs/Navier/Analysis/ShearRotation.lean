import Navier.Analysis.ShearFiniteEvolution
import Navier.Analysis.ShearSelection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A nonlinear test of the entire branch construction

In two dimensions the angular velocity is half the first coordinate.
The terminal detector points along the first axis. At positive amplitude,
both paths must move, even at the smallest validated scale.
-/

namespace Navier.Shear.Nonlinear.Rotation

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def coord (i : Fin 2) : Plane →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap

def model : EnergyForms Plane Plane where
  lift := LinearMap.id
  L := 0
  B := ((1/2 : ℝ) • coord 0).smulRight
    ((coord 0).smulRight (coord 1) - (coord 1).smulRight (coord 0))
  skew x y z := by
    simp only [LinearMap.smulRight_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

def detector : Plane := !₂[2, 0]

private def axis : Plane := !₂[0, 1]

private theorem transport (x y z : Plane) :
    model.B x y z = (1/2 * x 0) * (y 0 * z 1 - y 1 * z 0) := rfl

private theorem component (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

private theorem bound (x y z : Plane) : |model.B x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [transport, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have h (i j : Fin 2) : |y i * z j| ≤ ‖y‖ * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul (component _ _) (component _ _) (abs_nonneg _) (norm_nonneg _)
  have a := (abs_sub _ _).trans (add_le_add (h 0 1) (h 1 0))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (component x 0) (by norm_num : (0 : ℝ) ≤ 1/2))
    a (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem detector_norm : ‖detector‖ = 2 := by
  have h : ‖detector‖^2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [detector]
  nlinarith [norm_nonneg detector]

variable {T : ℝ} {a : MovingTest Plane Plane}

/-- The fixed scalar equation alone detects non-constant motion. -/
private theorem moves (hT : 0 < T) (reg : MovingTest.Regular model a T)
    (continuous : Continuous fun s => a.dt s axis) (rate : a.dt 0 axis ≠ 0) :
    ∃ s ∈ Icc 0 T, a.trace s ≠ a.trace 0 := by
  by_contra! same
  have zero : (fun u => ∫ s in (0 : ℝ)..u, a.dt s axis) =ᵐ[volume.restrict (Icc 0 T)]
      fun _ => 0 := by
    filter_upwards [(reg.fixed axis).2, ae_restrict_mem measurableSet_Icc] with t ht mem
    rw [same t mem] at ht
    linarith only [ht]
  have ci := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (continuous.integrableOn_uIcc (a := (0 : ℝ)) (b := T))
  rw [uIcc_of_le hT.le] at ci
  have eq := Measure.eqOn_Icc_of_ae_eq volume hT.ne zero ci continuousOn_const
  have deriv := intervalIntegral.integral_hasDerivAt_right
    (continuous.intervalIntegrable (0 : ℝ) 0) continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous.continuousAt
  have left := left_mem_Icc.mpr hT.le
  have h := uniqueDiffOn_Icc hT 0 left
  exact rate ((deriv.hasDerivWithinAt.derivWithin h).symm.trans
    (((hasDerivWithinAt_const 0 (Icc 0 T) 0).congr eq (eq left)).derivWithin h))

private theorem motion {W ψ : ℝ → Plane} (hT : 0 < T) (cw : Continuous W) (cp : Continuous ψ)
    (fw : MovingTest.Regular model ⟨W, W, fun s => model.drift (W s)⟩ T)
    (bw : MovingTest.Regular model ⟨ψ, ψ, fun s => model.adjoint (W s) (ψ s)⟩ T)
    (w : 0 < W 0 0) (p : 0 < ψ 0 0) :
    (∃ s ∈ Icc 0 T, W s ≠ W 0) ∧ (∃ s ∈ Icc 0 T, ψ s ≠ ψ 0) := by
  have c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have lin (x y : Plane) : model.L x y = 0 := rfl
  have f (s : ℝ) : model.drift (W s) axis = 1/2 * W s 0 * W s 0 := by
    simp [EnergyForms.drift, lin, transport, axis]
  have b (s : ℝ) : model.adjoint (W s) (ψ s) axis = 1/2 * W s 0 * ψ s 0 := by
    simp [EnergyForms.adjoint, lin, transport, axis]
  constructor
  · apply moves hT fw
    · simp only [f]
      exact (continuous_const.mul (c.comp cw)).mul (c.comp cw)
    · simp only [f]
      positivity
  · apply moves hT bw
    · simp only [b]
      exact (continuous_const.mul (c.comp cw)).mul (c.comp cp)
    · simp only [b]
      positivity

/-- Nonzero angular velocity in both equations. The weak class here is
defined by the form itself and includes every solution within budget. -/
theorem coupled (hT : T ∈ Icc (0.598 : ℝ) 0.7) {ε : ℝ}
    (hε : 0 < ε) (checks : MildSystem.RealChecks ε) :
    ∃ W ψ, Nonempty (RegularPair model W ψ T) ∧ ψ T = detector ∧
      W 0 = ε • NormedSpace.normalize (ψ 0) ∧ Selected model T ε detector W ∧
      (∃ s ∈ Icc 0 T, W s ≠ W 0) ∧ (∃ s ∈ Icc 0 T, ψ s ≠ ψ 0) := by
  have ht : 0 < T := by linarith [hT.1]
  have slab : T ∈ Icc (0 : ℝ) 0.7 := ⟨ht.le, hT.2⟩
  let E := finiteEvolution model rfl rfl bound hT detector
    (by rw [detector_norm]; norm_num) (by rw [detector_norm]; norm_num)
  obtain ⟨z, ⟨hz, sol, sel⟩, _⟩ := E.branch slab hε.le checks
  let W := E.path (ε • z.1)
  let ψ := E.path z.2
  let pair := E.pair slab hε.le checks hz sol
  have continuous (x) : Continuous (E.path x) :=
    x.continuous.comp continuous_projIcc
  have rad : W 0 = ε • NormedSpace.normalize (ψ 0) := E.radial sol
  have near : ‖ψ 0 - detector‖ ≤ 0.4 := by
    have a := E.seed.trace_le (z.2 - E.seed.p)
    rw [map_sub] at a
    exact a.trans hz.2
  have p : 0 < ψ 0 0 := by
    have a := (component _ 0).trans near
    change |ψ 0 0 - 2| ≤ 0.4 at a
    linarith only [(abs_le.mp a).1]
  have w : 0 < W 0 0 := by
    have hp : 0 < ‖ψ 0‖ := lt_of_lt_of_le (lt_of_lt_of_le p (le_abs_self _)) (component _ _)
    rw [rad]
    change 0 < ε * (‖ψ 0‖⁻¹ * ψ 0 0)
    positivity
  exact ⟨W, ψ, ⟨pair⟩, E.terminal sol, rad, sel,
    motion ht (continuous _) (continuous _) pair.forward pair.backward w p⟩

end
end Navier.Shear.Nonlinear.Rotation

/-- info: 'Navier.Shear.Nonlinear.Rotation.coupled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Rotation.coupled
