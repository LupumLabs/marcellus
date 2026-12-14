import Navier.Analysis.ShearBranchReal
import Navier.Analysis.ShearPropagation
import Navier.Analysis.ShearWeakTest
import Navier.Analysis.ShearSmoothing

/-!
# From mild operators to a regular forward and adjoint pair

The graph records a trajectory and its derivative in the form dual.
Only the free solutions and Duhamel outputs need graph membership.
The ambient energy and form spaces can contain transverse modes.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X V H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {T ε : ℝ}

/-- Linear identities for the propagators, with time measured in physical units.
The backward forcing subtracts the free adjoint to retain both ordered terms. -/
structure Evolution (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : EnergyForms V H) (T : ℝ) where
  seed : Propagation X H
  eval : ℝ → X →ₗ[ℝ] H
  form : ℝ → X →ₗ[ℝ] V
  initial : eval 0 = seed.trace
  B : X →ₗ[ℝ] X →ₗ[ℝ] X
  A : X →ₗ[ℝ] X →ₗ[ℝ] X
  B_zero : ∀ x y, seed.trace (B x y) = 0
  A_zero : ∀ x y, eval T (A x y) = 0
  B_le : ∀ x y, ‖B x y‖ ≤ (∫ s in (0 : ℝ)..T, smoothing s) * ‖x‖ * ‖y‖
  A_le : ∀ x y, ‖A x y‖ ≤ 2 * (∫ s in (0 : ℝ)..T, smoothing s) * ‖x‖ * ‖y‖
  graph : Submodule ℝ (X × (ℝ → V →ₗ[ℝ] ℝ))
  regular : ∀ x d, (x, d) ∈ graph →
    MovingTest.Regular P ⟨fun s => eval s x, fun s => form s x, d⟩ T
  free_eq : ∀ x, (seed.free x, fun s => P.L (form s (seed.free x))) ∈ graph
  B_eq : ∀ x y, (B x y, fun s => P.L (form s (B x y)) + P.B (form s x) (form s y)) ∈ graph
  p_eq : (seed.p, fun s => P.adjoint 0 (form s seed.p)) ∈ graph
  A_eq : ∀ x y, (A x y, fun s => P.adjoint 0 (form s (A x y)) +
    (P.adjoint (form s x) (form s y) - P.adjoint 0 (form s y))) ∈ graph
  linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ z x,
    |P.B x x (form s z)| ≤ ‖z‖ * ‖P.lift x‖ ^ 2

namespace Evolution

variable (E : Evolution X P T) {z : X × X}

def system : MildSystem X := ⟨E.seed.p, E.seed.launch, E.B, E.A⟩

theorem bounds (hT : T ∈ Icc (0 : ℝ) 0.7) : E.system.RealBounds where
  p_le := E.seed.size
  seed_le := E.seed.seed_le
  lip _ _ := E.seed.launch_lip
  B_le x y := (E.B_le x y).trans (by gcongr; exact smoothing_integral hT)
  A_le x y := (E.A_le x y).trans (by
    gcongr
    linarith only [smoothing_integral hT])

def path (x : X) (s : ℝ) : H := E.eval s x

theorem radial (sol : E.system.Solves ε z) :
    E.path (ε • z.1) 0 = ε • NormedSpace.normalize (E.path z.2 0) := by
  have h : z.1 = E.seed.launch z.2 + ε • E.B z.1 z.1 := sol.1
  unfold path
  rw [E.initial, map_smul, h, map_add, E.seed.launch_initial, map_smul, E.B_zero,
    smul_zero, add_zero]

theorem terminal (sol : E.system.Solves ε z) :
    E.path z.2 T = E.eval T E.seed.p := by
  have h : z.2 = E.seed.p + ε • E.A z.1 z.2 := sol.2
  rw [path, h, map_add, map_smul, E.A_zero, smul_zero, add_zero]

private theorem forward (sol : E.system.Solves ε z) :
    (ε • z.1, fun s => P.drift (E.form s (ε • z.1))) ∈ E.graph := by
  let c := ‖E.seed.trace z.2‖⁻¹
  have h : z.1 = c • E.seed.free z.2 + ε • E.B z.1 z.1 := sol.1
  have eq := E.graph.smul_mem ε (E.graph.add_mem (E.graph.smul_mem c (E.free_eq z.2))
    (E.graph.smul_mem ε (E.B_eq z.1 z.1)))
  convert eq using 1
  apply Prod.ext
  · exact congrArg (ε • ·) h
  · funext s
    apply LinearMap.ext
    intro a
    unfold EnergyForms.drift
    rw [LinearMap.add_apply]
    nth_rw 1 [h]
    simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, map_smul, map_add,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring

private theorem backward (sol : E.system.Solves ε z) :
    (z.2, fun s => P.adjoint (E.form s (ε • z.1)) (E.form s z.2)) ∈ E.graph := by
  have h : z.2 = E.seed.p + ε • E.A z.1 z.2 := sol.2
  have eq := E.graph.add_mem E.p_eq (E.graph.smul_mem ε (E.A_eq z.1 z.2))
  convert eq using 1
  apply Prod.ext
  · exact h
  · funext s
    apply LinearMap.ext
    intro a
    simp only [EnergyForms.adjoint, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply]
    nth_rw 1 [h]
    simp only [map_zero, LinearMap.zero_apply, map_smul, map_add, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- The physical forward path carries the amplitude, the adjoint does not. -/
def pair (hT : T ∈ Icc (0 : ℝ) 0.7) (hε : 0 ≤ ε) (checks : MildSystem.RealChecks ε)
    (hz : E.system.InRealBall z) (sol : E.system.Solves ε z) :
    RegularPair P (E.path (ε • z.1)) (E.path z.2) T where
  w s := E.form s (ε • z.1)
  p s := E.form s z.2
  forward := E.regular _ _ (E.forward sol)
  backward := E.regular _ _ (E.backward sol)
  linear := E.linear
  strain := by
    filter_upwards [E.gradient] with s hs
    intro x
    rw [P.skew]
    have small : ‖ε • z.1‖ ≤ 1/2000 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
      linarith only [mul_le_mul_of_nonneg_left (E.system.norm_le_real (E.bounds hT) hz).1 hε,
        checks.backward]
    exact (neg_le_abs _).trans ((hs _ _).trans (by
      linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg ‖P.lift x‖)]))
  stress := by
    filter_upwards [E.gradient] with s hs
    intro x
    exact (le_abs_self _).trans ((hs _ _).trans (mul_le_mul_of_nonneg_right
      ((E.system.norm_le_real (E.bounds hT) hz).2.trans (by norm_num)) (sq_nonneg _)))

end Evolution
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.Evolution.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Evolution.bounds

/-- info: 'Navier.Shear.Nonlinear.Evolution.pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Evolution.pair

/-- info: 'Navier.Shear.Nonlinear.Evolution.radial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Evolution.radial

/-- info: 'Navier.Shear.Nonlinear.Evolution.terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Evolution.terminal
