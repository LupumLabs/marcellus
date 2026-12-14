import Navier.Analysis.ShearForcedGrowth
import Navier.Analysis.ShearResidual
import Navier.Analysis.ShearSolenoidal
import Navier.Analysis.ShearStrain

/-!
# From the Fourier form and weak tests to the observable residual budget

The linear form is identified on the diagonal only. The reference, adjoint
and all their bounds are shared across competitors at each terminal time.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} {ε t : ℝ}

/-- Parseval identities in the half-energy normalization of ShearFlow. -/
def EnergyForms.Fourier (P : EnergyForms V H) : Prop :=
  ∀ x : V, ∃ re im : Wave → Mode, Hill.FormDomain re ∧ Hill.FormDomain im ∧
    (∑' k, (re k).mass) + (∑' k, (im k).mass) = 2 * ‖P.lift x‖^2 ∧
    (∑' k, Hill.rate re k) + (∑' k, Hill.rate im k) = 2 * P.L x x

theorem EnergyForms.Fourier.growth (fourier : P.Fourier) (x : V) :
    P.L x x ≤ 2877/1000 * ‖P.lift x‖^2 := by
  obtain ⟨re, im, hr, hi, mass, rate⟩ := fourier x
  linarith only [hr.growth, hi.growth, mass, rate]

theorem strain_budget (ht : t ∈ Icc (0 : ℝ) 1) (he : ε ∈ Icc (0 : ℝ) (1/625)) :
    ResidualBudget (fun _ => 27/10) (fun _ => 201/10 * ε^2)
      strainGrowth (strainResponse ε) t ε solenoidalCaps where
  stressInt := Continuous.intervalIntegrable (by unfold strainGrowth; fun_prop) _ _
  linearInt := Continuous.intervalIntegrable (by unfold strainResponse strainGrowth; fun_prop) _ _
  offsetInt := Continuous.intervalIntegrable (by unfold strainResponse strainGrowth; fun_prop) _ _
  stress := strain_stress ht
  linear := strain_linear ht he
  offset := strain_offset ht he

def adjointStrain (ε t s : ℝ) : ℝ :=
  let x := exp (s - t)
  √2 * x^2 + 6 * (x - x^2) + 2 * (x^2 - x^5) + 5.2 * ε

/-- Inputs from the finite paths and weak formulation. No relative norm
estimate, time integral bound or optimized remainder is assumed. -/
structure ObservableTest (P : EnergyForms V H) (q : ResidualTrial S C ε t) where
  W : ℝ → H
  w : ℝ → V
  R : ℝ → V →ₗ[ℝ] ℝ
  ψ : ℝ → H
  A : ℝ → H
  B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  seed : W 0 = ε • q.h
  radial : ψ 0 = q.μ • q.h
  center : testedCenter W ψ A B t = residualCenter ε q.a q.D q.Z q.tail
  strain : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : V,
    P.B x (w s) x ≤ (8.15 * ε + 20.7 * ε^2) * ‖P.lift x‖^2
  force : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : V,
    |R s x| ≤ (21.715 + 31.12 * ε) * ε^3 * ‖P.lift x‖
  paths : ∀ v ∈ S, ∃ k u, v 0 = ε • k ∧ ‖k‖ ≤ 1 ∧ ⟪ψ t, v t⟫_ℝ = (C (v t)).re ∧
    EnergyTests P v W u w R t ∧
    ResidualTesting v W ψ A B t (adjointStrain ε t) (fun _ => (20 + 17 * ε) * ε^2)

def ObservableCover (P : EnergyForms V H) (S : Set (ℝ → H)) (C : H → ℂ) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ q : ResidualTrial S C ε t, Nonempty (ObservableTest P q)

theorem ObservableCover.residual (cover : ObservableCover P S C ε) (fourier : P.Fourier)
    (he : ε ∈ Ioc (0 : ℝ) (1/625)) : ResidualCover S C ε solenoidalCaps := by
  intro t ht
  obtain ⟨q, ⟨a⟩⟩ := cover t ht
  refine ⟨⟨q, ?_⟩⟩
  intro v hv
  obtain ⟨k, u, initial, ball, reading, tests, test⟩ := a.paths v hv
  have small : ε ∈ Icc (0 : ℝ) (1/625) := ⟨he.1.le, he.2⟩
  have ep := he.1
  have uniform : ResidualTesting v a.W a.ψ a.A a.B t (fun _ => 27/10)
      (fun _ => 201/10 * ε^2) := by
    refine ⟨test.continuous, test.balance, test.rate, ?_, ?_⟩
    · filter_upwards [test.strain, ae_restrict_mem measurableSet_Icc] with s hs mem
      refine ⟨by norm_num, fun x => (hs.2 x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
      exact terminal_strain ⟨(exp_pos _).le, exp_le_one_iff.mpr (sub_nonpos.mpr mem.2)⟩ small
    · filter_upwards [test.defect] with s hs
      refine ⟨by positivity, fun x => (hs.2 x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (norm_nonneg _))⟩
      linarith only [he.2]
  refine ⟨k, initial, ball, tests.residual_compare uniform ht.1 (κ := 29/10) (D := 22 * ε^3)
    (by norm_num) (by positivity) ep.le ?_ ?_ (strain_budget ht small) initial a.seed a.radial
    reading a.center⟩
  · filter_upwards [a.strain] with s hs
    intro x
    have bound : 2877/1000 + (8.15 * ε + 20.7 * ε^2) ≤ 29/10 := by
      linarith only [he.2, pow_le_pow_left₀ ep.le he.2 2]
    exact (add_le_add (fourier.growth x) (hs x)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  · filter_upwards [a.force] with s hs
    intro x
    exact (hs x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [he.2]) (pow_pos ep 3).le) (norm_nonneg _))

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.EnergyForms.Fourier.growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyForms.Fourier.growth

/-- info: 'Navier.Shear.Nonlinear.strain_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.strain_budget

/-- info: 'Navier.Shear.Nonlinear.ObservableCover.residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ObservableCover.residual
