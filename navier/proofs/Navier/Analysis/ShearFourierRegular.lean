import Navier.Analysis.ShearFourierGraph
import Navier.Analysis.ShearFourierLinear
import Navier.Analysis.ShearFourierAtom

/-!
# Regular moving tests from physical Fourier rates

The weak competitor may have nonzero streamwise frequencies. The plane
restriction is on the moving test alone.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

theorem drift_atom (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) (k : K) :
    forms.drift x (atom k (coeff k y.val s)) = driftRow x.val y.val s k := by
  change diffusion x _ + transport x x _ = _
  rw [diffusion_atom, transport_atom]
  rfl

theorem drift_sum (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) :
    HasSum (fun k => forms.drift x (atom k (coeff k y.val s))) (forms.drift x (insert s y)) := by
  change HasSum _ (diffusion x _ + transport x x _)
  rw [transport_test, stress_eq_tsum _ (form_energy x)]
  exact ((diffusion_test x y s).add
    (stress_rows_summable _ (form_energy x) _ _).hasSum).congr_fun (drift_atom x y s)

theorem energy_continuous (y : Trajectory T) :
    Continuous fun s => diffusion (insert s y) (insert s y) := by
  have eq (s) := (diffusion_forward (insert s y) y s).tsum_eq
  simp_rw [← eq]
  exact pairing_continuous y _ (rate_summable false y.val 0)

theorem gradient (y : Trajectory T) (s : Icc (0 : ℝ) T) (x : Form) :
    |forms.B x x (insert s y)| ≤ ‖y‖ * ‖forms.lift x‖ ^ 2 := by
  change |transport x x _| ≤ ‖y.val‖ * ‖lift x‖ ^ 2
  rw [transport_test, lift_sq]
  exact stress_le _ (form_energy x) _ _

def atTime (t : ℝ) : Trajectory T →ₗ[ℝ] Form := insert (clamp hT t)

def eval (t : ℝ) : Trajectory T →ₗ[ℝ] FullEnergy := lift.comp (atTime hT t)

theorem regular (y : Trajectory T) (v : ℝ → Form →ₗ[ℝ] ℝ) (h : (y,v) ∈ graph hT) :
    MovingTest.Regular forms ⟨fun t => eval hT t y, fun t => atTime hT t y, v⟩ T := by
  obtain ⟨g,hg,deriv,dt⟩ := h
  let f := fun k => heatEval hT (coeff k y.val)
  let G := fun k => heatEval hT (g k)
  have ht : 0 < T := by linarith [hT.1]
  refine TestData.regular (atom := atom) (f := f) (g := G) ?_ ht
  refine ⟨((insert_continuous y).comp continuous_projIcc).continuousOn,
    Filter.Eventually.of_forall (fun _ => rfl),
    ((energy_continuous y).comp continuous_projIcc).intervalIntegrable _ _,
    ?_, fun k => (heatEval_continuous hT (g k)).continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t h
    rw [show G k t = g k ⟨t,h⟩ from heatEval_eq hT _ h]
    exact deriv k t h
  · intro t ht
    exact insert_sum (clamp hT t) y
  · intro x t ht
    exact drift_sum x y (clamp hT t)
  · intro x t ht
    refine (dt x ⟨t,ht⟩).congr_fun fun k => ?_
    change ⟪lift x, lift (atom k (heatEval hT (g k) t))⟫_ℝ = _
    rw [atom_inner, heatEval_eq hT _ ht]
    rfl
  · intro x
    obtain ⟨m, sm, bound⟩ := dt_majorant _ (form_energy x) (form_diss x) g hg
    refine ⟨m, sm, ?_⟩
    intro k s _
    change |⟪lift x, lift (atom k (G k s))⟫_ℝ| ≤ _
    rw [atom_inner]
    exact bound k (clamp hT s)
  · intro M
    obtain ⟨C,hC⟩ := uniform_rows_production y.val g hg M
    refine ⟨C, ?_⟩
    intro S x hx t _
    have hM : e3 x.val ≤ M^2 := by
      rw [← lift_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    change (∑ k ∈ S, (|⟪lift x, lift (atom k (G k t))⟫_ℝ| +
      |forms.drift x (atom k (coeff k y.val (clamp hT t)))|)) ≤ C + |diffusion x x|
    simp only [atom_inner, drift_atom, diffusion_self]
    exact hC S _ (form_energy x) (form_diss x) hM (clamp hT t)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.regular

/-- info: 'Navier.Shear.Nonlinear.Fourier.gradient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.gradient
