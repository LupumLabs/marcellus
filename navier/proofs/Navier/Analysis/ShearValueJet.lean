import Navier.Analysis.ShearSmoothOptimum
import Navier.Analysis.ShearAmplitudeJet

/-!
# Taylor expansion of the weak optimum
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped ContDiff

/-- The quartic coefficient of the physical energy, before identifying
the finite exponential polynomial. -/
def correction := shearCoeff normalized

variable {T ε a b r : ℝ}

theorem correction_formula (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7) :
    let hT := Ioo_subset_Icc_self ht
    correction T = amplitudeCoeff (seed hT) (interaction hT false)
      (interaction hT true) (detectorCLM hT) := by
  intro hT
  have pos : 0 < T := by linarith [ht.1]
  obtain ⟨f,_,hf,sol,eq,_⟩ := selected_chart checks ht (ε := 0) (by norm_num)
  have ct : ContDiffAt ℝ ∞ (fun e : ℝ => (T,e)) 0 := by fun_prop
  have near := ct.continuousAt.tendsto
  refine shearCoeff_eq_amplitudeCoeff (seed hT) _ _ (clock hT false) (clock hT true) _
    (forward_le hT) (backward_le hT) (hf.comp 0 ct) ?_ (near.eventually eq)
  simpa only [Function.comp_apply, rescaled, div_self pos.ne'] using near.eventually sol

theorem uniform_expansion (checks : ValidMargins) (hab : Icc a b ⊆ Ioo 0.598 0.7)
    (hr : r < 0.00000129) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 2 → ∀ t ∈ Icc a b, ∀ e : ℝ, |e| ≤ r →
      |iteratedDeriv i (fun s => normalized (s,e)) t - iteratedDeriv i G t -
        e^2 * iteratedDeriv i correction t| ≤ C * e^4 := by
  simpa only [normalized_zero, correction] using uniform_taylor (smooth_optimum checks)
    (fun t _ e _ => normalized_even t e) hab hr

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.correction_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.correction_formula

/-- info: 'Navier.Shear.Nonlinear.Fourier.uniform_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.uniform_expansion
