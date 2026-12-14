import Navier.Stokes3Analytic.Mild

/-! Finite coefficient paths in the existing analytic Fourier space.

The finite carrier belongs to the reference, not to a nonlinear solution.
`pathIn` constructs the weighted `Seq` representative from continuous finite
coefficients; no continuity of an uncontrolled infinite sum is assumed.
-/

namespace Navier.Stokes3Analytic.Reference.FinitePath

open Set Mild

abbrev Vector := EuclideanSpace ℂ (Fin 3)

/-- Vanishing off an explicitly given finite reference carrier. -/
def OnCarrier (S : Finset Mode) (z : Coeff) : Prop :=
  ∀ l, l ∉ S → z l = 0

theorem onCarrier_zero (S : Finset Mode) : OnCarrier S 0 := by
  intro l hl
  rfl

theorem OnCarrier.mono {S R : Finset Mode} {z : Coeff}
    (hz : OnCarrier S z) (subset : S ⊆ R) : OnCarrier R z := by
  intro l hl
  exact hz l (fun inside => hl (subset inside))

theorem OnCarrier.add {S : Finset Mode} {z w : Coeff}
    (hz : OnCarrier S z) (hw : OnCarrier S w) : OnCarrier S (z + w) := by
  intro l hl
  simp [hz l hl, hw l hl]

theorem OnCarrier.sub {S : Finset Mode} {z w : Coeff}
    (hz : OnCarrier S z) (hw : OnCarrier S w) : OnCarrier S (z - w) := by
  intro l hl
  simp [hz l hl, hw l hl]

theorem OnCarrier.smul {S : Finset Mode} {z : Coeff}
    (hz : OnCarrier S z) (a : ℂ) : OnCarrier S (a • z) := by
  intro l hl
  simp [hz l hl]

theorem inX {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : InX ρ L z := by
  unfold InX
  exact (hasSum_sum_of_ne_finset_zero (s := S) fun l hl => by simp [hz l hl]).summable

theorem inH {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : InH ρ L z := by
  unfold InH
  exact (hasSum_sum_of_ne_finset_zero (s := S) fun l hl => by simp [hz l hl]).summable

theorem inQ {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : InQ ρ L z := by
  unfold InQ
  exact (hasSum_sum_of_ne_finset_zero (s := S) fun l hl => by simp [hz l hl]).summable

theorem normRho_eq_sum {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : normRho ρ L z = ∑ l ∈ S, weight ρ L l * ‖z l‖ := by
  unfold normRho
  exact tsum_eq_sum fun l hl => by simp [hz l hl]

theorem H_eq_sum {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : H ρ L z = ∑ l ∈ S, weight ρ L l * ‖kappa L l‖ * ‖z l‖ := by
  unfold H
  exact tsum_eq_sum fun l hl => by simp [hz l hl]

theorem Q_eq_sum {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : Q ρ L z = ∑ l ∈ S, weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖ := by
  unfold Q
  exact tsum_eq_sum fun l hl => by simp [hz l hl]

/-- The finite weighted sequence. All weights are constant in physical time. -/
noncomputable def liftOn (S : Finset Mode) (ρ : ℝ) (L : Lengths) (z : Coeff) : Seq :=
  ∑ l ∈ S, lp.single 1 l (((weight ρ L l : ℝ) : ℂ) • z l)

theorem liftOn_apply (S : Finset Mode) (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    liftOn S ρ L z l = if l ∈ S then ((weight ρ L l : ℝ) : ℂ) • z l else 0 := by
  classical
  simp only [liftOn, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]

theorem ofSeq_liftOn {S : Finset Mode} {z : Coeff} (hz : OnCarrier S z)
    (ρ : ℝ) (L : Lengths) : ofSeq ρ L (liftOn S ρ L z) = z := by
  classical
  funext l
  change ((weight ρ L l : ℝ) : ℂ)⁻¹ • liftOn S ρ L z l = z l
  rw [liftOn_apply]
  by_cases inside : l ∈ S
  · rw [if_pos inside, smul_smul]
    have nonzero : ((weight ρ L l : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weight_pos ρ L l).ne'
    rw [inv_mul_cancel₀ nonzero, one_smul]
  · simp [inside, hz l inside]

theorem continuousOn_liftOn {S : Finset Mode} {ρ T : ℝ} {L : Lengths} {z : ℝ → Coeff}
    (coefficients : ∀ l ∈ S, ContinuousOn (fun t => z t l) (Icc 0 T)) :
    ContinuousOn (fun t => liftOn S ρ L (z t)) (Icc 0 T) := by
  classical
  unfold liftOn
  apply continuousOn_finsetSum
  intro l hl
  have weighted : ContinuousOn (fun t => ((weight ρ L l : ℝ) : ℂ) • z t l) (Icc 0 T) :=
    continuousOn_const.smul (coefficients l hl)
  simpa only [Function.comp_def, lp.singleContinuousLinearMap_apply] using
    (lp.singleContinuousLinearMap ℂ (fun _ : Mode => Vector) 1 l).continuous.comp_continuousOn
      weighted

/-- A finite continuous reference path, with its actual weighted sequence. -/
theorem pathIn {S : Finset Mode} {ρ T : ℝ} {L : Lengths} {z : ℝ → Coeff}
    (support : ∀ t ∈ Icc 0 T, OnCarrier S (z t))
    (coefficients : ∀ l ∈ S, ContinuousOn (fun t => z t l) (Icc 0 T)) :
    PathIn ρ L T z := by
  refine ⟨fun t => liftOn S ρ L (z t), continuousOn_liftOn coefficients, ?_⟩
  intro t ht
  exact (ofSeq_liftOn (support t ht) ρ L).symm

end Navier.Stokes3Analytic.Reference.FinitePath

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePath.pathIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePath.pathIn
