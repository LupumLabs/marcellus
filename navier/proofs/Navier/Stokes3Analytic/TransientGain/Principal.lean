import Navier.Stokes3Analytic.TransientGain.FourierWitness
import Navier.Stokes3Analytic.TransientGain.OnsetBudget
import Navier.Stokes3Analytic.TransientGain.Sensitivity

/-! Sharper cutoff-48 onset bounds from the source-backed Q48 products.

The Aeneas viscosity-producer and Grid3 captures generate some of the same
instance names. Import this entry point in the viscosity-producer environment. -/

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient Wiener norm of the discrepancy from the archived trial equilibrium. -/
def baseDifferenceA0 (exactBase : Mode → RealRow) (trial : Mode → RationalRow) : ℝ :=
  ∑' l, ‖complexRow (exactBase l - rowReal (trial l))‖

/-- The Wiener norm attachment is to the same rounded trial used in the finite sum. -/
structure ExactBaseAttachment (exactBase : Mode → RealRow) (trial : Mode → RationalRow) : Prop where
  trialRows : OnWitnessDifferences trial
  summable_discrepancy : Summable fun l => ‖complexRow (exactBase l - rowReal (trial l))‖
  a0_le : baseDifferenceA0 exactBase trial ≤ equilibriumA0Cap

/-- Use the report's cutoff-48 residual and weighted gradient sum bounds in the
supplied equilibrium attachment. -/
theorem ExactBaseAttachment.of_cutoff48_residual {exactBase : Mode → RealRow}
    {trial : Mode → RationalRow} {ρ H₀ : ℝ} (htrial : OnWitnessDifferences trial)
    (hsum : Summable fun l => ‖complexRow (exactBase l - rowReal (trial l))‖)
    (hρ : 0 ≤ ρ) (hρcap : ρ ≤ 42440359757213960540 / 10 ^ 30)
    (hH₀cap : H₀ ≤ 49176458755907721293318754 / 10 ^ 25)
    (hattach : baseDifferenceA0 exactBase trial ≤ 100 * (1 + 112 * (67 / 60) + 8 * H₀) * ρ) :
    ExactBaseAttachment exactBase trial :=
  ⟨htrial, hsum, equilibriumA0Cap_of_attachment hρ hρcap hH₀cap hattach⟩

private theorem abs_component_le_complexRow_norm (r : RealRow) (j : Fin 3) :
    |r j| ≤ ‖complexRow r‖ := by
  simpa only [complexRow, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs] using
    PiLp.norm_apply_le (complexRow r) j

theorem ExactBaseAttachment.form_error {exactBase : Mode → RealRow} {trial : Mode → RationalRow}
    (attach : ExactBaseAttachment exactBase trial) :
    |sparseForm exactBase - trialForm trial| ≤ equilibriumA0Cap / 4 := by
  let bound (l : Mode) := ‖complexRow (exactBase l - rowReal (trial l))‖
  calc
    |sparseForm exactBase - trialForm trial| ≤ (1 / 4 : ℝ) * baseDifferenceA0 exactBase trial :=
      sparseForm_error_of_component exactBase (fun l => rowReal (trial l)) bound
        attach.summable_discrepancy (fun _ => norm_nonneg _)
        (fun l j => abs_component_le_complexRow_norm (exactBase l - rowReal (trial l)) j)
    _ ≤ (1 / 4 : ℝ) * equilibriumA0Cap :=
      mul_le_mul_of_nonneg_left attach.a0_le (by norm_num)
    _ = equilibriumA0Cap / 4 := by ring

theorem sevenMode_form_margin {flow : StrongEvolution E} {exactBase : Mode → RealRow}
    {trial : Mode → RationalRow} (R : PositiveFibreRealization flow exactBase)
    (attach : ExactBaseAttachment exactBase trial) (w : flow.domain)
    (hw : R.coefficients w = witnessFourier) :
    (0.0878641 : ℝ) * ‖(w : E)‖ ^ 2 < 2 * (inner ℂ (w : E) (flow.generator w)).re := by
  rw [R.witness_norm_sq w hw, R.witness_form w hw]
  exact exact_form_margin_of_quarter_A0 attach.trialRows attach.form_error

/-- This exact selected Fourier state has a strictly positive normalized derivative. -/
theorem sevenMode_energyDerivative {flow : StrongEvolution E} {exactBase : Mode → RealRow}
    {trial : Mode → RationalRow} (R : PositiveFibreRealization flow exactBase)
    (attach : ExactBaseAttachment exactBase trial) (w : flow.domain)
    (hw : R.coefficients w = witnessFourier) :
    (0.0878641 : ℝ) < 2 * (inner ℂ (w : E) (flow.generator w)).re / ‖(w : E)‖ ^ 2 ∧
    HasDerivWithinAt (fun t => energyRatio (flow.evolve t w) (w : E))
      (2 * (inner ℂ (w : E) (flow.generator w)).re / ‖(w : E)‖ ^ 2) (Ici (0 : ℝ)) 0 := by
  have hn : 0 < ‖(w : E)‖ ^ 2 := by simpa only [R.witness_norm_sq w hw] using witnessNormSq_pos
  exact ⟨(lt_div_iff₀ hn).mpr (sevenMode_form_margin R attach w hw),
    energyRatio_hasDerivWithinAt (flow.initial w) (flow.strong w)⟩

private theorem sevenMode_positiveForm {flow : StrongEvolution E} {exactBase : Mode → RealRow}
    {trial : Mode → RationalRow} (R : PositiveFibreRealization flow exactBase)
    (attach : ExactBaseAttachment exactBase trial) :
    ∃ w : flow.domain, R.coefficients w = witnessFourier ∧ (w : E) ≠ 0 ∧
      0 < (inner ℂ (w : E) (flow.generator w)).re := by
  obtain ⟨w, hw⟩ := R.witness_exists
  have hn : 0 < ‖(w : E)‖ ^ 2 := by simpa only [R.witness_norm_sq w hw] using witnessNormSq_pos
  have hnonzero : (w : E) ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hmargin := sevenMode_form_margin R attach w hw
  have hpositive := lt_of_le_of_lt (mul_nonneg (by norm_num) hn.le) hmargin
  exact ⟨w, hw, hnonzero, pos_of_mul_pos_right hpositive (by norm_num)⟩

/-- Gain above one occurs in the positive fibre within every positive physical horizon. -/
theorem sevenMode_onset {flow : StrongEvolution E} {exactBase : Mode → RealRow}
    {trial : Mode → RationalRow} (R : PositiveFibreRealization flow exactBase)
    (attach : ExactBaseAttachment exactBase trial) :
    ∃ w : flow.domain, R.coefficients w = witnessFourier ∧ (w : E) ≠ 0 ∧
      ∀ T > 0, ∃ t ∈ Ioo 0 T, 1 < energyRatio (flow.evolve t w) (w : E) := by
  obtain ⟨w, hw, hne, hform⟩ := sevenMode_positiveForm R attach
  exact ⟨w, hw, hne, fun _ hT =>
    exists_energyRatio_gt_one hne (flow.initial w) (flow.strong w) hform hT⟩

/-- Under physical conjugacy and orthogonal isometric synthesis, the same time works
for both Bloch sectors and for their real repeated-domain perturbation. -/
theorem sevenMode_paired_onset
    {EMinus F : Type*} [NormedAddCommGroup EMinus] [InnerProductSpace ℂ EMinus]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {flowPlus : StrongEvolution E} {exactBase : Mode → RealRow} {trial : Mode → RationalRow}
    (R : PositiveFibreRealization flowPlus exactBase) (attach : ExactBaseAttachment exactBase trial)
    (flowMinus : StrongEvolution EMinus) (C : E ≃ₛₗᵢ[starRingEnd ℂ] EMinus)
    (hconj : ∀ t, 0 ≤ t → ∀ z, flowMinus.evolve t (C z) = C (flowPlus.evolve t z))
    (plus : E →ₗᵢ[ℂ] F) (minus : EMinus →ₗᵢ[ℂ] F)
    (horth : ∀ x y, inner ℂ (plus x) (minus y) = 0)
    (K : F ≃ₛₗᵢ[starRingEnd ℂ] F) (hK : Function.Involutive K)
    (hexchange : ∀ z, K (plus z) = minus (C z)) :
    ∃ w : flowPlus.domain, R.coefficients w = witnessFourier ∧ (w : E) ≠ 0 ∧
      K (physicalPair plus minus C (w : E)) = physicalPair plus minus C (w : E) ∧
      (0.0878641 : ℝ) < 2 * (inner ℂ (w : E) (flowPlus.generator w)).re / ‖(w : E)‖ ^ 2 ∧
      HasDerivWithinAt
        (fun t => energyRatio (physicalPair plus minus C (flowPlus.evolve t w))
          (physicalPair plus minus C (w : E)))
        (2 * (inner ℂ (w : E) (flowPlus.generator w)).re / ‖(w : E)‖ ^ 2) (Ici (0 : ℝ)) 0 ∧
      ∀ T > 0, ∃ t ∈ Ioo 0 T,
        K (physicalPair plus minus C (flowPlus.evolve t w)) =
          physicalPair plus minus C (flowPlus.evolve t w) ∧
        1 < energyRatio (flowPlus.evolve t w) (w : E) ∧
        1 < energyRatio (flowMinus.evolve t (C w)) (C w) ∧
        1 < energyRatio (physicalPair plus minus C (flowPlus.evolve t w))
          (physicalPair plus minus C (w : E)) := by
  obtain ⟨w, hw, hne, hform⟩ := sevenMode_positiveForm R attach
  refine ⟨w, hw, hne, physicalPair_conj_fixed plus minus C K hK hexchange w,
    (sevenMode_energyDerivative R attach w hw).1,
    physicalPair_energyRatio_hasDerivWithinAt plus minus C horth (flowPlus.initial w)
      (flowPlus.strong w), ?_⟩
  intro T hT
  obtain ⟨t, ht, hgain⟩ :=
    StrongEvolution.exists_paired_gain plus minus C flowPlus flowMinus horth hconj w hne hform hT
  exact ⟨t, ht, physicalPair_conj_fixed plus minus C K hK hexchange _, hgain⟩

end

end Navier.Stokes3Analytic.TransientGain
