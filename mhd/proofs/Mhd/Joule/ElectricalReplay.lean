import Mhd.Joule.JouleCertificate
import Mathlib.Tactic.Abel

namespace Mhd.ElectricalReplay

open Matrix JouleCertificate

variable {cell current : Type*} [Fintype cell] [Fintype current]
  {D : Matrix cell current ℚ} {H HWords : Matrix current current ℚ}
  {g gWords j jWords replay stored voltage : current → ℚ} {φ φWords ψ : cell → ℚ}

/-- A coefficient change can be treated as an additional source evaluated at the replay equilibrium. -/
theorem transport_resistance (words : IsEquilibrium D HWords gWords jWords φWords) :
    IsEquilibrium D H (gWords + (H - HWords) *ᵥ jWords) jWords φWords := by
  refine ⟨?_, words.charge⟩
  calc
    H *ᵥ jWords = (Dᵀ *ᵥ φWords + gWords) + (H *ᵥ jWords - HWords *ᵥ jWords) := by
      rw [← words.constitutive]
      abel
    _ = _ := by rw [sub_mulVec]; abel

theorem equilibrium_difference (first : IsEquilibrium D H gWords jWords φWords)
    (second : IsEquilibrium D H g j φ) :
    IsEquilibrium D H (gWords - g) (jWords - j) (φWords - φ) := by
  refine ⟨?_, by simp [mulVec_sub, first.charge, second.charge]⟩
  simp only [mulVec_sub, first.constitutive, second.constitutive]
  abel

/-- A voltage representative bounds the difference of the two charge-free responses. -/
theorem response_error_le (words : IsEquilibrium D HWords gWords jWords φWords)
    (target : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x)
    (represents : H *ᵥ voltage = (gWords - g) + (H - HWords) *ᵥ jWords) :
    heat H (jWords - j) ≤ heat H voltage := by
  apply heat_le_upper (equilibrium_difference (transport_resistance words) target)
    symmetric positive (ψ := 0)
  rw [mulVec_zero, zero_add, represents]
  abel

private theorem sum_error_le (positive : ∀ ⦃x : current → ℚ⦄, x ≠ 0 → 0 < heat H x)
    (x y z : current → ℚ) :
    heat H (x + y + z) ≤ 3 * (heat H x + heat H y + heat H z) := by
  have identity : 3 * (heat H x + heat H y + heat H z) - heat H (x + y + z) =
      heat H (x - y) + heat H (y - z) + heat H (z - x) := by
    simp only [heat, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  apply sub_nonneg.mp
  rw [identity]
  exact add_nonneg (add_nonneg (heat_nonneg positive _) (heat_nonneg positive _))
    (heat_nonneg positive _)

/-- Squared same-resistance bridge with separate storage, replay and reference errors. -/
theorem stored_current_bound (words : IsEquilibrium D H gWords jWords φWords)
    (target : IsEquilibrium D H g j φ) (symmetric : H.IsSymm)
    (positive : ∀ ⦃x⦄, x ≠ 0 → 0 < heat H x)
    (replayLaw : H *ᵥ replay = Dᵀ *ᵥ ψ + gWords)
    (voltageLaw : H *ᵥ voltage = gWords - g) :
    heat H (stored - j) ≤
      3 * (heat H (stored - replay) + (heat H replay - heat H jWords) + heat H voltage) := by
  have voltageSource : H *ᵥ voltage = (gWords - g) + (H - H) *ᵥ jWords := by
    simpa only [sub_self, zero_mulVec, add_zero] using voltageLaw
  have voltageBound : heat H (jWords - j) ≤ heat H voltage :=
    response_error_le words target symmetric positive voltageSource
  have replayGap := upper_gap words symmetric replayLaw
  have difference : stored - j = (stored - replay) + (replay - jWords) + (jWords - j) := by
    abel
  calc
    heat H (stored - j) = heat H ((stored - replay) + (replay - jWords) + (jWords - j)) :=
      congrArg (heat H) difference
    _ ≤ 3 * (heat H (stored - replay) + heat H (replay - jWords) + heat H (jWords - j)) :=
      sum_error_le positive _ _ _
    _ = 3 * (heat H (stored - replay) + (heat H replay - heat H jWords) + heat H (jWords - j)) := by
      rw [replayGap]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right voltageBound (heat H (stored - replay) + (heat H replay - heat H jWords)))
      (by norm_num)

section Counterexamples

private def scalarMatrix (x : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => x

private def scalarField (x : ℚ) : Fin 1 → ℚ := fun _ => x

/-- An exact replay can have zero gap at a voltage different from the target voltage. -/
theorem zero_replay_gap_with_wrong_voltage :
    IsEquilibrium (0 : Matrix (Fin 1) (Fin 1) ℚ) (scalarMatrix 1)
      (scalarField 0) (scalarField 0) 0 ∧
    IsEquilibrium (0 : Matrix (Fin 1) (Fin 1) ℚ) (scalarMatrix 1)
      (scalarField 1) (scalarField 1) 0 ∧
    heat (scalarMatrix 1) (scalarField 0) - heat (scalarMatrix 1) (scalarField 0) = 0 ∧
    heat (scalarMatrix 1) (scalarField 0 - scalarField 1) = 1 := by
  constructor
  · constructor <;> ext i <;> norm_num [scalarMatrix, scalarField, Matrix.mulVec, dotProduct]
  constructor
  · constructor <;> ext i <;> norm_num [scalarMatrix, scalarField, Matrix.mulVec, dotProduct]
  · norm_num [heat, scalarMatrix, scalarField, Matrix.mulVec, dotProduct, Pi.sub_apply]

/-- Matching voltage leaves an error when replay and reference resistances differ. -/
theorem zero_replay_gap_with_wrong_resistance :
    IsEquilibrium (0 : Matrix (Fin 1) (Fin 1) ℚ) (scalarMatrix 1)
      (scalarField 1) (scalarField 1) 0 ∧
    IsEquilibrium (0 : Matrix (Fin 1) (Fin 1) ℚ) (scalarMatrix 2)
      (scalarField 1) (scalarField (1 / 2)) 0 ∧
    heat (scalarMatrix 1) (scalarField 1) - heat (scalarMatrix 1) (scalarField 1) = 0 ∧
    heat (scalarMatrix 2) (scalarField 1 - scalarField (1 / 2)) = 1 / 2 := by
  constructor
  · constructor <;> ext i <;> norm_num [scalarMatrix, scalarField, Matrix.mulVec, dotProduct]
  constructor
  · constructor <;> ext i <;> norm_num [scalarMatrix, scalarField, Matrix.mulVec, dotProduct]
  · norm_num [heat, scalarMatrix, scalarField, Matrix.mulVec, dotProduct, Pi.sub_apply]

end Counterexamples

/-- info: 'Mhd.ElectricalReplay.response_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_error_le

/-- info: 'Mhd.ElectricalReplay.stored_current_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stored_current_bound

/-- info: 'Mhd.ElectricalReplay.zero_replay_gap_with_wrong_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_replay_gap_with_wrong_resistance

end Mhd.ElectricalReplay
