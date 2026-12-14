import Max.BackwardEuler.BathReturnCalibration

/-! # Four-port control for the bath return

The first exterior input is a coherent unit pulse and the initial bath is at
rest. Full return keeps both outgoing arms coherent at the second scattering.
Terminating one arm isolates the signed return and its power.
-/

namespace Max.BathReturnCalibrationRegressions

open Matrix BathReturnCalibration
open TwoBathCovariance (Block Full Mode actualEmission)
set_option autoImplicit false

/-- A rational two-channel lossless splitter in the existing four-port model. -/
def splitter : Full ℚ := fromBlocks !![3/5, 0; 0, 3/5] !![4/5, 0; 0, 4/5]
  !![4/5, 0; 0, 4/5] !![-3/5, 0; 0, -3/5]

def flipFirst : Mode → Bool := ![true, false]
def reversedInput : Full ℚ := prepare splitter (signs flipFirst)

theorem splitter_lossless : splitter.transpose * splitter = 1 := by decide +kernel

theorem reversal_lossless : reversedInput.transpose * reversedInput = 1 :=
  prepare_signs_lossless splitter flipFirst splitter_lossless

theorem calibrated : SameFresh splitter reversedInput :=
  (sameFresh_iff ..).mpr ⟨flipFirst, rfl⟩

theorem registered_emission :
    (∀ i j, reversedInput i (.inl j) = splitter i (.inl j)) ∧
    actualEmission reversedInput 1 3 = actualEmission splitter 1 3 := by
  exact (exterior_receipt_iff splitter reversedInput 1 3 splitter_lossless reversal_lossless
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)).mpr calibrated

theorem reciprocity_boundary :
    splitter.transpose = splitter ∧ reversedInput.transpose ≠ reversedInput := by decide +kernel

/-- Start with exterior input (1, 0) and zero bath input. Both outgoing arms
are coherently returned by the identity between the two passes. -/
theorem different_echoes :
    echo splitter 1 2 = (1 : Block ℚ) ∧
    echo reversedInput 1 2 = !![-7/25, 0; 0, 1] ∧
    pulsePower (echo splitter 1 2) 0 = 1 ∧
    pulsePower (echo reversedInput 1 2) 0 = 49/625 := by
  simp only [← twoPass_identity_eq_second_echo]
  decide +kernel

/-- With the direct exterior arm terminated, the retained bath sign still
changes the signed pulse but both devices give the same exterior power. -/
theorem direct_arm_terminated :
    twoPass splitter 0 1 0 0 = 16/25 ∧ twoPass reversedInput 0 1 0 0 = -(16/25) ∧
    pulsePower (twoPass splitter 0 1) 0 = pulsePower (twoPass reversedInput 0 1) 0 := by
  decide +kernel

theorem aligned_wire_forever (n : ℕ) : echo reversedInput (signs flipFirst) n = echo splitter 1 n := by
  unfold echo reversedInput
  rw [prepare_assoc, signs_square]

/-- The same model calibration can straddle a strict exterior-power cut at
the coherent second pass. -/
theorem fresh_power_cut_fails :
    ¬ ∀ U V : Full ℚ, U.transpose*U=1 → V.transpose*V=1 → SameFresh U V →
      ((1/2 : ℚ) < pulsePower (echo U 1 2) 0 ↔
       (1/2 : ℚ) < pulsePower (echo V 1 2) 0) := by
  intro predicts
  have verdict := predicts splitter reversedInput splitter_lossless reversal_lossless calibrated
  rw [different_echoes.2.2.1, different_echoes.2.2.2] at verdict
  norm_num at verdict

/-- A pulse on both exterior channels excites both baths. Its one second-pass
signed exterior vector resolves the two unknown incoming signs. -/
theorem one_reference_resolves_both (s t : Mode → Bool) :
    (echo (prepare splitter (signs s)) 1 2).mulVec ![5/4, 5/4] =
      (echo (prepare splitter (signs t)) 1 2).mulVec ![5/4, 5/4] ↔ s=t := by
  let D : Block ℚ := !![5/4, 0; 0, 5/4]
  have input : D.mulVec (fun _ => (1 : ℚ)) = ![5/4, 5/4] := by decide +kernel
  simpa only [input] using
    reference_pulse_identifies splitter D D (by decide +kernel) (by decide +kernel) s t

/-- The calibrated sign class specifies the matching bath wire uniquely. -/
theorem second_echo_checks_wire (R S : Block ℚ) :
    echo reversedInput S 2 = echo splitter R 2 ↔ S = signs flipFirst * R := by
  let D : Block ℚ := !![5/4, 0; 0, 5/4]
  exact second_echo_sign_wire_iff splitter flipFirst R S D D (by decide +kernel) (by decide +kernel)

/-- Zero preparation erases the bath wire in the algebraic echo model. -/
theorem zero_preparation_hides_wire (S : Block ℚ) :
    ∀ n, echo (prepare splitter 0) S n = echo splitter 0 n := by
  let D : Block ℚ := !![5/4, 0; 0, 5/4]
  exact (all_echoes_iff splitter 0 0 S D D (by decide +kernel) (by decide +kernel)).mpr (zero_mul S)

end Max.BathReturnCalibrationRegressions
