import Max.BackwardEuler.GuardFaceEulerWordCaptureDecode

/-! # The captured terminal energy and read checks -/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEulerWordSource.guard_face_euler_word
open Max.RemeshingQuadraticEnvelope.GuardFaceControls (model)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff checked_add_of_some checked_mul_of_some)
open scoped NNReal

set_option autoImplicit false

private theorem endpoint_values {x y : State} {i : Fin 3} {a c : I128}
    (h : endpoint_coordinates x y (slot i) = ok (a, c)) :
    a.val = crossInitial (numerator x.numerators) y.denominator.val i ∧
      c.val = crossTerminal (numerator y.numerators) x.denominator.val i := by
  simp only [endpoint_coordinates, index_three, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, initialRun, _, terminalRun, pair⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj pair)
  constructor
  · rw [mul_int initialRun]
    simp only [widen_i64, widen_u32, crossInitial, numerator]
  · rw [mul_int terminalRun]
    simp only [widen_i64, widen_u32, crossTerminal, numerator]

private theorem energy_term_value {x y : State} {i : Fin 3} {term : I128}
    (h : energy_loss_term x y (slot i) = ok (some term)) :
    term.val = energyTerm (numerator x.numerators) (numerator y.numerators)
      x.denominator.val y.denominator.val i := by
  unfold energy_loss_term at h
  obtain ⟨⟨_, _⟩, coordRun, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, diffRun, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, sumRun, h⟩ := bind_ok_iff.mp h
  obtain ⟨initialValue, terminalValue⟩ := endpoint_values coordRun
  rw [checked_mul_of_some (Result.ok.inj h), sub_int diffRun, add_int sumRun,
    initialValue, terminalValue, energyTerm]

private theorem terminal_integers {x y : State} {b : Ratio}
    (h : check_read x y b = ok (.Ok ())) :
    0 ≤ energyLoss (numerator x.numerators) (numerator y.numerators)
        x.denominator.val y.denominator.val ∧
      (readDifference (numerator x.numerators) (numerator y.numerators)
          x.denominator.val y.denominator.val)^2 * (b.denominator.val : ℤ)^2 ≤
        energyLoss (numerator x.numerators) (numerator y.numerators)
          x.denominator.val y.denominator.val * (b.numerator.val : ℤ)^2 := by
  simp only [check_read, lift, bind_tc_ok] at h
  obtain ⟨_ | first, firstRun, h⟩ := bind_ok_iff.mp h
  · cases h
  obtain ⟨_ | second, secondRun, h⟩ := bind_ok_iff.mp h
  · cases h
  obtain ⟨_ | third, thirdRun, h⟩ := bind_ok_iff.mp h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i planar planarRun
  split at h
  · cases h
  rename_i loss lossRun
  obtain ⟨nonnegative, h⟩ := passed_guard h
  obtain ⟨⟨_, _⟩, coordRun, h⟩ := bind_ok_iff.mp h
  obtain ⟨drift, driftRun, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  rename_i readSquare readRun
  obtain ⟨_, denominatorRun, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  rename_i left leftRun
  obtain ⟨_, numeratorRun, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  rename_i right rightRun
  obtain ⟨ordered, _⟩ := passed_guard h
  have lossValue : loss.val = energyLoss (numerator x.numerators) (numerator y.numerators)
      x.denominator.val y.denominator.val := by
    rw [checked_add_of_some lossRun, checked_add_of_some planarRun,
      energy_term_value (i := 0) firstRun, energy_term_value (i := 1) secondRun,
      energy_term_value (i := 2) thirdRun, energyLoss, Fin.sum_univ_three]
  have driftValue : drift.val = readDifference (numerator x.numerators) (numerator y.numerators)
      x.denominator.val y.denominator.val := by
    obtain ⟨initialValue, terminalValue⟩ := endpoint_values (i := 2) coordRun
    rw [sub_int driftRun, initialValue, terminalValue, readDifference]
  refine ⟨?_, ?_⟩
  · rw [← lossValue]
    simpa [IScalar.le_equiv] using le_of_not_gt nonnegative
  · have bound := le_of_not_gt ordered
    rw [IScalar.le_equiv, checked_mul_of_some leftRun, checked_mul_of_some rightRun,
      checked_mul_of_some readRun, mul_int denominatorRun, mul_int numeratorRun,
      driftValue, lossValue, widen_u32, widen_u32] at bound
    simpa only [pow_two] using bound

/-- A successful terminal comparison gives nonnegative energy loss and the
claimed read bound on the decoded endpoints. -/
theorem terminal_checked {x y : State} {b : Ratio}
    (hx : 0 < x.denominator.val) (hy : 0 < y.denominator.val) (hb : 0 < b.denominator.val)
    (h : check_read x y b = ok (.Ok ())) :
    0 ≤ ‖decodeState x‖^2 - ‖decodeState y‖^2 ∧
      |model.read (decodeState y).ofLp - model.read (decodeState x).ofLp| ≤
        (decodeRatio b : ℝ) * Real.sqrt (‖decodeState x‖^2 - ‖decodeState y‖^2) := by
  obtain ⟨loss, bound⟩ := terminal_integers h
  exact read_of_terminal _ _ _ _ _ _ hx hy hb loss bound

end Max.GuardFaceEulerWordCapture
