import Max.Arithmetic.FiniteReturnHistory
import Max.Arithmetic.FiniteReturnLumpingControls

/-! # Stationary and hidden-initialization controls for the finite-history bound -/

namespace Max.FiniteReturnLumping.Controls

open scoped BigOperators

/-- On the rare-flipping model the two-transition bound is attained. Replacing
the mean of squared row TVs by the square of their mean underestimates it. -/
theorem rare_history_second_moment :
    rarePersistent.historyTV 2 = 15 / 128 ∧
    2 * rarePersistent.meanSquaredRowTV = 15 / 128 ∧
    2 * (∑ i, rarePersistent.pi i * (rarePersistent.rowL1 i / 2))^2 = 225 / 8192 ∧
    (225 / 8192 : ℚ) < 15 / 128 := by
  constructor
  · exact (rarePersistent.historyTV_two_eq_tripleTV rarePersistent_balanced).trans rarePersistent_tripleTV
  · decide +kernel

private def startRare (i : Fin 4) : ℚ := if i = 1 then 1 else 0

/-- One calibrated transition is exact at stationarity. Concentrating on the
flipping state in the same registered model changes the first-pair law. -/
theorem rare_hidden_first_pair :
    rarePersistent.historyTV 1 = 0 ∧
    historyMass rarePersistent.P rarePersistent.block startRare 1 (1, 0, PUnit.unit) = 1 ∧
    historyMass rarePersistent.K id
      (fun a => ∑ i : Fin 4 with rarePersistent.block i = a, startRare i)
      1 (1, 0, PUnit.unit) = 1 / 16 := by
  exact ⟨rarePersistent.historyTV_one, by decide +kernel⟩

end Max.FiniteReturnLumping.Controls
