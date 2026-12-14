import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoIndex

/-! Each lightweight arithmetic field and row position agrees with the original archive. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (RawIndex secondRows)

set_option maxRecDepth 2048 in
theorem arithmeticRows_eq : arithmeticRows = secondRows.map lowerRow := by decide +kernel

private theorem find_arithmetic_eq (m : RawIndex) :
    Arithmetic.findByRef refsAt arithmeticRows m = (findOriginal m).map lowerRow := by
  rw [arithmeticRows_eq]
  unfold Arithmetic.findByRef findOriginal
  cases (refsAt m.1).find? (fun ref => decide (ref.1 = m)) <;>
    simp only [Option.bind_none, Option.bind_some, Option.map_none, List.getElem?_map]

theorem arithmetic_gather_eq (p q : Fin 4) (m : RawIndex) :
    Arithmetic.gather (Arithmetic.findByRef refsAt arithmeticRows) arithmeticRows p q m =
      gatherIndex secondRows p q m := by
  have same : Arithmetic.findByRef refsAt arithmeticRows =
      fun n => (findOriginal n).map lowerRow := funext find_arithmetic_eq
  rw [same, arithmeticRows_eq, gather_arithmetic_eq, gatherIndexWith_eq findOriginal_eq]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.arithmetic_gather_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.arithmetic_gather_eq
