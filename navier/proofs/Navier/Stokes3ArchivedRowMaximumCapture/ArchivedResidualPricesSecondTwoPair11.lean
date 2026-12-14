import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (RawIndex secondRows)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 1 1 buckets11) = true := by
  intro j
  fin_cases j
  · exact pair11_chunk0
  · exact pair11_chunk1
  · exact pair11_chunk2
  · exact pair11_chunk3
  · exact pair11_chunk4
  · exact pair11_chunk5
  · exact pair11_chunk6
  · exact pair11_chunk7
  · exact pair11_chunk8
  · exact pair11_chunk9
  · exact pair11_chunk10
  · exact pair11_chunk11

theorem pair11_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets11 m = readBucket (grouped secondRows 1 1 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair11_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair11_complete
