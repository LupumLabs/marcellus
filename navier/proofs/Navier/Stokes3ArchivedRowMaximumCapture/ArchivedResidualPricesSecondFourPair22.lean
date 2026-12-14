import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (RawIndex secondRows)
open SecondTwo (keyChunk bucketCheck outputKeys read_eq_of_chunks)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 2 2 buckets22) = true := by
  intro j
  fin_cases j
  · exact pair22_chunk0
  · exact pair22_chunk1
  · exact pair22_chunk2
  · exact pair22_chunk3
  · exact pair22_chunk4
  · exact pair22_chunk5
  · exact pair22_chunk6
  · exact pair22_chunk7
  · exact pair22_chunk8
  · exact pair22_chunk9
  · exact pair22_chunk10
  · exact pair22_chunk11

theorem pair22_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets22 m = readBucket (grouped secondRows 2 2 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour.pair22_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour.pair22_complete
