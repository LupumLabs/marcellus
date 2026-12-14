import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (RawIndex secondRows)
open SecondTwo (keyChunk bucketCheck outputKeys read_eq_of_chunks)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 1 2 buckets12) = true := by
  intro j
  fin_cases j
  · exact pair12_chunk0
  · exact pair12_chunk1
  · exact pair12_chunk2
  · exact pair12_chunk3
  · exact pair12_chunk4
  · exact pair12_chunk5
  · exact pair12_chunk6
  · exact pair12_chunk7
  · exact pair12_chunk8
  · exact pair12_chunk9
  · exact pair12_chunk10
  · exact pair12_chunk11

theorem pair12_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets12 m = readBucket (grouped secondRows 1 2 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.pair12_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.pair12_complete
