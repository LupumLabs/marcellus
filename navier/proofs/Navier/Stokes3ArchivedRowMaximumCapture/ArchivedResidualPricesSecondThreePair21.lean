import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (RawIndex secondRows)
open SecondTwo (keyChunk bucketCheck outputKeys read_eq_of_chunks)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 2 1 buckets21) = true := by
  intro j
  fin_cases j
  · exact pair21_chunk0
  · exact pair21_chunk1
  · exact pair21_chunk2
  · exact pair21_chunk3
  · exact pair21_chunk4
  · exact pair21_chunk5
  · exact pair21_chunk6
  · exact pair21_chunk7
  · exact pair21_chunk8
  · exact pair21_chunk9
  · exact pair21_chunk10
  · exact pair21_chunk11

theorem pair21_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets21 m = readBucket (grouped secondRows 2 1 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.pair21_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.pair21_complete
