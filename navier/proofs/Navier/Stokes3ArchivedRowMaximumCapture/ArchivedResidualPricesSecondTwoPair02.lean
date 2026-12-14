import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (RawIndex secondRows)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 0 2 buckets02) = true := by
  intro j
  fin_cases j
  · exact pair02_chunk0
  · exact pair02_chunk1
  · exact pair02_chunk2
  · exact pair02_chunk3
  · exact pair02_chunk4
  · exact pair02_chunk5
  · exact pair02_chunk6
  · exact pair02_chunk7
  · exact pair02_chunk8
  · exact pair02_chunk9
  · exact pair02_chunk10
  · exact pair02_chunk11

theorem pair02_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets02 m = readBucket (grouped secondRows 0 2 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair02_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair02_complete
