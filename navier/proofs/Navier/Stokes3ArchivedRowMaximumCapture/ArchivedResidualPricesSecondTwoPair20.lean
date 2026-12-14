import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk8
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20Chunk11

/-! Every catalogue output agrees with the complete original signed ordered fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (RawIndex secondRows)

set_option maxRecDepth 2048 in
private theorem coverage :
    (List.range 12).flatMap (fun j => keyChunk (j * 16) 16) = outputKeys := by
  decide +kernel

private theorem checked : ∀ j : Fin 12,
    (keyChunk (j.val * 16) 16).all (bucketCheck 2 0 buckets20) = true := by
  intro j
  fin_cases j
  · exact pair20_chunk0
  · exact pair20_chunk1
  · exact pair20_chunk2
  · exact pair20_chunk3
  · exact pair20_chunk4
  · exact pair20_chunk5
  · exact pair20_chunk6
  · exact pair20_chunk7
  · exact pair20_chunk8
  · exact pair20_chunk9
  · exact pair20_chunk10
  · exact pair20_chunk11

theorem pair20_complete {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket buckets20 m = readBucket (grouped secondRows 2 0 firstThreeKeep) m :=
  read_eq_of_chunks coverage checked inside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair20_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.pair20_complete
