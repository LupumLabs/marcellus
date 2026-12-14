import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesTwoData7

/-! The ordered concatenation prices all positive order-four modes. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedContinuation (first)

private def twoChunks : List TwoChunk :=
  [twoChunk0, twoChunk1, twoChunk2, twoChunk3, twoChunk4, twoChunk5, twoChunk6, twoChunk7]

private theorem two_chunks_valid {chunk : TwoChunk} (inside : chunk ∈ twoChunks) :
    chunk.Valid := by
  simp only [twoChunks, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact twoChunk0_valid
  · exact twoChunk1_valid
  · exact twoChunk2_valid
  · exact twoChunk3_valid
  · exact twoChunk4_valid
  · exact twoChunk5_valid
  · exact twoChunk6_valid
  · exact twoChunk7_valid

def twoPrices : List PriceWord := twoChunks.flatMap TwoChunk.prices

theorem two_prices_keys : twoPrices.map Prod.fst = positiveKeys 4 := by with_unfolding_all decide

theorem two_prices_nodup : (twoPrices.map Prod.fst).Nodup := by decide

theorem two_prices_total : (twoPrices.map Prod.snd).sum = 2842881806675521039938189 := by decide

theorem two_prices_row {entry : PriceWord} (inside : entry ∈ twoPrices.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 2
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  obtain ⟨chunk, member, priced⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp inside)
  rw [first_at, norm_smul, norm_character, one_mul]
  exact TwoChunk.entry_price (two_chunks_valid member) priced

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.two_prices_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.two_prices_row
