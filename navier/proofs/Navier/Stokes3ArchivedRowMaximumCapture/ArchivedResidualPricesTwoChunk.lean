import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesKernel

/-! A degree-two output chunk checks every original ordered pair feeding its price keys. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open ArchivedCorrection (RawIndex firstRows)

structure TwoChunk where
  prices : List PriceWord
  pair02 : List Tagged
  pair11 : List Tagged
  pair20 : List Tagged

def TwoChunk.selects (chunk : TwoChunk) (m : RawIndex) : Bool :=
  decide (m ∈ chunk.prices.map Prod.fst)

def TwoChunk.tables (chunk : TwoChunk) (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 2 then chunk.pair02
  else if p = 1 ∧ q = 1 then chunk.pair11
  else if p = 2 ∧ q = 0 then chunk.pair20
  else grouped firstRows p q chunk.selects

structure TwoChunk.Valid (chunk : TwoChunk) : Prop where
  buckets02 : grouped firstRows 0 2 chunk.selects = chunk.pair02
  buckets11 : grouped firstRows 1 1 chunk.selects = chunk.pair11
  buckets20 : grouped firstRows 2 0 chunk.selects = chunk.pair20
  prices : chunk.prices.all (priceChecks firstRows chunk.tables 2) = true

private theorem TwoChunk.tables_sound {chunk : TwoChunk} (valid : chunk.Valid) (p q : Fin 4) :
    chunk.tables p q = grouped firstRows p q chunk.selects := by
  by_cases h02 : p = 0 ∧ q = 2
  · rw [h02.1, h02.2, TwoChunk.tables, if_pos ⟨rfl, rfl⟩, valid.buckets02]
  by_cases h11 : p = 1 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simp [TwoChunk.tables, valid.buckets11]
  by_cases h20 : p = 2 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h20
    simp [TwoChunk.tables, valid.buckets20]
  simp [TwoChunk.tables, h02, h11, h20]

theorem TwoChunk.entry_price {chunk : TwoChunk} (valid : chunk.Valid)
    {entry : PriceWord} (inside : entry ∈ chunk.prices) :
    ‖Navier.Stokes3Analytic.Reference.Residual.complexVector
      (evaluate firstRows 2 entry.1.mode).value‖ ≤ (q80 entry.2 : ℝ) := by
  have includes : chunk.selects entry.1 = true :=
    decide_eq_true (List.mem_map.mpr ⟨entry, inside, rfl⟩)
  exact checked_price ArchivedCaps.first_nodup_keys chunk.selects (TwoChunk.tables_sound valid) includes
    (List.all_eq_true.mp valid.prices entry inside)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.TwoChunk.entry_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.TwoChunk.entry_price
