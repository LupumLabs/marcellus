import Max.Arithmetic.FiniteReturnCalibration

/-! Exact controls for the reversible return boundary, using the report's four-state order. -/

namespace Max.FiniteReturnLumping.Controls

private def blockOf (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

private theorem blockOf_surjective : Function.Surjective blockOf := by
  show ∀ b : Fin 2, ∃ i : Fin 4, blockOf i = b
  decide +kernel

private def uniform (_ : Fin 4) : ℚ := 1 / 4

private def nonreversibleP (i j : Fin 4) : ℚ :=
  if i.val % 2 = (blockOf j).val then 1 / 2 else 0

/-- The hidden bit becomes the next visible bit and is then reset to a fair bit. -/
def nonreversible : Model (Fin 4) (Fin 2) where
  P := nonreversibleP
  pi := uniform
  block := blockOf
  block_surjective := blockOf_surjective
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

theorem nonreversible_fails_balance : ¬ nonreversible.DetailedBalance := by
  intro h
  have h02 : nonreversible.pi 0 * nonreversible.P 0 2 ≠ nonreversible.pi 2 * nonreversible.P 2 0 :=
    by decide +kernel
  exact h02 (h 0 2)

theorem nonreversible_returnGap : nonreversible.returnGap = 0 := by decide +kernel

theorem nonreversible_rowDefect : nonreversible.rowDefect = 1 / 2 := by decide +kernel

theorem nonreversible_checkReturn : checkReturn nonreversible.P nonreversible.pi nonreversible.block =
    .invalidEvidence := by decide +kernel

theorem nonreversible_fails_lumpability : ¬ nonreversible.Lumpable := by
  intro h
  have hzero := nonreversible.rowDefect_eq_zero_iff_lumpable.mpr h
  rw [nonreversible_rowDefect] at hzero
  exact (by decide +kernel : (1 / 2 : ℚ) ≠ 0) hzero

private def exactP (i j : Fin 4) : ℚ := if blockOf i = blockOf j then 3 / 8 else 1 / 8

/-- The visible state flips with probability `1/4` while the hidden bit is refreshed. -/
def exactLumpable : Model (Fin 4) (Fin 2) where
  P := exactP
  pi := uniform
  block := blockOf
  block_surjective := blockOf_surjective
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

theorem exactLumpable_balanced : exactLumpable.DetailedBalance := by
  unfold Model.DetailedBalance
  decide +kernel

theorem exactLumpable_returnGap : exactLumpable.returnGap = 0 := by decide +kernel

theorem exactLumpable_is_lumpable : exactLumpable.Lumpable :=
  (exactLumpable.returnGap_eq_zero_iff_lumpable exactLumpable_balanced).mp exactLumpable_returnGap

theorem exactLumpable_checkReturn : checkReturn exactLumpable.P exactLumpable.pi exactLumpable.block =
    .certifiedLumpable := by decide +kernel

theorem zeroStationaryInput_invalid : checkReturn exactP (fun _ => 0) blockOf =
    .invalidEvidence := by decide +kernel

private def rarePi (i : Fin 4) : ℚ := if i.val % 2 = 0 then 15 / 32 else 1 / 32

private def rareNext (i : Fin 4) : Fin 4 := if i = 1 then 3 else if i = 3 then 1 else i

private def rareP (i j : Fin 4) : ℚ := if j = rareNext i then 1 else 0

/-- A reversible chain whose common hidden state stays and whose rare state flips. -/
def rarePersistent : Model (Fin 4) (Fin 2) where
  P := rareP
  pi := rarePi
  block := blockOf
  block_surjective := blockOf_surjective
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

theorem rarePersistent_balanced : rarePersistent.DetailedBalance := by
  unfold Model.DetailedBalance
  decide +kernel

theorem rarePersistent_exact_calibration : rarePersistent.K 0 1 = 1 / 16 ∧
    rarePersistent.fineReturn = 1 ∧ rarePersistent.coarseReturn = 113 / 128 := by decide +kernel

theorem rarePersistent_returnGap : rarePersistent.returnGap = 15 / 128 := by decide +kernel

theorem rarePersistent_tripleTV : rarePersistent.tripleTV = 15 / 128 :=
  (rarePersistent.tripleTV_eq_returnGap_binary rarePersistent_balanced).trans rarePersistent_returnGap

theorem rarePersistent_checkReturn : checkReturn rarePersistent.P rarePersistent.pi rarePersistent.block =
    .unresolved := by decide +kernel

end Max.FiniteReturnLumping.Controls
