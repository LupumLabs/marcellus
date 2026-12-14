import Max.Arithmetic.BoxTransferWidth

namespace Max.BoxTransferWidthRegressions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open Max.BoxTransferAssembly Max.BoxTransferWidth

private theorem length_fits {n : Nat} (small : n ≤ 6) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]
    exact small.trans (by decide)
  · rw [bound, U64.max_eq]
    exact small.trans (by decide)

private def sharedFactor : Slice U16 :=
  ⟨[0#u16, 6#u16, 16#u16], length_fits (by decide)⟩

private theorem sharedFactor_ordered (i : Nat) (bound : i + 1 < sharedFactor.length) :
    tick sharedFactor i < tick sharedFactor (i + 1) := by
  change i + 1 < 3 at bound
  have atIndex : i = 0 ∨ i = 1 := by omega
  rcases atIndex with rfl | rfl <;> decide

theorem shared_factor_width : transfer.common_width sharedFactor = ok (some 30#u64) := by
  obtain ⟨multiple, run, value, _⟩ :=
    common_width_fits sharedFactor ⟨by decide, sharedFactor_ordered⟩
      (by rw [U64.max_eq]; decide)
  have word : multiple = 30#u64 := UScalar.eq_of_val_eq (value.trans (by decide))
  simpa only [word] using run

private def overflows : Slice U16 :=
  ⟨[0#u16, 10007#u16, 20016#u16, 30053#u16, 40092#u16, 50153#u16], length_fits (by decide)⟩

private theorem overflows_ordered (i : Nat) (bound : i + 1 < overflows.length) :
    tick overflows i < tick overflows (i + 1) := by
  change i + 1 < 6 at bound
  have atIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases atIndex with rfl | rfl | rfl | rfl | rfl <;> decide

theorem overflowing_width : widthLCM overflows = 101538353409718995449 ∧
    transfer.common_width overflows = ok none :=
  ⟨by decide, common_width_overflow overflows ⟨by decide, overflows_ordered⟩
    (by rw [U64.max_eq]; decide)⟩

end Max.BoxTransferWidthRegressions
