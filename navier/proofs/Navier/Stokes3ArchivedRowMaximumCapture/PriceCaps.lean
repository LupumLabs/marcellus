import Navier.Stokes3ArchivedRowMaximumCapture.HitCount
import Navier.Stokes3MixedCoreCapture.PriceWords

/-! Exact positive guard of all original directed Q40 price words. -/

namespace NavierStokes3ArchivedRowMaximumCapture

set_option autoImplicit false

/-- The admitted source-word formula at the original box rank. -/
def mixedWordAtRank (rank : Nat) : Int :=
  let k : Int := rank
  Navier.MixedCorePriceWords.mixedWord (k / 589 - 6, k / 31 % 19 - 9, k % 31 - 15)

private def priceOK (k : Nat) : Bool :=
  if slotHit k then decide (100 * mixedWordAtRank k < 46 * 2 ^ 40) else true

private def checkedBlock (start length : Nat) : Prop :=
  (List.range' start length).all priceOK = true

section

set_option maxRecDepth 4096

-- All original ranks in each X slice. The 584 retained ranks check the exact integer price.
private theorem checked_0 : checkedBlock 0 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_1 : checkedBlock 589 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_2 : checkedBlock 1178 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_3 : checkedBlock 1767 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_4 : checkedBlock 2356 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_5 : checkedBlock 2945 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_6 : checkedBlock 3534 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_7 : checkedBlock 4123 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_8 : checkedBlock 4712 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_9 : checkedBlock 5301 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_10 : checkedBlock 5890 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_11 : checkedBlock 6479 589 := by
  unfold checkedBlock
  decide +kernel
private theorem checked_12 : checkedBlock 7068 589 := by
  unfold checkedBlock
  decide +kernel

end

attribute [local irreducible] checkedBlock

private theorem join_blocks (start rest : Nat) (first : checkedBlock start 589)
    (last : checkedBlock (start + 589) rest) :
    checkedBlock start (589 + rest) := by
  unfold checkedBlock at first last ⊢
  rw [← List.range'_append_1 (s := start) (m := 589) (n := rest), List.all_append, first, last]
  rfl

private theorem checked_range {n : Nat} (checked : checkedBlock 0 n) :
    (List.range n).all priceOK = true := by
  rw [List.range_eq_range']
  unfold checkedBlock at checked
  exact checked

private theorem checked_from_11 : checkedBlock 6479 1178 :=
  join_blocks 6479 589 checked_11 checked_12
private theorem checked_from_10 : checkedBlock 5890 1767 :=
  join_blocks 5890 1178 checked_10 checked_from_11
private theorem checked_from_9 : checkedBlock 5301 2356 :=
  join_blocks 5301 1767 checked_9 checked_from_10
private theorem checked_from_8 : checkedBlock 4712 2945 :=
  join_blocks 4712 2356 checked_8 checked_from_9
private theorem checked_from_7 : checkedBlock 4123 3534 :=
  join_blocks 4123 2945 checked_7 checked_from_8
private theorem checked_from_6 : checkedBlock 3534 4123 :=
  join_blocks 3534 3534 checked_6 checked_from_7
private theorem checked_from_5 : checkedBlock 2945 4712 :=
  join_blocks 2945 4123 checked_5 checked_from_6
private theorem checked_from_4 : checkedBlock 2356 5301 :=
  join_blocks 2356 4712 checked_4 checked_from_5
private theorem checked_from_3 : checkedBlock 1767 5890 :=
  join_blocks 1767 5301 checked_3 checked_from_4
private theorem checked_from_2 : checkedBlock 1178 6479 :=
  join_blocks 1178 5890 checked_2 checked_from_3
private theorem checked_from_1 : checkedBlock 589 7068 :=
  join_blocks 589 6479 checked_1 checked_from_2
private theorem checked_from_0 : checkedBlock 0 7657 :=
  join_blocks 0 7068 checked_0 checked_from_1

/-- Every retained rank satisfies the exact strict emitted price threshold. -/
theorem price_cap_at_rank (k : Nat) (inside : k < 7657) (retained : slotHit k = true) :
    100 * mixedWordAtRank k < 46 * 2 ^ 40 := by
  have accepted : priceOK k = true :=
    List.all_eq_true.mp (checked_range checked_from_0) k (List.mem_range.mpr inside)
  unfold priceOK at accepted
  rw [if_pos retained] at accepted
  exact of_decide_eq_true accepted

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.price_cap_at_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.price_cap_at_rank
