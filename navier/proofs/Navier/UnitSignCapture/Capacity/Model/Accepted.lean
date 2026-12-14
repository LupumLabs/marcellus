import Navier.UnitSignCapture.Capacity.Model.Cover
import Navier.UnitSignCapture.Capacity.Dip
import Navier.UnitSignCapture.Capacity.Sharp

/-! Inputs the 128-bit kernel refused, accepted at the 35-limb word with the trivial
certificate under `Positive` (A4). `u^32 + (3u - 1)^2` (`dipSlice`) and `u^32 + (13u - 1)^2`
(`deepDipSlice`): the leaves are `splitCover (contains A) d Greedy.root`, the cells holding
`1 / A` in their interior split down to depth `d = 24` and `d = 60`, 25 and 61 leaves.
`hstar` (`hstarSlice`): the greedy cover, rejected cells split down to depth 43, 44 leaves.
`decide +kernel` checks `passL` on every leaf (`Model/Cover.lean`). -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

private theorem dip_list_length :
    ([1#i128, (-6)#i128, 9#i128] ++ List.replicate 29 0#i128 ++ [1#i128]).length = 33 := by
  simp

/-- `u^32 + (3u - 1)^2` as 33 `i128` words. -/
def dipSlice : Slice I128 :=
  ⟨[1#i128, (-6)#i128, 9#i128] ++ List.replicate 29 0#i128 ++ [1#i128], by
    rw [dip_list_length]
    scalar_tac⟩

theorem dipSlice_length : dipSlice.length = 33 := dip_list_length

theorem sliceCoef_dip (i : ℕ) : sliceCoef dipSlice i = dip i := by
  by_cases inside : i < 33
  · interval_cases i <;> rfl
  · rw [sliceCoef_ge _ (by rw [dipSlice_length]; omega)]
    unfold dip
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem dipSlice_positive (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ i : Fin dipSlice.val.length, ((dipSlice.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  change 0 < sliceValue dipSlice u
  rw [sliceValue_realPoly dipSlice (n := 32) dipSlice_length,
    show sliceCoef dipSlice = dip from funext sliceCoef_dip]
  exact dip_pos u hu.1

/-- `u^32 + (13u - 1)^2`, ascending. -/
def deepDip (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -26 else if i = 2 then 169 else if i = 32 then 1 else 0

private theorem deep_dip_list_length :
    ([1#i128, (-26)#i128, 169#i128] ++ List.replicate 29 0#i128 ++ [1#i128]).length = 33 := by
  simp

/-- `u^32 + (13u - 1)^2` as 33 `i128` words. -/
def deepDipSlice : Slice I128 :=
  ⟨[1#i128, (-26)#i128, 169#i128] ++ List.replicate 29 0#i128 ++ [1#i128], by
    rw [deep_dip_list_length]
    scalar_tac⟩

theorem deepDipSlice_length : deepDipSlice.length = 33 := deep_dip_list_length

theorem sliceCoef_deepDip (i : ℕ) : sliceCoef deepDipSlice i = deepDip i := by
  by_cases inside : i < 33
  · interval_cases i <;> rfl
  · rw [sliceCoef_ge _ (by rw [deepDipSlice_length]; omega)]
    unfold deepDip
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem realPoly_deepDip : realPoly deepDip 32 = X ^ 32 + (C (13 : ℝ) * X - 1) ^ 2 := by
  apply Polynomial.funext
  intro x
  rw [realPoly_eval]
  simp [Finset.sum_range_succ, deepDip]
  ring

theorem deepDipSlice_positive (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ i : Fin deepDipSlice.val.length, ((deepDipSlice.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  change 0 < sliceValue deepDipSlice u
  rw [sliceValue_realPoly deepDipSlice (n := 32) deepDipSlice_length,
    show sliceCoef deepDipSlice = deepDip from funext sliceCoef_deepDip, realPoly_deepDip]
  exact DepthLower.dipR_pos 32 13 hu.1 |>.trans_eq (by simp)

/-- `h*` as three `i128` words. -/
def hstarSlice : Slice I128 :=
  ⟨[1144740329983#i128, (-6140692638097)#i128, 8235078534391#i128], by scalar_tac⟩

theorem sliceCoef_hstar (i : ℕ) : sliceCoef hstarSlice i = hstar i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | big
  · rfl
  · rfl
  · rfl
  · rw [sliceCoef_ge _ (by simpa [hstarSlice] using big)]
    unfold hstar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem hstarSlice_positive (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ i : Fin hstarSlice.val.length, ((hstarSlice.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  change 0 < sliceValue hstarSlice u
  rw [sliceValue_realPoly hstarSlice (n := 2) rfl, show sliceCoef hstarSlice = hstar from
    funext sliceCoef_hstar]
  exact hstar_pos u

/-- A4. `verify_unit_sign .Positive dipSlice (unitCert dipSlice leaves)` returns
`Ok ⟨Positive, dipSlice⟩` for some `leaves`: `u^32 + (3u - 1)^2` is accepted. -/
theorem verify_dip_accepted : ∃ leaves : Slice kernel.DyadicLeaf,
    kernel.verify_unit_sign .Positive dipSlice (unitCert dipSlice leaves) =
      ok (.Ok ⟨.Positive, dipSlice⟩) :=
  verify_of_cover .Positive (by simp) dipSlice dip dipSlice_length (by norm_num) sliceCoef_dip
    dipSlice_positive (contains 3) (d := 24) (by decide +kernel) (by norm_num) (by decide +kernel)

/-- A4. `verify_unit_sign .Positive deepDipSlice (unitCert deepDipSlice leaves)` returns
`Ok ⟨Positive, deepDipSlice⟩` for some `leaves`: `u^32 + (13u - 1)^2` is accepted, with leaves
of depth 60. -/
theorem verify_deep_dip_accepted : ∃ leaves : Slice kernel.DyadicLeaf,
    kernel.verify_unit_sign .Positive deepDipSlice (unitCert deepDipSlice leaves) =
      ok (.Ok ⟨.Positive, deepDipSlice⟩) :=
  verify_of_cover .Positive (by simp) deepDipSlice deepDip deepDipSlice_length (by norm_num)
    sliceCoef_deepDip deepDipSlice_positive (contains 13) (d := 60) (by decide +kernel) le_rfl
    (by decide +kernel)

/-- `verify_unit_sign .Positive hstarSlice (unitCert hstarSlice leaves)` returns
`Ok ⟨Positive, hstarSlice⟩` for some `leaves`: the 128-bit kernel refused every certificate of
`hstar` whose factor had at most three coefficients. -/
theorem verify_hstar_accepted : ∃ leaves : Slice kernel.DyadicLeaf,
    kernel.verify_unit_sign .Positive hstarSlice (unitCert hstarSlice leaves) =
      ok (.Ok ⟨.Positive, hstarSlice⟩) :=
  verify_of_cover .Positive (by simp) hstarSlice hstar (n := 2) rfl (by norm_num)
    sliceCoef_hstar hstarSlice_positive (fun c => !passL hstar 2 c) (d := 43) (by decide +kernel)
    (by norm_num) (by decide +kernel)

end Navier.UnitSignCapture.Capacity
