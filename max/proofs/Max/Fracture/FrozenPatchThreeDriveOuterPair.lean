import Max.Fracture.FrozenPatchThreeDrive
import Mathlib.Data.Rat.Sqrt

/-! # Exact middle-node search at a fixed outer pair -/

namespace Max.FrozenPatchThreeDrive

open Max.FrozenPatchRationalHeatWitness

set_option autoImplicit false

/-- The two outer nodes of a potential physical triple. The negative
weight numerator makes the middle-node equation genuinely quadratic. -/
structure OuterPair where
  left : ℚ
  right : ℚ
  lower : -1 ≤ left
  upper : right ≤ 1
  ordered : left < right
  leading_neg : weightNumerator left right < 0

namespace OuterPair

def leading (p : OuterPair) : ℚ := weightNumerator p.left p.right

def linear (p : OuterPair) : ℚ := p.leading * (p.left + p.right)

def constant (p : OuterPair) (target : ℚ) : ℚ :=
  quartic p.left 0 p.right - (29 / 4 - 2 * target)

def discriminant (p : OuterPair) (target : ℚ) : ℚ :=
  p.linear ^ 2 - 4 * p.leading * p.constant target

theorem quartic_residual (p : OuterPair) (b target : ℚ) :
    quartic p.left b p.right - (29 / 4 - 2 * target) =
      p.leading * b ^ 2 + p.linear * b + p.constant target := by
  unfold linear leading constant quartic weightNumerator
  ring

/-- Every rational root of the middle-node equation. A double root
appears once. Physical ordering and weight signs are checked separately. -/
def middleCandidates (p : OuterPair) (target : ℚ) : Finset ℚ :=
  let d := p.discriminant target
  let root := Rat.sqrt d
  if root ^ 2 = d then
    {(-p.linear + root) / (2 * p.leading), (-p.linear - root) / (2 * p.leading)}
  else ∅

private theorem square_iff_quartic (p : OuterPair) (b target : ℚ) :
    (2 * p.leading * b + p.linear) ^ 2 = p.discriminant target ↔
      quartic p.left b p.right = 29 / 4 - 2 * target := by
  have identity : (2 * p.leading * b + p.linear) ^ 2 - p.discriminant target =
      4 * p.leading * (quartic p.left b p.right - (29 / 4 - 2 * target)) := by
    rw [p.quartic_residual]
    unfold discriminant
    ring
  have nonzero : 4 * p.leading ≠ 0 := mul_ne_zero (by norm_num) p.leading_neg.ne
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left nonzero
    rw [← identity, h, sub_self]
  · intro h
    apply sub_eq_zero.mp
    rw [identity, h, sub_self, mul_zero]

theorem mem_middleCandidates_iff (p : OuterPair) (b target : ℚ) :
    b ∈ p.middleCandidates target ↔ quartic p.left b p.right = 29 / 4 - 2 * target := by
  let root := Rat.sqrt (p.discriminant target)
  have nonzero : 2 * p.leading ≠ 0 := mul_ne_zero (by norm_num) p.leading_neg.ne
  change b ∈ (if root ^ 2 = p.discriminant target then
    {(-p.linear + root) / (2 * p.leading), (-p.linear - root) / (2 * p.leading)} else ∅) ↔ _
  rw [← p.square_iff_quartic]
  by_cases square : root ^ 2 = p.discriminant target
  · rw [if_pos square, ← square, sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert, Finset.mem_singleton]
    have plus : b = (-p.linear + root) / (2 * p.leading) ↔ 2 * p.leading * b + p.linear = root := by
      rw [eq_div_iff nonzero]
      constructor <;> intro h <;> linear_combination h
    have minus : b = (-p.linear - root) / (2 * p.leading) ↔ 2 * p.leading * b + p.linear = -root := by
      rw [eq_div_iff nonzero]
      constructor <;> intro h <;> linear_combination h
    rw [plus, minus]
  · rw [if_neg square]
    simp only [Finset.notMem_empty, false_iff]
    intro h
    apply square
    calc
      root ^ 2 = |2 * p.leading * b + p.linear| ^ 2 := by
        dsimp only [root]
        rw [← h, pow_two (2 * p.leading * b + p.linear), Rat.sqrt_eq]
      _ = p.discriminant target := by simpa only [sq_abs] using h

/-- Middle nodes whose interpolated rows pass the original witness check. -/
def checkedMiddle (p : OuterPair) (target : ℚ) : Finset ℚ :=
  (p.middleCandidates target).filter (fun b => check (interpolate p.left b p.right) target = true)

theorem mem_checkedMiddle_iff (p : OuterPair) (b target : ℚ) :
    b ∈ p.checkedMiddle target ↔
      Physical p.left b p.right ∧ quartic p.left b p.right = 29 / 4 - 2 * target := by
  rw [checkedMiddle, Finset.mem_filter, p.mem_middleCandidates_iff, check_iff,
    fits_iff_quartic (fun _ => rfl)]
  tauto

/-- Enumerating the outer pairs suffices for the affirmative search.
The middle-node solve places no height cap on that node. -/
theorem exists_checked_iff_outer_pair (target : ℚ) :
    (∃ candidate : Fin 3 → Atom, check candidate target = true) ↔
      ∃ p : OuterPair, ∃ b, b ∈ p.checkedMiddle target := by
  rw [exists_checked_iff_quartic]
  constructor
  · rintro ⟨a, b, c, physical, moment⟩
    let p : OuterPair := ⟨a, c, physical.lower, physical.upper,
      physical.first_lt.trans physical.second_lt, physical.middle_neg⟩
    exact ⟨p, b, (p.mem_checkedMiddle_iff b target).mpr ⟨physical, moment⟩⟩
  · rintro ⟨p, b, mem⟩
    exact ⟨p.left, b, p.right, (p.mem_checkedMiddle_iff b target).mp mem⟩

private def sample : OuterPair :=
  ⟨-1, 7 / 10, by norm_num, by norm_num, by norm_num, by norm_num [weightNumerator]⟩

/-- Both signs can give physical triples at the same prescribed outer pair. -/
theorem both_roots_checked : sample.checkedMiddle (4349 / 1600) = {0, 3 / 10} := by
  decide +kernel

/-- A double middle root can still yield three distinct supported nodes. -/
theorem double_root_checked : sample.discriminant (86809 / 32000) = 0 ∧
    sample.checkedMiddle (86809 / 32000) = {3 / 20} := by
  decide +kernel

/-- One root has a zero mass. The same target has an accepted second root. -/
theorem zero_mass_root_rejected :
    sample.middleCandidates (632051 / 230400) = {-5 / 24, 61 / 120} ∧
    (interpolate sample.left (-5 / 24) sample.right 0).weight = 0 ∧
    sample.checkedMiddle (632051 / 230400) = {61 / 120} := by
  decide +kernel

/-- This pair has real roots with no rational middle node. -/
theorem nonsquare_rejected : sample.discriminant (11 / 4) = 22629 / 160000 ∧
    sample.middleCandidates (11 / 4) = ∅ := by
  decide +kernel

end OuterPair
end Max.FrozenPatchThreeDrive

/-- info: 'Max.FrozenPatchThreeDrive.OuterPair.mem_middleCandidates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.OuterPair.mem_middleCandidates_iff

/-- info: 'Max.FrozenPatchThreeDrive.OuterPair.exists_checked_iff_outer_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.OuterPair.exists_checked_iff_outer_pair
