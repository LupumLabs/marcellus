import Mathlib.Tactic

/-! A base-four invariant for the restoring square-root loop. -/

namespace Navier.Stokes3RowRootCapture

/-- Before the next bit, `p` is the corresponding power of two and `s` is the
already selected root prefix. The bracket covers every lower bit. -/
def Prefix (x p s : Int) : Prop :=
  0 < p ∧ 0 ≤ s ∧ s ^ 2 ≤ x ∧ x < (s + 2 * p) ^ 2

private theorem mul_self_mono {a b : Int} (aNonneg : 0 ≤ a) (order : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simp only [pow_two]
  exact Int.mul_le_mul order order aNonneg (aNonneg.trans order)

/-- The branch test selects exactly the upper half of the prefix bracket. -/
theorem accepts_iff {x p s remainder root place : Int}
    (remEq : remainder = x - s ^ 2) (rootEq : root = 2 * p * s) (placeEq : place = p ^ 2) :
    root + place ≤ remainder ↔ (s + p) ^ 2 ≤ x := by
  rw [remEq, rootEq, placeEq]
  have expand : (s + p) ^ 2 = s ^ 2 + 2 * p * s + p ^ 2 := by ring
  rw [expand]
  omega

/-- Remainder, root update and the tighter bracket when the next bit is set. -/
theorem take {x p s remainder root place : Int} (inv : Prefix x p s)
    (remEq : remainder = x - s ^ 2) (rootEq : root = 2 * p * s) (placeEq : place = p ^ 2)
    (accepted : root + place ≤ remainder) :
    let next := s + p
    0 ≤ next ∧ next ^ 2 ≤ x ∧ x < (next + p) ^ 2 ∧
      remainder - (root + place) = x - next ^ 2 ∧ root / 2 + place = p * next := by
  obtain ⟨pPos, sNonneg, _, before⟩ := inv
  dsimp only
  refine ⟨by omega, (accepts_iff remEq rootEq placeEq).mp accepted, ?_, ?_, ?_⟩
  · convert before using 2
    ring
  · rw [remEq, rootEq, placeEq]
    ring
  · rw [rootEq, placeEq, show 2 * p * s = (p * s) * 2 by ring,
      Int.mul_ediv_cancel _ (by decide : (2 : Int) ≠ 0)]
    ring

/-- Remainder, root update and the tighter bracket when the next bit is clear. -/
theorem skip {x p s remainder root place : Int} (inv : Prefix x p s)
    (remEq : remainder = x - s ^ 2) (rootEq : root = 2 * p * s) (placeEq : place = p ^ 2)
    (refused : ¬ root + place ≤ remainder) :
    0 ≤ s ∧ s ^ 2 ≤ x ∧ x < (s + p) ^ 2 ∧ remainder = x - s ^ 2 ∧ root / 2 = p * s := by
  obtain ⟨_, sNonneg, lower, _⟩ := inv
  refine ⟨sNonneg, lower, lt_of_not_ge ((accepts_iff remEq rootEq placeEq).not.mp refused), remEq, ?_⟩
  rw [rootEq, show 2 * p * s = (p * s) * 2 by ring, Int.mul_ediv_cancel _ (by decide : (2 : Int) ≠ 0)]

/-- At a step before the final bit, the next base-four place is the square
of the next binary place. At the final bit the place becomes zero. -/
theorem place_div_four (k : Nat) :
    ((2 : Int) ^ k) ^ 2 / 4 = if k = 0 then 0 else ((2 : Int) ^ (k - 1)) ^ 2 := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, pow_succ (2 : Int), mul_pow]
    change ((2 : Int) ^ k) ^ 2 * 4 / 4 = _
    exact Int.mul_ediv_cancel _ (by decide)

/-- All arithmetic that can grow in one step fits signed 128 bits. -/
theorem operation_bounds {x p s : Int} (inv : Prefix x p s) (radicand : x < (2 : Int) ^ 126)
    (pBound : p ≤ (2 : Int) ^ 62) :
    let remainder := x - s ^ 2
    let root := 2 * p * s
    let place := p ^ 2
    0 ≤ remainder ∧ remainder < (2 : Int) ^ 126 ∧
      0 ≤ root ∧ 0 ≤ place ∧ root + place < (2 : Int) ^ 127 ∧
      0 ≤ root / 2 + place ∧ root / 2 + place < (2 : Int) ^ 127 := by
  obtain ⟨pPos, sNonneg, lower, _⟩ := inv
  have sBound : s < (2 : Int) ^ 63 := by
    by_contra! contrary
    have square := mul_self_mono (by positivity : (0 : Int) ≤ 2 ^ 63) contrary
    have identity : ((2 : Int) ^ 63) ^ 2 = 2 ^ 126 := by norm_num
    rw [identity] at square
    omega
  have placeBound : p ^ 2 ≤ (2 : Int) ^ 124 := by
    calc
      p ^ 2 ≤ ((2 : Int) ^ 62) ^ 2 := mul_self_mono pPos.le pBound
      _ = _ := by norm_num
  have productBound : p * s ≤ (2 : Int) ^ 125 := by
    calc
      p * s ≤ ((2 : Int) ^ 62) * 2 ^ 63 := Int.mul_le_mul pBound sBound.le sNonneg (by positivity)
      _ = _ := by norm_num
  have rootNonneg : 0 ≤ p * s := Int.mul_nonneg pPos.le sNonneg
  have sSquare : 0 ≤ s ^ 2 := by positivity
  have rootEq : 2 * p * s = 2 * (p * s) := by ring
  dsimp only
  rw [rootEq]
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · positivity
  · norm_num at productBound placeBound radicand ⊢
    have placeNonneg : 0 ≤ p ^ 2 := by positivity
    omega

end Navier.Stokes3RowRootCapture
