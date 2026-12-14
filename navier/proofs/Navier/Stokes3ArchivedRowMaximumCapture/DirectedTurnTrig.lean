import Navier.Semantics.FreeSurfacePhaseTaylor

/-! Exact rational turn reduction and directed trig operands for the archived patch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig

open Navier.Semantics.FreeSurfacePhaseTaylor
open scoped BigOperators

set_option autoImplicit false

def piLower : ℚ := 884279719003555 / 281474976710656
def piUpper : ℚ := 884279719003556 / 281474976710656

theorem pi_bounds : (piLower : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpper : ℝ) := by
  simpa [piLower, piUpper, scale] using ⟨pi_q48_bounds.1.le, pi_q48_bounds.2.le⟩

/-- The nearest quarter turn, with the upper choice at a tie. -/
def quarterIndex (turn : ℚ) : ℤ := ⌊4 * turn + 1 / 2⌋

def reducedTurn (turn : ℚ) : ℚ := turn - (quarterIndex turn : ℚ) / 4

theorem reducedTurn_abs (turn : ℚ) : |reducedTurn turn| ≤ 1 / 8 := by
  have lo := Int.floor_le (4 * turn + 1 / 2)
  have hi := (Int.lt_floor_add_one (4 * turn + 1 / 2)).le
  change (quarterIndex turn : ℚ) ≤ _ at lo
  change _ ≤ (quarterIndex turn : ℚ) + 1 at hi
  rw [abs_le]
  constructor <;> unfold reducedTurn <;> linarith

private def cosineRat (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (-1 : ℚ) ^ j * z ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)

private def sineRat (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (-1 : ℚ) ^ j * z ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℚ)

private def smallArg (turn : ℚ) : ℚ := 2 * piLower * |turn|

private def baseCosine (turn : ℚ) : ℚ := cosineRat (smallArg turn)

private def baseSine (turn : ℚ) : ℚ :=
  if turn < 0 then -sineRat (smallArg turn) else sineRat (smallArg turn)

/-- The same remainder bound works for both signed quadratures. -/
def trigError : ℚ := 2 / 281474976710656

private theorem angle_error {turn : ℚ} (small : |turn| ≤ 1 / 8) :
    0 ≤ (smallArg turn : ℝ) ∧ (smallArg turn : ℝ) ≤ 1 ∧
      |(smallArg turn : ℝ) - 2 * Real.pi * (|(turn : ℝ)|)| ≤ 1 / scale := by
  have bounded : |(turn : ℝ)| ≤ 1 / 8 := by
    have cast : ((|turn| : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr small
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using cast
  have nonnegative := abs_nonneg (turn : ℝ)
  have loPos : (0 : ℝ) ≤ (piLower : ℝ) := by norm_num [piLower]
  have difference : Real.pi - (piLower : ℝ) ≤ 1 / scale := by
    have hi := pi_bounds.2
    norm_num [piLower, piUpper, scale] at hi ⊢
    linarith
  have width : 0 ≤ Real.pi - (piLower : ℝ) := sub_nonneg.mpr pi_bounds.1
  simp only [smallArg, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ (2 * (piLower : ℝ)) * (1 / 8) :=
        mul_le_mul_of_nonneg_left bounded (mul_nonneg (by norm_num) loPos)
      _ ≤ 1 := by norm_num [piLower]
  · rw [abs_sub_comm, show 2 * Real.pi * |(turn : ℝ)| - 2 * (piLower : ℝ) * |(turn : ℝ)| =
        (2 * |(turn : ℝ)|) * (Real.pi - (piLower : ℝ)) by ring, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (show 2 * |(turn : ℝ)| ≤ 1 by linarith) width).trans
      (by simpa only [one_mul] using difference)

private theorem neg_error {x y e : ℝ} (h : |x - y| ≤ e) : |-x - -y| ≤ e := by
  rw [show -x - -y = -(x - y) by ring, abs_neg]
  exact h

private theorem small_error {turn : ℚ} (small : |turn| ≤ 1 / 8) :
    |(baseCosine turn : ℝ) - Real.cos (2 * Real.pi * (turn : ℝ))| ≤ (trigError : ℝ) ∧
    |(baseSine turn : ℝ) - Real.sin (2 * Real.pi * (turn : ℝ))| ≤ (trigError : ℝ) := by
  obtain ⟨nonnegative, upper, close⟩ := angle_error small
  let x : ℝ := (smallArg turn : ℝ)
  let y : ℝ := 2 * Real.pi * |(turn : ℝ)|
  have cosineValue : (cosineRat (smallArg turn) : ℝ) = cosinePolynomial x := by
    simp [cosineRat, cosinePolynomial, x]
  have sineValue : (sineRat (smallArg turn) : ℝ) = sinePolynomial x := by
    simp [sineRat, sinePolynomial, x]
  have cosine : |(cosineRat (smallArg turn) : ℝ) - Real.cos y| ≤ (trigError : ℝ) := by
    rw [cosineValue]
    refine (abs_sub_le _ (Real.cos x) _).trans ?_
    have approximation := (abs_cosinePolynomial_sub_cos nonnegative upper).le
    have movement := (Real.abs_cos_sub_cos_le x y).trans close
    rw [show (trigError : ℝ) = 1 / scale + 1 / scale by norm_num [trigError, scale]]
    exact add_le_add approximation movement
  have sine : |(sineRat (smallArg turn) : ℝ) - Real.sin y| ≤ (trigError : ℝ) := by
    rw [sineValue]
    refine (abs_sub_le _ (Real.sin x) _).trans ?_
    have approximation := (abs_sinePolynomial_sub_sin nonnegative upper).le
    have movement := (Real.abs_sin_sub_sin_le x y).trans close
    rw [show (trigError : ℝ) = 1 / scale + 1 / scale by norm_num [trigError, scale]]
    exact add_le_add approximation movement
  by_cases negative : turn < 0
  · have negReal : (turn : ℝ) < 0 := by exact_mod_cast negative
    have signed : 2 * Real.pi * (turn : ℝ) = -y := by
      simp only [y, abs_of_neg negReal, mul_neg, neg_neg]
    rw [signed, Real.cos_neg, Real.sin_neg]
    refine ⟨cosine, ?_⟩
    simpa only [baseSine, if_pos negative, Rat.cast_neg] using neg_error sine
  · have nonnegReal : 0 ≤ (turn : ℝ) := by exact_mod_cast le_of_not_gt negative
    simpa only [baseCosine, baseSine, if_neg negative, y, abs_of_nonneg nonnegReal] using
      And.intro cosine sine

/-- Signed cosine and sine centres at the exact rational turn. -/
def trig (turn : ℚ) : ℚ × ℚ :=
  let sector := quarterIndex turn % 4
  let r := reducedTurn turn
  let c := baseCosine r
  let s := baseSine r
  if sector = 0 then (c, s)
  else if sector = 1 then (-s, c)
  else if sector = 2 then (-c, -s)
  else (s, -c)

private theorem angle_split (turn : ℚ) :
    2 * Real.pi * (turn : ℝ) =
      (2 * Real.pi * (reducedTurn turn : ℝ) + ((quarterIndex turn % 4 : ℤ) : ℝ) * (Real.pi / 2)) +
        ((quarterIndex turn / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
  have decomposition : ((quarterIndex turn : ℤ) : ℝ) =
      ((quarterIndex turn % 4 : ℤ) : ℝ) + 4 * ((quarterIndex turn / 4 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (quarterIndex turn) 4).symm
  simp only [reducedTurn, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  linear_combination (Real.pi / 2) * decomposition

/-- Both rational centres have error at most two Q48 units. This covers signed
turns, wrapping and quadrant ties with the explicit pi bracket and Taylor remainder. -/
theorem trig_error (turn : ℚ) :
    |((trig turn).1 : ℝ) - Real.cos (2 * Real.pi * (turn : ℝ))| ≤ (trigError : ℝ) ∧
    |((trig turn).2 : ℝ) - Real.sin (2 * Real.pi * (turn : ℝ))| ≤ (trigError : ℝ) := by
  have approximation := small_error (reducedTurn_abs turn)
  rw [angle_split, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have sector : quarterIndex turn % 4 = 0 ∨ quarterIndex turn % 4 = 1 ∨
      quarterIndex turn % 4 = 2 ∨ quarterIndex turn % 4 = 3 := by omega
  rcases sector with sector | sector | sector | sector
  · simpa [trig, sector] using approximation
  · rw [sector, Int.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simpa [trig, sector] using And.intro (neg_error approximation.2) approximation.1
  · simp only [sector, Int.cast_ofNat]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
    simpa [trig, sector] using And.intro (neg_error approximation.1) (neg_error approximation.2)
  · simp only [sector, Int.cast_ofNat]
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, ← add_assoc,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, neg_neg]
    simpa [trig, sector] using And.intro approximation.2 (neg_error approximation.1)

end NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.pi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.pi_bounds

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.reducedTurn_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.reducedTurn_abs

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.trig_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.DirectedTurnTrig.trig_error
