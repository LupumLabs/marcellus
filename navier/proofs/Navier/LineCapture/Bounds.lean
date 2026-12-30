import Navier.LineCapture.Grid

/-! A rounded coordinate stays in the box and moves monotonically along
its axis. Adjacent positions can coincide, which the constructor rejects. -/

namespace Navier.LineCapture

open Aeneas Aeneas.Std Result WP NavierLineCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (nearestEven nearestEven_correct)
open Navier.ProbeCapture (Finite interval)

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {a b : U64} {i j n : ℕ}

private theorem exact_range (hn : 0 < n) (hi : i ≤ n) :
    min (realValue a) (realValue b) ≤ exactPosition a b i n ∧
    exactPosition a b i n ≤ max (realValue a) (realValue b) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have diff : (n - i : ℕ) + (i : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hi
  have sum (x : ℝ) : ((n - i : ℕ) : ℝ) * x + i * x = x * n := by
    rw [← add_mul, diff, mul_comm]
  rw [exactPosition, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor
  · rw [← sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  · rw [← sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

private theorem endpoint (ha : Finite a) :
    realValue (nearestEven (realValue a) false) = realValue a := by
  obtain ⟨_, lower, upper⟩ := interval ha ha le_rfl le_rfl (nearestEven_correct _ false)
  exact le_antisymm upper lower

private theorem same_value (ha : Finite a) (hb : Finite b) (hn : 0 < n) :
    realValue (station a b i n) = realValue (nearestEven (exactPosition a b i n) false) := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  unfold station
  split
  next z =>
    rw [z]
    simp [exactPosition, mul_div_cancel_left₀ _ nz, endpoint ha]
  next =>
    split
    next h =>
      rw [h]
      simp [exactPosition, mul_div_cancel_left₀ _ nz, endpoint hb]
    next => rfl

private theorem rounded_range (ha : Finite a) (hb : Finite b) (hn : 0 < n) (hi : i ≤ n) :
    let w := nearestEven (exactPosition a b i n) false
    Finite w ∧ min (realValue a) (realValue b) ≤ realValue w ∧
      realValue w ≤ max (realValue a) (realValue b) := by
  have range := exact_range (a := a) (b := b) hn hi
  rcases le_total (realValue a) (realValue b) with h | h
  · rw [min_eq_left h, max_eq_right h] at range ⊢
    exact interval ha hb range.1 range.2 (nearestEven_correct _ false)
  · rw [min_eq_right h, max_eq_left h] at range ⊢
    exact interval hb ha range.1 range.2 (nearestEven_correct _ false)

theorem inside (ha : Finite a) (hb : Finite b) (hn : 0 < n) (hi : i ≤ n) :
    Finite (station a b i n) ∧
    min (realValue a) (realValue b) ≤ realValue (station a b i n) ∧
    realValue (station a b i n) ≤ max (realValue a) (realValue b) := by
  obtain ⟨finite, range⟩ := rounded_range ha hb hn hi
  rw [same_value ha hb hn]
  refine ⟨?_, range⟩
  unfold station
  split_ifs <;> assumption

private theorem ordered_round {x y : ℝ} (h : x ≤ y)
    (fx : Finite (nearestEven x false)) (fy : Finite (nearestEven y false)) :
    realValue (nearestEven x false) ≤ realValue (nearestEven y false) := by
  rcases h.eq_or_lt with rfl | xy
  · exact le_rfl
  have first := ((nearestEven_correct x false).nearest fx _ fy).minimal
  have last := ((nearestEven_correct y false).nearest fy _ fx).minimal
  have left := (neg_le_abs _).trans first
  have right := (le_abs_self _).trans last
  by_contra! wrong
  rcases le_total x (realValue (nearestEven y false)) with u | u
  · rw [abs_of_nonpos (sub_nonpos.mpr u)] at left
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr u)] at left
  rcases le_total (realValue (nearestEven x false)) y with v | v
  · rw [abs_of_nonneg (sub_nonneg.mpr v)] at right
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr v)] at right
  linarith

theorem ordered (ha : Finite a) (hb : Finite b) (ab : realValue a ≤ realValue b)
    (hn : 0 < n) (ij : i ≤ j) (hj : j ≤ n) :
    realValue (station a b i n) ≤ realValue (station a b j n) := by
  rw [same_value ha hb hn, same_value ha hb hn]
  refine ordered_round ?_ (rounded_range ha hb hn (ij.trans hj)).1
    (rounded_range ha hb hn hj).1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_sub (ij.trans hj), Nat.cast_sub hj]
  nlinarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ij : (i : ℝ) ≤ j))
    (sub_nonneg.mpr ab)]

end
/-- info: 'Navier.LineCapture.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inside

/-- info: 'Navier.LineCapture.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered

end Navier.LineCapture
