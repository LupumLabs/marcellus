import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ceiling

/-! # Five-prime solutions and zero local vectors

All exponents are arbitrary natural numbers, including zero. The positive
terms may occupy any of the three additive branches. The maximum is grouped
as in the existing arithmetic closure theorem. A vanishing local vector
would force both other positive terms to equal one, hence the remaining
term to be two. Such a solution has maximum at most one.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Equation

open Pullback
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

def sign (x y z : ℕ) : Prop := x + y = z ∨ x + z = y ∨ y + z = x

def Solution (a b c d e : ℕ) : Prop := sign (2 ^ a * 3 ^ b) (5 ^ c * 7 ^ d) (11 ^ e)

def height (a b c d e : ℕ) := max (max (max a b) (max c d)) e

def exponents (a b e : ℕ) : Triple := ![(a : ℤ), (b : ℤ), -(e : ℤ)]

variable {a b c d e M x y z : ℕ}

theorem swap (h : sign x y z) : sign y x z := by
  unfold sign at h ⊢
  omega

theorem arch (h : Solution a b c d e) : 11 ^ e ≤ 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d := by
  unfold Solution sign at h
  omega

theorem components (h : exponents a b e = 0) : a = 0 ∧ b = 0 ∧ e = 0 := by
  have x : (a : ℤ) = 0 := congrFun h 0
  have y : (b : ℤ) = 0 := congrFun h 1
  have z : -(e : ℤ) = 0 := congrFun h 2
  omega

theorem norm (a b e : ℕ) : vecInfNorm (exponents a b e) = max a (max b e) := by
  simp [vecInfNorm, exponents]

theorem unit (h : sign x 1 1) (hx : 0 < x) : x = 2 := by
  unfold sign at h
  omega

theorem tiny (hx : 2 ≤ x) (hy : 2 ≤ y) (h : x ^ a * y ^ b = 2) :
    a ≤ 1 ∧ b ≤ 1 := by
  have px : 0 < x := by omega
  have py : 0 < y := by omega
  have left : x ^ a ≤ 2 := (Nat.le_mul_of_pos_right _ (Nat.pow_pos py)).trans_eq h
  have right : y ^ b ≤ 2 := (Nat.le_mul_of_pos_left _ (Nat.pow_pos px)).trans_eq h
  constructor
  · by_contra! bad
    have low := (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right px bad)
    omega
  by_contra! bad
  have low := (Nat.pow_le_pow_left hy 2).trans (Nat.pow_le_pow_right py bad)
  omega

theorem first (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    exponents c d e ≠ 0 := by
  intro bad
  obtain ⟨rfl, rfl, rfl⟩ := components bad
  have t : sign (2 ^ a * 3 ^ b) 1 1 := by simpa [Solution] using h
  obtain ⟨ha, hb⟩ := tiny (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
    (unit t (by positivity))
  unfold height at hm
  omega

theorem second (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    exponents a b e ≠ 0 := by
  intro bad
  obtain ⟨rfl, rfl, rfl⟩ := components bad
  have t : sign (5 ^ c * 7 ^ d) 1 1 := by simpa using swap h
  obtain ⟨hc, hd⟩ := tiny (by decide : 2 ≤ 5) (by decide : 2 ≤ 7)
    (unit t (by positivity))
  unfold height at hm
  omega

theorem first_size (a b c d e : ℕ) :
    vecInfNorm (exponents c d e) ≤ height a b c d e := by
  rw [norm, height]
  omega

theorem second_size (a b c d e : ℕ) :
    vecInfNorm (exponents a b e) ≤ height a b c d e := by
  rw [norm, height]
  omega

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Equation
