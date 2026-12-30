import Mhd.Generated.EddyMidpoint
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational interpretation of the winding solver's live arithmetic. -/

namespace Mhd.Eddy

open Aeneas.Std Result
open Mhd.Generated.EddyMidpoint

set_option autoImplicit false

/-- Division in the kernel is used only with positive stored conductance. -/
def rational : Mhd.Generated.EddyMidpoint.Scalar ℚ where
  plus x y := ok (x + y)
  minus x y := ok (x - y)
  times x y := ok (x * y)
  over x y := ok (x / y)
  same x y := ok (decide (x = y))

theorem assembly (l r dt drive drop : ℚ) :
    coefficient rational l r dt = ok (2 * l + dt * r) ∧
    load rational drive drop dt = ok (dt * (drive - drop)) := by
  simp only [coefficient, load, rational, bind_tc_ok, two_mul, and_self]

theorem advance (x h : ℚ) :
    step rational x h = ok (x + h, x + 2 * h) ∧ x + h = (x + (x + 2 * h)) / 2 := by
  simp only [step, rational, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem faraday_iff (x y dt e : ℚ) :
    faraday rational x y dt e = ok true ↔ y - x = -dt * e := by
  simp only [faraday, rational, bind_tc_ok, Result.ok.injEq, decide_eq_true_eq]
  constructor <;> intro h <;> linarith

theorem restored_iff (g drop s m e i : ℚ) :
    restored rational g drop s m e i = ok true ↔ i = g * (drop + s + m + e) := by
  simp only [restored, rational, bind_tc_ok, Result.ok.injEq, decide_eq_true_eq]
  exact eq_comm

theorem heat_spec (dt i g : ℚ) (hd : 0 < dt) (hg : 0 < g) :
    heat rational dt i g = ok (dt * i ^ 2 / g) ∧ 0 ≤ dt * i ^ 2 / g := by
  refine ⟨?_, div_nonneg (mul_nonneg hd.le (sq_nonneg i)) hg.le⟩
  simp only [heat, rational, bind_tc_ok, pow_two, mul_assoc]

theorem balanced_iff (s m b q a : ℚ) :
    balanced rational s m b q a = ok true ↔ q = a ∧ s = m + b + q := by
  by_cases h : q = a <;> simp [balanced, rational, h]

/-- One nonsingular loop uses precisely one Schur pivot. -/
def oneLoop (l r dt x drive : ℚ) : Result (ℚ × ℚ) := do
  let a ← coefficient rational l r dt
  let b ← load rational drive (r * x) dt
  step rational x (b / a)

/-- Both the endpoint and the midpoint are tied to the same drive. -/
theorem loop_law (l r dt x drive : ℚ) (hl : 0 ≤ l) (hr : 0 < r) (hd : 0 < dt) :
    ∃ k y, oneLoop l r dt x drive = ok (k,y) ∧ 2*k = x + y ∧
      l * (y - x) = dt * (drive - r * k) := by
  have pos := add_pos_of_nonneg_of_pos (mul_nonneg (show (0:ℚ) ≤ 2 by decide) hl) (mul_pos hd hr)
  obtain ⟨a,b⟩ := assembly l r dt drive (r * x)
  rw [oneLoop]
  simp only [a, b, bind_tc_ok, (advance _ _).1]
  exact ⟨_, _, rfl, by ring, by field_simp; ring⟩

end Mhd.Eddy
