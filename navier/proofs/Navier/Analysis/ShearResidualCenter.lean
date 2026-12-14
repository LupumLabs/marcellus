import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
#. Signed normalization remainder

Here Z is the squared norm of the tangent correction. Keeping the sign
of the a term saves 20 on the upper fifth-order coefficient.
-/

namespace Navier.Shear.Nonlinear

open Set

set_option autoImplicit false
noncomputable section

def residualCenter (ε a D Z C : ℝ) : ℝ :=
  let n := Real.sqrt (1 + ε^2 * Z)
  ε * a / n + ε^3 / n^2 * ((2 - n) * D + a * Z) + ε^5 / n^2 * C

private theorem normalization {x n : ℝ} (hn : 1 ≤ n) (hs : n^2 = 1 + x) :
    1 / n - 1 + x * (1 / n^2 - 1 / 2) ∈ Icc (-(5 / 8 * x^2)) 0 ∧
    |(2 - n) / n^2 - 1| ≤ 3 / 2 * x := by
  have pos := zero_lt_one.trans_le hn
  have diff := sub_nonneg.mpr hn
  rw [show x = n^2 - 1 by linarith only [hs], mem_Icc, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp
  · linarith only [show 0 ≤ (n - 1)^3 * (5 * n^3 + 15 * n^2 + 16 * n + 8) by positivity]
  · linarith only [show 0 ≤ (n - 1)^2 * (n^2 + 2 * n + 2) by positivity]
  · linarith only [show 0 ≤ (n - 1)^2 * (3 * n^2 + 6 * n + 4) by positivity]
  · linarith only [show 0 ≤ (n - 1) * (n + 2) by positivity,
      show 0 ≤ n^2 * (n - 1) * (n + 1) by positivity]

theorem residualCenter_bounds {ε a D Z C : ℝ} (he : 0 ≤ ε) (ha : a ∈ Icc (0 : ℝ) 2)
    (hd : |D| ≤ 10) (hz : Z ∈ Icc (0 : ℝ) 4) (hc : |C| ≤ 27) :
    residualCenter ε a D Z C - (ε * a + ε^3 * (D + a / 2 * Z)) ∈
      Icc (-(107 * ε^5)) (87 * ε^5) := by
  let n := Real.sqrt (1 + ε^2 * Z)
  have hx := mul_nonneg (sq_nonneg ε) hz.1
  have hs : n^2 = 1 + ε^2 * Z := Real.sq_sqrt (by positivity)
  have hn : 1 ≤ n := by nlinarith only [hs, hx, Real.sqrt_nonneg (1 + ε^2 * Z)]
  obtain ⟨hA, hD⟩ := normalization hn hs
  have weight := mul_nonneg he ha.1
  have loss : ε * a * (5 / 8 * (ε^2 * Z)^2) ≤ 20 * ε^5 := by
    calc
      _ ≤ ε * 2 * (5 / 8 * (ε^2 * 4)^2) := by
        have := hz.1
        gcongr
        · exact ha.2
        · exact hz.2
      _ = _ := by ring
  have drift : |ε^3 * D * ((2 - n) / n^2 - 1)| ≤ 60 * ε^5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg he 3)]
    calc
      _ ≤ ε^3 * 10 * (3 / 2 * (ε^2 * Z)) := by gcongr
      _ ≤ ε^3 * 10 * (3 / 2 * (ε^2 * 4)) := by gcongr; exact hz.2
      _ = _ := by ring
  have tail : |ε^5 / n^2 * C| ≤ 27 * ε^5 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε^5 / n^2), mul_comm (27 : ℝ)]
    exact mul_le_mul (div_le_self (by positivity) (by linarith only [hs, hx])) hc
      (abs_nonneg _) (by positivity)
  obtain ⟨dl, du⟩ := abs_le.mp drift
  obtain ⟨cl, cu⟩ := abs_le.mp tail
  change ε * a / n + ε^3 / n^2 * ((2 - n) * D + a * Z) + ε^5 / n^2 * C - _ ∈ _
  constructor
  · linear_combination mul_le_mul_of_nonneg_left hA.1 weight + loss + dl + cl
  · linear_combination mul_le_mul_of_nonneg_left hA.2 weight + du + cu

/-- Omitting the normalization cost breaks even the lower bound for a = Z = 1. -/
theorem residualCenter_no_free_normalization {ε : ℝ} (he : ε ∈ Ioc (0 : ℝ) (1 / 20)) :
    residualCenter ε 1 0 1 0 < ε + ε^3 - 107 * ε^5 := by
  have hi := (residualCenter_bounds (a := 1) (D := 0) (Z := 1) (C := 0) he.1.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have gap : 0 < 1 / 2 - 194 * ε^2 := by
    linarith only [pow_le_pow_left₀ he.1.le he.2 2]
  linarith only [hi, mul_pos (pow_pos he.1 3) gap]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.residualCenter_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.residualCenter_bounds

/-- info: 'Navier.Shear.Nonlinear.residualCenter_no_free_normalization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.residualCenter_no_free_normalization
