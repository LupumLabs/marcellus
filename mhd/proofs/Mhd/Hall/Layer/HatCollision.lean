import Mhd.Hall.Layer.MomentCollision
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Equal endpoint hats can conceal different affine inverse pairings

Repeat a unit cell three times. The two circuits of the centered six-site
grid see this profile and its half-cell translate, respectively.
-/

namespace Mhd.HallLayer.HatCollision

open Finset DualFlux MeasureTheory Resistance
open MomentCollision (load)

def uniform (_i : ℕ) (_s : ℝ) : ℝ := 1

def quadratic (_i : ℕ) (s : ℝ) : ℝ := 1 + (6 * s ^ 2 - 6 * s + 1)

/-- The second circuit sees the right half of a cell and the next left half. -/
noncomputable def shifted (ρ : ℕ → ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then ρ i (s + 1 / 2) else ρ (i + 1) (s - 1 / 2)

theorem profile_bounds (i : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ quadratic i s ∧ quadratic i s ≤ 2 ∧
      1 / 2 ≤ shifted quadratic i s ∧ shifted quadratic i s ≤ 2 := by
  have h (j : ℕ) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
      1 / 2 ≤ quadratic j x ∧ quadratic j x ≤ 2 := by
    unfold quadratic
    constructor
    · nlinarith [sq_nonneg (x - 1 / 2)]
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]
  have hi := h i s hs.1 hs.2
  refine ⟨hi.1, hi.2, ?_⟩
  unfold shifted
  split <;> apply h <;> linarith [hs.1, hs.2]

theorem moments (i : ℕ) :
    left 1 uniform i = 1 / 2 ∧ right 1 uniform i = 1 / 2 ∧ gamma 1 uniform i = 1 / 6 ∧
    left 1 quadratic i = 1 / 2 ∧ right 1 quadratic i = 1 / 2 ∧ gamma 1 quadratic i = 2 / 15 := by
  simp only [left, right, gamma, uniform, quadratic, one_mul]
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_pow, integral_id, smul_eq_mul]
  norm_num
  rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1)]
  norm_num [intervalIntegral.integral_const]

private theorem shifted_integral (i : ℕ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ s in (0 : ℝ)..1, shifted quadratic i s * w s) =
      (∫ s in (0 : ℝ)..(1 / 2), quadratic i (s + 1 / 2) * w s) +
      (∫ s in (1 / 2 : ℝ)..1, quadratic (i + 1) (s - 1 / 2) * w s) := by
  have hc : Continuous (shifted quadratic i) := by
    unfold shifted quadratic
    apply Continuous.if_le <;> try fun_prop
    intro x hx
    rw [hx]
    norm_num
  have hint (a b : ℝ) : IntervalIntegrable (fun s ↦ shifted quadratic i s * w s) volume a b :=
    (hc.mul hw).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  congr 1
  · refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun s hs ↦ ?_
    simp only [shifted, if_pos hs.2.le]
  · refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun s hs ↦ ?_
    simp only [shifted, if_neg (not_le.mpr hs.1)]

theorem shifted_moments (i : ℕ) :
    left 1 (shifted uniform) i = 1 / 2 ∧ right 1 (shifted uniform) i = 1 / 2 ∧
    left 1 (shifted quadratic) i = 1 / 2 ∧ right 1 (shifted quadratic) i = 1 / 2 ∧
    gamma 1 (shifted quadratic) i = 47 / 240 := by
  have hu : shifted uniform = uniform := by funext j s; simp [shifted, uniform]
  rw [hu]
  refine ⟨(moments i).1, (moments i).2.1, ?_⟩
  simp only [left, right, gamma, one_mul]
  rw [shifted_integral i (fun s ↦ 1 - s) (by fun_prop),
    shifted_integral i (fun s ↦ s) (by fun_prop),
    shifted_integral i (fun s ↦ s * (1 - s)) (by fun_prop)]
  unfold quadratic
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_pow, integral_id, smul_eq_mul]
  norm_num

/-- The same load [1, -1, 0] and graph solution give different affine work
on the first circuit, despite agreement of both hats on both circuits. -/
theorem pairing_gap :
    ∃ u q, Solution 3 (corrected (left 1 uniform) (right 1 uniform)) load u q ∧
      Solution 3 (corrected (left 1 quadratic) (right 1 quadratic)) load u q ∧
      pairing 3 1 uniform q q = 1 / 3 ∧ pairing 3 1 quadratic q q = 2 / 5 := by
  let u (i : ℕ) : ℝ := if i = 1 then -2 / 3 else if i = 2 then -1 / 3 else 0
  let q (i : ℕ) : ℝ := if i = 1 then -2 / 3 else 1 / 3
  have hs : Solution 3 (fun _ ↦ 1) load u q := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;> norm_num [u, q, load]
  obtain ⟨lu, ru, gu, lv, rv, gv⟩ := moments 0
  have hu : Solution 3 (corrected (left 1 uniform) (right 1 uniform)) load u q := by
    suffices corrected (left 1 uniform) (right 1 uniform) = fun _ ↦ 1 by rwa [this]
    funext i
    change right 1 uniform 0 + left 1 uniform 0 = 1
    norm_num [ru, lu]
  have hv : Solution 3 (corrected (left 1 quadratic) (right 1 quadratic)) load u q := by
    suffices corrected (left 1 quadratic) (right 1 quadratic) = fun _ ↦ 1 by rwa [this]
    funext i
    change right 1 quadratic 0 + left 1 quadratic 0 = 1
    norm_num [rv, lv]
  refine ⟨u, q, hu, hv, ?_, ?_⟩
  · have hi (i : ℕ) (_ : i < 3) : IntervalIntegrable (uniform i) volume 0 1 :=
      intervalIntegrable_const
    have h := DualFlux.inverse_bilinear_eq hi rfl hu hu
    have hg (i : ℕ) : gamma 1 uniform i = 1 / 6 := gu
    norm_num [sum_range_succ, u, load, hg] at h
    linarith
  · have hi (i : ℕ) (_ : i < 3) : IntervalIntegrable (quadratic i) volume 0 1 :=
      Continuous.intervalIntegrable (by unfold quadratic; fun_prop) 0 1
    have h := DualFlux.inverse_bilinear_eq hi rfl hv hv
    have hg (i : ℕ) : gamma 1 quadratic i = 2 / 15 := gv
    norm_num [sum_range_succ, u, load, hg] at h
    linarith

end Mhd.HallLayer.HatCollision
