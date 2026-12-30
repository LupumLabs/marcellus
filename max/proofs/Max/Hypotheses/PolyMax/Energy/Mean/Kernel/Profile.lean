import Max.Hypotheses.PolyMax.Energy.Mean.Kernel.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Matching the inverse-distance kernel through the second derivative

Use squared distance as the scalar argument. Both pieces have the same
value, slope and second derivative at the squared smoothing radius.
-/

namespace Max.Hypotheses.PolyMax.Energy.Mean.Profile

open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {r : ℝ}

private theorem glue {f g u v : ℝ → ℝ} {a : ℝ}
    (left : ∀ t, t ≤ a → HasDerivAt f (u t) t)
    (right : ∀ t, a ≤ t → HasDerivAt g (v t) t)
    (value : f a = g a) (slope : u a = v a) (t : ℝ) :
    HasDerivAt (fun z => if z ≤ a then f z else g z) (if t ≤ a then u t else v t) t := by
  rcases lt_trichotomy t a with lt | rfl | gt
  · rw [if_pos lt.le]
    exact (left t lt.le).congr_of_eventuallyEq
      ((gt_mem_nhds lt).mono fun _ h => if_pos (le_of_lt h))
  · rw [if_pos le_rfl, ← hasDerivWithinAt_univ, ← @Iic_union_Ioi _ _ t]
    apply HasDerivWithinAt.union
    · exact (left t le_rfl).hasDerivWithinAt.congr (fun _ h => if_pos h) (if_pos le_rfl)
    rw [slope]
    exact (right t le_rfl).hasDerivWithinAt.congr
      (fun _ h => if_neg (not_le.mpr h)) ((if_pos le_rfl).trans value)
  · rw [if_neg gt.not_ge]
    exact (right t gt.le).congr_of_eventuallyEq
      ((lt_mem_nhds gt).mono fun _ h => if_neg (not_le.mpr h))

def value (r t : ℝ) := if t ≤ r^2 then P (t / r^2) / r else 1 / Real.sqrt t

def slope (r t : ℝ) :=
  if t ≤ r^2 then (3*t - 5*r^2) / (4*r^5) else -1 / (2 * Real.sqrt t ^ 3)

def second (r t : ℝ) := 3 / (4 * Real.sqrt (max t (r^2)) ^ 5)

private theorem slope_match (hr : 0 < r) :
    (3*r^2 - 5*r^2) / (4*r^5) = -1 / (2 * Real.sqrt (r^2) ^ 3) := by
  rw [Real.sqrt_sq hr.le]
  field_simp
  ring

theorem value_deriv (hr : 0 < r) (t : ℝ) : HasDerivAt (value r) (slope r t) t := by
  apply glue (f := fun z => P (z / r^2) / r) (g := fun z => 1 / Real.sqrt z)
    (u := fun z => (3*z - 5*r^2) / (4*r^5)) (v := fun z => -1 / (2 * Real.sqrt z ^ 3))
    (a := r^2) _ _ _ (slope_match hr)
  · intro z _
    have d := (hasDerivAt_id' z).div_const (r^2)
    convert! (((((d.const_mul 10).const_sub 15).add
      ((d.pow 2).const_mul 3)).div_const 8).div_const r) using 1
    norm_num
    field_simp
    ring
  · intro z hz
    have h : 0 < z := (sq_pos_of_pos hr).trans_le hz
    have d := (hasDerivAt_id' z).sqrt h.ne'
    convert! (hasDerivAt_const z (1:ℝ)).fun_div d (by positivity) using 1
    field_simp
    ring
  · rw [Real.sqrt_sq hr.le, div_self (by positivity)]
    norm_num [P]

theorem slope_deriv (hr : 0 < r) (t : ℝ) : HasDerivAt (slope r) (second r t) t := by
  have eq : second r t = if t ≤ r^2 then 3 / (4*r^5) else 3 / (4 * Real.sqrt t ^ 5) := by
    unfold second
    split_ifs with h
    · rw [max_eq_right h, Real.sqrt_sq hr.le]
    rw [max_eq_left (le_of_not_ge h)]
  rw [eq]
  apply glue (f := fun z => (3*z - 5*r^2) / (4*r^5)) (g := fun z => -1 / (2 * Real.sqrt z ^ 3))
    (u := fun _ => 3 / (4*r^5)) (v := fun z => 3 / (4 * Real.sqrt z ^ 5))
    (a := r^2) _ _ (slope_match hr) _ t
  · intro z _
    simpa using ((((hasDerivAt_id' z).const_mul 3).sub_const (5*r^2)).div_const (4*r^5))
  · intro z hz
    have h : 0 < z := (sq_pos_of_pos hr).trans_le hz
    have d := (((hasDerivAt_id' z).sqrt h.ne').pow 3).const_mul 2
    convert! (hasDerivAt_const z (-1:ℝ)).fun_div d (by change 2 * Real.sqrt z ^ 3 ≠ 0; positivity) using 1
    norm_num
    field_simp
    norm_num
  · rw [Real.sqrt_sq hr.le]

theorem smooth (hr : 0 < r) : ContDiff ℝ 2 (value r) := by
  have d : deriv (value r) = slope r := funext fun t => (value_deriv hr t).deriv
  have dd : deriv (slope r) = second r := funext fun t => (slope_deriv hr t).deriv
  rw [show (2:WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, d,
    contDiff_one_iff_deriv, dd]
  refine ⟨fun t => (value_deriv hr t).differentiableAt, by simp,
    fun t => (slope_deriv hr t).differentiableAt, ?_⟩
  unfold second
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  have := lt_of_lt_of_le (sq_pos_of_pos hr) (le_max_right t (r^2))
  positivity

end
end Max.Hypotheses.PolyMax.Energy.Mean.Profile
