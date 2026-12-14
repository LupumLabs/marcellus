import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical time for the shear streak

For a fixed observation time `T`, weight the three scalar equations by a row of
the backward propagator. Its pairing with the state differentiates to exactly
the same pairing with the residuals. This keeps the two vertical decay rates
separate, with no assumptions on any unobserved modes.
-/

namespace Navier.Shear

set_option autoImplicit false
noncomputable section

/-- Streak response, with `x` the exponential of minus the elapsed time. -/
def streakResponse (x u v w : ℝ) : ℝ :=
  x^2 * u - 6 * (x - x^2) * v - 2 * (x^2 - x^5) * w

/-- The backward row cancels the homogeneous part of the three equations. -/
theorem streakResponse_deriv (T : ℝ) {t a b c : ℝ} {u v w : ℝ → ℝ}
    (hu : HasDerivAt u (-2 * u t - 6 * (v t + w t) + a) t)
    (hv : HasDerivAt v (-v t + b) t)
    (hw : HasDerivAt w (-5 * w t + c) t) :
    HasDerivAt (fun s => streakResponse (Real.exp (s - T)) (u s) (v s) (w s))
      (streakResponse (Real.exp (t - T)) a b c) t := by
  have hx := ((hasDerivAt_id' t).sub_const T).exp
  have h₂ := hx.pow 2
  have h₅ := hx.pow 5
  unfold streakResponse
  convert! ((h₂.mul hu).sub (((hx.sub h₂).const_mul 6).mul hv)).sub
    (((h₂.sub h₅).const_mul 2).mul hw) using 1
  norm_num [Pi.pow_apply, Pi.sub_apply]
  ring

private theorem streak_segment (u v w : ℝ → ℝ) (T : ℝ)
    (hu : ∀ t ∈ Set.uIcc 0 T, HasDerivAt u (-2 * u t - 6 * (v t + w t)) t)
    (hv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt v (-v t) t)
    (hw : ∀ t ∈ Set.uIcc 0 T, HasDerivAt w (-5 * w t) t) :
    u T = streakResponse (Real.exp (-T)) (u 0) (v 0) (w 0) := by
  let f := fun s => streakResponse (Real.exp (s - T)) (u s) (v s) (w s)
  have h (t) (ht : t ∈ Set.uIcc 0 T) : HasDerivAt f 0 t := by
    have step := streakResponse_deriv T (a := 0) (b := 0) (c := 0)
      (by simpa using hu t ht) (by simpa using hv t ht) (by simpa using hw t ht)
    simpa [streakResponse, f] using step
  have he := (convex_uIcc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun t ht => (h t ht).hasDerivWithinAt)
    (by simp) Set.left_mem_uIcc Set.right_mem_uIcc
  have eq : f T = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))
  simpa [f, streakResponse] using eq

/-- Only the physical time slab from zero to the observation time is needed. -/
theorem streak_formula_Icc (u v w : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (-2 * u t - 6 * (v t + w t)) t)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt v (-v t) t)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt w (-5 * w t) t) :
    let x := Real.exp (-T)
    u T = x^2 * u 0 - 6 * (x - x^2) * v 0 - 2 * (x^2 - x^5) * w 0 := by
  apply streak_segment u v w T <;> rwa [Set.uIcc_of_le hT]

theorem streak_formula (u v w : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (-2 * u t - 6 * (v t + w t)) t)
    (hv : ∀ t, HasDerivAt v (-v t) t)
    (hw : ∀ t, HasDerivAt w (-5 * w t) t) (t : ℝ) :
    let x := Real.exp (-t)
    u t = x^2 * u 0 - 6 * (x - x^2) * v 0 - 2 * (x^2 - x^5) * w 0 :=
  streak_segment u v w t (fun s _ => hu s) (fun s _ => hv s) (fun s _ => hw s)

/-- Bounds on the three equation residuals. No continuity of the residuals
is required. -/
def StreakResiduals (T A B C : ℝ) (u v w : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∃ a b c : ℝ, |a| ≤ A ∧ |b| ≤ B ∧ |c| ≤ C ∧
    HasDerivAt u (-2 * u t - 6 * (v t + w t) + a) t ∧
    HasDerivAt v (-v t + b) t ∧ HasDerivAt w (-5 * w t + c) t

/-- Exact worst-case streak error at a fixed horizon for componentwise
uniform residual bounds. -/
def streakBudget (x A B C : ℝ) : ℝ :=
  (1 - x^2) / 2 * A + 3 * (1 - x)^2 * B + ((1 - x^2) - 2/5 * (1 - x^5)) * C

private theorem response_abs_le {x a b c A B C : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |streakResponse x a b c| ≤ streakResponse x A (-B) (-C) := by
  have h₂ : x^2 ≤ x := by simpa using pow_le_pow_of_le_one h₀ h₁ (show 1 ≤ 2 by decide)
  have h₅ : x^5 ≤ x^2 := pow_le_pow_of_le_one h₀ h₁ (by decide)
  have bound {r y Y : ℝ} (h : |y| ≤ Y) (hr : 0 ≤ r) : |r * y| ≤ r * Y := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h hr
  unfold streakResponse
  simp only [mul_neg, sub_neg_eq_add]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (bound ha (sq_nonneg _)) (bound hb ?_))) (bound hc ?_))
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr h₂)
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr h₅)

private theorem endpoint_le {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) : f 0 ≤ f T := by
  have mono : MonotoneOn f (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro t ht
      obtain ⟨_, hd, _⟩ := h t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, hd, _⟩ := h t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hd, hpos⟩ := h t (interior_subset ht)
      rwa [hd.deriv]
  exact mono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT

/-- A stationary state with residuals `(A, -B, -C)` realizes the largest
possible derivative of the pairing throughout the slab. -/
theorem streak_defect_bound {T A B C : ℝ} {u v w : ℝ → ℝ} (hT : 0 ≤ T)
    (h : StreakResiduals T A B C u v w) :
    |u T - streakResponse (Real.exp (-T)) (u 0) (v 0) (w 0)| ≤
      streakBudget (Real.exp (-T)) A B C := by
  let U := A / 2 + 3 * B + 3/5 * C
  let f := fun t => streakResponse (Real.exp (t - T)) (u t) (v t) (w t)
  let g := fun t => streakResponse (Real.exp (t - T)) U (-B) (-C / 5)
  have comparison (t) (ht : t ∈ Set.Icc 0 T) :
      ∃ d e : ℝ, HasDerivAt f d t ∧ HasDerivAt g e t ∧ |d| ≤ e := by
    obtain ⟨a, b, c, ha, hb, hc, hu, hv, hw⟩ := h t ht
    refine ⟨_, _, streakResponse_deriv T hu hv hw, ?_,
      response_abs_le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2))
        ha hb hc⟩
    apply streakResponse_deriv T (u := fun _ => U) (v := fun _ => -B)
      (w := fun _ => -C / 5)
    · convert! hasDerivAt_const t U using 1
      unfold U
      ring
    · convert! hasDerivAt_const t (-B) using 1
      ring
    · convert! hasDerivAt_const t (-C / 5) using 1
      ring
  have lo : (g + f) 0 ≤ (g + f) T := by
    apply endpoint_le hT
    intro t ht
    obtain ⟨_, _, hd, he, hde⟩ := comparison t ht
    exact ⟨_, he.add hd, by linarith only [(abs_le.mp hde).1]⟩
  have hi : (g - f) 0 ≤ (g - f) T := by
    apply endpoint_le hT
    intro t ht
    obtain ⟨_, _, hd, he, hde⟩ := comparison t ht
    exact ⟨_, he.sub hd, sub_nonneg.mpr (abs_le.mp hde).2⟩
  have err : |f T - f 0| ≤ g T - g 0 := by
    simp only [Pi.add_apply, Pi.sub_apply] at lo hi
    rw [abs_le]
    constructor <;> linarith only [lo, hi]
  have cost : g T - g 0 = streakBudget (Real.exp (-T)) A B C := by
    simp [g, U, streakResponse, streakBudget]
    ring
  rw [cost] at err
  simpa [f, streakResponse] using err

/-- For *every* initial triple, a single trajectory attains the budget at
all horizons. Shift the homogeneous solution by the stationary state of
the constant forcing `(A, -B, -C)`. -/
theorem streak_defect_sharp {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (u₀ v₀ w₀ : ℝ) :
    ∃ u v w : ℝ → ℝ, u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧
      ∀ T : ℝ, 0 ≤ T → StreakResiduals T A B C u v w ∧
        u T - streakResponse (Real.exp (-T)) u₀ v₀ w₀ = streakBudget (Real.exp (-T)) A B C := by
  let U := A / 2 + 3 * B + 3/5 * C
  let u := fun t => streakResponse (Real.exp (-t)) (u₀ - U) (v₀ + B) (w₀ + C/5) + U
  let v := fun t => Real.exp (-t) * (v₀ + B) - B
  let w := fun t => Real.exp (-t)^5 * (w₀ + C/5) - C/5
  refine ⟨u, v, w, by simp [u, streakResponse], by simp [v], by simp [w], ?_⟩
  intro T _
  constructor
  · intro t _
    refine ⟨A, -B, -C, (abs_of_nonneg hA).le, by simp [abs_of_nonneg hB],
      by simp [abs_of_nonneg hC], ?_⟩
    have hx := (hasDerivAt_id' t).neg.exp
    have h₂ := hx.pow 2
    have h₅ := hx.pow 5
    refine ⟨?_, ?_, ?_⟩
    · have du := ((h₂.mul_const (u₀ - U)).sub
        (((hx.sub h₂).const_mul 6).mul_const (v₀ + B))).sub
        (((h₂.sub h₅).const_mul 2).mul_const (w₀ + C/5))
      convert! du.add_const U using 1
      norm_num [u, v, w, U, streakResponse, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · convert! (hx.mul_const (v₀ + B)).sub_const B using 1
      simp [v]
      ring
    · convert! (h₅.mul_const (w₀ + C/5)).sub_const (C/5) using 1
      norm_num [w, Pi.neg_apply]
      ring
  · unfold u U streakResponse streakBudget
    ring

/-- Even for prescribed initial data the smallest error allowance valid
uniformly over all physical times is the limiting stationary response. -/
theorem streak_uniform_iff {A B C M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (u₀ v₀ w₀ : ℝ) :
    (∀ (T : ℝ) (u v w : ℝ → ℝ), 0 ≤ T → u 0 = u₀ → v 0 = v₀ → w 0 = w₀ →
      StreakResiduals T A B C u v w →
      |u T - streakResponse (Real.exp (-T)) u₀ v₀ w₀| ≤ M) ↔
      A / 2 + 3 * B + 3/5 * C ≤ M := by
  constructor
  · intro h
    obtain ⟨u, v, w, hu, hv, hw, sharp⟩ := streak_defect_sharp hA hB hC u₀ v₀ w₀
    have cont : Continuous (fun x => streakBudget x A B C) := by
      unfold streakBudget
      fun_prop
    have limit := (cont.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    have atZero : streakBudget 0 A B C ≤ M := by
      refine le_of_tendsto limit ((Filter.eventually_ge_atTop (0 : ℝ)).mono ?_)
      intro T hT
      obtain ⟨res, eq⟩ := sharp T hT
      change streakBudget (Real.exp (-T)) A B C ≤ M
      rw [← eq]
      exact (le_abs_self _).trans (h T u v w hT hu hv hw res)
    unfold streakBudget at atZero
    linarith only [atZero]
  · intro h T u v w hT hu hv hw res
    rw [← hu, ← hv, ← hw]
    refine (streak_defect_bound hT res).trans (le_trans ?_ h)
    let x := Real.exp (-T)
    have hx : 0 ≤ x := (Real.exp_pos _).le
    have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
    have h₂ : x^2 ≤ x := by simpa using pow_le_pow_of_le_one hx hx₁ (show 1 ≤ 2 by decide)
    have h₅ : x^5 ≤ x^2 := pow_le_pow_of_le_one hx hx₁ (by decide)
    change streakBudget x A B C ≤ _
    unfold streakBudget
    linarith only [mul_nonneg (sq_nonneg x) hA,
      mul_le_mul_of_nonneg_right (h₂.trans (show x ≤ 2 * x by linarith only [hx])) hB,
      mul_nonneg (sq_nonneg x) hC, mul_le_mul_of_nonneg_right h₅ hC]

end
end Navier.Shear

/-- info: 'Navier.Shear.streakResponse_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streakResponse_deriv

/-- info: 'Navier.Shear.streak_formula_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streak_formula_Icc

/-- info: 'Navier.Shear.streak_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streak_formula

/-- info: 'Navier.Shear.streak_defect_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streak_defect_bound

/-- info: 'Navier.Shear.streak_defect_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streak_defect_sharp

/-- info: 'Navier.Shear.streak_uniform_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.streak_uniform_iff
