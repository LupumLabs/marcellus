import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.GCongr

/-!
# First positive parity roots for the sharp Hall cell

With `x = k/4`, the two collision equations are `tan x = -tanh x` and
`tan x = tanh x`. We use their continuous determinants, including at
the poles. A quarter-period shift reduces both sign tests to bounding
an exponential. Derivatives exclude earlier positive zeros.
-/

namespace Mhd.HallReversal.Collision

open Real Set

noncomputable section

def evenDet (x : ℝ) := sin x * cosh x + cos x * sinh x
def oddDet (x : ℝ) := sin x * cosh x - cos x * sinh x

def EvenRoot (x : ℝ) : Prop := 0 < x ∧ tan x = -tanh x
def OddRoot (x : ℝ) : Prop := 0 < x ∧ tan x = tanh x

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)

private theorem even_iff {x : ℝ} (hc : cos x ≠ 0) :
    tan x = -tanh x ↔ evenDet x = 0 := by
  rw [tan_eq_sin_div_cos, tanh_eq_sinh_div_cosh, ← neg_div,
    div_eq_div_iff hc (cosh_pos _).ne', evenDet]
  constructor <;> intro h <;> linarith

private theorem odd_iff {x : ℝ} (hc : cos x ≠ 0) :
    tan x = tanh x ↔ oddDet x = 0 := by
  rw [tan_eq_sin_div_cos, tanh_eq_sinh_div_cosh, div_eq_div_iff hc (cosh_pos _).ne',
    oddDet, sub_eq_zero, mul_comm (cos x)]

theorem EvenRoot.det {x : ℝ} (h : EvenRoot x) : evenDet x = 0 := by
  have hc : cos x ≠ 0 := by
    intro hc
    have ht := h.2
    rw [tan_eq_sin_div_cos, hc, div_zero] at ht
    linarith [tanh_pos h.1]
  exact (even_iff hc).mp h.2

theorem OddRoot.det {x : ℝ} (h : OddRoot x) : oddDet x = 0 := by
  have hc : cos x ≠ 0 := by
    intro hc
    have ht := h.2
    rw [tan_eq_sin_div_cos, hc, div_zero] at ht
    linarith [tanh_pos h.1]
  exact (odd_iff hc).mp h.2

private theorem even_deriv (x : ℝ) : HasDerivAt evenDet (2 * cos x * cosh x) x := by
  convert! ((hasDerivAt_sin x).mul (hasDerivAt_cosh x)).add
    ((hasDerivAt_cos x).mul (hasDerivAt_sinh x)) using 1
  ring

private theorem odd_deriv (x : ℝ) : HasDerivAt oddDet (2 * sin x * sinh x) x := by
  convert! ((hasDerivAt_sin x).mul (hasDerivAt_cosh x)).sub
    ((hasDerivAt_cos x).mul (hasDerivAt_sinh x)) using 1
  ring

/-- Factorization of the periodic trace at k = 4x. -/
theorem trace_factor (x : ℝ) :
    cos (2 * x) * cosh (2 * x) = 1 - 2 * evenDet x * oddDet x := by
  rw [cos_two_mul', cosh_two_mul, evenDet, oddDet]
  have h := congrArg (fun z : ℝ ↦ z * (cosh x ^ 2 - sinh x ^ 2)) (sin_sq_add_cos_sq x)
  linarith only [h, cosh_sq_sub_sinh_sq x]

private theorem trace_cos_ne {x : ℝ} (ht : cos (2 * x) * cosh (2 * x) = 1) :
    cos x ≠ 0 := by
  intro hz
  rw [cos_two_mul, hz] at ht
  linarith [cosh_pos (2 * x)]

theorem trace_iff {x : ℝ} (hx : 0 < x) :
    cos (2 * x) * cosh (2 * x) = 1 ↔ EvenRoot x ∨ OddRoot x := by
  constructor
  · intro ht
    have hc := trace_cos_ne ht
    rw [trace_factor] at ht
    have hzero : evenDet x * oddDet x = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl ⟨hx, (even_iff hc).mpr h⟩
    · exact Or.inr ⟨hx, (odd_iff hc).mpr h⟩
  · rw [trace_factor]
    rintro (h | h)
    · simp [h.det]
    · simp [h.det]

/-- Every positive sharp characteristic root is simple in the quarter-wave variable. -/
theorem trace_deriv_ne {x : ℝ} (hx : 0 < x) (ht : cos (2 * x) * cosh (2 * x) = 1) :
    deriv (fun t ↦ cos (2 * t) * cosh (2 * t)) x ≠ 0 := by
  have hc := trace_cos_ne ht
  have hs := (sinh_pos_iff.mpr hx).ne'
  have hd := ((even_deriv x).const_mul 2).mul (odd_deriv x)
  have heq : (fun t ↦ cos (2 * t) * cosh (2 * t)) =
      (fun t ↦ (1 : ℝ)) - ((fun t ↦ 2 * evenDet t) * oddDet) :=
    funext trace_factor
  rw [heq, ((hasDerivAt_const x (1 : ℝ)).sub hd).deriv]
  rcases (trace_iff hx).mp ht with h | h
  · have ho : oddDet x ≠ 0 := by
      intro hz
      linarith [(odd_iff hc).mpr hz, h.2, tanh_pos hx]
    simp [h.det, ho, hc, (cosh_pos x).ne']
  · have he : evenDet x ≠ 0 := by
      intro hz
      linarith [(even_iff hc).mpr hz, h.2, tanh_pos hx]
    have hsin : sin x ≠ 0 := by
      intro hz
      have hz' := h.det
      simp [oddDet, hz, hc, hs] at hz'
    simp [h.det, he, hsin, hs]

private theorem even_continuous : Continuous evenDet :=
  continuous_iff_continuousAt.mpr fun x ↦ (even_deriv x).continuousAt

private theorem odd_continuous : Continuous oddDet :=
  continuous_iff_continuousAt.mpr fun x ↦ (odd_deriv x).continuousAt

private theorem even_rising : StrictMonoOn evenDet (Icc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) even_continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(even_deriv x).deriv]
  have hc := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos], hx.2⟩
  positivity

private theorem odd_rising : StrictMonoOn oddDet (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) odd_continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(odd_deriv x).deriv]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_mem_Ioo hx)) (sinh_pos_iff.mpr hx.1)

private theorem even_falling : StrictAntiOn evenDet (Icc (π / 2) (3 * π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) even_continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(even_deriv x).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) (cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith)))
    (cosh_pos _)

private theorem odd_falling : StrictAntiOn oddDet (Icc π (2 * π)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) odd_continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(odd_deriv x).deriv]
  have hs := sin_pos_of_mem_Ioo (x := x - π) ⟨by linarith, by linarith⟩
  rw [sin_sub_pi] at hs
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith))
    (sinh_pos_iff.mpr (by linarith [pi_pos]))

theorem EvenRoot.lower {x : ℝ} (h : EvenRoot x) : π / 2 < x := by
  by_contra! hx
  have hh := even_rising (left_mem_Icc.mpr (by positivity)) ⟨h.1.le, hx⟩ h.1
  rw [h.det] at hh
  simp [evenDet] at hh

theorem OddRoot.lower {x : ℝ} (h : OddRoot x) : π < x := by
  by_contra! hx
  have hh := odd_rising (left_mem_Icc.mpr pi_pos.le) ⟨h.1.le, hx⟩ h.1
  rw [h.det] at hh
  simp [oddDet] at hh

theorem EvenRoot.unique_below {x y : ℝ} (hx : EvenRoot x) (hy : EvenRoot y)
    (bx : x ≤ 3 * π / 2) (by' : y ≤ 3 * π / 2) : x = y :=
  even_falling.injOn ⟨hx.lower.le, bx⟩ ⟨hy.lower.le, by'⟩ (hx.det.trans hy.det.symm)

theorem OddRoot.unique_below {x y : ℝ} (hx : OddRoot x) (hy : OddRoot y)
    (bx : x ≤ 2 * π) (by' : y ≤ 2 * π) : x = y :=
  odd_falling.injOn ⟨hx.lower.le, bx⟩ ⟨hy.lower.le, by'⟩ (hx.det.trans hy.det.symm)

/- At x = π ± (π/4 - z) the two determinants have opposite signs. -/
private def shifted (x z : ℝ) :=
  √2 / 2 * (cos z * exp (-x) - sin z * exp x)

private theorem even_shift (z : ℝ) :
    evenDet (3 * π / 4 + z) = shifted (3 * π / 4 + z) z := by
  rw [show 3 * π / 4 + z = π - (π / 4 - z) by ring, evenDet, sin_pi_sub, cos_pi_sub,
    sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four, sinh_eq, cosh_eq, shifted]
  ring

private theorem odd_shift (z : ℝ) :
    oddDet (5 * π / 4 - z) = -shifted (5 * π / 4 - z) z := by
  rw [show 5 * π / 4 - z = π / 4 - z + π by ring, oddDet, sin_add_pi, cos_add_pi,
    sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four, sinh_eq, cosh_eq, shifted]
  ring

private theorem shifted_pos (x : ℝ) : 0 < shifted x 0 := by
  simp only [shifted, cos_zero, sin_zero, one_mul, zero_mul, sub_zero]
  positivity

private theorem shifted_neg {x z : ℝ} (hz : 0 < z) (hz' : z < π / 2)
    (he : exp (-2 * x) < z) : shifted x z < 0 := by
  have ht := he.trans (lt_tan hz hz')
  rw [tan_eq_sin_div_cos, show -2 * x = -x - x by ring, exp_sub] at ht
  have hc := cos_pos_of_mem_Ioo (x := z) ⟨by linarith [pi_pos], hz'⟩
  have hh := (div_lt_div_iff₀ (exp_pos x) hc).mp ht
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (by linarith))

private theorem even_endpoint : evenDet (3 * π / 4 + 0.009) < 0 := by
  rw [even_shift]
  apply shifted_neg (by norm_num) (by linarith [pi_gt_three])
  calc
    _ < exp (5 * (-1) + 0.27) := exp_lt_exp.mpr (by linarith [pi_gt_d4])
    _ = exp (-1) ^ 5 * exp 0.27 := by rw [exp_add, ← exp_nat_mul]; norm_num
    _ < 0.3678794412 ^ 5 * 1.31 := by
      gcongr
      · exact exp_neg_one_lt_d9
      · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ < _ := by norm_num

private theorem odd_endpoint : 0 < oddDet (5 * π / 4 - 0.0005) := by
  rw [odd_shift, neg_pos]
  apply shifted_neg (by norm_num) (by linarith [pi_gt_three])
  calc
    _ < exp (8 * (-1) + 0.15) := exp_lt_exp.mpr (by linarith [pi_gt_d4])
    _ = exp (-1) ^ 8 * exp 0.15 := by rw [exp_add, ← exp_nat_mul]; norm_num
    _ < 0.3678794412 ^ 8 * 1.17 := by
      gcongr
      · exact exp_neg_one_lt_d9
      · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ < _ := by norm_num

/-- Existence and localization concern the least positive root, not an arbitrary zero. -/
theorem exists_first_even :
    ∃ x : ℝ, IsLeast {y | EvenRoot y} x ∧ x ∈ Ioo 2.356 2.3652 := by
  have ha : 0 < evenDet (3 * π / 4) := by
    simpa only [add_zero] using
      (show 0 < evenDet (3 * π / 4 + 0) by rw [even_shift]; exact shifted_pos _)
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Ioo'
    (show 3 * π / 4 ≤ 3 * π / 4 + 0.009 by linarith)
    even_continuous.continuousOn (show 0 ∈ Ioo _ _ from ⟨even_endpoint, ha⟩)
  rw [mem_Ioo] at hx
  have hb : x ∈ Ioo 2.356 2.3652 :=
    ⟨by linarith [pi_gt_d4], by linarith [pi_lt_d4]⟩
  have hc := cos_neg_of_pi_div_two_lt_of_lt (x := x)
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have hr : EvenRoot x := ⟨by linarith [pi_gt_three], (even_iff hc.ne).mpr hzero⟩
  refine ⟨x, ⟨hr, ?_⟩, hb⟩
  intro y hy
  by_contra! hlt
  have hbound : x ≤ 3 * π / 2 := by linarith [pi_gt_three]
  exact hlt.ne' (hr.unique_below hy hbound (hlt.le.trans hbound))

theorem exists_first_odd :
    ∃ x : ℝ, IsLeast {y | OddRoot y} x ∧ x ∈ Ioo 3.92648 3.927 := by
  have hb : oddDet (5 * π / 4) < 0 := by
    simpa only [sub_zero] using
      (show oddDet (5 * π / 4 - 0) < 0 by rw [odd_shift, neg_lt_zero]; exact shifted_pos _)
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Ioo'
    (show 5 * π / 4 - 0.0005 ≤ 5 * π / 4 by linarith)
    odd_continuous.continuousOn (show 0 ∈ Ioo _ _ from ⟨hb, odd_endpoint⟩)
  rw [mem_Ioo] at hx
  have ha : x ∈ Ioo 3.92648 3.927 :=
    ⟨by linarith [pi_gt_d6], by linarith [pi_lt_d4]⟩
  have hc := cos_neg_of_pi_div_two_lt_of_lt (x := x)
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have hr : OddRoot x := ⟨by linarith [pi_gt_three], (odd_iff hc.ne).mpr hzero⟩
  refine ⟨x, ⟨hr, ?_⟩, ha⟩
  intro y hy
  by_contra! hlt
  have hbound : x ≤ 2 * π := by linarith [pi_gt_three]
  exact hlt.ne' (hr.unique_below hy hbound (hlt.le.trans hbound))

/-- The two positive numbers in these definitions are fixed independently of resolution. -/
def firstEven : ℝ := exists_first_even.choose
def firstOdd : ℝ := exists_first_odd.choose

theorem firstEven_least : IsLeast {y | EvenRoot y} firstEven :=
  exists_first_even.choose_spec.1

theorem firstOdd_least : IsLeast {y | OddRoot y} firstOdd :=
  exists_first_odd.choose_spec.1

theorem firstEven_bounds : firstEven ∈ Ioo 2.356 2.3652 :=
  exists_first_even.choose_spec.2

theorem firstOdd_bounds : firstOdd ∈ Ioo 3.92648 3.927 :=
  exists_first_odd.choose_spec.2

end

end Mhd.HallReversal.Collision
