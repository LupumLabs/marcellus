import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Peak times on a certified curvature interval

A rate increment adds a linear term to the sector log gain. The center slope
and uniform curvature bound leave an explicit margin for that increment.
All comparisons here are restricted to the same closed time interval.
-/

namespace Navier.Analysis.PeakCell

open Set Filter Topology

set_option autoImplicit false
noncomputable section

def tilt (f : ℝ → ℝ) (δ t : ℝ) : ℝ := f t + δ * t

structure Certificate (f : ℝ → ℝ) (l r s a c : ℝ) : Prop where
  center : s ∈ Ioo l r
  positive : 0 < c
  smooth : ∀ t ∈ Icc l r, DifferentiableAt ℝ f t
  smooth' : ∀ t ∈ Icc l r, DifferentiableAt ℝ (deriv f) t
  curvature : ∀ t ∈ Icc l r, deriv (deriv f) t ≤ -c
  slope : |deriv f s| ≤ a
  margin : a < c * min (s - l) (r - s)

variable {f : ℝ → ℝ} {l r s a c x y δ δ₁ δ₂ t₁ t₂ : ℝ}

namespace Certificate

variable (h : Certificate f l r s a c)

include h

private theorem secant (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (lt : x < y) :
    ∃ z ∈ Icc l r, deriv f y - deriv f x = deriv (deriv f) z * (y - x) := by
  have sub : Icc x y ⊆ Icc l r := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope (deriv f) lt
    (fun t ht => (h.smooth' t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (h.smooth' t (sub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  exact ⟨z, sub (Ioo_subset_Icc_self hz), ((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq).symm⟩

private theorem drop (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (le : x ≤ y) :
    c * (y - x) ≤ deriv f x - deriv f y := by
  rcases le.eq_or_lt with rfl | lt
  · simp
  obtain ⟨z, hz, eq⟩ := h.secant hx hy lt
  linarith only [eq, mul_le_mul_of_nonneg_right (h.curvature z hz) (sub_nonneg.mpr le)]

private theorem decrease (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (lt : x < y) :
    deriv f y < deriv f x :=
  sub_pos.mp ((mul_pos h.positive (sub_pos.mpr lt)).trans_le (h.drop hx hy lt.le))

/-- The margin pays for the center slope and the change of rate simultaneously. -/
theorem endpoint_signs (hd : |δ| < c * min (s - l) (r - s) - a) :
    0 < deriv f l + δ ∧ deriv f r + δ < 0 := by
  have hs := Ioo_subset_Icc_self h.center
  have lr := hs.1.trans hs.2
  obtain ⟨lo, hi⟩ := abs_le.mp h.slope
  obtain ⟨dn, up⟩ := abs_lt.mp hd
  constructor
  · have left := mul_le_mul_of_nonneg_left (min_le_left (s - l) (r - s)) h.positive.le
    linarith only [lo, dn, left, h.drop (left_mem_Icc.mpr lr) hs hs.1]
  · have right := mul_le_mul_of_nonneg_left (min_le_right (s - l) (r - s)) h.positive.le
    linarith only [hi, up, right, h.drop hs (right_mem_Icc.mpr lr) hs.2]

private theorem root (hd : |δ| < c * min (s - l) (r - s) - a) :
    ∃ t ∈ Ioo l r, deriv f t + δ = 0 := by
  obtain ⟨lo, hi⟩ := h.endpoint_signs hd
  have cont : ContinuousOn (deriv f) (Icc l r) :=
    fun t ht => (h.smooth' t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' (h.center.1.trans h.center.2).le cont
    (show -δ ∈ Icc (deriv f r) (deriv f l) from ⟨by linarith, by linarith⟩)
  refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, by linarith⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private theorem tilt_deriv (δ : ℝ) (hx : x ∈ Icc l r) :
    HasDerivAt (tilt f δ) (deriv f x + δ) x := by
  simpa only [tilt, mul_one] using!
    (h.smooth x hx).hasDerivAt.add ((hasDerivAt_id' x).const_mul δ)

private theorem strict_win (hx : x ∈ Icc l r) (eq : deriv f x + δ = 0)
    (hy : y ∈ Icc l r) (ne : y ≠ x) : tilt f δ y < tilt f δ x := by
  have cont : ContinuousOn (tilt f δ) (Icc l r) :=
    fun t ht => (h.tilt_deriv δ ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne ne with lt | gt
  · have sub : Icc y x ⊆ Icc l r := Icc_subset_Icc hy.1 hx.2
    refine strictMonoOn_of_deriv_pos (convex_Icc y x) (cont.mono sub) ?_
      (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt
    rw [interior_Icc]
    intro t ht
    have mem := sub (Ioo_subset_Icc_self ht)
    rw [(h.tilt_deriv δ mem).deriv]
    linarith only [h.decrease mem hx ht.2, eq]
  · have sub : Icc x y ⊆ Icc l r := Icc_subset_Icc hx.1 hy.2
    refine strictAntiOn_of_deriv_neg (convex_Icc x y) (cont.mono sub) ?_
      (left_mem_Icc.mpr gt.le) (right_mem_Icc.mpr gt.le) gt
    rw [interior_Icc]
    intro t ht
    have mem := sub (Ioo_subset_Icc_self ht)
    rw [(h.tilt_deriv δ mem).deriv]
    linarith only [h.decrease hx mem ht.1, eq]

theorem winner (hd : |δ| < c * min (s - l) (r - s) - a) :
    ∃ t ∈ Ioo l r, deriv f t + δ = 0 ∧ IsMaxOn (tilt f δ) (Icc l r) t ∧
      ∀ u ∈ Icc l r, u ≠ t → tilt f δ u < tilt f δ t := by
  obtain ⟨t, ht, eq⟩ := h.root hd
  have win := fun u hu ne => h.strict_win (y := u) (Ioo_subset_Icc_self ht) eq hu ne
  refine ⟨t, ht, eq, ?_, win⟩
  intro u hu
  by_cases same : u = t
  · exact (congrArg (tilt f δ) same).le
  · exact (win u hu same).le

theorem stationary (hd : |δ| < c * min (s - l) (r - s) - a)
    (hx : x ∈ Icc l r) (hw : IsMaxOn (tilt f δ) (Icc l r) x) :
    x ∈ Ioo l r ∧ deriv f x + δ = 0 := by
  obtain ⟨t, ht, eq, _, win⟩ := h.winner hd
  have same : x = t := by_contra fun ne => (win x hx ne).not_ge (hw (Ioo_subset_Icc_self ht))
  exact same.symm ▸ And.intro ht eq

theorem unique (hd : |δ| < c * min (s - l) (r - s) - a) :
    ∃! t, t ∈ Icc l r ∧ IsMaxOn (tilt f δ) (Icc l r) t := by
  obtain ⟨t, ht, _, peak, win⟩ := h.winner hd
  refine ⟨t, ⟨Ioo_subset_Icc_self ht, peak⟩, ?_⟩
  exact fun u hu => by_contra fun ne =>
    (win u hu.1 ne).not_ge (hu.2 (Ioo_subset_Icc_self ht))

private theorem response (ht₁ : t₁ ∈ Icc l r) (eq₁ : deriv f t₁ + δ₁ = 0)
    (ht₂ : t₂ ∈ Icc l r) (eq₂ : deriv f t₂ + δ₂ = 0) (hd : δ₁ ≤ δ₂) :
    t₁ ≤ t₂ ∧ t₂ - t₁ ≤ (δ₂ - δ₁) / c := by
  have le : t₁ ≤ t₂ := by
    by_contra! lt
    linarith only [h.decrease ht₂ ht₁ lt, eq₁, eq₂, hd]
  refine ⟨le, (le_div_iff₀ h.positive).mpr ?_⟩
  linarith only [h.drop ht₁ ht₂ le, eq₁, eq₂]

theorem lipschitz (hd₁ : |δ₁| < c * min (s - l) (r - s) - a)
    (hd₂ : |δ₂| < c * min (s - l) (r - s) - a)
    (ht₁ : t₁ ∈ Icc l r) (hw₁ : IsMaxOn (tilt f δ₁) (Icc l r) t₁)
    (ht₂ : t₂ ∈ Icc l r) (hw₂ : IsMaxOn (tilt f δ₂) (Icc l r) t₂) :
    |t₁ - t₂| ≤ |δ₁ - δ₂| / c := by
  have eq₁ := (h.stationary hd₁ ht₁ hw₁).2
  have eq₂ := (h.stationary hd₂ ht₂ hw₂).2
  rcases le_total δ₁ δ₂ with le | le
  · obtain ⟨ord, bound⟩ := h.response ht₁ eq₁ ht₂ eq₂ le
    rwa [abs_sub_comm, abs_sub_comm δ₁, abs_of_nonneg (sub_nonneg.mpr ord),
      abs_of_nonneg (sub_nonneg.mpr le)]
  · obtain ⟨ord, bound⟩ := h.response ht₂ eq₂ ht₁ eq₁ le
    rwa [abs_of_nonneg (sub_nonneg.mpr ord), abs_of_nonneg (sub_nonneg.mpr le)]

/-- With the lower curvature bound, the inverse slope lies in [1, 1/c]
for every pair of distinct admissible rates. -/
theorem ordered_shift (lower : ∀ t ∈ Icc l r, -1 ≤ deriv (deriv f) t)
    (hd₁ : |δ₁| < c * min (s - l) (r - s) - a)
    (hd₂ : |δ₂| < c * min (s - l) (r - s) - a)
    (ht₁ : t₁ ∈ Icc l r) (hw₁ : IsMaxOn (tilt f δ₁) (Icc l r) t₁)
    (ht₂ : t₂ ∈ Icc l r) (hw₂ : IsMaxOn (tilt f δ₂) (Icc l r) t₂) (hd : δ₁ ≤ δ₂) :
    δ₂ - δ₁ ≤ t₂ - t₁ ∧ t₂ - t₁ ≤ (δ₂ - δ₁) / c := by
  have eq₁ := (h.stationary hd₁ ht₁ hw₁).2
  have eq₂ := (h.stationary hd₂ ht₂ hw₂).2
  obtain ⟨ord, bound⟩ := h.response ht₁ eq₁ ht₂ eq₂ hd
  refine ⟨?_, bound⟩
  rcases ord.eq_or_lt with rfl | lt
  · linarith only [eq₁, eq₂]
  obtain ⟨z, hz, eq⟩ := h.secant ht₁ ht₂ lt
  linarith only [eq₁, eq₂, eq, mul_le_mul_of_nonneg_right (lower z hz) (sub_nonneg.mpr ord)]

/-- The argmax is differentiable in the rate, without a continuity assumption
on the second derivative. Values outside the open rate interval are arbitrary. -/
theorem continuation (lower : ∀ t ∈ Icc l r, -1 ≤ deriv (deriv f) t) :
    ∃ T : ℝ → ℝ, ∀ δ : ℝ, |δ| < c * min (s - l) (r - s) - a →
      T δ ∈ Ioo l r ∧ IsMaxOn (tilt f δ) (Icc l r) (T δ) ∧
      HasDerivAt T (-deriv (deriv f) (T δ))⁻¹ δ ∧ deriv T δ ∈ Icc 1 (1 / c) := by
  let m := c * min (s - l) (r - s) - a
  let T (δ : ℝ) := if hd : |δ| < m then (h.winner hd).choose else s
  have spec (δ : ℝ) (hd : |δ| < m) :
      T δ ∈ Ioo l r ∧ deriv f (T δ) + δ = 0 ∧ IsMaxOn (tilt f δ) (Icc l r) (T δ) := by
    have win := (h.winner hd).choose_spec
    simpa only [T, dif_pos hd] using And.intro win.1 (And.intro win.2.1 win.2.2.1)
  refine ⟨T, fun δ hd => ?_⟩
  obtain ⟨ht, _, win⟩ := spec δ hd
  have mem := Ioo_subset_Icc_self ht
  have near : ∀ᶠ u in 𝓝 δ, |u| < m := continuous_abs.continuousAt.eventually_lt_const hd
  have cont : ContinuousAt T δ := by
    refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
    filter_upwards [near, Metric.ball_mem_nhds δ (mul_pos hε h.positive)] with u hu close
    obtain ⟨tu, _, wu⟩ := spec u hu
    rw [Metric.mem_ball, Real.dist_eq] at close
    rw [Real.dist_eq]
    exact (h.lipschitz hu hd (Ioo_subset_Icc_self tu) wu mem win).trans_lt
      ((div_lt_iff₀ h.positive).mpr close)
  have bound : c ≤ -deriv (deriv f) (T δ) := le_neg.mpr (h.curvature _ mem)
  have pos := h.positive.trans_le bound
  have inv : HasDerivAt T (-deriv (deriv f) (T δ))⁻¹ δ := by
    apply HasDerivAt.of_local_left_inverse cont (h.smooth' _ mem).hasDerivAt.neg pos.ne'
    filter_upwards [near] with u hu
    change -deriv f (T u) = u
    linarith only [(spec u hu).2.1]
  refine ⟨ht, win, inv, ?_⟩
  rw [inv.deriv, one_div]
  exact ⟨(one_le_inv₀ pos).mpr (neg_le.mp (lower _ mem)), inv_anti₀ h.positive bound⟩

end Certificate

theorem peak_cell_certificate
    (smooth : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, DifferentiableAt ℝ f t)
    (smooth' : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, DifferentiableAt ℝ (deriv f) t)
    (curvature : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, deriv (deriv f) t ≤ -0.49)
    (slope : |deriv f 0.27609| ≤ 0.00000344) :
    Certificate f 0.27608 0.27610 0.27609 0.00000344 0.49 where
  center := by norm_num
  positive := by norm_num
  smooth := smooth
  smooth' := smooth'
  curvature := curvature
  slope := slope
  margin := by norm_num

theorem peak_cell_margin (hd : |δ| < 0.0000014) :
    |δ| < 0.49 * min (0.27609 - 0.27608) (0.27610 - 0.27609) - 0.00000344 :=
  hd.trans (by norm_num)

theorem peak_cell_winner
    (smooth : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, DifferentiableAt ℝ f t)
    (smooth' : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, DifferentiableAt ℝ (deriv f) t)
    (curvature : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, deriv (deriv f) t ≤ -0.49)
    (slope : |deriv f 0.27609| ≤ 0.00000344) (hd : |δ| < 0.0000014) :
    ∃ t ∈ Ioo (0.27608 : ℝ) 0.27610, deriv f t + δ = 0 ∧
      IsMaxOn (tilt f δ) (Icc 0.27608 0.27610) t ∧
      ∀ u ∈ Icc (0.27608 : ℝ) 0.27610, u ≠ t → tilt f δ u < tilt f δ t :=
  (peak_cell_certificate smooth smooth' curvature slope).winner (peak_cell_margin hd)

theorem peak_cell_continuation (h : Certificate f 0.27608 0.27610 0.27609 0.00000344 0.49)
    (lower : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, -1 ≤ deriv (deriv f) t) :
    ∃ T : ℝ → ℝ, ∀ δ : ℝ, |δ| < 0.0000014 →
      T δ ∈ Ioo (0.27608 : ℝ) 0.27610 ∧ IsMaxOn (tilt f δ) (Icc 0.27608 0.27610) (T δ) ∧
      HasDerivAt T (-deriv (deriv f) (T δ))⁻¹ δ ∧ deriv T δ ∈ Icc 1 (100 / 49) := by
  obtain ⟨T, spec⟩ := h.continuation lower
  refine ⟨T, fun δ hd => ?_⟩
  rw [show (100 : ℝ) / 49 = 1 / 0.49 by norm_num]
  exact spec δ (peak_cell_margin hd)

end
end Navier.Analysis.PeakCell

/-- info: 'Navier.Analysis.PeakCell.Certificate.endpoint_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.endpoint_signs

/-- info: 'Navier.Analysis.PeakCell.Certificate.winner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.winner

/-- info: 'Navier.Analysis.PeakCell.Certificate.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.stationary

/-- info: 'Navier.Analysis.PeakCell.Certificate.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.unique

/-- info: 'Navier.Analysis.PeakCell.Certificate.lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.lipschitz

/-- info: 'Navier.Analysis.PeakCell.Certificate.ordered_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.ordered_shift

/-- info: 'Navier.Analysis.PeakCell.Certificate.continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.Certificate.continuation

/-- info: 'Navier.Analysis.PeakCell.peak_cell_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.peak_cell_certificate

/-- info: 'Navier.Analysis.PeakCell.peak_cell_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.peak_cell_margin

/-- info: 'Navier.Analysis.PeakCell.peak_cell_winner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.peak_cell_winner

/-- info: 'Navier.Analysis.PeakCell.peak_cell_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakCell.peak_cell_continuation
