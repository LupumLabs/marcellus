import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Onset of transient amplification for a shear readout

For the streak sensor at (0,1,1), factor the difference from the initial
squared gain by the decay loss 1 − x⁴, where x = exp (−t). Maximizing the
remaining ratio gives the first shear amplitude at which a later time ties
the initial time. This optimization is independent of the amplitude.
-/

namespace Navier.Shear.Design

open Real Set

set_option autoImplicit false
noncomputable section

/-- Squared readout norm in the decay coordinate. -/
def gain (A x : ℝ) : ℝ :=
  x ^ 4 + (A / 2 * (x - x ^ 2)) ^ 2 + (A / 6 * (x ^ 2 - x ^ 5)) ^ 2 / 5

private def num (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) * (45 + x ^ 2 * (1 + x + x ^ 2) ^ 2)

private def den (x : ℝ) : ℝ := 180 * (1 + x + x ^ 2 + x ^ 3)

/-- Shear contribution per unit of decay loss, continuously extended to time zero. -/
def ratio (x : ℝ) : ℝ := num x / den x

/-- The derivative of the ratio has the opposite sign on the open unit interval. -/
def onsetPoly (x : ℝ) : ℝ :=
  3 * x ^ 10 + 6 * x ^ 9 + 9 * x ^ 8 + 9 * x ^ 7 + 4 * x ^ 6 -
    x ^ 5 - 6 * x ^ 4 + 41 * x ^ 3 + 43 * x ^ 2 + 45 * x - 45

variable {x y A p : ℝ}

private theorem den_pos (hx : 0 ≤ x) : 0 < den x := by unfold den; positivity

theorem gain_factor (A : ℝ) (hx : 0 ≤ x) :
    gain A x - 1 = (1 - x ^ 4) * (A ^ 2 * ratio x - 1) := by
  unfold gain ratio
  have hd := (den_pos hx).ne'
  field_simp
  unfold num den
  ring

private theorem ratio_deriv (hx : 0 ≤ x) :
    HasDerivAt ratio (-(360 * x) * onsetPoly x / den x ^ 2) x := by
  have h := hasDerivAt_id' x
  have hn := ((h.pow 2).mul (h.const_sub 1)).mul
    (((h.pow 2).mul (((h.const_add 1).add (h.pow 2)).pow 2)).const_add 45)
  have hd := ((((h.const_add 1).add (h.pow 2)).add (h.pow 3)).const_mul 180)
  refine (hn.div hd (den_pos hx).ne').congr_deriv ?_
  unfold onsetPoly den
  norm_num
  ring

theorem onsetPoly_strictMono : StrictMonoOn onsetPoly (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold onsetPoly; fun_prop) ?_
  rw [interior_Icc]
  intro x hx
  have h := hasDerivAt_id' x
  have d := (((((((((((h.pow 10).const_mul 3).add ((h.pow 9).const_mul 6)).add
    ((h.pow 8).const_mul 9)).add ((h.pow 7).const_mul 9)).add ((h.pow 6).const_mul 4)).sub
    (h.pow 5)).sub ((h.pow 4).const_mul 6)).add ((h.pow 3).const_mul 41)).add
    ((h.pow 2).const_mul 43)).add (h.const_mul 45)).sub_const 45
  rw [show deriv onsetPoly x = _ from d.deriv]
  norm_num
  have h₀ := hx.1
  have h₁ : x ^ 4 ≤ 1 := pow_le_one₀ h₀.le hx.2.le
  have h₂ : x ^ 3 ≤ 1 := pow_le_one₀ h₀.le hx.2.le
  linarith only [h₁, h₂, show 0 < 30 * x ^ 9 + 54 * x ^ 8 + 72 * x ^ 7 +
    63 * x ^ 6 + 24 * x ^ 5 + 123 * x ^ 2 + 86 * x by positivity]

theorem onset_root : ∃ p ∈ Icc (0.55508059909 : ℝ) 0.55508059910, onsetPoly p = 0 := by
  refine intermediate_value_Icc (by norm_num) (by unfold onsetPoly; fun_prop) ?_
  norm_num [onsetPoly]

private theorem ratio_peak (hp : p ∈ Ioo 0 1) (root : onsetPoly p = 0)
    (hx : x ∈ Icc 0 1) (ne : x ≠ p) : ratio x < ratio p := by
  have cont : ContinuousOn ratio (Icc 0 1) :=
    fun _ hz => (ratio_deriv hz.1).continuousAt.continuousWithinAt
  have hp' := Ioo_subset_Icc_self hp
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 p)
      (cont.mono (Icc_subset_Icc le_rfl hp.2.le)) ?_
      ⟨hx.1, lt.le⟩ (right_mem_Icc.mpr hp.1.le) lt
    rw [interior_Icc]
    intro z hz
    have h := onsetPoly_strictMono ⟨hz.1.le, hz.2.le.trans hp.2.le⟩ hp' hz.2
    rw [root] at h
    rw [(ratio_deriv hz.1.le).deriv]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (by have := hz.1; positivity)) h)
      (sq_pos_of_pos (den_pos hz.1.le))
  · refine strictAntiOn_of_deriv_neg (convex_Icc p 1)
      (cont.mono (Icc_subset_Icc hp.1.le le_rfl)) ?_
      (left_mem_Icc.mpr hp.2.le) ⟨gt.le, hx.2⟩ gt
    rw [interior_Icc]
    intro z hz
    have h₀ := hp.1.trans hz.1
    have h := onsetPoly_strictMono hp' ⟨h₀.le, hz.2.le⟩ hz.1
    rw [root] at h
    rw [(ratio_deriv h₀.le).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) h)
      (sq_pos_of_pos (den_pos h₀.le))

/-- Decay coordinate of the first positive-time tie. -/
def onset : ℝ := onset_root.choose

theorem onset_spec : onset ∈ Icc (0.55508059909 : ℝ) 0.55508059910 ∧ onsetPoly onset = 0 :=
  onset_root.choose_spec

theorem onset_mem : onset ∈ Ioo 0 1 :=
  ⟨lt_of_lt_of_le (by norm_num) onset_spec.1.1, lt_of_le_of_lt onset_spec.1.2 (by norm_num)⟩

private theorem num_pos : 0 < num onset := by
  have h := onset_mem.1
  have h' := sub_pos.mpr onset_mem.2
  unfold num
  positivity

/-- Critical magnitude of the sinusoidal shear. -/
def critical : ℝ := √(den onset / num onset)

theorem critical_bounds : critical ∈ Ioo (7.61432750 : ℝ) 7.61432752 := by
  obtain ⟨lo, hi⟩ := onset_spec.1
  have hp := onset_mem.1
  have hq := sub_pos.mpr onset_mem.2
  let L : ℝ := 0.55508059909
  let U : ℝ := 0.55508059910
  have hl : 0 < L := by norm_num [L]
  have hu : 0 < 1 - U := by norm_num [U]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ num_pos]
    calc
      _ ≤ 7.61432750 ^ 2 * (U ^ 2 * (1 - L) * (45 + U ^ 2 * (1 + U + U ^ 2) ^ 2)) := by
        unfold num
        gcongr
      _ < den L := by norm_num [den, L, U]
      _ ≤ _ := by unfold den; gcongr
  · rw [critical, Real.sqrt_lt' (by norm_num), div_lt_iff₀ num_pos]
    calc
      _ ≤ den U := by unfold den; gcongr
      _ < 7.61432752 ^ 2 * (L ^ 2 * (1 - U) * (45 + L ^ 2 * (1 + L + L ^ 2) ^ 2)) := by
        norm_num [den, L, U]
      _ ≤ _ := by unfold num; gcongr

theorem critical_pos : 0 < critical := lt_trans (by norm_num) critical_bounds.1

theorem critical_ratio : critical ^ 2 * ratio onset = 1 := by
  have hd := den_pos onset_mem.1.le
  rw [critical, Real.sq_sqrt (div_pos hd num_pos).le, ratio]
  exact div_mul_div_cancel₀ num_pos.ne' |>.trans (div_self hd.ne')

private theorem ratio_pos : 0 < ratio onset := div_pos num_pos (den_pos onset_mem.1.le)

private theorem loss_pos (hx : x ∈ Ico 0 1) : 0 < 1 - x ^ 4 :=
  sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by decide))

theorem subcritical (h : |A| < critical) (hx : x ∈ Ico 0 1) : gain A x < 1 := by
  have le : ratio x ≤ ratio onset := by
    by_cases eq : x = onset
    · rw [eq]
    exact (ratio_peak onset_mem onset_spec.2 ⟨hx.1, hx.2.le⟩ eq).le
  have lt := (sq_lt_sq₀ (abs_nonneg _) critical_pos.le).mpr h
  rw [sq_abs] at lt
  apply sub_neg.mp
  rw [gain_factor A hx.1]
  refine mul_neg_of_pos_of_neg (loss_pos hx) (sub_neg.mpr ?_)
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg A)).trans_lt
    ((mul_lt_mul_of_pos_right lt ratio_pos).trans_eq critical_ratio)

theorem critical_tie (h : |A| = critical) : gain A onset = 1 := by
  apply sub_eq_zero.mp
  rw [gain_factor A onset_mem.1.le, ← sq_abs A, h, critical_ratio, sub_self, mul_zero]

theorem critical_strict (h : |A| = critical) (hx : x ∈ Ico 0 1) (ne : x ≠ onset) :
    gain A x < 1 := by
  apply sub_neg.mp
  rw [gain_factor A hx.1, ← sq_abs A, h]
  refine mul_neg_of_pos_of_neg (loss_pos hx) (sub_neg.mpr ?_)
  exact (mul_lt_mul_of_pos_left (ratio_peak onset_mem onset_spec.2 ⟨hx.1, hx.2.le⟩ ne)
    (sq_pos_of_pos critical_pos)).trans_eq critical_ratio

theorem supercritical (h : critical < |A|) : 1 < gain A onset := by
  have lt := (sq_lt_sq₀ critical_pos.le (abs_nonneg _)).mpr h
  rw [sq_abs] at lt
  apply sub_pos.mp
  rw [gain_factor A onset_mem.1.le]
  exact mul_pos (loss_pos ⟨onset_mem.1.le, onset_mem.2⟩)
    (sub_pos.mpr (critical_ratio.symm.trans_lt (mul_lt_mul_of_pos_right lt ratio_pos)))

theorem amplification_iff (A : ℝ) :
    (∃ t : ℝ, 0 < t ∧ 1 < gain A (Real.exp (-t))) ↔ critical < |A| := by
  constructor
  · rintro ⟨t, ht, gt⟩
    have hx : exp (-t) ∈ Ico 0 1 := ⟨(exp_pos _).le, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    by_contra! le
    rcases le.eq_or_lt with eq | lt
    · by_cases ne : exp (-t) = onset
      · rw [ne, critical_tie eq] at gt
        exact lt_irrefl _ gt
      exact (critical_strict eq hx ne).not_ge gt.le
    exact (subcritical lt hx).not_ge gt.le
  · intro h
    refine ⟨-log onset, neg_pos.mpr (log_neg onset_mem.1 onset_mem.2), ?_⟩
    rw [neg_neg, exp_log onset_mem.1]
    exact supercritical h

/-- The stationary point equation is slope x = 360 / A². -/
def slope (x : ℝ) : ℝ := (135 * x - 45) / x ^ 2 + 7 * x ^ 3 - 5 * x ^ 6 - 92

private theorem slope_deriv (hx : 0 < x) :
    HasDerivAt slope ((90 - 135 * x + 21 * x ^ 5 - 30 * x ^ 8) / x ^ 3) x := by
  have h := hasDerivAt_id' x
  have d := ((h.const_mul 135).sub_const 45).div (h.pow 2) (sq_pos_of_pos hx).ne'
  refine (((d.add ((h.pow 3).const_mul 7)).sub ((h.pow 6).const_mul 5)).sub_const 92).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem slope_strictMono : StrictMonoOn slope (Ioc 0 onset) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ h => (slope_deriv h.1).continuousAt.continuousWithinAt) ?_
  intro x hx
  obtain ⟨lo, hi⟩ := interior_subset hx
  rw [(slope_deriv lo).deriv]
  have up : x ≤ 3 / 5 := hi.trans (onset_spec.1.2.trans (by norm_num))
  refine div_pos ?_ (by positivity)
  linarith only [up, pow_le_pow_left₀ lo.le up 8, pow_pos lo 5]

theorem stationarity (hx : x ∈ Ioo 0 1) (hm : IsMaxOn (gain A) (Icc 0 1) x)
    (ha : 0 < |A|) : slope x = 360 / A ^ 2 := by
  have h := hasDerivAt_id' x
  have d := ((h.pow 4).add (((h.sub (h.pow 2)).const_mul (A / 2)).pow 2)).add
    (((((h.pow 2).sub (h.pow 5)).const_mul (A / 6)).pow 2).div_const 5)
  have h₀ := hx.1
  have ds : HasDerivAt (gain A) (x ^ 3 / 90 * (360 - A ^ 2 * slope x)) x := by
    refine d.congr_deriv ?_
    unfold slope
    norm_num
    field_simp
    ring
  have z := ds.deriv.symm.trans (hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).deriv_eq_zero
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))
  exact (eq_div_iff (pow_ne_zero 2 (abs_pos.mp ha))).mpr ((mul_comm _ _).trans eq.symm)

private theorem onset_max : IsMaxOn (gain critical) (Icc 0 1) onset := by
  intro x hx
  have hc := abs_of_pos critical_pos
  rw [critical_tie hc]
  rcases hx.2.eq_or_lt with eq | lt
  · norm_num [eq, gain]
  by_cases ne : x = onset
  · subst x
    exact (critical_tie hc).le
  exact (critical_strict hc ⟨hx.1, lt⟩ ne).le

private theorem winner_le_onset (ha : critical < |A|) (hx : x ∈ Icc 0 1)
    (hm : IsMaxOn (gain A) (Icc 0 1) x) : x ∈ Ioc 0 onset := by
  have ge : gain A onset ≤ gain A x := hm (Ioo_subset_Icc_self onset_mem)
  have gt := (supercritical ha).trans_le ge
  refine ⟨hx.1.lt_of_ne ?_, le_of_not_gt ?_⟩
  · intro e
    norm_num [← e, gain] at gt
  intro lt
  have r := ratio_peak onset_mem onset_spec.2 hx lt.ne'
  have pos := sub_pos.mpr (supercritical ha)
  rw [gain_factor A onset_mem.1.le] at pos
  have rp := pos_of_mul_pos_right pos (loss_pos ⟨onset_mem.1.le, onset_mem.2⟩).le
  have bad : gain A x - 1 < gain A onset - 1 := by
    rw [gain_factor A hx.1, gain_factor A onset_mem.1.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left r.le (sq_nonneg A)) (le_refl 1))
      (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)))
      (mul_lt_mul_of_pos_right (sub_lt_sub_left
        (pow_lt_pow_left₀ lt onset_mem.1.le (by decide)) 1) rp)
  exact bad.not_ge (sub_le_sub ge (le_refl 1))

variable {B : ℝ}

/-- Once a positive time wins, increasing the shear moves the peak strictly later. -/
theorem winner_order (ha : critical ≤ |A|) (hab : |A| < |B|)
    (hx : x ∈ Ioc 0 onset) (mx : IsMaxOn (gain A) (Icc 0 1) x)
    (hy : y ∈ Icc 0 1) (my : IsMaxOn (gain B) (Icc 0 1) y) : y < x := by
  have hy' := winner_le_onset (ha.trans_lt hab) hy my
  have pos := critical_pos.trans_le ha
  have sx := stationarity ⟨hx.1, hx.2.trans_lt onset_mem.2⟩ mx pos
  have sy := stationarity ⟨hy'.1, hy'.2.trans_lt onset_mem.2⟩ my (pos.trans hab)
  apply (slope_strictMono.lt_iff_lt hy' hx).mp
  rw [sx, sy, ← sq_abs A, ← sq_abs B]
  exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos pos)
    ((sq_lt_sq₀ pos.le (pos.trans hab).le).mpr hab)

theorem winner (ha : critical < |A|) :
    ∃ x ∈ Ioo 0 onset, 1 < gain A x ∧ ∀ y ∈ Icc 0 1, y ≠ x → gain A y < gain A x := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (show ContinuousOn (gain A) (Icc 0 1) by unfold gain; fun_prop)
  have hx' := winner_le_onset ha hx hm
  have lt := winner_order (abs_of_pos critical_pos).symm.le
    (by rwa [abs_of_pos critical_pos]) ⟨onset_mem.1, le_rfl⟩ onset_max hx hm
  refine ⟨x, ⟨hx'.1, lt⟩, (supercritical ha).trans_le (hm (Ioo_subset_Icc_self onset_mem)),
    fun y hy ne => (hm hy).lt_of_ne ?_⟩
  intro eq
  have my : IsMaxOn (gain A) (Icc 0 1) y := fun z hz => (hm hz).trans_eq eq.symm
  have hy' := winner_le_onset ha hy my
  have pos := critical_pos.trans ha
  exact ne (slope_strictMono.injOn hy' hx' ((stationarity
    ⟨hy'.1, hy'.2.trans_lt onset_mem.2⟩ my pos).trans
      (stationarity ⟨hx'.1, hx'.2.trans_lt onset_mem.2⟩ hm pos).symm))

/-- The strictly winning positive time jumps away from zero by a uniform amount. -/
theorem winner_time (ha : critical < |A|) :
    ∃ t : ℝ, -log onset < t ∧ 1 < gain A (exp (-t)) ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ t → gain A (exp (-u)) < gain A (exp (-t)) := by
  obtain ⟨x, hx, gt, win⟩ := winner ha
  refine ⟨-log x, neg_lt_neg (log_lt_log hx.1 hx.2), ?_, ?_⟩
  · rw [neg_neg, exp_log hx.1]
    exact gt
  intro u hu ne
  rw [neg_neg, exp_log hx.1]
  apply win _ ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  intro eq
  apply ne
  rw [← eq, log_exp, neg_neg]

end
end Navier.Shear.Design

/-- info: 'Navier.Shear.Design.gain_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.gain_factor

/-- info: 'Navier.Shear.Design.onsetPoly_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.onsetPoly_strictMono

/-- info: 'Navier.Shear.Design.onset_root' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.onset_root

/-- info: 'Navier.Shear.Design.onset_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.onset_spec

/-- info: 'Navier.Shear.Design.onset_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.onset_mem

/-- info: 'Navier.Shear.Design.critical_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.critical_bounds

/-- info: 'Navier.Shear.Design.critical_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.critical_pos

/-- info: 'Navier.Shear.Design.critical_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.critical_ratio

/-- info: 'Navier.Shear.Design.subcritical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.subcritical

/-- info: 'Navier.Shear.Design.critical_tie' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.critical_tie

/-- info: 'Navier.Shear.Design.critical_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.critical_strict

/-- info: 'Navier.Shear.Design.supercritical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.supercritical

/-- info: 'Navier.Shear.Design.amplification_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.amplification_iff

/-- info: 'Navier.Shear.Design.slope_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.slope_strictMono

/-- info: 'Navier.Shear.Design.winner_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.winner_order

/-- info: 'Navier.Shear.Design.winner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.winner

/-- info: 'Navier.Shear.Design.winner_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.winner_time

/-- info: 'Navier.Shear.Design.stationarity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Design.stationarity
