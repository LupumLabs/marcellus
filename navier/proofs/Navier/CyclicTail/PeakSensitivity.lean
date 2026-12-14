import Navier.CyclicTail.PeakExtremizer
import Navier.CyclicTail.PeakRate
import Mathlib.Analysis.Convex.Strong

/-!
# A minimum displacement for positive winning times

Quadratic support in time gives quadratic support in the rate with the
reciprocal curvature constant. No simplicity or terminal bound enters
the comparison of two existing winners.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Set ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {r q t u : ℝ}

private theorem orbit_pos {x : Lattice} (hx : ‖x‖ = 1) (s : ℝ) :
    0 < ‖weightedFlow s x‖ := by
  refine norm_pos_iff.mpr fun zero => ?_
  have e := congrArg (fun T : Lattice →L[ℝ] Lattice => T x) (weightedFlow_add (-s) s).symm
  simp [mul_apply_eq_comp, zero, show weightedFlow 0 = 1 by simp [weightedFlow]] at e
  exact one_ne_zero (hx.symm.trans (norm_eq_zero.mpr e.symm))

/-- A smooth lower support through any given time, globally convex after
the same quadratic correction for all inputs and all tilts. -/
private theorem contact (r t : ℝ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ f t = rateScore r t ∧
      (∀ s, f s ≤ rateScore r s) ∧
      ∀ a : ℝ, ConvexOn ℝ univ (fun s => f s + 103849 / 3750 * (s - a) ^ 2) := by
  obtain ⟨x, hx, _, top⟩ := gainMap_attained t 20
  change ‖weightedFlow t x‖ = ‖weightedFlow t‖ at top
  let E (s : ℝ) := ‖weightedFlow s x‖ ^ 2
  have ep (s : ℝ) : 0 < E s := pow_pos (orbit_pos hx s) 2
  let f (s : ℝ) := (r - 1 / 20) * s + Real.log (E s) / 2
  let f' (s : ℝ) := (r - 1 / 20) + deriv E s / E s / 2
  have df (s : ℝ) : HasDerivAt f (f' s) s := by
    have d : HasDerivAt E (deriv E s) s := (weightedFlow_energy_smooth x s).1.hasDerivAt
    simpa only [f, f', mul_one] using!
      ((hasDerivAt_id' s).const_mul (r - 1 / 20)).add ((d.log (ep s).ne').div_const 2)
  have eq (s : ℝ) : f s = (r - 1 / 20) * s + Real.log ‖weightedFlow s x‖ := by
    unfold f E
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  refine ⟨f, fun s => (df s).differentiableAt, by rw [eq, top, rateScore], ?_, ?_⟩
  · intro s
    rw [eq, rateScore]
    exact add_le_add_right (Real.log_le_log (orbit_pos hx s)
      (by simpa [hx] using (weightedFlow s).le_opNorm x)) _
  intro a
  let g (s : ℝ) := f s + 103849 / 3750 * (s - a) ^ 2
  let g' (s : ℝ) := f' s + 103849 / 1875 * (s - a)
  have dg (s : ℝ) : HasDerivAt g (g' s) s := by
    refine ((df s).add ((((hasDerivAt_id' s).sub_const a).pow 2).const_mul
      (103849 / 3750))).congr_deriv ?_
    unfold g'
    ring
  have ddg (s : ℝ) : HasDerivAt g' ((deriv (deriv E) s * E s - (deriv E s) ^ 2) /
      E s ^ 2 / 2 + 103849 / 1875) s := by
    obtain ⟨d, dd⟩ := weightedFlow_energy_smooth x s
    have h : HasDerivAt (fun u => deriv E u / E u)
        ((deriv (deriv E) s * E s - deriv E s * deriv E s) / E s ^ 2) s :=
      dd.hasDerivAt.fun_div d.hasDerivAt (ep s).ne'
    simpa only [f', g', mul_one, sq (deriv E s)] using!
      (((h.div_const 2).const_add (r - 1 / 20)).add
        (((hasDerivAt_id' s).sub_const a).const_mul (103849 / 1875)))
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun s _ => (dg s).continuousAt.continuousWithinAt)
    (fun s _ => (dg s).hasDerivWithinAt) (fun s _ => (ddg s).hasDerivWithinAt) ?_
  intro s _
  have le := (le_div_iff₀ (pow_pos (ep s) 2)).mpr (weightedFlow_log_numerator x s)
  linarith only [le]

/-- Global semiconvexity in time, including singular-value crossings. -/
theorem rateScore_semiconvex (r a : ℝ) :
    ConvexOn ℝ univ (fun s => rateScore r s + 103849 / 3750 * (s - a) ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro t ht u hu c d hc hd cd
  obtain ⟨f, _, eq, le, conv⟩ := contact r (c • t + d • u)
  dsimp only
  rw [← eq]
  refine ((conv a).2 ht hu hc hd cd).trans ?_
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left (le t) _) hc)
    (mul_le_mul_of_nonneg_left (add_le_add_left (le u) _) hd)

/-- A positive peak cannot lose more than quadratically to any other time. -/
theorem RatePeakTime.quadratic (ht : RatePeakTime r t) (pos : 0 < t) (s : ℝ) :
    rateScore r t ≤ rateScore r s + 103849 / 3750 * (s - t) ^ 2 := by
  obtain ⟨f, df, eq, le, conv⟩ := contact r t
  have localMax : IsLocalMax f t :=
    IsMaxOn.isLocalMax (s := Ici (0 : ℝ))
      (fun u hu => (le u).trans ((ht.2 u hu).trans_eq eq.symm)) (Ici_mem_nhds pos)
  have d := (df t).hasDerivAt.add ((((hasDerivAt_id' t).sub_const t).pow 2).const_mul
    (103849 / 3750))
  have right := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
  have low := (conv t).isMinOn_of_rightDeriv_eq_zero (x := t) (by simp)
    (by simpa [localMax.deriv_eq_zero] using! right)
  have h := low (mem_univ s)
  simpa [eq] using h.trans (add_le_add_left (le s) _)

/-- Even when the optimal times jump, any two selections obey this bound. -/
theorem RatePeakTime.separation (ht : RatePeakTime r t) (hu : RatePeakTime q u)
    (lt : r < q) (pos : 0 < t) : 1875 / 103849 * (q - r) ≤ u - t := by
  have ord := ht.strictMono hu lt pos
  have h := ht.quadratic pos u
  have k := hu.quadratic (pos.trans ord) t
  unfold rateScore at h k
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ord)
  linarith only [h, k]

/-- Improve the supporting line by testing the time displaced by the
reciprocal curvature. For a lower rate, separation keeps it nonnegative. -/
theorem RatePeakTime.strong_support (ht : RatePeakTime r t) (hu : RatePeakTime q u)
    (pt : 0 < t) (pu : 0 < u) :
    logRatePeak r + (q - r) * t + 1875 / 207698 * (q - r) ^ 2 ≤ logRatePeak q := by
  let s := t + 1875 / 103849 * (q - r)
  have hs : 0 ≤ s := by
    rcases le_or_gt r q with h | h
    · exact add_nonneg pt.le (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    · unfold s
      linarith only [pu, hu.separation ht h pu]
  have test := hu.2 s hs
  have bound := ht.quadratic pt s
  rw [ht.value, hu.value]
  unfold rateScore at test bound ⊢
  unfold s at test bound
  linarith only [test, bound]

/-- Strong convexity on any convex set of rates with positive winners. -/
theorem ratePeak_strongConvexOn {S : Set ℝ} (conv : Convex ℝ S)
    (exists_pos : ∀ r ∈ S, ∃ t > 0, RatePeakTime r t) :
    StrongConvexOn S (1875 / 103849) logRatePeak := by
  rw [strongConvexOn_iff_convex]
  refine ⟨conv, ?_⟩
  intro x hx y hy a b ha hb ab
  let z := a * x + b * y
  obtain ⟨t, pt, ht⟩ := exists_pos z (conv hx hy ha hb ab)
  let f (r : ℝ) := logRatePeak r - 1875 / 207698 * r ^ 2
  let g := t - 1875 / 103849 * z
  have line (r : ℝ) (hr : r ∈ S) : f z + (r - z) * g ≤ f r := by
    obtain ⟨u, pu, hu⟩ := exists_pos r hr
    unfold f g
    linarith only [ht.strong_support hu pt pu]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs,
    show (1875 / 103849 : ℝ) / 2 = 1875 / 207698 by norm_num]
  change f z ≤ a * f x + b * f y
  calc
    _ = a * (f z + (x - z) * g) + b * (f z + (y - z) * g) := by
      have h : z = a * x + b * y := rfl
      linear_combination (z * g - f z) * ab + g * h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (line x hx) ha)
      (mul_le_mul_of_nonneg_left (line y hy) hb)

/-- Quantitative strengthening of strict convexity from one terminal node. -/
theorem ratePeak_strongConvex (node : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000) :
    StrongConvexOn (Ioo (-104239963674 / 2708697674166 : ℝ) (3 / 50))
      (1875 / 103849) logRatePeak := by
  refine ratePeak_strongConvexOn (convex_Ioo _ _) ?_
  intro r hr
  obtain ⟨t, _, ht⟩ := ratePeakTime_exists (by norm_num) (rate_terminal node hr.2)
  exact ⟨t, ht.pos_of_rayleigh hr.1, ht⟩

/-- The positive-time restriction cannot be dropped even on the lattice.
Two rates in the zero-time plateau violate every positive modulus. -/
theorem ratePeak_plateau_obstruction {S : Set ℝ} {m : ℝ} (hm : 0 < m)
    (hr : r ∈ S) (hq : q ∈ S) (lt : r < q) (low : q ≤ -(3849 / 100000)) :
    ¬ StrongConvexOn S m logRatePeak := by
  intro strong
  have strict := (strong.strictConvexOn hm).2 hr hq lt.ne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, (ratePeak_zero low).2, (ratePeak_zero (lt.le.trans low)).2,
    (ratePeak_zero (show 1 / 2 * r + 1 / 2 * q ≤ -(3849 / 100000) by linarith)).2,
    mul_zero, add_zero, lt_self_iff_false] at strict

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore_semiconvex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore_semiconvex

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.quadratic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.separation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.strong_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.strong_support

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvexOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvexOn

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvex

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_plateau_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_plateau_obstruction
