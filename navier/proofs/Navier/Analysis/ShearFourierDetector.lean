import Navier.Analysis.ShearFourierHeat
import Navier.Analysis.ShearFourierShift
import Navier.Analysis.ShearFourierReality
import Navier.Analysis.ShearNonlinearTime

/-!
# The free adjoint path of the signed shear detector

Only the two streaks feed the adjoint shift. Each feeds a vertical
coefficient and a projected vertical coefficient. The latter projection
contributes the factor 1/5 to the squared norm.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def detector (k : K) : Vec :=
  if k = (1, 1) ∨ k = (-1, -1) then !₂[1, 0, 0] else 0

namespace Detector

private abbrev pair (k : K) (n : ℤ) := k = (1, n) ∨ k = (-1, -n)

private def streak : Vec := !₂[1, 0, 0]
private def roll : Vec := !₂[0, 0, 1]
private def side : Vec := !₂[0, -2/5, 1/5]

private theorem streak_norm : ‖streak‖ = 1 := by
  simp [streak, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private theorem roll_norm : ‖roll‖ = 1 := by
  simp [roll, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private theorem side_norm_sq : ‖side‖ ^ 2 = 1/5 := by
  norm_num [side, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two, norm_div]

private theorem proj_streak {k : K} (hk : pair k 1) : proj k streak = streak := by
  apply proj_eq_self
  · rcases hk with rfl | rfl <;> norm_num [Prod.ext_iff]
  · simp [streak, freq, PiLp.inner_apply, Fin.sum_univ_three]

private theorem proj_roll {k : K} (hk : pair k 0) : proj k roll = roll := by
  apply proj_eq_self
  · rcases hk with rfl | rfl <;> norm_num [Prod.ext_iff]
  · rcases hk with rfl | rfl <;> simp [roll, freq, PiLp.inner_apply, Fin.sum_univ_three]

private theorem proj_side {k : K} (hk : pair k 2) : proj k roll = side := by
  rw [proj_apply (by rcases hk with rfl | rfl <;> norm_num [Prod.ext_iff])]
  rcases hk with rfl | rfl <;> ext i <;> fin_cases i <;>
    norm_num [roll, side, freq, d, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      RCLike.inner_apply, map_ofNat]

private def row (k : K) (x : ℝ) : Vec :=
  if pair k 1 then x^2 • streak else
  if pair k 0 then (-6 * (x - x^2)) • roll else
  if pair k 2 then (-2 * (x^2 - x^5)) • side else 0

private theorem row_proj (k : K) (x : ℝ) : proj k (row k x) = row k x := by
  unfold row
  split
  · rename_i h; rw [map_smul, proj_streak h]
  split
  · rename_i h; rw [map_smul, proj_roll h]
  split
  · rename_i h; rw [← proj_side h, map_smul, proj_proj]
  · exact map_zero _

private theorem pair_neg (k : K) (n : ℤ) : pair (-k) n ↔ pair k n := by
  simp [pair, neg_eq_iff_eq_neg, or_comm]

private theorem row_real (k : K) (x : ℝ) : reflect (row k x) = row (-k) x := by
  have hs : reflect streak = streak := by ext i; fin_cases i <;> simp [reflect_apply, streak]
  have hr : reflect roll = roll := by ext i; fin_cases i <;> simp [reflect_apply, roll]
  have ht : reflect side = side := by ext i; fin_cases i <;> simp [reflect_apply, side]
  simp only [row, pair_neg]
  split_ifs <;> simp [hs, hr, ht]

private def support : Finset K := {(1,1),(-1,-1),(1,0),(-1,0),(1,2),(-1,-2)}

private theorem off {k : K} (hk : k ∉ support) (x : ℝ) : row k x = 0 := by
  simp [support] at hk
  simp [row, pair, hk]

private def path (T : ℝ) (k : K) : Path T :=
  ⟨fun t => row k (exp (t - T)), by
    unfold row
    split_ifs <;> fun_prop⟩

private theorem path_off (T : ℝ) {k : K} (hk : k ∉ support) : path T k = 0 :=
  ContinuousMap.ext fun _ => off hk _

end Detector

open Detector

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def detectorPath (_hT : T ∈ Icc (0.598 : ℝ) 0.7) : Series T :=
  seriesOf (fun k => wt k • path T k) (by
    apply summable_of_ne_finset_zero (s := support)
    intro k hk
    rw [path_off T hk, norm_smul, norm_zero, mul_zero])

private theorem detectorPath_apply (k : K) : detectorPath hT k = wt k • path T k := rfl

private theorem coeff_detectorPath (k : K) : coeff k (detectorPath hT) = path T k := by
  change (wt k)⁻¹ • detectorPath hT k = _
  rw [detectorPath_apply, inv_smul_smul₀ (wt_pos k).ne']

theorem detectorPath_off {k : K} (hk : k.1 ≠ 1) (hn : k.1 ≠ -1) :
    detectorPath hT k = 0 := by
  rw [detectorPath_apply, path_off T, smul_zero]
  simp [support, Prod.ext_iff, hk, hn]

theorem detectorPath_real : Hermitian (detectorPath hT) := by
  intro k t
  rw [detectorPath_apply, detectorPath_apply, wt_neg, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, map_smul]
  exact congrArg (wt k • ·) (row_real k _)

theorem detectorPath_proj (k : K) (t : Icc (0 : ℝ) T) :
    proj k (coeff k (detectorPath hT) t) = coeff k (detectorPath hT) t := by
  rw [coeff_detectorPath]
  exact row_proj _ _

theorem detectorPath_terminal (k : K) :
    coeff k (detectorPath hT) (heatTime hT true) = detector k := by
  rw [coeff_detectorPath]
  change row k (exp (T - T)) = _
  simp [row, pair, detector, streak]

theorem detectorPath_energy :
    (∑' k, ‖coeff k (detectorPath hT) (heatTime hT false)‖^2) = 2 * G T := by
  simp only [coeff_detectorPath]
  change (∑' k, ‖row k (exp (0 - T))‖^2) = _
  rw [zero_sub, tsum_eq_sum (s := support) (by intro k hk; simp [off hk])]
  norm_num [support, row, pair, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, streak_norm,
    roll_norm, side_norm_sq, G, gainSq, Prod.ext_iff]
  ring

namespace Detector

private def bound (k : K) : ℝ :=
  if pair k 1 then 1.5 else if pair k 0 then 1.5 else if pair k 2 then 2 else 0

private theorem row_bound (k : K) {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) :
    wt k * ‖row k x‖ ≤ bound k := by
  have hx2 : x^2 ≤ x := by nlinarith
  have hx5 : x^5 ≤ x^2 := pow_le_pow_of_le_one hx hl (by decide)
  unfold row bound
  split
  · rename_i hk
    have h : wt k ≤ 1.5 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [wt_sq (by rcases hk with rfl | rfl <;> norm_num [Prod.ext_iff])]
      rcases hk with rfl | rfl <;> norm_num [d]
    rw [norm_smul, streak_norm, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (wt_pos k).le (hx2.trans hl)).trans h
  split
  · rename_i hk
    have hw : wt k = 1 := by rcases hk with rfl | rfl <;> norm_num [wt, d]
    rw [hw, one_mul, norm_smul, roll_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hx2)]
    norm_num
    nlinarith [sq_nonneg (x - 1/2)]
  split
  · rename_i hk
    have h : wt k * ‖side‖ ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, side_norm_sq, wt_sq (by rcases hk with rfl | rfl <;> norm_num [Prod.ext_iff])]
      rcases hk with rfl | rfl <;> norm_num [d]
    rw [norm_smul, mul_left_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx5)]
    refine (mul_le_of_le_one_right (by positivity) h).trans ?_
    norm_num
    linarith [pow_nonneg hx 5]
  · simp

end Detector

theorem detectorPath_le : ‖detectorPath hT‖ ≤ 10 := by
  rw [← tsum_norm, tsum_eq_sum (s := support) (by
    intro k hk
    rw [detectorPath_apply, path_off T hk, norm_smul, norm_zero, mul_zero])]
  refine (Finset.sum_le_sum (g := bound) ?_).trans ?_
  · intro k _
    rw [detectorPath_apply]
    refine (ContinuousMap.norm_le _ (by unfold bound; split_ifs <;> norm_num)).mpr fun t => ?_
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (wt_pos _).le]
    exact row_bound k (exp_pos _).le (exp_le_one_iff.mpr (sub_nonpos.mpr t.property.2))
  · norm_num [support, bound, pair, Prod.ext_iff]

namespace Detector

private theorem edge_row (k j : K) (x : ℝ) :
    edge true k (row j x) =
      if pair j 1 then (-6 * x^2) • proj k roll else 0 := by
  have hz : (!₂[0, 0, 0] : Vec) = 0 := by ext i; fin_cases i <;> simp
  have hs : edge true k streak = (-6 : ℝ) • proj k roll := by
    rw [edge_true, map_smul]; rfl
  have hr : edge true k roll = 0 := by
    rw [edge_true]
    change proj k ((-6 : ℝ) • (!₂[0, 0, 0] : Vec)) = _
    rw [hz, smul_zero, map_zero]
  have ht : edge true k side = 0 := by
    rw [edge_true]
    change proj k ((-6 : ℝ) • (!₂[0, 0, 0] : Vec)) = _
    rw [hz, smul_zero, map_zero]
  unfold row
  split_ifs <;> simp [hs, hr, ht, smul_smul, mul_comm]

private theorem inputs (k : K) (x : ℝ) :
    edge true k (row (k - (0, 1)) x) + edge true k (row (k + (0, 1)) x) =
      if pair k 0 ∨ pair k 2 then (-6 * x^2) • proj k roll else 0 := by
  rw [edge_row, edge_row]
  split_ifs <;> first | simp only [zero_add, add_zero] <;> done |
    (simp only [pair, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
     omega)

private theorem row_deriv (k : K) (T t : ℝ) :
    HasDerivAt (fun s => row k (exp (s - T)))
      ((-1 : ℝ) • ((-d k) • row k (exp (t - T)) +
        (edge true k (row (k - (0, 1)) (exp (t - T))) +
         edge true k (row (k + (0, 1)) (exp (t - T)))))) t := by
  have hx := ((hasDerivAt_id' t).sub_const T).exp
  rw [mul_one] at hx
  rw [inputs]
  unfold row
  split
  · rename_i hk
    have hn : ¬ (pair k 0 ∨ pair k 2) := by
      rcases hk with rfl | rfl <;> norm_num [pair, Prod.ext_iff]
    have hd : d k = 2 := by rcases hk with rfl | rfl <;> norm_num [d]
    rw [if_neg hn, hd, add_zero, smul_smul, smul_smul]
    convert! (hx.pow 2).smul_const streak using 2
    norm_num
    ring
  split
  · rename_i hk
    have hd : d k = 1 := by rcases hk with rfl | rfl <;> norm_num [d]
    rw [if_pos (Or.inl hk), hd, proj_roll hk, smul_smul, ← add_smul, smul_smul]
    convert! ((hx.sub (hx.pow 2)).const_mul (-6)).smul_const roll using 2
    norm_num
    ring
  split
  · rename_i hk
    have hd : d k = 5 := by rcases hk with rfl | rfl <;> norm_num [d]
    rw [if_pos (Or.inr hk), hd, proj_side hk, smul_smul, ← add_smul, smul_smul]
    convert! (((hx.pow 2).sub (hx.pow 5)).const_mul (-2)).smul_const side using 2
    norm_num
    ring
  · rename_i h0 h2
    rw [if_neg (not_or.mpr ⟨h0, h2⟩), smul_zero, add_zero, smul_zero]
    exact hasDerivAt_const _ _

end Detector

theorem detectorPath_deriv (k : K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (heatEval hT (coeff k (detectorPath hT)))
      ((-1 : ℝ) • ((-d k) • coeff k (detectorPath hT) ⟨t, ht⟩ +
        (edge true k (coeff (k - (0, 1)) (detectorPath hT) ⟨t, ht⟩) +
         edge true k (coeff (k + (0, 1)) (detectorPath hT) ⟨t, ht⟩)))) (Icc 0 T) t := by
  simp only [coeff_detectorPath]
  exact (row_deriv k T t).hasDerivWithinAt.congr (fun _ hs => heatEval_eq hT _ hs)
    (heatEval_eq hT _ ht)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_real

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_proj

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_terminal

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_energy

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.detectorPath_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detectorPath_deriv
