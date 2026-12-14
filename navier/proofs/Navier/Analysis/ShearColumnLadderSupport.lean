import Navier.Analysis.ShearColumnLadderEnergy
import Navier.Analysis.ShearColumnLadderTransfer

/-! #. The proposed affine price on the reflected ladder at every roll strength -/

namespace Navier.Shear.Nonlinear.Column.LadderPath

open Real Set

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k t : ℝ}

private theorem numbers (peak : LinearPeak T) :
    primitive T ≤ 0.1051 ∧ 0.1403 ≤ cost T ∧ 3.42*3.17 * rest T ≤ 0.0266 := by
  have lo : 1.91227756 ≤ exp T := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    linarith only [cancel T, peak.coordinate.2]
  have hi : exp T ≤ 1.91227757 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    linarith only [cancel T, peak.coordinate.1]
  have a := pow_le_pow_left₀ (by norm_num) lo 2
  have b := pow_le_pow_left₀ (exp_pos _).le hi 2
  have d := pow_le_pow_left₀ (by norm_num) lo 3
  have e := pow_le_pow_left₀ (exp_pos _).le hi 3
  unfold primitive cost rest
  refine ⟨?_, ?_, ?_⟩
  · linarith only [a, hi, mul_le_mul peak.time.2.le b (sq_nonneg _) (by norm_num)]
  · linarith only [hi, peak.coordinate.2, pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 3,
      mul_le_mul peak.time.1.le lo (by norm_num) peak.mem.1]
  linarith only [b, d, lo, peak.coordinate.1, mul_le_mul peak.time.2.le e (by positivity)
    (by norm_num)]

private theorem slope_mono {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    3.17*k^2 * (exp s * radius s) ≤ 3.17*k^2 * (exp t * radius t) := by
  have nn : 0 ≤ radius s := by simpa [radius] using radius_mono le_rfl hs
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (exp_le_exp.mpr hst) (radius_mono hs hst) nn (exp_pos _).le) (by positivity)

/-- The lower comparison is concave. It suffices to check its sign at T. -/
theorem sign (p : LadderPath c T k) (peak : LinearPeak T) (small : c.roll ≤ 2.65)
    (ht : t ∈ Icc 0 T) : 0 ≤ p.y t := by
  have top : 3.17*k^2 * primitive T ≤ T := by
    have b : k ≤ 1.386 := by linarith only [p.k_le peak, small]
    linarith only [peak.time.1, mul_le_mul_of_nonneg_left (numbers peak).1 (sq_nonneg k),
      pow_le_pow_left₀ p.nonneg b 2]
  have cap : 3.17*k^2 * primitive t ≤ t := by
    let f := fun s => 3.17*k^2 * primitive s - s
    have df (s : ℝ) : HasDerivAt f (3.17*k^2 * (exp s * radius s) - 1) s :=
      ((primitive_d s).const_mul (3.17*k^2)).sub (hasDerivAt_id' s)
    rw [← sub_nonpos]
    change f t ≤ 0
    rcases le_total (3.17*k^2 * (exp t * radius t)) 1 with low | high
    · refine le_trans (dec (f := f) ht.1 ?_) (by norm_num [f, primitive])
      intro s hs
      exact ⟨_, df s, sub_nonpos.mpr ((slope_mono hs.1 hs.2).trans low)⟩
    have h : -f T ≤ -f t := by
      apply dec (f := fun s => -f s) ht.2
      intro s hs
      exact ⟨_, (df s).neg, neg_nonpos.mpr (sub_nonneg.mpr
        (high.trans (slope_mono ht.1 hs.1)))⟩
    unfold f at *
    linarith only [h, top]
  linarith only [p.y_lower ht, mul_le_mul_of_nonneg_left cap p.nonneg]

theorem reduced (p : LadderPath c T k) (peak : LinearPeak T) : c.Reduced 1.665 0.192 := by
  rcases le_total 2.65 c.roll with big | small
  · exact p.large peak big
  have forced := p.fifth peak.mem.1 (fun _ => p.sign peak small)
  have low : 0.5229*c.roll ≤ k := by
    rw [p.coupling]
    exact mul_le_mul_of_nonneg_right (by linarith only [peak.coordinate.1]) c.nonneg
  have h : c.forced ≤ 6*k*(0.4771 - 0.1403*k^2 + 0.0266*k^4) := by
    refine forced.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) p.nonneg))
    linarith only [peak.coordinate.1, mul_le_mul_of_nonneg_left (numbers peak).2.1 (sq_nonneg k),
      mul_le_mul_of_nonneg_right (numbers peak).2.2 (show 0 ≤ k^4 by positivity)]
  unfold Response.Reduced
  linarith only [h, p.passive_le peak, c.budget,
    roll_price c.nonneg (by linarith only [small]) low (p.k_le peak)]

variable [InnerProductSpace ℝ H]

/-- Arbitrary scalar launch, roll and additional transverse spend. -/
theorem supports (p : LadderPath c T k) (peak : LinearPeak T) : c.Supports 1.665 0.192 :=
  (c.supports_iff (by norm_num)).mpr (p.reduced peak)

open Finset in
theorem four {ι : Type*} {s : Finset ι} {w k : ι → ℝ}
    (peak : LinearPeak T) (C : ι → Response H) (launch : ι → H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (launch i) ≤ 4)
    (paths : ∀ i ∈ s, LadderPath (C i) T (k i)) :
    ∑ i ∈ s, w i * (C i).amplitude (launch i) ≤ 2.433 := by
  refine (mixture_le C launch (β := 0.192) (by norm_num) hw mass budget
    (fun i hi => (paths i hi).supports peak)).trans ?_
  norm_num

end
end Navier.Shear.Nonlinear.Column.LadderPath

/-- info: 'Navier.Shear.Nonlinear.Column.LadderPath.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LadderPath.supports

/-- info: 'Navier.Shear.Nonlinear.Column.LadderPath.four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LadderPath.four
