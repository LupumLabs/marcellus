import Navier.Analysis.ShearColumnPassive
import Navier.Analysis.ShearColumnPairDrive
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The two diagonal moduli cannot start in balance

In reverse time the detector occupies just one diagonal. A unit real
phase test on either diagonal has gradient at most 2√2. Their gradients
are orthogonal pointwise. Testing their difference therefore costs at
most four times the roll norm when the scaled adjoint has norm at most
one. Drift changes phase only. The comparison below takes this transport
bound and the Fourier transfer inequality as pointwise inputs.
-/

namespace Navier.Shear.Nonlinear.Column

open Real Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T t b : ℝ}

/-- Fourier witnesses at a single time. The projected derivative may
be smaller than the norm of the vector feeding the first eigenspace. -/
def Pair.Feeds (l P N X Y D : ℝ) : Prop :=
  ∃ (p n a b : ℂ) (y z q : Pair.Index → ℂ), P = ‖p‖ ∧ N = ‖n‖ ∧
    Pair.Domain y z q Y D ∧ ‖a‖^2 + ‖b‖^2 ≤ X^2 ∧ 0 ≤ X ∧ 0 ≤ Y ∧
    l^2 ≤ Pair.transferSq a b y z q p n

/-- Full scalar and fluctuating velocity for the two diagonal rows.
Only the one-sided modulus estimate is needed at a zero coefficient. -/
def Pair.Drives (v B : ℝ) : Prop :=
  ∃ (q y z : Pair.Index → ℂ), Summable (fun k => ‖q k‖^2) ∧ Summable (Pair.mass y z) ∧
    (∑' k, ‖q k‖^2) ≤ 2 ∧ (∑' k, Pair.mass y z k) ≤ 2 * B^2 ∧
    -v ≤ ‖∑' k, (y k + z k) * q ((1,1) - k)‖ + ‖∑' k, (y k - z k) * q ((1,-1) - k)‖

/-- The imbalance is P − N, with P the modulus on the detector diagonal.
D excludes both diagonals. X and Y are the two roll norms in Pair.rate_sq. -/
structure DiagonalPath (c : Response H) (T : ℝ) extends PassivePath c T where
  gap : ℝ → ℝ
  continuous : ContinuousOn gap (Icc 0 T)
  detector : gap 0 = 1
  coupled : ∀ t ∈ Ico 0 T, ∃ e l w g P N X Y D : ℝ,
    HasDerivWithinAt E e (Ici t) t ∧ HasDerivWithinAt L l (Ici t) t ∧
    HasDerivWithinAt W w (Ici t) t ∧ HasDerivWithinAt gap g (Ici t) t ∧
    gap t = P - N ∧
    X^2 + Y^2 ≤ (exp (-T) * c.roll * exp t)^2 ∧ e ≤ -2 * (P^2 + N^2 + D) ∧
    Pair.Feeds l P N X Y D ∧
    Pair.Drives (g + gap t) (exp (-T) * c.roll * exp t) ∧ w ≤ 6 * exp (-t) * L t

namespace DiagonalPath

/-- Slope of an affine lower barrier, chosen quadratic in roll norm so
that its integrated price admits a supporting line in the spend. -/
def slope (b : ℝ) := 3.15 + 0.515*b^2

private theorem slope_lower (b : ℝ) : 3 ≤ slope b := by
  unfold slope
  linarith [sq_nonneg b]

private theorem short_exp (ht : t ∈ Icc (0 : ℝ) (1/3)) : exp t ≤ 1 + 1.2*t := by
  have cap : exp (1/3) ≤ 1.4 := by
    have h := (abs_le.mp (exp_bound (x := 1/3) (n := 5) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ (1/3 : ℝ))
    (show 0 ≤ 1 - 3*t by linarith [ht.2]) (show 0 ≤ 3*t by linarith [ht.1]) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one,
    show 3*t*(1/3) = t by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left cap ht.1]

private theorem barrier (peak : LinearPeak T) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (small : slope b * t ≤ 1) :
    1 - slope b * t - slope b + 4 * (exp (-T) * b * exp t) ≤ 0 := by
  let r := 4 * exp (-T) * b
  have hr : r ≤ 2.092 * b := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right peak.coordinate.2.le hb, hb]
  have start : 1 + r ≤ slope b := by
    unfold slope
    linarith only [hr, sq_nonneg (b - 2.092/1.03)]
  have tilt : 1 + (1 + 1/15) * r - 1/3 ≤ slope b := by
    unfold slope
    linarith only [hr, sq_nonneg (b - (16/15)*2.092/1.03)]
  have stop : 1.2*r ≤ (slope b - r)*slope b := by
    linarith only [start, tilt, mul_nonneg (show 0 ≤ slope b - r - 1 by linarith)
      (show 0 ≤ slope b - 3 by linarith [slope_lower b])]
  have time : t ≤ 1/3 := by
    linarith only [small, mul_le_mul_of_nonneg_right (slope_lower b) ht]
  have curve := mul_le_mul_of_nonneg_left (short_exp ⟨ht, time⟩) (show 0 ≤ r by unfold r; positivity)
  have h := mul_le_mul_of_nonneg_right stop ht
  have j := mul_le_mul_of_nonneg_left small (show 0 ≤ slope b - r - 1 by linarith)
  rw [show 4 * (exp (-T) * b * exp t) = r * exp t by unfold r; ring]
  linarith only [curve, h, j]

theorem gap_floor (p : DiagonalPath c T) (peak : LinearPeak T)
    (ht : t ∈ Icc 0 T) (small : slope c.roll * t ≤ 1) :
    1 - slope c.roll * t ≤ p.gap t := by
  let a := slope c.roll
  let F := fun s => exp s * (1 - a*s - p.gap s)
  have ct := p.continuous.mono (Icc_subset_Icc_right ht.2)
  have bound : F t ≤ F 0 := by
    apply PassivePath.decreases ht.1 (by unfold F; fun_prop)
    intro s hs
    obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,dg,_,_,_,_,drive,_⟩ :=
      p.coupled s ⟨hs.1, hs.2.trans_le ht.2⟩
    obtain ⟨q,y,z,hq,hv,hE,hB,force⟩ := drive
    have drive := force.trans (Pair.drive
      (mul_nonneg (mul_nonneg (exp_pos _).le c.nonneg) (exp_pos _).le) hq hv hE hB)
    have step := barrier peak c.nonneg hs.1
      ((mul_le_mul_of_nonneg_left hs.2.le (show 0 ≤ slope c.roll by
        linarith [slope_lower c.roll])).trans small)
    have line := (((hasDerivAt_id' s).const_mul a).const_sub 1).hasDerivWithinAt (s := Ici s)
    refine ⟨_, (Real.hasDerivAt_exp s).hasDerivWithinAt.mul (line.sub dg), ?_⟩
    unfold a
    linarith only [mul_le_mul_of_nonneg_left step (exp_pos s).le,
      mul_le_mul_of_nonneg_left drive (exp_pos s).le]
  simp only [F, exp_zero, mul_zero, sub_zero, p.detector, sub_self, mul_zero] at bound
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right bound (exp_pos t))

def loss (b t : ℝ) := 0.85 / (3*slope b) * (1 - max (1 - slope b*t) 0 ^ 3)

private theorem loss_rate (b t : ℝ) :
    HasDerivWithinAt (loss b) (0.85 * max (1 - slope b*t) 0 ^ 2) (Ici t) t := by
  have pos : 0 < slope b := by linarith [slope_lower b]
  by_cases h : 0 < 1 - slope b*t
  · rw [max_eq_left h.le]
    have line := ((hasDerivAt_id' t).const_mul (slope b)).const_sub 1
    have rate := (((line.pow 3).const_sub 1).const_mul (0.85 / (3*slope b)))
    have eq : loss b =ᶠ[nhds t] fun s => 0.85 / (3*slope b) * (1 - (1 - slope b*s)^3) := by
      filter_upwards [line.continuousAt.eventually (lt_mem_nhds h)] with s hs
      unfold loss
      rw [max_eq_left (le_of_lt hs)]
    exact (rate.congr_of_eventuallyEq eq).hasDerivWithinAt.congr_deriv (by
      norm_num; field_simp)
  · have right (s : ℝ) (hs : t ≤ s) : max (1 - slope b*s) 0 = 0 := by
      apply max_eq_right
      linarith [mul_le_mul_of_nonneg_left hs pos.le]
    rw [right t le_rfl, zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply (hasDerivWithinAt_const t (Ici t) (0.85 / (3*slope b))).congr
    · intro s hs
      simp [loss, right s hs]
    simp [loss, right t le_rfl]

theorem transfer (p : DiagonalPath c T) (peak : LinearPeak T) :
    p.toPassivePath.Transfer (√2.35 / 2 * c.roll) (loss c.roll) := by
  refine ⟨by simp [loss], by unfold loss; fun_prop, ?_⟩
  intro s hs
  obtain ⟨e,l,w,_,P,N,X,Y,D,he,hl,hw,_,eq,roll,diss,feeds,_,source⟩ := p.coupled s hs
  obtain ⟨u,v,a,b,y,z,q,rfl,rfl,domain,hX,hx,hy,geom⟩ := feeds
  obtain ⟨r, speed, debit⟩ := Pair.rates c.nonneg roll diss
    (Pair.rate_sq domain hX hx hy geom) domain.high.nonneg (norm_nonneg u) (norm_nonneg v)
  refine ⟨_,l,w,r,he.add (loss_rate _ _),hl,hw,?_,speed,source⟩
  rw [← eq] at debit
  by_cases small : slope c.roll * s ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr small)]
    linarith only [debit, pow_le_pow_left₀ (sub_nonneg.mpr small)
      (p.gap_floor peak (Ico_subset_Icc_self hs) small) 2]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge small))]
  linarith only [debit, sq_nonneg (p.gap s)]

end DiagonalPath
end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.DiagonalPath.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.DiagonalPath.transfer
