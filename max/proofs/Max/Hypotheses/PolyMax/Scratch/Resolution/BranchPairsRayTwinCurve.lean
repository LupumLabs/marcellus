import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinProfile

/-! # The inverse-radius test for a split saddle

With unit radial mass and eigenvalues −2−2h³, 2h³, 2, the
squared radius constraint away from the negative pole is score=1.
Its derivative has the sign of a quartic in r³. The negative zero
of that quartic is essential for the exact positive count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCurve

open Set Filter Topology Polynomial

set_option autoImplicit false
noncomputable section


variable {h r : ℝ}

def bump (a r : ℝ) := (a^2*r/(2*a^3+r^3))^2

def score (h r : ℝ) := (3+h)^2 * (bump h r + bump 1 r)

def level (h r : ℝ) := 0 < r ∧ score h r = 1

def poly (h : ℝ) : ℝ[X] :=
  C (h^4) * (C (h^3)-X) * (2+X)^3 + (1-X)*(C (2*h^3)+X)^3

theorem eval (h x : ℝ) : (poly h).eval x =
    h^4 * (h^3-x) * (2+x)^3 + (1-x)*(2*h^3+x)^3 := by
  simp [poly]

theorem four (h : ℝ) : (poly h).natDegree ≤ 4 := by
  unfold poly
  compute_degree!

theorem live (hp : 0 < h) : poly h ≠ 0 := by
  intro e
  have lo := eval h 0
  rw [e,eval_zero] at lo
  exact (show (0:ℝ) < _ from by simpa only [sub_zero,add_zero] using
    (by positivity : (0:ℝ) < h^4*h^3*2^3+1*(2*h^3)^3)).ne lo

theorem negative (hp : 0 < h) (hs : h < 1) :
    ∃ w < (0:ℝ), w ∈ (poly h).roots.toFinset := by
  have e : (poly h).eval (-2) < 0 := by
    rw [eval]
    have neg : 2*h^3 + -2 < 0 := by
      nlinarith only [pow_lt_pow_left₀ hs hp.le (by decide : (3:ℕ) ≠ 0)]
    rw [show (2:ℝ)+ -2 = 0 by norm_num,zero_pow (by decide : (3:ℕ) ≠ 0),
      mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (by norm_num) ((show Odd 3 by decide).pow_neg neg)
  have d : 0 < (poly h).eval 0 := by rw [eval]; simp only [sub_zero,add_zero]; positivity
  have ct : Continuous (fun r => (poly h).eval r) := by simp only [eval]; fun_prop
  obtain ⟨w,hw,zero⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 0)
    ct.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨e.le,d.le⟩)
  refine ⟨w,lt_of_le_of_ne hw.2 (fun ew => d.ne' (ew ▸ zero)),?_⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots (live hp)).mpr zero)

theorem derivative (hp : 0 < h) (rp : 0 < r) :
    HasDerivAt (bump h) (4*h^4*r*(h^3-r^3)/(2*h^3+r^3)^3) r := by
  have u := hasDerivAt_id' r
  have hd := ((u.const_mul (h^2)).div ((u.pow 3).const_add (2*h^3))
    (by change 2*h^3+r^3 ≠ 0; positivity)).pow 2
  convert! hd using 1
  norm_num [Pi.pow_apply,Pi.div_apply]
  field_simp
  ring

theorem slope (hp : 0 < h) (rp : 0 < r) :
    HasDerivAt (score h)
      (4*(3+h)^2*r*(poly h).eval (r^3) / ((2*h^3+r^3)^3*(2+r^3)^3)) r := by
  have h := ((derivative hp rp).add (derivative zero_lt_one rp)).const_mul ((3+h)^2)
  convert! h using 1
  rw [eval]
  norm_num
  field_simp

theorem stationary (hp : 0 < h) (rp : 0 < r) :
    deriv (score h) r = 0 ↔ r^3 ∈ (poly h).roots.toFinset := by
  rw [(slope hp rp).deriv,Multiset.mem_toFinset,mem_roots (live hp),IsRoot,
    div_eq_zero_iff,mul_eq_zero]
  simp [ne_of_gt (show 0 < 4*(3+h)^2*r by positivity),
    ne_of_gt (show 0 < (2*h^3+r^3)^3*(2+r^3)^3 by positivity)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCurve
