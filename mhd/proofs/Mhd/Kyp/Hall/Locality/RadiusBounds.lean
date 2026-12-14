import Mhd.Kyp.Hall.Locality.FirstHarmonic
import Mhd.Kyp.Hall.Locality.RateLimit
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A locality premium for rates near the dense optimum

The two separated boxes have the same magnetic transfer for their
difference and their centered sum. The difference has large projection
on the first frequency, where the rate forces a higher magnetic transfer.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.RadiusBound
noncomputable section

open Mhd.HallCycle Matrix Real Finset

variable {m n L R : ℕ} {B : Storage m} {l : ℝ}

private theorem integral {a : ℕ} (ha : a+L ≤ m) (u : ℕ → ℝ) :
    (∑ j ∈ range m, pulse a L j * u j) = ∑ j ∈ range L, u (a+j) := by
  have split : m = a + L + (m - (a + L)) := by omega
  conv_lhs => rw [split,sum_range_add,sum_range_add]
  have lo : ∑ j ∈ range a, pulse a L j * u j = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    rw [pulse,if_neg (by omega),zero_mul]
  have hi : ∑ j ∈ range (m-(a+L)), pulse a L (a+L+j) * u (a+L+j) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [pulse,if_neg (by omega),zero_mul]
  rw [lo,hi,zero_add,add_zero]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [pulse,if_pos (by omega),one_mul]

private theorem pulse_correlation (hn : 2*n ≤ m) (hl : L ≤ n) :
    lane (m := m) 1 (diff n L) ⬝ᵥ cosine L =
      ∑ j ∈ range L, (cos ((2*(j:ℝ)+1-L)*(π/m)) +
        cos ((2*(j:ℝ)+1-L+(2*n-m))*(π/m))) := by
  let w (j : ℕ) := cos ((2*(j:ℝ)+1-L)*(π/m))
  have h : lane (m := m) 1 (diff n L) ⬝ᵥ cosine L =
      ∑ j ∈ range m, diff n L j * w j := by
    rw [← lane_sum 1 le_rfl (fun j => diff n L j * w j)]
    apply sum_congr rfl
    intro i _
    simp only [lane,cosine,w,phase]
    split
    · rw [show 2*((i.val/2:ℕ):ℝ)+1 = i.val by exact_mod_cast (show 2*(i.val/2)+1 = i.val by omega)]
    simp
  rw [h]
  conv_lhs => simp only [diff,sub_mul,sum_sub_distrib]
  rw [integral (by omega),integral (by omega),← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have hm : 0 < m := by
    by_contra hz
    have := mem_range.mp (show j ∈ range L by assumption)
    omega
  have a : (2*((n+j:ℕ):ℝ)+1-L)*(π/m) = (2*(j:ℝ)+1-L+(2*n-m))*(π/m)+π := by
    push_cast
    field_simp
    ring
  simp only [w,zero_add,a,cos_add_pi,sub_neg_eq_add]

private theorem square_sum (L : ℕ) (d : ℝ) :
    (∑ j ∈ range L, (2*(j:ℝ)+1-L+d)^2) = L*((L:ℝ)^2-1)/3 + L*d^2 := by
  have p (k : ℕ) :
      (∑ j ∈ range k, (2*(j:ℝ)+1-L+d)^2) =
        (k:ℝ)*(k^2-1)/3 + k*(k-L+d)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  rw [p,sub_self,zero_add]

/-- Lower bound on the normalized overlap with the centered cosine.
The extra unit in the numerator allows the two box centers to be
one site short of antipodal when m is odd. -/
def overlap (m L : ℕ) : ℝ := 1 - (π/m)^2*(2*(L:ℝ)^2+1)/12

theorem overlap_bound (hn : 2*n ≤ m) (hn' : m ≤ 2*n+1) (hl : L ≤ n) :
    2*(L:ℝ)*overlap m L ≤ lane (m := m) 1 (diff n L) ⬝ᵥ cosine L := by
  let d := 2*(n:ℝ) - m
  let x (j : ℕ) (t : ℝ) := 2*(j:ℝ)+1-L+t
  have hd : d^2 ≤ 1 := by
    rcases (show m = 2*n ∨ m = 2*n+1 by omega) with h|h <;>
      unfold d <;> rw [h] <;> push_cast <;> linarith
  rw [pulse_correlation hn hl]
  have h (j : ℕ) :
      2-(π/m)^2/2*(x j 0 ^ 2 + x j d ^ 2) ≤
        cos ((2*(j:ℝ)+1-L)*(π/m)) + cos ((2*(j:ℝ)+1-L+(2*n-m))*(π/m)) := by
    unfold x d
    linarith only [one_sub_sq_div_two_le_cos (x := (2*(j:ℝ)+1-L)*(π/m)),
      one_sub_sq_div_two_le_cos (x := (2*(j:ℝ)+1-L+(2*n-m))*(π/m))]
  refine le_trans ?_ (sum_le_sum (s := range L) (fun j _ => h j))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib]
  unfold x overlap
  rw [square_sum,square_sum]
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (L:ℝ)*(π/m)^2 by positivity)]

variable [NeZero (2*m)]

/-- The transfer forced on the first frequency increases the radius
requirement. This is a physical bound on arbitrary variable stencils. -/
theorem spectral_box (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hl : 0 < L) (hr : R + 2*L < 2*(m/2)) (ho : 0 ≤ overlap m L)
    (hg : 1 ≤ 2*floorGain l (sin (π/m)^2)) :
    7*(L:ℝ) + 10*L*(2*floorGain l (sin (π/m)^2)-1)*(overlap m L)^2 ≤ m := by
  let n := m/2
  let f := lane (m := m) 1 (diff n L)
  have hp : 0 < m := by omega
  have hn : 2*n ≤ m := by omega
  have hln : L ≤ n := by omega
  have hf : Balanced f := by
    unfold f
    rw [← trap_C hn hln]
    exact balanced_centered_difference _
  have hh := sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (show 0 < π/(m:ℝ) by positivity)
    (div_lt_self pi_pos (by exact_mod_cast (show 1 < m by omega))))
  obtain ⟨g,he,hort,hg'⟩ := odd_projection hm f L (by intro i hi; simp [f,lane,hi])
  have a := projected_transfer hs hw hf hort he hh
  have b := (weak_transfer hs hw (centered_balanced hp 1 le_rfl (both n L)) 0).2
  have c : 2*(2*(L:ℝ)*overlap m L)^2 ≤ m*(g ⬝ᵥ g) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (overlap_bound hn (by omega) hln) 2) (by norm_num)) hg'
  unfold f at a
  rw [boxes_equal hn hr hb,diff_norm hn hln] at a
  rw [both_norm hp hn hln] at b
  have e : (2*m:ℝ)*(14/5)*(2*L - 4*(L:ℝ)^2/m) = 28/5*(2*m*L - 4*(L:ℝ)^2) := by
    field_simp
    ring
  rw [e] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  linarith only [a,b,mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hg)]

omit [NeZero (2*m)] in
private theorem trig (hm : 32 ≤ m) : (sin (π/m))^2 ≤ 1/100 := by
  have a : (32:ℝ) ≤ m := by exact_mod_cast hm
  have b : π/(m:ℝ) ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [a,pi_lt_d2]
  have h : 0 < π/(m:ℝ) := by positivity
  have c := abs_sin_le_abs (x := π/m)
  rw [abs_of_pos h] at c
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (c.trans b) 2,sq_abs (sin (π/m))]

omit [NeZero (2*m)] in
private theorem overlap_lower (hm : 0 < m) (h : 10 * (2*(L:ℝ)^2+1) ≤
    12 * (1 - (49:ℝ)/50) * (m:ℝ)^2) : 49/50 ≤ overlap m L := by
  have a : π^2 ≤ 10 := by nlinarith only [pi_lt_d2,pi_pos]
  unfold overlap
  rw [div_pow]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2*(L:ℝ)^2+1)]

/-- Every weak homogeneous realization within the indicated budget has
a radius of at least 81 percent of the half-length, up to rounding.
The budget in squared scaled rate is strictly above the sharp 147/32. -/
theorem near_optimal_radius (hm : 100 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (hb : Radius R B) (hl : (l*sin (π/m)^2)^2 ≤ 47/10) :
    2*(m/2) ≤ R + 2*((19*m+199)/200) := by
  let L := (19*m+199)/200
  have hp : 0 < L := by omega
  have h₀ : 19*(m:ℝ) ≤ 200*L := by exact_mod_cast (show 19*m ≤ 200*L by omega)
  have h₁ : 200*(L:ℝ) ≤ 21*m := by exact_mod_cast (show 200*L ≤ 21*m by omega)
  have ho : 49/50 ≤ overlap m L := by
    apply overlap_lower (by omega)
    linarith only [pow_le_pow_left₀ (by positivity) h₁ 2,
      pow_le_pow_left₀ (by norm_num) (show (100:ℝ) ≤ m by exact_mod_cast hm) 2]
  have hg : 3/8 ≤ 2*floorGain l (sin (π/m)^2)-1 := by
    unfold floorGain
    linarith only [hl,trig (by omega : 32 ≤ m)]
  by_contra h
  have a := spectral_box (by omega) hs hw hb hp (by omega)
    (by linarith only [ho]) (by linarith only [hg])
  have b : 3/8 * ((49:ℝ)/50)^2 ≤
      (2*floorGain l (sin (π/m)^2)-1) * (overlap m L)^2 :=
    mul_le_mul hg (pow_le_pow_left₀ (by norm_num) ho 2) (by positivity) (by linarith only [hg])
  linarith only [a,h₀,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg L),show (0:ℝ) < L by positivity]

/-- The radius budget allows for integer rounding of a 79 percent stencil.
The rate is measured per squared half-length. -/
theorem radius_premium (hm : 2000 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (hb : Radius R B) (hr : 1000*R ≤ 791*m) :
    23/100*(m:ℝ)^2 < |l| := by
  by_contra! hl
  have hm' : (0:ℝ) < m := by positivity
  have ht : (l*sin (π/m)^2)^2 ≤ 129/25 := by
    have a := abs_sin_le_abs (x := π/m)
    rw [abs_of_pos (by positivity : 0 < π/(m:ℝ))] at a
    have c : |l*sin (π/m)^2| ≤ 23/100*(3.1416:ℝ)^2 := by
      rw [abs_mul,abs_pow]
      refine le_trans (mul_le_mul hl (pow_le_pow_left₀ (abs_nonneg _) a 2)
        (sq_nonneg _) (by positivity)) ?_
      field_simp
      linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
    rw [← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) c 2)
    norm_num
  let L := (207*m+1999)/2000
  have hp : 0 < L := by omega
  have h₀ : 207*(m:ℝ) ≤ 2000*L := by exact_mod_cast (show 207*m ≤ 2000*L by omega)
  have h₁ : 200*(L:ℝ) ≤ 21*m := by exact_mod_cast (show 200*L ≤ 21*m by omega)
  have ho : 49/50 ≤ overlap m L := by
    apply overlap_lower (by omega)
    linarith only [pow_le_pow_left₀ (by positivity) h₁ 2,
      pow_le_pow_left₀ (by norm_num) (show (2000:ℝ) ≤ m by exact_mod_cast hm) 2]
  have hg : 281/1000 ≤ 2*floorGain l (sin (π/m)^2)-1 := by
    unfold floorGain
    linarith only [ht,trig (by omega : 32 ≤ m)]
  have a := spectral_box (by omega) hs hw hb hp (by omega)
    (by linarith only [ho]) (by linarith only [hg])
  have b : 281/1000 * ((49:ℝ)/50)^2 ≤
      (2*floorGain l (sin (π/m)^2)-1) * (overlap m L)^2 :=
    mul_le_mul hg (pow_le_pow_left₀ (by norm_num) ho 2) (by positivity) (by linarith only [hg])
  linarith only [a,h₀,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg L),show (0:ℝ) < L by positivity]

/-- The same lower bound at the precise rounded radius of the strict stencil. -/
theorem rounded_premium (hm : 2000 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (hb : Radius (2*((79*m+199)/200)) B) :
    23/100*(m:ℝ)^2 < |l| :=
  radius_premium hm hs hw hb (by omega)

omit [NeZero (2*m)] in
/-- The explicit dense trial lies below 22 percent on the same finite range. -/
theorem dense_trial_upper (hm : 2000 ≤ m) : trialRate m < 22/100*(m:ℝ)^2 := by
  have hm' : (2000:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  let t := π/(m:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/500 := by
    unfold t
    rw [div_le_iff₀ hp]
    linarith only [hm',pi_lt_four]
  have hs : 999/1000*t < sin t := by
    linarith only [sin_gt_sub_cube ht (by linarith only [hu]),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hu 2) ht.le,ht]
  have hd : 313/100 ≤ (m:ℝ)*sin t := by
    have e : (m:ℝ)*t = π := by unfold t; field_simp
    linarith only [mul_lt_mul_of_pos_left hs hp,e,pi_gt_d2]
  have hs' : 0 < sin t := lt_trans (by positivity) hs
  have hn : Real.sqrt (147/32 * (1+3*sin t)) < 43/20 := by
    apply Real.sqrt_lt' (by norm_num) |>.mpr
    linarith only [sin_lt ht,hu]
  unfold trialRate
  rw [div_lt_iff₀ (sq_pos_of_pos hs')]
  change Real.sqrt (147/32 * (1+3*sin t)) < 22/100*(m:ℝ)^2*sin t^2
  linarith only [hn,pow_le_pow_left₀ (by norm_num) hd 2]

/-- Finite strict separation from a concrete dense feasible rate.
The local realization may use the weak inequality and any storage size. -/
theorem rounded_gap (hm : 2000 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (hb : Radius (2*((79*m+199)/200)) B) :
    trialRate m + (m:ℝ)^2/100 < |l| := by
  linarith only [rounded_premium hm hs hw hb,dense_trial_upper hm]

end
end Mhd.Kyp.Hall.Model.Cycle.RadiusBound
