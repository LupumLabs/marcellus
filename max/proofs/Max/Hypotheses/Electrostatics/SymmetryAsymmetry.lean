import Max.Hypotheses.Electrostatics.SymmetryField
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Arbitrarily small imbalance can give at least three roots in one gap

Equatorial charges of strength 1/2 at ±e₁, axial pairs at ±δ and ±2.
Only the charge at −2 changes, by δ. The geometry also varies with δ.
Four exact signs certify three distinct roots without numerical root finding.
-/

namespace Max.Hypotheses.Electrostatics.Symmetry.Asymmetry

set_option autoImplicit false
noncomputable section
open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

def cloud : Cloud Bool Space where
  e := EuclideanSpace.single 2 1
  unit := by simp
  p b := if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1
  q _ := 1 / 2
  away := by
    intro b
    apply norm_pos_iff.mp
    cases b <;> simp
  pos := by intro; norm_num
  equator := by
    intro b
    cases b <;> simp [EuclideanSpace.inner_single_left]
  balanced := by
    intro f
    simp

def height (d : ℝ) (b : Bool) : ℝ := if b then d else 2
def mass (d : ℝ) (b : Bool) : ℝ := if b then d ^ 4 else 9 / 5
def lowerMass (d : ℝ) (b : Bool) : ℝ := if b then d ^ 4 else 9 / 5 - d

/-- The axial field in the positive gap. -/
def profile (d z : ℝ) : ℝ :=
  z / √(z ^ 2 + 1) ^ 3 + d ^ 4 / (z - d) ^ 2 + d ^ 4 / (z + d) ^ 2 -
    (72 / 5 * z + d * (2 - z) ^ 2) / (4 - z ^ 2) ^ 2

variable {d z : ℝ}

private theorem profile_cont (hd : 0 < d) : ContinuousOn (profile d) (Ioo d 2) := by
  intro z hz
  have hp := hd.trans hz.1
  have hn := sub_pos.mpr hz.1
  have h4 : 0 < 4 - z ^ 2 := by nlinarith [hz.2]
  apply ContinuousAt.continuousWithinAt
  unfold profile
  fun_prop (disch := positivity)

private theorem profile_eq (hd : 0 < d) (hz : z ∈ Ioo d 2) :
    field (cloud.sites (height d)) (cloud.charges (mass d) (lowerMass d)) (z • cloud.e) =
      profile d z • cloud.e := by
  have hp := hd.trans hz.1
  have hn := sub_pos.mpr hz.1
  have hm := sub_neg.mpr hz.2
  have hb : cloud.background.B |z| * z = z / √(z ^ 2 + 1) ^ 3 := by
    simp [Cloud.background, cloud]
    ring
  have ht : Cloud.axialTerm 2 (9/5) (9/5 - d) z =
      -((72 / 5 * z + d * (2 - z) ^ 2) / (4 - z ^ 2) ^ 2) := by
    rw [Cloud.axialTerm, abs_of_neg hm, abs_of_pos (by positivity : 0 < z + 2),
      show 4 - z ^ 2 = -(z - 2) * (z + 2) by ring]
    field_simp [hm.ne]
    ring
  have hs : Cloud.axialTerm d (d ^ 4) (d ^ 4) z =
      d ^ 4 / (z - d) ^ 2 + d ^ 4 / (z + d) ^ 2 := by
    rw [Cloud.axialTerm, abs_of_pos hn, abs_of_pos (by positivity : 0 < z + d)]
    field_simp
  rw [cloud.field_axis, hb, Fintype.sum_bool]
  simp only [mass, lowerMass, height, ↓reduceIte, Bool.false_eq_true, ht, hs]
  congr 1
  unfold profile
  ring

private theorem small_term (hd : 0 < d) (hz : d ≤ z) :
    d ^ 4 / z ^ 2 ≤ d ^ 2 := by
  rw [div_le_iff₀ (pow_pos (hd.trans_le hz) _)]
  calc
    d ^ 4 = d ^ 2 * d ^ 2 := by ring
    _ ≤ d ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hz 2) (sq_nonneg d)

private theorem cloud_bound (hz : 0 ≤ z) : z / √(z ^ 2 + 1) ^ 3 ≤ z :=
  div_le_self hz (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith)))

private theorem first_sign (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    0 < profile d (d + d ^ 2) := by
  let z := d + d ^ 2
  have hz : 0 < z := by unfold z; positivity
  have hb : z ≤ 1 / 100 := by unfold z; nlinarith
  have h1 : d ^ 4 / (z - d) ^ 2 = 1 := by
    dsimp [z]
    rw [add_sub_cancel_left, ← pow_mul]
    exact div_self (by positivity)
  have h2 : (72 / 5 * z + d * (2 - z) ^ 2) / (4 - z ^ 2) ^ 2 < 1 := by
    have h4 : 3 ≤ 4 - z ^ 2 := by nlinarith
    have hm : d * (2 - z) ^ 2 ≤ d * 4 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd.le
    rw [div_lt_iff₀ (pow_pos (by linarith : 0 < 4 - z ^ 2) _)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h4 2]
  change 0 < profile d z
  rw [profile, h1, sub_pos]
  exact h2.trans_le (by
    have : 0 ≤ z / √(z ^ 2 + 1) ^ 3 := by positivity
    have : 0 ≤ d ^ 4 / (z + d) ^ 2 := by positivity
    linarith)

private theorem second_sign (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    profile d (2 * d) < 0 := by
  have hq : 0 < 4 - (2 * d) ^ 2 := by nlinarith
  have hlow : 51 / 25 * d ≤
      (72 / 5 * (2 * d) + d * (2 - 2 * d) ^ 2) / (4 - (2 * d) ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hu : (4 - (2 * d) ^ 2) ^ 2 ≤ 16 := by nlinarith
    have hl : (99 : ℝ) / 25 ≤ (2 - 2 * d) ^ 2 := by nlinarith
    linarith only [hd, mul_le_mul_of_nonneg_left hu hd.le, mul_le_mul_of_nonneg_left hl hd.le]
  rw [profile, sub_neg]
  apply lt_of_lt_of_le _ hlow
  nlinarith [cloud_bound (show 0 ≤ 2 * d by positivity),
    small_term hd (show d ≤ 2 * d - d by linarith),
    small_term hd (show d ≤ 2 * d + d by linarith)]

private theorem third_sign (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    0 < profile d (1 / 10) := by
  have hb : √(((1 : ℝ) / 10) ^ 2 + 1) ≤ 101 / 100 := Real.sqrt_le_iff.mpr (by norm_num)
  have hc := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 3)
  rw [profile, sub_pos, div_lt_iff₀ (by norm_num)]
  have h1 : 0 ≤ d ^ 4 / (1 / 10 - d) ^ 2 := by positivity
  have h2 : 0 ≤ d ^ 4 / (1 / 10 + d) ^ 2 := by positivity
  linarith only [hc, h1, h2, hs]

private theorem fourth_sign (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    profile d (3 / 4) < 0 := by
  rw [profile, sub_neg, lt_div_iff₀ (by norm_num)]
  nlinarith [cloud_bound (show (0 : ℝ) ≤ 3 / 4 by norm_num),
    small_term hd (show d ≤ 3 / 4 - d by linarith),
    small_term hd (show d ≤ 3 / 4 + d by linarith)]

abbrev Index := Bool ⊕ Bool ⊕ Bool

theorem distinct_sites (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    Function.Injective (cloud.sites (height d)) := by
  have hp (i : Bool) : 0 < height d i := by cases i <;> simp [height, hd]
  have ha : Function.Injective (height d) := by
    intro i j
    cases i <;> cases j <;> simp [height] <;> linarith
  have hc : Function.Injective cloud.p := by
    intro i j h
    have he := congrArg (fun v : Space => v 0) h
    cases i <;> cases j <;> first | rfl | norm_num [cloud] at he
  have off (i : Bool) (z : ℝ) : z • cloud.e ≠ cloud.p i := by
    have h := norm_pos_iff.mpr (cloud.away i)
    rw [← dist_pos, cloud.dist_equator]
    positivity
  have eq (x y : ℝ) (h : x • cloud.e = y • cloud.e) : x = y := by
    have ht := cloud.dist_axis x y
    rw [h, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at ht
    exact ht
  rintro (i | (i | i)) (j | (j | j)) h
  · exact congrArg Sum.inl (hc h)
  · exact (off i _ h.symm).elim
  · exact (off i _ h.symm).elim
  · exact (off j _ h).elim
  · rw [ha (eq _ _ h)]
  · exact ((hp i).not_ge ((eq _ _ h).trans_le (neg_nonpos.mpr (hp j).le))).elim
  · exact (off j _ h).elim
  · exact ((hp j).not_ge ((eq _ _ h.symm).trans_le (neg_nonpos.mpr (hp i).le))).elim
  · rw [ha (neg_injective (eq _ _ h))]

theorem all_positive (hd : 0 < d) (hs : d ≤ 1 / 1000) (i : Index) :
    0 < cloud.charges (mass d) (lowerMass d) i := by
  rcases i with i | (i | i)
  · exact cloud.pos i
  · cases i <;> simp [Cloud.charges, mass]
    positivity
  · cases i <;> simp [Cloud.charges, lowerMass] <;> first | positivity | linarith

/-- Only the negative outer pole changes. -/
theorem difference (d : ℝ) (i : Index) :
    cloud.charges (mass d) (mass d) i - cloud.charges (mass d) (lowerMass d) i =
      if i = Sum.inr (Sum.inr false) then d else 0 := by
  rcases i with i | (i | i) <;> cases i <;> simp [Cloud.charges, mass, lowerMass]

/-- Before the change the entire gap has just one equilibrium. -/
theorem matched (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    ∃! z, z ∈ Ioo d 2 ∧ Equilibrium (cloud.sites (height d))
      (cloud.charges (mass d) (mass d)) (z • cloud.e) := by
  let P : Pairs Bool := {
    a := height d
    m := mass d
    ha := by intro i; cases i <;> simp [height, hd]
    hm := by intro i; cases i <;> simp [mass]; positivity }
  exact cloud.interlace P true false (show d < 2 by linarith)
    (by intro i; cases i <;> simp [P, height])

private theorem root (hd : 0 < d) (hz : z ∈ Ioo d 2) (h : profile d z = 0) :
    Equilibrium (cloud.sites (height d)) (cloud.charges (mass d) (lowerMass d)) (z • cloud.e) := by
  rw [Equilibrium, cloud.off_sites, profile_eq hd hz, h, zero_smul]
  refine ⟨?_, rfl⟩
  intro i
  cases i
  · exact ⟨hz.2.ne, (by change z ≠ -(2 : ℝ); linarith [hz.1])⟩
  · exact ⟨hz.1.ne', (by change z ≠ -d; linarith [hz.1])⟩

/-- At least three full Coulomb equilibria strictly inside that same gap.
Every site is retained, and all charges stay positive. -/
theorem three_in_one_gap (hd : 0 < d) (hs : d ≤ 1 / 1000) :
    let E := fun z : ℝ => Equilibrium (cloud.sites (height d))
      (cloud.charges (mass d) (lowerMass d)) (z • cloud.e)
    ∃ x y z : ℝ, d < x ∧ x < y ∧ y < z ∧ z < 2 ∧ E x ∧ E y ∧ E z := by
  have h1 : d < d + d ^ 2 := by nlinarith
  have h2 : d + d ^ 2 < 2 * d := by nlinarith
  have h3 : 2 * d < 1 / 10 := by linarith
  have h4 : (1 : ℝ) / 10 < 3 / 4 := by norm_num
  have h5 : (3 : ℝ) / 4 < 2 := by norm_num
  have hc (a b : ℝ) (ha : d < a) (hb : b < 2) : ContinuousOn (profile d) (Icc a b) :=
    (profile_cont hd).mono (fun _ hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩)
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo' h2.le (hc _ _ h1 (h3.trans (h4.trans h5)))
    (show (0 : ℝ) ∈ Ioo (profile d (2 * d)) (profile d (d + d ^ 2)) from
      ⟨second_sign hd hs, first_sign hd hs⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo h3.le (hc _ _ (h1.trans h2) (h4.trans h5))
    (show (0 : ℝ) ∈ Ioo (profile d (2 * d)) (profile d (1 / 10)) from
      ⟨second_sign hd hs, third_sign hd hs⟩)
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Ioo' h4.le (hc _ _ ((h1.trans h2).trans h3) h5)
    (show (0 : ℝ) ∈ Ioo (profile d (3 / 4)) (profile d (1 / 10)) from
      ⟨fourth_sign hd hs, third_sign hd hs⟩)
  have hdx := h1.trans hx.1
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have hz2 := hz.2.trans h5
  exact ⟨x, y, z, hdx, hxy, hyz, hz2,
    root hd ⟨hdx, hxy.trans (hyz.trans hz2)⟩ hx',
    root hd ⟨hdx.trans hxy, hyz.trans hz2⟩ hy',
    root hd ⟨hdx.trans (hxy.trans hyz), hz2⟩ hz'⟩

end
end Max.Hypotheses.Electrostatics.Symmetry.Asymmetry
