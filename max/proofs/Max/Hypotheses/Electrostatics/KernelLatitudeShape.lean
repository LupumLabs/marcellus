import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict superlevels of the circular Poisson profile

A rational integrating factor gives a weighted derivative which vanishes at
the upper endpoint by the values of the two moments there. A dip would force
the weighted derivative to increase and then decrease. The cubic rules out
this order of derivative signs. No endpoint differentiation is needed.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Shape

set_option autoImplicit false
noncomputable section

open Set

/-- The cubic controlling the curvature at a stationary point. -/
def Q (A k c t : ℝ) : ℝ :=
  5*A*k*t^3 - (2*A^2*c + 7*c*k^2)*t^2 + 3*A*c^2*k*t -
    2*A^2*c + c^3*k^2 + 2*c*k^2

/-- The discriminant in the differential system, written as a sum. -/
def D (A k c t : ℝ) : ℝ := (k*t - A*c)^2 + (A^2 - k^2)*(1 - c^2)

variable {A k c t u : ℝ}

theorem Q_shift (A k c v : ℝ) :
    Q A k c (c+v) =
      5*A*k*v^3 + c*(2*A-k)*(7*k-A)*v^2 + 2*c^2*(A-k)*(7*k-2*A)*v -
      2*c*(A-k)*((A-k)*(1+c^2) + 2*k*(1-c^2)) := by
  unfold Q
  ring

/-- Compare the cubic divided by the first or second power of its argument,
according to the signs of the middle coefficients. -/
private theorem cubic_pos {a b d e x y : ℝ} (ha : 0 < a) (he : 0 < e)
    (hmid : 0 ≤ b ∨ d ≤ 0) (hx : 0 < x) (hxy : x < y)
    (h : 0 ≤ a*x^3 + b*x^2 + d*x - e) : 0 < a*y^3 + b*y^2 + d*y - e := by
  have hy := hx.trans hxy
  have hdiff := sub_pos.mpr hxy
  rcases hmid with hb | hd
  · apply (mul_pos_iff_of_pos_left hx).mp
    calc
      0 ≤ y * (a*x^3 + b*x^2 + d*x - e) := mul_nonneg hy.le h
      _ < y * (a*x^3 + b*x^2 + d*x - e) +
          (y-x)*(a*x*y*(x+y) + b*x*y + e) := lt_add_of_pos_right _ (by positivity)
      _ = _ := by ring
  · have hd' := neg_nonneg.mpr hd
    apply (mul_pos_iff_of_pos_left (pow_pos hx 2)).mp
    calc
      0 ≤ y^2 * (a*x^3 + b*x^2 + d*x - e) := mul_nonneg (sq_nonneg y) h
      _ < y^2 * (a*x^3 + b*x^2 + d*x - e) +
          (y-x)*(a*x^2*y^2 + (-d)*x*y + e*(x+y)) := lt_add_of_pos_right _ (by positivity)
      _ = _ := by ring

/-- Once the cubic is nonnegative above the latitude, it is strictly positive
at every larger argument, including in the two zero-coefficient cases. -/
theorem Q_pos_of_nonneg (hk : 0 < k) (hA : k < A) (hc : 0 < c) (hc' : c < 1)
    (ht : c < t) (hu : t < u) (h : 0 ≤ Q A k c t) : 0 < Q A k c u := by
  have ha := hk.trans hA
  have hd := sub_pos.mpr hA
  have hw : 0 < 1-c^2 := by nlinarith
  rw [← add_sub_cancel c t, Q_shift] at h
  rw [← add_sub_cancel c u, Q_shift]
  refine cubic_pos (by positivity) (by positivity) ?_ (sub_pos.mpr ht)
    (sub_lt_sub_right hu c) h
  rcases le_total A (7*k) with h₁ | h₁
  · have h₂ : 0 < 2*A-k := by linarith
    have h₃ := sub_nonneg.mpr h₁
    left
    positivity
  · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

variable {B J K : ℝ → ℝ}

theorem D_pos (hk : 0 < k) (hA : k < A) (hc : 0 < c) (hc' : c < 1) (x : ℝ) :
    0 < D A k c x := by
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
    (sub_pos.mpr (pow_lt_pow_left₀ hA hk.le (by decide))) (by nlinarith))

private theorem factors_pos (hk : 0 < k) (hA : k < A) (hc : 0 < c) (ht : t ∈ Ioo c 1) :
    0 < 1-t^2 ∧ 0 < A*t-k*c := by
  have ht' := hc.trans ht.1
  exact ⟨by nlinarith [ht.2], sub_pos.mpr (mul_lt_mul hA ht.1.le hc (hk.trans hA).le)⟩

/-- Numerator of the coefficient of the profile in its first-order equation. -/
def P (A k c t : ℝ) : ℝ := 3*t*D A k c t - 4*(A-k*c*t)*(A*t-k*c)

private def P' (A k c t : ℝ) : ℝ :=
  3*D A k c t + 3*t*(2*(k*t-A*c)*k) -
    (4*(-(k*c))*(A*t-k*c) + 4*(A-k*c*t)*A)

private theorem curvature_identity (A k c t : ℝ) :
    2*(1-t^2)*(A*t-k*c)*P' A k c t -
      (2*(1-t^2)*A + t*(A*t-k*c))*P A k c t - (A*t-k*c)^3 =
      3*k*(1-t^2)*Q A k c t := by
  unfold P' P D Q
  ring

private theorem derivative_D (A k c t : ℝ) :
    HasDerivAt (D A k c) (2*(k*t-A*c)*k) t := by
  have hd := ((((hasDerivAt_id' t).const_mul k).sub_const (A*c)).pow 2).add_const
    ((A^2-k^2)*(1-c^2))
  exact hd.congr_deriv (by norm_num)

private theorem derivative_P (A k c t : ℝ) :
    HasDerivAt (P A k c) (P' A k c t) t := by
  have h := hasDerivAt_id' t
  have hd := ((h.const_mul 3).fun_mul (derivative_D A k c t)).fun_sub
    ((((h.const_mul (k*c)).const_sub A).const_mul 4).fun_mul ((h.const_mul A).sub_const (k*c)))
  exact hd.congr_deriv (by simp [P'])

/-- Twice the derivative of the profile weighted by
`(1-x²) D² / (A*x-k*c)`, expressed using moments to include the endpoint. -/
def V (A k c : ℝ) (B J : ℝ → ℝ) (x : ℝ) : ℝ :=
  D A k c x * (P A k c x * B x + (A*x-k*c)*J x) / (A*x-k*c)

private theorem trace_identity (A k c x : ℝ) :
    2*(1-x^2)*(2*(k*x-A*c)*k) + P A k c x + x*D A k c x = 0 := by
  unfold P D
  ring

theorem derivative_V (hk : 0 < k) (hA : k < A) (hc : 0 < c) (hc' : c < 1)
    (hx : t ∈ Ioo c 1)
    (hB : HasDerivAt B
      ((P A k c t * B t + (A*t-k*c)*J t) / (2*(1-t^2)*D A k c t)) t)
    (hJ : HasDerivAt J
      ((t*J t - (A*t-k*c)*B t) / (2*(1-t^2))) t) :
    HasDerivAt (V A k c B J) (3*k*Q A k c t*D A k c t*B t / (2*(A*t-k*c)^2)) t := by
  obtain ⟨hw, hF⟩ := factors_pos hk hA hc hx
  have hD := D_pos hk hA hc hc' t
  have hf := ((hasDerivAt_id' t).const_mul A).sub_const (k*c)
  have hN := ((derivative_P A k c t).fun_mul hB).fun_add (hf.fun_mul hJ)
  apply (((derivative_D A k c t).fun_mul hN).fun_div hf hF.ne').congr_deriv
  simp only [mul_one]
  field_simp
  congr 1
  linear_combination D A k c t * B t * curvature_identity A k c t +
    (A*t-k*c)*(P A k c t*B t + (A*t-k*c)*J t)*trace_identity A k c t

/-- A dip would give a negative derivative followed by a positive one. Thus
the weighted derivative would rise between those points and then fall to zero
at the endpoint, contradicting the order of signs of its own derivative. -/
private theorem ordConnected_of_weighted_deriv {v : ℝ → ℝ}
    (hB : ContinuousOn B (Icc (-1) 1)) (hd : DifferentiableOn ℝ B (Ioo c 1))
    (hleft : ∀ x ∈ Ioc (-1) c, 0 < deriv B x)
    (hv : ContinuousOn v (Ioc c 1)) (hdv : DifferentiableOn ℝ v (Ioo c 1)) (hz : v 1 = 0)
    (hscale : ∀ x ∈ Ioo c 1, ∃ L : ℝ, 0 < L ∧ v x = L * deriv B x)
    (horder : ∀ x y, x ∈ Ioo c 1 → y ∈ Ioo c 1 → x < y → 0 < deriv v x → 0 < deriv v y)
    (level : ℝ) : OrdConnected {x : ℝ | x ∈ Icc (-1) 1 ∧ level < B x} := by
  have hdB : DifferentiableOn ℝ B (Ioo (-1) 1) := by
    intro x hx
    rcases le_or_gt x c with h | h
    · exact (differentiableAt_of_deriv_ne_zero
        (hleft x ⟨hx.1, h⟩).ne').differentiableWithinAt
    · exact ((hd x ⟨h, hx.2⟩).differentiableAt (Ioo_mem_nhds h hx.2)).differentiableWithinAt
  apply ordConnected_of_Ioo
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ _ z ⟨haz, hzb⟩
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨ha.1.trans haz.le, hzb.le.trans hb.2⟩
  refine ⟨hz', ?_⟩
  by_contra! hlow
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope B haz
    (hB.mono (Icc_subset_Icc ha.1 hz'.2)) (hdB.mono (Ioo_subset_Ioo ha.1 hz'.2))
  obtain ⟨y, hy, he'⟩ := exists_deriv_eq_slope B hzb
    (hB.mono (Icc_subset_Icc hz'.1 hb.2)) (hdB.mono (Ioo_subset_Ioo hz'.1 hb.2))
  have hneg := he.trans_lt (div_neg_of_neg_of_pos
    (sub_neg.mpr (hlow.trans_lt ha')) (sub_pos.mpr haz))
  have hpos := (div_pos (sub_pos.mpr (hlow.trans_lt hb')) (sub_pos.mpr hzb)).trans_eq he'.symm
  have hcx : c < x := by
    by_contra! h
    exact (hleft x ⟨ha.1.trans_lt hx.1, h⟩).not_ge hneg.le
  have hxy := hx.2.trans hy.1
  have hy1 := hy.2.trans_le hb.2
  obtain ⟨L, hL, hxe⟩ := hscale x ⟨hcx, hxy.trans hy1⟩
  obtain ⟨M, hM, hye⟩ := hscale y ⟨hcx.trans hxy, hy1⟩
  have hlow' := hxe.trans_lt (mul_neg_of_pos_of_neg hL hneg)
  have hhigh := (mul_pos hM hpos).trans_eq hye.symm
  obtain ⟨s, hs, hs'⟩ := exists_deriv_eq_slope v hxy
    (hv.mono (Icc_subset_Ioc hcx hy1.le)) (hdv.mono (Ioo_subset_Ioo hcx.le hy1.le))
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope v hy1
    (hv.mono (Icc_subset_Ioc (hcx.trans hxy) le_rfl))
    (hdv.mono (Ioo_subset_Ioo (hcx.trans hxy).le le_rfl))
  have hrise := (div_pos (sub_pos.mpr (hlow'.trans hhigh)) (sub_pos.mpr hxy)).trans_eq hs'.symm
  have hfall := ht'.trans_lt (div_neg_of_neg_of_pos
    (sub_neg.mpr (hz.trans_lt hhigh)) (sub_pos.mpr hy1))
  exact (horder s t ⟨hcx.trans hs.1, hs.2.trans hy1⟩ ⟨(hcx.trans hxy).trans ht.1, ht.2⟩
    (hs.2.trans ht.1) hrise).not_ge hfall.le

/-- The circle averages of the denominator to powers `-3/2`, `-1/2`, `-5/2`
are B, J, K respectively, all with the same normalization. At the pole
the denominator is constant, so only a value identity is needed. -/
structure CircleEquations (A k c : ℝ) (B J K : ℝ → ℝ) : Prop where
  positive : ∀ x ∈ Ioo c 1, 0 < B x
  increasing : ∀ x ∈ Ioc (-1) c, 0 < deriv B x
  profile : ∀ x ∈ Ioo c 1, HasDerivAt B
    ((3*x*B x - 3*(A*x-k*c)*K x) / (2*(1-x^2))) x
  companion : ∀ x ∈ Ioo c 1, HasDerivAt J
    ((x*J x - (A*x-k*c)*B x) / (2*(1-x^2))) x
  recurrence : ∀ x ∈ Ioo c 1, 3*D A k c x*K x = 4*(A-k*c*x)*B x - J x
  continuous : ContinuousWithinAt J (Iic 1) 1
  pole : J 1 = (A-k*c)*B 1

/-- Strict superlevels are intervals, including at the endpoint transition. -/
theorem ordConnected_of_moments
    (hk : 0 < k) (hA : k < A) (hc : 0 < c) (hc' : c < 1)
    (hB : ContinuousOn B (Icc (-1) 1)) (eqs : CircleEquations A k c B J K)
    (level : ℝ) : OrdConnected {x : ℝ | x ∈ Icc (-1) 1 ∧ level < B x} := by
  obtain ⟨hpos, hleft, hI, hJ, hK, hcont, hend⟩ := eqs
  have hsys (x : ℝ) (hx : x ∈ Ioo c 1) : HasDerivAt B
      ((P A k c x * B x + (A*x-k*c)*J x) / (2*(1-x^2)*D A k c x)) x := by
    apply (hI x hx).congr_deriv
    have hw := (factors_pos hk hA hc hx).1
    have hD := D_pos hk hA hc hc' x
    unfold P
    field_simp
    linear_combination -(A*x-k*c) * hK x hx
  have hdv (x : ℝ) (hx : x ∈ Ioo c 1) :=
    derivative_V hk hA hc hc' hx (hsys x hx) (hJ x hx)
  refine ordConnected_of_weighted_deriv (v := V A k c B J) hB
    (fun x hx => (hI x hx).differentiableAt.differentiableWithinAt) hleft ?_
    (fun x hx => (hdv x hx).differentiableAt.differentiableWithinAt) ?_ ?_ ?_ level
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | h
    · have hF : A*1-k*c ≠ 0 := by
        rw [mul_one]
        exact (sub_pos.mpr ((mul_lt_of_lt_one_right hk hc').trans hA)).ne'
      have hf := (((hasDerivAt_id' (1 : ℝ)).const_mul A).sub_const (k*c)).continuousAt
      have hb := (hB 1 ⟨by norm_num, le_rfl⟩).mono
        (show Ioc c 1 ⊆ Icc (-1) 1 from Ioc_subset_Icc_self.trans
          (Icc_subset_Icc (by linarith) le_rfl))
      have hj := hcont.mono (show Ioc c 1 ⊆ Iic 1 from fun _ h => h.2)
      exact ((derivative_D A k c 1).continuousAt.continuousWithinAt.mul
        (((derivative_P A k c 1).continuousAt.continuousWithinAt.mul hb).add
          (hf.continuousWithinAt.mul hj))).div hf.continuousWithinAt hF
    · exact (hdv x ⟨hx.1, h⟩).continuousAt.continuousWithinAt
  · unfold V P D
    rw [hend]
    ring
  · intro x hx
    obtain ⟨hw, hF⟩ := factors_pos hk hA hc hx
    have hD := D_pos hk hA hc hc' x
    refine ⟨2*(1-x^2)*D A k c x ^ 2 / (A*x-k*c), by positivity, ?_⟩
    rw [(hsys x hx).deriv]
    unfold V
    field_simp
  · intro x y hx hy hxy hs
    have sign (z : ℝ) (hz : z ∈ Ioo c 1) :
        0 < deriv (V A k c B J) z ↔ 0 < Q A k c z := by
      have hF := (factors_pos hk hA hc hz).2
      rw [(hdv z hz).deriv, div_pos_iff_of_pos_right (by positivity),
        mul_pos_iff_of_pos_right (hpos z hz), mul_pos_iff_of_pos_right (D_pos hk hA hc hc' z),
        mul_pos_iff_of_pos_left (by positivity)]
    exact (sign y hy).mpr (Q_pos_of_nonneg hk hA hc hc' hx.1 hxy ((sign x hx).mp hs).le)

end

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Shape
