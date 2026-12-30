import Max.Hypotheses.Electrostatics.KernelJetsRadial

/-! # A radius-dependent separator through degree eight

The outer polynomial interpolates between two profiles. On the inner
shell a third profile controls the loss from extending the belt beyond
one fifth. Completing squares in the horizontal harmonic keeps the
certificates valid at every longitude.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Radial

set_option autoImplicit false
noncomputable section

/-- Only the quadratic and the horizontal quartic depend on the inner radius. -/
def profile (q : ℝ) : OcticProfile := ⟨-100*q, 100, -35*q, 51, 49, -47, 40, 5⟩

private theorem start_meridian {t : ℝ} (ht : 0 ≤ t) :
    0 < (profile 0).value 1 t ((1 - t) ^ 2) := by
  rw [show (profile 0).value 1 t ((1 - t) ^ 2) =
    (480 * (7 * t ^ 2 - 11 * t + 1) ^ 2 + 7475 * t ^ 4 + 444 * t ^ 3 +
      714 * t ^ 2 + 236 * t + 123) / 128 by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring]
  positivity

private theorem start_belt {t r : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ 201 - 1000 * t)
    (hi : r ≤ (1 - t) ^ 2) : 0 < (profile 0).value 1 t r := by
  have := sub_nonneg.mpr hi
  rw [show (profile 0).value 1 t r =
    (960 * t * (201 - 1000 * t) * ((1 - t) ^ 2 - r) +
      4 * (40 * r + 2200 * t ^ 2 - 399 * t - 18) ^ 2 +
      200 * t * (201 - 1000 * t) * (10 * t - 1) ^ 2 + 1000 * (4 * t - 1) ^ 2 +
      84575 * t ^ 4 + 196300 * t ^ 3 + 3566 * t ^ 2 + 484 * t + 79) / 640 by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring]
  positivity

private theorem finish_meridian {t : ℝ} (ht : 0 ≤ t) :
    0 < (profile 1).value 1 t ((1 - t) ^ 2) := by
  rw [show (profile 1).value 1 t ((1 - t) ^ 2) =
    (6199 / 1125 * (75 * t ^ 2 - 89 * t + 21) ^ 2 + 1282 / 15 * t ^ 3 +
      34121 / 1125 * t ^ 2 + 12454 / 375 * t + 11624 / 125) / 128 by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring]
  positivity

private theorem finish_belt {t r : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ 201 - 1000 * t)
    (hi : r ≤ (1 - t) ^ 2) : 0 < (profile 1).value 1 t r := by
  have := sub_nonneg.mpr hi
  have hc : 0 ≤ 541 - 2620 * t := by linarith
  have hm := finish_meridian ht
  rw [show (profile 1).value 1 t r = (profile 1).value 1 t ((1 - t) ^ 2) +
    10 * (r - (1 - t) ^ 2) ^ 2 + ((541 - 2620 * t) * t + 24) * ((1 - t) ^ 2 - r) by
    unfold OcticProfile.value profile symFour symSix symEight
    ring]
  positivity

/-- Affine interpolation in the squared inner radius preserves positivity
on the outer meridians and the enlarged belt. -/
theorem outer {q t r : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ht : 0 ≤ t) (_ht' : t ≤ 1)
    (_lo : -(1 - t) ^ 2 ≤ r) (hi : r ≤ (1 - t) ^ 2)
    (site : r = (1 - t) ^ 2 ∨ t ≤ 1 / 5 + q / 1000) : 0 < (profile q).value 1 t r := by
  have endpoints : 0 < (profile 0).value 1 t r ∧ 0 < (profile 1).value 1 t r := by
    rcases site with rfl | hs
    · exact ⟨start_meridian ht, finish_meridian ht⟩
    have ha : 0 ≤ 201 - 1000 * t := by linarith
    exact ⟨start_belt ht ha hi, finish_belt ht ha hi⟩
  rw [show (profile q).value 1 t r = (1 - q) * (profile 0).value 1 t r + q * (profile 1).value 1 t r by
    unfold OcticProfile.value profile symFour
    ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq') endpoints.1.le)
    (mul_pos hq endpoints.2)

private def gap (t : ℝ) := 175 / 2 * (1 - t) * (1 - 5 * t)

private def middle (t r : ℝ) := 2 * gap t + symSix 51 49 t r - 35 * r

private theorem middle_belt {t r : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ 201 - 1000 * t)
    (lo : -(1 - t) ^ 2 ≤ r) (hi : r ≤ (1 - t) ^ 2) :
    0 ≤ middle t r - 7 / 16 := by
  have hl : 0 ≤ (1 - t) ^ 2 + r := by linarith
  have hu := sub_nonneg.mpr hi
  have hc : 0 ≤ 644 - 1100 * t := by linarith
  rw [show middle t r - 7 / 16 =
    ((201 - 1000 * t) * (398 + t * (644 - 1100 * t) + 448 * ((1 - t) ^ 2 - r)) +
      129808 * t * ((1 - t) ^ 2 + r) + 7519 * t ^ 3 + 313 * t ^ 2 + 29 * t) / 1072 by
    unfold middle gap symSix
    ring]
  positivity

/-- The loss in the leading gap is at most `7q/16`. The middle term
absorbs it and the last profile gives strictness for every positive radius. -/
theorem inner {q t r : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : -(1 - t) ^ 2 ≤ r) (hi : r ≤ (1 - t) ^ 2)
    (site : t = 1 ∨ t ≤ 1 / 5 + q / 1000) : 0 < (profile q).value q t r := by
  have bounds : 0 ≤ gap t + 7 / 16 * q ∧ 0 ≤ middle t r - 7 / 16 ∧
      0 < (profile 1).value 1 t r := by
    rcases site with rfl | hs
    · have hr : r = 0 := by linarith
      subst r
      norm_num [gap, middle, OcticProfile.value, profile, P₂, symFour, symSix, symEight, P₈]
      exact hq.le
    have ha : 0 ≤ 201 - 1000 * t := by linarith
    refine ⟨?_, middle_belt ht ha lo hi, finish_belt ht ha hi⟩
    have h : 0 ≤ 200 - 1000 * t + q := by linarith
    have := sub_nonneg.mpr ht'
    rw [show gap t + 7 / 16 * q = 7 / 16 * ((1 - t) * (200 - 1000 * t + q) + q * t) by
      unfold gap
      ring]
    positivity
  obtain ⟨hg, hm, hf⟩ := bounds
  have := sub_nonneg.mpr hq'
  rw [show (profile q).value q t r = q ^ 2 * (
      (1 - q) ^ 2 * (gap t + 7 / 16 * q) +
      q * (1 - q) * (middle t r - 7 / 16) +
      q ^ 2 * ((profile 1).value 1 t r + 7 / 16 * (1 - q))) by
    unfold OcticProfile.value profile middle gap symFour P₂
    ring]
  positivity

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Radial
