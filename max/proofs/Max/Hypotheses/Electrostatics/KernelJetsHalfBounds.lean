import Max.Hypotheses.Electrostatics.KernelJetsRadial

/-! # A strict separator at half radius

Use the squared height `t` and the actual horizontal harmonic `r`.
Completing the square in `r` includes interior angular extrema. On the
upper part of the outer strip, comparison with the meridian is sharper.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Half

set_option autoImplicit false
noncomputable section

def profile : OcticProfile := ⟨-341, 1000, -117, 1527, 375, -180, 511, 16⟩

private theorem meridian {t : ℝ} (ht : 0 ≤ t) :
    0 < profile.value 1 t ((1 - t) ^ 2) := by
  have eq : profile.value 1 t ((1 - t) ^ 2) =
      (47 * (4813 * t ^ 2 - 3654 * t + 227) ^ 2 + 6976 * t ^ 4 +
        966 * t ^ 3 + 8182 * t ^ 2 + 1554 * t + 13654) / 45024 := by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring
  rw [eq]
  positivity

private theorem equator {t : ℝ} (r : ℝ) (ht : 0 ≤ t) (he : t ≤ 1 / 100) :
    0 < profile.value 1 t r := by
  have eq : profile.value 1 t r =
      (100 * (64 * r + 33215 * t ^ 2 - 9161 * t + 19) ^ 2 +
        (1 - 100 * t) * (89733819 * t + 1104396573 * t ^ 3) +
        42297981 * t + 60251351227 * t ^ 3 + 3500) / 12800 := by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring
  have h : 0 ≤ 1 - 100 * t := by linarith
  rw [eq]
  positivity

/-- Strict positivity on all outer meridians and the closed strip. -/
theorem outer {t r : ℝ} (ht : 0 ≤ t) (_ht' : t ≤ 1)
    (_lo : -(1 - t) ^ 2 ≤ r) (hi : r ≤ (1 - t) ^ 2)
    (site : r = (1 - t) ^ 2 ∨ t ≤ 1 / 4) : 0 < profile.value 1 t r := by
  rcases site with rfl | hs
  · exact meridian ht
  rcases le_total t (1 / 100) with he | he
  · exact equator r ht he
  have eq : profile.value 1 t r = profile.value 1 t ((1 - t) ^ 2) +
      ((1 - t) ^ 2 - r) * (32 * ((1 - t) ^ 2 - r) +
        33279 * (t - 1 / 100) * (1 / 4 - t) + 31823 / 50 * t + 79 / 400) := by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring
  rw [eq]
  apply add_pos_of_pos_of_nonneg (meridian ht)
  have hr := sub_nonneg.mpr hi
  have ha := sub_nonneg.mpr he
  have hb := sub_nonneg.mpr hs
  positivity

/-- Strict positivity at both inner poles and on the closed strip. -/
theorem inner {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : -(1 - t) ^ 2 ≤ r) (hi : r ≤ (1 - t) ^ 2)
    (site : t = 1 ∨ t ≤ 1 / 4) : 1/4 < profile.value (1 / 4) t r := by
  rcases site with rfl | hs
  · norm_num at lo hi
    rw [le_antisymm hi lo]
    norm_num [OcticProfile.value, profile, P₂, symFour, symSix, symEight, P₈]
  -- At t = 1/4 the first two terms suffice. The remaining difference
  -- factors into the distance to this edge and a positive polynomial.
  have eq : profile.value (1 / 4) t r =
      ((1024 * r + 295) ^ 2 + 2716467 + 4 * (1 - 4 * t) *
        ((1 - r) * (68024320 * t + 23588352) + 18565568 * t ^ 3 +
          13167849 * (1 - 4 * t) * (1 + 4 * t) + 2373852 * t + 84915278)) /
        8388608 := by
    unfold OcticProfile.value profile P₂ symFour symSix symEight P₈
    ring
  have hr : 0 ≤ 1 - r := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have h : 0 ≤ 1 - 4 * t := by linarith
  rw [eq, lt_div_iff₀ (by norm_num)]
  apply lt_add_of_lt_of_nonneg
  · linarith only [sq_nonneg (1024 * r + 295)]
  · positivity

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Half
