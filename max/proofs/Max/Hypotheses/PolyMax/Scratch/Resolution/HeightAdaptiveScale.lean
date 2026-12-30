import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveQuartic

/-! # Balancing two measured derivative scales

Here k controls the third derivative, and j ≤ 2k+74 controls the
second. Use the harmonic chart at physical scale 2^−(k+120) when
the first derivative is small at level j+k+152. Otherwise the linear
chart at scale 2^−(k+162) can invert the transverse derivative. Both
radii are relative to the centre's nearest-site distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveScale

set_option autoImplicit false
noncomputable section

variable {k j : ℕ} {R g s : ℝ}

def level (k j : ℕ) := j+k+152

def grid (k : ℕ) := k+142

theorem factor (order : j ≤ 2*k+74) : (2:ℝ)^j ≤ (2^k)^2 * 2^74 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) order
  rwa [mul_comm 2 k,pow_add,pow_mul] at h

theorem linear (gp : 0 < g) (sp : 0 < s) (order : j ≤ 2*k+74)
    (eq : R = g / (2:ℝ)^(k+162)) :
    3 * (2^level k j / s) *
      (R⁻¹*(65536*R^3/g^2*s/2^k + R^2*(81/g*s/2^j))) ≤ 1/4 := by
  rw [eq,level,pow_add _ (j+k) 152,pow_add _ j k,pow_add _ k 162]
  field_simp
  linarith only [factor order,show 0 < ((2:ℝ)^k)^2 by positivity]

theorem harmonic (gp : 0 < g) (sp : 0 < s) (order : j ≤ 2*k+74)
    (eq : R = g / (2:ℝ)^(k+120)) :
    g / (s*R^2) * (65536*R^3/g^2*s/2^k + R*(6*s/2^level k j)) ≤
      1 / (2:ℝ)^(j+28) := by
  rw [eq,level,pow_add _ (j+k) 152,pow_add _ j k,pow_add _ k 120,pow_add _ j 28]
  field_simp
  linarith only [factor order,show 0 < ((2:ℝ)^k)^2 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveScale
