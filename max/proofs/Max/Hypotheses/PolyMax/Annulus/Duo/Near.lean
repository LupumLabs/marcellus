import Max.Hypotheses.PolyMax.Annulus.Duo.Balance

/-! # The axial zero attracts every nearly balanced point

The field of two sources is a combination of one displacement and the
vector joining the sources. Solving for the displacement leaves the
field itself and the defect of the distance ratio, both small.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

variable {ca cb ε : ℝ} {u v : Space}

/-- The scalar comparison behind the cubic weights. -/
private theorem cube_close {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 ≤ ε)
    (small : ε ≤ 1/100) (h : |c^2 - a^2| ≤ ε * c^2) : |a^3 - c^3| ≤ 2 * ε * a^3 := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rcases le_total c a with le | le
  · have gap : a - c ≤ ε * a / 2 := by
      have : (a - c) * (2 * c) ≤ ε * c * c := by nlinarith [mul_nonneg (sub_nonneg.mpr le) hc.le]
      have : a - c ≤ ε * c / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact le_of_mul_le_mul_right (by linarith only [this]) hc
      nlinarith [mul_le_mul_of_nonneg_left le he]
    rw [abs_of_nonneg (by nlinarith [pow_le_pow_left₀ hc.le le 3])]
    have sum : a^2 + a*c + c^2 ≤ 3 * a^2 := by nlinarith
    calc
      _ = (a - c) * (a^2 + a*c + c^2) := by ring
      _ ≤ ε * a / 2 * (3 * a^2) := mul_le_mul gap sum (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg he (pow_pos ha 3).le]
  · have big : c^2 ≤ 100/99 * a^2 := by nlinarith [sq_nonneg c]
    have gap : c - a ≤ ε * (100/99) * a / 2 := by
      have : (c - a) * (2 * a) ≤ ε * (100/99 * a^2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr le) ha.le, mul_le_mul_of_nonneg_left big he]
      rw [le_div_iff₀ (by norm_num)]
      exact le_of_mul_le_mul_right (by linarith only [this]) ha
    rw [abs_of_nonpos (by nlinarith [pow_le_pow_left₀ ha.le le 3]), neg_sub]
    have sum : c^2 + c*a + a^2 ≤ 3 * (100/99 * a^2) := by nlinarith
    calc
      _ = (c - a) * (c^2 + c*a + a^2) := by ring
      _ ≤ ε * (100/99) * a / 2 * (3 * (100/99 * a^2)) :=
        mul_le_mul gap sum (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg he (pow_pos ha 3).le]

/-- Solve the field of two sources for one displacement along their difference. -/
theorem solve {A B ρ σ : ℝ} (ne : ρ + σ ≠ 0) (u v : Space) :
    (A + B) • (u - (ρ / (ρ + σ)) • (u - v)) =
      (A • u + B • v) + ((σ * B - A * ρ) / (ρ + σ)) • (u - v) := by
  match_scalars <;> field_simp <;> ring

namespace Poised

variable (h : Poised ca cb u v ε)

include h

/-- The squared distances have the ratio of the strengths to the same precision. -/
theorem squares : |(ratio ca cb * ‖v‖)^2 - ‖u‖^2| ≤ ε * (ratio ca cb * ‖v‖)^2 := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have qb := abs_pos.mpr h.active
  let ρ := ratio ca cb
  have r2 : ρ^2 * |cb| = |ca| := ratio_sq h.active
  have f := h.fields
  rw [← r2] at f
  have e₂ : ρ^2 * |cb| / ‖u‖^2 - |cb| / ‖v‖^2 =
      ((ρ * ‖v‖)^2 - ‖u‖^2) * (|cb| / (‖u‖^2 * ‖v‖^2)) := by
    field_simp
  have e₃ : ε * (ρ^2 * |cb| / ‖u‖^2) =
      ε * (ρ * ‖v‖)^2 * (|cb| / (‖u‖^2 * ‖v‖^2)) := by
    field_simp
  rw [e₂, e₃, abs_mul, abs_of_pos (by positivity : 0 < |cb| / (‖u‖^2 * ‖v‖^2))] at f
  exact le_of_mul_le_mul_right f (by positivity)

/-- The cubic weights have the ratio of the two distances at a zero, up to
the relative sign. -/
theorem cubes : |polarity (like ca cb) * (cb / ‖v‖^3) - ca / ‖u‖^3 * ratio ca cb| ≤
    2 * ε * |cb / ‖v‖^3| := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have qb := abs_pos.mpr h.active
  let ρ := ratio ca cb
  let σ := polarity (like ca cb)
  have lm : σ * cb * |ca| = ca * |cb| := like_mul h.leading h.active
  have pρ : 0 < ρ := ratio_pos h.leading h.active
  have r2 : ρ^2 * |cb| = |ca| := ratio_sq h.active
  let A := ca / ‖u‖^3
  let B := cb / ‖v‖^3
  have absB : |B| = |cb| / ‖v‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pb 3)]
  have e : (σ * B - A * ρ) * |ca| =
      ca * (|cb| / ‖v‖^3 * ((‖u‖^3 - (ρ * ‖v‖)^3) / ‖u‖^3)) := by
    have e₁ : (σ * B - A * ρ) * |ca| =
        σ * cb * |ca| / ‖v‖^3 - ca * ρ * |ca| / ‖u‖^3 := by
      simp only [A, B]
      field_simp
    rw [e₁, lm, ← r2]
    field_simp
  have n := congrArg abs e
  rw [abs_mul, abs_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < |cb| / ‖v‖^3),
    abs_div, abs_of_pos (pow_pos pa 3), mul_comm] at n
  have eq := mul_left_cancel₀ (abs_ne_zero.mpr h.leading) n
  have cube := cube_close pa (by positivity : 0 < ρ * ‖v‖) h.nonneg h.small h.squares
  change |σ * B - A * ρ| ≤ 2 * ε * |B|
  rw [eq, absB]
  calc
    _ ≤ |cb| / ‖v‖^3 * (2 * ε * ‖u‖^3 / ‖u‖^3) := by gcongr
    _ = _ := by field_simp

end Poised

/-- The point lies near the axial zero of the two sources, in units of their distance. -/
theorem Balanced.near (h : Balanced ca cb u v ε) :
    ‖u - (ratio ca cb / (ratio ca cb + polarity (like ca cb))) • (u - v)‖ ≤
      32 * ε * ‖u - v‖ := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have qb := abs_pos.mpr h.active
  let ρ := ratio ca cb
  let σ := polarity (like ca cb)
  have hρ : 7/5 ≤ ρ := ratio_ge h.active h.strong
  have hσ : -1 ≤ σ := (abs_le.mp (abs_polarity (like ca cb)).le).1
  have den : 2/5 ≤ ρ + σ := by linarith only [hρ, hσ]
  let A := ca / ‖u‖^3
  let B := cb / ‖v‖^3
  have absA : |A| = |ca| / ‖u‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pa 3)]
  have absB : |B| = |cb| / ‖v‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pb 3)]
  have pB : 0 < |B| := by
    rw [absB]
    positivity
  have weights : |A| ≤ 3/4 * |B| := by
    rw [absA, absB]
    exact h.slopes
  have split : (A + B) • (u - (ρ / (ρ + σ)) • (u - v)) =
      (source ca u + source cb v) + ((σ * B - A * ρ) / (ρ + σ)) • (u - v) :=
    solve (by linarith only [den]) u v
  have low : |B| / 4 ≤ |A + B| := by
    have t := abs_sub_abs_le_abs_sub B (-A)
    rw [abs_neg, sub_neg_eq_add, add_comm B A] at t
    linarith only [t, weights]
  have first : ‖source ca u + source cb v‖ ≤ ε * (21/8 * |B| * ‖u - v‖) := by
    have e : |ca| / ‖u‖^2 = |A| * ‖u‖ := by
      rw [absA]
      field_simp
    apply h.cancel.trans
    rw [e]
    have m : |A| * ‖u‖ ≤ 3/4 * |B| * (7/2 * ‖u - v‖) :=
      mul_le_mul weights h.reach pa.le (by positivity)
    exact (mul_le_mul_of_nonneg_left m h.nonneg).trans_eq (by ring)
  have second : |σ * B - A * ρ| ≤ 2 * ε * |B| := h.poised.cubes
  have third : ‖((σ * B - A * ρ) / (ρ + σ)) • (u - v)‖ ≤ ε * (5 * |B| * ‖u - v‖) := by
    have he := h.nonneg
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith only [den] : 0 < ρ + σ)]
    calc
      _ ≤ 2 * ε * |B| / (2/5) * ‖u - v‖ := by gcongr
      _ = _ := by ring
  have total : |A + B| * ‖u - (ρ / (ρ + σ)) • (u - v)‖ ≤ ε * (61/8 * |B| * ‖u - v‖) := by
    rw [← Real.norm_eq_abs, ← norm_smul, split]
    apply (norm_add_le _ _).trans
    linarith only [first, third]
  have scaled : |B| / 4 * ‖u - (ρ / (ρ + σ)) • (u - v)‖ ≤ |B| / 4 * (32 * ε * ‖u - v‖) := by
    calc
      _ ≤ |A + B| * ‖u - (ρ / (ρ + σ)) • (u - v)‖ := by gcongr
      _ ≤ ε * (61/8 * |B| * ‖u - v‖) := total
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg h.nonneg pB.le) (norm_nonneg (u - v))]
  exact le_of_mul_le_mul_left scaled (by positivity)

end
end Max.Hypotheses.PolyMax.Annulus.Duo
