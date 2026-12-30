import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows

/-! # Comparing homogeneous powers at one fixed crossover length

For two positive quantities whose ratio is (d/r)^k with k ≥ 1,
the smaller is bounded by min(r/d,d/r) times the larger. The same
estimate is interpreted with crossover zero if one power vanishes.
The applications use powers −2, 0 and 1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCrossover

set_option autoImplicit false
noncomputable section

def tail (r d : ℝ) := min (r/d) (d/r)

def cut (k : ℕ) (A B : ℝ) := (A/B)^((k:ℝ)⁻¹)

variable {k : ℕ} {r d a b A B W e : ℝ}

theorem nonneg (hr : 0 ≤ r) (hd : 0 ≤ d) : 0 ≤ tail r d :=
  le_min (div_nonneg hr hd) (div_nonneg hd hr)

theorem cut_nonneg (k : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ cut k A B :=
  Real.rpow_nonneg (div_nonneg ha hb) _

theorem small (hr : 0 < r) (hd : 0 ≤ d) (le : d ≤ r) : tail r d = d/r := by
  rcases hd.eq_or_lt with z|pos
  · simp [tail,← z]
  rw [tail,min_eq_right]
  exact ((div_le_one hr).mpr le).trans ((one_le_div pos).mpr le)

theorem flip (r d : ℝ) : tail d r = tail r d := min_comm ..

theorem ordered (hk : 1 ≤ k) (hr : 0 < r) (hd : 0 ≤ d) (le : d ≤ r)
    (hb : 0 ≤ b) (eq : a*r^k = b*d^k) : a ≤ tail r d * b := by
  have h : a = (d/r)^k*b := by
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity),eq,mul_comm]
  rw [small hr hd le,h]
  have g := pow_le_pow_of_le_one (div_nonneg hd hr.le) ((div_le_one hr).mpr le) hk
  rw [pow_one] at g
  exact mul_le_mul_of_nonneg_right g hb

theorem compare (hk : 1 ≤ k) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (eq : b ≠ 0 → a*r^k = b*d^k) (pay : tail r d ≤ e) :
    min a b ≤ e * max a b := by
  have nn := nonneg hr.le hd
  rcases hb.eq_or_lt with hz|bp
  · exact (min_le_right ..).trans (hz ▸ mul_nonneg (nn.trans pay) (le_max_of_le_left ha))
  apply le_trans _ (mul_le_mul_of_nonneg_right pay (le_max_of_le_left ha))
  rcases le_total d r with le|le
  · exact (min_le_left ..).trans ((ordered hk hr hd le hb (eq bp.ne')).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) nn))
  rw [← flip]
  exact (min_le_right ..).trans ((ordered hk (hr.trans_le le) hr.le le ha
    (eq bp.ne').symm).trans
    (mul_le_mul_of_nonneg_left (le_max_left ..) (nonneg hd hr.le)))

theorem power (hk : 1 ≤ k) (ha : 0 ≤ A) (hb : 0 < B) :
    cut k A B ^ k = A / B :=
  Real.rpow_inv_natCast_pow (div_nonneg ha hb.le) (by omega)

theorem cubic (hr : 0 < r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (pay : tail r (cut 3 A B) ≤ e) :
    min (A/r^2) (r*B) ≤ e * max (A/r^2) (r*B) := by
  refine compare (by decide : 1 ≤ 3) hr (by positivity) (by positivity)
    (cut_nonneg _ ha hb) ?_ pay
  intro nz
  have bp := hb.lt_of_ne (ne_of_apply_ne (r * ·) (by simpa using nz.symm))
  rw [power (by decide) ha bp]
  field_simp

theorem square (hr : 0 < r) (ha : 0 ≤ A) (hw : 0 ≤ W)
    (pay : tail r (cut 2 A W) ≤ e) :
    min (A/r^2) W ≤ e * max (A/r^2) W := by
  refine compare (by decide : 1 ≤ 2) hr (by positivity) hw (cut_nonneg _ ha hw) ?_ pay
  intro nz
  have pos := hw.lt_of_ne nz.symm
  rw [power (by decide) ha pos]
  field_simp

theorem linear (hr : 0 < r) (hw : 0 ≤ W) (hb : 0 ≤ B)
    (pay : tail r (cut 1 W B) ≤ e) :
    min W (r*B) ≤ e * max W (r*B) := by
  refine compare (by decide : 1 ≤ 1) hr hw (by positivity) (cut_nonneg _ hw hb) ?_ pay
  intro nz
  have bp := hb.lt_of_ne (ne_of_apply_ne (r * ·) (by simpa using nz.symm))
  rw [power (by decide) hw bp]
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCrossover
