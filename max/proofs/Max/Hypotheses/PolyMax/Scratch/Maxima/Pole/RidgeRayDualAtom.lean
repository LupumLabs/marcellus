import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMark

/-! # Exact two-point dual evaluated on physical source jets

Write x and y for the lower and upper vertical displacements from a source,
and R and S for the corresponding distances. The comparison uses the lower
vertical Hessian, nonnegative multiples of the upper vertical Hessian and
weight, and a difference of vertical gradients. Its value is the gap to
the marked support times y²/S⁵ whenever y is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualAtom

open RidgeRayDualPoly RidgeRayDualMax RidgeRayDualMark

set_option autoImplicit false
noncomputable section

variable {k C x y R S t r T : ℝ}

/-- Vertical Hessian entry of a unit positive source. -/
def curvature (x R : ℝ) := 3 / R ^ 5 * x ^ 2 - 1 / R ^ 3

/-- The comparison for one source, including the two gradient terms. -/
def atom (k C x y R S : ℝ) :=
  curvature x R + (k - 1 + C / 3) * curvature y S + C / 3 * (1 / S ^ 3) +
    k / (y - x) * (y / S ^ 3 - x / R ^ 3)

private theorem radial (ht : 0 < t) (eq : S = t * R)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    S ^ 2 * (t ^ 3 - 1) = (y ^ 2 - x ^ 2) * t ^ 2 * f t := by
  rw [← diff,eq,f]
  field_simp
  ring

private theorem clear (k C x y : ℝ) (hR : 0 < R) (ht : 0 < t)
    (eq : S = t * R) (hxy : y ≠ x) :
    atom k C x y R S * S ^ 5 =
      3 * x ^ 2 * t ^ 5 + 3 * (k - 1) * y ^ 2 + C * y ^ 2 -
      S ^ 2 * (t ^ 3 - 1) * (1 + k * x / (y - x)) := by
  have ne := sub_ne_zero.mpr hxy
  rw [eq,atom,curvature,curvature]
  field_simp
  ring

theorem identity (k C : ℝ) (hR : 0 < R) (hS : 0 < S) (hxy : y ≠ x) (hy : y ≠ 0)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    atom k C x y R S = (C - value k (S / R) (x / y * (S / R))) * y ^ 2 / S ^ 5 := by
  have ht := div_pos hS hR
  have eq := (div_mul_cancel₀ S hR.ne').symm
  rw [eq_div_iff (pow_ne_zero 5 hS.ne'),clear k C x y hR ht eq hxy,radial ht eq diff]
  have ne := sub_ne_zero.mpr hxy
  unfold value
  field_simp
  ring

theorem zero (hR : 0 < R) (hS : 0 < S)
    (hxy : y ≠ x) (hy : y ≠ 0) (ratio : x / y = r)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    atom (scale r (S / R)) (cap r (S / R)) x y R S = 0 := by
  rw [identity _ _ hR hS hxy hy diff, ratio, cap, sub_self, zero_mul, zero_div]

private theorem nonneg (hr : 0 < r) (hr' : r < 1) (hT : 0 < T)
    (hR : 0 < R) (hS : 0 < S) (hxy : y ≠ x) (hy : y ≠ 0)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2)
    (mem : (S / R, x / y * (S / R)) ∈ triangle r) :
    0 ≤ atom (scale r T) (cap r T) x y R S := by
  rw [identity _ _ hR hS hxy hy diff]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (support hr hr' hT mem))
    (sq_nonneg _)) (pow_pos hS _).le

/-- Any far source, with arbitrary horizontal displacement. -/
theorem far {z : ℝ} (hx : 0 < x) (xy : x < y) (hz : z ≤ 0) (hT : 0 < T)
    (hR : 0 < R) (hS : 0 < S) (off : (x - z) ^ 2 ≤ R ^ 2)
    (diff : S ^ 2 - R ^ 2 = (y - z) ^ 2 - (x - z) ^ 2) :
    0 ≤ atom (scale (x / y) T) (cap (x / y) T) (x - z) (y - z) R S := by
  have hy := hx.trans xy
  have xf := sub_pos.mpr (hz.trans_lt hx)
  have yf := sub_pos.mpr (hz.trans_lt hy)
  refine nonneg (div_pos hx hy) ((div_lt_one hy).mpr xy) hT hR hS
    (by linarith) yf.ne' diff ⟨(div_pos hS hR).le,?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (div_pos hS hR).le
    rw [div_le_div_iff₀ hy yf]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr xy.le)]
  change (x - z) / (y - z) * (S / R) ≤ 1
  rw [div_mul_div_comm, div_le_one (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow]
  have gap : 0 ≤ (y - z) ^ 2 - (x - z) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ xf.le (by linarith) 2)
  linear_combination (R ^ 2 - (x - z) ^ 2) * gap + (x - z) ^ 2 * diff

/-- A source on the bisector strictly above the upper observation. The
support uses t below one and v exactly one. -/
theorem axial_above (hr : 0 < r) (hr' : r < 1) (hT : 0 < T) (xy : x < y) (hy : y < 0) :
    0 ≤ atom (scale r T) (cap r T) x y (-x) (-y) := by
  have hx := xy.trans hy
  have ht := div_pos (neg_pos.mpr hy) (neg_pos.mpr hx)
  refine nonneg hr hr' hT (neg_pos.mpr hx) (neg_pos.mpr hy) xy.ne' hy.ne (by ring) ?_
  rw [show x / y * (-y / -x) = 1 by field_simp [hx.ne,hy.ne]]
  have one := (div_lt_one (neg_pos.mpr hx)).mpr (neg_lt_neg xy)
  exact ⟨ht.le,(mul_le_of_le_one_left ht.le hr'.le).trans one.le,le_rfl⟩

/-- With nonpositive gradient coefficient any near site at or above the
higher observation qualifies, with no restriction on horizontal offset. -/
theorem above (hr : 0 < r) (hr' : r < 1) (hT : 0 < T) (hk : scale r T ≤ 0)
    (xy : x < y) (hy : y ≤ 0) (hR : 0 < R) (hS : 0 < S)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    0 ≤ atom (scale r T) (cap r T) x y R S := by
  have eq (k C : ℝ) : atom k C x y R S =
      3 * x ^ 2 / R ^ 5 + (3 * (k - 1) + C) * y ^ 2 / S ^ 5 +
        (1 - k + k * y / (y - x)) * (1 / S ^ 3 - 1 / R ^ 3) := by
    have pos := sub_pos.mpr xy
    rw [atom,curvature,curvature]
    field_simp
    ring
  have le : S ≤ R := (sq_le_sq₀ hS.le hR.le).mp (by nlinarith)
  have hc : 0 ≤ 3 * (scale r T - 1) + cap r T := by linarith [(signs hr hr' hT).2]
  have hk' : 0 ≤ 1 - scale r T + scale r T * y / (y - x) :=
    add_nonneg (by linarith) (div_nonneg (mul_nonneg_of_nonpos_of_nonpos hk hy)
      (sub_nonneg.mpr xy.le))
  rw [eq]
  exact add_nonneg (by positivity) (mul_nonneg hk' (sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hS.le le 3))))

/-- For nonnegative gradient coefficient, a site between the observations
passes if its vertical Hessian contribution is nonnegative at both. -/
theorem between (hr : 0 < r) (hr' : r < 1) (hT : 0 < T) (hk : 0 ≤ scale r T)
    (hx : x < 0) (hy : 0 < y) (hR : 0 < R) (hS : 0 < S)
    (lo : R ^ 2 ≤ 3 * x ^ 2) (hi : S ^ 2 ≤ 3 * y ^ 2) :
    0 ≤ atom (scale r T) (cap r T) x y R S := by
  have test {u d : ℝ} (hd : 0 < d) (le : d ^ 2 ≤ 3 * u ^ 2) : 0 ≤ curvature u d := by
    rw [curvature,sub_nonneg]
    field_simp
    exact le
  obtain ⟨hc,hs⟩ := signs hr hr' hT
  have one : 0 ≤ y / S ^ 3 - x / R ^ 3 :=
    sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hx.le (by positivity)).trans (by positivity))
  have pos := sub_pos.mpr (hx.trans hy)
  exact add_nonneg (add_nonneg (add_nonneg (test hR lo) (mul_nonneg hs (test hS hi)))
    (by positivity)) (mul_nonneg (by positivity) one)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualAtom
