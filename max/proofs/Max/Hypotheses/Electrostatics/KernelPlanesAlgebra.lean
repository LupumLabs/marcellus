import Max.Hypotheses.Electrostatics.KernelLatitude

/-! # Polarized moment identities for two planes -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes

set_option autoImplicit false

variable {V : Type*} (M S : (V → ℝ) →ₗ[ℝ] ℝ) (X Y : V → ℝ)

theorem mixed₂ {t h : ℝ} (xx : M (X^2) = t) (yy : M (Y^2) = t)
    (plus : M ((X+Y)^2) = (2+2*h)*t) : M (X*Y) = h*t := by
  have e := congrArg M (show (X+Y)^2 = X^2 + Y^2 + (2:ℝ) • (X*Y) by
    ext z; simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
  rw [map_add, map_add, map_smul, smul_eq_mul, plus, xx, yy] at e
  linarith

theorem mixed₃ {h : ℝ}
    (xxx : 5*M (X^3) = 3*S X) (yyy : 5*M (Y^3) = 3*S Y)
    (plus : 5*M ((X+Y)^3) = 3*(2+2*h)*S (X+Y))
    (minus : 5*M ((X-Y)^3) = 3*(2-2*h)*S (X-Y)) :
    5*M (X^2*Y) = S Y + 2*h*S X ∧ 5*M (X*Y^2) = S X + 2*h*S Y := by
  rw [map_add S] at plus
  rw [map_sub S] at minus
  have ep := congrArg M (show (X+Y)^3 = X^3 + Y^3 + (3:ℝ) • (X^2*Y + X*Y^2) by
    ext z; simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
  have em := congrArg M (show (X-Y)^3 = X^3 - Y^3 - (3:ℝ) • (X^2*Y - X*Y^2) by
    ext z; simp only [Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at ep em
  rw [ep] at plus
  rw [em] at minus
  constructor <;> linarith

theorem mixed₄ {u : ℝ}
    (xxxx : 35*M (X^4) - 30*S (X^2) + 3*u = 0)
    (yyyy : 35*M (Y^4) - 30*S (Y^2) + 3*u = 0)
    (plus : 35*M ((X+Y)^4) - 30*2*S ((X+Y)^2) + 3*2^2*u = 0)
    (minus : 35*M ((X-Y)^4) - 30*2*S ((X-Y)^2) + 3*2^2*u = 0) :
    35*M (X^2*Y^2) - 5*(S (X^2) + S (Y^2)) + u = 0 := by
  have e := congrArg M (show (X+Y)^4 + (X-Y)^4 =
      (2:ℝ) • (X^4+Y^4) + (12:ℝ) • (X^2*Y^2) by
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]; ring)
  have f := congrArg S (show (X+Y)^2 + (X-Y)^2 = (2:ℝ) • (X^2+Y^2) by
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]; ring)
  simp only [map_add, map_smul, smul_eq_mul] at e f
  linarith

theorem centered {a b A B R t h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : R ≤ 1) (hr₀ : 0 ≤ R)
    (ht : 0 < t) (tr : 3*t = a+b*R)
    (va : a*A^2 < b*t) (vb : b*B^2 < a*t)
    (xy : h*t = -A*B)
    (xxy : 5*B*(t-A^2) = -(1-R)*b*B + 2*h*(1-R)*a*A)
    (xyy : 5*A*(t-B^2) = (1-R)*a*A - 2*h*(1-R)*b*B) :
    A = 0 ∧ B = 0 ∧ h = 0 := by
  let δ := 1-R
  have hd : 0 ≤ δ := sub_nonneg.mpr hr
  have lo : 0 < 5*t-δ*a := by
    dsimp [δ]
    nlinarith [mul_nonneg hb hr₀, mul_nonneg ha hr₀]
  have e : B*((5*t-2*δ*a)*A^2-t*(5*t+δ*b)) = 0 := by
    dsimp [δ]
    linear_combination -t*xxy - 2*(1-R)*a*A*xy
  have f : A*((5*t+2*δ*b)*B^2-t*(5*t-δ*a)) = 0 := by
    dsimp [δ]
    linear_combination -t*xyy + 2*(1-R)*b*B*xy
  by_cases az : A = 0
  · rw [az, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub] at e
    have bz := (mul_eq_zero.mp e).resolve_right (neg_ne_zero.mpr (by positivity))
    exact ⟨az, bz, (mul_eq_zero.mp (xy.trans (by rw [bz, mul_zero]))).resolve_right ht.ne'⟩
  have ef := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left az)
  have bz : B ≠ 0 := by
    intro z
    rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero] at ef
    exact (mul_pos ht lo).ne ef
  have ee := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left bz)
  have pos : 0 < 5*t-2*δ*a := by
    by_contra! le
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg A)))
      (ee.symm ▸ (by positivity : 0 < t*(5*t+δ*b)))
  have v₁ := mul_lt_mul_of_pos_left va pos
  have v₂ := mul_lt_mul_of_pos_left vb (show 0 < 5*t+2*δ*b by positivity)
  exfalso
  have bad : (0 : ℝ) < 0 := by linear_combination v₁ + v₂ - a*ee - b*ef
  exact lt_irrefl _ bad

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes
