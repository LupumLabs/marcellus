import Max.Hypotheses.Electrostatics.KernelPlanesAlgebra

/-! # The two-plane obstruction in terms of mixed moments -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes

set_option autoImplicit false

variable {V : Type*} (O I : (V → ℝ) →ₗ[ℝ] ℝ) (X Y : V → ℝ)
  {A B R h : ℝ}

theorem impossible (ha : 0 ≤ O 1) (hb : 0 ≤ I 1) (mass : O 1 + I 1 = 1)
    (hr : 0 < R) (hr' : R ≤ 1)
    (ox : ∀ f, O (X*f) = A*O f) (iy : ∀ f, I (Y*f) = B*I f)
    (vo : (O Y)^2 < O 1 * O (Y^2)) (vi : (I X)^2 < I 1 * I (X^2))
    (x : (O+I) X = 0) (y : (O+I) Y = 0)
    (xx : (O+I) (X^2) = (O 1 + R*I 1)/3)
    (yy : (O+I) (Y^2) = (O 1 + R*I 1)/3)
    (xy : (O+I) (X*Y) = h*((O 1 + R*I 1)/3))
    (xxy : 5*(O+I) (X^2*Y) = (O+R • I) Y + 2*h*(O+R • I) X)
    (xyy : 5*(O+I) (X*Y^2) = (O+R • I) X + 2*h*(O+R • I) Y)
    (four : h = 0 → 35*(O+I) (X^2*Y^2) -
      5*((O+R • I) (X^2) + (O+R • I) (Y^2)) + (O 1 + R^2*I 1) = 0) : False := by
  let t := (O 1 + R*I 1)/3
  have tr : 3*t = O 1 + I 1*R := by dsimp [t]; ring
  have ht : 0 < t := by
    rcases hb.eq_or_lt with z | pos
    · dsimp [t]; rw [← z, mul_zero]; linarith
    · dsimp [t]; positivity
  have ox₁ : O X = A*O 1 := by simpa using ox 1
  have iy₁ : I Y = B*I 1 := by simpa using iy 1
  have ox₂ : O (X^2) = A^2*O 1 := by rw [sq, ox, ox₁]; ring
  have iy₂ : I (Y^2) = B^2*I 1 := by rw [sq, iy, iy₁]; ring
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at x y xx yy xy xxy xyy four
  have ix₁ : I X = -A*O 1 := by linear_combination x - ox₁
  have oy₁ : O Y = -B*I 1 := by linear_combination y - iy₁
  have ix₂ : I (X^2) = t-A^2*O 1 := by dsimp [t]; linear_combination xx - ox₂
  have oy₂ : O (Y^2) = t-B^2*I 1 := by dsimp [t]; linear_combination yy - iy₂
  have e : h*t = -A*B := by
    rw [ox, mul_comm X Y, iy, ix₁, oy₁] at xy
    dsimp [t]
    linear_combination -xy - A*B*mass
  have e₁ : 5*B*(t-A^2) = -(1-R)*I 1*B + 2*h*(1-R)*O 1*A := by
    rw [show X^2*Y = X*(X*Y) by ring, ox, ox,
      show X*(X*Y) = Y*X^2 by ring, iy, oy₁, iy₁, ix₁, ox₁, ix₂] at xxy
    linear_combination xxy + 5*A^2*B*mass
  have e₂ : 5*A*(t-B^2) = (1-R)*O 1*A - 2*h*(1-R)*I 1*B := by
    rw [ox, show X*Y^2 = Y*(Y*X) by ring, iy, iy, oy₁, iy₁, ix₁, ox₁, oy₂] at xyy
    linear_combination xyy + 5*B^2*A*mass
  have va : O 1*A^2 < I 1*t := by
    rw [ix₁, ix₂] at vi
    linear_combination vi - O 1*A^2*mass
  have vb : I 1*B^2 < O 1*t := by
    rw [oy₁, oy₂] at vo
    linear_combination vo - I 1*B^2*mass
  obtain ⟨az, bz, hz⟩ := centered ha hb hr' hr.le ht tr va vb e e₁ e₂
  have bad := four hz
  rw [show X^2*Y^2 = X*(X*Y^2) by ring, ox,
    show X*(X*Y^2) = Y*(Y*X^2) by ring, iy, ox₂, ix₂, oy₂, iy₂, az, bz] at bad
  have le : O 1 + R^2*I 1 ≤ 3*t := by
    rw [tr, mul_comm (I 1)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by nlinarith only [hr, hr']) hb)
  linarith only [bad, le, mul_pos ht hr, ht]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes
