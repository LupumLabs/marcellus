import Navier.Analysis.ShearColumnPhaseBoundBox

/-!
# Two squares for the large-drift end of the amplitude range

After completing the squares in the second harmonic, the sign is that
of a quartic in drift squared. Above 3.34 add one percent of the
remaining budget before taking the squares.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set

set_option autoImplicit false
noncomputable section

private def sine (u r : ℝ) := 0.11427 + 0.04102*u + r

private def cosine (u r : ℝ) := 0.10914 + 0.03866*u + r

private def linear (u r : ℝ) := 0.026476848 + 0.107813904*u + 1.06*r

private def cross (u : ℝ) := 0.138130464 - 0.00128*u

private def slack (u r : ℝ) :=
  1.67999 - 1.673690625536 + 0.0614375261056*u - r*(4 - 1.4224^2 - 0.53^2 - u/2)

private def positive (u r : ℝ) :=
  cosine u r * (linear u r)^2 + sine u r * u * (cross u)^2 ≤
    4 * sine u r * cosine u r * slack u r

private theorem quartic {u : ℝ} (hu : u ∈ Icc (0:ℝ) 4) :
    ∃ r : ℝ, 0 ≤ r ∧ positive u r := by
  rcases le_total u 3.34 with h|h
  · refine ⟨0, le_rfl, ?_⟩
    unfold positive sine cosine linear cross slack
    linarith only [hu.1, h, mul_le_mul_of_nonneg_left h hu.1,
      mul_le_mul_of_nonneg_left h (sq_nonneg u),
      mul_le_mul_of_nonneg_left h (pow_nonneg hu.1 3)]
  · refine ⟨0.01, by norm_num, ?_⟩
    let v := u - 3.34
    have hv : 0 ≤ v := sub_nonneg.mpr h
    have top : v ≤ 0.66 := by unfold v; linarith only [hu.2]
    rw [show u = v + 3.34 from (sub_add_cancel _ _).symm]
    unfold positive sine cosine linear cross slack
    linarith only [hv, top, mul_le_mul_of_nonneg_left top hv,
      mul_le_mul_of_nonneg_left top (sq_nonneg v),
      mul_le_mul_of_nonneg_left top (pow_nonneg hv 3)]

private theorem complete {p q m z d R : ℝ} (hp : 0 < p) (hq : 0 < q)
    (test : q*m^2 + p*d^2*z^2 ≤ 4*p*q*R) (y c : ℝ) :
    m*y + z*c*d - p*y^2 - q*c^2 ≤ R := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4*p*q by positivity)).mp
  linarith only [test, mul_nonneg hq.le (sq_nonneg (2*p*y-m)),
    mul_nonneg hp.le (sq_nonneg (2*q*c-z*d))]

theorem two_squares {y c d : ℝ} (hd : d^2 ≤ 4)
    (budget : 1.4224^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    1.673690625536 + 0.026476848*y - 0.11427*y^2 +
      (0.138130464 - 0.00128*d^2)*c*d - 0.10914*c^2 +
      (-0.0614375261056 + 0.107813904*y - 0.04102*y^2 - 0.03866*c^2)*d^2 ≤ 1.67999 := by
  obtain ⟨r,hr,test⟩ := quartic ⟨sq_nonneg d,hd⟩
  have h := complete (p := sine (d^2) r) (q := cosine (d^2) r)
    (m := linear (d^2) r) (z := cross (d^2)) (d := d) (R := slack (d^2) r)
    (by unfold sine; positivity) (by unfold cosine; positivity) test y c
  unfold sine cosine linear cross slack at h
  linarith only [h, mul_le_mul_of_nonneg_left budget hr]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.two_squares' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.two_squares
