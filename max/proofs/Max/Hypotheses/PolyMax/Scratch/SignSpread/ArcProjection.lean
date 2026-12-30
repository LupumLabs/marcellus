import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCoordinates

/-! # The first linear test is the physical polar equation

The rescaling on a rational curve has sign equal to the sign of the
chart denominator. The test is used only for zeros, so it works on
both signs with one polynomial family and positive inverse distances.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcProjection

open Electrostatics Challenge Folds Prepared Curve Polynomial Finset

set_option autoImplicit false
noncomputable section


open ArcCoordinates EventPhysical EventModel
open scoped RealInnerProductSpace

variable {n : ℕ} {a : Coordinates} {b : ℝ[X]} {t : ℝ} {p : Fin n → Space}

def test (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :=
  vector (plane a b p i) (square a b p) q (fun _ => -(3:ℝ)/2)

theorem component (ht : b.eval t ≠ 0) (h : t ∈ Positive (square a b p))
    (q : Fin n → ℝ) (i : Fin n) (k : Fin 3) :
    let x := rational a b t
    test a b p q i t k = b.eval t ^ 3 / |b.eval t| ^ 3 *
      EventModel.residual p q i x (exactInput p x) k := by
  have away := (positive_iff ht).mp h
  simp only [test,vector,EventModel.residual,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,path_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have pos := dist_pos.mpr (away j)
  have nz := abs_ne_zero.mpr ht
  rw [plane_eval ht,square_eval ht,
    inverse_power (k := 3) (e := -3/2) (mul_nonneg (abs_nonneg _) dist_nonneg) (by norm_num)]
  simp only [forceTerm,r2,exactInput]
  field_simp

theorem polar (ht : b.eval t ≠ 0) (h : t ∈ Positive (square a b p))
    (q : Fin n → ℝ) (i : Fin n) :
    let x := rational a b t
    test a b p q i t = 0 ↔
      Folds.force (line p q i) (Polar.increment p q i x,x) = 0 := by
  have away := (positive_iff ht).mp h
  have nz := dist_ne_zero.mpr (away i)
  let x := rational a b t
  have e : test a b p q i t =
      (b.eval t ^ 3 / |b.eval t|^3 * dist x (p i)^2) • field p (adjusted p q i x) x := by
    ext k
    rw [component ht h,EventPhysical.force away,PiLp.smul_apply,smul_eq_mul,mul_assoc]
    rfl
  rw [e,smul_eq_zero,or_iff_right (mul_ne_zero
    (div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (abs_ne_zero.mpr ht))) (pow_ne_zero _ nz))]
  simp only [Folds.force,adjusted,line,Generic.sites,x]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcProjection
