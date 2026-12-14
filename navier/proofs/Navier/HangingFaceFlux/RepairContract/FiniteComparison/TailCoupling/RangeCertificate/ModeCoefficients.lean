import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Geometry

/-! Rational monomial coefficients for the compact physical Legendre modes. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Finset PhysicalRTk Polynomial

/-- Coefficient of `x^a` in `Pₙ(2x-1)`, in the local coordinate `x ∈ [0,1]`. -/
def modeCoeff (n a : ℕ) : ℚ :=
  (-1) ^ n * (if h : a < n + 1 then legendreCoeff n ⟨a, h⟩ else 0)

private theorem modeCoeff_eq (n a : ℕ) :
    modeCoeff n a = (-1) ^ n * (legendre n).coeff a := by
  rw [legendre_eq_dense, coeff_dense]
  rfl

private theorem reflected_mode (n : ℕ) : (legendre n).comp (1 - X) = (-1) ^ n * legendre n := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n)
  rw [Polynomial.map_mul, map_comp] at h
  simp only [Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_sub,
    Polynomial.map_X] at h
  have hs : ((-1 : ℚ[X]) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1) ^ n * (-1) ^ n) * (legendre n).comp (1 - X) := by rw [hs, one_mul]
    _ = _ := by rw [mul_assoc]; exact congrArg (((-1 : ℚ[X]) ^ n) * ·) h

theorem mode_eq_sum (n m : ℕ) (hn : n < m) (x : ℝ) :
    mode n x = ∑ a ∈ range m, (modeCoeff n a : ℝ) * x ^ a := by
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x) (reflected_mode n)
  simp only [map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    eval_comp, eval_sub, eval_one, eval_X, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, eval_mul, eval_pow, eval_neg] at h
  rw [show mode n x = (-1 : ℝ) ^ n * (legendre n).eval₂ (algebraMap ℚ ℝ) x by
    simpa [mode, eval_map] using h]
  rw [eval₂_eq_sum_range' _ (by simpa using hn), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [modeCoeff_eq, mul_assoc]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
