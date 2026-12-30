import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFactors
import Mathlib.Algebra.Order.Chebyshev

/-! # From a Gaussian square to a uniform torus bound

Euler's identity converts each torus evaluation into a sum of first
derivatives. The energy inequality cancels one factor of the degree.
After iteration the resulting factorial compensates the Gaussian growth
of degree-d coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTorus

open MvPolynomial Finset BranchFormGaussian BranchFormSection BranchFormFactors

set_option autoImplicit false
noncomputable section

variable {σ : Type} [Fintype σ] {P Q : Poly σ} {d e : ℕ} {z : σ → ℂ}

private theorem row (hom : P.IsHomogeneous d) (hz : ∀ i, ‖z i‖ = 1) :
    ((d:ℝ) * ‖value z P‖)^2 ≤
      Fintype.card σ * ∑ i, ‖value z (pderiv i P)‖^2 := by
  have eq : ∑ i, z i * value z (pderiv i P) = (d:ℂ) * value z P := by
    have h := congrArg (value z) hom.sum_X_mul_pderiv
    simpa [value,nsmul_eq_mul] using h
  have tri := norm_sum_le (univ : Finset σ) (fun i => z i * value z (pderiv i P))
  rw [eq,norm_mul,Complex.norm_natCast] at tri
  simp only [norm_mul,hz,one_mul] at tri
  exact (pow_le_pow_left₀ (by positivity) tri 2).trans (by
    simpa only [card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖value z (pderiv i P)‖)))

theorem evaluation (hom : P.IsHomogeneous d) (hz : ∀ i, ‖z i‖ = 1) :
    (d.factorial:ℝ) * ‖value z P‖^2 ≤ (Fintype.card σ:ℝ)^d * avg (P*P) := by
  induction d generalizing P with
  | zero =>
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hom.totalDegree_le)
    rw [c,← map_mul,constant]
    simp [value,sq]
  | succ d ih =>
    have each (i : σ) (_ : i ∈ univ) := ih (hom.pderiv (i := i))
    have cost := sum_le_sum each
    rw [← mul_sum,← mul_sum] at cost
    have pay := (BranchFormEnergy.energy hom.totalDegree_le).2.1
    have bound := cost.trans (mul_le_mul_of_nonneg_left pay
      (show (0:ℝ) ≤ (Fintype.card σ:ℝ)^d by positivity))
    have stage := mul_le_mul_of_nonneg_left (row hom hz) (Nat.cast_nonneg (α := ℝ) d.factorial)
    have step := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ (Fintype.card σ:ℝ) d]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(d+1:ℕ) by positivity)
    linarith only [stage,step]

theorem factor (s t : σ →₀ ℕ) (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous e) :
    ((d+e).factorial:ℝ) * (|coeff s P| * |coeff t Q|)^2 ≤
      ((2^(d+e))^(Fintype.card σ))^2 * (Fintype.card σ:ℝ)^(d+e) * avg ((P*Q)^2) := by
  let B := (Fintype.card σ:ℝ)^(d+e) * avg ((P*Q)^2) / (d+e).factorial
  have b : 0 ≤ B := by
    have := BranchFormEnergy.nonnegative (P*Q)
    unfold B
    positivity
  have cap : Cap (P*Q) (Real.sqrt B) := by
    intro x hx
    apply (Real.le_sqrt (norm_nonneg _) b).mpr
    rw [le_div_iff₀ (by positivity),mul_comm]
    simpa only [sq] using evaluation (hp.mul hq) hx
  have h := pow_le_pow_left₀ (by positivity)
    (product s t hp.totalDegree_le hq.totalDegree_le (Real.sqrt_nonneg _) cap) 2
  rw [mul_pow _ (Real.sqrt B),Real.sq_sqrt b] at h
  unfold B at h
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← mul_assoc,mul_comm] at h
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTorus
