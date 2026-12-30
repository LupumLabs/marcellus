import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTorus
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMass

/-! # Quantitative lower bound on the Gaussian square of a product

For two ternary forms with total degree m this costs 14m binary digits
relative to m! times the squared product of their coefficient sizes.
The contributions are 6m from the two circle coefficient estimates,
6m from retaining only largest coefficients and 2m from the torus norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormLower

open MvPolynomial BranchFormGaussian BranchFormMass

set_option autoImplicit false
noncomputable section

variable {σ : Type} [Fintype σ] {P Q : Poly σ} {r s : ℕ}

theorem energy (hp : P.IsHomogeneous r) (hq : Q.IsHomogeneous s) :
    ((r+s).factorial:ℝ) * (size P * size Q)^2 ≤
      ((2^(r+s))^(Fintype.card σ))^4 * (Fintype.card σ:ℝ)^(r+s) * avg ((P*Q)^2) := by
  obtain ⟨i,h⟩ := large hp.totalDegree_le
  obtain ⟨j,k⟩ := large hq.totalDegree_le
  have low := BranchFormTorus.factor i j hp hq
  let A : ℝ := (2^(r+s))^(Fintype.card σ)
  have le : size P * size Q ≤ A * (|coeff i P| * |coeff j Q|) := by
    apply (mul_le_mul h k (nonneg _) ((nonneg _).trans h)).trans
    rw [mul_mul_mul_comm,← mul_pow,← pow_add]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (nonneg _) (nonneg _)) le 2) (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow A,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left low (sq_nonneg A)).trans_eq ?_
  unfold A
  ring

theorem ternary {R S : Poly (Fin 3)} (hp : R.IsHomogeneous r) (hq : S.IsHomogeneous s) :
    ((r+s).factorial:ℝ) * (size R * size S)^2 ≤ 2^(14*(r+s)) * avg ((R*S)^2) := by
  apply (energy hp hq).trans
  apply mul_le_mul_of_nonneg_right _ (BranchFormEnergy.nonnegative _)
  rw [Fintype.card_fin]
  have le : ((3:ℕ):ℝ)^(r+s) ≤ ((2:ℝ)^2)^(r+s) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ (((2:ℝ)^(r+s))^3)^4 by positivity)).trans
  exact le_of_eq (by simp only [← pow_mul,← pow_add]; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormLower
