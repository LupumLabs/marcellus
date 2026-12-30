import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSection
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Three dyadic isotropic shifts of a harmonic linear map

At most two eigenvalues have the sign opposing a nonzero net
monopole. Each such eigenvalue can prevent the desired gain at
only one of the three radii. In particular the test does not
bound the size of the exterior Jacobian at all.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpectrum

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {l : Fin 3 → ℝ} {a : ℝ}

def Gap (l : Fin 3 → ℝ) (a : ℝ) := ∀ i, |a| ≤ 8 * |a+l i|

theorem choose (order : Antitone l) (total : l 0 + l 1 + l 2 = 0) (nz : a ≠ 0) :
    Gap l a ∨ Gap l (a/8) ∨ Gap l (a/64) := by
  by_contra h
  unfold Gap at h
  push Not at h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  have small (t u : ℝ) (h : 8 * |t+u| < |t|) : -(|t|/8) < t+u ∧ t+u < |t|/8 :=
    abs_lt.mp (by linarith only [h])
  replace hi := small _ _ hi
  replace hj := small _ _ hj
  replace hk := small _ _ hk
  have ab := order (show (0 : Fin 3) ≤ 1 by decide)
  have bc := order (show (1 : Fin 3) ≤ 2 by decide)
  rcases nz.lt_or_gt with neg | pos
  · rw [abs_of_neg neg] at hi
    rw [abs_of_neg (by linarith : a/8 < 0)] at hj
    rw [abs_of_neg (by linarith : a/64 < 0)] at hk
    have ij : i < j := lt_of_not_ge fun le => by linarith [order le]
    have jk : j < k := lt_of_not_ge fun le => by linarith [order le]
    have e : k = 2 := by omega
    rw [e] at hk
    linarith
  rw [abs_of_pos pos] at hi
  rw [abs_of_pos (by linarith : 0 < a/8)] at hj
  rw [abs_of_pos (by linarith : 0 < a/64)] at hk
  have ij : j < i := lt_of_not_ge fun le => by linarith [order le]
  have jk : k < j := lt_of_not_ge fun le => by linarith [order le]
  have e : k = 0 := by omega
  rw [e] at hk
  linarith

def Gain (D : Space →ₗ[ℝ] Space) (a : ℝ) :=
  ∀ v : Space, |a| * ‖v‖ ≤ 8 * ‖a • v + D v‖

theorem lower {D : Space →ₗ[ℝ] Space} (sym : D.IsSymmetric)
    (E : OrthonormalBasis (Fin 3) ℝ Space) (eig : ∀ i, D (E i) = l i • E i)
    (ok : Gap l a) : Gain D a := by
  intro v
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,← E.sum_sq_norm_inner_right v,
    ← E.sum_sq_norm_inner_right (a • v + D v),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_add_right,real_inner_smul_right,← sym (E i) v,eig,real_inner_smul_left,
    ← add_mul,norm_mul,Real.norm_eq_abs (a+l i),mul_pow,← mul_assoc,← mul_pow 8]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ok i) 2) (sq_nonneg _)

theorem one {D : Space →ₗ[ℝ] Space} (sym : D.IsSymmetric)
    (zero : ∀ E : OrthonormalBasis (Fin 3) ℝ Space, ∑ i, ⟪D (E i),E i⟫ = 0)
    (nz : a ≠ 0) : Gain D a ∨ Gain D (a/8) ∨ Gain D (a/64) := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let l := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eig (i : Fin 3) : D (E i) = l i • E i := sym.apply_eigenvectorBasis dim i
  have total := zero E
  simp only [eig,real_inner_smul_left,real_inner_self_eq_norm_sq,E.norm_eq_one,one_pow,
    mul_one,Fin.sum_univ_three] at total
  exact (choose (sym.eigenvalues_antitone dim) total nz).imp (lower sym E eig)
    (Or.imp (lower sym E eig) (lower sym E eig))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpectrum
