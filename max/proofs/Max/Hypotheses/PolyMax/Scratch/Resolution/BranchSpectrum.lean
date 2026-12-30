import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchEigen
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # An actual eigenvector for the transverse test

For a symmetric trace-free spatial derivative the two extreme
eigenvalues have opposite signs and magnitudes within a factor two.
The middle eigenvector therefore has transverse gain comparable to the
operator norm, including the case of tied eigenvalues. When it fails
the transverse test, the derivative is small in every direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

open Electrostatics Conditioned BranchCone BranchEigen

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L W : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem bounds {spec : Fin 3 → ℝ} (order : Antitone spec)
    (tr : spec 0 + spec 1 + spec 2 = 0) (i : Fin 3) :
    |spec i| ≤ 2 * min (spec 0) (-spec 2) := by
  have a := order (show (0 : Fin 3) ≤ 1 by decide)
  have b := order (show (1 : Fin 3) ≤ 2 by decide)
  have left := order (show (0 : Fin 3) ≤ i from Fin.zero_le i)
  have right := order (show i ≤ (2 : Fin 3) from Fin.le_last i)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

private theorem balance {D : Space →ₗ[ℝ] Space} (sym : D.IsSymmetric)
    (tr : LinearMap.trace ℝ Space D = 0) :
    ∃ (e : Space) (r b : ℝ), ‖e‖ = 1 ∧ D e = r • e ∧ 0 ≤ b ∧
      (∀ v, ‖D v‖ ≤ 2*b*‖v‖) ∧ (∀ v, ⟪e,v⟫ = 0 → b * ‖v‖ ≤ ‖D v‖) := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let a := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eigen (i : Fin 3) : D (E i) = a i • E i := sym.apply_eigenvectorBasis dim i
  have total : a 0 + a 1 + a 2 = 0 := by
    rw [sym.trace_eq_sum_eigenvalues dim,Fin.sum_univ_three] at tr
    exact tr
  have order : Antitone a := sym.eigenvalues_antitone dim
  let b := min (a 0) (-a 2)
  have pos : 0 ≤ b := by
    have h := bounds order total 1
    unfold b
    linarith [abs_nonneg (a 1)]
  have project (v : Space) (i : Fin 3) : ‖⟪E i,D v⟫‖ = |a i| * ‖⟪E i,v⟫‖ := by
    rw [← sym (E i) v,eigen,real_inner_smul_left,norm_mul,Real.norm_eq_abs (a i)]
  refine ⟨E 1,a 1,b,E.norm_eq_one _,eigen _,pos,?_,?_⟩
  · intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,← E.sum_sq_norm_inner_right,← E.sum_sq_norm_inner_right v,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [project,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (bounds order total i) _) (sq_nonneg _)
  · intro v hv
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,← E.sum_sq_norm_inner_right,← E.sum_sq_norm_inner_right (D v),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [project,mul_pow]
    by_cases mid : i = 1
    · simp [mid,hv]
    have le : b ≤ |a i| := by
      fin_cases i
      · exact (min_le_left ..).trans (le_abs_self _)
      · exact (mid rfl).elim
      · exact (min_le_right ..).trans (neg_le_abs _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos le _) (sq_nonneg _)

/-- Collapse of the entire derivative relative to the unsigned slope. -/
def Flat (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) : Prop :=
  (2:ℝ)^L * ‖fderiv ℝ (field p q) x‖ ≤ 2 * slope p q x

theorem alternative (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (L : ℕ) :
    Flat p q x L ∨ ∃ e, Axis p q x e ∧ Transverse p q x e L := by
  let D := fderiv ℝ (field p q) x
  obtain ⟨e,r,b,unit,eq,nn,hi,lo⟩ := balance (D := D.toLinearMap)
    (symmetric_fderiv_field off q) (trace_fderiv_field off q)
  rcases le_total ((2:ℝ)^L * b) (slope p q x) with low | high
  · left
    have norm := D.opNorm_le_bound (by positivity : 0 ≤ 2*b) hi
    change (2:ℝ)^L * ‖D‖ ≤ _
    linarith only [low,mul_le_mul_of_nonneg_left norm (by positivity : (0:ℝ) ≤ 2^L)]
  right
  refine ⟨e,⟨unit,r,eq⟩,fun v hv => ?_⟩
  exact (mul_le_mul_of_nonneg_right high (norm_nonneg v)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lo v hv) (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum
