import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticIdentity

/-! # Full operator gain forces a large real directional response

A lower bound on the norm of the third derivative implies a real
response at cost seven bits. The polarization loss is 64 and the
remaining bit makes a strict contradiction possible without needing
an equality case. This conclusion includes every shape of the tensor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticAmplitude

open Electrostatics Conditioned SplitScale NormedSpace BranchCuspImplicit
open BranchQuarticTensor BranchQuarticOrder BranchQuarticNormal BranchCuspTensor
open scoped RealInnerProductSpace BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {A : ℝ}

private theorem op (D : Trilinear) (pos : 0 ≤ A) (h : ∀ a y z w : Space,
    ‖a‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 → |⟪a,D y z w⟫| ≤ A) :
    ‖D‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm pos fun y hy => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm pos fun z hz => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm pos fun w hw => ?_
  by_cases zero : D y z w = 0
  · rwa [zero,norm_zero]
  have val := h (normalize (D y z w)) y z w (norm_normalize zero) hy hz hw
  rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr zero),abs_of_nonneg (norm_nonneg _)] at val
  exact val

theorem operator (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (nn : 0 ≤ A) (bound : ∀ v,
      |quart (directions p x) (weights p q x) v| ≤ A*‖v‖^4) :
    gap p x ^ 2 * ‖T p q x‖ ≤ 64*A*slope p q x := by
  have gp := gap_pos off
  have sp := slope_pos live off
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  refine op _ (by positivity) ?_
  intro a y z w ha hy hz hw
  have h := BranchQuarticIdentity.contraction _ _ nn bound ha.le hy.le hz.le hw.le
  have eq := congrArg abs (normalized off q a y z w)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6),
    abs_of_pos (by positivity : 0 < gap p x ^ 2 / slope p q x)] at eq
  rw [eq,div_mul_eq_mul_div,div_le_iff₀ sp] at h
  rwa [le_div_iff₀ (by positivity),mul_comm]

theorem large (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (high : Large p q x K) :
    BranchQuarticPeak.Large (directions p x) (weights p q x) (K+7) := by
  by_contra bad
  unfold BranchQuarticPeak.Large at bad
  push Not at bad
  have h : ∀ v,
      |quart (directions p x) (weights p q x) v| ≤ (1/(2:ℝ)^(K+7))*‖v‖^4 := by
    intro v
    by_cases zero : v = 0
    · simp [zero,quart,form,piece]
    have le := (bad _ (norm_normalize zero)).le
    rw [mul_comm,← le_div_iff₀ (by positivity)] at le
    have mid := mul_le_mul_of_nonneg_right le (pow_nonneg (norm_nonneg v) 4)
    rw [← abs_of_nonneg (pow_nonneg (norm_nonneg v) 4),← abs_mul,mul_comm _ (‖v‖^4),
      ← BranchQuarticTensor.scale,norm_smul_normalize,
      abs_of_nonneg (pow_nonneg (norm_nonneg v) 4)] at mid
    exact mid
  have paid := mul_le_mul_of_nonneg_left (operator live off (by positivity) h)
    (show 0 ≤ (2:ℝ)^K by positivity)
  rw [← mul_assoc] at paid
  have le := le_trans high paid
  have sp := slope_pos live off
  rw [pow_add] at le
  field_simp at le
  linarith

theorem directional (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (high : Large p q x K) :
    ∃ v, ‖v‖ = 1 ∧ 1 ≤ 2^(K+7) *
      |(gap p x ^ 2 / (6*slope p q x)) * ⟪v,T p q x v v v⟫| := by
  obtain ⟨v,one,lo⟩ := large live off high
  refine ⟨v,one,?_⟩
  have eq : (gap p x ^ 2 / (6*slope p q x)) * ⟪v,T p q x v v v⟫ =
      quart (directions p x) (weights p q x) v := by
    rw [quart,← mul_right_inj' (by norm_num : (6:ℝ) ≠ 0),normalized off]
    ring
  rwa [eq]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticAmplitude
