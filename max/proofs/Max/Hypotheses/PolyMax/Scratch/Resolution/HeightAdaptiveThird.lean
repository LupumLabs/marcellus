import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVisible
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticAmplitude

/-! # Physical operator tests through third order

At orders two and three the signed Legendre recurrence recovers the
same diagonal contractions as direct spatial differentiation. The
operator hypotheses therefore imply the common visibility test with
r = 3 and K replaced by 3K+93. This is a pointwise assertion, with
no requirement of regularity or any nearby roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveThird

open Electrostatics Conditioned SplitScale BranchSpectrum HeightAdaptiveVisible
open HeightAdaptiveAxial HeightAdaptiveOrder HeightAdaptiveDerivative BranchCuspImplicit
open NormedSpace Finset
open scoped RealInnerProductSpace BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

theorem second (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (q : Fin n → ℝ) :
    iteratedDeriv 2 (curve p q x e) 0 = BranchMoment.moment p q x e e := by
  rw [formula (t := 0) (by simpa only [zero_smul,add_zero] using off) one,
    BranchMoment.axial p q x one,series,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [term,zero_smul,add_zero,NormedSpace.normalize,real_inner_smul_left,
    inv_mul_eq_div,dist_eq_norm]
  norm_num [Nat.factorial,poly]
  ring

theorem third (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (q : Fin n → ℝ) :
    iteratedDeriv 3 (curve p q x e) 0 = ⟪e,T p q x e e e⟫ := by
  rw [formula (t := 0) (by simpa only [zero_smul,add_zero] using off) one,
    BranchQuarticOrder.physical off,series,mul_sum,BranchQuarticTensor.form,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [term,zero_smul,add_zero,BranchQuarticOrder.directions,BranchQuarticOrder.raw,
    BranchQuarticTensor.piece,real_inner_self_eq_norm_sq,one,NormedSpace.normalize,
    real_inner_smul_left,inv_mul_eq_div,dist_eq_norm]
  norm_num [Nat.factorial,poly]
  ring

variable [NeZero n]

def Good (p : Fin n → Space) (q : Fin n → ℝ) (K : ℕ) (x : Space) : Prop :=
  ¬ Flat p q x (3*K+121) ∨ BranchBinarySlice.Large p q x (2*K+74) ∨
    BranchQuarticNormal.Large p q x K

theorem second_high (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (big : BranchBinarySlice.Large p q x K) : High p q x 3 (K+10) := by
  obtain ⟨v,hv,lo⟩ := HeightAnnulusBalance.peak live off big
  refine ⟨1,le_rfl,by decide,v,hv,?_⟩
  rw [second off hv,pow_one,show K+10 = K+9+1 by omega,pow_succ]
  norm_num [Nat.factorial]
  linarith only [lo]

theorem third_high (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (big : BranchQuarticNormal.Large p q x K) : High p q x 3 (K+7) := by
  obtain ⟨v,hv,lo⟩ := BranchQuarticAmplitude.directional live off big
  refine ⟨2,by decide,le_rfl,v,hv,?_⟩
  have gp := gap_pos off
  have sp := slope_pos live off
  rw [third off hv]
  rw [abs_mul,abs_of_pos (by positivity : 0 < gap p x^2 / (6*slope p q x))] at lo
  field_simp at lo
  norm_num [Nat.factorial]
  linarith only [lo]

theorem extend {r L : ℕ} (off : ∀ i, x ≠ p i) (h : High p q x r K) (le : K ≤ L) :
    High p q x r L := by
  obtain ⟨d,pos,ord,v,hv,low⟩ := h
  refine ⟨d,pos,ord,v,hv,low.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) le) (pow_nonneg (gap_pos off).le d)) (abs_nonneg _)

theorem visible (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (good : Good p q K x) :
    Visible p q x 3 (3*K+93) := by
  rcases good with a|b|c
  · exact .inl a
  · exact .inr (extend off (second_high live off b) (by omega))
  exact .inr (extend off (third_high live off c) (by omega))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveThird
