import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingSurface

/-! # An unchanged linear polynomial and a smaller norm after restriction

The ambient third equation and its one-source representative have
exactly the same order-two truncation. Only the latter needs to be
controlled on the transverse zero set. Its own first 2n norm is
2ε·192r, since n = 1 after replacing the equal radii by their sum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingRow

open Electrostatics MvPolynomial SplitScale Finset BranchJetRing BranchJetRingChart
open HeightAdaptiveProjected HeightAdaptiveMap HeightAdaptiveOmit HeightAdaptiveRingSurface
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {P : Fin n → Space} {ε : ℝ}

theorem away (i) : 0 ≠ site i := off 0

theorem gap_one : gap site 0 = 1 := by simp [gap,site,one]

theorem central (ε : ℝ) : field site (charge ε) 0 2 = 0 := by
  have h := along ε 0
  simpa [coord] using h

theorem linear (ε : ℝ) (u : Space) :
    fderiv ℝ (field site (charge ε)) 0 u 2 = 2*ε*u 2 := by
  rw [fderiv_field away,jacobian_apply]
  simp [site,charge,p,BranchFlatModel.basis]

theorem first (offsite : ∀ i, 0 ≠ P i) (Q : Fin n → ℝ) (s : ℝ) (u : Space) :
    ⟪e,HeightAdaptiveVector.vector P Q 0 s 1 u⟫ =
      s * fderiv ℝ (field P Q) 0 u 2 := by
  rw [HeightAdaptiveVector.vector,BranchJetTensor.line (analyticAt_field offsite Q).contDiffAt,
    iteratedFDeriv_one_apply,real_inner_smul_right,coord]
  simp

theorem measured (lo : 0 ≤ ε) : Bound site (charge ε) 0 e r (2*ε*t) := by
  refine ⟨away,rp,by have := tp; positivity,by norm_num [tr,t,gap_one],?_⟩
  intro k early u one
  have tp' := tp
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simpa only [HeightAdaptiveVector.vector,iteratedDeriv_zero,zero_smul,add_zero,
      real_inner_smul_right,coord,central,mul_zero,abs_zero] using
      (show 0 ≤ 2*ε*t by positivity)
  rw [first away,tr,linear,mul_left_comm t,← mul_assoc,abs_mul,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans one.le

theorem shape (offsite : ∀ i, 0 ≠ P i) (Q : Fin n → ℝ)
    (z : field P Q 0 2 = 0) (linear : ∀ u, fderiv ℝ (field P Q) 0 u 2 = 2*ε*u 2) :
    truncation P Q 0 e r standard 2 = C (2*ε*r) * X 2 := by
  apply MvPolynomial.funext
  intro x
  let u : Space := WithLp.toLp 2 x
  change eval u _ = eval u _
  rw [truncation,compose,usual,map_sum,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  rw [value offsite,value offsite,first offsite,linear,map_mul,eval_C,eval_X]
  simp only [HeightAdaptiveVector.vector,iteratedDeriv_zero,zero_smul,add_zero,
    real_inner_smul_right,coord,z]
  ring

theorem merged (ε : ℝ) :
    truncation site (charge ε) 0 e r standard 2 = C (2*ε*r) * X 2 :=
  shape away (charge ε) (central ε) (linear ε)

theorem unchanged (ε : ℝ) :
    truncation p (q ε) 0 e r standard 2 = truncation site (charge ε) 0 e r standard 2 := by
  rw [merged]
  exact shape off (q ε) (by rw [(root ε).2,PiLp.zero_apply]) fun u => derivative ε u 2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingRow
