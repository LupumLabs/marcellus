import Navier.Analysis.ShearFourierBranch
import Navier.Analysis.ShearFourierForms
import Navier.Analysis.ShearFourierEmbed
import Navier.Analysis.ShearFourierMajorantProduction
import Navier.Analysis.ShearFourierTest

/-!
# Fourier derivative graph in the full weak space

Only the modal derivatives are continuous. The derivative pairing
uses one spatial derivative from the test vector. No derivative of the
trajectory in the energy norm is needed for the moving-test argument.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def clamp (t : ℝ) := projIcc 0 T (by linarith [hT.1]) t

theorem clamp_mem {t : ℝ} (ht : t ∈ Icc 0 T) : clamp hT t = ⟨t,ht⟩ :=
  projIcc_of_mem _ ht

def graph : Submodule ℝ (Trajectory T × (ℝ → Form →ₗ[ℝ] ℝ)) where
  carrier := {q | ∃ g : K → Path T,
    (Summable fun k => ‖g k‖ / wt k) ∧
    (∀ k t, ∀ ht : t ∈ Icc 0 T, HasDerivWithinAt (heatEval hT (coeff k q.1.val))
      (g k ⟨t,ht⟩) (Icc 0 T) t) ∧
    ∀ x : Form, ∀ s : Icc (0 : ℝ) T, HasSum (dtRow x.val g s) (q.2 s x)}
  zero_mem' := by
    refine ⟨0, by simp, ?_, ?_⟩
    · intro k t ht
      change HasDerivWithinAt (heatEval hT (coeff k 0)) 0 _ _
      rw [map_zero]
      exact hasDerivWithinAt_const t (Icc 0 T) 0
    · intro x s
      exact (hasSum_zero (β := K) (α := ℝ)).congr_fun fun k => by simp [dtRow]
  add_mem' := by
    rintro ⟨y,f⟩ ⟨z,h⟩ ⟨g,ig,dy,sy⟩ ⟨u,iu,dz,sz⟩
    refine ⟨g+u, ?_, ?_, ?_⟩
    · refine (ig.add iu).of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (wt_pos k).le) ?_
      intro k
      rw [Pi.add_apply, ← add_div]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (wt_pos k).le
    · intro k t ht
      change HasDerivWithinAt (heatEval hT (coeff k (y.val + z.val))) _ _ _
      rw [map_add]
      exact (dy k t ht).add (dz k t ht)
    · intro x s
      exact ((sy x s).add (sz x s)).congr_fun fun k => by
        simp [dtRow, inner_add_right, add_div]
  smul_mem' := by
    rintro c ⟨y,f⟩ ⟨g,ig,dy,sy⟩
    refine ⟨c • g, ?_, ?_, ?_⟩
    · simpa only [Pi.smul_apply, norm_smul, mul_div_assoc] using ig.mul_left ‖c‖
    · intro k t ht
      change HasDerivWithinAt (heatEval hT (coeff k (c • y.val))) _ _ _
      rw [map_smul]
      exact (dy k t ht).const_smul c
    · intro x s
      exact ((sy x s).mul_left c).congr_fun fun k => by
        simp [dtRow, real_inner_smul_right, mul_div_assoc]

theorem equation_mem {b : Bool} {y : Trajectory T} {f : Series T}
    {v : ℝ → Form →ₗ[ℝ] ℝ} (hy : Equation hT b y.val f)
    (hv : ∀ x : Form, ∀ s : Icc (0 : ℝ) T, HasSum (dtRow x.val (rate b y.val f) s) (v s x)) :
    (y,v) ∈ graph hT := ⟨_, rate_summable b y.val f, hy, hv⟩

theorem pairing_continuous (y : Trajectory T) (g : K → Path T)
    (hg : Summable fun k => ‖g k‖ / wt k) :
    Continuous fun s => ∑' k, dtRow (insert s y).val g s k := by
  refine continuous_tsum ?_ (hg.mul_left ‖y.val‖) ?_
  · intro k
    simp only [dtRow, insert_apply, if_true]
    exact ((coeff k y.val).continuous.inner (𝕜 := ℝ) (g k).continuous).div_const 2
  · intro k s
    rw [dtRow, insert_apply, if_pos rfl, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := (abs_real_inner_le_norm (coeff k y.val s) (g k s)).trans
      (mul_le_mul ((coeff k y.val).norm_coe_le_norm s) ((g k).norm_coe_le_norm s)
        (norm_nonneg _) (norm_nonneg _))
    refine (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans (h.trans ?_)
    have a : ‖coeff k y.val‖ * wt k ≤ ‖y.val‖ := by
      rw [coeff_norm]
      exact lp.norm_apply_le_norm (by norm_num) _ _
    rw [← mul_div_assoc, le_div_iff₀ (wt_pos k), mul_right_comm]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg _)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.graph

/-- info: 'Navier.Shear.Nonlinear.Fourier.pairing_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.pairing_continuous
