import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCauchy

/-! # Reconstructing signed component contractions with linear loss

A single bound on the degree k+1 scalar moment over all unit null
directions controls the degree k component moment at cost 4(k+1).
The estimate is simultaneous in the input frame and output direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePolar

open Complex Angular Polynomial HeightAdaptiveConic HeightAdaptiveCofactors Finset
open HeightAdaptiveExtract
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {u : ι → Space} {a : ι → ℝ} {k : ℕ} {M : ℝ}

def disc (F : Frame) (u : ι → Space) (a : ι → ℝ) (k : ℕ) :=
  ∑ i, C (a i:ℂ) * quadratic F (u i)^(k+1)

theorem circle (F : Frame) (bound : ∀ z : NullDirection, ‖z.u‖ = 1 →
    ‖moment u a (k+1) z‖ ≤ M) (ζ : ℂ) :
    ‖(disc F u a k).eval ζ‖ ≤ (1+‖ζ‖^2)^(k+1)*M := by
  let z := direction F ζ
  let d := 1+‖ζ‖^2
  have eq : (disc F u a k).eval ζ = (-(d:ℂ))^(k+1) * moment u a (k+1) z := by
    rw [disc,eval_finsetSum,moment,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,eval_pow,evaluate,mul_left_comm,← mul_pow,neg_mul_neg]
  rw [eq,norm_mul,norm_pow,norm_neg,norm_real,Real.norm_of_nonneg (by unfold d; positivity)]
  exact mul_le_mul_of_nonneg_left (bound z (unit F ζ)) (by positivity)

theorem sum (F : Frame) (unit : ∀ i, ‖u i‖ = 1) (a : ι → ℝ) (b : Space) (k : ℕ) :
    2*((k:ℂ)+1)*(∑ i, (a i:ℂ)*component F (u i) b k) = combine F b k (disc F u a k) := by
  simp only [disc,combine,finsetSum_coeff,coeff_C_mul,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := recover F (u i) b (unit i) k
  unfold combine at h
  linear_combination (a i:ℂ)*h

theorem estimate (F : Frame) (unit : ∀ i, ‖u i‖ = 1) (mp : 0 ≤ M)
    (bound : ∀ z : NullDirection, ‖z.u‖ = 1 → ‖moment u a (k+1) z‖ ≤ M)
    {b : Space} (one : ‖b‖ = 1) :
    ‖∑ i, (a i:ℂ)*component F (u i) b k‖ ≤ 4*((k:ℝ)+1)*M := by
  have h := HeightAdaptiveCauchy.estimate mp (circle F bound) F one
  rw [← sum F unit a b k,norm_mul,norm_mul,norm_ofNat,
    show ‖(k:ℂ)+1‖ = (k:ℝ)+1 by
      rw [← ofReal_natCast,← ofReal_one,← ofReal_add,norm_real,
        Real.norm_of_nonneg (by positivity)]] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*((k:ℝ)+1))).mp h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePolar
