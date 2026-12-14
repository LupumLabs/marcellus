import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation in the squared rate

Mix the rate-scaled offsets from 6I/5. A feasible share of the second
trial depends only on the rates, independently of the storage dimension.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Recovery
noncomputable section

variable {l q L : ℝ}

structure Weights (l q L : ℝ) where
  share : ℝ
  left : ℝ
  right : ℝ
  positive : 0 < share
  below : share < 1
  rate : 0 < L
  left_eq : L*left = (1-share)*l
  right_eq : L*right = share*q
  budget : (1-share)*l^2 + share*q^2 ≤ L^2

namespace Weights

/-- Any strict increase leaves room for a positive share of a trial
at an arbitrary second rate. -/
def of_lt (hl : 0 < l) (hL : l < L) (q : ℝ) : Weights l q L := by
  have hL' := hl.trans hL
  let e := (L^2-l^2)/(L^2+q^2)
  have he : 0 < e := div_pos (by nlinarith only [hL,hl]) (by positivity)
  refine ⟨e,(1-e)*l/L,e*q/L,he,?_,hL',mul_div_cancel₀ _ hL'.ne',
    mul_div_cancel₀ _ hL'.ne',?_⟩
  · unfold e
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_pos hl,sq_nonneg q]
  have h₀ : e*(L^2+q^2) = L^2-l^2 := div_mul_cancel₀ _ (by positivity)
  linarith only [h₀,mul_nonneg he.le (sq_nonneg l),mul_nonneg he.le (sq_nonneg L)]

variable (w : Weights l q L)

def mix {ι : Type*} [DecidableEq ι] (U V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  w.left • U + w.right • V + (6/5*(1-w.left-w.right)) • (1 : Matrix ι ι ℝ)

theorem penalty (x y : ℝ) :
    (w.left*x+w.right*y)^2 ≤ (1-w.share)*x^2 + w.share*y^2 := by
  have he := w.positive
  have hf := sub_pos.mpr w.below
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos w.rate)).mp
  rw [← mul_pow,mul_add,← mul_assoc,← mul_assoc L w.right,w.left_eq,w.right_eq]
  have h₁ := mul_le_mul_of_nonneg_right w.budget
    (show 0 ≤ (1-w.share)*x^2 + w.share*y^2 by positivity)
  have h₂ := mul_nonneg he.le (mul_nonneg hf.le (sq_nonneg (l*y-q*x)))
  linarith only [h₁,h₂]

end Weights
end
end Mhd.Kyp.Hall.Model.Cycle.Recovery
