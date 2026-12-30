import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Frozen row weights and their order of vanishing -/

namespace Max.Hypotheses.PolyMax.Projective

open Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {d w : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

/-- Coefficients realizing the weights w at the chosen tuple y. -/
def thaw (d w : Fin n → ℝ) (r : Fin b → ℝ) (y : Fin b → ℂ) (j : Fin n) : ℝ :=
  w j / ∏ i, factor (d j) (r i) (y i)

theorem weights_thaw (w : Fin n → ℝ) (r : Fin b → ℝ) (hn : NoPole d y) :
    weights d (thaw d w r y) r y = w := by
  funext j
  unfold weights thaw
  apply div_mul_cancel₀
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [factor_eq]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn i j)) _).ne'

/-- The coefficient of order m in the expansion of row at u, using
the increment −h. -/
def moment (d w : Fin n → ℝ) (u : ℂ) (m : ℕ) :=
  ∑ j, (w j : ℂ) / form (d j) u * ((d j : ℂ) / form (d j) u)^m

def Order (d w : Fin n → ℝ) (u : ℂ) (l : ℕ) : Prop :=
  (∀ m < l, moment d w u m = 0) ∧ moment d w u l ≠ 0

@[simp] theorem moment_zero (d w : Fin n → ℝ) (u : ℂ) :
    moment d w u 0 = row d w u := by simp [moment,row]

@[simp] theorem conj_moment (d w : Fin n → ℝ) (u : ℂ) (m : ℕ) :
    conj (moment d w u m) = moment d w (conj u) m := by simp [moment]

theorem Order.unique {u : ℂ} {l k : ℕ} (hl : Order d w u l) (hk : Order d w u k) :
    l = k := le_antisymm (le_of_not_gt fun h => hk.2 (hl.1 k h))
      (le_of_not_gt fun h => hl.2 (hk.1 l h))

end
end Max.Hypotheses.PolyMax.Projective
