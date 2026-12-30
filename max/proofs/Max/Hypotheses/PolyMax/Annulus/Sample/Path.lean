import Max.Hypotheses.PolyMax.Annulus.Sample.Edge
import Max.Hypotheses.PolyMax.Annulus.Fractional.Path

/-! # Path estimates relative to a common logarithmic scale -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Fractional Path Finset

variable {n : ℕ} {r : Fin n → ℂ} {a T : ℝ}

/-- Sum of the log peaks relative to the sample mean. -/
def excess (r : Fin n → ℂ) (g : ℝ) :=
  ∑ i, (peak (r (src i)) (r (dst i)) - g)

def shift (r : Fin n → ℂ) (g : ℝ) :=
  ∑ i, (level (r (dst i)) - g)

/-- In each edge factor replace the terminal squared modulus by exp g. -/
def adjusted (a : ℝ) (r : Fin n → ℂ) (g : ℝ) :=
  test a r * Real.exp (a * shift r g)

theorem flip_level (s : Fin n → Bool) (r : Fin n → ℂ) (i : Fin n) :
    level (flip s r i) = level (r i) := by
  cases h : s i <;> simp [level,Path.flip,h]

theorem sum_adjusted (hn : 0 < n) (nz : ∀ i, r i ≠ 0) (ha : 0 < a) (hT : 0 < T) (g : ℝ) :
    ∑ s, adjusted a (flip s r) g ≤
      2 * Real.exp (a * excess r g + (n * fee a T + T * change (fun i => r i ^ 2))) := by
  simp only [adjusted,shift,flip_level,product]
  rw [← sum_mul,sum_edges r (fun z => factor z ^ a),min_eq_right hn,pow_one,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => add_nonneg (Real.rpow_nonneg (factor_nonneg _) _)
      (Real.rpow_nonneg (factor_nonneg _) _))
      (fun i _ => pair _ (nz (dst i)) ha hT)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp]
  unfold excess change
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n 1) : ((n-1:ℕ):ℝ) ≤ n) (fee_nonneg a T)]

theorem physical (ha : 0 < a) {d : Fin n → ℝ} (pos : ∀ i, 0 < d i)
    (eq : r = fun i => (d i : ℂ)) (g : ℝ) :
    Real.exp (a * (excess r g - 2 * change (fun i => r i ^ 2))) ≤ adjusted a r g := by
  subst r
  rw [adjusted,product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prod_le_prod (fun i _ => (Real.exp_pos _).le)
    (fun i _ => real_edge (pos (src i)) (pos (dst i)) ha)) (Real.exp_pos _).le)
  rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp]
  unfold excess shift change
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Annulus.Sample
