import Max.Hypotheses.PolyMax.Annulus.Fractional.Edge
import Max.Hypotheses.PolyMax.Annulus.Subset

/-! # Fractional path weights and their two variation costs -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Path

variable {m n : ℕ} {r : Fin m → ℂ} {a T : ℝ}

/-- Total relative change, charging at most two per edge. -/
def change (w : Fin m → ℂ) : ℝ :=
  ∑ i, gap (w (src i)) (w (dst i))

def test (a : ℝ) (r : Fin m → ℂ) : ℝ :=
  (‖weight r‖^2 / 4^(m-1))^a

theorem product (a : ℝ) (r : Fin m → ℂ) :
    test a r = ∏ i, factor (r (src i) / r (dst i)) ^ a := by
  rw [Real.finsetProd_rpow _ _ (fun _ _ => factor_nonneg _)]
  simp only [test,weight,norm_prod,← Finset.prod_pow,factor,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin]

theorem lower {d : Fin m → ℝ} (pos : ∀ i, 0 < d i) (ha : 0 < a) :
    Real.exp (a * (-variation (fun i => (d i : ℂ))/2)) ≤ test a (fun i => (d i : ℂ)) := by
  rw [test,mul_comm a,Real.exp_mul]
  refine Real.rpow_le_rpow (Real.exp_pos _).le ?_ ha.le
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact Path.lower pos le_rfl

/-- Large ratios are discounted by the power. Small gaps save the second sign. -/
theorem sum_test (hm : 0 < m) (nz : ∀ i, r i ≠ 0) (ha : 0 < a) (hT : 0 < T) :
    ∑ s, test a (flip s r) ≤
      2 * Real.exp (a * variation r + (m * Real.exp (-a * Real.log T) +
        T * change (fun i => r i ^ 2))) := by
  simp_rw [product]
  rw [sum_edges r (fun z => factor z ^ a),min_eq_right hm,pow_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (prod_le_prod (fun _ _ => add_nonneg (Real.rpow_nonneg (factor_nonneg _) _)
    (Real.rpow_nonneg (factor_nonneg _) _))
    (fun i _ => edge (nz (src i)) (nz (dst i)) ha hT)).trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le m 1)) (Real.exp_pos _).le) le_rfl)

theorem restricted {u : Fin m → Fin n} (hu : Function.Injective u) (hm : 0 < m)
    {r : Fin n → ℂ} (nz : ∀ i, r i ≠ 0) (ha : 0 < a) (hT : 0 < T) :
    ∑ s, test a (flip s r ∘ u) ≤
      2^(n-m) * (2 * Real.exp (a * variation (r ∘ u) + (m * Real.exp (-a * Real.log T) +
        T * change (fun i => r (u i) ^ 2)))) := by
  exact (restrict_sum hu (fun s => test a (flip s (r ∘ u)))).le.trans
    (mul_le_mul_of_nonneg_left (sum_test hm (fun i => nz (u i)) ha hT) (by positivity))

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
