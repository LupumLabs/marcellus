import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Coordinate

/-! # Distributing pole allowances over the charge coordinates -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

variable {n : ℕ} {a : Fin n → ℂ} {m d e : Fin n → ℕ}
  {f : (Fin n → ℂ) → ℂ} {C : ℝ}

/-- Remove two powers at each label after clearing the parity of the trace. -/
def twist (d : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ) :=
  f a * ∏ i, a i ^ d i / a i ^ 2

theorem twist_zero (na : ∀ i, a i ≠ 0) (zero : twist d f a = 0) : f a = 0 := by
  refine (mul_eq_zero.mp zero).resolve_right (prod_ne_zero_iff.mpr fun i _ => ?_)
  exact div_ne_zero (pow_ne_zero _ (na i)) (pow_ne_zero _ (na i))

theorem twist_analytic {i : Fin n} {t : ℂ} (nz : ∀ j, slice a i t j ≠ 0)
    (an : AnalyticAt ℂ (fun z => f (slice a i z)) t) :
    AnalyticAt ℂ (fun z => twist d f (slice a i z)) t := by
  refine an.mul (analyticAt_fun_prod _ fun j _ => ?_)
  exact ((slice_regular a i j t).pow _).div ((slice_regular a i j t).pow _)
    (pow_ne_zero _ (nz j))

theorem twist_even (i : Fin n)
    (odd : f (Path.flip (switch i) a) = (-1)^d i * f a) :
    twist d f (Path.flip (switch i) a) = twist d f a := by
  have same : (∏ j ∈ univ.erase i,
      Path.flip (switch i) a j ^ d j / Path.flip (switch i) a j ^ 2) =
      ∏ j ∈ univ.erase i, a j ^ d j / a j ^ 2 := by
    exact prod_congr rfl fun j hj => by simp [Path.flip,switch,(mem_erase.mp hj).1]
  rw [twist,twist,odd,← mul_prod_erase _ _ (mem_univ i),same,
    ← mul_prod_erase _ (fun j => a j ^ d j / a j ^ 2) (mem_univ i)]
  simp only [Path.flip,switch,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
    ↓reduceIte,neg_sq,mul_pow]
  have sq : ((-1:ℂ)^d i)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  linear_combination f a * a i ^ d i / a i ^ 2 *
    (∏ j ∈ univ.erase i, a j ^ d j / a j ^ 2) * sq

private theorem factor {r : ℝ} (pos : 0 < r) {u v w : ℕ} (eq : 2*v = u+w+1) :
    (r^v / r^2)^2 * r^3 = r^u * r^w := by
  rw [div_pow,← pow_mul,div_mul_eq_mul_div,div_eq_iff (by positivity),← pow_add,
    ← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem twist_bound (na : ∀ i, a i ≠ 0)
    (bal : ∀ i, 2*d i = m i + e i + 1)
    (growth : ‖f a‖^2 * ∏ i, ‖a i‖^m i ≤ C * ‖a‖^(∑ i, m i)) :
    ‖twist d f a‖^2 * (∏ i, ‖a i‖)^3 ≤ C * ‖a‖^((∑ i, m i) + ∑ i, e i) := by
  have eq : (∏ i, (‖a i‖^d i / ‖a i‖^2)^2 * ‖a i‖^3) =
      ∏ i, ‖a i‖^m i * ‖a i‖^e i :=
    prod_congr rfl fun i _ => factor (norm_pos_iff.mpr (na i)) (bal i)
  have extra : (∏ i, ‖a i‖^e i) ≤ ‖a‖^(∑ i, e i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) _)
  simp only [twist,norm_mul,norm_prod,norm_div,norm_pow]
  rw [mul_pow,mul_assoc,← prod_pow,← prod_pow,← prod_mul_distrib,eq,
    prod_mul_distrib,← mul_assoc,pow_add,← mul_assoc]
  exact mul_le_mul growth extra (prod_nonneg fun i _ => by positivity)
    ((mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => by positivity)).trans growth)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
