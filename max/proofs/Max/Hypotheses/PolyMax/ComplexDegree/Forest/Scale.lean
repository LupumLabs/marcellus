import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Rule
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Graph

/-! # Scaling spatial numerators with repeated inverse distances -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Distance

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {m : Fin n → ℕ} {M C : ℝ}

def monomial (m : Fin n → ℕ) (P : Ambient → ℂ) (z : Point n) :=
  P (lift (z ∘ Sum.inl)) / ∏ i, radii z i ^ m i

private theorem combine {r : Fin n → ℂ} (nr : ∀ i, r i ≠ 0)
    {k : Fin n} {y : ℂ} (bound : ‖y‖ ≤ ‖r k‖^(∑ i, m i) * C)
    (le : ∀ i, ‖a i‖ * ‖r k‖^2 ≤ M * (‖a‖ * ‖r i‖^2)) :
    ‖y / ∏ i, r i ^ m i‖^2 * ∏ i, ‖a i‖^m i ≤
      C^2 * M^(∑ i, m i) * ‖a‖^(∑ i, m i) := by
  have pos : 0 < ∏ i, ‖r i‖^m i := prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (nr i)) _
  have compare : (∏ i, (‖a i‖ * ‖r k‖^2)^m i) ≤
      ∏ i, (M * (‖a‖ * ‖r i‖^2))^m i := by
    exact prod_le_prod (fun i _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) (le i) _
  have eq (i) : (‖r i‖^2)^m i = (‖r i‖^m i)^2 := by
    rw [← pow_mul,← pow_mul,mul_comm]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum] at compare
  rw [norm_div,norm_prod,div_pow,div_mul_eq_mul_div]
  simp only [norm_pow]
  rw [div_le_iff₀ (pow_pos pos _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound 2)
    (prod_nonneg fun i _ => by positivity)).trans ?_
  have es : (‖r k‖^2)^(∑ i, m i) = (‖r k‖^(∑ i, m i))^2 := by
    rw [← pow_mul,← pow_mul,mul_comm]
  rw [es,show (∏ i, (‖r i‖^2)^m i) = (∏ i, ‖r i‖^m i)^2 by
    rw [← prod_pow]; exact prod_congr rfl fun i _ => eq i] at compare
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left compare (sq_nonneg C) using 1 <;> ring

theorem monomial_bound (geo : Fractional.Geometry p M) (four : 4 ≤ n)
    {P : Ambient → ℂ} (an : AnalyticOnNhd ℂ P Set.univ)
    (scale : ∀ (c : ℂ) X, P (c^2 • X) = c^(∑ i, m i) * P X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a : Fin n → ℂ, (∀ i, a i ≠ 0) →
      ∀ z, system p a z = 0 → ‖monomial m P z‖^2 * ∏ i, ‖a i‖^m i ≤ L * ‖a‖^(∑ i, m i) := by
  have cont : Continuous P := continuous_iff_continuousAt.mpr fun x =>
    (an x (Set.mem_univ x)).continuousAt
  obtain ⟨C,bound⟩ := (isCompact_closedBall (0:Ambient) (M^100)).exists_bound_of_continuousOn
    cont.continuousOn
  refine ⟨C^2 * (M^200)^(∑ i, m i),by positivity,?_⟩
  intro b w u hu
  obtain ⟨k,le⟩ := graph_bound (x := u ∘ Sum.inl) geo.two geo.size geo.sites geo.margin four
  have sq : Distance.square (u ∘ Sum.inl) (p k) = radii u k ^ 2 := (squares hu k).symm
  rw [sq,norm_pow] at le
  have pos := norm_pos_iff.mpr (nonzero hu k)
  refine combine (k := k) (nonzero hu) ?_ ?_
  · have small := bound ((radii u k)⁻¹^2 • lift (u ∘ Sum.inl)) (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_pow,norm_inv,inv_pow,
        inv_mul_le_iff₀ (pow_pos pos _),mul_comm]
      exact le)
    rw [scale,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (pow_pos pos _)] at small
    exact small
  intro i
  have spread (j) : ‖b j‖ ≤ M * ‖b‖ :=
    (norm_le_pi_norm b j).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [geo.two]))
  exact Distance.weighted_compare (x := u ∘ Sum.inl) geo.two geo.size geo.sites i
    (geo.margin.marked i) (w i) (norm_le_pi_norm b i) spread (squares hu)
    (nonzero hu) (Distance.vector_force p (force hu)) k

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
