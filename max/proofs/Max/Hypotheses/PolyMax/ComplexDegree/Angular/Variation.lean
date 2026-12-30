import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Signs

/-! # Angular weights when each signing chooses its own point -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Lift Moments.PathTest

variable {n : ℕ} {s t : Finset (Fin n)} {p : Fin n → Space} {e : Equiv.Perm (Fin n)}
  {y : Space} {v δ : Fin n → ℝ} {x : Signs n → Space}

private theorem enlarge {r a b d : ℝ} (hr : |r| = 1) (hd : 0 ≤ d) (err : |a-b| ≤ d) :
    (1 + r * a) / 2 ≤ (1+d) * ((1 + r * (b / (1+d))) / 2) := by
  have step : r * (a-b) ≤ d := by
    apply (le_abs_self _).trans
    rwa [abs_mul,hr,one_mul]
  have eq : (1+d) * ((1 + r * (b / (1+d))) / 2) = (1+d+r*b)/2 := by
    field_simp
  rw [eq]
  linarith

/-- At most one point per signing. Dropping an edge costs a factor of two.
The retained cosines can fluctuate with the signing, relative to a common profile. -/
theorem variation (cut : s ≠ univ) (sub : t ⊆ s)
    (nonneg : ∀ i ∈ t, 0 ≤ δ i)
    (err : ∀ u i, i ∈ t → |angle p e (x u) y i - v i| ≤ δ i) :
    (∑ u, (kernel p e s y (signed p u (x u))).re) ≤
      (∏ i ∈ t, (1 + δ i)) * 2^(n-t.card) := by
  have proper : t ≠ univ := fun h =>
    cut (eq_univ_of_forall fun j => sub (h.symm ▸ mem_univ j))
  rw [← sign_mass e proper (fun i => v i / (1+δ i)),mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [signed_value,Complex.ofReal_re,← prod_mul_distrib]
  refine (prod_le_prod_of_subset_of_le_one sub (fun i _ => (weight_bounds ..).1)
    (fun i _ _ => (weight_bounds ..).2)).trans ?_
  refine prod_le_prod (fun i _ => (weight_bounds ..).1) fun i hi => ?_
  exact enlarge (by simp [parity,polarity,apply_ite abs]) (nonneg i hi) (err u i hi)

/-- With a total error budget the cost depends only on the retained edges. -/
theorem variation_exp (cut : s ≠ univ) (sub : t ⊆ s)
    (nonneg : ∀ i ∈ t, 0 ≤ δ i)
    (err : ∀ u i, i ∈ t → |angle p e (x u) y i - v i| ≤ δ i) :
    (∑ u, (kernel p e s y (signed p u (x u))).re) ≤
      Real.exp (∑ i ∈ t, δ i) * 2^(n-t.card) := by
  apply (variation cut sub nonneg err).trans
  rw [Real.exp_sum]
  exact mul_le_mul_of_nonneg_right (prod_le_prod
    (fun i hi => add_nonneg zero_le_one (nonneg i hi))
    fun i _ => (add_comm _ _).le.trans (Real.add_one_le_exp _)) (by positivity)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
