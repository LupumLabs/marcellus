import Max.Hypotheses.PolyMax.ComplexDegree.Cut.Basic
import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Seed

/-! # The lift derivative at every nonzero contact solution -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Cut

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x v : V} {u e : Fin n → ℂ}

private theorem Solution.total (h : Solution p j s x u) (gp : General p)
    (weak : j ∉ s) (hs : s.card ≤ 3) :
    u j ^ 3 + ∑ i ∈ s, u i ^ 3 ≠ 0 := by
  have nz := mul_ne_zero (pow_ne_zero 3 (h.nz j)) (h.contact.candidate.total gp weak hs)
  simpa only [mul_add, mul_one, Finset.mul_sum, ratio_mul (h.nz j)] using nz

private theorem Solution.orthogonal (h : Solution p j s x u)
    (tan : (model p j s).Tangent x u v e) (k) (hk : k ∈ s) :
    v ⬝ᵥ arm p x k = 0 := by
  have a := tan.aux k
  rw [rate, mul_one, delta, arm_sq, h.contact.null k hk, mul_zero, zero_add,
    dotProduct_comm] at a
  exact (mul_eq_zero.mp a).resolve_left (h.nz k)

/-- Eliminate the anchor displacement and differentiate in the remaining columns. -/
private theorem Solution.tangent (h : Solution p j s x u)
    (weak : j ∉ s) (tan : (model p j s).Tangent x u v e) :
    (u j ^ 3 + ∑ i ∈ s, u i ^ 3) • v +
      ∑ i ∈ s, (3 * u i ^ 2 * e i - 3 * u j ^ 2 * e j * ratio j u i) • arm p x i = 0 := by
  have no : j ∉ (Chart.cut s).support := weak
  have eq := Chart.tangent_zero no tan
  have elim := eq_neg_of_add_eq_zero_left h.contact.balance
  simp only [rate, Chart.support, mul_one, delta, elim, smul_neg, Finset.smul_sum,
    ← mul_smul] at eq
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib] at eq
  simpa only [sub_smul] using eq

theorem Solution.rigid (h : Solution p j s x u) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    (tan : (model p j s).Tangent x u v e) : v = 0 ∧ e = 0 := by
  let c (i : Fin n) := 3 * u i ^ 2 * e i - 3 * u j ^ 2 * e j * ratio j u i
  have eq := h.tangent weak tan
  have zero : ∀ i ∈ s, c i = 0 := by
    apply gp.gram lo (by omega) h.contact.null
    intro k hk
    rw [eq_neg_of_add_eq_zero_right eq, neg_dotProduct, smul_dotProduct,
      h.orthogonal tan k hk, smul_zero, neg_zero]
  have z : ∑ i ∈ s, c i • arm p x i = 0 := Finset.sum_eq_zero fun i hi => by
    rw [zero i hi, zero_smul]
  rw [z, add_zero] at eq
  have hv := (smul_eq_zero.mp eq).resolve_left (h.total gp weak hs)
  have outside (i) (hi : i ∉ s) : e i = 0 := by
    have a := tan.aux i
    rw [hv, dotProduct_zero, mul_zero, add_zero, delta, arm_sq] at a
    exact (mul_eq_zero.mp a).resolve_right (right_ne_zero_of_mul
      ((h.outside i hi).trans_ne one_ne_zero))
  refine ⟨hv, funext fun i => ?_⟩
  by_cases hi : i ∈ s
  · have a := zero i hi
    unfold c at a
    rw [outside j weak, mul_zero, zero_mul, sub_zero] at a
    exact (mul_eq_zero.mp a).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (h.nz i)))
  exact outside i hi

theorem valid (gp : General p) (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    {z : Lift.Point n} (h : Solution p j s (pos z) (invDist z)) :
    Seed.Valid p j ⟨.cut s,z⟩ := by
  exact ⟨weak, h.nz, Frame.simple ((root_iff weak).mpr h).1 h.nz
    (fun _ _ => h.rigid gp weak lo hs)⟩

end Cut

end
end Max.Hypotheses.PolyMax.ComplexDegree
