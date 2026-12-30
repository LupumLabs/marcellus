import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Chart
import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Differential

/-! # Separating the surviving force columns at parameter zero -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Chart

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {c : Chart n}

theorem mass_zero (p : Fin n → Space) (j : Fin n) (c : Chart n) (k : Fin n) :
    (c.frame p j 0 0).mass k = if k ∈ insert j c.support then 1 else 0 := by
  cases c <;> simp [frame, mass]

private theorem sum_mass (hj : j ∉ c.support) (p : Fin n → Space)
  {E : Type} [AddCommMonoid E] (f : Fin n → ℂ → E) (zero : ∀ i, f i 0 = 0) :
    (∑ i, f i ((c.frame p j 0 0).mass i)) = f j 1 + ∑ i ∈ c.support, f i 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (insert j c.support)) (by
    intro i _ hi; rw [mass_zero,if_neg hi,zero])]
  rw [Finset.sum_congr rfl (g := fun i => f i 1)
    (fun i hi => by rw [mass_zero,if_pos hi]), Finset.sum_insert hj]

theorem force_zero (hj : j ∉ c.support) (p : Fin n → Space) (x : V) (u : Fin n → ℂ) :
    (c.frame p j 0 0).force x u =
      (u j ^ 3) • (c.frame p j 0 0).delta x j +
      ∑ i ∈ c.support, (u i ^ 3) • (c.frame p j 0 0).delta x i := by
  unfold Frame.force
  rw [sum_mass hj p (fun i a => (a * u i ^ 3) • (c.frame p j 0 0).delta x i) (by simp)]
  simp only [one_mul]

theorem tangent_zero (hj : j ∉ c.support) {x v : V} {u e : Fin n → ℂ}
    (h : (c.frame p j 0 0).Tangent x u v e) :
    (u j ^ 3 * (c.frame p j 0 0).rate j +
      ∑ i ∈ c.support, u i ^ 3 * (c.frame p j 0 0).rate i) • v +
      ((3 * u j ^ 2 * e j) • (c.frame p j 0 0).delta x j +
        ∑ i ∈ c.support, (3 * u i ^ 2 * e i) • (c.frame p j 0 0).delta x i) = 0 := by
  have hz := h.force
  rw [sum_mass hj p (fun i a => a * u i ^ 3 * (c.frame p j 0 0).rate i) (by simp),
    sum_mass hj p (fun i a => (a * (3 * u i ^ 2 * e i)) • (c.frame p j 0 0).delta x i)
      (by simp)] at hz
  simpa only [one_mul] using hz

end Chart

end
end Max.Hypotheses.PolyMax.ComplexDegree
