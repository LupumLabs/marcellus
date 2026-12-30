import Max.Hypotheses.PolyMax.ComplexDegree.Limit

/-! # The limiting equations at a weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Site

variable {n : ℕ} {p : Fin n → Space} {i j : Fin n} {x : V} {u : Fin n → ℂ}

abbrev model (p : Fin n → Space) (j i : Fin n) := (Chart.site i).frame p j 0 0

def vector (p : Fin n → Space) (i k : Fin n) := embed (p i) - embed (p k)

theorem square_ne (hp : Function.Injective p) {k : Fin n} (ne : k ≠ i) :
    square (vector p i k) ≠ 0 := by
  rw [vector, ← embed_sub, square_embed]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hp.ne ne.symm))))

@[simp] theorem delta_self (p : Fin n → Space) (i j : Fin n) (x : V) :
    (model p j i).delta x i = x := by
  simp [model, Frame.delta, Chart.frame]

theorem delta_other (p : Fin n → Space) (j : Fin n) (x : V) {k : Fin n} (ne : k ≠ i) :
    (model p j i).delta x k = vector p i k := by
  simp [model, Frame.delta, Chart.frame, vector, ne]

@[simp] theorem rate_self (p : Fin n → Space) (i j : Fin n) :
    (model p j i).rate i = 1 := by simp [model, Chart.frame]

theorem rate_other (p : Fin n → Space) (j : Fin n) {k : Fin n} (ne : k ≠ i) :
    (model p j i).rate k = 0 := by simp [model, Chart.frame, ne]

structure Solution (p : Fin n → Space) (j i : Fin n) (x : V) (u : Fin n → ℂ) : Prop where
  balance : (u j ^ 3) • vector p i j + (u i ^ 3) • x = 0
  self : u i ^ 2 * square x = 1
  outside : ∀ k, k ≠ i → u k ^ 2 * square (vector p i k) = 1

theorem root_iff (ne : j ≠ i) {z : Lift.Point n} :
    (model p j i).system z = 0 ↔ Solution p j i (pos z) (invDist z) := by
  have no : j ∉ (Chart.site i).support := by simpa [Chart.support]
  rw [Frame.root_iff, Chart.force_zero no]
  simp only [Chart.support, Finset.sum_singleton, delta_self, delta_other p j _ ne]
  constructor
  · rintro ⟨bal, rad⟩
    refine ⟨bal, ?_, fun k hk => ?_⟩
    · simpa only [delta_self] using! rad i
    simpa only [delta_other p j _ hk] using! rad k
  intro h
  refine ⟨h.balance, fun k => ?_⟩
  by_cases e : k = i
  · subst k; rw [delta_self]; exact h.self
  rw [delta_other p j _ e]
  exact h.outside k e

theorem Solution.nz (h : Solution p j i x u) (k) : u k ≠ 0 := by
  intro e
  by_cases k_i : k = i
  · subst k; simpa [e] using h.self
  simpa [e] using h.outside k k_i

theorem Solution.nonzero (h : Solution p j i x u) : square x ≠ 0 := by
  intro e
  simpa [e] using h.self

theorem Solution.vertical_zero (h : Solution p j i x u) {v : V} {e : Fin n → ℂ}
    (t : (model p j i).Tangent x u v e) (k : Fin n) (hk : k ≠ i) : e k = 0 := by
  have aux := t.aux k
  rw [rate_other _ _ hk, delta_other _ _ _ hk, mul_zero, zero_mul, add_zero] at aux
  exact (mul_eq_zero.mp aux).resolve_right (right_ne_zero_of_mul
    ((h.outside k hk).trans_ne one_ne_zero))

end Site

end
end Max.Hypotheses.PolyMax.ComplexDegree
