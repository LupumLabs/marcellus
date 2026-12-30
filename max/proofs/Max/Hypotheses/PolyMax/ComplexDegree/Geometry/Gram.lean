import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Solve

/-! # The Gram form on simultaneous null displacements -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)} {x : V}

def arm (p : Fin n → Space) (x : V) (i : Fin n) := x - embed (p i)

theorem arm_dot (p : Fin n → Space) (x : V) (i k : Fin n) :
    2 * (arm p x i ⬝ᵥ arm p x k) = quad x (p i) + quad x (p k) - sep p i k := by
  have h : square (arm p x k - arm p x i) = (sep p i k : ℂ) := by
    rw [show arm p x k - arm p x i = embed (p i - p k) by
      rw [embed_sub, arm, arm]; abel, square_embed, sep, Complex.ofReal_pow]
  rw [quad_eq, quad_eq, ← h]
  change 2 * _ = square (arm p x i) + square (arm p x k) - _
  simp only [square, sub_dotProduct, dotProduct_sub, dotProduct_comm (arm p x k) (arm p x i)]
  ring

theorem sum_arm_dot (p : Fin n → Space) (s : Finset (Fin n)) (x : V)
    (f : Fin n → ℂ) (k : Fin n) :
    2 * ((∑ i ∈ s, f i • arm p x i) ⬝ᵥ arm p x k) =
      (∑ i ∈ s, f i * quad x (p i)) + (∑ i ∈ s, f i) * quad x (p k) - row p s f k := by
  rw [sum_dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    row, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_dotProduct, smul_eq_mul]
  linear_combination f i * arm_dot p x i k

/-- Orthogonality to every displacement in a simultaneous null family
already implies independence on that family. -/
theorem General.gram (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    (null : ∀ i ∈ s, quad x (p i) = 0) {f : Fin n → ℂ}
    (zero : ∀ k ∈ s, (∑ i ∈ s, f i • arm p x i) ⬝ᵥ arm p x k = 0) :
    ∀ i ∈ s, f i = 0 := by
  have h : ∑ i ∈ s, f i * quad x (p i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [null i hi, mul_zero]
  apply gp.row_kernel lo hs
  intro k hk
  have e := sum_arm_dot p s x f k
  rw [zero k hk, h, null k hk] at e
  simpa using e.symm

theorem General.null_free (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    (null : ∀ i ∈ s, quad x (p i) = 0) {f : Fin n → ℂ}
    (zero : ∑ i ∈ s, f i • arm p x i = 0) : ∀ i ∈ s, f i = 0 := by
  exact gp.gram lo hs null fun i _ => by rw [zero, zero_dotProduct]

theorem General.null_card (gp : General p) (null : ∀ i ∈ s, quad x (p i) = 0) :
    s.card ≤ 3 := by
  by_contra! many
  obtain ⟨t, sub, card⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card from many)
  have ind : LinearIndependent ℂ (fun i : t => arm p x i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let f (k : Fin n) : ℂ := if h : k ∈ t then g ⟨k,h⟩ else 0
    have zero : ∑ k ∈ t, f k • arm p x k = 0 := by
      rw [← t.sum_coe_sort]
      simpa [f] using hg
    simpa [f] using gp.null_free (s := t) (by omega) card.le
      (fun k hk => null k (sub hk)) zero i i.property
  have h := ind.fintype_card_le_finrank
  simp [V, card] at h

end
end Max.Hypotheses.PolyMax.ComplexDegree
