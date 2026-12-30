import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Contact

/-! # Barycentric reconstruction and uniqueness from the anchor square -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x y : V} {w v : Fin n → ℂ} {R : ℂ}

theorem balance_iff :
    arm p x j + ∑ i ∈ s, w i • arm p x i = 0 ↔
      (1 + ∑ i ∈ s, w i) • x = embed (p j) + ∑ i ∈ s, w i • embed (p i) := by
  simp only [arm, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, add_smul, one_smul]
  rw [← sub_eq_zero (a := x + _)]
  abel_nf

namespace Candidate

private theorem moment (h : Candidate p j s R w)
    (balance : arm p x j + ∑ i ∈ s, w i • arm p x i = 0)
    (nz : 1 + ∑ i ∈ s, w i ≠ 0) :
    quad x (p j) + (∑ i ∈ s, w i * quad x (p i)) = R := by
  let τ := 1 + ∑ i ∈ s, w i
  let M := quad x (p j) + ∑ i ∈ s, w i * quad x (p i)
  have rows (i : Fin n) (hi : i ∈ s) : M + τ * quad x (p i) = R := by
    rw [show M + τ * _ = _ from balance_dot balance i, h.eqs i hi]
    ring
  have anchor := balance_dot balance j
  rw [sep_self, Complex.ofReal_zero, h.last] at anchor
  have a : M + τ * quad x (p j) = (2 + ∑ i ∈ s, w i) * R := by
    rw [zero_add] at anchor
    exact anchor
  have b : (∑ i ∈ s, w i) * M + τ * (∑ i ∈ s, w i * quad x (p i)) =
      (∑ i ∈ s, w i) * R := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    linear_combination w i * rows i hi
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 from two_ne_zero) nz)
  dsimp [τ, M] at a b
  linear_combination a + b

theorem reconstruct (h : Candidate p j s R w) (gp : General p)
    (weak : j ∉ s) (hs : s.card ≤ 3) :
    ∃ x, Contact p j s x w ∧ quad x (p j) = R := by
  have nz := h.total gp weak hs
  let x := (1 + ∑ i ∈ s, w i)⁻¹ • (embed (p j) + ∑ i ∈ s, w i • embed (p i))
  have bal : arm p x j + ∑ i ∈ s, w i • arm p x i = 0 :=
    balance_iff.mpr (smul_inv_smul₀ nz _)
  have m := h.moment bal nz
  refine ⟨x, ⟨?_, bal⟩, ?_⟩
  · intro i hi
    have e := balance_dot bal i
    rw [m, h.eqs i hi] at e
    apply (mul_eq_zero.mp (show (1 + ∑ k ∈ s, w k) * quad x (p i) = 0 by
      linear_combination e)).resolve_left nz
  · have e := balance_dot bal j
    rw [m, sep_self, Complex.ofReal_zero, h.last] at e
    apply mul_left_cancel₀ nz
    linear_combination e

end Candidate

theorem Contact.point_unique (h : Contact p j s x w) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    (h' : Contact p j s y v) (eq : quad x (p j) = quad y (p j)) : x = y := by
  have ww : ∀ i ∈ s, w i = v i := gp.row_eq lo (by omega) fun i hi => by
    rw [h.candidate.eqs i hi, h'.candidate.eqs i hi, eq]
  have b := balance_iff.mp h.balance
  have b' := balance_iff.mp h'.balance
  have m : ∑ i ∈ s, w i • embed (p i) = ∑ i ∈ s, v i • embed (p i) :=
    Finset.sum_congr rfl fun i hi => by rw [ww i hi]
  have u : ∑ i ∈ s, w i = ∑ i ∈ s, v i := Finset.sum_congr rfl ww
  apply smul_right_injective _ (h.candidate.total gp weak hs)
  dsimp only
  rw [b, u, m, b']

end
end Max.Hypotheses.PolyMax.ComplexDegree
