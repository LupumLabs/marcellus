import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Gram

/-! # Contact equations normalized by the anchor column -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x : V} {w : Fin n → ℂ} {R : ℂ}

/-- The active sites in `s` are null and their columns cancel the anchor at `j`. -/
structure Contact (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n))
    (x : V) (w : Fin n → ℂ) : Prop where
  null : ∀ i ∈ s, quad x (p i) = 0
  balance : arm p x j + ∑ i ∈ s, w i • arm p x i = 0

/-- Distance equations in the single unknown anchor square `R`.
In general position with two to four labels in `s`, the linear rows
determine the weights there by `General.row_eq`. -/
structure Candidate (p : Fin n → Space) (j : Fin n) (s : Finset (Fin n))
    (R : ℂ) (w : Fin n → ℂ) : Prop where
  eqs : ∀ i ∈ s, row p s w i = R - sep p j i
  last : row p s w j = (2 + ∑ i ∈ s, w i) * R

theorem balance_dot (h : arm p x j + ∑ i ∈ s, w i • arm p x i = 0)
    (k : Fin n) :
    quad x (p j) + (∑ i ∈ s, w i * quad x (p i)) +
      (1 + ∑ i ∈ s, w i) * quad x (p k) = (sep p j k : ℂ) + row p s w k := by
  have e : 2 * ((arm p x j + ∑ i ∈ s, w i • arm p x i) ⬝ᵥ arm p x k) = 0 := by
    rw [h, zero_dotProduct, mul_zero]
  rw [add_dotProduct, mul_add, arm_dot, sum_arm_dot] at e
  linear_combination e

namespace Contact

theorem row_at (h : Contact p j s x w) {k : Fin n} (hk : quad x (p k) = 0) :
    row p s w k = quad x (p j) - sep p j k := by
  have e := balance_dot h.balance k
  rw [Finset.sum_eq_zero (fun i hi => by rw [h.null i hi, mul_zero]), hk] at e
  linear_combination -e

theorem candidate (h : Contact p j s x w) : Candidate p j s (quad x (p j)) w := by
  refine ⟨fun i hi => h.row_at (h.null i hi), ?_⟩
  have e := balance_dot h.balance j
  rw [Finset.sum_eq_zero (fun i hi => by rw [h.null i hi, mul_zero]),
    sep_self, Complex.ofReal_zero] at e
  linear_combination -e

theorem unique (h : Contact p j s x w) (gp : General p)
    (lo : 2 ≤ s.card) (hs : s.card ≤ 4) {v : Fin n → ℂ}
    (h' : Contact p j s x v) : ∀ i ∈ s, w i = v i := by
  exact gp.row_eq lo hs fun i hi => (h.candidate.eqs i hi).trans (h'.candidate.eqs i hi).symm

end Contact

/-- A nontrivial normalized row solution has nonzero total. If the
total vanished, the real coefficients including the anchor would sum
to zero and have constant distance rows. -/
theorem Candidate.total (h : Candidate p j s R w) (gp : General p)
    (weak : j ∉ s) (hs : s.card ≤ 3) : 1 + ∑ i ∈ s, w i ≠ 0 := by
  intro e
  let f (i : Fin n) : ℂ := if i = j then 1 else w i
  have eq (k : Fin n) : row p (insert j s) f k = (sep p j k : ℂ) + row p s w k := by
    unfold row
    rw [Finset.sum_insert weak, show f j = 1 by simp [f], one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [show f i = w i from if_neg (by rintro rfl; contradiction)]
  have rows (k : Fin n) (hk : k ∈ insert j s) : row p (insert j s) f k = R := by
    rw [eq]
    rcases Finset.mem_insert.mp hk with rfl | mem
    · rw [sep_self, Complex.ofReal_zero, h.last]
      linear_combination R * e
    · rw [h.eqs k mem]; ring
  have tot : ∑ i ∈ insert j s, f i = 0 := by
    rw [Finset.sum_insert weak, show f j = 1 by simp [f]]
    convert e using 2
    exact Finset.sum_congr rfl fun i hi => if_neg (by rintro rfl; contradiction)
  have real := congrArg Complex.re tot
  rw [Complex.re_sum, Complex.zero_re] at real
  have endpt := gp.constant (by rw [Finset.card_insert_of_notMem weak]; omega) real
    (r := R.re) (fun k hk => by rw [← row_re, rows k hk]) j (Finset.mem_insert_self _ _)
  simp [f] at endpt

end
end Max.Hypotheses.PolyMax.ComplexDegree
