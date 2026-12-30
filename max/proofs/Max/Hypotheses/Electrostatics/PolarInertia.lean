import Max.Hypotheses.Electrostatics.PolarQuadrature

/-! # Counting Gaussian nodes beyond a support bound

A nonpositive block containing a negative entry costs its entire size,
including zeros. Vanishing on its complement gives the separating square.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

/-- A diagonal form tested on polynomial squares through degree `l`. -/
def OnSquares (s : Finset ℝ) (d : ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ l → 0 ≤ ∑ a ∈ s, d a * f.eval a ^ 2

theorem OnSquares.block {s t : Finset ℝ} {d : ℝ → ℝ} {l : ℕ}
    (test : OnSquares s d l) (sub : t ⊆ s)
    (sign : ∀ a ∈ t, d a ≤ 0) (strict : ∃ a ∈ t, d a < 0) :
    t.card + l < s.card := by
  by_contra! large
  let f := Lagrange.nodal (s \ t) id
  have deg : f.natDegree ≤ l := by
    rw [Lagrange.natDegree_nodal, card_sdiff_of_subset sub]
    omega
  apply (test f deg).not_gt
  apply sum_neg'
  · intro a ha
    by_cases h : a ∈ t
    · exact mul_nonpos_of_nonpos_of_nonneg (sign a h) (sq_nonneg _)
    · have e : f.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) (mem_sdiff.mpr ⟨ha, h⟩)
      simp [e]
  · obtain ⟨a, ha, neg⟩ := strict
    have ne : f.eval a ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi eq =>
      (mem_sdiff.mp hi).2 ((show a = i from eq) ▸ ha)
    exact ⟨a, sub ha, mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero ne)⟩

/-- Beyond `b` the two diagonals have opposite signs. Charge zero entries to
a block containing a strict sign, or use the root bound if neither exists. -/
theorem count_above {s : Finset ℝ} {b : ℝ} {d : ℝ → ℝ} {i j m : ℕ}
    (first : OnSquares s d i) (second : OnSquares s (fun a => (b-a)*d a) j)
    (budget : 2*s.card ≤ i+j+2+m) (hi : i < s.card) (hj : j < s.card)
    (zeros : (s.filter fun a => d a = 0).card ≤ m) :
    (s.filter fun a => b < a).card ≤ m := by
  let t := s.filter fun a => b < a
  have sub : t ⊆ s := filter_subset _ _
  have right (a) (ha : a ∈ t) : b-a < 0 := sub_neg.mpr (mem_filter.mp ha).2
  change t.card ≤ m
  by_cases neg : ∃ a ∈ t, d a < 0
  · by_cases pos : ∃ a ∈ t, 0 < d a
    · obtain ⟨x, hx, nx⟩ := neg
      obtain ⟨y, hy, py⟩ := pos
      have h₁ := first.block (t := t.filter fun a => d a ≤ 0) ((filter_subset _ _).trans sub)
        (fun a ha => (mem_filter.mp ha).2) ⟨x, mem_filter.mpr ⟨hx, nx.le⟩, nx⟩
      have h₂ := second.block (t := t.filter fun a => ¬ d a ≤ 0) ((filter_subset _ _).trans sub)
        (fun a ha => mul_nonpos_of_nonpos_of_nonneg (right a (mem_filter.mp ha).1).le
          (lt_of_not_ge (mem_filter.mp ha).2).le)
        ⟨y, mem_filter.mpr ⟨hy, py.not_ge⟩, mul_neg_of_neg_of_pos (right y hy) py⟩
      have := t.card_filter_add_card_filter_not (fun a => d a ≤ 0)
      omega
    · push Not at pos
      have := first.block sub pos neg
      omega
  · push Not at neg
    by_cases pos : ∃ a ∈ t, 0 < d a
    · obtain ⟨y, hy, py⟩ := pos
      have := second.block sub
        (fun a ha => mul_nonpos_of_nonpos_of_nonneg (right a ha).le (neg a ha))
        ⟨y, hy, mul_neg_of_neg_of_pos (right y hy) py⟩
      omega
    · push Not at pos
      exact (card_le_card (show t ⊆ s.filter fun a => d a = 0 from fun a ha =>
        mem_filter.mpr ⟨sub ha, (pos a ha).antisymm (neg a ha)⟩)).trans zeros

/-- A one-sided error measured against the discrete squared norm can be
absorbed into the diagonal. Only strict violations of the margin count. -/
private theorem count_below {s : Finset ℝ} {w d : ℝ → ℝ} {l : ℕ} {ε : ℝ}
    (hl : l < s.card) (pos : ∀ a ∈ s, 0 < w a)
    (test : ∀ f : ℝ[X], f.natDegree ≤ l →
      -(ε * ∑ a ∈ s, w a * f.eval a ^ 2) ≤ ∑ a ∈ s, w a * d a * f.eval a ^ 2) :
    (s.filter fun a => d a < -ε).card + l < s.card := by
  have shifted : OnSquares s (fun a => w a * (d a + ε)) l := by
    intro f hf
    have h := neg_le_iff_add_nonneg'.mp (test f hf)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib] at h
    refine h.trans_eq (sum_congr rfl fun a _ => ?_)
    ring
  let t := s.filter fun a => d a < -ε
  have sign (a) (ha : a ∈ t) : w a * (d a + ε) < 0 :=
    mul_neg_of_pos_of_neg (pos a (mem_filter.mp ha).1)
      (lt_neg_iff_add_neg.mp (mem_filter.mp ha).2)
  rcases t.eq_empty_or_nonempty with empty | ⟨a, ha⟩
  · change t.card + l < s.card
    simpa [empty]
  · exact shifted.block (filter_subset _ _) (fun a h => (sign a h).le) ⟨a, ha, sign a ha⟩

/-- With norm errors δ and τδ, nodes beyond the buffered cutoff cost a
codimension unless their density is small. No sign is assumed for W. -/
theorem buffered_count {s : Finset ℝ} {w W : ℝ → ℝ} {i j : ℕ} {b δ τ : ℝ}
    (hi : i < s.card) (hj : j < s.card) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (pos : ∀ a ∈ s, 0 < w a)
    (first : ∀ f : ℝ[X], f.natDegree ≤ i →
      -(δ * ∑ a ∈ s, w a * f.eval a ^ 2) ≤ ∑ a ∈ s, w a * W a * f.eval a ^ 2)
    (second : ∀ f : ℝ[X], f.natDegree ≤ j →
      -(τ*δ * ∑ a ∈ s, w a * f.eval a ^ 2) ≤ ∑ a ∈ s, w a * ((b-a)*W a) * f.eval a ^ 2) :
    (s.filter fun a => b+τ < a).card ≤
      (s.card-i-1) + (s.card-j-1) + (s.filter fun a => |W a| ≤ δ).card := by
  have left := count_below hi pos first
  have right := count_below (d := fun a => (b-a)*W a) hj pos second
  let u := s.filter fun a => W a < -δ
  let v := s.filter fun a => (b-a)*W a < -(τ*δ)
  let z := s.filter fun a => |W a| ≤ δ
  have sub : (s.filter fun a => b+τ < a) ⊆ u ∪ v ∪ z := by
    intro a ha
    obtain ⟨hs, far⟩ := mem_filter.mp ha
    by_cases small : |W a| ≤ δ
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, small⟩)
    apply mem_union_left
    rcases lt_abs.mp (lt_of_not_ge small) with high | low
    · have mul := (mul_le_mul_of_nonneg_left high.le hτ).trans_lt
        (mul_lt_mul_of_pos_right (show τ < a-b by linarith) (hδ.trans_lt high))
      exact mem_union_right _ (mem_filter.mpr ⟨hs, by nlinarith⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, by linarith⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have union := card_union_le u v
  change u.card + i < s.card at left
  change v.card + j < s.card at right
  change (u ∪ v).card + z.card ≤ _ + z.card
  omega

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
