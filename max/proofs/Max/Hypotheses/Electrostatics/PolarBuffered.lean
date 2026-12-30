import Max.Hypotheses.Electrostatics.PolarGap

/-! # Buffered support counts from approximate interval positivity -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

/-- Gaussian exactness transfers both errors relative to the squared norm.
The linear factor costs one degree in the second test, so the two
codimensions add to `m` for either parity of the available degree. -/
theorem quadrature_buffer {m D N : ℕ} {W : ℝ[X]} {b δ τ : ℝ}
    (hm : m < D) (order : N = (D+m+1)/2) (dw : W.natDegree ≤ m)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (first : ∀ f : ℝ[X], 2*f.natDegree ≤ D →
      -(δ * ((∫ a in (-1:ℝ)..1, (f^2).eval a) / 2)) ≤
        (∫ a in (-1:ℝ)..1, (f^2*W).eval a) / 2)
    (second : ∀ f : ℝ[X], 2*f.natDegree+1 ≤ D →
      -(τ*δ * ((∫ a in (-1:ℝ)..1, (f^2).eval a) / 2)) ≤
        (∫ a in (-1:ℝ)..1, ((C b - X)*f^2*W).eval a) / 2) :
    ((legendre N).roots.toFinset.filter fun a => b+τ < a).card ≤
      m + ((legendre N).roots.toFinset.filter fun a => |W.eval a| ≤ δ).card := by
  obtain ⟨w, _, _, _, card, _, pos, quad⟩ := (exists_legendre_quadrature N).choose_spec
  let s := (legendre N).roots.toFinset
  change s.card = N at card
  let B := 2*N-1-m
  have budget : (s.card-B/2-1) + (s.card-(B-1)/2-1) = m := by omega
  refine (buffered_count (s := s) (W := fun a => W.eval a) (i := B/2) (j := (B-1)/2)
    (b := b) (by omega) (by omega) hδ hτ pos ?_ ?_).trans_eq (congrArg (· + _) budget)
  · intro f hf
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    have h := first f (by omega)
    rw [quad (f^2) (by omega), quad _ (natDegree_mul_le.trans_lt (by omega))] at h
    simp only [eval_pow, eval_mul] at h
    exact h.trans_eq (sum_congr rfl fun a _ => by ring)
  · intro f hf
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    have dx : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have dg : ((C b - X)*f^2).natDegree ≤ B := natDegree_mul_le.trans (by omega)
    have h := second f (by omega)
    rw [quad (f^2) (by omega), quad _ (natDegree_mul_le.trans_lt (by omega))] at h
    simp only [eval_pow, eval_mul, eval_sub, eval_C, eval_X] at h
    exact h.trans_eq (sum_congr rfl fun a _ => by ring)

private theorem negative_count {s : Finset ℝ} {d : ℝ → ℝ} {i : ℕ}
    (h : OnSquares s d i) : (s.filter fun a => d a < 0).card ≤ s.card-i-1 := by
  rcases (s.filter fun a => d a < 0).eq_empty_or_nonempty with empty | ⟨a, ha⟩
  · simp [empty]
  · have := h.block (filter_subset (fun a => d a < 0) s)
      (fun _ hx => (mem_filter.mp hx).2.le) ⟨a, ha, (mem_filter.mp ha).2⟩
    omega

private theorem edge_negative {a b δ y : ℝ} (hb : b < 1) (ha : a < 1)
    (far : b+(1-b)/2 < a) (hδ : 0 ≤ δ) (high : 2*δ < y) :
    2*(1-b)*(b-a)*y + δ*((b-a)^2+(1-b)^2) < 0 := by
  have hx : 0 < a-b := by linarith
  have hh := sub_pos.mpr hb
  have bound : (b-a)^2 + (1-b)^2 ≤ 4*(1-b)*(a-b) := by
    have sq := pow_le_pow_left₀ hx.le (show a-b ≤ 1-b by linarith) 2
    nlinarith [mul_lt_mul_of_pos_left (show (1-b)/2 < a-b by linarith) hh]
  have h := mul_lt_mul_of_pos_left high (show 0 < 2*(1-b)*(a-b) by positivity)
  nlinarith only [h, mul_le_mul_of_nonneg_left bound hδ]

/-- A quadratic error envelope leaves the same codimension budget when
`m ≥ 1`. Beyond the midpoint of `b` and `1`, either a diagonal is strictly
negative or the density has absolute value at most `2*δ`. -/
theorem quadrature_edge {m D N : ℕ} {W : ℝ[X]} {b δ : ℝ}
    (hm : m < D) (order : N = (D+m+1)/2) (dw : W.natDegree ≤ m)
    (hδ : 0 ≤ δ) (hb : b < 1) (hm' : 1 ≤ m)
    (first : ∀ f : ℝ[X], 2*f.natDegree ≤ D →
      -(δ * ((∫ a in (-1:ℝ)..1, (f^2).eval a) / 2)) ≤
        (∫ a in (-1:ℝ)..1, (f^2*W).eval a) / 2)
    (second : ∀ f : ℝ[X], 2*f.natDegree+1 ≤ D →
      0 ≤ (∫ a in (-1:ℝ)..1,
        ((C (2*(1-b))*(C b-X)*W + C δ*((C b-X)^2+C ((1-b)^2)))*f^2).eval a) / 2) :
    ((legendre N).roots.toFinset.filter fun a => b+(1-b)/2 < a).card ≤
      m + ((legendre N).roots.toFinset.filter fun a => |W.eval a| ≤ 2*δ).card := by
  obtain ⟨w, _, _, _, card, inside, pos, quad⟩ := (exists_legendre_quadrature N).choose_spec
  let s := (legendre N).roots.toFinset
  change s.card = N at card
  let B := 2*N-1-m
  let P := C (2*(1-b))*(C b-X)*W + C δ*((C b-X)^2+C ((1-b)^2))
  let d := fun a => w a * (W.eval a + δ)
  let e := fun a => w a * P.eval a
  have left : OnSquares s d (B/2) := by
    intro f hf
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    have h := neg_le_iff_add_nonneg'.mp (first f (by omega))
    rw [quad (f^2) (by omega), quad _ (natDegree_mul_le.trans_lt (by omega)),
      Finset.mul_sum, ← Finset.sum_add_distrib] at h
    simp only [eval_pow, eval_mul] at h
    exact h.trans_eq (sum_congr rfl fun a _ => by dsimp [d]; ring)
  have right : OnSquares s e ((B-1)/2) := by
    intro f hf
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    have dx : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have dp : P.natDegree ≤ m+1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Nat.add_comm]
        exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans dx) dw)
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
        · exact natDegree_pow_le.trans (by omega)
        · simp
    have h := second f (by omega)
    rw [quad (P*f^2) (natDegree_mul_le.trans_lt (by omega))] at h
    simpa only [eval_mul, eval_pow, mul_assoc, e, s, legendre] using h
  let u := s.filter fun a => d a < 0
  let v := s.filter fun a => e a < 0
  let z := s.filter fun a => |W.eval a| ≤ 2*δ
  have sub : (s.filter fun a => b+(1-b)/2 < a) ⊆ u ∪ v ∪ z := by
    intro a ha
    obtain ⟨hs, far⟩ := mem_filter.mp ha
    by_cases small : |W.eval a| ≤ 2*δ
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, small⟩)
    apply mem_union_left
    rcases lt_abs.mp (lt_of_not_ge small) with high | low
    · refine mem_union_right _ (mem_filter.mpr ⟨hs, mul_neg_of_pos_of_neg (pos a hs) ?_⟩)
      simpa only [P, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X] using
        edge_negative hb (inside a hs).2 far hδ high
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hs, mul_neg_of_pos_of_neg (pos a hs) (by linarith)⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ z.card))
  refine (card_union_le u v).trans
    ((Nat.add_le_add (negative_count left) (negative_count right)).trans ?_)
  omega

/-- For a constant density the quadratic correction costs one node.
Using density degree bound one and moment budget `D-1` preserves the order. -/
theorem quadrature_edge_zero {D N : ℕ} {W : ℝ[X]} {b δ : ℝ}
    (order : N = (D+1)/2) (dw : W.natDegree ≤ 0) (hδ : 0 ≤ δ) (hb : b < 1)
    (first : ∀ f : ℝ[X], 2*f.natDegree ≤ D →
      -(δ * ((∫ a in (-1:ℝ)..1, (f^2).eval a) / 2)) ≤
        (∫ a in (-1:ℝ)..1, (f^2*W).eval a) / 2)
    (second : ∀ f : ℝ[X], 2*f.natDegree+1 ≤ D →
      0 ≤ (∫ a in (-1:ℝ)..1,
        ((C (2*(1-b))*(C b-X)*W + C δ*((C b-X)^2+C ((1-b)^2)))*f^2).eval a) / 2) :
    ((legendre N).roots.toFinset.filter fun a => b+(1-b)/2 < a).card ≤
      1 + ((legendre N).roots.toFinset.filter fun a => |W.eval a| ≤ 2*δ).card := by
  by_cases small : N ≤ 1
  · refine (card_filter_le _ _).trans ?_
    rw [(legendre_spec N).2.2.2]
    omega
  exact quadrature_edge (D := D-1) (by omega) (by omega) (by omega) hδ hb le_rfl
    (fun f hf => first f (by omega)) (fun f hf => second f (by omega))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
