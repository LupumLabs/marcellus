import Max.Hypotheses.PolyMax.Height.Dependence.Pullback

/-! # Bounded elimination with auxiliary columns

Adjoin independent polynomials which vanish on the parameter locus.
They consume dimensions in the coefficient box without imposing any
new equation on the output. The empty family gives ordinary algebraic
dependence, and shifts of one equation suffice on a hypersurface.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ τ ι : Type} [Fintype σ] [Fintype τ] [Fintype ι] {d B a : ℕ}

theorem eliminate (P R : τ → Poly σ) (s : τ → ℕ) (pos : ∀ i, 0 < s i) (le : ∀ i, s i ≤ a)
    (hm : 0 < Fintype.card τ) (dim : Fintype.card σ ≤ Fintype.card τ)
    (dp : ∀ i, (P i).totalDegree ≤ d) (dr : ∀ i, (R i).totalDegree ≤ d)
    (sp : ∀ i, weight (P i) ≤ 2^B) (sr : ∀ i, weight (R i) ≤ 2^B)
    (A : ι → Poly σ)
    (free : ∀ c : ι → ℤ, (∃ i, c i ≠ 0) → ∑ i, C (c i) * A i ≠ 0)
    (fits : ∀ i j, (A i).degreeOf j < width (Fintype.card τ) d)
    (small : ∀ i, weight (A i) ≤ 2^B)
    (count : Fintype.card ι ≤ radius (Fintype.card τ) d)
    (more : width (Fintype.card τ) d ^ Fintype.card σ <
      edge (Fintype.card τ) d ^ Fintype.card τ + Fintype.card ι) :
    ∃ Q : Poly τ, Q ≠ 0 ∧ Q.totalDegree ≤ a * radius (Fintype.card τ) d ∧
      weight Q ≤ 2^((B+8) * radius (Fintype.card τ) d ^ 2) ∧
      ∀ (x : σ → ℝ) (y : τ → ℝ), (∀ i, value (A i) x = 0) →
        (∀ i, value (R i) x ≠ 0) →
        (∀ i, value (P i) x = value (R i) x * y i ^ s i) → value Q y = 0 := by
  classical
  let m := Fintype.card τ
  let V := Box τ (edge m d) ⊕ ι
  let T : V → Poly σ := Sum.elim (pull P R) A
  have card : Fintype.card V = edge m d ^ m + Fintype.card ι := by
    rw [Fintype.card_sum,card_box]
  have cols : Fintype.card V ≤ 2 * radius m d := by
    rw [card,two_mul]
    exact Nat.add_le_add (columns_le m d) count
  have deg (v : V) (j) : (T v).degreeOf j < width m d := by
    cases v with
    | inl e =>
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans (pull_degree dp dr e))
    | inr i => exact fits i j
  have size (v : V) : weight (T v) ≤ 2^(B * radius m d) := by
    cases v with
    | inl e =>
      exact (pull_weight sp sr e).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left B (times_edge_le hm d)))
    | inr i =>
      exact (small i).trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ (radius_pos _ _)))
  obtain ⟨c,nz,bound,null⟩ := relation T (radius_pos m d) cols (rows_le dim d)
    (more.trans_eq card.symm) deg size
  rw [Fintype.sum_sum_type] at null
  simp only [T,Sum.elim_inl,Sum.elim_inr] at null
  let b := fun e : Box τ (edge m d) => c (.inl e)
  have active : ∃ e, b e ≠ 0 := by
    by_contra! all
    have zero (e) : c (.inl e) = 0 := all e
    simp only [zero,map_zero,zero_mul,sum_const_zero,zero_add] at null
    obtain ⟨e|i,ne⟩ := nz
    · exact ne (zero e)
    exact free (fun i => c (.inr i)) ⟨i,ne⟩ null
  refine ⟨build s b,independent (exponent_injective pos) b active,
    (build_degree le b).trans (Nat.mul_le_mul_left _ (times_edge_le hm d)),
    build_weight (columns_le m d) (fun e => bound (.inl e)) s,?_⟩
  intro x y vanish denom eq
  apply clear eq denom
  have h := congrArg (fun f => value f x) null
  simp only [value_add,value_sum,value_mul,vanish,mul_zero,sum_const_zero,add_zero,value_zero]
    at h
  simpa only [value_sum,value_mul,b] using h

end
end Max.Hypotheses.PolyMax.Height.Dependence
