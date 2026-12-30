import Max.Hypotheses.Diophantine.Scratch.ThreeLog.PositiveGroup

/-! # Zero estimate with arbitrary coefficient support

The projection conditions are independent of the polynomial. Removing exactly the
zero coefficients yields the sparse theorem, including the cases K = 0 and L = 0.
Two versions are given for a dense vector of plane polynomials and for an ordinary
polynomial over the plane polynomial ring.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Dense

open Filtration Triangle Interpolate Orbit PositiveGroup

set_option autoImplicit false
noncomputable section

/-- Sufficient projection sizes and positivity for every polynomial in the degree box. -/
structure Samples (K L : ℕ) (s t u : Finset Site) : Prop where
  first : positive s
  middle : positive t
  last : positive u
  nodes : L ≤ (multiplicative s).card
  width : Wide (additive t) (L * (K - 1))
  size : L ^ 2 * (K - 1) ^ 2 < (additive u).card

variable {K L : ℕ} {s t u : Finset Site} {ι : Type*} {A : Finset ι}

/-- A zero coefficient may occur at any exponent, including the endpoints. -/
theorem coefficients (h : Samples K L s t u) {Q : ι → Plane} {k : ι → ℕ}
    (hk : Set.InjOn k A) (hQ : ∀ i ∈ A, (Q i).totalDegree < K) (hL : ∀ i ∈ A, k i < L)
    (hz : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, let x := combine a (combine b c)
      (∑ i ∈ A, atPoint x.1 (Q i) * x.2 ^ k i) = 0) :
    ∀ i ∈ A, Q i = 0 := by
  classical
  intro i hi
  by_contra hn
  let J := A.filter fun i => Q i ≠ 0
  have hJ : 0 < J.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  let e := J.equivFin.symm
  let I (j : Fin J.card) := (e j).val
  have m (j : Fin J.card) : I j ∈ A := (Finset.mem_filter.mp (e j).2).1
  have nz (j : Fin J.card) : (Q ∘ I) j ≠ 0 := (Finset.mem_filter.mp (e j).2).2
  have ik : Function.Injective (k ∘ I) := by
    intro j v eq
    exact e.injective (Subtype.ext (hk (m j) (m v) eq))
  obtain ⟨a, ha, b, hb, c, hc, ne⟩ := box hJ nz ik (fun j => hQ _ (m j))
    (fun j => hL _ (m j)) h.first h.middle h.last h.nodes h.width h.size
  let x := combine a (combine b c)
  let term (i : ι) := atPoint x.1 (Q i) * x.2 ^ k i
  apply ne
  calc
    value (Q ∘ I) (k ∘ I) x = ∑ j : J, term j := e.sum_comp (fun j => term j)
    _ = ∑ i ∈ J, term i := Finset.sum_coe_sort J term
    _ = ∑ i ∈ A, term i := Finset.sum_filter_of_ne fun j _ h' hq => h' (by simp [term, hq])
    _ = 0 := hz a ha b hb c hc

/-- Injective sampling for a dense coefficient vector. -/
theorem vector_zero (h : Samples K L s t u) {Q : Fin L → Plane}
    (hQ : ∀ i, (Q i).totalDegree < K)
    (hz : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, value Q Fin.val (combine a (combine b c)) = 0) :
    Q = 0 := by
  have e := coefficients (A := Finset.univ) (Q := Q) (k := Fin.val) h
    Fin.val_injective.injOn (fun i _ => hQ i) (fun i _ => i.isLt) hz
  exact funext fun i => e i (Finset.mem_univ _)

/-- A trivariate polynomial with two additive variables and one multiplicative
variable, expressed as a polynomial in the last variable, is determined on the box. -/
theorem polynomial_zero (h : Samples K L s t u) {P : Polynomial Plane}
    (hQ : ∀ i ∈ P.support, (P.coeff i).totalDegree < K)
    (hL : ∀ i, L ≤ i → P.coeff i = 0)
    (hz : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, let x := combine a (combine b c)
      (P.map (atPoint x.1)).eval x.2 = 0) :
    P = 0 := by
  have dk (i) (hi : i ∈ P.support) : i < L :=
    lt_of_not_ge fun e => Polynomial.mem_support_iff.mp hi (hL i e)
  have e := coefficients (A := P.support) (Q := P.coeff) (k := id) h
    Function.injective_id.injOn hQ dk (by
      intro a ha b hb c hc
      simpa only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, id_eq]
        using hz a ha b hb c hc)
  by_contra hn
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hn
  exact Polynomial.mem_support_iff.mp hi (e i hi)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Dense
