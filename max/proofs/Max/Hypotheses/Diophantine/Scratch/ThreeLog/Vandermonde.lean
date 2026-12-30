import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Positive generalized Vandermonde determinants

Descartes' rule gives the strict support bound even with roots counted
with multiplicity. The determinant theorem allows any ordering of the positive nodes
and any injective family of natural exponents, including the empty matrix.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Vandermonde

open Polynomial

set_option autoImplicit false
noncomputable section

variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
  {r : ℕ} {p : F[X]} {k : Fin r → ℕ} {z c : Fin r → F}

omit [IsStrictOrderedRing F] in
/-- At most one sign change can occur between consecutive terms of the support. -/
theorem variation_lt {p : F[X]} (hp : p ≠ 0) : p.signVariations < p.support.card := by
  by_cases h : p.eraseLead = 0
  · have e := p.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [h, zero_add] at e
    rw [card_support_eq_one_of_eraseLead_eq_zero hp h, ← e, signVariations_monomial]
    exact Nat.zero_lt_one
  rw [← card_support_eraseLead_add_one hp]
  exact p.signVariations_le_eraseLead_succ.trans_lt (Nat.add_lt_add_right (variation_lt h) 1)
termination_by p.support.card
decreasing_by exact eraseLead_support_card_lt hp

theorem sparse_roots (hp : p ≠ 0) :
    p.roots.countP (0 < ·) < p.support.card :=
  p.roots_countP_pos_le_signVariations.trans_lt (variation_lt hp)

/-- A finite set of distinct positive zeros has size strictly below the support size. -/
theorem distinct_roots (hp : p ≠ 0) (hz : Function.Injective z) (hpos : ∀ i, 0 < z i)
    (h : ∀ i, p.eval (z i) = 0) : r < p.support.card := by
  have sub : Finset.univ.image z ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hp).mpr (h i), hpos i⟩)
  have le := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin,
    ← Multiset.countP_eq_card_filter] at le
  exact le.trans_lt (sparse_roots hp)

section Algebraic
omit [LinearOrder F] [IsStrictOrderedRing F]

def sparse (k : Fin r → ℕ) (c : Fin r → F) : F[X] :=
  ∑ j, monomial (k j) (c j)

theorem coeff_sparse (hk : Function.Injective k) (c : Fin r → F) (i : Fin r) :
    (sparse k c).coeff (k i) = c i := by
  simp [sparse, finsetSum_coeff, coeff_monomial, hk.eq_iff]

theorem sparse_ne (hk : Function.Injective k) (hc : c ≠ 0) : sparse k c ≠ 0 := by
  intro h
  apply hc
  ext i
  rw [← coeff_sparse hk c i, h, coeff_zero, Pi.zero_apply]

theorem support_le (k : Fin r → ℕ) (c : Fin r → F) : (sparse k c).support.card ≤ r := by
  have sub : (sparse k c).support ⊆ Finset.univ.image k := by
    intro j hj
    by_contra h
    refine mem_support_iff.mp hj ?_
    rw [sparse, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_monomial, if_neg fun e => h (Finset.mem_image.mpr ⟨i, hi, e⟩)]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

end Algebraic

/-- Distinct positive nodes and distinct exponents suffice. In particular zero
coefficients of a putative kernel vector can only strengthen the support bound. -/
theorem det_ne (hk : Function.Injective k) (hz : Function.Injective z) (hpos : ∀ i, 0 < z i) :
    (Matrix.of fun i j => z i ^ k j).det ≠ 0 := by
  intro bad
  obtain ⟨c, hc, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have h (i : Fin r) : (sparse k c).eval (z i) = 0 := by
    rw [sparse, eval_finsetSum]
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, eval_monomial,
      mul_comm] using congrFun e i
  exact (distinct_roots (sparse_ne hk hc) hz hpos h).not_ge (support_le k c)

theorem det_strictMono (hk : StrictMono k) (hz : Function.Injective z) (hpos : ∀ i, 0 < z i) :
    (Matrix.of fun i j => z i ^ k j).det ≠ 0 :=
  det_ne hk.injective hz hpos

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Vandermonde
