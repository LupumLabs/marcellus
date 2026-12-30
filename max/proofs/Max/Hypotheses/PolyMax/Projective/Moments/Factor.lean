import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-! # Upper roots of a strictly positive monic polynomial

Conjugation pairs the roots with their multiplicities. Separability is
needed only to conclude injectivity of the upper list.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Finset Polynomial
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {a : ℕ} {Q : ℝ[X]}

private theorem enumerate {U : Multiset ℂ} (size : U.card = a) :
    ∃ u : Fin a → ℂ, (univ : Finset (Fin a)).val.map u = U := by
  induction a generalizing U with
  | zero =>
    have emp := Multiset.card_eq_zero.mp size
    exact ⟨Fin.elim0,by simp [emp]⟩
  | succ a ih =>
    obtain ⟨z,V,rfl,hv⟩ := Multiset.card_eq_succ_iff.mp size
    obtain ⟨v,rfl⟩ := ih hv
    refine ⟨Fin.cons z v,?_⟩
    rw [Fin.univ_succ,cons_val,map_val,Multiset.map_cons,Multiset.map_map]
    simp

private theorem no_real (monic : Q.Monic) (pos : ∀ x, 0 < Q.eval x) {z : ℂ}
    (hz : z ∈ (Q.map Complex.ofRealHom).roots) : z.im ≠ 0 := by
  intro real
  have eq := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr real)
  have eval := (mem_roots (monic.map Complex.ofRealHom).ne_zero).mp hz
  change (Q.map Complex.ofRealHom).eval z = 0 at eval
  have h := eval_map_apply (p := Q) Complex.ofRealHom z.re
  change (Q.map Complex.ofRealHom).eval (z.re : ℂ) = (↑(Q.eval z.re) : ℂ) at h
  rw [eq,eval] at h
  exact (Complex.ofReal_ne_zero.mpr (pos z.re).ne') h.symm

private theorem pair_roots (monic : Q.Monic) (pos : ∀ x, 0 < Q.eval x) :
    let R := (Q.map Complex.ofRealHom).roots
    let U := R.filter fun z => 0 < z.im
    R = U + U.map (conj : ℂ → ℂ) := by
  intro R U
  have fixed : R.map (conj : ℂ → ℂ) = R := by
    have eq : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      ext
      simp
    unfold R
    rw [← (IsAlgClosed.splits _).roots_map (starRingEnd ℂ),Polynomial.map_map,eq]
  let p (z : ℂ) := 0 < z.im
  have eq : R.filter (fun z => ¬p z) = U.map (conj : ℂ → ℂ) := by
    have diff : R.filter ((fun z => ¬p z) ∘ conj) = U := by
      refine Multiset.filter_congr fun z hz => ?_
      have nz := no_real monic pos hz
      simp [p,le_iff_lt_or_eq,nz]
    rw [← diff,← Multiset.filter_map,fixed]
  rw [← eq]
  exact (Multiset.filter_add_not p R).symm

/-- Factor over the upper roots and their conjugates, including all
multiplicities. -/
theorem factorization (monic : Q.Monic) (size : Q.natDegree = 2*a)
    (pos : ∀ x, 0 < Q.eval x) :
    ∃ u : Fin a → ℂ, (∀ i, 0 < (u i).im) ∧
      Q.map Complex.ofRealHom = ∏ i, (X - C (u i)) * (X - C (conj (u i))) ∧
      (Q.Separable → Function.Injective u) := by
  let R := (Q.map Complex.ofRealHom).roots
  let U := R.filter fun z => 0 < z.im
  have eq : R = U + U.map (conj : ℂ → ℂ) := pair_roots monic pos
  have split := IsAlgClosed.splits (Q.map Complex.ofRealHom)
  have sz : R.card = 2*a := by
    rw [← split.natDegree_eq_card_roots,natDegree_map,size]
  rw [eq,Multiset.card_add,Multiset.card_map] at sz
  obtain ⟨u,hu⟩ := enumerate (U := U) (show U.card = a by omega)
  refine ⟨u,?_,?_,?_⟩
  · intro i
    have mem : u i ∈ U := by
      rw [← hu]
      exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    exact (Multiset.mem_filter.mp mem).2
  · unfold R at eq
    rw [split.eq_prod_roots_of_monic (monic.map _),eq,← hu,
      Multiset.map_add,Multiset.prod_add,prod_mul_distrib]
    simp only [Finset.prod_eq_multiset_prod,Multiset.map_map,Function.comp_def]
  intro sep
  have nr : R.Nodup := nodup_roots sep.map
  rw [eq,← hu] at nr
  have inj := (Multiset.nodup_map_iff_inj_on univ.nodup).mp (Multiset.nodup_add.mp nr).1
  exact fun i j h => inj i (by simp) j (by simp) h

end
end Max.Hypotheses.PolyMax.Projective.Moments
