import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! # The three possible distance ratios under a linear force relation

After normalizing the observations, the square of a norm identity gives
a degree ten polynomial. Its exponents are 10, 7, 6, 4, 3 and 0. The
coefficients of degrees 7 and 3 have unrestricted sign. Since each lies
between opposite signs, Descartes' rule still allows only three positive
roots counted with multiplicity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankRoots

open Polynomial
set_option autoImplicit false
noncomputable section

def poly (a b c d e : ℝ) : ℝ[X] :=
  monomial 10 a + monomial 7 b + monomial 6 c +
    monomial 4 d + monomial 3 e + monomial 0 (-1)

variable {a b c d e : ℝ}

theorem coefficients (ha : 0 < a) :
    (poly a b c d e).coeffList = [a,0,0,b,c,0,d,e,0,0,-1] := by
  have degree : (poly a b c d e).degree = (10 : ℕ) := by
    apply degree_eq_of_le_of_coeff_ne_zero
    · unfold poly
      repeat' first | apply degree_add_le_of_degree_le |
        exact (degree_monomial_le _ _).trans (by norm_num)
    norm_num [poly,coeff_monomial,coeff_one,ha.ne']
  rw [coeffList,degree]
  change List.map _ (List.range 11).reverse = _
  norm_num [poly,List.range_succ,coeff_monomial,coeff_one]

theorem signs (ha : 0 < a) (hc : c < 0) (hd : 0 < d) :
    (poly a b c d e).signVariations ≤ 3 := by
  rw [signVariations,coefficients ha]
  simp only [List.map_cons,List.map_nil,sign_pos ha,sign_neg hc,sign_pos hd,
    sign_zero,sign_neg (by norm_num : (-1 : ℝ) < 0)]
  cases SignType.sign b <;> cases SignType.sign e <;> decide

theorem collision (ha : 0 < a) (hc : c < 0) (hd : 0 < d) {t : Fin 4 → ℝ}
    (pos : ∀ i, 0 < t i)
    (eq : ∀ i, a * t i ^ 10 + b * t i ^ 7 + c * t i ^ 6 +
      d * t i ^ 4 + e * t i ^ 3 - 1 = 0) :
    ¬Function.Injective t := by
  classical
  let p := poly a b c d e
  have ne : p ≠ 0 := by
    intro h
    have c := coefficients (b := b) (c := c) (d := d) (e := e) ha
    rw [show poly a b _ d e = 0 from h] at c
    simp at c
  let roots := p.roots.filter (0 < ·)
  have bound : roots.toFinset.card ≤ 3 := by
    apply roots.toFinset_card_le.trans
    rw [← Multiset.countP_eq_card_filter]
    exact p.roots_countP_pos_le_signVariations.trans (signs ha hc hd)
  have all (i : Fin 4) : t i ∈ roots.toFinset := by
    rw [Multiset.mem_toFinset,Multiset.mem_filter,mem_roots ne]
    refine ⟨?_,pos i⟩
    simpa [p,poly,IsRoot,eval_monomial,sub_eq_add_neg] using eq i
  intro inj
  have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := roots.toFinset)
    t (fun i _ => all i) inj.injOn
  simpa using h.trans bound

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankRoots
