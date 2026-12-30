import Max.Hypotheses.PolyMax.Components
import Max.Hypotheses.PolyMax.Annulus.Matching.Basic

/-! # Counting sign patterns at real samples

The product separates conflicting signs. Squaring it places every
sample in the same positive locus, so one component bound suffices. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open MvPolynomial

variable {n k : ℕ}

private theorem enclosure (x : Fin n → Fin 3 → ℝ) :
    ∃ a b : Fin 3 → ℝ, ∀ i, x i ∈ PolyMax.Box a b := by
  obtain ⟨l,hl⟩ := (finite_range x).bddBelow
  obtain ⟨u,hu⟩ := (finite_range x).bddAbove
  refine ⟨fun j => l j - 1,fun j => u j + 1,fun i j => ?_⟩
  exact ⟨(sub_lt_self _ zero_lt_one).trans_le (hl (mem_range_self i) j),
    (hu (mem_range_self i) j).trans_lt (lt_add_one _)⟩

private theorem separate {ι : Type} {x : ι → Fin 3 → ℝ}
    {V : Set (Fin 3 → ℝ)} (mem : ∀ i, x i ∈ V)
    (p : Fin k → MvPolynomial (Fin 3) ℝ)
    (nz : ∀ z ∈ V, ∀ j, eval z (p j) ≠ 0)
    (inj : Function.Injective fun i => {j | 0 < eval (x i) (p j)}) :
    Function.Injective fun i => connectedComponentIn V (x i) := by
  have le (i l : ι) (e : connectedComponentIn V (x i) = connectedComponentIn V (x l))
      (j : Fin k) (h : 0 < eval (x i) (p j)) : 0 < eval (x l) (p j) := by
    by_contra! bad
    have hi := mem_connectedComponentIn (mem i)
    rw [e] at hi
    obtain ⟨z,hz,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (mem l)) hi (p j).continuous_eval.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨bad,h.le⟩)
    exact nz z (connectedComponentIn_subset _ _ hz) j eq
  intro i l e
  exact inj (Set.ext fun j => ⟨le i l e j,le l i e.symm j⟩)

/-- Strict signs at finitely many samples in three variables. -/
theorem sign_patterns (x : Fin n → Fin 3 → ℝ) (s : Fin k → Set (Fin n))
    (p : Fin k → MvPolynomial (Fin 3) ℝ) {d : ℕ}
    (deg : ∀ j, (p j).totalDegree ≤ d)
    (nz : ∀ i j, eval (x i) (p j) ≠ 0)
    (sign : ∀ i j, i ∈ s j ↔ 0 < eval (x i) (p j)) :
    Matching.patterns s ≤ (2*(k*d)+6)^3 := by
  classical
  let u (i) := {j | i ∈ s j}
  choose w hw using fun i : range u => i.property
  let y (i : range u) := x (w i)
  have val (i : range u) : {j | 0 < eval (y i) (p j)} = i.val := by
    rw [← hw i]
    exact Set.ext fun j => (sign (w i) j).symm
  let P := (∏ j, p j)^2
  have degree : P.totalDegree ≤ 2*(k*d) := by
    refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ((totalDegree_finsetProd ..).trans ?_))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => deg j)
  have pos (i) : 0 < eval (y i) P := by
    simp only [P,map_pow,map_prod]
    exact sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => nz _ j)
  obtain ⟨a,b,box⟩ := enclosure x
  let V := PolyMax.Box a b ∩ {z | 0 < eval z P}
  have sep : Function.Injective fun i => connectedComponentIn V (y i) := by
    refine separate (x := y) (fun i => ⟨box _,pos i⟩) p ?_ ?_
    · intro z hz j
      have ne := (show 0 < eval z P from hz.2).ne'
      simp only [P,map_pow,map_prod,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        pow_eq_zero_iff] at ne
      exact Finset.prod_ne_zero_iff.mp ne j (Finset.mem_univ _)
    intro i l eq
    exact Subtype.ext ((val i).symm.trans (eq.trans (val l)))
  have bound := box_component_bound degree (fun i => box (w i)) pos sep
  change (range u).ncard ≤ _
  simpa only [Set.fintypeCard_eq_ncard,Fintype.card_fin] using bound

end
end Max.Hypotheses.PolyMax.Annulus
