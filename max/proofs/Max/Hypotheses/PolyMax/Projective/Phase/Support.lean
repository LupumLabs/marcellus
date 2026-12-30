import Max.Hypotheses.PolyMax.Projective.Moments.Bound
import Mathlib.Data.Finset.Sort

/-! # Counting after sorting nodes and removing zero coefficients -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Phase

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ}

/-- The first k equations on positive monic polynomials of degree 2a. -/
def rows (t c : Fin n → ℝ) (α : ℝ) (a k : ℕ) : Set ℝ[X] :=
  {Q | Q.Monic ∧ Q.natDegree = 2*a ∧ (∀ x, 0 < Q.eval x) ∧
    ∀ m < k, ∑ i, c i * t i^m / (Q.eval (t i))^α = 0}

def active (c : Fin n → ℝ) := Finset.univ.filter fun i => c i ≠ 0

private theorem enumerate {m : ℕ} (ht : Function.Injective t) (size : (active c).card = m) :
    ∃ e : Fin m ≃ ↥(active c), StrictMono (fun i => t (e i)) := by
  let S := (active c).image t
  have num : S.card = m := (card_image_of_injective _ ht).trans size
  let f (i : ↥(active c)) : S := ⟨t i,mem_image_of_mem _ i.property⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h => Subtype.ext (ht (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨i,hi⟩,rfl⟩
  let g := Equiv.ofBijective f bij
  let e := (S.orderIsoOfFin num).toEquiv.trans g.symm
  have hit (i : Fin m) : t (e i) = S.orderIsoOfFin num i := congrArg Subtype.val
    (g.apply_symm_apply _)
  refine ⟨e,fun i j h => ?_⟩
  change t (e i) < t (e j)
  rw [hit,hit]
  exact (S.orderIsoOfFin num).strictMono h

theorem full (ht : Function.Injective t) (nc : ∃ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (rows t c α a (2*a)).encard ≤ (((active c).card-1)/2).choose a := by
  obtain ⟨i,hi⟩ := nc
  have pos : 0 < (active c).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨m,size⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨e,mono⟩ := enumerate ht size
  let s := fun i => t (e i)
  let v := fun i => c (e i)
  have sub : rows t c α a (2*a) ⊆ solutions s v α a := by
    rintro Q ⟨monic,len,hp,van⟩
    refine ⟨monic,len,hp,fun k hk => ?_⟩
    let g := fun j => c j * t j^k / (Q.eval (t j))^α
    rw [show ∑ j, v j * s j^k / (Q.eval (s j))^α = ∑ j, g j from ?_]
    · exact van k hk
    refine (Equiv.sum_comp e (fun j => g j)).trans ?_
    rw [← Finset.sum_subtype (active c) (fun _ => Iff.rfl) g]
    apply Finset.sum_subset (subset_univ _)
    intro j _ hj
    simp only [active,mem_filter,Finset.mem_univ,true_and,not_not] at hj
    simp [g,hj]
  have nz (j) : v j ≠ 0 := (mem_filter.mp (e j).property).2
  refine (Set.encard_le_encard sub).trans ((bound mono nz ha a).trans ?_)
  rw [ENat.coe_le_coe,size,Nat.succ_sub_one]
  apply Nat.choose_le_choose
  unfold budget
  apply Nat.div_le_div_right
  exact (card_filter_le _ _).trans (by simp)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Phase
