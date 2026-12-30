import Max.Hypotheses.PolyMax.Sheet
import Max.Hypotheses.PolyMax.Sheet.Selective.Example

/-! # Exact concentration in two observation regions

The signed-sheet total concerns the whole physical space. On two reciprocal
regions, a cubic count can belong entirely to a chosen sign pattern and its
global reversal. The same fixed sites work for arbitrarily small inner radii.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Realization Finset

set_option autoImplicit false
noncomputable section

variable {N D : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {r b : ℝ}

/-- Isolated equilibria inside the small ball or outside the reciprocal ball. -/
def windowCount (p : Fin N → Space) (q : Fin N → ℝ) (r : ℝ) :=
  (isolatedLocus p q ∩ {x | ‖x‖ < r ∨ r⁻¹ < ‖x‖}).ncard

theorem windowCount_lower (pos : 0 < r) (small : r < 1)
    (left : Cluster p q D {x | 0 < ‖x‖ ∧ ‖x‖ < r})
    (right : Cluster p q D {x | r⁻¹ < ‖x‖}) : 2 * clusterSize D ≤ windowCount p q r := by
  obtain ⟨x,xi,hx,_⟩ := left
  obtain ⟨y,yi,hy,_⟩ := right
  have gap := small.trans ((one_lt_inv₀ pos).mpr small)
  have disj : Disjoint (Set.range x) (Set.range y) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    have h : r⁻¹ < ‖x i‖ := eq ▸ (hy j).1
    exact h.not_ge (((hx i).1.2).trans gap).le
  have iso {u : Space} (reg : Nondegenerate p q u) : u ∈ isolatedLocus p q :=
    ⟨reg.1,reg.isolated.mono fun _ h e => h e.2⟩
  have sub : Set.range x ∪ Set.range y ⊆ isolatedLocus p q ∩ {z | ‖z‖ < r ∨ r⁻¹ < ‖z‖} :=
    Set.union_subset (Set.range_subset_iff.mpr fun i => ⟨iso (hx i).2,Or.inl (hx i).1.2⟩)
      (Set.range_subset_iff.mpr fun i => ⟨iso (hy i).2,Or.inr (hy i).1⟩)
  simpa only [windowCount,Set.ncard_union_eq disj,Set.ncard_range_of_injective xi,
    Set.ncard_range_of_injective yi,Nat.card_fin,two_mul] using
    Set.ncard_le_ncard sub ((isolated_equilibria_finite p q).1.inter_of_left _)

theorem windowCount_zero (bound : ∀ x, Equilibrium p q x → r ≤ ‖x‖ ∧ ‖x‖ ≤ r⁻¹) :
    windowCount p q r = 0 := by
  have empty : isolatedLocus p q ∩ {x | ‖x‖ < r ∨ r⁻¹ < ‖x‖} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨lo,hi⟩ := bound x hx.1.1
    exact hx.2.elim lo.not_gt hi.not_gt
  rw [windowCount,empty,Set.ncard_empty]

/-- On these fixed sites the sum over all signings in the two windows
equals exactly twice the count on the selected signing. All strengths are
rational. Every equilibrium of every signing is regular, also outside the
windows. No concentration claim for the full-space count is made here. -/
theorem selective_count (hd : 3 ≤ D) (size : 4*D+2 ≤ N) (cap : b < 1) :
    ∃ p : Fin N → Space, RationalSites p ∧ (∀ i, b < p i 1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        ∃ q : Fin N → ℝ, RegularWeights p q ∧
          (∀ s : Signs N, RegularWeights p (charges q s)) ∧
          2 * clusterSize D ≤ windowCount p q r ∧
          (∀ s : Signs N, Selective.Mixed s → windowCount p (charges q s) r = 0) ∧
          (∑ s : Signs N, windowCount p (charges q s) r) = 2 * windowCount p q r := by
  classical
  obtain ⟨p,sites,high,_,ε,pos,lt,all⟩ := selective_example hd size cap
  refine ⟨p,sites,high,ε,pos,lt,fun r hr le => ?_⟩
  obtain ⟨q,reg,each,left,right,bound⟩ := all r hr
  rw [min_eq_left le] at left right
  have zero (s : Signs N) (hs : Selective.Mixed s) : windowCount p (charges q s) r = 0 :=
    windowCount_zero fun x hx => ⟨le.trans (bound s hs x hx).1,
      (bound s hs x hx).2.trans ((inv_le_inv₀ pos hr).mpr le)⟩
  refine ⟨q,reg,each,windowCount_lower hr (le.trans_lt lt) left right,zero,?_⟩
  let plus : Signs N := fun _ => true
  let minus : Signs N := fun _ => false
  have ne : plus ≠ minus := fun eq => (by decide : true ≠ false)
    (congrFun eq ⟨0,by omega⟩)
  have hp : charges q plus = q := by ext; simp [charges,polarity,plus]
  have hm : charges q minus = -q := by ext; simp [charges,polarity,minus]
  rw [← sum_subset (subset_univ ({plus,minus} : Finset (Signs N))) (by
    intro s _ h
    apply zero
    rintro ⟨c,same⟩
    apply h
    cases c
    · exact mem_insert_of_mem (mem_singleton.mpr (funext same))
    · exact mem_insert.mpr (Or.inl (funext same)))]
  rw [sum_pair ne,hp,hm,two_mul]
  simp only [windowCount,reverse_eq]

end
end Max.Hypotheses.PolyMax.Sheet
