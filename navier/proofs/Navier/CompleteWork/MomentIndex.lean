import Navier.Semantics.FreeSurfaceTriadScalingMoments

/-! Exact serial indexing of every signed ordered moment product. The source's
225 slots are the complete3-by5-by3-by5 product, with no omitted cross term.
This is the finite integer boundary; source calls and capacities are separate. -/
namespace Navier.CompleteWork.MomentIndex

open scoped BigOperators
open Navier.Semantics
set_option autoImplicit false

def pairChart : Fin 225 ≃ ((Fin 3 × Fin 5) × (Fin 3 × Fin 5)) :=
  (finProdFinEquiv : Fin 15 × Fin 15 ≃ Fin 225).symm.trans
    (Equiv.prodCongr
      (finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm
      (finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm)

theorem pairChart_values (index : Fin 225) :
    (pairChart index).1.1.val=(index.val/15)/5 ∧
    (pairChart index).1.2.val=(index.val/15)%5 ∧
    (pairChart index).2.1.val=(index.val%15)/5 ∧
    (pairChart index).2.2.val=(index.val%15)%5 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def momentTerm (p : FreeSurfaceTriadScaling.Polynomial) (index : Fin 225) : ℤ :=
  let positions := pairChart index
  p positions.1.1 positions.1.2*p positions.2.1 positions.2.2*
    (151200/FreeSurfaceTriadScaling.momentDenominator
      positions.1.1 positions.1.2 positions.2.1 positions.2.2:ℕ)

theorem last_pair_retained (p : FreeSurfaceTriadScaling.Polynomial) :
    momentTerm p ⟨224,by decide⟩=p 2 4*p 2 4*(3360:ℤ) := by
  rfl

theorem squareMomentNum_eq_sum_pairs (p : FreeSurfaceTriadScaling.Polynomial) :
    FreeSurfaceTriadScaling.squareMomentNum p=∑ index,momentTerm p index := by
  symm
  let term : ((Fin 3 × Fin 5) × (Fin 3 × Fin 5)) → ℤ := fun positions =>
    p positions.1.1 positions.1.2*p positions.2.1 positions.2.2*
      (151200/FreeSurfaceTriadScaling.momentDenominator
        positions.1.1 positions.1.2 positions.2.1 positions.2.2:ℕ)
  change (∑ index,term (pairChart index))=FreeSurfaceTriadScaling.squareMomentNum p
  rw [pairChart.sum_comp]
  simp only [term,Fintype.sum_prod_type]
  rfl

def pairTerm (p : FreeSurfaceTriadScaling.Polynomial) (index : ℕ) : ℤ :=
  if inside : index<225 then momentTerm p ⟨index,inside⟩ else 0

def momentPrefix (p : FreeSurfaceTriadScaling.Polynomial) (count : ℕ) : ℤ :=
  ∑ index∈Finset.range count,pairTerm p index

theorem momentPrefix_zero (p : FreeSurfaceTriadScaling.Polynomial) :
    momentPrefix p 0=0 := by
  simp only [momentPrefix,Finset.range_zero,Finset.sum_empty]

theorem momentPrefix_succ (p : FreeSurfaceTriadScaling.Polynomial) (index : ℕ) :
    momentPrefix p (index+1)=momentPrefix p index+pairTerm p index := by
  exact Finset.sum_range_succ _ _

theorem momentPrefix_complete (p : FreeSurfaceTriadScaling.Polynomial) :
    momentPrefix p 225=FreeSurfaceTriadScaling.squareMomentNum p := by
  calc
    momentPrefix p 225=∑ index,momentTerm p index := by
      exact (Finset.sum_fin_eq_sum_range (momentTerm p)).symm
    _=FreeSurfaceTriadScaling.squareMomentNum p := (squareMomentNum_eq_sum_pairs p).symm

end Navier.CompleteWork.MomentIndex
