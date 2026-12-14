import Navier.PoloidalCompleteWork.TensorScalars

/-! Exact serial indexing of all441 ordered products for a3-by7 polynomial.
These are general finite identities; actual source calls are separate leaves. -/
namespace Navier.PoloidalCompleteWork.MomentIndex
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
open scoped BigOperators
set_option autoImplicit false
noncomputable section

def momentTerm (p : Polynomial) (index : Fin 441) : ℝ :=
  let positions := orderedPairIndex index
  p positions.1.1 positions.1.2*p positions.2.1 positions.2.2*
    (momentWeight positions.1 positions.2:ℝ)

def pairTerm (p : Polynomial) (index : ℕ) : ℝ :=
  if inside : index < 441 then momentTerm p ⟨index,inside⟩ else 0

def momentPrefix (p : Polynomial) (count : ℕ) : ℝ :=
  ∑ index ∈ Finset.range count,pairTerm p index

theorem prefix_zero (p : Polynomial) : momentPrefix p 0=0 := by
  simp [momentPrefix]
theorem prefix_step (p : Polynomial) (index : ℕ) :
    momentPrefix p (index+1)=momentPrefix p index+pairTerm p index := by
  exact Finset.sum_range_succ _ _
theorem prefix_complete (p : Polynomial) : momentPrefix p 441=scaledSquareMoment p := by
  calc
    momentPrefix p 441=∑ index,momentTerm p index :=
      (Finset.sum_fin_eq_sum_range (momentTerm p)).symm
    _=scaledSquareMoment p := (scaledSquareMoment_flat p).symm

theorem last_pair_retained (p : Polynomial) :
    momentTerm p ⟨440,by decide⟩=p 2 6*p 2 6*332640 := by
  have positions : orderedPairIndex ⟨440,by decide⟩=(((2:Fin 3),(6:Fin 7)),((2:Fin 3),(6:Fin 7))) := by
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [momentTerm,positions]
  norm_num [momentWeight,momentDivisor,momentLCM]

end
end Navier.PoloidalCompleteWork.MomentIndex
