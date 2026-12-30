import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

/-! # Weighted counts of distinct physical positions on each bearing

The weights are nonnegative and may depend on the entire point. The
identity also holds on exceptional infinite fibers. A point contributes
once for each observation set containing it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWeight

open Electrostatics RaySurface RayIntegral RayAtlas RayAngle RayPartition
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {V : ι → Set Space}

def weighted (S : Set Space) (g : Space → Plane) (a : Plane) (w : Space → ℝ≥0∞) :=
  ∑' y : ↥(S ∩ g ⁻¹' {a}), w y

def overlap (T : Finset ι) (V : ι → Set Space) (y : Space) :=
  (T.filter (fun i => y ∈ V i)).card

theorem one (S : Set Space) (g : Space → Plane) (a : Plane) :
    weighted S g a (fun _ => 1) = number S g a :=
  ENNReal.tsum_set_one (S ∩ g ⁻¹' {a})

theorem mono {w v : Space → ℝ≥0∞} (g : Space → Plane) (a : Plane)
    (le : ∀ y ∈ S, w y ≤ v y) : weighted S g a w ≤ weighted S g a v :=
  ENNReal.tsum_le_tsum fun y => le _ y.property.1

theorem const (S : Set Space) (g : Space → Plane) (a : Plane) (b : ℝ≥0∞) :
    weighted S g a (fun _ => b) = b * number S g a :=
  (ENNReal.tsum_set_const (S ∩ g ⁻¹' {a}) b).trans (mul_comm ..)

theorem indicator (g : Space → Plane) (a : Plane) {U : Set Space} (sub : U ⊆ S) :
    weighted S g a (U.indicator fun _ => 1) = number U g a := by
  rw [weighted,number,← ENNReal.tsum_set_one,tsum_subtype,
    tsum_subtype (U ∩ g ⁻¹' {a}) (fun _ : Space => (1:ℝ≥0∞))]
  apply tsum_congr
  intro x
  by_cases h : x ∈ U
  · simp [Set.indicator,h,sub h]
  simp [Set.indicator,h]

theorem sum (T : Finset ι) (g : Space → Plane) (a : Plane)
    (sub : ∀ i ∈ T, V i ⊆ S) :
    weighted S g a (fun y => overlap T V y) = ∑ i ∈ T, number (V i) g a := by
  induction T using Finset.induction_on with
  | empty => simp [weighted,overlap]
  | @insert i T hi ih =>
    have val : (fun y => (overlap (insert i T) V y : ℝ≥0∞)) =
        fun y => (V i).indicator (fun _ => (1:ℝ≥0∞)) y + (overlap T V y : ℝ≥0∞) := by
      ext y
      by_cases hy : y ∈ V i <;>
        simp [overlap,Finset.filter_insert,hy,hi,Set.indicator,add_comm]
    rw [val,Finset.sum_insert hi,← ih (fun j hj => sub j (Finset.mem_insert_of_mem hj)),
      ← indicator g a (sub i (Finset.mem_insert_self ..))]
    exact ENNReal.tsum_add

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWeight
