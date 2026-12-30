import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSmall
import Max.Hypotheses.PolyMax.Splitting.Strength

/-! # Merging coincident labels and restoring their perturbed strengths

Adding the charges above each distinct location preserves the entire
field including its totalized values at sites. A change of the merged
strengths lifts continuously by changing one label per location.
The excluded set of sites is unchanged, including zero-charge labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMerge

open Electrostatics Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin k → Space} {q : Fin n → ℝ} {f : Fin n → Fin k}

theorem factor (z : Fin n → Space) :
    ∃ (k : ℕ) (p : Fin k → Space) (f : Fin n → Fin k),
      Function.Injective p ∧ Function.Surjective f ∧ z = p ∘ f := by
  classical
  let e := Fintype.equivFin (range z)
  refine ⟨_,Subtype.val ∘ e.symm,e ∘ rangeFactorization z,
    Subtype.val_injective.comp e.symm.injective,e.surjective.comp rangeFactorization_surjective,?_⟩
  funext i
  simp

def merge (f : Fin n → Fin k) (q : Fin n → ℝ) (j : Fin k) :=
  ∑ i : Fin n with f i = j, q i

theorem sum (f : Fin n → Fin k) (q : Fin n → ℝ) :
    ∑ i, merge f q i = ∑ i, q i :=
  Finset.sum_fiberwise Finset.univ f q

theorem same (p : Fin k → Space) (f : Fin n → Fin k) (q : Fin n → ℝ) :
    field p (merge f q) = field (p ∘ f) q := by
  funext x
  rw [field,field,← Finset.sum_fiberwise Finset.univ f]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight,merge,Finset.sum_div,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [weight,Function.comp_apply,(Finset.mem_filter.mp hi).2]

theorem roots (s : Function.Surjective f) (p : Fin k → Space) (q : Fin n → ℝ) (x : Space) :
    Equilibrium (p ∘ f) q x ↔ Equilibrium p (merge f q) x := by
  rw [Equilibrium,Equilibrium,same]
  constructor
  · rintro ⟨h,r⟩
    refine ⟨fun i => ?_,r⟩
    obtain ⟨j,rfl⟩ := s i
    exact h j
  exact fun h => ⟨fun i => h.1 (f i),h.2⟩

theorem isolated (s : Function.Surjective f) (p : Fin k → Space) (q : Fin n → ℝ) :
    isolatedLocus (p ∘ f) q = isolatedLocus p (merge f q) := by
  ext x
  simp only [isolatedLocus,mem_setOf_eq,roots s]

theorem regular (s : Function.Surjective f) (p : Fin k → Space) (q : Fin n → ℝ) (x : Space) :
    Nondegenerate (p ∘ f) q x ↔ Nondegenerate p (merge f q) x := by
  rw [Nondegenerate,Nondegenerate,roots s,same]

theorem restore (s : Function.Surjective f) (q : Fin n → ℝ) :
    ∃ g : (Fin k → ℝ) → Fin n → ℝ, Continuous g ∧ g (merge f q) = q ∧
      ∀ t, merge f (g t) = t := by
  obtain ⟨e,sec⟩ := s.hasRightInverse
  let g (t : Fin k → ℝ) (i : Fin n) :=
    q i + if e (f i) = i then t (f i) - merge f q (f i) else 0
  refine ⟨g,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    by_cases h : e (f i) = i <;> simp only [g,h,ite_true,ite_false] <;> fun_prop
  · funext i
    simp [g]
  intro t
  funext j
  rw [merge]
  simp only [g,Finset.sum_add_distrib]
  rw [show (∑ i : Fin n with f i = j, q i) = merge f q j from rfl,
    Finset.sum_eq_single_of_mem (e j) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,sec j⟩)]
  · rw [sec,if_pos rfl]
    exact add_sub_cancel _ _
  intro i hi ne
  rw [(Finset.mem_filter.mp hi).2,if_neg ne.symm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMerge
