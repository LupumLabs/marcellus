import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageInitial
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Pair opposite starts inside actual connected sets of equilibria

Suppose an affine transfer leaves neither lateral boundary zeros
nor final zeros in a compact pole-free cylinder. All initial roots
there can be matched, in opposite determinant signs, inside compact
connected parts of the true zero set. Intermediate singularities,
turns and births are unrestricted. Nothing here asserts that two
matched starts have the same first stop.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCage

open Electrostatics Set JointMixedCageTrack JointMixedCageInitial JointMixedCageBalance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {b : ℝ} {K : Set Space}

theorem pair (cp : IsCompact K) (bp : 0 < b) (h : Guard p q Q K b)
    (reg : regular p q K) :
    ∃ (k : ℕ) (f g : Fin k → Space),
      (roots p q K).encard = ↑(2*k : ℕ) ∧ Function.Injective f ∧ Function.Injective g ∧
      ∀ a, f a ∈ roots p q K ∧ g a ∈ roots p q K ∧
        0 < det p q (f a) ∧ det p q (g a) < 0 ∧
        ∃ C ⊆ track p q Q K b, IsCompact C ∧ IsConnected C ∧
          ((0:ℝ),f a) ∈ C ∧ ((0:ℝ),g a) ∈ C := by
  letI := (JointMixedCageInitial.finite cp bp h reg).fintype
  haveI := isCompact_iff_compactSpace.mp (JointMixedCageTrack.compact cp h)
  obtain ⟨k,a,c,num,fa,fc,joined⟩ := match_all (balance cp bp h reg)
    (fun i => (det_ne_iff_bijective _).mpr (reg _ i.property.1 i.property.2).2)
  refine ⟨k,fun l => (a l).val,fun l => (c l).val,?_,
    Subtype.val_injective.comp fa,Subtype.val_injective.comp fc,fun l => ?_⟩
  · rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card,num]
  obtain ⟨pos,neg,con⟩ := joined l
  refine ⟨(a l).property,(c l).property,pos,neg,
    Subtype.val '' connectedComponent (start Q bp (a l)),?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨start Q bp (a l),mem_connectedComponent,rfl⟩,⟨start Q bp (c l),con,rfl⟩⟩
  rintro _ ⟨z,_,rfl⟩
  exact z.property

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCage
