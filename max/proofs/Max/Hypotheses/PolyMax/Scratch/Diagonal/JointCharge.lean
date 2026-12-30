import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpan

/-! # One independent constraint per selected direction

In each direction we can select any one of the retained observations.
Both these selections and an initial subset of the base samples can
be chosen after all directions. The induction never charges twice for
two positions from the same direction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCharge

open Electrostatics Set Module JointCurve JointNull JointSpan

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I J : Finset κ} {V U B S : Finset Space} {g : κ → Space → Space} {F : ℕ → Tests}

def pool (B : Finset Space) (I : Finset κ) (U : Finset Space) (g : κ → Space → Space) :=
  B ∪ I.biUnion fun j => U.image (g j)

def Charged (p : Fin n → Space) (q : Fin n → ℝ) (F : ℕ → Tests)
    (B : Finset Space) (I : Finset κ) (U : Finset Space) (g : κ → Space → Space) : Prop :=
  ∀ d, ∀ S ⊆ B, ∀ J ⊆ I, ∀ z : κ → Space, (∀ j ∈ J, z j ∈ U.image (g j)) →
    Absent p q (zeros (F d) (S ∪ J.image z)) →
    J.card + room (F d) (S ∪ J.image z) ≤ room (F d) S

theorem empty (p : Fin n → Space) (q : Fin n → ℝ) (F : ℕ → Tests)
    (B U : Finset Space) (g : κ → Space → Space) : Charged p q F B ∅ U g := by
  intro d S _ J sub z _ _
  have eq : J = ∅ := Finset.eq_empty_of_forall_notMem fun j h => Finset.notMem_empty _ (sub h)
  simp [eq]

theorem restrict (h : Charged p q F B I U g) (sub : V ⊆ U) : Charged p q F B I V g :=
  fun d S hs J hj z hits => h d S hs J hj z fun j mem =>
    Finset.image_subset_image sub (hits j mem)

theorem extend (fd : ∀ d, FiniteDimensional ℝ (F d)) (h : Charged p q F B I U g)
    {j : κ} {f : Space → Space}
    (miss : ∀ y ∈ U.image f, y ∉ ban p q F (pool B I U g)) :
    Charged p q F B (insert j I) U (Function.update g j f) := by
  intro d S hs J hj z hits null
  have old (k) (hk : k ∈ J) (ne : k ≠ j) : k ∈ I ∧ z k ∈ U.image (g k) := by
    refine ⟨(Finset.mem_insert.mp (hj hk)).resolve_left ne,?_⟩
    simpa only [Function.update_of_ne ne] using hits k hk
  by_cases mem : j ∈ J
  · have sub : J.erase j ⊆ I :=
      fun k hk => (old k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1).1
    have obs (k) (hk : k ∈ J.erase j) : z k ∈ U.image (g k) :=
      (old k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1).2
    let T := S ∪ (J.erase j).image z
    have eq : S ∪ J.image z = insert (z j) T := by
      rw [show J.image z = insert (z j) ((J.erase j).image z) by
        rw [← Finset.image_insert,Finset.insert_erase mem],Finset.union_insert]
    rw [eq] at null ⊢
    have small := JointCurve.mono null (JointSpan.mono (F d) (Finset.subset_insert (z j) T))
    have inside : T ⊆ pool B I U g := by
      apply Finset.union_subset_union hs
      intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨k,sub hk,obs k hk⟩
    have fresh := miss (z j) (by simpa only [Function.update_self] using hits j mem)
    letI := fd d
    have drop := JointSpan.loss (escape fresh inside small)
    have len := h d S hs _ sub z obs small
    change (J.erase j).card + room (F d) T ≤ room (F d) S at len
    have num := Finset.card_erase_add_one mem
    omega
  have ne (k) (hk : k ∈ J) : k ≠ j := fun e => mem (e ▸ hk)
  have sub : J ⊆ I := fun k hk => (old k hk (ne k hk)).1
  exact h d S hs J sub z (fun k hk => (old k hk (ne k hk)).2) null

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCharge
