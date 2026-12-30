import Max.Hypotheses.PolyMax.Scratch.Diagonal.Slices

/-! # Choosing the cheaper leg in each block

A block costs the dimension of a family of one-index factors. A finite
sum costs at most the sum of block costs even if different blocks
choose different legs. For a budget fixed on each of the three legs,
a common family can be reused without paying again.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceAdd

open Finset Projector Tensor Slices

set_option autoImplicit false
noncomputable section


variable {I J : Type*} {r s : ℕ} {U V : Submodule ℝ (Euclid I)} {T S : Cube I}

theorem empty : Lines (⊥ : Submodule ℝ (Euclid I)) 0 := by
  intro _ _
  exact Submodule.zero_mem _

theorem join (h : Lines U T) (g : Lines V S) : Lines (U ⊔ V) (T+S) := by
  intro i j
  exact Submodule.add_mem_sup (h i j) (g i j)

theorem bound [Fintype I] (U V : Submodule ℝ (Euclid I)) :
    Module.finrank ℝ ↥(U ⊔ V) ≤ Module.finrank ℝ U + Module.finrank ℝ V := by
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V)

theorem zero : Has 0 (0 : Cube I) :=
  ⟨⊥,⊥,⊥,0,0,0,by simp,empty,empty,empty,by simp⟩

theorem mono (h : Has r T) (le : r ≤ s) : Has s T := by
  obtain ⟨U,V,W,A,B,C,cost,rest⟩ := h
  exact ⟨U,V,W,A,B,C,cost.trans le,rest⟩

theorem add [Fintype I] (h : Has r T) (g : Has s S) : Has (r+s) (T+S) := by
  obtain ⟨U,V,W,A,B,C,cost,a,b,c,rfl⟩ := h
  obtain ⟨X,Y,Z,D,E,F,price,d,e,f,rfl⟩ := g
  refine ⟨U ⊔ X,V ⊔ Y,W ⊔ Z,A+D,B+E,C+F,?_,join a d,join b e,join c f,?_⟩
  · have u := bound U X
    have v := bound V Y
    have w := bound W Z
    omega
  simp only [map_add]
  abel

theorem combine [Fintype I] (blocks : J → Cube I) (cost : J → ℕ) (s : Finset J)
    (h : ∀ j ∈ s, Has (cost j) (blocks j)) :
    Has (∑ j ∈ s, cost j) (∑ j ∈ s, blocks j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | @insert j s new ih =>
    rw [sum_insert new,sum_insert new]
    exact add (h j (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A common one-index family can have arbitrary coefficients on the other pair. -/
theorem family (u : Fin r → I → ℝ) (f : Fin r → I → I → ℝ) :
    Lines (space u) (fun i j k => ∑ a, f a i j * u a k) := by
  intro i j
  have e : WithLp.toLp 2 (fun k => ∑ a, f a i j * u a k) =
      ∑ a, f a i j • (WithLp.toLp 2 (u a) : Euclid I) := by
    ext k
    simp
  rw [e]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

theorem left (h : Lines U T) (cost : Module.finrank ℝ U ≤ r) : Has r (rotate T) :=
  ⟨U,⊥,⊥,T,0,0,by simpa using cost,h,empty,empty,by simp⟩

theorem middle (h : Lines U T) (cost : Module.finrank ℝ U ≤ r) : Has r (rotate (rotate T)) :=
  ⟨⊥,U,⊥,0,T,0,by simpa using cost,empty,h,empty,by simp⟩

theorem right (h : Lines U T) (cost : Module.finrank ℝ U ≤ r) : Has r T :=
  ⟨⊥,⊥,U,0,0,T,by simpa using cost,empty,empty,h,by simp⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceAdd
