import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull

/-! # Interpolation constraints from earlier physical observations

At any finite set of points retain every test in the chosen linear
space vanishing there. A new point outside their common zero set
strictly lowers the remaining dimension. The choice of a particular
test can be deferred until after the observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpan

open Electrostatics Set Module JointCurve JointNull

set_option autoImplicit false
noncomputable section

open scoped Classical

abbrev Tests := Submodule ℝ (Space → ℝ)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Finset Space} {x : Space} {E : Tests}

def free (E : Tests) (S : Finset Space) : Submodule ℝ E where
  carrier := {f | ∀ y ∈ S, f.val y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg y hy => by
    change f.val y + g.val y = 0
    rw [hf _ hy,hg _ hy,add_zero]
  smul_mem' := fun a f hf y hy => by
    change a * f.val y = 0
    rw [hf _ hy,mul_zero]

def zeros (E : Tests) (S : Finset Space) :=
  {x | ∀ f : E, f ∈ free E S → f.val x = 0}

def room (E : Tests) (S : Finset Space) := finrank ℝ (free E S)

theorem anti (E : Tests) (sub : S ⊆ T) : free E T ≤ free E S :=
  fun _ h y hy => h y (sub hy)

theorem mono (E : Tests) (sub : S ⊆ T) : zeros E S ⊆ zeros E T :=
  fun _ h f hf => h f (anti E sub hf)

theorem measured (h : x ∈ zeros E S) {f : Space → ℝ} (hf : f ∈ E)
    (zero : ∀ y ∈ S, f y = 0) : f x = 0 :=
  h ⟨f,hf⟩ zero

theorem loss [FiniteDimensional ℝ E] (h : x ∉ zeros E S) :
    room E (insert x S) + 1 ≤ room E S := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (anti _ (Finset.subset_insert ..)) ?_
  intro le
  apply h
  exact fun _ hf => le hf x (Finset.mem_insert_self ..)

theorem start [FiniteDimensional ℝ E] (E' : Finset Space) :
    room E E' ≤ finrank ℝ E := Submodule.finrank_le _

def ban (p : Fin n → Space) (q : Fin n → ℝ) (F : ℕ → Tests) (T : Finset Space) :=
  ⋃ d : ℕ, ⋃ S : T.powerset, ⋃ (_ : Absent p q (zeros (F d) S)), zeros (F d) S

theorem negligible (p : Fin n → Space) (q : Fin n → ℝ) (F : ℕ → Tests) (T : Finset Space) :
    Absent p q (ban p q F T) :=
  JointCurve.union fun d => JointCurve.union fun S => by
    by_cases ok : Absent p q (zeros (F d) S)
    · exact JointCurve.mono ok (iUnion_subset fun _ => Subset.rfl)
    filter_upwards with a _ _ _ mem
    exact ok (mem_iUnion.mp mem).choose

theorem escape {F : ℕ → Tests} {d : ℕ} (out : x ∉ ban p q F T)
    (sub : S ⊆ T) (null : Absent p q (zeros (F d) S)) : x ∉ zeros (F d) S :=
  fun hx => out (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨⟨S,Finset.mem_powerset.mpr sub⟩,
    mem_iUnion.mpr ⟨null,hx⟩⟩⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpan
