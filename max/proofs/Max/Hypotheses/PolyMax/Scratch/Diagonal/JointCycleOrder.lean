import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCut

/-! # List the short cycles first

Only the successor permutation changes. The edges, both physical
ends of each edge, and the set of omitted edges all stay fixed.
Fix every loop. Among the remaining edges match opposite directions
in pairs until no two long cycles have such an exchange available,
including two places in the same long cycle.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleOrder

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {E V : Type*} {s t : E → V} {a b x : E}

def Runs (s t : E → V) (f : Equiv.Perm E) := ∀ a, s (f a) = t a

structure Short (s t : E → V) (f : Equiv.Perm E) : Prop where
  runs : Runs s t f
  loop : ∀ a, s a = t a → f a = a
  pair : ∀ a b, s b = t a → s a = t b → f (f a) = a ∨ f (f b) = b

def send (f : Equiv.Perm E) (a b : E) := f.trans (Equiv.swap (f a) b)

theorem sent (f : Equiv.Perm E) (a b : E) : send f a b a = b := Equiv.swap_apply_left ..

theorem same (f : Equiv.Perm E) (ha : x ≠ a) (hb : f x ≠ b) : send f a b x = f x :=
  Equiv.swap_apply_of_ne_of_ne (f.injective.ne ha) hb

theorem runs {f : Equiv.Perm E} (ok : Runs s t f) (eq : s b = t a) :
    Runs s t (send f a b) := by
  intro y
  by_cases ya : y = a
  · subst y
    rw [sent,eq]
  by_cases yb : f y = b
  · rw [send,Equiv.trans_apply,yb,Equiv.swap_apply_right,ok a,← eq,← yb,ok]
  rw [same f ya yb,ok]

variable [Fintype E]

theorem fix (s t : E → V) (given : ∃ f, Runs s t f) :
    ∃ f, Runs s t f ∧ ∀ a, s a = t a → f a = a := by
  let A := univ.filter (Runs s t)
  let D := fun f : Equiv.Perm E => univ.filter (fun a => f a = a)
  obtain ⟨u,hu⟩ := given
  obtain ⟨f,hf,best⟩ := A.exists_max_image (fun f => (D f).card) ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have ok := (mem_filter.mp hf).2
  refine ⟨f,ok,?_⟩
  intro a eq
  by_contra bad
  have sub : D f ⊆ D (send f a a) := by
    intro x hx
    have e := (mem_filter.mp hx).2
    have ne : x ≠ a := by rintro rfl; exact bad e
    exact mem_filter.mpr ⟨mem_univ _,(same f ne (e.trans_ne ne)).trans e⟩
  have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨a,mem_filter.mpr ⟨mem_univ _,sent ..⟩,fun h => bad (mem_filter.mp h).2⟩)
  exact lt.not_ge (best _ (mem_filter.mpr ⟨mem_univ _,runs ok eq⟩))

theorem normalize (s t : E → V) (given : ∃ f, Runs s t f) : ∃ f, Short s t f := by
  let A := univ.filter fun f => Runs s t f ∧ ∀ a, s a = t a → f a = a
  let D := fun f : Equiv.Perm E => univ.filter (fun a => f (f a) = a)
  obtain ⟨u,hu⟩ := fix s t given
  obtain ⟨f,hf,best⟩ := A.exists_max_image (fun f => (D f).card) ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨_,ok,loops⟩ := mem_filter.mp hf
  refine ⟨f,ok,loops,?_⟩
  intro a b ab ba
  by_contra! bad
  have ne : a ≠ b := by
    rintro rfl
    exact bad.1 (by rw [loops _ ab,loops _ ab])
  let g := send f a b
  let h := send g b a
  have run : Runs s t h := runs (runs ok ab) ba
  have hg : g a = b := sent ..
  have hh : h a = b := (same g ne (hg.trans_ne ne.symm)).trans hg
  have stay (x) (hx : f (f x) = x) : h x = f x := by
    have notA : x ≠ a := by rintro rfl; exact bad.1 hx
    have notB : x ≠ b := by rintro rfl; exact bad.2 hx
    have twice : f (f (f x)) = f x := congrArg f hx
    have ua : f x ≠ a := by intro e; exact bad.1 (e ▸ twice)
    have ub : f x ≠ b := by intro e; exact bad.2 (e ▸ twice)
    have stay : g x = f x := same f notA ub
    exact (same g notB (stay.trans_ne ua)).trans stay
  have mem : h ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,run,fun x eq => ?_⟩
    have e := loops x eq
    exact (stay x (by rw [e,e])).trans e
  have sub : D f ⊆ D h := by
    intro x hx
    have e := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [stay x e,stay _ (congrArg f e),e]⟩
  have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [hh]; exact sent ..⟩,fun z => bad.1 (mem_filter.mp z).2⟩)
  exact lt.not_ge (best h mem)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleOrder
