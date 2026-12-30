import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial pencils of square systems over the complex numbers -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev Vec (ι : Type) := ι → ℂ

/-- A polynomial function. The constructors also serve for induction on
a formula when proving analytic and differential closure properties. -/
inductive CPoly {ι : Type} : (Vec ι → ℂ) → Prop where
  | const (c : ℂ) : CPoly (fun _ => c)
  | coord (i : ι) : CPoly (fun z => z i)
  | add {f g} : CPoly f → CPoly g → CPoly (fun z => f z + g z)
  | mul {f g} : CPoly f → CPoly g → CPoly (fun z => f z * g z)

variable {ι κ : Type} {f g : Vec ι → ℂ}

namespace CPoly

theorem neg (h : CPoly f) : CPoly (fun z => -f z) := by
  simpa using (const (-1)).mul h

theorem sub (h : CPoly f) (k : CPoly g) : CPoly (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : CPoly f) (n : ℕ) : CPoly (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using (const (ι := ι) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum (s : Finset κ) {u : κ → Vec ι → ℂ} (h : ∀ i ∈ s, CPoly (u i)) :
    CPoly (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ι := ι) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp (h : CPoly f) {v : Vec κ → Vec ι} (k : ∀ i, CPoly (fun z => v z i)) :
    CPoly (fun z => f (v z)) := by
  induction h with
  | const c => exact const c
  | coord i => exact k i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem realize (h : CPoly f) :
    ∃ p : MvPolynomial ι ℂ, ∀ z, MvPolynomial.eval z p = f z := by
  induction h with
  | const c => exact ⟨MvPolynomial.C c,fun _ => MvPolynomial.eval_C _⟩
  | coord i => exact ⟨MvPolynomial.X i,fun _ => MvPolynomial.eval_X _⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun z => by rw [map_add,hp,hq]⟩
  | mul _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p*q,fun z => by rw [map_mul,hp,hq]⟩

end CPoly

/-- A polynomial dependence on the parameter and all unknowns together. -/
def Pencil (F : ℂ → Vec ι → Vec ι) : Prop :=
  ∀ i, CPoly (fun z : Vec (Option ι) => F (z none) (z ∘ some) i)

structure Simple [Fintype ι] (F : Vec ι → Vec ι) (z : Vec ι) : Prop where
  root : F z = 0
  regular : Function.Injective (fderiv ℂ F z)

end
end Max.Hypotheses.PolyMax.ComplexRoots
