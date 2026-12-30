import Mathlib.Analysis.Complex.Polynomial.Basic
import Max.Hypotheses.PolyMax.ComplexRoots.Jacobian
import Max.Hypotheses.Electrostatics.ComplexProjection

/-! # Projecting a finite list of simple complex roots

Separation is certified by one fixed unequal coordinate for each
pair. The chosen coordinates may depend on the initial fiber. -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics
open scoped Classical

private theorem project {σ ρ κ : Type} [Finite σ] [Fintype κ] (a : σ)
    {f : ρ → Vec σ → ℂ} {g : κ → Vec σ → ℂ}
    (hf : ∀ i, CPoly (f i)) (hg : ∀ i, CPoly (g i)) :
    let T := {t | ∃ z : Vec σ, (∀ i, f i z = 0) ∧ (∀ i, g i z ≠ 0) ∧ z a = t}
    T.Infinite → Tᶜ.Finite := by
  intro T
  choose P hP using fun i => (hf i).realize
  obtain ⟨D,hD⟩ := (CPoly.prod Finset.univ (fun i _ => hg i)).realize
  have eq : T = ComplexProjection.values (range P) D (MvPolynomial.X a) := by
    ext t
    simp only [T,ComplexProjection.values,mem_setOf_eq,Set.forall_mem_range,hP,hD,
      Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,MvPolynomial.eval_X]
  rw [eq]
  exact ComplexProjection.cofinite

variable {ι J : Type} {F : ℂ → Vec ι → Vec ι}

abbrev Pairs (J : Type) := {p : J × J // p.1 ≠ p.2}

/-- A selected coordinate separates each pair of roots. -/
def Separates (c : Pairs J → ι) (z : J → Vec ι) : Prop :=
  ∀ p, z p.val.1 (c p) ≠ z p.val.2 (c p)

theorem Separates.injective {c : Pairs J → ι} {z : J → Vec ι}
    (h : Separates c z) : Function.Injective z := by
  intro i j eq
  exact by_contra fun ne => h ⟨(i,j),ne⟩ (congrFun eq _)

theorem separates_of_injective {z : J → Vec ι} (inj : Function.Injective z) :
    ∃ c, Separates c z := by
  have h (p : Pairs J) : ∃ i, z p.val.1 i ≠ z p.val.2 i := by
    by_contra! same
    exact p.property (inj (funext same))
  exact Classical.axiomOfChoice h

theorem Pencil.projection [Fintype ι] [Fintype J] (h : Pencil F) (c : Pairs J → ι) :
    let T := {t | ∃ z : J → Vec ι, Separates c z ∧ ∀ j, Simple (F t) (z j)}
    T.Infinite → Tᶜ.Finite := by
  intro T
  let E := Option (J × ι)
  let pts := fun z : Vec E => fun j i => z (some (j,i))
  let f (w : J × ι) (z : Vec E) := F (z none) (pts z w.1) w.2
  let g : J ⊕ Pairs J → Vec E → ℂ :=
    Sum.elim (fun j z => jacobian F (z none) (pts z j))
      (fun r z => pts z r.val.1 (c r) - pts z r.val.2 (c r))
  have hf (w) : CPoly (f w) :=
    h.substitute (CPoly.coord none) (x := fun z => pts z w.1) (fun _ => CPoly.coord _) _
  have hg (w) : CPoly (g w) := by
    cases w with
    | inl j =>
      apply h.jac.comp (v := fun z : Vec E => join (z none) (pts z j))
      rintro (_|i) <;> exact CPoly.coord _
    | inr r => exact (CPoly.coord _).sub (CPoly.coord _)
  have eq : T = {t | ∃ z : Vec E, (∀ i, f i z = 0) ∧ (∀ i, g i z ≠ 0) ∧ z none = t} := by
    ext t
    constructor
    · rintro ⟨w,sep,sol⟩
      refine ⟨join t (fun x : J × ι => w x.1 x.2),fun x => congrFun (sol x.1).root x.2,?_,rfl⟩
      rintro (j|r)
      · exact (jacobian_ne t (w j)).mpr (sol j).regular
      exact sub_ne_zero.mpr (sep r)
    rintro ⟨z,roots,good,rfl⟩
    exact ⟨pts z,fun r => sub_ne_zero.mp (good (.inr r)),fun j =>
      ⟨funext fun i => roots (j,i),(jacobian_ne _ _).mp (good (.inl j))⟩⟩
  rw [eq]
  exact project none hf hg

end
end Max.Hypotheses.PolyMax.ComplexRoots
