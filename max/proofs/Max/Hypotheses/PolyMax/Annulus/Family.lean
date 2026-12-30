import Max.Hypotheses.PolyMax.Annulus.Lift
import Max.Hypotheses.PolyMax.Annulus.Signs
import Max.Hypotheses.PolyMax.ComplexRoots.Basic

/-! # Polynomial variation of the strengths in the square lift -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots

namespace Lift

variable {n : ℕ}

/-- Polynomial strengths and coordinates give polynomial lift equations. -/
theorem substitute {ι : Type} (p : Fin n → Space)
    (a : Vec ι → Fin n → ℂ) (z : Vec ι → Point n)
    (ha : ∀ i, CPoly (fun w => a w i)) (hz : ∀ j, CPoly (fun w => z w j)) (j : Coord n) :
    CPoly (fun w => system p (a w) (z w) j) := by
  cases j with
  | inl j =>
    simp only [system,Sum.elim_inl]
    exact CPoly.sum _ fun i _ =>
      ((ha i).mul ((hz (.inr i)).pow 3)).mul ((hz (.inl j)).sub (CPoly.const _))
  | inr i =>
    simp only [system,Sum.elim_inr,quad,Function.comp_apply]
    exact (((hz (.inr i)).pow 2).mul (CPoly.sum _ fun j _ =>
      ((hz (.inl j)).sub (CPoly.const _)).pow 2)).sub (CPoly.const 1)

theorem polynomial (p : Fin n → Space) (a : Fin n → ℂ) (i : Coord n) :
    CPoly (fun z => system p a z i) :=
  substitute p (fun _ => a) id (fun _ => CPoly.const _) CPoly.coord i

theorem line (p : Fin n → Space) (a b : Fin n → ℂ) :
    Pencil (fun t => system p (a + t • b)) := by
  exact substitute p (fun w : Vec (Option (Coord n)) => a + w none • b)
    (fun w => w ∘ some) (fun i => (CPoly.const (a i)).add
      ((CPoly.coord none).mul (CPoly.const (b i)))) (fun j => CPoly.coord (some j))

theorem vary (p : Fin n → Space) (a : Fin n → ℂ) (i : Fin n) :
    Pencil (fun t => system p (slice a i t)) := by
  refine substitute p (fun w : Vec (Option (Coord n)) => slice a i (w none))
    (fun w => w ∘ some) ?_ (fun j => CPoly.coord (some j))
  intro j
  by_cases e : j = i
  · subst j; simp only [slice,Function.update_self]
    exact (CPoly.const _).mul (CPoly.coord _)
  simp only [slice,Function.update_of_ne e]
  exact CPoly.const _

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
