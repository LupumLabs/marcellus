import Max.Hypotheses.PolyMax.ComplexRoots.Projection

/-! # Finite or cofinite occurrence of a singular complex root -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

open Electrostatics

variable {ι : Type} [Fintype ι] {F : ℂ → Vec ι → Vec ι}

/-- A square polynomial pencil has a finite or cofinite set of
parameters admitting a singular root. -/
theorem singular_cofinite (pol : Pencil F)
    (inf : {t | ∃ z, F t z = 0 ∧ ¬ Simple (F t) z}.Infinite) :
    ∀ᶠ t in cofinite, ∃ z, F t z = 0 ∧ ¬ Simple (F t) z := by
  classical
  choose P hp using fun i => (pol i).realize
  obtain ⟨J,hj⟩ := pol.jac.realize
  have eq : {t | ∃ z, F t z = 0 ∧ ¬ Simple (F t) z} =
      ComplexProjection.values (insert J (Set.range P)) 1 (MvPolynomial.X none) := by
    ext t
    simp only [ComplexProjection.values, Set.mem_setOf_eq, Set.forall_mem_insert,
      Set.forall_mem_range,hp,hj,map_one,MvPolynomial.eval_X]
    constructor
    · rintro ⟨z,hz,bad⟩
      have zero : jacobian F t z = 0 := by
        by_contra ne
        exact bad ⟨hz,(jacobian_ne t z).mp ne⟩
      exact ⟨ComplexRoots.join t z,⟨zero,fun i => congrFun hz i⟩,one_ne_zero,rfl⟩
    · rintro ⟨z,⟨jac,root⟩,_,rfl⟩
      exact ⟨z ∘ some,funext root,fun hs => (jacobian_ne _ _).mpr hs.regular jac⟩
  rw [eventually_cofinite]
  change {t | ∃ z, F t z = 0 ∧ ¬ Simple (F t) z}ᶜ.Finite
  rw [eq] at inf ⊢
  exact ComplexProjection.cofinite inf

end
end Max.Hypotheses.PolyMax.ComplexDegree
