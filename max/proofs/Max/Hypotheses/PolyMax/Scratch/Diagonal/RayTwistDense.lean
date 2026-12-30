import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGeneric
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # Meeting the ray and reversal generic sets at once

The dense open chamber and boundary conditions are imposed before
intersecting the almost-everywhere tests. An extra full-measure test
may be supplied independently. In particular the reference array
need not itself have only ordinary contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDense

open Electrostatics Challenge Chamber Height SignSpread MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

structure Ready (z : Path.P n) : Prop where
  data : Prepared.Data z.1 z.2
  position : GeneralPosition z.1
  chamber : AllGood (parameters z.1 z.2)
  regular : RayTwistGeneric.Regular z

theorem full {E : Path.P n → Prop} (ok : ∀ᵐ B ∂volume, E B) (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Ready B ∧ E B := by
  letI := Folds.volume_haar n
  have sz : 2 ≤ n := by omega
  let i : Fin n := ⟨0,by omega⟩
  have rich := Measure.dense_of_ae (μ := volume)
    ((Generic.ae_simple sz).and ((Generic.ae_regular sz).and
      ((AxisAvoid.generic (by omega : 3 ≤ n)).and ((RayTwistGeneric.generic i).and ok))))
  rw [← frequently_frequently_nhds]
  refine (GenericDense.boundary sz A).mono ?_
  rintro B ⟨clear,pos,g⟩
  have near := (Residual.stable g.good.injective clear).and
    ((continuousAt_fst.eventually (ChamberShift.stable pos)).and (GenericDense.stable g))
  refine ((mem_closure_iff_frequently.mp (rich B)).and_eventually near).mono ?_
  rintro C ⟨⟨sm,reg,avoid,ordinary,extra⟩,live,gp,all⟩
  have main := all.good
  refine ⟨⟨⟨main.injective,main.active,live,main.regular,?_,
    sm main.injective main.active (.inl (gp.span hn)),reg main.active,avoid main.active⟩,
    gp,all,ordinary main.injective main.active⟩,extra⟩
  intro j
  have final : Good (parameters C.1 (Transport.move C.2 j 1)) := by
    apply allGood_iff.mp all
    intro k
    rw [Transport.finish,charges_parameters]
    by_cases ne : k = j
    · subst k
      rw [Function.update_self,abs_neg]
    rw [Function.update_of_ne ne]
  exact final.regular

theorem nearby (hn : 4 ≤ n) (A : Path.P n) : ∃ᶠ B in 𝓝 A, Ready B :=
  (full (E := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) hn A).mono
    fun _ h => h.1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistDense
