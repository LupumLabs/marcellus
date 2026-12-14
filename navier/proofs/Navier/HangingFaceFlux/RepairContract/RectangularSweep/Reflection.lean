import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Traces
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Energy

/-! The physical stream extension supplies the generic sweep's required comparison.
All traces are classical for the piecewise C¹ stream representatives. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
noncomputable section

def advance (i : Fin 4) (repair comparison : State) : State :=
  comparison + extend i (repair i.castSucc - comparison i.castSucc)

theorem advance_mem {i : Fin 4} {repair comparison : State} (hr : repair ∈ Glued)
    (hc : comparison ∈ Glued) (ha : ∀ c < i.castSucc, comparison c = repair c) :
    advance i repair comparison ∈ Glued :=
  Glued.add_mem hc (extend_mem (prescribed_of_glued hr hc ha))

theorem advance_agrees {i : Fin 4} {repair comparison : State}
    (ha : ∀ c < i.castSucc, comparison c = repair c) (c : Cell) (hc : c ≤ i.castSucc) :
    advance i repair comparison c = repair c := by
  obtain h | rfl := lt_or_eq_of_le hc
  · simp [advance,extend_earlier i _ c h,ha c h]
  · simp [advance,extend_current]

/-- This constructor takes only the two admissible streams and equality on processed
cells. It proves admissibility, agreement, and the required physical norm estimate. -/
theorem reflectionEvidence {i : Fin 4} {repair comparison : State}
    (hr : repair ∈ Glued) (hc : comparison ∈ Glued)
    (ha : ∀ c < i.castSucc, comparison c = repair c) :
    ReflectionEvidence (Glued.map field).topologicalClosure i (field repair) (field comparison)
      (field (advance i repair comparison)) := by
  refine ⟨(Glued.map field).le_topologicalClosure ⟨_,advance_mem hr hc ha,rfl⟩,?_,?_⟩
  · intro c hh
    simp only [field_apply,advance_agrees ha c hh]
  · rw [advance,map_add,add_sub_cancel_left]
    rw [extend_energy,map_sub,field_apply,field_apply]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
