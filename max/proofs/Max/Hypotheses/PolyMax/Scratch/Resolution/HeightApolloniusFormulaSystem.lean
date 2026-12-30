import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGuard

/-! # Transferring isolated zeros through short square laws

The new system combines extended equations with all cleared laws.
These constrain every neighboring zero before the perturbation
argument is invoked. Without the laws a selected root could become
part of a continuum of zeros of the extensions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaSystem

open HeightApolloniusFormula HeightApolloniusFormulaExtend HeightApolloniusOrientation
open HeightApolloniusFormulaCount HeightApolloniusFormulaGuard Filter Topology

set_option autoImplicit false
noncomputable section

variable {n b d e : ℕ} {p : Fin n → Space} {F : Frame n b d} {σ : Set (Fin n)}
  {I : Type*} {G : I → Space → ℝ}

def limit (n b d e : ℕ) := max (3*(e+n*(d+b))) (6*d+2*b+2)

theorem system (h : ∀ i, Built p e (G i)) (F : Frame n b d) (σ : Set (Fin n)) :
    ∃ H : I ⊕ Fin n → Space → ℝ, (∀ i, Built F.ref (limit n b d e) (H i)) ∧
      ∀ t, Cell F p σ t → Isolated G t → Isolated H t := by
  choose f low eq using fun i => transfer (h i) F σ
  let H := Sum.elim f (defect F p)
  refine ⟨H,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact (low j).raise (le_max_left ..)
    | inr k => exact (HeightApolloniusFormulaGuard.degree F p k).raise (le_max_right ..)
  intro t cell hit
  constructor
  · intro i
    cases i with
    | inl j => exact (eq j t cell).mpr (hit.1 j)
    | inr k => exact (law.mp cell.2.2.2) k
  filter_upwards [localize cell,hit.2] with y inside lone hy
  have cy := inside fun k => hy (.inr k)
  exact lone fun j => (eq j y cy).mp (hy (.inl j))

def cap (n b d e : ℕ) := price b (limit n b d e)

theorem cell [Fintype I] {S : Finset Space} (h : ∀ i, Built p e (G i))
    (off : ∀ t ∈ S, Off F.ref t) (fixed : ∀ t ∈ S, Cell F p σ t)
    (hit : ∀ t ∈ S, Isolated G t) : S.card ≤ cap n b d e := by
  obtain ⟨_,low,ok⟩ := system h F σ
  have small := sample (z := fun t : S => t.val) low Subtype.val_injective
    (fun t => off _ t.property) (fun t => ok _ (fixed _ t.property) (hit _ t.property))
  simpa [cap] using small

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaSystem
