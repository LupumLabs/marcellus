import Mathlib.MeasureTheory.Constructions.Pi

/-! # A uniform slice bound for independent sites -/

namespace Max.Hypotheses.PolyMax.Conditioned

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

/-- Freeze all coordinates except one. A uniform upper bound for that
section bounds the probability of the full event. -/
theorem pi_section_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {S : Set (Fin n → X)} (hs : MeasurableSet S) {B : ℝ≥0∞}
    (bound : ∀ p : Fin n → X, μ i {z | Function.update p i z ∈ S} ≤ B) :
    Measure.pi μ S ≤ B := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨a,_⟩ := nonempty_of_measure_ne_zero (μ := μ i) (s := Set.univ) (by simp)
    let ν := Measure.pi fun j : Fin n => μ (i.succAbove j)
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm
    have mp : MeasurePreserving E ((μ i).prod ν) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ i).symm _
    rw [← mp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm (mp.measurable hs)]
    calc
      _ ≤ ∫⁻ _ : Fin n → X, B ∂ν := by
        apply lintegral_mono
        intro f
        let p : Fin (n+1) → X := i.insertNth (α := fun _ => X) a f
        have eq : (fun z => (z,f)) ⁻¹' (E ⁻¹' S) = {z | Function.update p i z ∈ S} := by
          ext z
          rw [Set.mem_preimage, Set.mem_preimage, Set.mem_setOf_eq,
            ← Fin.insertNth_removeNth, show i.removeNth p = f from Fin.removeNth_insertNth _ _ _]
          rfl
        exact (congrArg (μ i) eq).trans_le (bound p)
      _ = B := by rw [lintegral_const, measure_univ, mul_one]

end
end Max.Hypotheses.PolyMax.Conditioned
