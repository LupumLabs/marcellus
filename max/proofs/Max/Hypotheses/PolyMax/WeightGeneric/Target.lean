import Max.Hypotheses.PolyMax.WeightGeneric.Span.Outside
import Max.Hypotheses.PolyMax.Splitting.Directions
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Generic transverse targets from additive strength perturbations

A surjective map from strengths to field values pulls every Haar null
set back to a null set, even if the kernel has positive dimension. Use
the negative target for the equation F(q) = −s F(e).
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory Intrinsic

set_option autoImplicit false
noncomputable section

/-- No measurability of the predicate is needed. The scalar relating
the two Haar measures may be infinite. -/
theorem ae_of_surjective_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    (L : E →ₗ[ℝ] F) (onto : Function.Surjective L) {P : F → Prop}
    (good : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (L x) := by
  obtain ⟨c,hc,eq⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν onto
  apply ae_of_ae_map L.continuous_of_finiteDimensional.aemeasurable
  rw [eq, Measure.ae_ennreal_smul_measure_iff hc.ne']
  exact good

section Range

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {x : V}

theorem strength_surjective (off : ∀ i, x ≠ p i)
    (span : Submodule.span ℝ (Set.range fun i => x - p i) = ⊤) :
    Function.Surjective (fun e => field p e x) := by
  apply (LinearMap.range_eq_top (f := strengthMap p x)).mp
  apply top_unique
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact displacement off i

theorem strength_surjective_of_span (off : ∀ i, x ≠ p i)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    Function.Surjective (fun e => field p e x) := by
  obtain ⟨_, k, _⟩ := nonempty_of_affineSpan_eq_top ℝ V V span
  have h := direction_le_range k off
  rw [vectorSpan_eq_top_of_affineSpan_eq_top ℝ V V span] at h
  exact LinearMap.range_eq_top.mp (top_unique h)

end Range

theorem strength_surjective_of_noncollinear {ι : Type*} [Fintype ι] {p : ι → Space}
    {x : Space} (off : ∀ i, x ≠ p i) (h : ¬ Collinear ℝ (Set.range p))
    (outside : x ∉ affineSpan ℝ (Set.range p)) :
    Function.Surjective (fun e => field p e x) := by
  haveI : Nonempty ι := by
    by_contra! hι
    exact h (by rw [Set.range_eq_empty]; exact collinear_empty ℝ Space)
  have dim : Module.finrank ℝ Space ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 := by
    rw [collinear_iff_finrank_le_one] at h
    rw [show Module.finrank ℝ Space = 3 by simp [Space]]
    omega
  let L := (strengthMap p x).toContinuousLinearMap
  have onto : Function.Surjective (fderiv ℝ L 0) := Intrinsic.surjective dim off outside 0
  rw [L.fderiv] at onto
  exact onto

/-- Almost every additive strength direction supplies a nonzero
field target and a transverse section for its negative. -/
theorem ae_strength_section {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} {H : Space → Space} {k : ℕ}
    (principal : Principal (field p q) x H k)
    (onto : Function.Surjective (fun e => field p e x)) :
    ∀ᵐ e ∂volume, field p e x ≠ 0 ∧ Nonempty (PowerSection H (-field p e x)) := by
  have good := (volume.ae_ne (0 : Space)).and (principal.ae_section (ContinuousLinearEquiv.neg ℝ))
  exact ae_of_surjective_linear volume (strengthMap p x) onto good

end
end Max.Hypotheses.PolyMax
