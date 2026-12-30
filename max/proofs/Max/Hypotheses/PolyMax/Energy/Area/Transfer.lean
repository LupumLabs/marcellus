import Max.Hypotheses.PolyMax.Energy.Area.Series

/-! # From chart integrals to signed and unsigned fiber integrals

The determinant is zero away from the union of the regular charts
inside the domain. Absolute summability on the target follows either
from an integrable Jacobian pullback or from a uniform multiplicity bound.
-/

namespace Max.Hypotheses.PolyMax.Energy.Area

open Electrostatics Filter Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {w : Space → ℝ}

/-- Pullback of a test density, with its sign. -/
def pull (p : Fin n → Space) (q : Fin n → ℝ) (w : Space → ℝ) (x : Space) : ℝ :=
  w (level p q x) * density p q x

namespace Charts

variable (C : Charts p q)

theorem subset_domain : (⋃ i, C.piece i) ⊆ {x | domain p q x} := by
  rw [C.cover]
  exact fun _ hx => hx.1

theorem pull_zero (w : Space → ℝ) (x : Space)
    (hx : x ∈ {x | domain p q x} \ ⋃ i, C.piece i) : pull p q w x = 0 := by
  have zero : density p q x = 0 := by
    by_contra ne
    exact hx.2 (by rw [C.cover]; exact ⟨hx.1, ne⟩)
  rw [pull, zero, mul_zero]

theorem summable_integral_norm (hi : IntegrableOn (pull p q w) {x | domain p q x}) :
    Summable fun i => ∫ a, ‖C.term w i a‖ := by
  simp_rw [C.integral_norm_term]
  exact (hasSum_integral_iUnion C.measurable C.disjoint
    (Integrable.norm (hi.mono_set C.subset_domain))).summable

theorem summable_of_bound (hw : Integrable w) {B : ℕ}
    (bound : ∀ᵐ a : Space, (fiber p q a).Finite ∧ (fiber p q a).ncard ≤ B) :
    Summable fun i => ∫ a, ‖C.term w i a‖ := by
  refine summable_of_sum_le (c := ∫ a, (B : ℝ) * ‖w a‖)
    (fun i => integral_nonneg fun _ => norm_nonneg _) fun s => ?_
  have hi (i : ℕ) (_ : i ∈ s) : Integrable fun a => ‖C.term w i a‖ :=
    (C.integrable_term hw i).norm
  rw [← integral_finsetSum s hi]
  refine integral_mono_ae (integrable_finsetSum s hi) (hw.norm.const_mul _) ?_
  filter_upwards [ae_regular p q, bound] with a ha hb
  refine ((C.summable_norm_term w ha hb.1).sum_le_tsum s
    (fun _ _ => norm_nonneg _)).trans ?_
  rw [C.tsum_norm_term w ha hb.1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2) (norm_nonneg _)

theorem integrable_pull_of_bound (hw : Integrable w) {B : ℕ}
    (bound : ∀ᵐ a : Space, (fiber p q a).Finite ∧ (fiber p q a).ncard ≤ B) :
    IntegrableOn (pull p q w) {x | domain p q x} := by
  obtain ⟨C⟩ := charts_nonempty p q
  have h := C.summable_of_bound hw bound
  simp_rw [C.integral_norm_term] at h
  have hi : IntegrableOn (pull p q w) (⋃ i, C.piece i) :=
    integrableOn_iUnion_of_summable_integral_norm (C.integrable_piece hw) h
  exact hi.of_forall_sdiff_eq_zero (domain_open p q).measurableSet (C.pull_zero w)

end Charts

theorem signed_formula (hw : Integrable w) (hi : IntegrableOn (pull p q w) {x | domain p q x})
    (fin : ∀ᵐ a : Space, (fiber p q a).Finite) :
    ∫ x in {x | domain p q x}, pull p q w x = ∫ a, signedFiber p q a * w a := by
  obtain ⟨C⟩ := charts_nonempty p q
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (domain_open p q).measurableSet.nullMeasurableSet
    C.subset_domain (Eventually.of_forall (C.pull_zero w)),
    integral_iUnion C.measurable C.disjoint (hi.mono_set C.subset_domain)]
  simp_rw [pull, ← C.integral_term]
  rw [integral_tsum_of_summable_integral_norm (C.integrable_term hw)
    (C.summable_integral_norm hi)]
  apply integral_congr_ae
  filter_upwards [ae_regular p q, fin] with a ha hf using C.tsum_term w ha hf

theorem unsigned_formula (hw : Integrable w) (hi : IntegrableOn (pull p q w) {x | domain p q x})
    (fin : ∀ᵐ a : Space, (fiber p q a).Finite) :
    ∫ x in {x | domain p q x}, ‖pull p q w x‖ =
      ∫ a, ((fiber p q a).ncard : ℝ) * ‖w a‖ := by
  obtain ⟨C⟩ := charts_nonempty p q
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (domain_open p q).measurableSet.nullMeasurableSet
    C.subset_domain (Eventually.of_forall fun x hx => by rw [C.pull_zero w x hx, norm_zero]),
    integral_iUnion C.measurable C.disjoint (Integrable.norm (hi.mono_set C.subset_domain))]
  simp_rw [pull, ← C.integral_norm_term]
  have summable : Summable fun i => ∫ a, ‖‖C.term w i a‖‖ := by
    simpa only [norm_norm] using C.summable_integral_norm hi
  rw [integral_tsum_of_summable_integral_norm
    (F := fun i a => ‖C.term w i a‖) (fun i => (C.integrable_term hw i).norm) summable]
  apply integral_congr_ae
  filter_upwards [ae_regular p q, fin] with a ha hf using C.tsum_norm_term w ha hf

end
end Max.Hypotheses.PolyMax.Energy.Area
