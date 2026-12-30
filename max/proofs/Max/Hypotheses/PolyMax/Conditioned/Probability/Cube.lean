import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Conditioned.Probability.Section
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Independent uniform sites in the three-dimensional unit cube -/

namespace Max.Hypotheses.PolyMax.Conditioned

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

/-- The coordinate cube, with the Euclidean metric on its ambient space. -/
def cube : Set Space := WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1

theorem measurableSet_cube : MeasurableSet cube :=
  (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_Icc

@[simp] theorem volume_cube : volume cube = 1 := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem norm_le_of_mem_cube {x : Space} (hx : x ∈ cube) : ‖x‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 3, (1 : ℝ)^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have lo : 0 ≤ x j := hx.1 j
      have hi : x j ≤ 1 := hx.2 j
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg lo]; exact hi) 2
    _ ≤ _ := by norm_num

abbrev siteLaw : Measure Space := volume.restrict cube

instance siteLaw_probability : IsProbabilityMeasure siteLaw :=
  ⟨by rw [siteLaw, Measure.restrict_apply_univ, volume_cube]⟩

abbrev configLaw (n : ℕ) : Measure (Fin n → Space) :=
  Measure.pi fun _ : Fin n => siteLaw

theorem ae_config_mem (n : ℕ) : ∀ᵐ p ∂configLaw n, ∀ i, p i ∈ cube := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin n => siteLaw) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_cube)

theorem ae_config_norm_le (n : ℕ) : ∀ᵐ p ∂configLaw n, ∀ i, ‖p i‖ ≤ 2 :=
  (ae_config_mem n).mono fun _ hp i => norm_le_of_mem_cube (hp i)

/-- A section estimate using the full Euclidean volume suffices for
the product of uniform cube laws. -/
theorem cube_section_le {n : ℕ} (i : Fin n) {S : Set (Fin n → Space)}
    (hs : MeasurableSet S) {B : ℝ≥0∞}
    (bound : ∀ p : Fin n → Space, volume {z | Function.update p i z ∈ S} ≤ B) :
    configLaw n S ≤ B :=
  pi_section_le (fun _ => siteLaw) i hs fun p => (Measure.restrict_le_self _).trans (bound p)

theorem sample_site :
    MeasurePreserving (fun a : Fin 3 → ℝ => WithLp.toLp 2 a)
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc 0 1)) siteLaw := by
  have mp := PiLp.volume_preserving_toLp (Fin 3)
  refine ⟨mp.measurable,?_⟩
  have box : Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) =
      (fun a : Fin 3 → ℝ => WithLp.toLp 2 a) ⁻¹' cube := by
    ext a
    change (∀ j ∈ (Set.univ : Set (Fin 3)), a j ∈ Set.Icc (0 : ℝ) 1) ↔
      (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ 1)
    simp [Set.mem_Icc, forall_and]
  rw [← Measure.restrict_pi_pi, box]
  change Measure.map _ (volume.restrict _) = volume.restrict cube
  rw [← Measure.restrict_map mp.measurable measurableSet_cube, mp.map_eq]

/-- Sampling three independent scalar coordinates at each site gives
exactly the product law on Euclidean configurations. -/
theorem sample_config (n : ℕ) :
    MeasurePreserving (fun (a : Fin n → Fin 3 → ℝ) i => WithLp.toLp 2 (a i))
      (Measure.pi fun _ : Fin n =>
        Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc 0 1))
      (configLaw n) :=
  measurePreserving_pi _ _ (f := fun _ : Fin n => fun a : Fin 3 → ℝ => WithLp.toLp 2 a)
    (fun _ => sample_site)

end
end Max.Hypotheses.PolyMax.Conditioned
