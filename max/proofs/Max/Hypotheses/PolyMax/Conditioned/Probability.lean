import Max.Hypotheses.PolyMax.Conditioned.Probability.Cube
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Section bounds for site laws and their first moments

With all other coordinates frozen, a site whose absolute strength is
at least the average must lie in a translated ball. Its volume gives a
cubic probability bound with no sign or net-charge restriction.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q : Fin n → ℝ}

/-- A uniform bound on each one-site section costs a single factor D,
even for a joint law on n sites. -/
def SectionBound (μ : Measure (Fin n → Space)) (D : ℝ≥0∞) : Prop :=
  ∀ (i : Fin n) {S : Set (Fin n → Space)}, MeasurableSet S →
    ∀ {B : ℝ≥0∞}, (∀ p : Fin n → Space, volume {z | Function.update p i z ∈ S} ≤ B) →
      μ S ≤ D * B

theorem SectionBound.product (μ : Fin n → Measure Space) [∀ i, IsProbabilityMeasure (μ i)]
    {D : ℝ≥0∞} (density : ∀ i, μ i ≤ D • volume) :
    SectionBound (Measure.pi μ) D := by
  intro i S hs B bound
  refine pi_section_le μ i hs fun p => ((density i) _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_right (bound p) _

theorem SectionBound.cube (n : ℕ) : SectionBound (configLaw n) 1 := by
  intro i S hs B bound
  simpa using cube_section_le i hs bound

private theorem large_strength (mass : ∑ i, |q i| = 1) :
    ∃ i, 1 ≤ (n : ℝ) * |q i| := by
  cases n with
  | zero => simp at mass
  | succ n =>
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |q j|) Finset.univ_nonempty
    refine ⟨i,?_⟩
    calc
      _ = ∑ j, |q j| := mass.symm
      _ ≤ ∑ _ : Fin (n+1), |q i| := Finset.sum_le_sum hi
      _ = _ := by simp

private theorem small_section (i : Fin n) (hi : 1 ≤ (n : ℝ) * |q i|) (p : Fin n → Space)
    {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ c : Space, {z : Space | ‖∑ j, q j • Function.update p i z j‖ ≤ δ} ⊆
      closedBall c ((n : ℝ) * δ) := by
  have ne : q i ≠ 0 := by
    intro he
    norm_num [he] at hi
  let d := ∑ j ∈ Finset.univ.erase i, q j • p j
  let c := -((q i)⁻¹ • d)
  refine ⟨c,fun z hz => mem_closedBall.mpr ?_⟩
  have eq : (∑ j, q j • Function.update p i z j) = q i • (z - c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    unfold c
    rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ ne]
    exact congrArg (q i • z + ·) (Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  change ‖∑ j, q j • Function.update p i z j‖ ≤ δ at hz
  rw [eq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm] at hz
  have pos := abs_pos.mpr ne
  calc
    _ ≤ 1 / |q i| * δ := by
      rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le hz)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mpr hi) hd

theorem SectionBound.dipole_small {μ : Measure (Fin n → Space)} {D : ℝ≥0∞}
    (law : SectionBound μ D) (mass : ∑ i, |q i| = 1) {δ : ℝ} (hd : 0 ≤ δ) :
    μ {p | ‖∑ i, q i • p i‖ ≤ δ} ≤
      D * (ENNReal.ofReal ((n : ℝ) * δ)^3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
  obtain ⟨i,hi⟩ := large_strength mass
  have cont : Continuous (fun p : Fin n → Space => ‖∑ i, q i • p i‖) := by fun_prop
  apply law i (measurableSet_le cont.measurable measurable_const)
  intro p
  obtain ⟨c,hc⟩ := small_section i hi p hd
  refine (measure_mono hc).trans ?_
  rw [EuclideanSpace.volume_closedBall_fin_three]

/-- Independent uniform cube sites pay precisely the section volume bound. -/
theorem dipole_small (mass : ∑ i, |q i| = 1) {δ : ℝ} (hd : 0 ≤ δ) :
    configLaw n {p | ‖∑ i, q i • p i‖ ≤ δ} ≤
      ENNReal.ofReal ((n : ℝ) * δ)^3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  simpa using (SectionBound.cube n).dipole_small mass hd

end
end Max.Hypotheses.PolyMax.Conditioned
