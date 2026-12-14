import Navier.Stokes3Analytic.TransientGain.PhysicalOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Identification of the seven-row form in the physical generator and onset along
the positive Bloch semigroup supplied for that operator. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem physicalWitness_row_eq_zero {l : Mode} (hl : l ∉ witnessSupport) :
    witnessFourier l = 0 := by
  have hrow : rowReal (witness l) = 0 := by
    rw [witness_eq_zero hl]
    funext j
    simp [rowReal]
  rw [witnessFourier_apply, hrow, complexRow_zero]

private theorem I_mul_neg_I : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]

private theorem imaginaryRow_eq_smul (u : RealRow) : imaginaryRow u = (-Complex.I) • complexRow u := by
  ext j
  rfl

private theorem physicalWitness_shiftedDot (m : Mode) : shiftedDot m (witnessFourier m) = 0 := by
  rw [shiftedDot_apply]
  exact witnessFourier_fibre.2 m

private theorem positiveAdvectionTerm_witness (z : SelectedEquilibrium) (l m : Mode) (j : Fin 3) :
    positiveAdvectionTerm z.coefficients witnessFourier l m j =
      ((rowReal (witness m) j * rowDot (shiftedFrequency l) (z.amplitudes (l - m)) : ℝ) : ℂ) := by
  have h := shiftedDot_split l m (z.coefficients (l - m))
  rw [show Bilinear.dot equilibriumLengths (l - m) (z.coefficients (l - m)) = 0 from z.solenoidal (l - m),
    zero_add] at h
  unfold positiveAdvectionTerm
  rw [← h, z.coefficients_eq_imaginaryRow, imaginaryRow_eq_smul, shiftedDot_smul, shiftedDot_complexRow]
  simp only [witnessFourier_apply, PiLp.smul_apply, smul_eq_mul, complexRow, Complex.ofReal_mul]
  rw [← mul_assoc Complex.I, ← mul_assoc Complex.I, I_mul_neg_I, one_mul, mul_comm]

private theorem baseAdvectionTerm_witness (z : SelectedEquilibrium) (l m : Mode) (j : Fin 3) :
    baseAdvectionTerm z.coefficients witnessFourier l m j =
      ((z.amplitudes (l - m) j * rowDot (shiftedFrequency l) (rowReal (witness m)) : ℝ) : ℂ) := by
  have h := shiftedDot_split l m (witnessFourier m)
  rw [physicalWitness_shiftedDot, add_zero] at h
  unfold baseAdvectionTerm
  rw [← h, witnessFourier_apply, shiftedDot_complexRow, z.coefficients_eq_imaginaryRow]
  simp only [imaginaryRow_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  calc
    _ = (Complex.I * -Complex.I) *
        ((z.amplitudes (l - m) j : ℂ) * (rowDot (shiftedFrequency l) (rowReal (witness m)) : ℝ)) := by ring
    _ = _ := by rw [I_mul_neg_I, one_mul]

private theorem velocity_sum_apply {ι : Type*} [Fintype ι] (f : ι → VelocityRow) (j : Fin 3) :
    (∑ i, f i) j = ∑ i, f i j :=
  map_sum (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 3 => ℂ) j) f Finset.univ

private theorem advection_on_witness (z : SelectedEquilibrium) (l : Mode) :
    positiveAdvection z.coefficients witnessFourier l + baseAdvection z.coefficients witnessFourier l =
      complexRow (fun j => ∑ m : Fin 7,
        (z.amplitudes (l - witnessModes m) j * rowDot (shiftedFrequency l) (rowReal (witnessRows m)) +
        rowReal (witnessRows m) j * rowDot (shiftedFrequency l) (z.amplitudes (l - witnessModes m)))) := by
  have h₁ (m : Mode) (hm : m ∉ witnessSupport) :
      positiveAdvectionTerm z.coefficients witnessFourier l m = 0 := by
    simp [positiveAdvectionTerm, physicalWitness_row_eq_zero hm]
  have h₂ (m : Mode) (hm : m ∉ witnessSupport) :
      baseAdvectionTerm z.coefficients witnessFourier l m = 0 := by
    simp [baseAdvectionTerm, Bilinear.dot, physicalWitness_row_eq_zero hm]
  rw [positiveAdvection, baseAdvection, tsum_eq_sum h₁, tsum_eq_sum h₂,
    witnessSupport, Finset.sum_image witnessModes_injective.injOn,
    Finset.sum_image witnessModes_injective.injOn]
  ext j
  simp only [PiLp.add_apply, velocity_sum_apply, positiveAdvectionTerm_witness,
    baseAdvectionTerm_witness, witness_at_mode, complexRow, PiLp.toLp_apply, Complex.ofReal_sum,
    Complex.ofReal_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem positiveDifferentialAction_witness (z : SelectedEquilibrium) (l : Mode) :
    positiveDifferentialAction z witnessFourier l = complexRow (unprojectedAction z.amplitudes l) := by
  simp only [positiveDifferentialAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, advection_on_witness,
    shiftedLaplacian_apply, witnessFourier_apply]
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, complexRow, PiLp.toLp_apply,
    unprojectedAction, shiftedNormSq, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- The generator identity derived from the fixed strong operator on the full support. -/
theorem positiveGenerator_witness (z : SelectedEquilibrium) (l : Mode) :
    (positiveGenerator z physicalStrongWitness).val l =
      complexRow (shiftedProject l (unprojectedAction z.amplitudes l)) := by
  change positiveProject l (positiveDifferentialAction z witnessFourier l) = _
  rw [positiveDifferentialAction_witness, positiveProject_complexRow]

/-- The physical generator has the exact seven-mode energy form. -/
theorem positiveGenerator_witness_form (z : SelectedEquilibrium) :
    (inner ℂ physicalWitness (positiveGenerator z physicalStrongWitness)).re = sparseForm z.amplitudes := by
  change (inner ℂ witnessFourier (positiveGenerator z physicalStrongWitness).val).re = _
  rw [witnessFourier_inner, sparseForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [positiveGenerator_witness, complexRow_inner_re, rowDot_shiftedProject]
  simpa only [witness_at_mode] using witness_shifted_solenoidal (witnessModes i)

/-- The stated analytic generation premise, restricted to the strongly continuous semigroup
and its generator graph. Both the domain and the operator in that graph are fixed above. -/
structure PositiveLinearizedSemigroup (z : SelectedEquilibrium) where
  evolve : ℝ → PositiveFibre →L[ℂ] PositiveFibre
  initial : ∀ w : PositiveFibre, evolve 0 w = w
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ w : PositiveFibre,
    evolve (s + t) w = evolve s (evolve t w)
  strongContinuous : ∀ w : PositiveFibre, ContinuousOn (fun t => evolve t w) (Ici (0 : ℝ))
  generatorGraph : ∀ w v : PositiveFibre,
    HasDerivWithinAt (fun t => evolve t w) v (Ici (0 : ℝ)) 0 ↔
      ∃ hw : w ∈ positiveStrongDomain, positiveGenerator z ⟨w, hw⟩ = v

theorem PositiveLinearizedSemigroup.strong {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) :
    HasDerivWithinAt (fun t => flow.evolve t w) (positiveGenerator z w) (Ici (0 : ℝ)) 0 :=
  (flow.generatorGraph w (positiveGenerator z w)).mpr ⟨w.property, rfl⟩

/-- Every strong state and its physical derivative are transported by the semigroup. -/
theorem PositiveLinearizedSemigroup.transport_strong {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 ≤ t) :
    ∃ hw : flow.evolve t w ∈ positiveStrongDomain,
      positiveGenerator z ⟨flow.evolve t w, hw⟩ = flow.evolve t (positiveGenerator z w) := by
  have h := ((flow.evolve t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (flow.strong w)
  change HasDerivWithinAt (fun s => flow.evolve t (flow.evolve s w))
    (flow.evolve t (positiveGenerator z w)) (Ici (0 : ℝ)) 0 at h
  apply (flow.generatorGraph (flow.evolve t w) (flow.evolve t (positiveGenerator z w))).mp
  refine h.congr_of_mem (fun s hs => ?_) (by simp)
  rw [← flow.semigroup t s ht hs, ← flow.semigroup s t hs ht, add_comm]

private theorem PositiveLinearizedSemigroup.right_derivative {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => flow.evolve s w) (flow.evolve t (positiveGenerator z w)) (Ici t) t := by
  obtain ⟨hw, hg⟩ := flow.transport_strong w t ht
  have hmaps : MapsTo (fun s : ℝ => s - t) (Ici t) (Ici 0) := fun _ hs =>
    mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))
  have hshift := ((hasDerivAt_id t).sub_const t).hasDerivWithinAt (s := Ici t)
  have h := HasDerivWithinAt.scomp_of_eq t (flow.strong ⟨flow.evolve t w, hw⟩) hshift hmaps
    (sub_self t).symm
  rw [one_smul, hg] at h
  refine h.congr_of_mem (fun s hs => ?_) (by simp)
  change flow.evolve s w = flow.evolve (s - t) (flow.evolve t w)
  rw [← flow.semigroup _ _ (sub_nonneg.mpr hs) ht, sub_add_cancel]

private theorem PositiveLinearizedSemigroup.integral_eq {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, flow.evolve s (positiveGenerator z w)) = flow.evolve t w - w := by
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hs => hs.1
  have hcont := (flow.strongContinuous (positiveGenerator z w)).mono hsub
  have hint : IntervalIntegrable (fun s => flow.evolve s (positiveGenerator z w)) volume 0 t :=
    hcont.intervalIntegrable_of_Icc ht
  simpa only [flow.initial] using intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((flow.strongContinuous w).mono hsub) (fun s hs => (flow.right_derivative w s hs.1.le).mono
      Ioi_subset_Ici_self) hint

/-- Each strong orbit solves the same projected differential equation at every positive time. -/
theorem PositiveLinearizedSemigroup.strong_equation {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 < t) :
    ∃ hw : flow.evolve t w ∈ positiveStrongDomain,
      HasDerivAt (fun s => flow.evolve s w) (positiveGenerator z ⟨flow.evolve t w, hw⟩) t := by
  obtain ⟨hw, hg⟩ := flow.transport_strong w t ht.le
  refine ⟨hw, ?_⟩
  let f : ℝ → PositiveFibre := fun s => flow.evolve s (positiveGenerator z w)
  have hc : ContinuousOn f (Ici (0 : ℝ)) := flow.strongContinuous _
  have hcat : ContinuousAt f t := (hc t ht.le).continuousAt (Ici_mem_nhds ht)
  have hint : IntervalIntegrable f volume 0 t :=
    (hc.mono (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)).intervalIntegrable_of_Icc ht.le
  have hm : StronglyMeasurableAtFilter f (𝓝 t) :=
    ⟨Ici 0, Ici_mem_nhds ht, hc.aestronglyMeasurable measurableSet_Ici⟩
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint hm hcat).add_const (w : PositiveFibre)
  rw [hg]
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with s hs using by
    change flow.evolve s w = (∫ r in (0 : ℝ)..s, flow.evolve r (positiveGenerator z w)) + (w : PositiveFibre)
    rw [flow.integral_eq w s hs, sub_add_cancel]

/-- The existing energy argument applies to the concrete differential operator. -/
def PositiveLinearizedSemigroup.toStrongEvolution {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) : StrongEvolution PositiveFibre where
  domain := positiveStrongDomain
  generator := positiveGenerator z
  evolve := flow.evolve
  initial := flow.initial
  semigroup := flow.semigroup
  strong := flow.strong

def PositiveLinearizedSemigroup.realization {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) : PositiveFibreRealization flow.toStrongEvolution z.amplitudes where
  coefficients := positiveFourier
  inFibre w := w.property
  finiteStrong p hp hs := by
    obtain ⟨s, hs⟩ := hs
    let w : PositiveFibre := ⟨p, hp⟩
    exact ⟨⟨w, finite_mem_positiveStrongDomain w hs⟩, rfl⟩
  generator_on_witness w hw l := by
    have hw' : w = physicalStrongWitness := Subtype.ext (positiveFourier.injective hw)
    subst w
    exact positiveGenerator_witness z l

/-- The normalized kinetic-energy derivative of the concrete witness. -/
theorem physicalEnergyDerivative {z : SelectedEquilibrium} (flow : PositiveLinearizedSemigroup z) :
    HasDerivWithinAt (fun t => energyRatio (flow.evolve t physicalWitness) physicalWitness)
      (2 * sparseForm z.amplitudes / witnessNormSq) (Ici (0 : ℝ)) 0 := by
  have h := energyRatio_hasDerivWithinAt (flow.initial physicalWitness) (flow.strong physicalStrongWitness)
  rwa [positiveGenerator_witness_form z, show ‖physicalWitness‖ ^ 2 = witnessNormSq from witnessFourier_norm_sq] at h

/-- A positive certified form gives physical kinetic-energy gain in every positive horizon. -/
theorem physicalOnset_of_form {z : SelectedEquilibrium} (flow : PositiveLinearizedSemigroup z)
    (hform : 0 < sparseForm z.amplitudes) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, 1 < energyRatio (flow.evolve t physicalWitness) physicalWitness :=
  exists_energyRatio_gt_one physicalWitness_nonzero (flow.initial physicalWitness)
    (flow.strong physicalStrongWitness) (by rwa [positiveGenerator_witness_form z]) hT

end

end Navier.Stokes3Analytic.TransientGain
