import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Physical
import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumDepth

/-! Signed Fourier restriction, the zero coefficient and omitted Parseval squares. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph (Heights phase phaseField project surface)
open GraphFlux (ExactSpectrum Spectrum)
open GraphFlux.ExactSpectrum (lift value realRadical)
open GraphHeightUpdate (wavePair phaseVector physical_wavePair lift_restrict)
open GraphKinetic (constantCoefficient constantCoefficient_mean normalizedMean_add)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type}

/-- The two signed Fourier waves associated to any admitted height phase pair. -/
def InBand (band : Band ι) (k : Wavevector) : Prop :=
  ∃ m, k = (band.frequency m).wavevector ∨ k = -(band.frequency m).wavevector

@[simp] theorem inBand_neg (band : Band ι) (k : Wavevector) : InBand band (-k) ↔ InBand band k := by
  simp only [InBand, neg_eq_iff_eq_neg, neg_neg, or_comm]

@[simp] theorem zero_not_inBand (band : Band ι) : ¬ InBand band 0 := by
  have nonzero (m : ι) : (band.frequency m).wavevector ≠ 0 := by
    intro hz
    exact band.noOpposite m m (by simp [hz])
  rintro ⟨m, hm | hm⟩
  · exact nonzero m hm.symm
  · exact nonzero m (by simpa using (congrArg Neg.neg hm).symm)

/-- Retain DC and every other signed coefficient outside the chosen band. -/
def outsideBand (band : Band ι) (a : ExactSpectrum) : ExactSpectrum :=
  Spectrum.restrict a (fun k => ¬ InBand band k)

@[simp] theorem outsideBand_zero (band : Band ι) (a : ExactSpectrum) : outsideBand band a 0 = a 0 := by
  simp [outsideBand]

theorem outsideBand_hermitian (band : Band ι) {a : ExactSpectrum}
    (real : Spectrum.Hermitian (lift a)) : Spectrum.Hermitian (lift (outsideBand band a)) := by
  rw [outsideBand, lift_restrict]
  exact real.restrict _ fun k => not_congr (inBand_neg band k)

variable [Fintype ι]

private theorem restrict_eq_sum_pairs (band : Band ι) (a : ExactSpectrum) :
    Spectrum.restrict a (InBand band) = ∑ m, wavePair a (band.frequency m).wavevector := by
  classical
  apply AddMonoidAlgebra.ext
  intro k
  rw [Spectrum.restrict_coeff]
  have single (l : Wavevector) (v : GraphFlux.GaussianRadical) :
      (AddMonoidAlgebra.single l v : ExactSpectrum).coeff k = if l = k then v else 0 :=
    AddMonoidAlgebra.single_apply
  change _ = (∑ m, wavePair a (band.frequency m).wavevector).coeff k
  simp only [wavePair, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.finsetSum_apply,
    Finsupp.add_apply, single]
  by_cases kept : InBand band k
  · rw [if_pos kept]
    obtain ⟨m, rfl | rfl⟩ := kept
    · have same (n : ι) : (band.frequency n).wavevector = (band.frequency m).wavevector ↔ n = m :=
        ⟨fun h => band.distinct h, fun h => congrArg (fun j => (band.frequency j).wavevector) h⟩
      have opposite (n : ι) : -(band.frequency n).wavevector ≠ (band.frequency m).wavevector :=
        fun h => band.noOpposite m n h.symm
      simp [same, opposite]
    · have same (n : ι) : -(band.frequency n).wavevector = -(band.frequency m).wavevector ↔ n = m :=
        ⟨fun h => band.distinct (neg_injective h), fun h => congrArg (fun j => -(band.frequency j).wavevector) h⟩
      simp [same, band.noOpposite]
  · rw [if_neg kept]
    symm
    apply Finset.sum_eq_zero
    intro m _
    have pos : (band.frequency m).wavevector ≠ k := fun h => kept ⟨m, Or.inl h.symm⟩
    have neg : -(band.frequency m).wavevector ≠ k := fun h => kept ⟨m, Or.inr h.symm⟩
    simp [pos, neg]

private theorem retainedField_eq_surface (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    (real : Spectrum.Hermitian (lift a)) :
    Spectrum.physical p (lift (Spectrum.restrict a (InBand band))) =
      surface p band (fun m ph => phaseVector a (band.frequency m).wavevector ph) := by
  funext x
  rw [restrict_eq_sum_pairs]
  change Complex.reAddGroupHom (value (p.fundamental • x) (∑ m, wavePair a (band.frequency m).wavevector)) = _
  rw [map_sum, map_sum]
  change (∑ m, Spectrum.physical p (lift (wavePair a (band.frequency m).wavevector)) x) = _
  simp_rw [physical_wavePair p real]
  rfl

omit [Fintype ι] in
private theorem project_outsideBand (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    (real : Spectrum.Hermitian (lift a)) : project p band (Spectrum.physical p (lift (outsideBand band a))) = 0 := by
  classical
  funext m ph
  let mode := (band.frequency m).wavevector
  let b := GraphFlux.ExactSpectrum.pair mode (fun i => if i = ph then 1 else 0)
  have pointwise (x : Horizontal) : value (p.fundamental • x) b = (phaseField p band m ph x : ℂ) := by
    simpa [phaseField, phase, GraphFlux.ExactSpectrum.phases, apply_ite, b, mode] using
      GraphFlux.ExactSpectrum.value_pair mode (fun i => if i = ph then 1 else 0) (p.fundamental • x)
  have bSupport (k : Wavevector) (outside : ¬ InBand band k) : lift b k = 0 := by
    have pos : mode ≠ k := fun h => outside ⟨m, Or.inl h.symm⟩
    have neg : -mode ≠ k := fun h => outside ⟨m, Or.inr h.symm⟩
    rw [GraphFlux.ExactSpectrum.lift_coeff]
    have coeffAdd (c d : ExactSpectrum) : (c + d) k = c k + d k := rfl
    simp [b, GraphFlux.ExactSpectrum.pair, coeffAdd, pos, neg]
  change normalizedMean p (fun x => Spectrum.physical p (lift (outsideBand band a)) x * phaseField p band m ph x) = 0
  rw [← GraphFlux.ExactSpectrum.physical_eq p pointwise]
  have swapped (x : Horizontal) :
      Spectrum.physical p (lift (outsideBand band a)) x * Spectrum.physical p (lift b) x =
      Spectrum.physical p (lift b) x * Spectrum.physical p (lift (outsideBand band a)) x := mul_comm _ _
  simp_rw [swapped]
  rw [outsideBand, lift_restrict]
  exact Spectrum.normalizedMean_restrict_compl p real
    (GraphFlux.ExactSpectrum.hermitian_of_physical_value p pointwise) _ (inBand_neg band) bSupport

private theorem physical_eq_retained_add_outside (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) (x : Horizontal) :
    f x = surface p band (fun m ph => phaseVector a (band.frequency m).wavevector ph) x +
      Spectrum.physical p (lift (outsideBand band a)) x := by
  have real := GraphFlux.ExactSpectrum.hermitian_of_physical_value p pointwise
  have partition := congrArg (fun s => Spectrum.physical p s x)
    (Spectrum.restrict_add_compl (lift a) (InBand band))
  have field := congrFun (GraphFlux.ExactSpectrum.physical_eq p pointwise) x
  rw [Spectrum.physical_add, ← lift_restrict, ← lift_restrict,
    retainedField_eq_surface p band real, field] at partition
  exact partition.symm

/-- The native normalized cosine and sine limbs give the physical weak
projection coefficients on each admitted wave. -/
theorem project_eq_phases (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    project p band f = fun m ph => phaseVector a (band.frequency m).wavevector ph := by
  have real := GraphFlux.ExactSpectrum.hermitian_of_physical_value p pointwise
  let h : Heights ι := fun m ph => phaseVector a (band.frequency m).wavevector ph
  let residual := Spectrum.physical p (lift (outsideBand band a))
  funext m ph
  have aPhase (x : Horizontal) : f x * phaseField p band m ph x =
      surface p band h x * phaseField p band m ph x + residual x * phaseField p band m ph x := by
    rw [physical_eq_retained_add_outside p band pointwise, add_mul]
  change normalizedMean p (fun x => f x * phaseField p band m ph x) = h m ph
  simp_rw [aPhase]
  have mode := ReciprocalGraph.phaseField_continuous p band m ph
  have outsideContinuous : Continuous residual :=
    (Spectrum.denote_continuous _).comp (continuous_id.const_smul _)
  rw [normalizedMean_add p (f := fun x => surface p band h x * phaseField p band m ph x)
    (g := fun x => residual x * phaseField p band m ph x)
    ((ReciprocalGraph.surface_continuous p band h).mul mode)
    (outsideContinuous.mul mode)]
  change project p band (surface p band h) m ph + project p band residual m ph = h m ph
  rw [project_surface, project_outsideBand p band real]
  exact add_zero _

/-- The signed Fourier mask and the normalized physical weak projection give
the same omitted field for any finite band. -/
theorem omitted_eq_outsideBand (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    omitted p band f = Spectrum.physical p (lift (outsideBand band a)) := by
  funext x
  change f x - surface p band (project p band f) x = _
  rw [project_eq_phases p band pointwise, physical_eq_retained_add_outside p band pointwise]
  ring

/-- The real zero mode of the exact convolution is the normalized physical
pairing. The imaginary limbs are fixed by real-valued synthesis. -/
theorem exact_cross_eq (p : Parameters) {a b : ExactSpectrum}
    (realA : Spectrum.Hermitian (lift a)) (realB : Spectrum.Hermitian (lift b)) :
    realRadical (constantCoefficient (a * b)) =
      meanProduct p (Spectrum.physical p (lift a)) (Spectrum.physical p (lift b)) := by
  apply constantCoefficient_mean
  intro x
  simp only [map_mul, ← Complex.ofReal_mul, Spectrum.physical, value, RingHom.comp_apply,
    ← realA.ofReal_denote, ← realB.ofReal_denote, Complex.ofReal_re]

/-- Exact signed-row powers are the squared RMS of the physical omissions. -/
theorem exact_omitted_power_eq (p : Parameters) (band : Band ι) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    realRadical (GraphFlux.ExactSpectrum.power (outsideBand band a)) = rms p (omitted p band f) ^ 2 := by
  have real := outsideBand_hermitian band (GraphFlux.ExactSpectrum.hermitian_of_physical_value p pointwise)
  have square := GraphFlux.ExactSpectrum.power_eq_physical p _ real
  rw [omitted_eq_outsideBand p band pointwise, rms, ← square, Real.sq_sqrt]
  rw [GraphFlux.ExactSpectrum.power_cast]
  exact Spectrum.power_nonneg _

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
