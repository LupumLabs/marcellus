import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Projection

/-! Physical signed coefficients and Parseval for the integrated spectrum. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum GaussianRadical Radical Spectrum)
open GraphFlux.ExactSpectrum (lift value pair power realRadical)
open GraphWindImpulse (Trajectory)
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

private theorem dualPair_coeff (k : Wavevector) (ph : Fin 2) (l : Wavevector) :
    pair k (fun i => if i = ph then 1 else 0) l =
      (if k = l then (⟨⟨0, (if 0 = ph then 1 else 0) / 2⟩,
        ⟨0, -((if 1 = ph then 1 else 0) / 2)⟩⟩ : GaussianRadical) else 0) +
      (if -k = l then (⟨⟨0, (if 0 = ph then 1 else 0) / 2⟩,
        ⟨0, (if 1 = ph then 1 else 0) / 2⟩⟩ : GaussianRadical) else 0) := by
  classical
  have add (u v : ExactSpectrum) : (u + v) l = u l + v l := rfl
  simp only [pair, add, AddMonoidAlgebra.single_apply]

/-- The native signed cosine or sine limb decodes to the normalized physical
projection of the exact graph-minus-lid height, at any nonzero wave. -/
theorem phaseVector_projection (c : Trajectory) (k : Wavevector) (nonzero : k ≠ 0)
    (ph : Fin 2) :
    phaseVector (spectrum c) k ph =
      normalizedMean c.parameters (fun x => impulse c x *
        height k (GraphFlux.ExactSpectrum.phases (fun i => if i = ph then 1 else 0))
          (c.parameters.fundamental • x)) := by
  classical
  let b := pair k (fun i => if i = ph then 1 else 0)
  let a := lift (spectrum c)
  have distinct : k ≠ -k := by
    intro opposite
    apply nonzero
    funext j
    have coordinate := congrFun opposite j
    change k j = -k j at coordinate
    change k j = 0
    omega
  have bReal : Spectrum.Hermitian (lift b) := by
    apply Spectrum.Hermitian.of_real
    exact fun x => GraphFlux.ExactSpectrum.value_pair k _ x
  have bValue (x : Horizontal) : Spectrum.physical c.parameters (lift b) x =
      height k (GraphFlux.ExactSpectrum.phases (fun i => if i = ph then 1 else 0))
        (c.parameters.fundamental • x) :=
    congrArg Complex.re (GraphFlux.ExactSpectrum.value_pair k _ _)
  have support : (lift b).support ⊆ {k, -k} := by
    intro l hl
    by_contra absent
    have h₁ : k ≠ l := fun h => absent (by simp [h])
    have h₂ : -k ≠ l := fun h => absent (by simp [h])
    have zero : lift b l = 0 := by
      simp [b, dualPair_coeff, h₁, h₂]
    exact (Finsupp.mem_support_iff.mp hl) zero
  have atPositive : b k = (⟨⟨0, (if 0 = ph then 1 else 0) / 2⟩,
      ⟨0, -((if 1 = ph then 1 else 0) / 2)⟩⟩ : GaussianRadical) := by
    simp only [b, dualPair_coeff, if_true, if_neg distinct.symm, add_zero]
  have hSum :
      (∑ l ∈ (lift b).support, (lift b l * conj (a l)).re) =
        ∑ l ∈ ({k, -k} : Finset Wavevector), (lift b l * conj (a l)).re :=
    Finset.sum_subset support fun l _ outside => by
      have missing : lift b l = 0 := Finsupp.notMem_support_iff.mp outside
      simp [missing]
  have product : (fun x => impulse c x *
        height k (GraphFlux.ExactSpectrum.phases (fun i => if i = ph then 1 else 0)) (c.parameters.fundamental • x)) =
      (fun x => Spectrum.physical c.parameters (lift b) x * Spectrum.physical c.parameters a x) := by
    funext x
    rw [bValue, ← physical_spectrum c, mul_comm]
  rw [product, Spectrum.normalizedMean_cross c.parameters bReal (spectrum_hermitian c)]
  change _ = ∑ l ∈ (lift b).support, (lift b l * conj (a l)).re
  rw [hSum, Finset.sum_insert (by simpa using distinct), Finset.sum_singleton]
  have aNeg : a (-k) = conj (a k) := (Spectrum.hermitian_iff a).mp (spectrum_hermitian c) k
  rw [(Spectrum.hermitian_iff _).mp bReal k, aNeg, starRingEnd_self_apply]
  have coeffEq : lift b k = GraphFlux.ExactSpectrum.complexRadical (b k) :=
    GraphFlux.ExactSpectrum.lift_coeff b k
  rw [coeffEq, atPositive]
  have phases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases phases ph with rfl | rfl
  · rw [phaseVector_cos]
    change Real.sqrt 2 * (a k).re = _
    simp [Complex.mul_re, GraphFlux.ExactSpectrum.realRadical_apply]
    ring
  · rw [phaseVector_sin]
    change -(Real.sqrt 2 * (a k).im) = _
    simp [Complex.mul_re, GraphFlux.ExactSpectrum.realRadical_apply]
    ring

/-- Native mean square of the full and partitioned height spectra, in square
metres on the normalized periodic patch. -/
theorem meanSquares_eq (c : Trajectory) :
    realRadical (power (spectrum c)) = normalizedMean c.parameters (fun x => impulse c x ^ 2) ∧
    realRadical (power (retainedSpectrum c)) =
      normalizedMean c.parameters (fun x => retainedField c x ^ 2) ∧
    realRadical (power (generatedSpectrum c)) =
      normalizedMean c.parameters (fun x => generatedField c x ^ 2) := by
  have retained : Spectrum.Hermitian (lift (retainedSpectrum c)) := by
    rw [retainedSpectrum, lift_restrict]
    exact (spectrum_hermitian c).restrict _ Spectrum.inCatalogue_neg
  have generated : Spectrum.Hermitian (lift (generatedSpectrum c)) := by
    rw [generatedSpectrum, GraphFlux.ExactSpectrum.lift_omitted]
    exact (spectrum_hermitian c).omitted
  simp only [GraphFlux.ExactSpectrum.power_cast, ← Spectrum.normalizedMean_square c.parameters
    (spectrum_hermitian c), ← Spectrum.normalizedMean_square c.parameters retained,
    ← Spectrum.normalizedMean_square c.parameters generated, physical_spectrum, retainedField, generatedField,
    and_self]

theorem exactPower_nonneg (a : ExactSpectrum) : 0 ≤ realRadical (power a) := by
  rw [GraphFlux.ExactSpectrum.power_cast]
  exact Spectrum.power_nonneg _

theorem meanSquare_partition (c : Trajectory) :
    realRadical (power (retainedSpectrum c)) + realRadical (power (generatedSpectrum c)) =
      realRadical (power (spectrum c)) := by
  rw [retainedSpectrum, generatedSpectrum, GraphFlux.ExactSpectrum.power_cast,
    GraphFlux.ExactSpectrum.power_cast, GraphFlux.ExactSpectrum.power_cast, lift_restrict,
    GraphFlux.ExactSpectrum.lift_omitted]
  exact Spectrum.power_restrict_add_compl _ _

theorem retained_generated_orthogonal (c : Trajectory) :
    normalizedMean c.parameters (fun x => retainedField c x * generatedField c x) = 0 := by
  unfold retainedField generatedField retainedSpectrum generatedSpectrum
  rw [lift_restrict, GraphFlux.ExactSpectrum.lift_omitted]
  exact Spectrum.normalizedMean_restrict_compl c.parameters (spectrum_hermitian c)
    ((spectrum_hermitian c).restrict _ Spectrum.inCatalogue_neg) _ Spectrum.inCatalogue_neg
    (fun k outside => by simp [outside])

/-- The two signed Cartesian Fourier magnitudes for a single wave pair. -/
def pairPower (a : ExactSpectrum) (k : Wavevector) : Radical :=
  ((a k).re ^ 2 + (a k).im ^ 2) + ((a (-k)).re ^ 2 + (a (-k)).im ^ 2)

theorem pairPower_eq_phaseSquares {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a))
    (k : Wavevector) :
    realRadical (pairPower a k) = phaseVector a k 0 ^ 2 + phaseVector a k 1 ^ 2 := by
  have negative := (Spectrum.hermitian_iff _).mp real k
  have powerAt (l : Wavevector) :
      realRadical ((a l).re ^ 2 + (a l).im ^ 2) = Complex.normSq (lift a l) := by
    simp only [map_add, map_mul, Complex.normSq_apply, GraphFlux.ExactSpectrum.lift_coeff,
      GraphFlux.ExactSpectrum.complexRadical_re, GraphFlux.ExactSpectrum.complexRadical_im, pow_two]
  rw [pairPower, map_add, powerAt, powerAt, negative, Complex.normSq_conj,
    Complex.normSq_apply, phaseVector_cos, phaseVector_sin, neg_pow_two, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem power_eq_positivePairSum {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a))
    (zero : a 0 = 0) :
    power a = ∑ k ∈ positiveSupport a, pairPower a k := by
  classical
  let positive := positiveSupport a
  have cover : a.coeff.support = positive ∪ positive.image Neg.neg := by
    ext k
    simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image]
    change a k ≠ 0 ↔ _
    constructor
    · intro hk
      have nonzero : k ≠ 0 := fun h => hk (h ▸ zero)
      rcases positiveWave_or_neg k nonzero with hp | hn
      · exact Or.inl (mem_positiveSupport.2 ⟨hk, hp⟩)
      · exact Or.inr ⟨-k, mem_positiveSupport.2 ⟨(hermitian_coeff_nonzero real k).2 hk, hn⟩, neg_neg k⟩
    · rintro (hp | ⟨l, hl, rfl⟩)
      · exact (mem_positiveSupport.1 hp).1
      · exact (hermitian_coeff_nonzero real l).2 (mem_positiveSupport.1 hl).1
  have disjoint : Disjoint positive (positive.image Neg.neg) := by
    apply Finset.disjoint_left.2
    intro k hk hn
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    exact positiveWave_not_neg (mem_positiveSupport.1 hl).2 (mem_positiveSupport.1 hk).2
  change (∑ k ∈ a.coeff.support, ((a k).re ^ 2 + (a k).im ^ 2)) = _
  rw [cover, Finset.sum_union disjoint, Finset.sum_image neg_injective.injOn, ← Finset.sum_add_distrib]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
