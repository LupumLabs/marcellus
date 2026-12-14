import Max.Remeshing.RemeshingObservationMemory
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Reusable observation memory for midpoint evolution

A fixed nonzero midpoint duration and its generator have the same invariant
subspaces on a finite-dimensional direction space. The largest invariant
subspace inside the output kernel is the kernel of the unrestricted observation
stack. A closed encoder also inherits the original isometry on its reachable range.
-/

namespace Max.RemeshingMidpointObservability

set_option autoImplicit false

open LinearMap (BilinForm)
open RemeshingObservationMemory (futureExposure kernelMemory)
open WorkCurlCondensation (StationarySection)

variable {K V S T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

/-- The output at every nonnegative power of the advance, including power zero. -/
def temporalObservation (observe : V →ₗ[K] T) (advance : Module.End K V) : V →ₗ[K] (ℕ → T) :=
  LinearMap.pi fun n => observe.comp (advance ^ n)

@[simp] theorem temporalObservation_apply (observe : V →ₗ[K] T) (advance : Module.End K V)
    (x : V) (n : ℕ) : temporalObservation observe advance x n = observe ((advance ^ n) x) := rfl

theorem mem_temporalObservation_ker (observe : V →ₗ[K] T) (advance : Module.End K V) (x : V) :
    x ∈ (temporalObservation observe advance).ker ↔ ∀ n : ℕ, observe ((advance ^ n) x) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

theorem temporalObservation_ker_le (observe : V →ₗ[K] T) (advance : Module.End K V) :
    (temporalObservation observe advance).ker ≤ observe.ker := by
  intro x hx
  simpa only [LinearMap.mem_ker, pow_zero, Module.End.one_apply] using
    (mem_temporalObservation_ker observe advance x).mp hx 0

theorem temporalObservation_ker_invariant (observe : V →ₗ[K] T) (advance : Module.End K V) :
    (temporalObservation observe advance).ker ≤ (temporalObservation observe advance).ker.comap advance := by
  intro x hx
  change advance x ∈ (temporalObservation observe advance).ker
  rw [mem_temporalObservation_ker] at hx ⊢
  intro n
  simpa only [pow_succ, Module.End.mul_apply] using hx (n + 1)

/-- The observation kernel contains every invariant subspace hidden by the output. -/
theorem le_temporalObservation_ker_of_invariant (observe : V →ₗ[K] T) (advance : Module.End K V)
    {W : Submodule K V} (hidden : W ≤ observe.ker) (invariant : W ≤ W.comap advance) :
    W ≤ (temporalObservation observe advance).ker := by
  intro x hx
  rw [mem_temporalObservation_ker]
  intro n
  apply LinearMap.mem_ker.mp
  apply hidden
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact invariant ih

/-- The first `length` reads, with the initial observation at index zero. -/
def prefixObservation (observe : V →ₗ[K] T) (advance : Module.End K V) (length : ℕ) :
    V →ₗ[K] (Fin length → T) :=
  LinearMap.pi fun i => observe.comp (advance ^ (i : ℕ))

@[simp] theorem prefixObservation_apply (observe : V →ₗ[K] T) (advance : Module.End K V)
    {length : ℕ} (x : V) (i : Fin length) :
    prefixObservation observe advance length x i = observe ((advance ^ (i : ℕ)) x) := rfl

/-- The first `dim V` reads determine every later read. Cayley–Hamilton reduces
each later power to a linear combination of the powers in that prefix. -/
theorem prefixObservation_ker_finrank_eq [FiniteDimensional K V]
    (observe : V →ₗ[K] T) (advance : Module.End K V) :
    (prefixObservation observe advance (Module.finrank K V)).ker =
      (temporalObservation observe advance).ker := by
  apply le_antisymm
  · intro x hx
    rw [mem_temporalObservation_ker]
    intro n
    let residue := (Polynomial.X : Polynomial K) ^ n %ₘ advance.charpoly
    have reduce : advance ^ n = Polynomial.aeval advance residue :=
      advance.pow_eq_aeval_mod_charpoly n
    by_cases constant : advance.charpoly = 1
    · simp only [residue, constant, Polynomial.modByMonic_one, map_zero] at reduce
      rw [reduce, LinearMap.zero_apply, map_zero]
    · have degree : residue.natDegree < Module.finrank K V := by
        rw [← advance.charpoly_natDegree]
        exact Polynomial.natDegree_modByMonic_lt _ advance.charpoly_monic constant
      rw [reduce, Polynomial.aeval_eq_sum_range' degree, LinearMap.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hidden : observe ((advance ^ i) x) = 0 := by
        simpa only [prefixObservation_apply, Fin.val_mk, Pi.zero_apply] using
          congrFun (LinearMap.mem_ker.mp hx) ⟨i, Finset.mem_range.mp hi⟩
      simp only [LinearMap.smul_apply, map_smul, hidden, smul_zero]
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    exact (mem_temporalObservation_ker observe advance x).mp hx i

/-- An exact reduced generator carries any full midpoint pair to the corresponding
midpoint equation on encoded values. -/
theorem midpoint_pair_of_factor (encoder : V →ₗ[K] S) (generator : Module.End K V)
    (reduced : Module.End K S) (factor : encoder.comp generator = reduced.comp encoder)
    {before after : V} {halfDuration : K}
    (midpoint : after - before = halfDuration • generator (after + before)) :
    encoder after - encoder before = halfDuration • reduced (encoder after + encoder before) := by
  have agrees (x : V) : encoder (generator x) = reduced (encoder x) := LinearMap.congr_fun factor x
  rw [← map_sub, midpoint, map_smul, agrees, map_add]

section Midpoint

variable [FiniteDimensional K V] [CharZero K]

/-- The implicit midpoint equation at a nonzero half-duration gives exactly the
same invariant subspaces as its generator. The equation supplies the invertible
factors `I - c • A` and `U + I` through their product `2 • I`. -/
theorem midpoint_invariant_iff (W : Submodule K V) (generator step : Module.End K V)
    {halfDuration : K} (nonzero : halfDuration ≠ 0)
    (midpoint : ∀ x, step x - x = halfDuration • generator (step x + x)) :
    W ≤ W.comap step ↔ W ≤ W.comap generator := by
  let denominator : Module.End K V := 1 - halfDuration • generator
  let stepSum : Module.End K V := step + 1
  have scaledIdentity (x : V) : denominator (stepSum x) = (2 : K) • x := by
    change (step x + x) - halfDuration • generator (step x + x) = (2 : K) • x
    rw [← midpoint x, two_smul]
    abel
  have sumInjective : Function.Injective stepSum := by
    intro x y same
    have scaled := congrArg denominator same
    simp only [scaledIdentity] at scaled
    exact (smul_right_inj (two_ne_zero : (2 : K) ≠ 0)).mp scaled
  have denominatorSurjective : Function.Surjective denominator := by
    intro x
    refine ⟨stepSum ((2 : K)⁻¹ • x), ?_⟩
    rw [scaledIdentity, smul_inv_smul₀ two_ne_zero]
  have denominatorInjective := LinearMap.injective_iff_surjective.mpr denominatorSurjective
  constructor
  · intro invariant x hx
    have sumInvariant (y : V) (hy : y ∈ W) : stepSum y ∈ W :=
      W.add_mem (invariant hy) hy
    obtain ⟨y, hy, preimage⟩ :=
      (LinearMap.injOn_iff_surjOn sumInvariant).mp sumInjective.injOn hx
    have difference : halfDuration • generator (stepSum y) ∈ W := by
      change halfDuration • generator (step y + y) ∈ W
      rw [← midpoint y]
      exact W.sub_mem (invariant hy) hy
    rw [preimage] at difference
    exact (W.smul_mem_iff nonzero).mp difference
  · intro invariant x hx
    change step x ∈ W
    have denominatorInvariant (y : V) (hy : y ∈ W) : denominator y ∈ W :=
      W.sub_mem hy (W.smul_mem halfDuration (invariant hy))
    obtain ⟨y, hy, preimage⟩ := (LinearMap.injOn_iff_surjOn denominatorInvariant).mp
      denominatorInjective.injOn (W.smul_mem (2 : K) hx)
    have same : y = stepSum x := denominatorInjective (preimage.trans (scaledIdentity x).symm)
    have difference : stepSum x - x ∈ W := W.sub_mem (same ▸ hy) hx
    simpa only [stepSum, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_right] using difference

/-- The entire forward observation stack has the same hidden directions for the
generator and for one arbitrarily repeatable nonzero midpoint duration. -/
theorem midpoint_observation_kernel_eq (observe : V →ₗ[K] T) (generator step : Module.End K V)
    {halfDuration : K} (nonzero : halfDuration ≠ 0)
    (midpoint : ∀ x, step x - x = halfDuration • generator (step x + x)) :
    (temporalObservation observe step).ker = (temporalObservation observe generator).ker := by
  apply le_antisymm
  · apply le_temporalObservation_ker_of_invariant observe generator (temporalObservation_ker_le observe step)
    exact (midpoint_invariant_iff _ generator step nonzero midpoint).mp
      (temporalObservation_ker_invariant observe step)
  · apply le_temporalObservation_ker_of_invariant observe step (temporalObservation_ker_le observe generator)
    exact (midpoint_invariant_iff _ generator step nonzero midpoint).mpr
      (temporalObservation_ker_invariant observe generator)

/-- Either unrestricted stack requires the same number of additional amplitudes
relative to a declared current encoder. -/
theorem midpoint_observation_future_exposure_eq (source : V →ₗ[K] S) (observe : V →ₗ[K] T)
    (generator step : Module.End K V) {halfDuration : K} (nonzero : halfDuration ≠ 0)
    (midpoint : ∀ x, step x - x = halfDuration • generator (step x + x)) :
    futureExposure source (temporalObservation observe step) =
      futureExposure source (temporalObservation observe generator) := by
  have same : (kernelMemory source (temporalObservation observe step)).ker =
      (kernelMemory source (temporalObservation observe generator)).ker := by
    simp only [kernelMemory, LinearMap.ker_comp, midpoint_observation_kernel_eq observe generator step nonzero midpoint]
  have stepRank := (kernelMemory source (temporalObservation observe step)).finrank_range_add_finrank_ker
  have generatorRank := (kernelMemory source (temporalObservation observe generator)).finrank_range_add_finrank_ker
  rw [same] at stepRank
  exact Nat.add_right_cancel (stepRank.trans generatorRank.symm)

end Midpoint

/-- A fixed encoder can be refreshed on its reachable range exactly when its kernel is invariant. -/
theorem existsUnique_range_advance_iff (source : V →ₗ[K] S) (advance : Module.End K V) :
    (∃! F : source.range →ₗ[K] source.range,
      F.comp source.rangeRestrict = source.rangeRestrict.comp advance) ↔
      source.ker ≤ source.ker.comap advance := by
  constructor
  · rintro ⟨F, factor, _⟩
    simpa only [factor, LinearMap.ker_comp, LinearMap.ker_rangeRestrict] using
      source.rangeRestrict.ker_le_ker_comp F
  · intro closed
    have inclusion : source.rangeRestrict.ker ≤ (source.rangeRestrict.comp advance).ker := by
      simpa only [LinearMap.ker_comp, LinearMap.ker_rangeRestrict] using closed
    obtain ⟨F, factor⟩ := ExclusionCompleteness.exists_factor_of_ker_le
      source.rangeRestrict (source.rangeRestrict.comp advance) inclusion
    refine ⟨F, factor, ?_⟩
    intro G hG
    apply LinearMap.ext
    intro s
    obtain ⟨x, rfl⟩ := source.surjective_rangeRestrict s
    exact (LinearMap.congr_fun hG x).trans (LinearMap.congr_fun factor x).symm

section Charge

variable [LinearOrder K] [IsStrictOrderedRing K]
variable {B : BilinForm K V} {source : V →ₗ[K] S} {target : V →ₗ[K] T}

/-- An energy-preserving advance followed by a factored read contracts the
original energy charge when the target encoder changes. -/
theorem evolved_transition_charge_le (old : StationarySection B source.rangeRestrict)
    (new : StationarySection B target.rangeRestrict) (psd : B.IsPosSemidef)
    (advance : Module.End K V) (preserves : ∀ x, B (advance x) (advance x) = B x x)
    {F : source.range →ₗ[K] target.range}
    (factor : F.comp source.rangeRestrict = target.rangeRestrict.comp advance) (s : source.range) :
    new.reducedForm (F s) (F s) ≤ old.reducedForm s s := by
  have agrees : target.rangeRestrict (advance (old.lift s)) = F s := by
    rw [← LinearMap.comp_apply, ← factor, LinearMap.comp_apply, old.project]
  simpa only [agrees, preserves, StationarySection.reducedForm_apply] using
    new.minimal psd (advance (old.lift s))

/-- A closed encoder for an invertible original isometry has an invertible
advance on its reachable range that preserves the original quotient charge. -/
theorem closed_range_advance_isometry [FiniteDimensional K V]
    (lift : StationarySection B source.rangeRestrict) (psd : B.IsPosSemidef)
    (advance : V ≃ₗ[K] V) (preserves : ∀ x, B (advance x) (advance x) = B x x)
    (closed : source.ker ≤ source.ker.comap advance.toLinearMap) :
    ∃ F : source.range ≃ₗ[K] source.range,
      F.toLinearMap.comp source.rangeRestrict = source.rangeRestrict.comp advance.toLinearMap ∧
      ∀ s, lift.reducedForm (F s) (F s) = lift.reducedForm s s := by
  obtain ⟨F, factor, _⟩ := (existsUnique_range_advance_iff source advance.toLinearMap).mpr closed
  have agrees (x : V) : F (source.rangeRestrict x) = source.rangeRestrict (advance x) :=
    LinearMap.congr_fun factor x
  have surjective : Function.Surjective F := by
    intro s
    obtain ⟨x, rfl⟩ := source.surjective_rangeRestrict s
    refine ⟨source.rangeRestrict (advance.symm x), ?_⟩
    rw [agrees, advance.apply_symm_apply]
  have injective := LinearMap.injective_iff_surjective.mpr surjective
  refine ⟨LinearEquiv.ofBijective F ⟨injective, surjective⟩, factor, fun s => le_antisymm ?_ ?_⟩
  · exact evolved_transition_charge_le lift lift psd advance.toLinearMap preserves factor s
  · change lift.reducedForm s s ≤ lift.reducedForm (F s) (F s)
    let back := advance.symm (lift.lift (F s))
    have oldState : source.rangeRestrict back = s := by
      apply injective
      rw [agrees]
      simp only [back, advance.apply_symm_apply, lift.project]
    have oldEnergy : B back back = lift.reducedForm (F s) (F s) := by
      rw [← preserves back]
      simp only [back, advance.apply_symm_apply, StationarySection.reducedForm_apply]
    simpa only [oldState, oldEnergy] using lift.minimal psd back

end Charge

end Max.RemeshingMidpointObservability

/-- info: 'Max.RemeshingMidpointObservability.prefixObservation_ker_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.prefixObservation_ker_finrank_eq

/-- info: 'Max.RemeshingMidpointObservability.midpoint_pair_of_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.midpoint_pair_of_factor

/-- info: 'Max.RemeshingMidpointObservability.midpoint_invariant_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.midpoint_invariant_iff

/-- info: 'Max.RemeshingMidpointObservability.midpoint_observation_kernel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.midpoint_observation_kernel_eq

/-- info: 'Max.RemeshingMidpointObservability.midpoint_observation_future_exposure_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.midpoint_observation_future_exposure_eq

/-- info: 'Max.RemeshingMidpointObservability.existsUnique_range_advance_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.existsUnique_range_advance_iff

/-- info: 'Max.RemeshingMidpointObservability.evolved_transition_charge_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.evolved_transition_charge_le

/-- info: 'Max.RemeshingMidpointObservability.closed_range_advance_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointObservability.closed_range_advance_isometry
