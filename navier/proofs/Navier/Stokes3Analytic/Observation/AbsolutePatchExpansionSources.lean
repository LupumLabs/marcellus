import Navier.Stokes3Analytic.Observation.AbsolutePatch

/-! Finite sources for the signed endpoint expansion. Velocity amplitudes may have a shared
translation phase, while prescribed Fourier terms carry their own labels and phase offsets. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

open AbsolutePatchEndpoint AbsolutePatchPressure
open scoped BigOperators

noncomputable section

/-- Original signed velocity modes and prescribed pressure terms in the physical frame.
Only the phase characters at the velocity pair sums must respect addition. -/
structure Reference where
  L : Lengths
  nu : ℝ
  S : Finset Mode
  z : Coeff
  velocity_support : ∀ m ∉ S, z m = 0
  phase : Mode → ℝ
  phase_add : ∀ p ∈ S, ∀ q ∈ S, turnCharacter (phase (p + q)) =
    turnCharacter (phase p) * turnCharacter (phase q)
  T : Finset ℕ
  prescribedMode : ℕ → Mode
  prescribedAmplitude : ℕ → ℂ
  prescribedPhase : ℕ → ℝ

/-- An oriented rectangle specified in unwrapped turns. -/
structure Geometry where
  axis : Fin 3
  positive : Bool
  plane : ℝ
  start : Fin 2 → ℝ
  span : Fin 2 → ℝ
  span_nonneg : ∀ j, 0 ≤ span j

def Geometry.patch (G : Geometry) (L : Lengths) : Trace.Patch :=
  Trace.Patch.ofTurns L G.axis G.positive G.plane G.start G.span G.span_nonneg

def Geometry.moment (G : Geometry) (L : Lengths) : Mode → ℂ :=
  patchMoment L G.axis G.plane G.start G.span

def Geometry.orientation (G : Geometry) : ℂ := if G.positive then 1 else -1

def Reference.velocity (R : Reference) : Coeff :=
  fun m => turnCharacter (R.phase m) • R.z m

def Reference.f (R : Reference) (m : Mode) : ℂ :=
  ∑ k ∈ R.T with R.prescribedMode k = m, R.prescribedAmplitude k * turnCharacter (R.prescribedPhase k)

/-- The physical, unaveraged traction of the reference, including its prescribed pressure. -/
def Reference.traction (R : Reference) (G : Geometry) : EuclideanSpace ℂ (Fin 3) :=
  Trace.traction R.nu R.L (G.patch R.L) R.velocity
    (Pressure.pressure R.L R.velocity R.velocity + R.f)

theorem Reference.velocity_supported (R : Reference) (m : Mode) (hm : m ∉ R.S) :
    R.velocity m = 0 := by simp [Reference.velocity, R.velocity_support m hm]

theorem Reference.prescribed_supported (R : Reference) (m : Mode) (hm : m ∉ R.T.image R.prescribedMode) :
    R.f m = 0 := by
  have empty : (R.T.filter fun k => R.prescribedMode k = m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hm (Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩)
  simp only [Reference.f, empty, Finset.sum_empty]

/-- The complete ordered pressure quotient, in terms of the phase-free amplitudes. -/
def orderedPressure (L : Lengths) (S : Finset Mode) (z : Coeff) (m : Mode) : ℂ :=
  if m = 0 then 0 else
    -(∑ pq ∈ orderedPairs S m,
      (∑ i, frequency L m i * z pq.1 i) * (∑ i, frequency L m i * z pq.2 i)) /
      (∑ i, frequency L m i ^ 2)

theorem orderedPressure_eq_six (L : Lengths) (S : Finset Mode) (z : Coeff) (m : Mode) :
    orderedPressure L S z m = sixChannelPressure L S z m := by
  simp only [orderedPressure, sixChannelPressure, sum_pairs_eq_sixNumerator]

/-- The common character factors from the ordered convolution, also at mode zero. -/
theorem rephase_pressure (R : Reference) (m : Mode) :
    sixChannelPressure R.L R.S R.velocity m =
      turnCharacter (R.phase m) * orderedPressure R.L R.S R.z m := by
  rw [← orderedPressure_eq_six]
  by_cases hm : m = 0
  · simp [orderedPressure, hm]
  let A (p : Mode) := ∑ i, frequency R.L m i * R.z p i
  have linear (p : Mode) : (∑ i, frequency R.L m i * R.velocity p i) =
      turnCharacter (R.phase p) * A p := by
    simp only [A, Reference.velocity, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have numerator :
      (∑ pq ∈ orderedPairs R.S m, (∑ i, frequency R.L m i * R.velocity pq.1 i) *
        (∑ i, frequency R.L m i * R.velocity pq.2 i)) =
      turnCharacter (R.phase m) * ∑ pq ∈ orderedPairs R.S m, A pq.1 * A pq.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    obtain ⟨hp, hq, sum⟩ := mem_orderedPairs.mp hpq
    have phases := R.phase_add pq.1 hp pq.2 hq
    rw [sum] at phases
    rw [linear, linear, phases]
    ring
  simp only [orderedPressure, if_neg hm, numerator, A]
  ring

theorem physical_pressure (R : Reference) (m : Mode) :
    Pressure.pressure R.L R.velocity R.velocity m =
      turnCharacter (R.phase m) * orderedPressure R.L R.S R.z m :=
  (pressure_eq_sixChannelPressure R.velocity_supported R.L m).trans (rephase_pressure R m)

/-- Ordered pressure uses the entire pair-sum carrier. A prescribed term retains its
own label, including when another prescribed term or a velocity pair has the same mode. -/
abbrev Source := (Mode ⊕ Mode) ⊕ ℕ

def sources (R : Reference) : Finset Source := (R.S.disjSum (pressureCarrier R.S)).disjSum R.T

def sourceMode (R : Reference) : Source → Mode
  | .inl (.inl m) | .inl (.inr m) => m
  | .inr k => R.prescribedMode k

def sourcePhase (R : Reference) : Source → ℝ
  | .inl (.inl m) | .inl (.inr m) => R.phase m
  | .inr k => R.prescribedPhase k

def derivativeOrder : Source → ℤ
  | .inl (.inl _) => 1
  | _ => 0

def pressureSign (G : Geometry) (j : Fin 3) : ℂ :=
  if j = G.axis then -G.orientation else 0

/-- Signed component stress before the common viscous derivative factor `2πi`. -/
def stress (R : Reference) (G : Geometry) (j : Fin 3) : Source → ℂ
  | .inl (.inl m) => G.orientation * R.nu *
      (frequency R.L m G.axis * R.z m j + R.z m G.axis * frequency R.L m j)
  | .inl (.inr m) => pressureSign G j * orderedPressure R.L R.S R.z m
  | .inr k => pressureSign G j * R.prescribedAmplitude k

def scaleI : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

theorem scaleI_ne_zero : scaleI ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem shear_component (R : Reference) (G : Geometry) (m : Mode) (j : Fin 3) :
    Trace.shear R.L G.axis m (R.velocity m) j =
      ((2 * Real.pi : ℝ) : ℂ) * turnCharacter (R.phase m) *
        (frequency R.L m G.axis * R.z m j + R.z m G.axis * frequency R.L m j) := by
  simp only [Trace.shear, Bilinear.kappaC, Reference.velocity, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, kappa_apply, frequency]
  push_cast
  ring

private theorem sum_totalPressure (R : Reference) (M : Mode → ℂ) :
    (∑ m ∈ pressureCarrier R.S ∪ R.T.image R.prescribedMode,
      M m * (sixChannelPressure R.L R.S R.velocity m + R.f m)) =
      (∑ m ∈ pressureCarrier R.S, M m * (turnCharacter (R.phase m) * orderedPressure R.L R.S R.z m)) +
      ∑ k ∈ R.T, M (R.prescribedMode k) * (R.prescribedAmplitude k * turnCharacter (R.prescribedPhase k)) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← rephase_pressure]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro m _ outside
    rw [← pressure_eq_sixChannelPressure R.velocity_supported, pressure_eq_zero_outside
      R.velocity_supported R.L outside, mul_zero]
  · calc
      _ = ∑ m ∈ pressureCarrier R.S ∪ R.T.image R.prescribedMode,
          ∑ k ∈ R.T with R.prescribedMode k = m,
            M (R.prescribedMode k) * (R.prescribedAmplitude k * turnCharacter (R.prescribedPhase k)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Reference.f, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun k hk => Finset.mem_union_right _ (Finset.mem_image_of_mem R.prescribedMode hk)) _

/-- The physical component is a finite sum of labelled stresses, with each source phase
kept separate from the geometry. -/
theorem traction_eq_sources (R : Reference) (G : Geometry) (j : Fin 3) :
    R.traction G j = ∑ s ∈ sources R, G.moment R.L (sourceMode R s) *
      scaleI ^ derivativeOrder s * stress R G j s * turnCharacter (sourcePhase R s) := by
  have oriented : (Trace.Patch.ofTurns R.L G.axis G.positive G.plane G.start G.span G.span_nonneg).sign =
      G.orientation := rfl
  rw [Reference.traction, Geometry.patch, AbsolutePatch.traction_eq_finite
    R.velocity_supported R.prescribed_supported, sources, Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.single_apply, oriented, derivativeOrder, zpow_one, zpow_zero,
    mul_one, sourceMode, sourcePhase, stress, Geometry.moment]
  rw [sum_totalPressure, Finset.mul_sum, add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    rw [shear_component, scaleI]
    ring
  · have normal (w : ℂ) :
        -(G.orientation * w) * (if j = G.axis then 1 else 0) = pressureSign G j * w := by
      by_cases h : j = G.axis <;> simp [h, pressureSign]
    rw [normal, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.physical_pressure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.physical_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.traction_eq_sources'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.traction_eq_sources
