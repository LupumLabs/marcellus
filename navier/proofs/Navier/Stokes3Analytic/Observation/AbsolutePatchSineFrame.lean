import Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion
import Navier.Stokes3Analytic.Reference.Supplier

/-! The exact sine-amplitude convention of the Hermite reference curve. Raw lattice indices
carry phase, signed physical indices carry the anisotropic multiplier, and both enter the
absolute patch expansion through the same finite reference. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame

open AbsolutePatchEndpoint AbsolutePatchPressure AbsolutePatchExpansion
open Navier.Stokes3Analytic.Reference
open scoped BigOperators

noncomputable section

/-- Phase in turns on the physical lattice image. Its off-lattice values are immaterial
to sums supported on the image. -/
def framePhase (K : Mode →+ Mode) (φ : Mode →+ ℝ) (l : Mode) : ℝ := φ (Function.invFun K l)

theorem framePhase_image (K : Mode →+ Mode) (φ : Mode →+ ℝ) (injective : Function.Injective K)
    (m : Mode) : framePhase K φ (K m) = φ m :=
  congrArg φ (Function.leftInverse_invFun injective m)

theorem framePhase_add (K : Mode →+ Mode) (φ : Mode →+ ℝ) (injective : Function.Injective K)
    {p q : Mode} (hp : p ∈ Set.range K) (hq : q ∈ Set.range K) :
    turnCharacter (framePhase K φ (p + q)) =
      turnCharacter (framePhase K φ p) * turnCharacter (framePhase K φ q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  rw [← map_add, framePhase_image K φ injective, framePhase_image K φ injective,
    framePhase_image K φ injective, map_add]
  simp only [turnCharacter, Trace.phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

def wave (L : Lengths) (l : Mode) (i : Fin 3) : ℝ := (l i : ℝ) / L.L i

/-- The native array stores the signed imaginary amplitude of each phase-free mode. -/
def imaginaryField (b : Mode → Fin 3 → ℝ) : Coeff :=
  fun l => WithLp.toLp 2 fun i => Complex.I * (b l i : ℂ)

def waveDot (L : Lengths) (l : Mode) (a : Fin 3 → ℝ) : ℝ := ∑ i, wave L l i * a i

/-- Each original ordered pair contributes once. The two imaginary factors reverse the
minus sign of the pressure multiplier. -/
def sinePressure (L : Lengths) (S : Finset Mode) (b : Mode → Fin 3 → ℝ) (l : Mode) : ℝ :=
  if l = 0 then 0 else
    (∑ pq ∈ orderedPairs S l, waveDot L l (b pq.1) * waveDot L l (b pq.2)) /
      (∑ i, wave L l i ^ 2)

theorem orderedPressure_imaginary (L : Lengths) (S : Finset Mode) (b : Mode → Fin 3 → ℝ) (l : Mode) :
    orderedPressure L S (imaginaryField b) l = (sinePressure L S b l : ℂ) := by
  by_cases hl : l = 0
  · simp [orderedPressure, sinePressure, hl]
  have linear (p : Mode) : (∑ i, frequency L l i * imaginaryField b p i) =
      Complex.I * (waveDot L l (b p) : ℂ) := by
    simp only [frequency, imaginaryField, waveDot, wave, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have numerator : (∑ pq ∈ orderedPairs S l, (∑ i, frequency L l i * imaginaryField b pq.1 i) *
      (∑ i, frequency L l i * imaginaryField b pq.2 i)) =
      -((∑ pq ∈ orderedPairs S l, waveDot L l (b pq.1) * waveDot L l (b pq.2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [linear, linear, mul_mul_mul_comm, Complex.I_mul_I, Complex.ofReal_mul, neg_one_mul]
  rw [orderedPressure, if_neg hl, numerator, neg_neg, sinePressure, if_neg hl]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, wave, frequency]

/-- The matrix convention used in the existing Hermite supplier. -/
def frequencyMap (K : Supplier.IntMatrix) : Mode →+ Mode where
  toFun := Supplier.frequency K
  map_zero' := by simp [Supplier.frequency]
  map_add' := Supplier.frequency_add K

/-- Raw signed index dotted against the three original phase turns. -/
def phaseMap (φ : Fin 3 → ℚ) : Mode →+ ℝ where
  toFun m := ∑ i, (m i : ℝ) * (φ i : ℝ)
  map_zero' := by simp
  map_add' m n := by simp [add_mul, Finset.sum_add_distrib]

theorem phaseMap_character (φ : Fin 3 → ℚ) (m : Mode) :
    turnCharacter (phaseMap φ m) = Residual.phase (fun i => (φ i : ℝ)) m := rfl

/-- Independent prescribed Fourier terms. Several labels may use the same physical mode. -/
structure Prescribed where
  labels : Finset ℕ
  mode : ℕ → Mode
  amplitude : ℕ → ℂ
  phase : ℕ → ℝ

/-- Signed imaginary amplitudes before the lattice translation, taken from the same Hermite rows. -/
def signedAmplitude {N M : ℕ} (K : Supplier.IntMatrix) (T : ℚ) (r : Supplier.Rows N M) (t : ℝ)
    (l : Mode) (i : Fin 3) : ℝ := (Supplier.reference K 0 T r t l i).im

theorem signedAmplitude_positive {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) (m : Supplier.Index N) (i : Fin 3) :
    signedAmplitude K T r t (Supplier.frequency K m.val) i = -(r m i).value (Supplier.cellWidth T M) t := by
  simp [signedAmplitude, Supplier.reference_positive determinant, Supplier.sineAmplitude,
    Residual.phase, Residual.phaseAngle]

theorem signedAmplitude_negative {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) (m : Supplier.Index N) (i : Fin 3) :
    signedAmplitude K T r t (-Supplier.frequency K m.val) i = (r m i).value (Supplier.cellWidth T M) t := by
  simp [signedAmplitude, Supplier.reference_negative determinant, Residual.phase, Residual.phaseAngle]

/-- At the admitted terminal time both signs recover the original rational endpoint word. -/
theorem terminal_amplitudes {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Supplier.Rows N M) (m : Supplier.Index N) (i : Fin 3) :
    signedAmplitude K T r (T : ℝ) (Supplier.frequency K m.val) i = -((r m i).nodes (Fin.last M) : ℝ) ∧
      signedAmplitude K T r (T : ℝ) (-Supplier.frequency K m.val) i = ((r m i).nodes (Fin.last M) : ℝ) := by
  have node := ((r m i).at_node cells (Supplier.cellWidth_pos horizon cells) (Fin.last M)).1
  rw [Fin.val_last, Supplier.cellWidth_horizon T cells] at node
  rw [signedAmplitude_positive determinant, signedAmplitude_negative determinant, node]
  exact ⟨rfl, rfl⟩

/-- All and only nonzero signed velocity rows on the supplier's finite physical carrier. -/
def signedCarrier {N M : ℕ} (K : Supplier.IntMatrix) (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) : Finset Mode :=
  (Supplier.carrier K N).filter fun l => signedAmplitude K T r t l ≠ 0

private theorem signedAmplitude_outside {N M : ℕ} (K : Supplier.IntMatrix) (T : ℚ)
    (r : Supplier.Rows N M) (t : ℝ) {l : Mode} (outside : l ∉ signedCarrier K T r t) :
    signedAmplitude K T r t l = 0 := by
  by_cases h : l ∈ Supplier.carrier K N
  · by_contra live
    exact outside (Finset.mem_filter.mpr ⟨h, live⟩)
  · have zero : Supplier.reference K 0 T r t l = 0 :=
      Supplier.packet_onCarrier K N _ l h
    funext i
    simp [signedAmplitude, zero]

/-- The source reference for one instant of the original Hermite curve. Its carrier removes
only exactly vanishing velocity amplitudes. -/
def hermiteReference {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    (φ : Fin 3 → ℚ) (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) (L : Lengths) (nu : ℝ)
    (p : Prescribed) : AbsolutePatchExpansion.Reference where
  L := L
  nu := nu
  S := signedCarrier K T r t
  z := imaginaryField (signedAmplitude K T r t)
  velocity_support l outside := by
    ext i
    simp [imaginaryField, signedAmplitude_outside K T r t outside]
  phase l := Int.fract (framePhase (frequencyMap K) (phaseMap φ) l)
  phase_add a ha b hb := by
    have preimage (l : Mode) (hl : l ∈ signedCarrier K T r t) : l ∈ Set.range (frequencyMap K) := by
      obtain ⟨n, hn, _⟩ := Supplier.carrier_raw (Finset.mem_filter.mp hl).1
      exact ⟨n, hn⟩
    simp only [character_fract]
    exact framePhase_add (frequencyMap K) (phaseMap φ) (Supplier.frequency_injective determinant)
      (preimage a ha) (preimage b hb)
  T := p.labels
  prescribedMode := p.mode
  prescribedAmplitude := p.amplitude
  prescribedPhase := p.phase

/-- The rephased, signed amplitude construction is the existing curve at every physical mode. -/
theorem hermiteReference_velocity {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    (φ : Fin 3 → ℚ) (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) (L : Lengths) (nu : ℝ) (p : Prescribed) :
    (hermiteReference determinant φ T r t L nu p).velocity = Supplier.reference K φ T r t := by
  have image (m : Mode) : framePhase (frequencyMap K) (phaseMap φ) (Supplier.frequency K m) =
      phaseMap φ m := framePhase_image (frequencyMap K) (phaseMap φ) (Supplier.frequency_injective determinant) m
  funext l
  ext i
  change turnCharacter (Int.fract (framePhase (frequencyMap K) (phaseMap φ) l)) *
    (Complex.I * (signedAmplitude K T r t l i : ℂ)) = Supplier.reference K φ T r t l i
  rw [character_fract]
  by_cases inside : l ∈ Supplier.carrier K N
  · rcases Finset.mem_union.mp inside with h | h
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
      rw [image, phaseMap_character, signedAmplitude_positive determinant, Supplier.reference_positive determinant]
      change _ = -Complex.I * Residual.phase (fun i => (φ i : ℝ)) m.val * _
      push_cast
      ring
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
      rw [signedAmplitude_negative determinant, Supplier.reference_negative determinant,
        ← Supplier.frequency_neg, image, phaseMap_character]
      change _ = Complex.I * Residual.phase (fun i => (φ i : ℝ)) (-m.val) * _
      ring
  · have zero : Supplier.reference K φ T r t l = 0 := Supplier.packet_onCarrier K N _ l inside
    have amplitude := signedAmplitude_outside K T r t
      (fun h => inside (Finset.mem_filter.mp h).1)
    simp [zero, amplitude]

/-- The reconstructed physical pressure of the same Hermite curve at every mode, with
the complete real-amplitude quotient and original raw-index translation phase. -/
theorem hermite_pressure {N M : ℕ} {K : Supplier.IntMatrix} (determinant : K.det ≠ 0)
    (φ : Fin 3 → ℚ) (T : ℚ) (r : Supplier.Rows N M) (t : ℝ) (L : Lengths) (nu : ℝ)
    (p : Prescribed) (l : Mode) :
    Pressure.pressure L (Supplier.reference K φ T r t) (Supplier.reference K φ T r t) l =
      turnCharacter (framePhase (frequencyMap K) (phaseMap φ) l) *
        (sinePressure L (signedCarrier K T r t) (signedAmplitude K T r t) l : ℂ) := by
  let R := hermiteReference determinant φ T r t L nu p
  have pressure := physical_pressure R l
  rw [show R.velocity = Supplier.reference K φ T r t from hermiteReference_velocity ..] at pressure
  change Pressure.pressure L _ _ l =
    turnCharacter (Int.fract (framePhase (frequencyMap K) (phaseMap φ) l)) *
      orderedPressure L _ (imaginaryField _) l at pressure
  rwa [character_fract, orderedPressure_imaginary] at pressure

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.framePhase_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.framePhase_add

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.orderedPressure_imaginary'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.orderedPressure_imaginary

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.terminal_amplitudes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.terminal_amplitudes

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.hermiteReference_velocity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.hermiteReference_velocity

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.hermite_pressure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame.hermite_pressure
