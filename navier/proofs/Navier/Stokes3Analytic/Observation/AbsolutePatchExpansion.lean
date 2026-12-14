import Navier.Stokes3Analytic.Observation.AbsolutePatchExpansionSources

/-! Complete signed endpoint expansion for the real components of absolute patch traction.
The finite indices retain their source mode, stress kind, and both lifted endpoint choices.
Only the shared character and the integer power of the physical scale enter the grouping key. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

open AbsolutePatchEndpoint AbsolutePatchPressure
open scoped BigOperators

noncomputable section

/-- A zero tangent harmonic has one span factor. A nonzero harmonic has its signed
start and end contributions, even when the two characters happen to coincide. -/
def endpointChoices (m : ℤ) : Finset Bool := if m = 0 then {false} else Finset.univ

theorem mem_endpointChoices (m : ℤ) (upper : Bool) :
    upper ∈ endpointChoices m ↔ m ≠ 0 ∨ upper = false := by
  by_cases hm : m = 0 <;> simp [endpointChoices, hm]

def tangentPower (m : ℤ) : ℤ := if m = 0 then 0 else -1

/-- The real endpoint multiplier retains the original signed harmonic in the denominator. -/
def edgeWeight (m : ℤ) (h : ℝ) (upper : Bool) : ℝ :=
  if m = 0 then h else (if upper then 1 else -1) / (m : ℝ)

def edgeTurns (m : ℤ) (s h : ℝ) (upper : Bool) : ℝ :=
  (m : ℝ) * (if upper then s + h else s)

private theorem character_add (t u : ℝ) :
    turnCharacter (t + u) = turnCharacter t * turnCharacter u := by
  simp only [turnCharacter, Trace.phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem endpoint_eq_sum (m : ℤ) (s h : ℝ) :
    endpoint m s h = ∑ upper ∈ endpointChoices m,
      (edgeWeight m h upper : ℂ) * scaleI ^ tangentPower m * turnCharacter (edgeTurns m s h upper) := by
  by_cases hm : m = 0
  · subst m
    simp [endpoint, endpointChoices, edgeWeight, tangentPower, edgeTurns, turnCharacter, Trace.phase]
  · simp only [endpoint, endpointChoices, edgeWeight, tangentPower, edgeTurns, if_neg hm,
      Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_intCast, zpow_neg_one]
    rw [scaleI, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- Each raw node records the full stress source and both tangent choices. -/
abbrev Node := Sigma fun _ : Source => Bool × Bool

def tangentFrequency (R : Reference) (G : Geometry) (s : Source) (t : Fin 2) : ℤ :=
  sourceMode R s (Trace.tangent G.axis t)

def nodes (R : Reference) (G : Geometry) : Finset Node :=
  (sources R).sigma fun s =>
    endpointChoices (tangentFrequency R G s 0) ×ˢ endpointChoices (tangentFrequency R G s 1)

def nodePower (R : Reference) (G : Geometry) (n : Node) : ℤ :=
  derivativeOrder n.1 + tangentPower (tangentFrequency R G n.1 0) + tangentPower (tangentFrequency R G n.1 1)

def liftedTurns (R : Reference) (G : Geometry) (n : Node) : ℝ :=
  sourcePhase R n.1 + (sourceMode R n.1 G.axis : ℝ) * G.plane +
    edgeTurns (tangentFrequency R G n.1 0) (G.start 0) (G.span 0) n.2.1 +
    edgeTurns (tangentFrequency R G n.1 1) (G.start 1) (G.span 1) n.2.2

def nodeCoefficient (R : Reference) (G : Geometry) (j : Fin 3) (n : Node) : ℂ :=
  (R.L.L (Trace.tangent G.axis 0) : ℂ) * (R.L.L (Trace.tangent G.axis 1) : ℂ) *
    (edgeWeight (tangentFrequency R G n.1 0) (G.span 0) n.2.1 : ℂ) *
    (edgeWeight (tangentFrequency R G n.1 1) (G.span 1) n.2.2 : ℂ) *
    stress R G j n.1 * Complex.I ^ nodePower R G n

/-- Reduce the combined source and lifted endpoint phase after forming the complete sum. -/
def normalizedTurns (R : Reference) (G : Geometry) (n : Node) : ℝ := Int.fract (liftedTurns R G n)

theorem character_fract (t : ℝ) : turnCharacter (Int.fract t) = turnCharacter t := by
  simpa only [Int.fract, Int.cast_neg, ← sub_eq_add_neg] using turnCharacter_add_int t (-⌊t⌋)

theorem normalizedTurns_mem (R : Reference) (G : Geometry) (n : Node) :
    0 ≤ normalizedTurns R G n ∧ normalizedTurns R G n < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem nodePower_bounds (R : Reference) (G : Geometry) (n : Node) :
    -2 ≤ nodePower R G n ∧ nodePower R G n ≤ 1 := by
  have order : 0 ≤ derivativeOrder n.1 ∧ derivativeOrder n.1 ≤ 1 := by
    rcases n with ⟨(m | m) | k, e⟩ <;> simp [derivativeOrder]
  have bounds (m : ℤ) : -1 ≤ tangentPower m ∧ tangentPower m ≤ 0 := by
    unfold tangentPower
    split <;> decide
  have := bounds (tangentFrequency R G n.1 0)
  have := bounds (tangentFrequency R G n.1 1)
  unfold nodePower
  omega

/-- Relabel the same physical patch by integer turns in its plane and both tangent starts. -/
def Geometry.lift (G : Geometry) (p : ℤ) (k : Fin 2 → ℤ) : Geometry :=
  { G with plane := G.plane + p, start := fun i => G.start i + k i }

private theorem edgeTurns_lift (m : ℤ) (s h : ℝ) (upper : Bool) (k : ℤ) :
    edgeTurns m (s + k) h upper = edgeTurns m s h upper + ((m * k : ℤ) : ℝ) := by
  cases upper <;> simp [edgeTurns] <;> ring

/-- Integer lifts leave the normalized, combined phase of every individual source node fixed. -/
theorem normalizedTurns_lift (R : Reference) (G : Geometry) (n : Node) (p : ℤ) (k : Fin 2 → ℤ) :
    normalizedTurns R (G.lift p k) n = normalizedTurns R G n := by
  let shift := sourceMode R n.1 G.axis * p + tangentFrequency R G n.1 0 * k 0 +
    tangentFrequency R G n.1 1 * k 1
  have lift : liftedTurns R (G.lift p k) n = liftedTurns R G n + (shift : ℝ) := by
    simp only [liftedTurns, Geometry.lift, tangentFrequency, edgeTurns_lift, shift, Int.cast_add,
      Int.cast_mul]
    ring
  rw [normalizedTurns, lift, Int.fract_add_intCast]
  rfl

private theorem combine_powers (d p q : ℤ) :
    scaleI ^ d * scaleI ^ p * scaleI ^ q =
      (((2 * Real.pi) ^ (d + p + q) : ℝ) : ℂ) * Complex.I ^ (d + p + q) := by
  rw [← zpow_add₀ scaleI_ne_zero, ← zpow_add₀ scaleI_ne_zero, scaleI, mul_zpow, Complex.ofReal_zpow]

/-- Every complex traction component is the sum of the complete, labelled endpoint expansion. -/
theorem traction_eq_nodes (R : Reference) (G : Geometry) (j : Fin 3) :
    R.traction G j = ∑ n ∈ nodes R G,
      nodeCoefficient R G j n * (((2 * Real.pi) ^ nodePower R G n : ℝ) : ℂ) *
        turnCharacter (normalizedTurns R G n) := by
  rw [traction_eq_sources, nodes, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Geometry.moment, patchMoment, endpoint_eq_sum, endpoint_eq_sum, Finset.sum_product]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [normalizedTurns, character_fract, liftedTurns, character_add, nodeCoefficient,
    nodePower, tangentFrequency]
  have powers := combine_powers (derivativeOrder s) (tangentPower (sourceMode R s (Trace.tangent G.axis 0)))
    (tangentPower (sourceMode R s (Trace.tangent G.axis 1)))
  linear_combination
    (R.L.L (Trace.tangent G.axis 0) : ℂ) * (R.L.L (Trace.tangent G.axis 1) : ℂ) *
      turnCharacter (sourcePhase R s) * turnCharacter ((sourceMode R s G.axis : ℝ) * G.plane) *
      (edgeWeight (sourceMode R s (Trace.tangent G.axis 0)) (G.span 0) u : ℂ) *
      turnCharacter (edgeTurns (sourceMode R s (Trace.tangent G.axis 0)) (G.start 0) (G.span 0) u) *
      (edgeWeight (sourceMode R s (Trace.tangent G.axis 1)) (G.span 1) w : ℂ) *
      turnCharacter (edgeTurns (sourceMode R s (Trace.tangent G.axis 1)) (G.start 1) (G.span 1) w) *
      stress R G j s * powers

/-- Each sine and cosine term retains the node that generated it. -/
abbrev Term := Node × Bool

def terms (R : Reference) (G : Geometry) : Finset Term := nodes R G ×ˢ Finset.univ

theorem mem_terms (R : Reference) (G : Geometry) (t : Term) :
    t ∈ terms R G ↔ t.1.1 ∈ sources R ∧
      (tangentFrequency R G t.1.1 0 ≠ 0 ∨ t.1.2.1 = false) ∧
      (tangentFrequency R G t.1.1 1 ≠ 0 ∨ t.1.2.2 = false) := by
  simp [terms, nodes, mem_endpointChoices]

/-- The sine lane has `imaginary = true`. Its signed coefficient is minus the imaginary part. -/
structure Key where
  power : ℤ
  turns : ℝ
  imaginary : Bool
  deriving DecidableEq

def key (R : Reference) (G : Geometry) (t : Term) : Key :=
  ⟨nodePower R G t.1, normalizedTurns R G t.1, t.2⟩

def coefficient (R : Reference) (G : Geometry) (j : Fin 3) (t : Term) : ℝ :=
  if t.2 then -(nodeCoefficient R G j t.1).im else (nodeCoefficient R G j t.1).re

def value (k : Key) : ℝ :=
  (2 * Real.pi) ^ k.power * (if k.imaginary then Real.sin (2 * Real.pi * k.turns)
    else Real.cos (2 * Real.pi * k.turns))

/-- The real physical component equals the sum of the two signed lanes of every endpoint. -/
theorem traction_eq_terms (R : Reference) (G : Geometry) (j : Fin 3) :
    (R.traction G j).re = ∑ t ∈ terms R G, coefficient R G j t * value (key R G t) := by
  rw [traction_eq_nodes, Complex.re_sum, terms, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Fintype.sum_bool, key, coefficient, value, if_true, Bool.false_eq_true, if_false,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, turnCharacter, Trace.phase,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Precisely the keys attained by the raw expansion. -/
def groupKeys (R : Reference) (G : Geometry) : Finset Key := (terms R G).image (key R G)

def groupCoefficient (R : Reference) (G : Geometry) (j : Fin 3) (k : Key) : ℝ :=
  AbsolutePatchGrouping.coefficientSum (terms R G) (key R G) (coefficient R G j) k

theorem keys_cover (R : Reference) (G : Geometry) {t : Term} (ht : t ∈ terms R G) :
    key R G t ∈ groupKeys R G := Finset.mem_image_of_mem _ ht

/-- Exact signed cancellation takes place within each complete coefficient fiber before any
character or physical scale is enclosed. -/
theorem traction_eq_grouped (R : Reference) (G : Geometry) (j : Fin 3) :
    (R.traction G j).re = ∑ k ∈ groupKeys R G, groupCoefficient R G j k * value k :=
  (traction_eq_terms R G j).trans
    (AbsolutePatchGrouping.exact_sum_by_key (terms R G) (groupKeys R G) (key R G)
      (coefficient R G j) value (fun _ ht => keys_cover R G ht)).symm

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.normalizedTurns_lift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.normalizedTurns_lift

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.nodePower_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.nodePower_bounds

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.mem_terms'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.mem_terms

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.traction_eq_grouped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion.traction_eq_grouped
