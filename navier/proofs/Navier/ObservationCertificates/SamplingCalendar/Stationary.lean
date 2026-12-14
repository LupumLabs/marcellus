import Navier.ObservationCertificates.SamplingCalendar
import Navier.ObservationCertificates.ResidualOrbit
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A finite boundary functional for a fixed stationary source

The source's forward operator acts on future readouts. Past samples define a linear functional on
the powers of the chosen centered readout. Restricting this functional to their span removes all
directions that future observations cannot test. A vector relation among source powers also gives
a finite test consisting entirely of physical singleton observations.
-/

namespace Navier.ObservationCertificates.SamplingCalendar

open ProjectedRate ResidualMemory ResidualOrbit StationaryKernel
open scoped BigOperators

variable {S : Type*} [Fintype S] (K : StationaryKernel S) (r : S → ℝ)

/-- Pair a future readout with the fixed past readout under the original stationary weights. -/
def sourceOutput : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun := pairing K r
  map_add' f h := by
    simp only [pairing, average, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [pairing, average, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm]

/-- The past as a functional on source readouts at the cursor. -/
def history : Calendar ℝ → (S → ℝ) →ₗ[ℝ] ℝ
  | [] => 0
  | (a, w) :: p => w • (sourceOutput K r).comp ((sourceAction K) ^ a) + history p

theorem history_apply (p : Calendar ℝ) (f : S → ℝ) :
    history K r p f = weightedSum p (fun a => pairing K r (power K a f)) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change e.2 * pairing K r ((sourceAction K ^ e.1) f) + history K r p f = _
    rw [sourceAction_pow_apply, ih]
    rfl

theorem history_orbit (centered : K.average r = 0) (p : Calendar ℝ) (k : ℕ) :
    history K r p (power K k r) = signature (covariance K r) p k := by
  simp only [history_apply, signature, source_power_add, covariance_eq_pairing_of_centered K r centered]

/-- Only the forward orbit of this same source readout can be observed by future samples. -/
def reached : Submodule ℝ (S → ℝ) := Submodule.span ℝ (Set.range fun k => power K k r)

theorem power_mem_reached (k : ℕ) : power K k r ∈ reached K r :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Advancing the cursor preserves the reached subspace. -/
theorem reached_invariant (g : ℕ) (f : S → ℝ) (hf : f ∈ reached K r) :
    ((sourceAction K) ^ g) f ∈ reached K r := by
  have hle : reached K r ≤ (reached K r).comap ((sourceAction K) ^ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change ((sourceAction K) ^ g) (power K k r) ∈ reached K r
    rw [sourceAction_pow_apply, source_power_add]
    exact power_mem_reached K r _
  exact hle hf

/-- The finite-dimensional history retained for future tests. -/
def reachedHistory (p : Calendar ℝ) : (reached K r) →ₗ[ℝ] ℝ :=
  (history K r p).comp (reached K r).subtype

/-- A gap transports the covector by the forward source action on its test argument. -/
theorem history_age (g : ℕ) (p : Calendar ℝ) (f : S → ℝ) :
    history K r (age g p) f = history K r p (power K g f) := by
  simp only [history_apply, weightedSum_age, source_power_add]

/-- Update the finite-dimensional functional at a new weighted observation. -/
theorem reachedHistory_observe (p : Calendar ℝ) (e : ℕ × ℝ) (x : reached K r) :
    reachedHistory K r (observe p e) x = e.2 * pairing K r x +
      reachedHistory K r p ⟨((sourceAction K) ^ e.1) x, reached_invariant K r e.1 x x.property⟩ := by
  change e.2 * pairing K r ((sourceAction K ^ 0) x) + history K r (age e.1 p) x =
    e.2 * pairing K r x + history K r p ((sourceAction K ^ e.1) x)
  simp only [history_age, sourceAction_pow_apply]
  rfl

/-- The restriction of the past functional to the reached subspace is the exact quotient by all
future variance tests for this source and centered readout. -/
theorem continuationEq_iff_reached (centered : K.average r = 0) (p q : Calendar ℝ) :
    ContinuationEq (covariance K r) p q ↔
      quadratic (covariance K r) p = quadratic (covariance K r) q ∧
      reachedHistory K r p = reachedHistory K r q := by
  rw [continuationEq_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hs
    apply LinearMap.ext
    intro x
    refine LinearMap.eqOn_span (f := history K r p) (g := history K r q) ?_ x.property
    rintro _ ⟨k, rfl⟩
    simpa only [history_orbit K r centered] using hs k
  · intro hh k
    rw [← history_orbit K r centered, ← history_orbit K r centered]
    exact LinearMap.congr_fun hh ⟨power K k r, power_mem_reached K r k⟩

/-- Any basis of the reached subspace gives complete coordinates, including in dimension zero. -/
theorem continuationEq_iff_basis {I : Type*} (B : Module.Basis I ℝ (reached K r))
    (centered : K.average r = 0) (p q : Calendar ℝ) :
    ContinuationEq (covariance K r) p q ↔
      quadratic (covariance K r) p = quadratic (covariance K r) q ∧
      ∀ i, reachedHistory K r p (B i) = reachedHistory K r q (B i) := by
  rw [continuationEq_iff_reached K r centered]
  exact and_congr_right fun _ => ⟨fun h i => LinearMap.congr_fun h (B i), fun h => B.ext h⟩

/-- The source state count bounds the number of basis evaluations. -/
theorem reached_finrank_le : Module.finrank ℝ (reached K r) ≤ Fintype.card S := by
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)

/-- A complete finite set of boundary evaluations exists directly on every finite stationary
source. The chosen basis may require exact linear algebra to construct. -/
theorem continuationEq_iff_finBasis (centered : K.average r = 0) (p q : Calendar ℝ) :
    ContinuationEq (covariance K r) p q ↔
      quadratic (covariance K r) p = quadratic (covariance K r) q ∧
      ∀ i : Fin (Module.finrank ℝ (reached K r)),
        reachedHistory K r p (Module.finBasis ℝ (reached K r) i) =
        reachedHistory K r q (Module.finBasis ℝ (reached K r) i) :=
  continuationEq_iff_basis K r _ centered p q

/-- One source-vector identity entails the monic scalar recurrence at every lag. -/
theorem covariance_recurs_of_relation (centered : K.average r = 0) {d : ℕ} (c : Fin d → ℝ)
    (relation : power K d r = ∑ i, c i • power K i.val r) :
    Recurs c (covariance K r) := by
  intro n
  let L := (sourceOutput K r).comp ((sourceAction K) ^ n)
  have h := congrArg (fun v => L v) relation
  simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply, sourceAction_pow_apply,
    source_power_add, sourceOutput, LinearMap.coe_mk, AddHom.coe_mk,
    covariance_eq_pairing_of_centered K r centered] using h

/-- A finite vector certificate makes the first d forward singleton probes necessary and
sufficient on this fixed stationary law. -/
theorem continuationEq_iff_sourceProbes (centered : K.average r = 0) {d : ℕ} (c : Fin d → ℝ)
    (relation : power K d r = ∑ i, c i • power K i.val r) (p q : Calendar ℝ) :
    ContinuationEq (covariance K r) p q ↔
      quadratic (covariance K r) p = quadratic (covariance K r) q ∧
      ∀ i : Fin d, signature (covariance K r) p i = signature (covariance K r) q i :=
  continuationEq_iff_probes (covariance_recurs_of_relation K r centered c relation) p q

end Navier.ObservationCertificates.SamplingCalendar

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.reachedHistory_observe'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.reachedHistory_observe

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_finBasis'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_finBasis

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_sourceProbes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_sourceProbes
