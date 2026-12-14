import Max.BackwardEuler.NeutralQuadraticEnvelope
import Max.Remeshing.RemeshingWhitneyRotationResetNative

/-! # The native rotation/reset obstruction

Each abstract coordinate multiplies the same fixed four-component base field.
This gives a three-dimensional invariant subspace in both physical fibers and
transports the finite causal nonexistence theorem to the registered menu.
-/

namespace Max.RemeshingWhitneyRotationReset

set_option autoImplicit false

open NeutralQuadraticEnvelope (Label quadraticMaximum)
open RecurrentStepCertificate (Path)

noncomputable section

/-- On channel i, the retained base field is q₀ times the corresponding real coordinate. -/
def encode : NeutralQuadraticEnvelope.State →ₗ[ℝ] Amplitude :=
  LinearMap.pi fun i => (LinearMap.toSpanSingleton ℝ Base baseFixed).comp
    ((LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).comp stateCoordinates)

theorem encode_apply (y : NeutralQuadraticEnvelope.State) (i : Fin 3) :
    encode y i = (stateCoordinates y i) • baseFixed := rfl

theorem encode_energy (y : NeutralQuadraticEnvelope.State) :
    energy (encode y) = (25 / 8) * NeutralQuadraticEnvelope.energy y := by
  rw [← stateCoordinates_energy, energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [encode_apply, baseEnergy_coordinates]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (_ * 1)^2 + (_ * 1)^2 + (_ * (-1 / 2))^2 + (7 / 2) * (_ * (-1 / 2))^2 = _
  ring

theorem encode_intertwines (l : Label) (y : NeutralQuadraticEnvelope.State) :
    ampAction l (encode y) = encode (NeutralQuadraticEnvelope.step l y) := by
  funext i j
  rw [ampAction_apply]
  simp only [encode_apply, map_smul, baseAction_fixed, Pi.smul_apply, smul_eq_mul,
    stateCoordinates_step, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- The three-dimensional invariant field on each native mesh. -/
def neutralLift (p : Bool) : NeutralQuadraticEnvelope.State →ₗ[ℝ] State p := (lift p).comp encode

theorem neutral_lift_energy (p : Bool) (y : NeutralQuadraticEnvelope.State) :
    physical p (neutralLift p y) = (25 / 8) * NeutralQuadraticEnvelope.energy y := by
  rw [neutralLift, LinearMap.comp_apply, physical_lift, encode_energy]

theorem neutral_lift_injective (p : Bool) : Function.Injective (neutralLift p) := by
  intro x y h
  by_contra hne
  have hz : neutralLift p (x - y) = 0 := by rw [map_sub, h, sub_self]
  have pos := NeutralQuadraticEnvelope.energy_positive (x - y) (sub_ne_zero.mpr hne)
  have he := neutral_lift_energy p (x - y)
  rw [hz] at he
  have zeroEnergy : physical p 0 = 0 := by simp [physical, VariableStepLeapfrog.physicalEnergy]
  rw [zeroEnergy] at he
  linarith

theorem neutral_intertwines (src dst : Bool) (l : Label) (y : NeutralQuadraticEnvelope.State) :
    edge src dst l (neutralLift src y) = neutralLift dst (NeutralQuadraticEnvelope.step l y) := by
  rw [edge_factor, neutralLift, LinearMap.comp_apply, read_lift, encode_intertwines]
  rfl

def stationary (p : Bool) : State p := neutralLift p (0, 1)

theorem stationary_energy (p : Bool) : physical p (stationary p) = 25 / 8 := by
  rw [stationary, neutral_lift_energy]
  norm_num [NeutralQuadraticEnvelope.energy]

theorem stationary_ne_zero (p : Bool) : stationary p ≠ 0 := by
  intro h
  have e := stationary_energy p
  rw [h] at e
  norm_num [physical, VariableStepLeapfrog.physicalEnergy] at e

theorem stationary_section : registeredMenu.FixedSection stationary := by
  intro v w e
  rw [registered_action, stationary, neutral_intertwines]
  congr 1
  cases e.label with
  | rotation => simp [NeutralQuadraticEnvelope.step, NeutralQuadraticEnvelope.rotate, NeutralQuadraticEnvelope.turn]
  | reset => simp [NeutralQuadraticEnvelope.step, NeutralQuadraticEnvelope.reset, NeutralQuadraticEnvelope.resetWith]

theorem stationary_history {src dst : Bool} (h : Path RegisteredEdge src dst) :
    RemeshingPhaseCertificate.propagate registeredMenu.action h (stationary src) = stationary dst := by
  induction h with
  | nil => rfl
  | snoc h e ih =>
    rw [RemeshingPhaseCertificate.propagate_snoc, ih]
    exact stationary_section _ _ e

section Causal

variable {V : Type*} [Fintype V] [Nonempty V] (phase : V → Bool)
variable {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
variable {E : V → Label → V → Type*}

/-- Interpret a refinement edge using its actual registered mesh change and specified label. -/
def registeredAt (changes : ∀ {v l w}, E v l w → phase w = !(phase v))
    {v l w} (e : E v l w) : State (phase v) →ₗ[ℝ] State (phase w) :=
  registeredMenu.action (phase v) (phase w) ⟨l, changes e⟩

/-- Every finite choice-preserving causal refinement rejects every finite maximum of
real quadratics with a positive physical lower comparison. The comparison may vary
across phases. No upper comparison, coefficient restrictions or positivity of the
individual forms are needed for the contradiction. -/
theorem no_finite_causal_quadratic (Q : ∀ v, I v → QuadraticForm ℝ (State (phase v)))
    (changes : ∀ {v l w}, E v l w → phase w = !(phase v))
    (available : ∀ v l, ∃ w, Nonempty (E v l w))
    (α : V → ℝ) (hα : ∀ v, 0 < α v)
    (lower : ∀ v x, α v * physical (phase v) x ≤ quadraticMaximum (Q v) x)
    (descends : ∀ {v l w} (e : E v l w) x,
      quadraticMaximum (Q w) (registeredAt (E := E) phase changes (l := l) e x) ≤ quadraticMaximum (Q v) x) : False := by
  refine NeutralQuadraticEnvelope.no_finite_causal_quadratic_envelope (Edge := E) Q
    (fun v => neutralLift (phase v))
    (fun {v l w} e => registeredAt (E := E) phase changes (v := v) (l := l) (w := w) e)
    available ?_ ?_ descends
  · intro v l w e y
    exact neutral_intertwines (phase v) (phase w) l y
  · intro v
    have h := lower v (stationary (phase v))
    rw [stationary_energy] at h
    exact (mul_pos (hα v) (by norm_num)).trans_le h

/-- Reachability uses finite paths of actual labelled refinement edges from the admitted start. -/
def Reachable (E : V → Label → V → Type*) (start v : V) : Prop :=
  Nonempty (Path (fun a b => Σ l, E a l b) start v)

omit [Nonempty V] in
/-- Only reachable causal phases need to retain both choices and satisfy the comparisons. -/
theorem no_reachable_causal_quadratic (start : V) (Q : ∀ v, I v → QuadraticForm ℝ (State (phase v)))
    (changes : ∀ {v l w}, E v l w → phase w = !(phase v))
    (available : ∀ v, Reachable E start v → ∀ l, ∃ w, Nonempty (E v l w))
    (α : V → ℝ) (hα : ∀ v, Reachable E start v → 0 < α v)
    (lower : ∀ v, Reachable E start v →
      ∀ x, α v * physical (phase v) x ≤ quadraticMaximum (Q v) x)
    (descends : ∀ {v l w}, Reachable E start v → ∀ (e : E v l w) x,
      quadraticMaximum (Q w) (registeredAt (E := E) phase changes (l := l) e x) ≤ quadraticMaximum (Q v) x) :
    False := by
  classical
  let A := {v : V // Reachable E start v}
  letI : Fintype A := Fintype.ofFinite A
  letI : Nonempty A := ⟨⟨start, ⟨.nil⟩⟩⟩
  let EA (v : A) (l : Label) (w : A) := E v.1 l w.1
  have changesA {v : A} {l : Label} {w : A} (e : EA v l w) : phase w.1 = !(phase v.1) :=
    changes e
  have availableA (v : A) (l : Label) : ∃ w : A, Nonempty (EA v l w) := by
    obtain ⟨w, ⟨e⟩⟩ := available v.1 v.2 l
    obtain ⟨h⟩ := v.2
    exact ⟨⟨w, ⟨h.snoc ⟨l, e⟩⟩⟩, ⟨e⟩⟩
  refine no_finite_causal_quadratic (E := EA) (I := fun v => I v.1) (fun v => phase v.1)
    (fun v => Q v.1) changesA availableA (fun v => α v.1) (fun v => hα v.1 v.2)
    (fun v => lower v.1 v.2) ?_
  intro v l w e x
  exact descends v.2 e x

end Causal

end
end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.neutral_lift_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.neutral_lift_energy

/-- info: 'Max.RemeshingWhitneyRotationReset.neutral_intertwines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.neutral_intertwines

/-- info: 'Max.RemeshingWhitneyRotationReset.no_finite_causal_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.no_finite_causal_quadratic

/-- info: 'Max.RemeshingWhitneyRotationReset.no_reachable_causal_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.no_reachable_causal_quadratic
