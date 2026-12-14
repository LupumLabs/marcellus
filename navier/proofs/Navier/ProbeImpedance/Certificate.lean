import Navier.LocalVelocity.Certificate

/-! Signed two-column impedance certificates for finite grounded graphs. -/

namespace Navier.ProbeImpedance

open LocalVelocity
open scoped BigOperators

/-- A coefficient direction in the space of two face loads or currents. -/
def combine {X : Type*} (a b : ℝ) (left right : X → ℝ) (x : X) : ℝ :=
  a * left x + b * right x

variable {V E : Type*} (G : GroundedGraph V E)

theorem divergence_combine [DecidableEq V] [Fintype E]
    (a b : ℝ) (left right : E → ℝ) :
    G.divergence (combine a b left right) = combine a b (G.divergence left) (G.divergence right) := by
  funext v
  simp only [GroundedGraph.divergence, combine, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem drop_combine (a b : ℝ) (left right : V → ℝ) (e : E) :
    G.drop (combine a b left right) e = combine a b (G.drop left) (G.drop right) e := by
  cases h : G.head e <;> simp [GroundedGraph.drop, combine, h]
  ring

theorem apply_combine [DecidableEq V] [Fintype E] (a b : ℝ) (left right : V → ℝ) :
    G.apply (combine a b left right) = combine a b (G.apply left) (G.apply right) := by
  have current : G.ohmicCurrent (combine a b left right) =
      combine a b (G.ohmicCurrent left) (G.ohmicCurrent right) := by
    funext e
    simp only [GroundedGraph.ohmicCurrent, drop_combine, combine]
    ring
  simp only [GroundedGraph.apply, current, divergence_combine]

/-- The signed resistance-weighted cross term of two full-edge current columns. -/
noncomputable def transfer [Fintype E] (left right : E → ℝ) : ℝ :=
  ∑ e, left e * right e / G.conductance e

/-- Directional energy of the common current witness, with the signed cross term. -/
theorem currentEnergy_combine [Fintype E] (left right : E → ℝ) (a b : ℝ) :
    G.currentEnergy (combine a b left right) = a ^ 2 * G.currentEnergy left +
      2 * a * b * transfer G left right + b ^ 2 * G.currentEnergy right := by
  simp only [GroundedGraph.currentEnergy, transfer, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [combine, div_eq_mul_inv]; ring

/-- A common feasible witness bounds the solved energy simultaneously in every signed
direction. Exact dependencies between the two load columns are permitted. -/
theorem simultaneous_upper [DecidableEq V] [Fintype V] [Fintype E]
    (leftLoad rightLoad leftPotential rightPotential : V → ℝ) (left right : E → ℝ)
    (leftSolves : G.apply leftPotential = leftLoad) (rightSolves : G.apply rightPotential = rightLoad)
    (leftBalance : G.divergence left = leftLoad) (rightBalance : G.divergence right = rightLoad)
    (a b : ℝ) :
    G.potentialEnergy (combine a b leftPotential rightPotential) ≤ a ^ 2 * G.currentEnergy left +
      2 * a * b * transfer G left right + b ^ 2 * G.currentEnergy right := by
  rw [← currentEnergy_combine]
  apply G.potentialEnergy_le_currentEnergy
  rw [divergence_combine, apply_combine, leftBalance, rightBalance, leftSolves, rightSolves]

theorem pairing_apply [DecidableEq V] [Fintype V] [Fintype E] (x : V → ℝ) :
    pairing x (G.apply x) = G.potentialEnergy x := by
  rw [GroundedGraph.apply, G.integration_by_parts]
  exact Finset.sum_congr rfl fun _ _ => by simp only [GroundedGraph.ohmicCurrent]; ring

/-- Completing the square on the full graph includes every crossing edge when a trial
is extended by zero from a patch. -/
theorem variational_identity [DecidableEq V] [Fintype V] [Fintype E]
    (x trial load : V → ℝ) (solves : G.apply x = load) :
    G.potentialEnergy x - (2 * pairing trial load - G.potentialEnergy trial) =
      G.potentialEnergy (fun v => x v - trial v) := by
  have dropSub (e : E) : G.drop (fun v => x v - trial v) e = G.drop x e - G.drop trial e := by
    cases h : G.head e <;> simp [GroundedGraph.drop, h]
    ring
  rw [← solves, GroundedGraph.apply, G.integration_by_parts]
  simp only [GroundedGraph.potentialEnergy, GroundedGraph.ohmicCurrent, dropSub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem variational_lower [DecidableEq V] [Fintype V] [Fintype E]
    (x trial load : V → ℝ) (solves : G.apply x = load) :
    2 * pairing trial load - G.potentialEnergy trial ≤ G.potentialEnergy x := by
  rw [← sub_nonneg, variational_identity G x trial load solves]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (G.conductance_pos e).le (sq_nonneg _)

/-- The zero exterior extension used by the wired lower bound. -/
def zeroExtend [DecidableEq V] (patch : Finset V) (trial : V → ℝ) (v : V) : ℝ :=
  if v ∈ patch then trial v else 0

/-- Stationarity at every patch vertex maximizes the variational objective over
potentials with zero exterior. The stationarity test uses the full operator. -/
theorem wired_trial_maximizes [DecidableEq V] [Fintype V] [Fintype E]
    (patch : Finset V) (trial contender load : V → ℝ)
    (stationary : ∀ v ∈ patch, G.apply (zeroExtend patch trial) v = load v) :
    2 * pairing (zeroExtend patch contender) load - G.potentialEnergy (zeroExtend patch contender) ≤
      2 * pairing (zeroExtend patch trial) load - G.potentialEnergy (zeroExtend patch trial) := by
  have pairing_eq (p : V → ℝ) : pairing (zeroExtend patch p) load =
      pairing (zeroExtend patch p) (G.apply (zeroExtend patch trial)) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases member : v ∈ patch
    · rw [stationary v member]
    · simp [zeroExtend, member]
  rw [pairing_eq contender, pairing_eq trial, pairing_apply]
  have lower := variational_lower G (zeroExtend patch trial) (zeroExtend patch contender)
    (G.apply (zeroExtend patch trial)) rfl
  linarith

/-- A wired trial and a feasible cut current give opposite bounds of the same full
energy. `flow` is represented on the full edge space, with deleted edges set to zero
when it comes from a cut. Its divergence is checked everywhere. -/
theorem patch_energy_bracket [DecidableEq V] [Fintype V] [Fintype E]
    (patch : Finset V) (x trial load : V → ℝ) (flow : E → ℝ)
    (solves : G.apply x = load) (balance : G.divergence flow = load) :
    2 * pairing (zeroExtend patch trial) load - G.potentialEnergy (zeroExtend patch trial) ≤
        G.potentialEnergy x ∧ G.potentialEnergy x ≤ G.currentEnergy flow :=
  ⟨variational_lower G x (zeroExtend patch trial) load solves,
    G.potentialEnergy_le_currentEnergy x flow (balance.trans solves.symm)⟩

end Navier.ProbeImpedance
