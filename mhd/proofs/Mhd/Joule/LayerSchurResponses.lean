import Mhd.Joule.CurrentSchur
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp

/-! # Exact responses of a coupled layer solve

These identities use finite rational coordinates and checked equations for each solve.
Pressure and electric potential have separate index spaces. The same five-field matrix
represents the physical endpoint and the potential response, with different loads. -/

namespace Mhd.LayerSchurResponses

open Matrix
open Mhd.CurrentSchur (Step IsStokesInverse PositiveOnSolenoidal StokesSolution)
open Mhd.JouleCertificate (potential_work_zero)

variable {velocity pressure current potential : Type*}
variable [Fintype velocity] [Fintype pressure] [Fintype current] [Fintype potential]
variable (step : Step velocity pressure current potential)
variable (C : Matrix current current ℚ)

def augmentedVelocity : Matrix velocity velocity ℚ :=
  step.stokes + step.motionalᵀ * C * step.motional

def potentialCoupling : Matrix potential velocity ℚ :=
  step.chargeDivergence * C * step.motional

def chargeConductance : Matrix potential potential ℚ :=
  step.chargeDivergence * C * step.chargeDivergenceᵀ

def reconstructCurrent (u : velocity → ℚ) (φ : potential → ℚ) : current → ℚ :=
  C *ᵥ (step.motional *ᵥ u + step.chargeDivergenceᵀ *ᵥ φ)

/-- The rows of the current-eliminated system in velocity, pressure, and potential. -/
structure SolvesFiveField (b : velocity → ℚ) (g : potential → ℚ)
    (u : velocity → ℚ) (p : pressure → ℚ) (φ : potential → ℚ) : Prop where
  momentum : augmentedVelocity step C *ᵥ u - step.fluidDivergenceᵀ *ᵥ p +
    (potentialCoupling step C)ᵀ *ᵥ φ = b
  feasible : step.fluidDivergence *ᵥ u = 0
  continuity : potentialCoupling step C *ᵥ u + chargeConductance step C *ᵥ φ = g

def fiveFieldMatrix : Matrix ((velocity ⊕ pressure) ⊕ potential)
    ((velocity ⊕ pressure) ⊕ potential) ℚ :=
  fromBlocks
    (fromBlocks (augmentedVelocity step C) (-step.fluidDivergenceᵀ) (-step.fluidDivergence) 0)
    (fromRows (potentialCoupling step C)ᵀ 0)
    (fromCols (potentialCoupling step C) 0)
    (chargeConductance step C)

theorem fiveField_action (u : velocity → ℚ) (p : pressure → ℚ) (φ : potential → ℚ) :
    fiveFieldMatrix step C *ᵥ Sum.elim (Sum.elim u p) φ =
      Sum.elim
        (Sum.elim (augmentedVelocity step C *ᵥ u - step.fluidDivergenceᵀ *ᵥ p +
          (potentialCoupling step C)ᵀ *ᵥ φ) (-(step.fluidDivergence *ᵥ u)))
        (potentialCoupling step C *ᵥ u + chargeConductance step C *ᵥ φ) := by
  ext i
  rcases i with (i | i) | i <;>
    simp [fiveFieldMatrix, fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg, neg_mulVec]

theorem fiveField_iff_matrix (b : velocity → ℚ) (g : potential → ℚ)
    (u : velocity → ℚ) (p : pressure → ℚ) (φ : potential → ℚ) :
    SolvesFiveField step C b g u p φ ↔
      fiveFieldMatrix step C *ᵥ Sum.elim (Sum.elim u p) φ = Sum.elim (Sum.elim b 0) g := by
  rw [fiveField_action]
  constructor
  · intro h
    rw [h.momentum, h.feasible, neg_zero, h.continuity]
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl (Sum.inl i)),
      neg_eq_zero.mp (funext fun i => congrFun h (Sum.inl (Sum.inr i))),
      funext fun i => congrFun h (Sum.inr i)⟩

private theorem fiveField_iff_reconstructed (symmetric : C.IsSymm)
    {b u : velocity → ℚ} {g φ : potential → ℚ} {p : pressure → ℚ} :
    SolvesFiveField step C b g u p φ ↔
      step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p +
        step.motionalᵀ *ᵥ reconstructCurrent step C u φ = b ∧
      step.fluidDivergence *ᵥ u = 0 ∧
      step.chargeDivergence *ᵥ reconstructCurrent step C u φ = g := by
  have momentum : augmentedVelocity step C *ᵥ u - step.fluidDivergenceᵀ *ᵥ p +
      (potentialCoupling step C)ᵀ *ᵥ φ = step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p +
        step.motionalᵀ *ᵥ reconstructCurrent step C u φ := by
    simp only [augmentedVelocity, potentialCoupling, reconstructCurrent, add_mulVec,
      transpose_mul, symmetric.eq, mulVec_add, ← mulVec_mulVec]
    abel
  have continuity : potentialCoupling step C *ᵥ u + chargeConductance step C *ᵥ φ =
      step.chargeDivergence *ᵥ reconstructCurrent step C u φ := by
    simp only [potentialCoupling, chargeConductance, reconstructCurrent, mulVec_add, ← mulVec_mulVec]
  rw [← momentum, ← continuity]
  exact ⟨fun h => ⟨h.momentum, h.feasible, h.continuity⟩, fun ⟨m, f, c⟩ => ⟨m, f, c⟩⟩

private theorem eq_inverse_action {index : Type*} [Fintype index] [DecidableEq index]
    {A B : Matrix index index ℚ} {x b : index → ℚ} (leftInverse : B * A = 1)
    (checked : A *ᵥ x = b) : x = B *ᵥ b := by
  rw [← checked, mulVec_mulVec, leftInverse, one_mulVec]

variable [DecidableEq current]

omit [Fintype pressure] in
private theorem resistance_reconstructs (resistanceConductivity : step.resistance * C = 1)
    (u : velocity → ℚ) (φ : potential → ℚ) :
    step.resistance *ᵥ reconstructCurrent step C u φ =
      step.motional *ᵥ u + step.chargeDivergenceᵀ *ᵥ φ := by
  rw [reconstructCurrent, mulVec_mulVec, resistanceConductivity, one_mulVec]

/-- At zero continuity load the eliminated system gives exactly the physical mixed step. -/
theorem fiveField_physical_iff (symmetric : C.IsSymm)
    (resistanceConductivity : step.resistance * C = 1)
    {b u : velocity → ℚ} {j : current → ℚ} {p : pressure → ℚ} {φ : potential → ℚ} :
    step.SolvesMixed b u j p φ ↔
      SolvesFiveField step C b 0 u p φ ∧ j = reconstructCurrent step C u φ := by
  rw [fiveField_iff_reconstructed step C symmetric]
  constructor
  · intro checked
    have rebuilt : j = reconstructCurrent step C u φ :=
      eq_inverse_action (mul_eq_one_comm.mp resistanceConductivity)
        (checked.electrical.constitutive.trans (add_comm _ _))
    subst j
    exact ⟨⟨checked.momentum, checked.feasible, checked.electrical.charge⟩, rfl⟩
  · rintro ⟨⟨momentum, feasible, continuity⟩, rfl⟩
    exact ⟨feasible, momentum,
      ⟨(resistance_reconstructs step C resistanceConductivity u φ).trans (add_comm _ _), continuity⟩⟩

omit [DecidableEq current] in
/-- The local mixed solve with zero momentum load and third-row load `-f`. -/
structure SolvesCurrentLoad (f : current → ℚ) (u : velocity → ℚ)
    (p : pressure → ℚ) (j : current → ℚ) : Prop where
  momentum : step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p + step.motionalᵀ *ᵥ j = 0
  feasible : step.fluidDivergence *ᵥ u = 0
  voltage : step.motional *ᵥ u - step.resistance *ᵥ j = -f

omit [Fintype potential] [DecidableEq current] in
theorem SolvesCurrentLoad.schur_equation {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    {f j : current → ℚ} {u : velocity → ℚ} {p : pressure → ℚ}
    (checked : SolvesCurrentLoad step f u p j) : step.currentOperator S₀ *ᵥ j = f := by
  have velocity : u = -(S₀ *ᵥ (step.motionalᵀ *ᵥ j)) := by
    have momentum : step.stokes *ᵥ u - step.fluidDivergenceᵀ *ᵥ p = step.velocityLoad 0 j :=
      eq_sub_of_add_eq checked.momentum
    have tested : StokesSolution step.stokes step.fluidDivergence (step.velocityLoad 0 j) u := by
      refine ⟨checked.feasible, fun v hv => ?_⟩
      simpa only [dotProduct_sub, potential_work_zero hv p, sub_zero] using
        congrArg (fun w => v ⬝ᵥ w) momentum
    simpa only [Step.velocityLoad, zero_sub, mulVec_neg] using
      tested.unique positive (inverse.solves (step.velocityLoad 0 j))
  have voltage := congrArg Neg.neg checked.voltage
  rw [neg_sub, neg_neg] at voltage
  rw [step.current_action, ← voltage, velocity, mulVec_neg]
  abel

omit [Fintype potential] in
/-- A checked mixed-current solve returns the exact inverse action on `f`. -/
theorem SolvesCurrentLoad.inverse_action {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    {Tinv : Matrix current current ℚ} (leftInverse : Tinv * step.currentOperator S₀ = 1)
    {f j : current → ℚ} {u : velocity → ℚ} {p : pressure → ℚ}
    (checked : SolvesCurrentLoad step f u p j) : j = Tinv *ᵥ f :=
  eq_inverse_action leftInverse (checked.schur_equation step inverse positive)

def potentialSchur (Tinv : Matrix current current ℚ) : Matrix potential potential ℚ :=
  step.chargeDivergence * Tinv * step.chargeDivergenceᵀ

/-- A zero-momentum five-field solve returns a potential satisfying the Schur equation
with the same positive continuity load `g`. The checked rows include compatibility. -/
theorem fiveField_potential_response (symmetric : C.IsSymm)
    (resistanceConductivity : step.resistance * C = 1)
    {S₀ : Matrix velocity velocity ℚ} (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    {Tinv : Matrix current current ℚ} (leftInverse : Tinv * step.currentOperator S₀ = 1)
    {g φ : potential → ℚ} {u : velocity → ℚ} {p : pressure → ℚ}
    (checked : SolvesFiveField step C 0 g u p φ) : potentialSchur step Tinv *ᵥ φ = g := by
  obtain ⟨momentum, feasible, continuity⟩ := (fiveField_iff_reconstructed step C symmetric).mp checked
  have currentCheck : SolvesCurrentLoad step (step.chargeDivergenceᵀ *ᵥ φ) u p
      (reconstructCurrent step C u φ) := by
    refine ⟨momentum, feasible, ?_⟩
    rw [resistance_reconstructs step C resistanceConductivity]
    abel
  have current := currentCheck.inverse_action step inverse positive leftInverse
  simpa only [potentialSchur, ← mulVec_mulVec, ← current] using continuity

/-- A gauge on which the potential drop is injective determines a unique Schur response. -/
theorem potentialSchur_injOn {S₀ : Matrix velocity velocity ℚ}
    (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (resistancePositive : ∀ ⦃j : current → ℚ⦄, j ≠ 0 → 0 < j ⬝ᵥ (step.resistance *ᵥ j))
    {Tinv : Matrix current current ℚ} (leftInverse : Tinv * step.currentOperator S₀ = 1)
    {gauge : Set (potential → ℚ)}
    (gaugeDrop : Set.InjOn (fun φ => step.chargeDivergenceᵀ *ᵥ φ) gauge) :
    Set.InjOn (fun φ => potentialSchur step Tinv *ᵥ φ) gauge := by
  intro φ hφ ψ hψ equal
  let j := Tinv *ᵥ (step.chargeDivergenceᵀ *ᵥ (φ - ψ))
  have charge : step.chargeDivergence *ᵥ j = 0 := by
    change potentialSchur step Tinv *ᵥ φ = potentialSchur step Tinv *ᵥ ψ at equal
    have action : step.chargeDivergence *ᵥ j = potentialSchur step Tinv *ᵥ (φ - ψ) := by
      simp only [j, potentialSchur, ← mulVec_mulVec]
    rw [action, mulVec_sub, equal, sub_self]
  have constitutive : step.currentOperator S₀ *ᵥ j = step.chargeDivergenceᵀ *ᵥ (φ - ψ) := by
    dsimp only [j]
    rw [mulVec_mulVec, mul_eq_one_comm.mp leftInverse, one_mulVec]
  have zero : j = 0 := by
    by_contra nonzero
    have energy := step.current_positive inverse positive resistancePositive nonzero
    rw [constitutive, potential_work_zero charge] at energy
    exact (lt_irrefl 0 energy)
  apply gaugeDrop hφ hψ
  apply sub_eq_zero.mp
  rw [← mulVec_sub, ← constitutive, zero, mulVec_zero]

/-- A checked augmented-velocity solve for the current load `f`. -/
structure SolvesAugmentedVelocity (f : current → ℚ) (v : velocity → ℚ) (p : pressure → ℚ) : Prop where
  momentum : augmentedVelocity step C *ᵥ v - step.fluidDivergenceᵀ *ᵥ p =
    step.motionalᵀ *ᵥ (C *ᵥ f)
  feasible : step.fluidDivergence *ᵥ v = 0

def woodburyCurrent (f : current → ℚ) (v : velocity → ℚ) : current → ℚ :=
  C *ᵥ (f - step.motional *ᵥ v)

omit [Fintype potential] in
theorem SolvesAugmentedVelocity.toCurrentLoad (resistanceConductivity : step.resistance * C = 1)
    {f : current → ℚ} {v : velocity → ℚ} {p : pressure → ℚ}
    (checked : SolvesAugmentedVelocity step C f v p) :
    SolvesCurrentLoad step f (-v) (-p) (woodburyCurrent step C f v) := by
  refine ⟨?_, ?_, ?_⟩
  · have momentum := checked.momentum
    simp only [augmentedVelocity, add_mulVec, ← mulVec_mulVec] at momentum
    rw [mulVec_neg, mulVec_neg, woodburyCurrent, mulVec_sub, mulVec_sub, ← momentum]
    abel
  · rw [mulVec_neg, checked.feasible, neg_zero]
  · rw [mulVec_neg, woodburyCurrent, mulVec_mulVec, resistanceConductivity, one_mulVec]
    abel

omit [Fintype potential] in
/-- Woodbury extraction gives the same exact current as the mixed-current solve. -/
theorem woodbury_current_response (resistanceConductivity : step.resistance * C = 1)
    {S₀ : Matrix velocity velocity ℚ} (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    {Tinv : Matrix current current ℚ} (leftInverse : Tinv * step.currentOperator S₀ = 1)
    {f : current → ℚ} {v : velocity → ℚ} {p : pressure → ℚ}
    (checked : SolvesAugmentedVelocity step C f v p) : woodburyCurrent step C f v = Tinv *ᵥ f :=
  (checked.toCurrentLoad step C resistanceConductivity).inverse_action step inverse positive leftInverse

omit [Fintype potential] in
/-- An augmented inverse checked on all velocity loads yields a right inverse of `T`. -/
theorem woodbury_inverse (resistanceConductivity : step.resistance * C = 1)
    {S₀ SF : Matrix velocity velocity ℚ} (inverse : IsStokesInverse step.stokes step.fluidDivergence S₀)
    (positive : PositiveOnSolenoidal step.stokes step.fluidDivergence)
    (augmentedInverse : IsStokesInverse (augmentedVelocity step C) step.fluidDivergence SF) :
    step.currentOperator S₀ * (C - C * step.motional * SF * step.motionalᵀ * C) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  let load := step.motionalᵀ *ᵥ (C *ᵥ f)
  obtain ⟨p, momentum⟩ := augmentedInverse.momentum load
  have checked : SolvesAugmentedVelocity step C f (SF *ᵥ load) p :=
    ⟨momentum, augmentedInverse.feasible load⟩
  have extraction : (C - C * step.motional * SF * step.motionalᵀ * C) *ᵥ f =
      woodburyCurrent step C f (SF *ᵥ load) := by
    simp only [woodburyCurrent, load, sub_mulVec, mulVec_sub, ← mulVec_mulVec]
  rw [← mulVec_mulVec, extraction, one_mulVec]
  exact (checked.toCurrentLoad step C resistanceConductivity).schur_equation step inverse positive

/-- Scalar Woodbury with unit conductivity and motional coupling. A positive augmented
response within relative error `ε` loses current positivity exactly at `a ≤ ε`. -/
theorem scalar_woodbury_overestimate {a ε : ℚ} (ha : 0 < a) (hε : 0 ≤ ε) :
    let SF := (1 + a)⁻¹
    let approximation := (1 + ε) * SF
    let Tinv := (1 + a⁻¹)⁻¹
    let δ := a⁻¹
    0 < approximation ∧
      (1 - ε) * SF ≤ approximation ∧ approximation ≤ (1 + ε) * SF ∧
      1 - SF = Tinv ∧ (1 + δ) * Tinv = 1 ∧
      1 - approximation = (a - ε) / (1 + a) ∧
      1 - approximation = (1 - ε * δ) * Tinv ∧
      (1 - approximation ≤ 0 ↔ a ≤ ε) ∧ (1 - approximation ≤ 0 ↔ 1 ≤ ε * δ) := by
  dsimp only
  have denominator : 0 < 1 + a := by positivity
  have currentDenominator : 0 < 1 + a⁻¹ := add_pos one_pos (inv_pos.mpr ha)
  have currentInverse : (1 + a⁻¹)⁻¹ = a / (1 + a) := by
    field_simp [ha.ne', denominator.ne', currentDenominator.ne']
    ring
  have extracted : 1 - (1 + ε) * (1 + a)⁻¹ = (a - ε) / (1 + a) := by
    field_simp [denominator.ne']
    ring
  have nonpositive : 1 - (1 + ε) * (1 + a)⁻¹ ≤ 0 ↔ a ≤ ε := by
    rw [extracted, div_le_iff₀ denominator, zero_mul, sub_nonpos]
  refine ⟨mul_pos (by linarith) (inv_pos.mpr denominator),
    mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr denominator).le, le_rfl,
    ?_, mul_inv_cancel₀ currentDenominator.ne', extracted, ?_, nonpositive, ?_⟩
  · rw [currentInverse]
    field_simp [denominator.ne']
    ring
  · rw [extracted, currentInverse]
    field_simp [ha.ne', denominator.ne']
  · rw [nonpositive, ← div_eq_mul_inv, le_div_iff₀ ha, one_mul]

/-- info: 'Mhd.LayerSchurResponses.fiveField_iff_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveField_iff_matrix

/-- info: 'Mhd.LayerSchurResponses.fiveField_physical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveField_physical_iff

/-- info: 'Mhd.LayerSchurResponses.fiveField_potential_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveField_potential_response

/-- info: 'Mhd.LayerSchurResponses.potentialSchur_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potentialSchur_injOn

/-- info: 'Mhd.LayerSchurResponses.SolvesCurrentLoad.inverse_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SolvesCurrentLoad.inverse_action

/-- info: 'Mhd.LayerSchurResponses.woodbury_current_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms woodbury_current_response

/-- info: 'Mhd.LayerSchurResponses.woodbury_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms woodbury_inverse

/-- info: 'Mhd.LayerSchurResponses.scalar_woodbury_overestimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_woodbury_overestimate

end Mhd.LayerSchurResponses
