import Max.Remeshing.RemeshingQuadraticEnvelopeFlowData
import Max.Remeshing.RemeshingQuadraticEnvelopeProjectorsReplay

/-! # Binding the quadratic projector certificate to Instance B

The coordinate maps are the rows of `K⁻¹` and columns of `K` from
`b_reduction.json`. The two read-free coordinates can only be retained or
discarded by a projector. Their nonnegative energy drop lifts the reduced
gain bound to the original model.
-/

namespace Max.RemeshingQuadraticEnvelope.Projectors

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

abbrev FullState := FlowData.Vec

private theorem sum_fin_five {R : Type*} [AddCommMonoid R] (f : Fin 5 → R) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  simp only [add_assoc]

noncomputable section

def Q1 : FlowData.Mat :=
  !![1/6, -1/3, -1/6, 0, -1/6;
    -1/3, 2/3, 1/3, 0, 1/3;
    -1/6, 1/3, 1, 1/3, 1;
    0, 0, 1/3, 2/3, 1/3;
    -1/6, 1/3, 1, 1/3, 1]

def fullMatrix : Letter → FlowData.Mat
  | .identity => 1
  | .p => FlowData.P
  | .q => FlowData.Q

def fullAction (e : Letter) (x : FullState) : FullState := fullMatrix e *ᵥ x

def dissipation : Letter → FlowData.Mat
  | .identity => 0
  | .p => FlowData.Q2
  | .q => Q1

/-- This factor recovers `I - P` and `I - Q` from the source dissipation forms. -/
private def complementFactor : Letter → FlowData.Mat
  | .identity => 0
  | .p => !![35/11, -7/11, 0, 0, 35/22;
      1/22, 13/22, 0, 0, 1/44;
      95/44, -19/44, 0, 0, -37/88;
      -17/11, 10/11, 0, 0, -17/22;
      3/4, -3/4, 0, 0, 15/8]
  | .q => !![35/11, 0, 7/11, -35/22, 0;
      -95/44, 0, -19/44, -37/88, 0;
      -1/22, 0, 13/22, 1/44, 0;
      -3/4, 0, -3/4, 15/8, 0;
      17/11, 0, 10/11, -17/22, 0]

set_option maxHeartbeats 700000 in
theorem dissipation_mul_fullMatrix (e : Letter) : dissipation e * fullMatrix e = 0 := by
  cases e
  · simp [dissipation, fullMatrix]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dissipation, fullMatrix, Q1, FlowData.Q2, FlowData.P, FlowData.Q,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val, smul_eq_mul]

set_option maxHeartbeats 700000 in
private theorem complementFactor_mul (e : Letter) :
    complementFactor e * dissipation e = 1 - fullMatrix e := by
  cases e
  · simp [complementFactor, dissipation, fullMatrix]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complementFactor, dissipation, fullMatrix, Q1, FlowData.Q2, FlowData.P,
        FlowData.Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Matrix.cons_val, smul_eq_mul]

/-- The full projectors have exactly the kernels of the stated loss matrices as fixed spaces. -/
theorem fullAction_fixed_iff (e : Letter) (x : FullState) :
    fullAction e x = x ↔ dissipation e *ᵥ x = 0 := by
  constructor
  · intro h
    rw [← h, fullAction, mulVec_mulVec, dissipation_mul_fullMatrix, zero_mulVec]
  · intro h
    have h' : complementFactor e *ᵥ (dissipation e *ᵥ x) = 0 := by rw [h, mulVec_zero]
    rw [mulVec_mulVec, complementFactor_mul, sub_mulVec, one_mulVec, sub_eq_zero] at h'
    exact h'.symm

theorem fullAction_idempotent (e : Letter) (x : FullState) :
    fullAction e (fullAction e x) = fullAction e x := by
  apply (fullAction_fixed_iff e (fullAction e x)).2
  rw [fullAction, mulVec_mulVec, dissipation_mul_fullMatrix, zero_mulVec]

set_option maxHeartbeats 700000 in
theorem fullMatrix_selfAdjoint (e : Letter) : (fullMatrix e)ᵀ * FlowData.G =
    FlowData.G * fullMatrix e := by
  cases e
  · simp [fullMatrix]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fullMatrix, FlowData.P, FlowData.Q, FlowData.G, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.cons_val, smul_eq_mul]

def readCoordinates (x : FullState) : State :=
  ![x 0 / 2, x 0 / 4 + x 1 / 2 + x 3 / 2, -x 0 / 4 + x 2 / 2 + x 4 / 2]

def freeP (x : FullState) : ℝ := x 0 / 4 - x 1 / 2 + x 3 / 2

def freeQ (x : FullState) : ℝ := -x 0 / 4 - x 2 / 2 + x 4 / 2

def assemble (x : State) (u v : ℝ) : FullState :=
  ![2 * x 0, x 1 - u, x 2 - v, -x 0 + x 1 + u, x 0 + x 2 + v]

theorem assemble_components (x : State) (u v : ℝ) :
    readCoordinates (assemble x u v) = x ∧ freeP (assemble x u v) = u ∧
    freeQ (assemble x u v) = v := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [readCoordinates, assemble] <;> ring
  · simp [freeP, assemble]
    ring
  · simp [freeQ, assemble]
    ring

theorem assemble_decomposition (x : FullState) : assemble (readCoordinates x) (freeP x) (freeQ x) = x := by
  ext i
  fin_cases i <;> simp [assemble, readCoordinates, freeP, freeQ] <;> ring

def complementaryEnergy (x : FullState) : ℝ := (76/99) * ((freeP x)^2 + (freeQ x)^2)

def fullEnergy (x : FullState) : ℝ := x ⬝ᵥ (FlowData.G *ᵥ x)

def fullRead (x : FullState) : ℝ := FlowData.f ⬝ᵥ x

theorem fullEnergy_split (x : FullState) :
    fullEnergy x = energy (readCoordinates x) + complementaryEnergy x := by
  norm_num [fullEnergy, energy_eq, readCoordinates, complementaryEnergy, freeP, freeQ,
    FlowData.G, mulVec, dotProduct, sum_fin_five, Matrix.cons_val]
  ring

theorem fullRead_split (x : FullState) : fullRead x = read (readCoordinates x) := by
  norm_num [fullRead, read_eq, readCoordinates, FlowData.f, dotProduct,
    sum_fin_five, Matrix.cons_val]
  ring

theorem fullReadDual_eq : FlowData.G *ᵥ assemble readDual 0 0 = FlowData.f := by
  ext i
  fin_cases i <;>
    norm_num [FlowData.G, FlowData.f, assemble, readDual, mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.cons_val]

theorem fullReadDual_value : fullRead (assemble readDual 0 0) = 187/4788 := by
  rw [fullRead_split, (assemble_components readDual 0 0).1, readDual_value]

private theorem fullAction_components (e : Letter) (x : FullState) :
    readCoordinates (fullAction e x) = action e (readCoordinates x) ∧
    freeP (fullAction e x) = (match e with | .q => 0 | _ => freeP x) ∧
    freeQ (fullAction e x) = (match e with | .p => 0 | _ => freeQ x) := by
  cases e
  · simp [fullAction, fullMatrix, action_identity]
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        norm_num [readCoordinates, fullAction, fullMatrix, action_p, action_q, FlowData.P,
          FlowData.Q, mulVec, dotProduct, sum_fin_five, Matrix.cons_val, smul_eq_mul]
      all_goals ring
    · norm_num [freeP, fullAction, fullMatrix, FlowData.P, FlowData.Q, mulVec, dotProduct,
        sum_fin_five, Matrix.cons_val, smul_eq_mul]
      ring
    · norm_num [freeQ, fullAction, fullMatrix, FlowData.P, FlowData.Q, mulVec, dotProduct,
        sum_fin_five, Matrix.cons_val, smul_eq_mul]
      ring

theorem fullAction_split (e : Letter) (x : FullState) :
    readCoordinates (fullAction e x) = action e (readCoordinates x) :=
  (fullAction_components e x).1

theorem complementaryEnergy_nonneg (x : FullState) : 0 ≤ complementaryEnergy x := by
  unfold complementaryEnergy
  positivity

theorem complementaryEnergy_le (e : Letter) (x : FullState) :
    complementaryEnergy (fullAction e x) ≤ complementaryEnergy x := by
  obtain ⟨_, hp, hq⟩ := fullAction_components e x
  unfold complementaryEnergy
  rw [hp, hq]
  cases e <;> simp <;> nlinarith only [sq_nonneg (freeP x), sq_nonneg (freeQ x)]

theorem readCoordinates_run (w : List Letter) (x : FullState) :
    readCoordinates (run fullAction w x) = run action w (readCoordinates x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => rw [run, run, ih, fullAction_split]

theorem complementaryEnergy_run_le (w : List Letter) (x : FullState) :
    complementaryEnergy (run fullAction w x) ≤ complementaryEnergy x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons e w ih => exact (ih (fullAction e x)).trans (complementaryEnergy_le e x)

theorem full_read_sq_le (w : List Letter) (x : FullState) :
    (fullRead (run fullAction w x) - fullRead x)^2 ≤
      capConstant * (fullEnergy x - fullEnergy (run fullAction w x)) := by
  rw [fullRead_split (run fullAction w x), fullRead_split x, readCoordinates_run]
  apply (Replay.read_sq_le w (readCoordinates x)).trans
  apply mul_le_mul_of_nonneg_left _ capConstant_pos.le
  rw [fullEnergy_split x, fullEnergy_split (run fullAction w x), readCoordinates_run]
  linarith only [complementaryEnergy_run_le w x]

theorem read_block_run (w : List Letter) (x : State) :
    fullEnergy (run fullAction w (assemble x 0 0)) = energy (run action w x) ∧
    fullRead (run fullAction w (assemble x 0 0)) = read (run action w x) := by
  obtain ⟨h, hp, hq⟩ := assemble_components x 0 0
  have hzero : complementaryEnergy (assemble x 0 0) = 0 := by
    norm_num [complementaryEnergy, hp, hq]
  have hzero' : complementaryEnergy (run fullAction w (assemble x 0 0)) = 0 :=
    le_antisymm ((complementaryEnergy_run_le w _).trans_eq hzero) (complementaryEnergy_nonneg _)
  constructor
  · rw [fullEnergy_split, readCoordinates_run, h, hzero', add_zero]
  · rw [fullRead_split, readCoordinates_run, h]

theorem full_pq_attains :
    fullEnergy (assemble sharpPQ 0 0) -
      fullEnergy (run fullAction [.q, .p] (assemble sharpPQ 0 0)) = capConstant ∧
    fullRead (run fullAction [.q, .p] (assemble sharpPQ 0 0)) -
      fullRead (assemble sharpPQ 0 0) = capConstant := by
  obtain ⟨e₀, r₀⟩ := read_block_run [] sharpPQ
  obtain ⟨e₁, r₁⟩ := read_block_run [.q, .p] sharpPQ
  simp only [run] at e₀ r₀
  rw [e₀, e₁, r₀, r₁]
  exact pq_attains

theorem full_qp_attains :
    fullEnergy (assemble sharpQP 0 0) -
      fullEnergy (run fullAction [.p, .q] (assemble sharpQP 0 0)) = capConstant ∧
    fullRead (run fullAction [.p, .q] (assemble sharpQP 0 0)) -
      fullRead (assemble sharpQP 0 0) = capConstant := by
  obtain ⟨e₀, r₀⟩ := read_block_run [] sharpQP
  obtain ⟨e₁, r₁⟩ := read_block_run [.p, .q] sharpQP
  simp only [run] at e₀ r₀
  rw [e₀, e₁, r₀, r₁]
  exact qp_attains

/-- The original five-dimensional projector model has the same sharp squared gain. -/
theorem full_sharp_gain (c : ℝ) :
    (∀ w : List Letter, ∀ x : FullState,
      (fullRead (run fullAction w x) - fullRead x)^2 ≤
        c * (fullEnergy x - fullEnergy (run fullAction w x))) ↔ capConstant ≤ c := by
  constructor
  · intro h
    have bound := h [.q, .p] (assemble sharpPQ 0 0)
    rw [full_pq_attains.1, full_pq_attains.2, pow_two] at bound
    exact le_of_mul_le_mul_right bound capConstant_pos
  · intro h w x
    have bound := full_read_sq_le w x
    have loss := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans bound) capConstant_pos
    exact bound.trans (mul_le_mul_of_nonneg_right h loss)

end

end Max.RemeshingQuadraticEnvelope.Projectors
