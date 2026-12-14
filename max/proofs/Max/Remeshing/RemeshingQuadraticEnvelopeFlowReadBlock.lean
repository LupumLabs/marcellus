import Max.Remeshing.RemeshingQuadraticEnvelopeFlow
import Max.Remeshing.RemeshingQuadraticEnvelopeProjectorsReduction

/-! # A short-flow obstruction on the reduced read block -/

namespace Max.RemeshingQuadraticEnvelope.FlowReadBlock

set_option autoImplicit false

open Matrix Projectors
open scoped Matrix Matrix.Norms.Operator

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

/-- The first generator in the read coordinates of `b_reduction.json`. -/
def A3 : Form (Fin 3) :=
  !![14/19, -28/19, -28/19; -12/19, -4/57, -80/57; 12/19, 80/57, 232/57]

/-- The second generator in the same read coordinates. -/
def B3 : Form (Fin 3) :=
  !![14/19, 28/19, 28/19; -12/19, 232/57, 80/57; 12/19, -80/57, -4/57]

noncomputable section

def firstGenerator : FlowData.Mat := FlowData.G⁻¹ * Q1

def firstReducedGenerator : Matrix (Fin 3) (Fin 3) ℝ := A3.map (Rat.castHom ℝ)

def generator : Matrix (Fin 3) (Fin 3) ℝ := B3.map (Rat.castHom ℝ)

theorem metric_mul_firstGenerator : FlowData.G * firstGenerator = Q1 := by
  have hg := (Matrix.isUnit_iff_isUnit_det FlowData.G).mp FlowData.metric_posDef.isUnit
  rw [firstGenerator, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg, one_mul]

/-- Change of coordinates for the first physical generator and both read-free lines. -/
theorem firstGenerator_block (x : State) (u v : ℝ) :
    firstGenerator *ᵥ assemble x u v = assemble (firstReducedGenerator *ᵥ x) ((33/19) * u) 0 := by
  apply Matrix.mulVec_injective_of_isUnit FlowData.metric_posDef.isUnit
  rw [mulVec_mulVec, metric_mul_firstGenerator]
  ext i
  fin_cases i <;> norm_num [firstReducedGenerator, A3, Q1, FlowData.G, assemble, mulVec,
    dotProduct, Fin.sum_univ_succ, Matrix.cons_val] <;> ring

/-- Change of coordinates for the second physical generator and both read-free lines. -/
theorem generator_block (x : State) (u v : ℝ) :
    FlowData.B *ᵥ assemble x u v = assemble (generator *ᵥ x) 0 ((33/19) * v) := by
  ext i
  fin_cases i <;> norm_num [generator, B3, FlowData.B, assemble, mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val] <;> ring

theorem firstGenerator_on_read_block (x : State) :
    firstGenerator *ᵥ assemble x 0 0 = assemble (firstReducedGenerator *ᵥ x) 0 0 := by
  simpa only [mul_zero] using firstGenerator_block x 0 0

/-- The physical generator restricted to the invariant read block. -/
theorem generator_on_read_block (x : State) :
    FlowData.B *ᵥ assemble x 0 0 = assemble (generator *ᵥ x) 0 0 := by
  simpa only [mul_zero] using generator_block x 0 0

def witness : State := ![0, 1/16, -1/16]

private def taggedPiece (i : Fin 6) (x : State) : ℝ :=
  Projectors.piece (![Piece.zero, .identity, .p, .q, .pq, .qp] i) x 1

def envelope : State → ℝ := maxValue taggedPiece

private theorem witness_values (i : Fin 6) :
    taggedPiece i witness = ![0, 1/192, 5/4224, -97/12672, 29/95832, -31/10648] i := by
  fin_cases i <;> norm_num [taggedPiece, witness, Projectors.piece, endpoint, payoff, energy_eq,
    read_eq, action_p, action_q, Matrix.cons_val]

private theorem witness_max : envelope witness = payoff witness 1 := by
  change maxValue taggedPiece witness = taggedPiece 1 witness
  apply le_antisymm _ (piece_le_maxValue taggedPiece witness 1)
  apply (maxValue_le_iff taggedPiece witness _).2
  intro i
  rw [witness_values i, witness_values 1]
  fin_cases i <;> norm_num [Matrix.cons_val]

theorem witness_derivative :
    HasDerivAt (fun t => payoff (Flow.transition generator t witness) 1) (1/144) 0 := by
  have velocity : generator *ᵥ witness = ![0, 1/6, -1/12] := by
    ext i
    fin_cases i <;> norm_num [generator, B3, witness, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val]
  have h := Flow.quadratic_payoff_hasDerivAt (G3.map (fun q : ℚ => (q : ℝ)))
    (fun i => (f3 i : ℝ)) 1 (Flow.transition_hasDerivAt generator witness 0)
  rw [Flow.transition_zero, velocity] at h
  change HasDerivAt (fun t => payoff (Flow.transition generator t witness) 1) _ 0 at h
  convert h using 1
  norm_num [G3, f3, witness, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]

/-- The six-piece projector envelope on the read block increases along the
second exponential flow for every sufficiently small positive duration. -/
theorem sufficiently_short_steps_increase :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      envelope witness < envelope (Flow.transition generator t witness) := by
  obtain ⟨δ, hδ, h⟩ := Flow.exists_right_strict_increase witness_derivative (by norm_num)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [witness_max]
  have hstep := h t ht
  rw [Flow.transition_zero] at hstep
  exact hstep.trans_le (piece_le_maxValue taggedPiece _ 1)

end

end Max.RemeshingQuadraticEnvelope.FlowReadBlock

/-- info: 'Max.RemeshingQuadraticEnvelope.FlowReadBlock.sufficiently_short_steps_increase'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FlowReadBlock.sufficiently_short_steps_increase
