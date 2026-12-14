import Max.Remeshing.RemeshingQuadraticEnvelope
import Max.Remeshing.RemeshingQuadraticEnvelopeWord

/-! # The Instance B projector certificate on the read block

The three-coordinate data are from `b_reduction.json`. The certificate uses the
six payoff maps and the transition table in `b_reduced_envelope.json`. Each
transition and cap difference is checked as an identity of real quadratic forms
with an explicitly factored rational right-hand side.
-/

namespace Max.RemeshingQuadraticEnvelope.Projectors

set_option autoImplicit false

open Matrix
open scoped Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev State := Fin 3 → ℝ

inductive Letter where
  | identity | p | q

inductive Piece where
  | zero | identity | p | q | pq | qp
  deriving DecidableEq

def G3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![11/14, -1/3, 1/3; -1/3, 4/3, 2/3; 1/3, 2/3, 4/3]

def f3 : Fin 3 → ℚ := ![-1/14, -1/6, -1/6]

def actionMatrix : Letter → Matrix (Fin 3) (Fin 3) ℚ
  | .identity => 1
  | .p => !![4/11, -14/33, -28/33; 2/11, -7/33, -14/33; -4/11, 14/33, 28/33]
  | .q => !![4/11, 28/33, 14/33; 4/11, 28/33, 14/33; -2/11, -14/33, -7/33]

noncomputable section

def action (e : Letter) (x : State) : State :=
  ((actionMatrix e).map (fun a : ℚ => (a : ℝ))) *ᵥ x

theorem action_identity (x : State) : action .identity x = x := by
  rw [action, actionMatrix,
    Matrix.map_one (fun a : ℚ => (a : ℝ)) (by norm_num) (by norm_num), one_mulVec]

theorem action_p (x : State) :
    action .p x = ![4/11 * x 0 - 14/33 * x 1 - 28/33 * x 2,
      2/11 * x 0 - 7/33 * x 1 - 14/33 * x 2,
      -4/11 * x 0 + 14/33 * x 1 + 28/33 * x 2] := by
  ext i
  fin_cases i <;>
    norm_num [action, actionMatrix, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  all_goals ring

theorem action_q (x : State) :
    action .q x = ![4/11 * x 0 + 28/33 * x 1 + 14/33 * x 2,
      4/11 * x 0 + 28/33 * x 1 + 14/33 * x 2,
      -2/11 * x 0 - 14/33 * x 1 - 7/33 * x 2] := by
  ext i
  fin_cases i <;>
    norm_num [action, actionMatrix, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  all_goals ring

def energy (x : State) : ℝ :=
  x ⬝ᵥ (G3.map (fun a : ℚ => (a : ℝ)) *ᵥ x)

def read (x : State) : ℝ :=
  (fun i => (f3 i : ℝ)) ⬝ᵥ x

theorem energy_eq (x : State) : energy x =
    (11/14) * (x 0)^2 + (4/3) * (x 1)^2 + (4/3) * (x 2)^2 -
      (2/3) * x 0 * x 1 + (2/3) * x 0 * x 2 + (4/3) * x 1 * x 2 := by
  norm_num [energy, G3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

theorem read_eq (x : State) : read x = -(x 0 / 14) - x 1 / 6 - x 2 / 6 := by
  norm_num [read, f3, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

theorem energy_factorization (x : State) : energy x =
    (33 * x 0 - 14 * x 1 + 14 * x 2)^2 / 1386 +
      2 * (59 * x 1 + 40 * x 2)^2 / 5841 + (38/59) * (x 2)^2 := by
  rw [energy_eq]
  ring

theorem energy_pos (x : State) (hx : x ≠ 0) : 0 < energy x := by
  by_contra! h
  have a := sq_nonneg (33 * x 0 - 14 * x 1 + 14 * x 2)
  have b := sq_nonneg (59 * x 1 + 40 * x 2)
  have c := sq_nonneg (x 2)
  have hsum := energy_factorization x
  have z₂ : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith only [a, b, c, hsum, h])
  have z₁ : 59 * x 1 + 40 * x 2 = 0 := sq_eq_zero_iff.mp (by
    nlinarith only [a, b, c, hsum, h])
  have z₀ : 33 * x 0 - 14 * x 1 + 14 * x 2 = 0 := sq_eq_zero_iff.mp (by
    nlinarith only [a, b, c, hsum, h])
  apply hx
  ext i
  fin_cases i
  · change x 0 = 0
    linarith only [z₀, z₁, z₂]
  · change x 1 = 0
    linarith only [z₁, z₂]
  · exact z₂

def readDual : State := ![-3/19, -37/228, -1/228]

theorem readDual_eq : (G3.map (fun a : ℚ => (a : ℝ))) *ᵥ readDual = fun i => (f3 i : ℝ) := by
  ext i
  fin_cases i <;> norm_num [G3, f3, readDual, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]

theorem readDual_value : read readDual = 187/4788 := by
  norm_num [read_eq, readDual]

def payoff (x : State) (lam : ℝ) : ℝ := energy x + 2 * lam * read x

/-- `pq` is the map `P Q`, whose chronological word is `[q, p]`. -/
def endpoint : Piece → State → State
  | .zero, _ => 0
  | .identity, x => x
  | .p, x => action .p x
  | .q, x => action .q x
  | .pq, x => action .p (action .q x)
  | .qp, x => action .q (action .p x)

def piece (i : Piece) (x : State) (lam : ℝ) : ℝ := payoff (endpoint i x) lam

theorem piece_zero (x : State) (lam : ℝ) : piece .zero x lam = 0 := by
  norm_num [piece, endpoint, payoff, energy_eq, read_eq]

abbrev Factor := ℚ × (Fin 4 → ℚ)

/-- The factor vector acts on the three coordinates followed by `lam`. -/
def factorSum (xs : List Factor) (x : State) (lam : ℝ) : ℝ :=
  (xs.map fun (d, v) => (d : ℝ) *
    ((v 0 : ℝ) * x 0 + (v 1 : ℝ) * x 1 + (v 2 : ℝ) * x 2 + (v 3 : ℝ) * lam)^2).sum

def closureSource (e : Letter) (i : Piece) : Piece :=
  match e, i with
  | .identity, i => i
  | .p, .zero => .zero
  | .p, .identity => .p
  | .p, .p => .p
  | .p, .q => .qp
  | .p, .pq => .p
  | .p, .qp => .qp
  | .q, .zero => .zero
  | .q, .identity => .q
  | .q, .p => .pq
  | .q, .q => .q
  | .q, .pq => .pq
  | .q, .qp => .q

/-- The remaining weight goes on the zero piece. -/
def closureWeightRational : Letter → Piece → ℚ
  | .p, .pq | .q, .qp => 16/121
  | _, _ => 1

def closureWeight (e : Letter) (i : Piece) : ℝ := closureWeightRational e i

def closureFactors : Letter → Piece → List Factor
  | .p, .pq => [(160/483153, ![6, -7, -14, 0])]
  | .q, .qp => [(160/483153, ![6, 14, 7, 0])]
  | _, _ => []

set_option maxHeartbeats 900000 in
theorem closure_residual (e : Letter) (i : Piece) (x : State) (lam : ℝ) :
    closureWeight e i * piece (closureSource e i) x lam - piece i (action e x) lam =
      factorSum (closureFactors e i) x lam := by
  cases e <;> cases i <;>
    norm_num [closureWeight, closureWeightRational, closureSource, closureFactors, factorSum,
      piece, endpoint, payoff, energy_eq, read_eq, action_identity, action_p, action_q, Matrix.cons_val] <;>
    ring

theorem closure_factors_nonneg (e : Letter) (i : Piece) (x : State) (lam : ℝ) :
    0 ≤ factorSum (closureFactors e i) x lam := by
  cases e <;> cases i <;> simp [closureFactors, factorSum] <;> positivity

theorem dominance (e : Letter) (i : Piece) (x : State) (lam : ℝ) :
    ∃ j, piece i (action e x) lam ≤ piece j x lam := by
  have bounds : 0 ≤ closureWeight e i ∧ closureWeight e i ≤ 1 := by
    cases e <;> cases i <;> norm_num [closureWeight, closureWeightRational]
  have bound : piece i (action e x) lam ≤ closureWeight e i * piece (closureSource e i) x lam :=
    sub_nonneg.mp ((closure_residual e i x lam).symm ▸ closure_factors_nonneg e i x lam)
  by_cases h : 0 ≤ piece (closureSource e i) x lam
  · exact ⟨closureSource e i, bound.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right bounds.2 h)⟩
  · refine ⟨.zero, ?_⟩
    rw [piece_zero]
    exact bound.trans (mul_nonpos_of_nonneg_of_nonpos bounds.1 (le_of_not_ge h))

def capConstant : ℝ := 191/4180

theorem capConstant_pos : 0 < capConstant := by norm_num [capConstant]

theorem normalized_cap : capConstant / read readDual = 12033/10285 := by
  rw [readDual_value]
  norm_num [capConstant]

def capFactors : Piece → List Factor
  | .zero => [(1/1386, ![33, -14, 14, -3]), (1/46728, ![0, 236, 160, -39]),
     (1/80712, ![0, 0, 228, -1]), (23/3465, ![0, 0, 0, 1])]
  | .identity => [(191/4180, ![0, 0, 0, 1])]
  | .p => [(1/2970, ![45, -14, 38, -5]), (1/20520, ![0, 152, 76, -25]),
     (3/440, ![0, 0, 0, 1])]
  | .q => [(1/2970, ![45, -38, 14, -1]), (1/20520, ![0, 76, 152, -13]),
     (49/1320, ![0, 0, 0, 1])]
  | .pq => [(1/49233690, ![6165, -2918, 2534, -583]),
     (1/1485370440, ![0, 40156, 28832, -7579]), (1/251778120, ![0, 0, 12540, 173])]
  | .qp => [(1/49233690, ![6165, -2534, 2918, -407]),
     (1/1620309960, ![0, 43804, 28832, -7823]), (3/91550360, ![0, 0, 4180, -373])]

set_option maxHeartbeats 500000 in
theorem cap_residual (i : Piece) (x : State) (lam : ℝ) :
    payoff x lam + capConstant * lam^2 - piece i x lam = factorSum (capFactors i) x lam := by
  cases i <;> norm_num [capConstant, capFactors, factorSum, piece, endpoint, payoff,
    energy_eq, read_eq, action_p, action_q, Matrix.cons_val] <;> ring

theorem cap_factors_nonneg (i : Piece) (x : State) (lam : ℝ) :
    0 ≤ factorSum (capFactors i) x lam := by
  cases i <;> simp [capFactors, factorSum] <;> positivity

theorem cap (i : Piece) (x : State) (lam : ℝ) :
    piece i x lam ≤ energy x + 2 * lam * read x + capConstant * lam^2 := by
  exact sub_nonneg.mp ((cap_residual i x lam).symm ▸ cap_factors_nonneg i x lam)

theorem terminal (x : State) (lam : ℝ) :
    energy x + 2 * lam * read x = piece .identity x lam := rfl

theorem read_sq_le (w : List Letter) (x : State) :
    (read (run action w x) - read x)^2 ≤ capConstant * (energy x - energy (run action w x)) :=
  read_sq_le_of_word action piece energy read dominance cap
    (fun x lam => ⟨.identity, (terminal x lam).le⟩) w x

def sharpPQ : State := ![203/1045, 2491/12540, -173/12540]

def sharpQP : State := ![229/3135, 501/4180, 373/4180]

theorem pq_attains :
    energy sharpPQ - energy (action .p (action .q sharpPQ)) = capConstant ∧
    read (action .p (action .q sharpPQ)) - read sharpPQ = capConstant := by
  norm_num [energy_eq, read_eq, action_p, action_q, sharpPQ, capConstant, Matrix.cons_val]

theorem qp_attains :
    energy sharpQP - energy (action .q (action .p sharpQP)) = capConstant ∧
    read (action .q (action .p sharpQP)) - read sharpQP = capConstant := by
  norm_num [energy_eq, read_eq, action_p, action_q, sharpQP, capConstant, Matrix.cons_val]

/-- The least cap follows from one positive-loss word and the universal upper bound. -/
theorem sharp_gain (c : ℝ) :
    (∀ w : List Letter, ∀ x : State,
      (read (run action w x) - read x)^2 ≤ c * (energy x - energy (run action w x))) ↔
      capConstant ≤ c := by
  constructor
  · intro h
    have bound := h [.q, .p] sharpPQ
    simp only [run, pq_attains.1, pq_attains.2, pow_two] at bound
    exact le_of_mul_le_mul_right bound capConstant_pos
  · intro h w x
    have bound := read_sq_le w x
    have loss := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans bound) capConstant_pos
    exact bound.trans (mul_le_mul_of_nonneg_right h loss)

end

end Max.RemeshingQuadraticEnvelope.Projectors
