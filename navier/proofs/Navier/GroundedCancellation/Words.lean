import Navier.GroundedCancellation.Certificate
import Navier.ProbeImpedance.Words

/-! Original-row word identities and square comparisons for unit shared
conductances and conductance-two outlets. An outgoing native current
contributes positively at the tail and negatively at an active head. -/

namespace Navier.GroundedCancellation

open LocalVelocity ProbeImpedance
open scoped BigOperators

noncomputable section

variable {V E : Type*}

/-- The native balance, with the opposite signs from `ProbeImpedance.balanceWord`. -/
def outgoingWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E) (current : E → ℤ)
    (v : V) : ℤ :=
  ∑ e, ((if G.tail e = v then current e else 0) -
    (if G.head e = some v then current e else 0))

/-- Apply the original shared and outlet conductances to potential words. -/
def operatorWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E) (potential : V → ℤ) :
    V → ℤ :=
  outgoingWord G (fun e =>
    (if (G.head e).isNone then 2 else 1) * (potential (G.tail e) - (G.head e).elim 0 potential))

def residualWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E) (D : ℤ)
    (load potential : V → ℤ) (v : V) : ℤ :=
  D * load v - operatorWord G potential v

/-- The signed contraction numerator over `D²`. -/
def correctedWord [DecidableEq V] [Fintype V] [Fintype E] (G : GroundedGraph V E) (D : ℤ)
    (load goal trial dualTrial : V → ℤ) : ℤ :=
  D * (∑ v, goal v * trial v) + ∑ v, dualTrial v * residualWord G D load trial v

/-- The signed center numerator over `4 D²`. -/
def centerNumerator [DecidableEq V] [Fintype V] [Fintype E] (G : GroundedGraph V E) (D : ℤ)
    (load goal trial dualTrial : V → ℤ) (left right : E → ℤ) : ℤ :=
  4 * correctedWord G D load goal trial dualTrial + gramWord G left right

def wordProblem (G : GroundedGraph V E) (D : ℤ) (load goal trial dualTrial : V → ℤ) : Problem V E where
  graph := G
  load := fun v => load v
  goal := fun v => goal v
  offset := 0
  trial := fun v => (trial v : ℝ) / D
  dualTrial := fun v => (dualTrial v : ℝ) / D

theorem divergence_of_outgoingWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E)
    (D : ℤ) (current : E → ℤ) :
    G.divergence (fun e => (current e : ℝ) / D) =
      fun v => (outgoingWord G current v : ℝ) / D := by
  funext v
  simp only [GroundedGraph.divergence, outgoingWord, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by
    unfold GroundedGraph.incidence
    by_cases tail : G.tail e = v <;> by_cases head : G.head e = some v <;> simp [tail, head]

theorem apply_of_operatorWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (D : ℤ) (potential : V → ℤ) :
    G.apply (fun v => (potential v : ℝ) / D) = fun v => (operatorWord G potential v : ℝ) / D := by
  let current : E → ℤ := fun e =>
    (if (G.head e).isNone then 2 else 1) * (potential (G.tail e) - (G.head e).elim 0 potential)
  have currentEq : G.ohmicCurrent (fun v => (potential v : ℝ) / D) =
      fun e => (current e : ℝ) / D := by
    funext e
    simp only [GroundedGraph.ohmicCurrent, GroundedGraph.drop, conductance, current, Int.cast_mul,
      Int.cast_sub]
    cases G.head e <;> simp [sub_div, mul_div_assoc]
  rw [GroundedGraph.apply, currentEq, divergence_of_outgoingWord]
  rfl

theorem residual_of_word [DecidableEq V] [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (load potential : V → ℤ) :
    (fun v => (load v : ℝ) - G.apply (fun u => (potential u : ℝ) / D) v) =
      fun v => (residualWord G D load potential v : ℝ) / D := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast denominator.ne'
  funext v
  rw [apply_of_operatorWord G conductance]
  simp only [residualWord, Int.cast_sub, Int.cast_mul]
  field_simp [hD]

theorem transfer_of_gramWord [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (left right : E → ℤ) :
    transfer G (fun e => (left e : ℝ) / D) (fun e => (right e : ℝ) / D) =
      (gramWord G left right : ℝ) / (2 * (D : ℝ) ^ 2) := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast denominator.ne'
  simp only [transfer, gramWord, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [conductance e]
  cases h : (G.head e).isNone <;>
    simp [h, doubledResistance] <;> field_simp [hD]

theorem energy_of_gramWord [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (current : E → ℤ) :
    G.currentEnergy (fun e => (current e : ℝ) / D) =
      (gramWord G current current : ℝ) / (2 * (D : ℝ) ^ 2) := by
  rw [← transfer_of_gramWord G conductance denominator]
  simp [GroundedGraph.currentEnergy, transfer, pow_two]

theorem correctedCenter_of_word [DecidableEq V] [Fintype V] [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (load goal trial dualTrial : V → ℤ) :
    (wordProblem G D load goal trial dualTrial).correctedCenter =
      (correctedWord G D load goal trial dualTrial : ℝ) / (D : ℝ) ^ 2 := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast denominator.ne'
  have r := residual_of_word G conductance denominator load trial
  have ctr : pairing (fun v => (trial v : ℝ) / D) (fun v => (goal v : ℝ)) =
      ((∑ v, ((goal v * trial v : ℤ) : ℝ)) : ℝ) / (D : ℝ) := by
    simp only [pairing, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  have corr : pairing (fun v => (dualTrial v : ℝ) / D)
      (fun v => (residualWord G D load trial v : ℝ) / D) =
      ((∑ v, ((dualTrial v * residualWord G D load trial v : ℤ) : ℝ)) : ℝ) / (D : ℝ) ^ 2 := by
    simp only [pairing, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; field_simp [hD]
  change 0 + pairing (fun v => (trial v : ℝ) / D) (fun v => (goal v : ℝ)) +
    pairing (fun v => (dualTrial v : ℝ) / D)
      (fun v => (load v : ℝ) - G.apply (fun u => (trial u : ℝ) / D) v) = _
  rw [zero_add, r, ctr, corr]
  unfold correctedWord
  push_cast
  field_simp [hD]

/-- Compare the square of the scaled error to the product of diagonal Gram words.
The two outgoing balance equations use the complete original operator. -/
theorem native_squared_error [DecidableEq V] [Fintype V] [Fintype E] (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (load goal trial dualTrial : V → ℤ)
    (left right : E → ℤ) (x : V → ℝ) (solves : G.apply x = fun v => (load v : ℝ))
    (leftBalance : outgoingWord G left = residualWord G D load trial)
    (rightBalance : outgoingWord G right = residualWord G D goal dualTrial) :
    (4 * (D : ℝ) ^ 2 * pairing x (fun v => (goal v : ℝ)) -
      (centerNumerator G D load goal trial dualTrial left right : ℝ)) ^ 2 ≤
    (gramWord G left left : ℝ) * (gramWord G right right : ℝ) := by
  let P := wordProblem G D load goal trial dualTrial
  have hd : (0 : ℝ) < D := by exact_mod_cast denominator
  have l : G.divergence (fun e => (left e : ℝ) / D) = P.primalResidual := by
    rw [divergence_of_outgoingWord, leftBalance]
    exact (residual_of_word G conductance denominator load trial).symm
  have r : G.divergence (fun e => (right e : ℝ) / D) = P.dualResidual := by
    rw [divergence_of_outgoingWord, rightBalance]
    exact (residual_of_word G conductance denominator goal dualTrial).symm
  have bound := squared_mixed_error P x solves _ _ l r
  change (2 * (P.observation x - P.correctedCenter) - transfer G _ _) ^ 2 ≤
    G.currentEnergy _ * G.currentEnergy _ at bound
  have obs : P.observation x = pairing x (fun v => (goal v : ℝ)) := zero_add _
  rw [obs, correctedCenter_of_word G conductance denominator load goal trial dualTrial,
    transfer_of_gramWord G conductance denominator,
    energy_of_gramWord G conductance denominator, energy_of_gramWord G conductance denominator] at bound
  have rearrange : 2 * (pairing x (fun v => (goal v : ℝ)) -
        (correctedWord G D load goal trial dualTrial : ℝ) / (D : ℝ) ^ 2) -
      (gramWord G left right : ℝ) / (2 * (D : ℝ) ^ 2) =
      (4 * (D : ℝ) ^ 2 * pairing x (fun v => (goal v : ℝ)) -
        (centerNumerator G D load goal trial dualTrial left right : ℝ)) / (2 * (D : ℝ) ^ 2) := by
    unfold centerNumerator
    push_cast
    field_simp [hd.ne']
    ring
  rw [rearrange, div_pow, div_mul_div_comm, ← pow_two] at bound
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (2 * (D : ℝ) ^ 2) ^ 2)).mp bound

/-- A positive scaling preserves the strict decision from squared word evidence. -/
theorem scaled_strict_sign {q N diagonalProduct normalization : ℝ} (positive : 0 < normalization)
    (bound : (normalization * q - N) ^ 2 ≤ diagonalProduct)
    (margin : diagonalProduct < N ^ 2) :
    (0 < N → 0 < q) ∧ (N < 0 → q < 0) := by
  obtain ⟨pos, neg⟩ := strict_sign_of_squared_error bound margin
  refine ⟨fun h => (mul_pos_iff_of_pos_left positive).mp (pos h), fun h => ?_⟩
  exact lt_of_not_ge fun hq => (not_lt_of_ge (mul_nonneg positive.le hq)) (neg h)

/-- Zero center with zero radius is an exact equality, even for a singular Gram. -/
theorem scaled_exact_zero {q N diagonalProduct normalization : ℝ} (positive : 0 < normalization)
    (bound : (normalization * q - N) ^ 2 ≤ diagonalProduct)
    (centerZero : N = 0) (radiusZero : diagonalProduct = 0) : q = 0 := by
  rw [centerZero, radiusZero, sub_zero] at bound
  exact (mul_eq_zero.mp ((sq_nonpos_iff _).mp bound)).resolve_left positive.ne'

/-- The strict native result from signed center and diagonal product words. -/
theorem native_strict_sign {q : ℝ} {D N L00 L11 : ℤ} (denominator : 0 < D)
    (bound : (4 * (D : ℝ) ^ 2 * q - (N : ℝ)) ^ 2 ≤ (L00 : ℝ) * (L11 : ℝ))
    (margin : L00 * L11 < N ^ 2) : (0 < N → 0 < q) ∧ (N < 0 → q < 0) := by
  have ⟨pos, neg⟩ := scaled_strict_sign (by positivity : 0 < 4 * (D : ℝ) ^ 2) bound
    (by exact_mod_cast margin)
  exact ⟨fun h => pos (by exact_mod_cast h), fun h => neg (by exact_mod_cast h)⟩

/-- The exact-zero native result. A nonzero diagonal product is not this case. -/
theorem native_exact_zero {q : ℝ} {D N L00 L11 : ℤ} (denominator : 0 < D)
    (bound : (4 * (D : ℝ) ^ 2 * q - (N : ℝ)) ^ 2 ≤ (L00 : ℝ) * (L11 : ℝ))
    (centerZero : N = 0) (zeroDiagonal : L00 = 0 ∨ L11 = 0) : q = 0 := by
  have radiusZero : (L00 : ℝ) * (L11 : ℝ) = 0 := by
    rcases zeroDiagonal with h | h <;> simp [h]
  exact scaled_exact_zero (by positivity : 0 < 4 * (D : ℝ) ^ 2) bound (by exact_mod_cast centerZero)
    radiusZero

/-- Interpret the word certificate as an outward real interval. -/
theorem native_interval {q : ℝ} {D N L00 L11 : ℤ} (denominator : 0 < D)
    (bound : (4 * (D : ℝ) ^ 2 * q - (N : ℝ)) ^ 2 ≤ (L00 : ℝ) * (L11 : ℝ)) :
    let center := (N : ℝ) / (4 * (D : ℝ) ^ 2)
    let radius := Real.sqrt ((L00 : ℝ) * (L11 : ℝ)) / (4 * (D : ℝ) ^ 2)
    center - radius ≤ q ∧ q ≤ center + radius := by
  intro center radius
  let s : ℝ := 4 * (D : ℝ) ^ 2
  let d := Real.sqrt ((L00 : ℝ) * (L11 : ℝ))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hp := (sq_nonneg _).trans bound
  have hd : d ^ 2 = (L00 : ℝ) * (L11 : ℝ) := Real.sq_sqrt hp
  change (s * q - (N : ℝ)) ^ 2 ≤ _ at bound
  rw [← hd] at bound
  have h := sq_le_sq.mp bound
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  rw [abs_of_nonneg hd0, abs_le] at h
  change (N : ℝ) / s - d / s ≤ q ∧ q ≤ (N : ℝ) / s + d / s
  rw [← sub_div, ← add_div]
  exact ⟨(div_le_iff₀ hs).mpr (by linarith [h.1]),
    (le_div_iff₀ hs).mpr (by linarith [h.2])⟩

end

end Navier.GroundedCancellation
