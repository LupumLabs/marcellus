import Navier.ProbeImpedance.Certificate
import Navier.LocalVelocity.Source

/-! Exact signed word assembly and outward interpolation. -/

namespace Navier.ProbeImpedance

open LocalVelocity Aeneas Aeneas.Std
open scoped BigOperators

noncomputable section

variable {V E : Type*}

/-- Native current words use tail-negative/head-positive incidence. The Lean graph
uses the opposite drop convention on the same oriented edges. -/
def decodeCurrent (words : E → ℤ) (e : E) : ℝ := -((words e : ℤ) : ℝ) / (scale : ℝ)

def decodeLoad (words : V → ℤ) (v : V) : ℝ := (words v : ℝ) / (scale : ℝ)

/-- Full active-vertex divergence of a signed native current column. An outlet has
no active head. Unstored edges of a sparse column are represented by zero words. -/
def balanceWord [DecidableEq V] [Fintype E] (G : GroundedGraph V E) (words : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if G.head e = some v then words e else 0) - (if G.tail e = v then words e else 0))

theorem divergence_decodeCurrent [DecidableEq V] [Fintype E] (G : GroundedGraph V E) (words : E → ℤ) :
    G.divergence (decodeCurrent words) = decodeLoad (balanceWord G words) := by
  funext v
  simp only [GroundedGraph.divergence, GroundedGraph.incidence, decodeLoad, balanceWord,
    Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases tail : G.tail e = v <;> by_cases head : G.head e = some v <;>
    simp [tail, head, decodeCurrent, div_eq_mul_inv]

/-- The graph-dependent witness has no candidate data. Both signed balance equations
must hold at every active cell of the same graph. -/
structure CurrentColumns [DecidableEq V] [Fintype E] (G : GroundedGraph V E) where
  left : E → ℤ
  right : E → ℤ
  leftLoad : V → ℤ
  rightLoad : V → ℤ
  leftBalance : balanceWord G left = leftLoad
  rightBalance : balanceWord G right = rightLoad

/-- Twice the edge resistance for unit shared faces and conductance-two outlets. -/
def doubledResistance (G : GroundedGraph V E) (e : E) : ℤ :=
  if (G.head e).isNone then 1 else 2

def gramWord [Fintype E] (G : GroundedGraph V E) (left right : E → ℤ) : ℤ :=
  ∑ e, doubledResistance G e * (left e * right e)

private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

theorem transfer_eq_gramWord [Fintype E] (G : GroundedGraph V E) (left right : E → ℤ)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1) :
    transfer G (decodeCurrent left) (decodeCurrent right) = (gramWord G left right : ℝ) / (2 * (scale : ℝ) ^ 2) := by
  simp only [transfer, gramWord, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [conductance e]
  cases h : (G.head e).isNone <;>
    simp [doubledResistance, h, decodeCurrent] <;> field_simp [scale_pos.ne']

private theorem transfer_self [Fintype E] (G : GroundedGraph V E) (flow : E → ℝ) :
    transfer G flow flow = G.currentEnergy flow := by
  simp only [transfer, GroundedGraph.currentEnergy, pow_two]

/-- The coefficient numerator before outward division by the square of the scale. -/
def interpolationNumerator (fraction : ℕ) (left cross right : ℤ) : ℤ :=
  let lower : ℤ := (scale : ℤ) - (fraction : ℤ)
  lower ^ 2 * left + 2 * lower * (fraction : ℤ) * cross + (fraction : ℤ) ^ 2 * right

def lowerWeight (fraction : ℕ) : ℝ := 1 - (fraction : ℝ) / (scale : ℝ)

def upperWeight (fraction : ℕ) : ℝ := (fraction : ℝ) / (scale : ℝ)

theorem interpolation_energy_eq [Fintype E] (G : GroundedGraph V E) (left right : E → ℤ)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (fraction : ℕ) (sign : ℝ) (unit : sign ^ 2 = 1) :
    G.currentEnergy (combine (sign * lowerWeight fraction) (sign * upperWeight fraction)
      (decodeCurrent left) (decodeCurrent right)) =
    (interpolationNumerator fraction (gramWord G left left) (gramWord G left right)
      (gramWord G right right) : ℝ) / (2 * (scale : ℝ) ^ 4) := by
  have signFactor (e : E) : combine (sign * lowerWeight fraction) (sign * upperWeight fraction)
      (decodeCurrent left) (decodeCurrent right) e =
      sign * combine (lowerWeight fraction) (upperWeight fraction) (decodeCurrent left) (decodeCurrent right) e := by
    simp only [combine]
    ring
  have unsigned : G.currentEnergy (combine (sign * lowerWeight fraction) (sign * upperWeight fraction)
        (decodeCurrent left) (decodeCurrent right)) = G.currentEnergy (combine (lowerWeight fraction)
        (upperWeight fraction) (decodeCurrent left) (decodeCurrent right)) := by
    simp only [GroundedGraph.currentEnergy, signFactor, mul_pow, unit, one_mul]
  rw [unsigned, currentEnergy_combine, ← transfer_self G (decodeCurrent left),
    ← transfer_self G (decodeCurrent right)]
  simp_rw [transfer_eq_gramWord G _ _ conductance]
  unfold lowerWeight upperWeight interpolationNumerator
  push_cast
  field_simp [scale_pos.ne']

/-- Any successful rounded word at or above the exact interpolated numerator
provides a sound upper cap for the selected signed row. -/
theorem interpolation_energy_le_word [Fintype E] (G : GroundedGraph V E) (left right : E → ℤ)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (fraction : ℕ) (sign : ℝ) (unit : sign ^ 2 = 1) (energy : U128)
    (outward : interpolationNumerator fraction (gramWord G left left) (gramWord G left right)
      (gramWord G right right) ≤ (energy.val : ℤ) * (scale : ℤ) ^ 2) :
    G.currentEnergy (combine (sign * lowerWeight fraction) (sign * upperWeight fraction)
      (decodeCurrent left) (decodeCurrent right)) ≤ energyValue energy := by
  rw [interpolation_energy_eq G left right conductance fraction sign unit]
  have rounded := (Int.cast_le (R := ℝ)).mpr outward
  push_cast at rounded
  calc
    _ ≤ (energy.val : ℝ) * (scale : ℝ) ^ 2 / (2 * (scale : ℝ) ^ 4) :=
      div_le_div_of_nonneg_right rounded (by positivity)
    _ = energyValue energy := by unfold energyValue; field_simp [scale_pos.ne']

end

end Navier.ProbeImpedance
