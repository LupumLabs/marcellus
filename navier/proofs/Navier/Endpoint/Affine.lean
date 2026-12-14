import Navier.Endpoint.WindowArithmetic
import Navier.Semantics.AffineTail
import Mathlib.Data.NNRat.BigOperators

/-! Computed rational windows for the exact affine reconstruction. -/

namespace Navier.Endpoint.Affine

open Semantics HybridModel AmountComparison ObservationWindow
open scoped NNRat

abbrev Windows (cells : ℕ) := Fin cells → ObservationWindow

structure Input (cells : ℕ) where
  right : ℚ≥0
  left : ℚ≥0
  initial : Windows cells
  constant : Windows cells
  slope : Windows cells

namespace Input

variable {cells : ℕ}

def action (d : Input cells) (q : Windows cells) : Windows cells := fun j =>
  ((q ((finRotate cells).symm j)).scale d.right).add ((q (finRotate cells j)).scale d.left)
    |>.add ((q j).scale ((d.right : ℚ) + d.left)).neg

def first (d : Input cells) : Windows cells := fun j =>
  (d.action d.initial j).add (d.constant j)

def second (d : Input cells) : Windows cells := fun j =>
  (d.action d.first j).add (d.slope j)

def power (d : Input cells) : ℕ → Windows cells
  | 0 => d.second
  | k + 1 => d.action (d.power k)

def polynomial (d : Input cells) (h : ℚ≥0) : ℕ → Windows cells
  | 0 => fun j => (d.initial j).add ((d.first j).scale h)
  | k + 1 => fun j => (d.polynomial h k j).add
      ((d.power k j).scale ((h : ℚ) ^ (k + 2) / (k + 2).factorial))

def amountCap (q : Windows cells) : ℚ≥0 := ∑ j, (q j).magnitude

def maximumCap (q : Windows cells) : ℚ≥0 := Finset.univ.sup fun j => (q j).magnitude

def generatorCap (d : Input cells) : ℚ≥0 := 2 * (d.right + d.left)

def tail (d : Input cells) (h : ℚ≥0) (terms : ℕ) : ℚ≥0 :=
  amountCap d.second * d.generatorCap ^ terms * h ^ (terms + 2) / (terms + 2).factorial

/-- Degree twelve, matching the stationary replay's retained polynomial. -/
def endpoint (d : Input cells) (h : ℚ≥0) : Windows cells := fun j =>
  (d.polynomial h 11 j).inflate (d.tail h 11)

theorem polynomial_zero (d : Input cells) (terms : ℕ) : d.polynomial 0 terms = d.initial := by
  induction terms with
  | zero => funext j; simp [polynomial]
  | succ k ih =>
    funext j
    simp [polynomial, ih]

theorem endpoint_zero (d : Input cells) : d.endpoint 0 = d.initial := by
  funext j
  simp [endpoint, polynomial_zero, tail, ObservationWindow.inflate]

def firstCap (d : Input cells) (h : ℚ≥0) : ℚ≥0 :=
  maximumCap d.first + h * maximumCap d.slope

def secondCap (d : Input cells) : ℚ≥0 := maximumCap d.second

noncomputable section

def transport (d : Input cells) : Coefficients :=
  ⟨⟨(d.right : ℝ), by positivity⟩, ⟨(d.left : ℝ), by positivity⟩, 0⟩

private theorem transport_right (d : Input cells) :
    (d.transport.right : ℝ) = (d.right : ℝ) := rfl

private theorem transport_left (d : Input cells) :
    (d.transport.left : ℝ) = (d.left : ℝ) := rfl

/-- Coefficient uncertainty belongs to this reconstruction, not a nearby ODE. -/
structure Covers (d : Input cells) (p : AffineField cells) : Prop where
  right : (p.transport.right : ℝ) = (d.right : ℝ)
  left : (p.transport.left : ℝ) = (d.left : ℝ)
  initial : ∀ j, (d.initial j).Contains (p.initial j)
  constant : ∀ j, (d.constant j).Contains (p.constant j)
  slope : ∀ j, (d.slope j).Contains (p.slope j)

private theorem Covers.generator_eq {d : Input cells} {p : AffineField cells} (covers : d.Covers p) :
    generator cells p.transport = generator cells d.transport := by
  ext r j
  simp [generator_apply, covers.right, covers.left, transport_right, transport_left]

theorem action_contains (d : Input cells) {q : Windows cells} {r : Field cells}
    (covers : ∀ j, (q j).Contains (r j)) :
    ∀ j, (d.action q j).Contains (generator cells d.transport r j) := by
  intro j
  have right := ObservationWindow.scale_contains (d.right : ℚ) (covers ((finRotate cells).symm j))
  have left := ObservationWindow.scale_contains (d.left : ℚ) (covers (finRotate cells j))
  have diagonal := ObservationWindow.scale_contains ((d.right : ℚ) + d.left) (covers j)
  simpa [action, generator_apply, transport_right, transport_left, sub_eq_add_neg] using
    add_contains (add_contains right left) (neg_contains diagonal)

theorem Covers.first_contains {d : Input cells} {p : AffineField cells} (covers : d.Covers p) :
    ∀ j, (d.first j).Contains (p.initialDerivative j) := by
  intro j
  simpa [first, AffineField.initialDerivative, covers.generator_eq] using
    add_contains (d.action_contains covers.initial j) (covers.constant j)

theorem Covers.second_contains {d : Input cells} {p : AffineField cells} (covers : d.Covers p) :
    ∀ j, (d.second j).Contains (p.initialSecond j) := by
  intro j
  simpa [second, AffineField.initialSecond, covers.generator_eq] using
    add_contains (d.action_contains covers.first_contains j) (covers.slope j)

theorem Covers.power_contains {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (k : ℕ) : ∀ j, (d.power k j).Contains ((generator cells p.transport ^ k) p.initialSecond j) := by
  induction k with
  | zero => simpa [power] using covers.second_contains
  | succ k ih =>
    simpa [power, pow_succ', mul_apply_eq_comp, covers.generator_eq] using d.action_contains ih

theorem Covers.polynomial_contains {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (h : ℚ≥0) (terms : ℕ) :
    ∀ j, (d.polynomial h terms j).Contains (p.endpoint terms h j) := by
  induction terms with
  | zero =>
    intro j
    simpa [polynomial, AffineField.endpoint] using
      add_contains (covers.initial j) (scale_contains (h : ℚ) (covers.first_contains j))
  | succ k ih =>
    intro j
    simpa [polynomial, AffineField.endpoint_succ] using
      add_contains (ih j) (scale_contains
        ((h : ℚ) ^ (k + 2) / (k + 2).factorial) (covers.power_contains k j))

theorem amount_le_cap {q : Windows cells} {r : Field cells}
    (covers : ∀ j, (q j).Contains (r j)) : amount r ≤ (amountCap q : ℝ) := by
  simpa [amount, amountCap, NNRat.cast_sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (abs_le_magnitude (covers j)))

theorem norm_le_cap {q : Windows cells} {r : Field cells}
    (covers : ∀ j, (q j).Contains (r j)) : ‖r‖ ≤ (maximumCap q : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact (abs_le_magnitude (covers j)).trans (by
    exact_mod_cast Finset.le_sup (f := fun j => (q j).magnitude) (Finset.mem_univ j))

theorem Covers.tail_bound {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (h : ℚ≥0) (terms : ℕ) : ‖p.value h - p.endpoint terms h‖ ≤ (d.tail h terms : ℝ) := by
  have cap : AffineField.generatorBound p.transport = (d.generatorCap : ℝ) := by
    simp [AffineField.generatorBound, covers.right, covers.left, generatorCap]
  apply (p.endpoint_error_from_amount terms (show (0 : ℝ) ≤ h by positivity)).trans
  rw [cap]
  have bound := amount_le_cap covers.second_contains
  simpa [tail] using div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bound (by positivity : (0 : ℝ) ≤ (d.generatorCap : ℝ) ^ terms))
      (by positivity : (0 : ℝ) ≤ (h : ℝ) ^ (terms + 2)))
    (by positivity : (0 : ℝ) ≤ (terms + 2).factorial)

theorem Covers.endpoint_contains {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (h : ℚ≥0) : ∀ j, (d.endpoint h j).Contains (p.value h j) := by
  intro j
  have error := (norm_le_pi_norm (p.value h - p.endpoint 11 h) j).trans (covers.tail_bound h 11)
  exact inflate_contains (covers.polynomial_contains h 11 j) (by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] using error)

def Covers.enclosure {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (h : ℚ≥0) (j : Fin cells) : ObservationEnclosure (p.value h j) :=
  ⟨d.endpoint h j, covers.endpoint_contains h j⟩

theorem Covers.first_bound {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    (h : ℚ≥0) {t : ℝ} (time : t ∈ Set.Icc 0 (h : ℝ)) : ‖p.first t‖ ≤ (d.firstCap h : ℝ) := by
  apply (p.first_norm time).trans
  simpa [firstCap] using add_le_add (norm_le_cap covers.first_contains)
    (mul_le_mul_of_nonneg_left (norm_le_cap covers.slope) (show (0 : ℝ) ≤ h by positivity))

theorem Covers.second_bound {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    {t : ℝ} (time : 0 ≤ t) : ‖p.second t‖ ≤ (d.secondCap : ℝ) :=
  (p.second_norm time).trans (norm_le_cap covers.second_contains)

theorem Covers.sample_first_bound {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    {w : Field cells} (nonneg : ∀ j, 0 ≤ w j) (normalized : ∑ j, w j = 1)
    (h : ℚ≥0) {t : ℝ} (time : t ∈ Set.Icc 0 (h : ℝ)) :
    |FieldSampling.sample w (p.first t)| ≤ (d.firstCap h : ℝ) :=
  (FieldSampling.sample_norm nonneg normalized _).trans (covers.first_bound h time)

theorem Covers.sample_second_bound {d : Input cells} {p : AffineField cells} (covers : d.Covers p)
    {w : Field cells} (nonneg : ∀ j, 0 ≤ w j) (normalized : ∑ j, w j = 1)
    {t : ℝ} (time : 0 ≤ t) : |FieldSampling.sample w (p.second t)| ≤ (d.secondCap : ℝ) :=
  (FieldSampling.sample_norm nonneg normalized _).trans (covers.second_bound time)

end
end Input
end Navier.Endpoint.Affine

/-- info: 'Navier.Endpoint.Affine.Input.polynomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.polynomial_zero

/-- info: 'Navier.Endpoint.Affine.Input.endpoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.endpoint_zero

/-- info: 'Navier.Endpoint.Affine.Input.action_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.action_contains

/-- info: 'Navier.Endpoint.Affine.Input.Covers.first_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.first_contains

/-- info: 'Navier.Endpoint.Affine.Input.Covers.second_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.second_contains

/-- info: 'Navier.Endpoint.Affine.Input.Covers.power_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.power_contains

/-- info: 'Navier.Endpoint.Affine.Input.Covers.polynomial_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.polynomial_contains

/-- info: 'Navier.Endpoint.Affine.Input.amount_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.amount_le_cap

/-- info: 'Navier.Endpoint.Affine.Input.norm_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.norm_le_cap

/-- info: 'Navier.Endpoint.Affine.Input.Covers.tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.tail_bound

/-- info: 'Navier.Endpoint.Affine.Input.Covers.endpoint_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.endpoint_contains

/-- info: 'Navier.Endpoint.Affine.Input.Covers.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.first_bound

/-- info: 'Navier.Endpoint.Affine.Input.Covers.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.second_bound

/-- info: 'Navier.Endpoint.Affine.Input.Covers.sample_first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.sample_first_bound

/-- info: 'Navier.Endpoint.Affine.Input.Covers.sample_second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.sample_second_bound

/-- info: 'Navier.Endpoint.Affine.Input.Covers.enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Affine.Input.Covers.enclosure
