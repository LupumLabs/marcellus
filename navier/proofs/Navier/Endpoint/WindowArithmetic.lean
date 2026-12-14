import Navier.Endpoint.Threshold
import Mathlib.Tactic.Ring

/-! Signed rational arithmetic for existing observation windows. -/

namespace Navier.Endpoint.ObservationWindow

open scoped NNRat

def ofBounds (lower upper : ℚ) (ordered : lower ≤ upper) : ObservationWindow :=
  ⟨(lower + upper) / 2, ⟨(upper - lower) / 2, div_nonneg (sub_nonneg.mpr ordered) (by norm_num)⟩⟩

def exact (value : ℚ) : ObservationWindow := ⟨value, 0⟩

def add (x y : ObservationWindow) : ObservationWindow :=
  ⟨x.center + y.center, x.radius + y.radius⟩

def neg (x : ObservationWindow) : ObservationWindow := ⟨-x.center, x.radius⟩

def scale (c : ℚ) (x : ObservationWindow) : ObservationWindow :=
  let factor : ℚ≥0 := ⟨|c|, abs_nonneg c⟩
  ⟨c * x.center, factor * x.radius⟩

def inflate (x : ObservationWindow) (radius : ℚ≥0) : ObservationWindow :=
  ⟨x.center, x.radius + radius⟩

def magnitude (x : ObservationWindow) : ℚ≥0 :=
  let center : ℚ≥0 := ⟨|x.center|, abs_nonneg _⟩
  center + x.radius

@[simp] theorem scale_zero (x : ObservationWindow) : x.scale 0 = exact 0 := by
  change ObservationWindow.mk (0 * x.center) _ = ObservationWindow.mk 0 0
  apply congrArg₂ ObservationWindow.mk (zero_mul x.center)
  apply NNRat.ext
  change |(0 : ℚ)| * (x.radius : ℚ) = 0
  simp

@[simp] theorem scale_exact_zero (c : ℚ) : (exact 0).scale c = exact 0 := by
  simp [scale, exact]

@[simp] theorem add_exact_zero (x : ObservationWindow) : x.add (exact 0) = x := by
  cases x
  simp [add, exact]

noncomputable section

theorem ofBounds_contains_iff (lower upper : ℚ) (ordered : lower ≤ upper) (value : ℝ) :
    (ofBounds lower upper ordered).Contains value ↔ (lower : ℝ) ≤ value ∧ value ≤ (upper : ℝ) := by
  rw [contains_iff]
  simp only [ofBounds, ObservationWindow.lower, ObservationWindow.upper]
  push_cast
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith

theorem exact_contains (value : ℚ) : (exact value).Contains (value : ℝ) := by
  simp [exact, Contains]

theorem add_contains {x y : ObservationWindow} {a b : ℝ}
    (ha : x.Contains a) (hb : y.Contains b) : (x.add y).Contains (a + b) := by
  change |((x.center + y.center : ℚ) : ℝ) - (a + b)| ≤ (x.radius + y.radius : ℚ≥0)
  push_cast
  have split : (x.center : ℝ) + y.center - (a + b) =
      ((x.center : ℝ) - a) + ((y.center : ℝ) - b) := by ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem neg_contains {x : ObservationWindow} {a : ℝ} (ha : x.Contains a) :
    x.neg.Contains (-a) := by
  change |((-x.center : ℚ) : ℝ) - -a| ≤ (x.radius : ℝ)
  rw [Rat.cast_neg, show -(x.center : ℝ) - -a = -((x.center : ℝ) - a) by ring, abs_neg]
  exact ha

theorem scale_contains (c : ℚ) {x : ObservationWindow} {a : ℝ} (ha : x.Contains a) :
    (x.scale c).Contains ((c : ℝ) * a) := by
  dsimp only [scale, Contains]
  push_cast
  rw [← mul_sub, abs_mul]
  change |(c : ℝ)| * |(x.center : ℝ) - a| ≤ ((|c| : ℚ) : ℝ) * (x.radius : ℝ)
  rw [Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem inflate_contains {x : ObservationWindow} {a b : ℝ} {radius : ℚ≥0}
    (ha : x.Contains a) (error : |a - b| ≤ (radius : ℝ)) :
    (x.inflate radius).Contains b := by
  change |(x.center : ℝ) - b| ≤ (x.radius + radius : ℚ≥0)
  push_cast
  exact (abs_sub_le (x.center : ℝ) a b).trans (add_le_add ha error)

theorem abs_le_magnitude {x : ObservationWindow} {a : ℝ} (ha : x.Contains a) :
    |a| ≤ (x.magnitude : ℝ) := by
  have split : a = (x.center : ℝ) - ((x.center : ℝ) - a) := by ring
  rw [split]
  have triangle := (abs_sub (x.center : ℝ) ((x.center : ℝ) - a)).trans (add_le_add le_rfl ha)
  simpa [magnitude] using triangle

end
end Navier.Endpoint.ObservationWindow

/-- info: 'Navier.Endpoint.ObservationWindow.scale_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.scale_zero

/-- info: 'Navier.Endpoint.ObservationWindow.scale_exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.scale_exact_zero

/-- info: 'Navier.Endpoint.ObservationWindow.add_exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.add_exact_zero

/-- info: 'Navier.Endpoint.ObservationWindow.ofBounds_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.ofBounds_contains_iff

/-- info: 'Navier.Endpoint.ObservationWindow.exact_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.exact_contains

/-- info: 'Navier.Endpoint.ObservationWindow.add_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.add_contains

/-- info: 'Navier.Endpoint.ObservationWindow.neg_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.neg_contains

/-- info: 'Navier.Endpoint.ObservationWindow.scale_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.scale_contains

/-- info: 'Navier.Endpoint.ObservationWindow.inflate_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.inflate_contains

/-- info: 'Navier.Endpoint.ObservationWindow.abs_le_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.abs_le_magnitude
