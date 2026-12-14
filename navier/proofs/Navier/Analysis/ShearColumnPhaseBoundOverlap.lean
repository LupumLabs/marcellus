import Navier.Analysis.ShearColumnPhaseBoundRest
import Navier.Analysis.ShearColumnPhaseBoundWide

/-!
# Join the positive amplitude estimates at 1.55

The middle trial continues to 1.55. Beyond this point the remaining
drift spend is small enough for a direct quadratic estimate.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set Endpoints

set_option autoImplicit false
noncomputable section

variable {f : Term → ℝ} {a b c d x y : ℝ}

theorem left_inner (h : ∀ k, f k ∈ Icc (leftLower k) (leftUpper k))
    (ha : a ∈ Icc (-0.8:ℝ) (-0.6)) (hd : d^2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.6611 := by
  have sg : Signs leftLower leftUpper := by
    constructor <;> norm_num [cosine, leftLower, leftUpper]
  have hx : a-1.72 ∈ Icc (-2.52:ℝ) (-2.32) := by
    constructor <;> linarith only [ha.1, ha.2]
  refine bound_to h sg hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ _ _
  all_goals
    norm_num [Check, base, linearCoeff, sine, cosine, drift, cross, leftLower, leftUpper, max_def]

theorem mid_inner (h : ∀ k, f k ∈ Icc (midLower k) (midUpper k))
    (ha : a ∈ Icc (0.6:ℝ) 0.8) (hd : d^2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.6611 := by
  have sg : Signs midLower midUpper := by
    constructor <;> norm_num [cosine, midLower, midUpper]
  have hx : a-1.72 ∈ Icc (-1.12:ℝ) (-0.92) := by
    constructor <;> linarith only [ha.1, ha.2]
  refine bound_to h sg hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ _ _
  all_goals
    norm_num [Check, base, linearCoeff, sine, cosine, drift, cross, midLower, midUpper, max_def]

theorem dominate_mid_overlap (h : ∀ k, f k ∈ Icc (midLower k) (midUpper k))
    (ha : a ∈ Icc (0.8:ℝ) 1.55) (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.6611 := by
  have sg : Signs midLower midUpper := by
    constructor <;> norm_num [cosine, midLower, midUpper]
  have hx : a-1.72 ∈ Icc (-0.92:ℝ) (-0.17) := by
    constructor <;> linarith only [ha.1, ha.2]
  have hd : d^2 ≤ 6.72 := by
    linarith only [budget, sq_nonneg b, sq_nonneg c, sq_nonneg (a-0.8), ha.1]
  refine Endpoints.bound h sg hx (by norm_num) (by norm_num) hd ?_ ?_ ?_ ?_ _ _
  all_goals
    norm_num [Check, base, linearCoeff, sine, cosine, drift, cross, midLower, midUpper, max_def]

private theorem join (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.17:ℝ) (-0.12))
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    eval f x y c d ≤ 1.6611 := by
  have hd : d^2 ≤ 3.2 := by
    linarith only [budget, hx.1, sq_nonneg (x+0.17), sq_nonneg (y-0.53), sq_nonneg c]
  have mixed : (0.1396438 - 0.00128*d^2)*|c| * |d| - 0.10914*c^2 ≤ 0.045*d^2 := by
    have sq := sq_nonneg (|c| - 0.64*|d|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at sq
    have prod := mul_nonneg (abs_nonneg c) (abs_nonneg d)
    linarith only [sq, prod, mul_nonneg (sq_nonneg d) prod, sq_nonneg d]
  have drift : -0.096984059 + 0.1106798*|y| - 0.04102*y^2 - 0.03866*c^2 + 0.045 ≤
      0.0185*y^2 := by
    have sq := sq_nonneg (|y|-0.93)
    rw [sub_sq, sq_abs] at sq
    linarith only [sq, abs_nonneg y, sq_nonneg c]
  have sy := sq_nonneg (|y|-0.144)
  rw [sub_sq, sq_abs] at sy
  linarith only [envelope h (p := 0.17) (by norm_num) hx budget, mixed, sy, abs_nonneg y,
    mul_le_mul_of_nonneg_right drift (sq_nonneg d), mul_le_mul_of_nonneg_left hd (sq_nonneg y)]

theorem dominate_overlap (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (ha : a ∈ Icc (1.55:ℝ) 2) (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.6611 := by
  rcases le_total a 1.6 with lo|hi
  · apply join h
    · constructor <;> linarith only [ha.1, lo]
    · rwa [sub_add_cancel, add_sub_cancel_right]
  exact dominate h ⟨hi,ha.2⟩ budget

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.left_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.left_inner

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.mid_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.mid_inner

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_mid_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_mid_overlap

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_overlap
