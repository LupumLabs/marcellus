import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A failed average for a checkerboard pair

The upper triangular family I + aN has N³ = 0. Its endpoints are exchanged by
the involution diag(1,-1,1). The two conjugate energies below each dissipate at
their own endpoint, but their arithmetic mean has a strictly growing direction.
The identity already works on the entire interval.
-/

namespace Navier.Analysis.Relaxation.Control

set_option autoImplicit false
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def flip (v : Point) : Point := (v.1, -v.2.1, v.2.2)

def generator (a : ℝ) (v : Point) : Point :=
  (v.1 + a * v.2.1, v.2.1 + a * v.2.2, v.2.2)

def dot (v w : Point) : ℝ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

/-- The symmetric matrix with rows (3,1,-2), (1,2,-1), (-2,-1,2). -/
def metric (v w : Point) : ℝ :=
  (3 * v.1 + v.2.1 - 2 * v.2.2) * w.1 +
  (v.1 + 2 * v.2.1 - v.2.2) * w.2.1 +
  (-2 * v.1 - v.2.1 + 2 * v.2.2) * w.2.2

def opposite (v w : Point) : ℝ := metric (flip v) (flip w)

theorem exchange (a : ℝ) (v : Point) :
    flip (flip v) = v ∧ flip (generator a v) = generator (-a) (flip v) := by
  simp [flip, generator, add_comm]

theorem symmetric (v w : Point) :
    metric v w = metric w v ∧ opposite v w = opposite w v := by
  unfold opposite metric flip
  constructor <;> ring

theorem endpoint (v : Point) :
    dot v v / 10 ≤ metric v v ∧ metric v v ≤ 6 * dot v v ∧
    dot v v / 10 ≤ metric v (generator 1 v) := by
  rcases v with ⟨x, y, z⟩
  simp only [dot, metric, generator]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [sq_nonneg (29 * x + 10 * y - 20 * z),
      sq_nonneg (451 * y - 90 * z), sq_nonneg z]
  · linarith only [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z),
      sq_nonneg y, sq_nonneg z]
  · linarith only [sq_nonneg (29 * x + 25 * y - 15 * z),
      sq_nonneg (216 * y + 85 * z), sq_nonneg z]

theorem other_endpoint (v : Point) :
    dot v v / 10 ≤ opposite v v ∧ opposite v v ≤ 6 * dot v v ∧
    dot v v / 10 ≤ opposite v (generator (-1) v) := by
  unfold opposite
  rw [(exchange (-1) v).2, neg_neg]
  simpa only [flip, dot, neg_mul_neg] using endpoint (flip v)

/-- An independent metric with no change of scale. -/
theorem identity_common (a : ℝ) (ha : |a| ≤ 1) (v : Point) :
    dot v v / 4 ≤ dot v (generator a v) := by
  rcases v with ⟨x, y, z⟩
  simp only [dot, generator]
  have bound := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs, one_pow] at bound
  linarith only [sq_nonneg (3 * x + 2 * a * y), sq_nonneg (3 * z + 2 * a * y),
    sq_nonneg y, mul_le_mul_of_nonneg_right bound (sq_nonneg y)]

/-- The odd residual 39 - 3 exceeds the permissible 2 · 17.
The mean has dissipation -1 on this vector. -/
theorem average_fails :
    let v : Point := (-3, 2, -3)
    metric v (generator 1 v) = 3 ∧
    metric (flip v) (generator 1 (flip v)) = 39 ∧
    metric (flip v) (flip v) = 17 ∧
    (metric v (generator 1 v) + opposite v (generator 1 v)) / 2 = -1 := by
  norm_num [metric, opposite, flip, generator]

end
end Navier.Analysis.Relaxation.Control

namespace Navier.Analysis.Relaxation.Shear

set_option autoImplicit false
noncomputable section

/-!
A one-stage control. Start from H(a) = I + 3aN for |a| ≤ 1, with N sending
the second coordinate to the first. Subtract rate 1/20 before forming the
midpoint denominator at half-step 20/19. The terminal norm is 30/19, but its
square is checkerboard-even. The pooled stage energy certifies the rate with
condition number below four.
-/

def shifted (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (19 / 20 * v.1 + 3 * a * v.2, 19 / 20 * v.2)

def stage (v : ℝ × ℝ) : ℝ × ℝ := (v.1 / 2 - 15 / 19 * v.2, v.2 / 2)

def flip (v : ℝ × ℝ) : ℝ × ℝ := (v.1, -v.2)

def terminal (v : ℝ × ℝ) : ℝ × ℝ := (2 * (stage v).1 - v.1, 2 * (stage v).2 - v.2)

def dot (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

def pooled (v w : ℝ × ℝ) : ℝ :=
  dot (stage v) (stage w) + dot (stage (flip v)) (stage (flip w))

theorem solve (v : ℝ × ℝ) :
    stage (v.1 + 20 / 19 * (shifted 1 v).1, v.2 + 20 / 19 * (shifted 1 v).2) = v := by
  apply Prod.ext <;> simp only [stage, shifted] <;> ring

theorem terminal_even (v : ℝ × ℝ) :
    dot (terminal v) (terminal v) = dot (terminal (flip v)) (terminal (flip v)) ∧
    1 < dot (terminal (0, 1)) (terminal (0, 1)) := by
  constructor
  · unfold dot terminal stage flip
    ring
  · norm_num [dot, terminal, stage]

theorem pooled_formula (v w : ℝ × ℝ) :
    pooled v w = (v.1 * w.1 + 1261 / 361 * v.2 * w.2) / 2 := by
  unfold pooled dot stage flip
  ring

theorem probe (a : ℝ) (ha : |a| ≤ 1) (v : ℝ × ℝ) :
    dot v v / 2 ≤ pooled v v ∧ pooled v v ≤ 1261 / 361 * (dot v v / 2) ∧
    (1261 : ℝ) / 361 < 4 ∧ 0 ≤ pooled v (shifted a v) := by
  simp only [pooled_formula, dot, shifted]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · linarith only [sq_nonneg v.2]
  · linarith only [sq_nonneg v.1]
  · have bound := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs, one_pow] at bound
    linarith only [sq_nonneg (19 * v.1 + 30 * a * v.2), sq_nonneg v.2,
      mul_le_mul_of_nonneg_right bound (sq_nonneg v.2)]

end
end Navier.Analysis.Relaxation.Shear

/-- info: 'Navier.Analysis.Relaxation.Control.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.exchange

/-- info: 'Navier.Analysis.Relaxation.Control.symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.symmetric

/-- info: 'Navier.Analysis.Relaxation.Control.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.endpoint

/-- info: 'Navier.Analysis.Relaxation.Control.other_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.other_endpoint

/-- info: 'Navier.Analysis.Relaxation.Control.identity_common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.identity_common

/-- info: 'Navier.Analysis.Relaxation.Control.average_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Control.average_fails

/-- info: 'Navier.Analysis.Relaxation.Shear.solve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Shear.solve

/-- info: 'Navier.Analysis.Relaxation.Shear.terminal_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Shear.terminal_even

/-- info: 'Navier.Analysis.Relaxation.Shear.pooled_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Shear.pooled_formula

/-- info: 'Navier.Analysis.Relaxation.Shear.probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.Shear.probe
