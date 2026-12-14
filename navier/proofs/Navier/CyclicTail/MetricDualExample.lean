import Navier.CyclicTail.MetricDual

/-!
# Two tests can beat every single chord

On a three-dimensional orthonormal frame take S(a,b,c) = (0,3a,3b).
Test the graph (I + S)u ↦ (I - S)u. The two consecutive tests cancel
the middle coordinate and force a conversion of at least 9. This example
concerns a general graph, with no identification with the Fourier drift.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A concrete frame for the example, supported at a single site. -/
theorem frame_exists :
    ∃ e : Fin 3 → Lattice, ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
  refine ⟨fun i => lp.single 2 (0 : Wave) (EuclideanSpace.single i 1), ?_⟩
  intro i j
  rw [lp.inner_single_left, lp.single_apply_self, EuclideanSpace.inner_single_left]
  simp

variable (e : Fin 3 → Lattice)

def coord (a b c : ℝ) : Lattice :=
  a • e 0 + b • e 1 + c • e 2

def input (a b c : ℝ) : Lattice := coord e a (b + 3 * a) (c + 3 * b)

def image (a b c : ℝ) : Lattice := coord e a (b - 3 * a) (c - 3 * b)

variable {e}
variable (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then (1 : ℝ) else 0)

include he

private theorem coord_sq (a b c : ℝ) :
    ‖coord e a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [coord, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he]
  simp +decide
  ring

private theorem polynomial (a b c r : ℝ) (hr : |r| ≤ 1) :
    ‖r • coord e a b c + (1 - r ^ 2) • coord e 0 (3 * a) (3 * b) -
        (r * (1 - r ^ 2)) • coord e 0 0 (9 * a)‖ ≤ 17 / 2 * ‖coord e a b c‖ := by
  have first : ‖coord e 0 (3 * a) (3 * b)‖ ≤ 3 * ‖coord e a b c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, coord_sq he, coord_sq he]
    nlinarith [sq_nonneg c]
  have second : ‖coord e 0 0 (9 * a)‖ ≤ 9 * ‖coord e a b c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, coord_sq he, coord_sq he]
    nlinarith [sq_nonneg b, sq_nonneg c]
  have pos : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have small : |r| * (1 - r ^ 2) ≤ 1 / 2 := by
    have h : |r| * (1 - |r|) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * |r| - 1)]
    calc
      _ = |r| * (1 - |r|) * (1 + |r|) := by rw [← sq_abs r]; ring
      _ ≤ 1 / 4 * 2 := mul_le_mul h (by linarith) (by positivity) (by norm_num)
      _ = _ := by norm_num
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg pos]
  linarith only [first, second, mul_le_of_le_one_left (norm_nonneg (coord e a b c)) hr,
    mul_le_of_le_one_left (norm_nonneg (coord e 0 (3 * a) (3 * b)))
      (show 1 - r ^ 2 ≤ 1 by linarith [sq_nonneg r]),
    mul_le_mul_of_nonneg_right small (norm_nonneg (coord e 0 0 (9 * a)))]

/-- Uniformly over all nonnegative chord lengths and all graph inputs. -/
theorem single (a b c t : ℝ) (ht : 0 ≤ t) :
    ‖input e a b c - t • image e a b c‖ ≤
      17 / 2 * ‖input e a b c + t • image e a b c‖ := by
  let r := (1 - t) / (1 + t)
  have den : 0 < 1 + t := by positivity
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_div, abs_of_pos den, div_le_iff₀ den, abs_le]
    constructor <;> linarith
  have eq : r * (1 + t) = 1 - t := div_mul_cancel₀ _ den.ne'
  have h := polynomial he ((1 + t) * a) ((1 + t) * b + 3 * r * ((1 + t) * a))
    ((1 + t) * c + 3 * r * ((1 + t) * b)) r hr
  have adjust (u : ℝ) : (1 - t)*u = r * ((1 + t)*u) := by rw [← mul_assoc r, eq]
  have plus : input e a b c + t • image e a b c =
      coord e ((1 + t) * a) ((1 + t) * b + 3 * r * ((1 + t) * a))
        ((1 + t) * c + 3 * r * ((1 + t) * b)) := by
    rw [mul_assoc 3 r, mul_assoc 3 r, ← adjust, ← adjust]
    unfold input image coord
    module
  have minus : input e a b c - t • image e a b c =
      coord e (r * ((1 + t) * a)) (r * ((1 + t) * b) + 3 * ((1 + t) * a))
        (r * ((1 + t) * c) + 3 * ((1 + t) * b)) := by
    rw [← adjust, ← adjust, ← adjust]
    unfold input image coord
    module
  rw [plus, minus]
  convert h using 2
  unfold coord
  module

omit he in
private def tests (s : ℚ) (k : Bool) : Fin 3 → ℚ :=
  if k then ![0, 3, 9 * s] else ![1, 3 * s, 0]

omit he in
private def factor (v : Fin 3 → ℚ) : Factors (Fin 3) Unit where
  col _ := v
  weight _ := 2
  nonneg _ := by norm_num

/-- Two directions force 81m ≤ b even though every single chord costs at most 17/2. -/
theorem two {M : Lattice →L[ℝ] Lattice} {m b : ℝ} (hs : IsSelfAdjoint M)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (test : ∀ x y z, 0 ≤ ⟪M (input e x y z), image e x y z⟫_ℝ) :
    81 * m ≤ b := by
  have frame : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then ((1 : ℚ) : ℝ) else 0 := by
    simpa using he
  have pair (k : Bool) : 0 ≤ ⟪M (vector e (tests 1 k)), vector e (tests (-1) k)⟫_ℝ := by
    cases k
    · simpa [vector, Fin.sum_univ_three, tests, input, image, coord] using test 1 0 0
    · have h := test 0 3 0
      norm_num [vector, Fin.sum_univ_three, tests, input, image, coord, Matrix.cons_val_two] at h ⊢
      exact h
  have fac : ∀ i j, product (fun _ => 1) (tests 1) (tests (-1)) i j +
      product (fun _ => 1) (tests (-1)) (tests 1) i j =
      (factor ![1, 0, 0]).gram i j - (factor ![0, 0, 9]).gram i j := by
    decide +kernel
  have h := bound (d := fun _ => 1) frame hs scale (fun _ => by norm_num) pair fac
  norm_num [Factors.mass, Fin.sum_univ_three, Factors.gram, factor, product,
    Matrix.cons_val_two] at h
  linarith only [h]

/-- The diagonal weights 81, 9, 1 attain the two-test bound.
Extend by the identity on the orthogonal complement of the frame. -/
theorem sharp :
    ∃ M : Lattice →L[ℝ] Lattice, IsSelfAdjoint M ∧
      (∀ x, ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ 81 * ‖x‖ ^ 2) ∧
      ∀ a b c, 0 ≤ ⟪M (input e a b c), image e a b c⟫_ℝ := by
  let M := ContinuousLinearMap.id ℝ Lattice +
    (80 : ℝ) • (innerSL ℝ (e 0)).smulRight (e 0) +
    (8 : ℝ) • (innerSL ℝ (e 1)).smulRight (e 1)
  have entry (u v : Lattice) : ⟪M u, v⟫_ℝ = ⟪u, v⟫_ℝ +
      80 * (⟪e 0, u⟫_ℝ * ⟪e 0, v⟫_ℝ) + 8 * (⟪e 1, u⟫_ℝ * ⟪e 1, v⟫_ℝ) := by
    simp [M, inner_add_left, real_inner_smul_left]
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [real_inner_comm (M v) u, entry, entry, real_inner_comm u v]
    ring
  · intro x
    have h := sq_nonneg ‖x - ⟪e 0, x⟫_ℝ • e 0 - ⟪e 1, x⟫_ℝ • e 1‖
    rw [← real_inner_self_eq_norm_sq] at h
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (e 0) x, real_inner_comm (e 1) x, he] at h
    simp +decide at h
    rw [entry, real_inner_self_eq_norm_sq]
    constructor <;> nlinarith only [h, sq_nonneg ⟪e 0, x⟫_ℝ, sq_nonneg ⟪e 1, x⟫_ℝ]
  · intro a b c
    rw [entry]
    simp only [input, image, coord, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he]
    simp +decide
    linarith only [sq_nonneg c]

end
end Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.single

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.two

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.sharp

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.frame_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.Shift.frame_exists
