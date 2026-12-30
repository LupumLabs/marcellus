import Max.Hypotheses.PolyMax.Energy.Residue.Potential

/-! # Inverse distance means and the weight for the root flux

The weight has the continuous limiting value at every pole of an
injective configuration of positive charges. We specify those values
explicitly, since the physical potential uses totalized division.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

/-- The inverse distance moment of order `k`. -/
def moment (k : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  ∑ i, q i / dist x (p i) ^ k

theorem moment_one (p : Fin n → Space) (q : Fin n → ℝ) :
    moment 1 p q = Kelvin.potential p q := by
  ext x
  simp only [moment, pow_one, Kelvin.potential]

/-- Reciprocal of the length D associated to the inverse-cube weights. -/
def W (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  √((∑ i, weight p q x i) / Kelvin.potential p q x)

/-- Local change of units converting the square-root flux to a
dimensionless mass with unit pole contributions. -/
def U (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ := by
  classical
  exact if h : ∃ i, x = p i then (√(q h.choose))⁻¹ else √(W p q x / Kelvin.potential p q x)

theorem U_eq (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    U p q x = √(W p q x / Kelvin.potential p q x) := by
  rw [U, dif_neg (not_exists.mpr away)]

theorem U_pole (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    U p q (p i) = (√(q i))⁻¹ := by
  have h : ∃ j, p i = p j := ⟨i, rfl⟩
  rw [U, dif_pos h, ← hp h.choose_spec]

theorem U_nonneg (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : 0 ≤ U p q x := by
  unfold U
  split <;> positivity

theorem off_near (away : ∀ i, x ≠ p i) : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
  eventually_all.mpr fun i => eventually_ne_nhds (away i)

theorem moment_smooth (k : ℕ) (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 2 (moment k p q) x := by
  apply ContDiffAt.sum
  exact fun i _ => contDiffAt_const.div
    ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow k)
    (pow_ne_zero k (dist_ne_zero.mpr (away i)))

variable [NeZero n]

theorem moment_pos (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    0 < moment k p q x :=
  Finset.sum_pos (fun i _ => div_pos (pos i) (pow_pos (dist_pos.mpr (away i)) k))
    Finset.univ_nonempty

theorem W_pos (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) : 0 < W p q x :=
  Real.sqrt_pos.mpr (div_pos (moment_pos 3 pos away) (potential_pos pos away))

theorem U_pos (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) : 0 < U p q x := by
  rw [U_eq q away]
  exact Real.sqrt_pos.mpr (div_pos (W_pos pos away) (potential_pos pos away))

theorem W_smooth (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 2 (W p q) x := by
  have v := potential_pos pos away
  exact ((moment_smooth 3 q away).div (potential_smooth q away) v.ne').sqrt
    (div_pos (moment_pos 3 pos away) v).ne'

theorem U_smooth (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 2 (U p q) x := by
  have v := potential_pos pos away
  exact (((W_smooth pos away).div (potential_smooth q away) v.ne').sqrt
    (div_pos (W_pos pos away) v).ne').congr_of_eventuallyEq
      ((off_near away).mono fun _ a => U_eq q a)

theorem U_compare (pos : ∀ i, 0 < q i) (hr : 0 < R)
    (size : ∀ i, 2 * R ≤ dist x (p i)) (hy : dist x y ≤ R) :
    U p q x ≤ 3 * U p q y := by
  have dx (i) : 0 < dist x (p i) := by linarith [size i]
  have dy (i) : 0 < dist y (p i) := by linarith [size i, dist_triangle x y (p i)]
  have ox := fun i => dist_pos.mp (dx i)
  have oy := fun i => dist_pos.mp (dy i)
  have vx := potential_pos pos ox
  have vy := potential_pos pos oy
  have cv : Kelvin.potential p q y ≤ 2 * Kelvin.potential p q x := by
    simp only [Kelvin.potential, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := pos i
    have := dx i
    have := dy i
    field_simp
    linarith [size i, dist_triangle x y (p i)]
  have cs : moment 3 p q x ≤ 4 * moment 3 p q y := by
    simp only [moment, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := pos i
    have := dx i
    have := dy i
    have d : dist y (p i) ≤ 3 / 2 * dist x (p i) := by
      linarith [size i, dist_triangle y x (p i), dist_comm y x]
    field_simp
    linarith [pow_le_pow_left₀ (dy i).le d 3, pow_pos (dx i) 3]
  have cw : W p q x ≤ 3 * W p q y := by
    have s := moment_pos 3 pos oy
    change √(moment 3 p q x / Kelvin.potential p q x) ≤
      3 * √(moment 3 p q y / Kelvin.potential p q y)
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (div_pos s vy).le]
    field_simp
    linarith [mul_le_mul cs cv vy.le (by positivity), mul_pos s vx]
  have w := W_pos pos oy
  rw [U_eq q ox, U_eq q oy, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (div_pos w vy).le]
  field_simp
  linarith [mul_le_mul cw cv vy.le (by positivity), mul_pos w vx]

end
end Max.Hypotheses.PolyMax.Energy.Scale
