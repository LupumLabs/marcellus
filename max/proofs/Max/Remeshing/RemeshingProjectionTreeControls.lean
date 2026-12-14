import Max.Remeshing.RemeshingProjectionTree
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Controls for tree collapse

Lines through integer vectors in the plane give rational instances of the
hypotheses of `Max.RemeshingProjectionTree`. The parameter sites are points of
`ℝ × ℝ` with the sup distance. At the field `(1, 0)`, the lines through
`(1, 0)`, `(1, 1)`, `(0, 1)` attain the three-point estimate and the
one-level tree bound. In a two-site control the loss floor fails with the
norm in place of the distance to the common space. An out-and-back word
compares the tree bound with the bound that has the word length in place of
the depth. Twelve lines around the plane with gap bounds only between
consecutive positions move a unit field by more than the tree bound. The
lines through `(1, 0)`, `(1, 1)`, `(0, 1)`, `(-1, 1)` around a square move a
unit field by `5/4`, more than the one-level form of the bound allows.
-/

namespace Max.RemeshingProjectionTreeControls

open RemeshingProjectionCycle RemeshingProjectionTree
open scoped InnerProductSpace

set_option autoImplicit false

section Lines

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projector onto the line through `v`. For `v = 0` it is the zero projector. -/
noncomputable def line (v : H) : Projection H where
  toLinearMap :=
    { toFun := fun x => (⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ) • v
      map_add' := fun x y => by simp only [inner_add_right, add_div, add_smul]
      map_smul' := fun a x => by
        simp only [real_inner_smul_right, mul_div_assoc, smul_smul, RingHom.id_apply] }
  symmetric := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm v x]
    ring
  idempotent := fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_right]
    by_cases zero : ⟪v, v⟫_ℝ = 0
    · rw [inner_self_eq_zero.mp zero, smul_zero, smul_zero]
    · rw [mul_div_assoc, div_self zero, mul_one]

theorem line_apply (v x : H) : line v x = (⟪v, x⟫_ℝ / ⟪v, v⟫_ℝ) • v := rfl

/-- If `‖v - p v‖ ^ 2 = g * ‖v‖ ^ 2`, every field `y` fixed by `line v` has
`‖y - p y‖ ^ 2 = g * ‖y‖ ^ 2`. -/
theorem line_gap_eq (v : H) (p : Projection H) (g : ℝ) (gap : ‖v - p v‖ ^ 2 = g * ‖v‖ ^ 2)
    (y : H) (fixed : line v y = y) : ‖y - p y‖ ^ 2 = g * ‖y‖ ^ 2 := by
  rw [← fixed, line_apply, map_smul, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow, gap]
  ring

/-- If `‖v - p v‖ ^ 2 ≤ g * ‖v‖ ^ 2`, every field `y` fixed by `line v` has
`‖y - p y‖ ^ 2 ≤ g * ‖y‖ ^ 2`. -/
theorem line_gap_le (v : H) (p : Projection H) (g : ℝ) (gap : ‖v - p v‖ ^ 2 ≤ g * ‖v‖ ^ 2)
    (y : H) (fixed : line v y = y) : ‖y - p y‖ ^ 2 ≤ g * ‖y‖ ^ 2 := by
  rw [← fixed, line_apply, map_smul, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left gap (sq_nonneg ‖⟪v, y⟫_ℝ / ⟪v, v⟫_ℝ‖)]

/-- The identity projector. -/
def whole : Projection H where
  toLinearMap := LinearMap.id
  symmetric := fun _ _ => rfl
  idempotent := fun _ => rfl

theorem whole_apply (x : H) : whole x = x := rfl

end Lines

section Plane

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)` of the plane. -/
noncomputable def vec (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

theorem vec_inner (a b c d : ℝ) : ⟪vec a b, vec c d⟫_ℝ = a * c + b * d := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem vec_smul (r a b : ℝ) : r • vec a b = vec (r * a) (r * b) := by
  ext i
  fin_cases i <;> simp [vec]

theorem vec_sub (a b c d : ℝ) : vec a b - vec c d = vec (a - c) (b - d) := by
  ext i
  fin_cases i <;> simp [vec]

theorem vec_norm_sq (a b : ℝ) : ‖vec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner]
  ring

theorem vec_norm (a b : ℝ) : ‖vec a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← vec_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem line_vec (a b c d : ℝ) :
    line (vec a b) (vec c d) =
      vec ((a * c + b * d) / (a * a + b * b) * a) ((a * c + b * d) / (a * a + b * b) * b) := by
  rw [line_apply, vec_inner, vec_inner, vec_smul]

private theorem norm_one_zero : ‖vec 1 0‖ = 1 := by
  rw [vec_norm]
  norm_num

/-- A site of `Fin n`, with the distance pulled back along `f` from the sup distance on
`ℝ × ℝ`. -/
structure Sites {n : ℕ} (f : Fin n → ℝ × ℝ) where
  index : Fin n

noncomputable instance {n : ℕ} (f : Fin n → ℝ × ℝ) : PseudoMetricSpace (Sites f) :=
  PseudoMetricSpace.induced (fun s => f s.index) inferInstance

theorem sites_dist {n : ℕ} (f : Fin n → ℝ × ℝ) (s t : Sites f) :
    dist s t = dist (f s.index) (f t.index) := rfl

private theorem clog_two : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 (by norm_num)

private theorem clog_four : Nat.clog 2 4 = 2 := Nat.clog_pow 2 2 (by norm_num)

end Plane

section Attained

/-- The sites `(0, 0)`, `(1, 0)`, `(2, 0)`. -/
noncomputable def axisSite : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)

/-- The vectors `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
noncomputable def octantVec : Fin 3 → Plane
  | 0 => vec 1 0
  | 1 => vec 1 1
  | 2 => vec 0 1

/-- The lines through `octantVec`. -/
noncomputable def octant (s : Sites axisSite) : Projection Plane := line (octantVec s.index)

/-- The parameter sequence `0, 1, 2, 0, 0, ...`. -/
def stair : ℕ → Sites axisSite
  | 1 => ⟨1⟩
  | 2 => ⟨2⟩
  | _ => ⟨0⟩

/-- The parameter sequence `0, 1, 0, 0, ...`. -/
def bounce : ℕ → Sites axisSite
  | 1 => ⟨1⟩
  | _ => ⟨0⟩

private theorem octant_gap (s t : Fin 3) :
    ‖octantVec s - line (octantVec t) (octantVec s)‖ ^ 2 =
      1 / 2 * dist (axisSite s) (axisSite t) * ‖octantVec s‖ ^ 2 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [octantVec, axisSite, line_vec, vec_sub, vec_norm_sq, Prod.dist_eq, Real.dist_eq]

/-- Three-point control. The lines `octant` through `(1, 0)`, `(1, 1)`, `(0, 1)` at the sites
`(0, 0)`, `(1, 0)`, `(2, 0)` have `‖y - octant t y‖ ^ 2 = 1/2 * dist s t * ‖y‖ ^ 2` for every
field `y` fixed by `octant s`. At the unit field `(1, 0)`, both sides of the three-point estimate
of `three_point_family` for `stair 0`, `stair 1`, `stair 2` equal `1/2`. The closed word through
`bounce 1` and back moves `(1, 0)`, fixed by `octant (bounce 0)`, by `1/2`, and the bound of
`closed_word_le` for this word is `1/2`. -/
theorem three_point_attained :
    (∀ s t y, octant s y = y → ‖y - octant t y‖ ^ 2 = 1 / 2 * dist s t * ‖y‖ ^ 2) ∧
      ‖octant (stair 2) (octant (stair 1) (vec 1 0)) - octant (stair 2) (vec 1 0)‖ = 1 / 2 ∧
      1 / 2 * Real.sqrt (dist (stair 2) (stair 1) * dist (stair 1) (stair 0)) * ‖vec 1 0‖ =
        1 / 2 ∧
      octant (bounce 0) (vec 1 0) = vec 1 0 ∧ bounce 2 = bounce 0 ∧
      ‖wordMap (visits (fun k => octant (bounce k)) 0 2) (vec 1 0) - vec 1 0‖ = 1 / 2 ∧
      min 2 ((1 / 2 : ℝ) * Nat.clog 2 2 * (∑ k ∈ Finset.range 2, dist (bounce k) (bounce (k + 1))) /
        2) * ‖vec 1 0‖ = 1 / 2 := by
  refine ⟨fun s t y hy => line_gap_eq _ (octant t) _ (octant_gap s.index t.index) y hy,
    ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [octant, stair, octantVec, line_vec, vec_sub, vec_norm]
    norm_num
  · rw [norm_one_zero, sites_dist, sites_dist]
    norm_num [stair, axisSite, Prod.dist_eq, Real.dist_eq]
  · simp only [octant, bounce, octantVec, line_vec]
    norm_num
  · simp only [visits, wordMap_cons, wordMap_nil, octant, bounce, octantVec, line_vec, vec_sub,
      vec_norm]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, sites_dist, clog_two,
      norm_one_zero]
    norm_num [bounce, axisSite, Prod.dist_eq, Real.dist_eq]

end Attained

section Floor

/-- The sites `(0, 0)` and `(1, 0)`. -/
noncomputable def pairSite : Fin 2 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)

/-- The common line through `(0, 1)`. -/
noncomputable def vertical : Projection Plane := line (vec 0 1)

/-- The identity projector and `vertical`. -/
noncomputable def splitProjection : Fin 2 → Projection Plane
  | 0 => whole
  | 1 => vertical

/-- The projectors `splitProjection` at the sites `pairSite`. -/
noncomputable def split (s : Sites pairSite) : Projection Plane := splitProjection s.index

/-- The parameter sequence `0, 1, 0, 0, ...`. -/
def toggle : ℕ → Sites pairSite
  | 1 => ⟨1⟩
  | _ => ⟨0⟩

private theorem vertical_zero {y : Plane} (h : vertical y = 0) : y - vertical y = y := by
  rw [h, sub_zero]

private theorem split_lower (s t : Fin 2) (y : Plane) (fixed : splitProjection s y = y)
    (orthogonal : vertical y = 0) :
    1 * dist (pairSite s) (pairSite t) * ‖y‖ ^ 2 ≤ ‖y - splitProjection t y‖ ^ 2 := by
  fin_cases s <;> fin_cases t
  · simp [pairSite]
  · norm_num [pairSite, splitProjection, Prod.dist_eq, Real.dist_eq, vertical_zero orthogonal]
  · have zero : y = 0 := fixed.symm.trans orthogonal
    simp [zero]
  · simp [pairSite]

private theorem split_upper (s t : Fin 2) (y : Plane) (fixed : splitProjection s y = y) :
    ‖y - splitProjection t y‖ ^ 2 ≤ 1 * dist (pairSite s) (pairSite t) * ‖y‖ ^ 2 := by
  fin_cases s <;> fin_cases t
  · simp [splitProjection, whole_apply]
  · norm_num [pairSite, Prod.dist_eq, Real.dist_eq]
    exact vertical.residual_sq_le y
  · norm_num [pairSite, Prod.dist_eq, Real.dist_eq]
    exact (Projection.residual_sq_le whole y)
  · simp only [Fin.isValue, Fin.mk_one] at fixed ⊢
    rw [fixed, sub_self, norm_zero]
    simp

private theorem exp_neg_two : Real.exp (-2) < 1 / 2 := by
  have grow : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have small : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) grow
  linarith

/-- Floor control. Let `vertical` be the line through `(0, 1)` and let `split` send the sites
`(0, 0)` and `(1, 0)` to the identity and to `vertical`. Every `split s` fixes the range of
`vertical`. Every field `y` fixed by `split s` with `vertical y = 0` has
`1 * dist s t * ‖y‖ ^ 2 ≤ ‖y - split t y‖ ^ 2`, and every field `y` fixed by `split s` has
`‖y - split t y‖ ^ 2 ≤ 1 * dist s t * ‖y‖ ^ 2`. The closed word through `toggle 1` and back has
variation `2`. The field `(1, 1)`, fixed by `split (toggle 0)`, has doubled loss `1`; this is
less than `(1 - exp (-2)) * ‖(1, 1)‖ ^ 2` and at least
`(1 - exp (-2)) * ‖(1, 1) - vertical (1, 1)‖ ^ 2`. The field `(0, 1)` has doubled loss `0`,
which is less than `(1 - exp (-2)) * ‖(0, 1)‖ ^ 2`. -/
theorem floor_needs_common :
    (∀ s y, split s (vertical y) = vertical y) ∧
      (∀ s t y, split s y = y → vertical y = 0 →
        1 * dist s t * ‖y‖ ^ 2 ≤ ‖y - split t y‖ ^ 2) ∧
      (∀ s t y, split s y = y → ‖y - split t y‖ ^ 2 ≤ 1 * dist s t * ‖y‖ ^ 2) ∧
      toggle 2 = toggle 0 ∧
      ∑ k ∈ Finset.range 2, dist (toggle k) (toggle (k + 1)) = 2 ∧
      split (toggle 0) (vec 1 1) = vec 1 1 ∧
      2 * loss (visits (fun k => split (toggle k)) 0 2) (vec 1 1) = 1 ∧
      1 < (1 - Real.exp (-2)) * ‖vec 1 1‖ ^ 2 ∧
      (1 - Real.exp (-2)) * ‖vec 1 1 - vertical (vec 1 1)‖ ^ 2 ≤ 1 ∧
      2 * loss (visits (fun k => split (toggle k)) 0 2) (vec 0 1) = 0 ∧
      0 < (1 - Real.exp (-2)) * ‖vec 0 1‖ ^ 2 := by
  have small := exp_neg_two
  have positive := Real.exp_pos (-2)
  have loss_two (y : Plane) :
      2 * loss (visits (fun k => split (toggle k)) 0 2) y = ‖y‖ ^ 2 - ‖vertical y‖ ^ 2 := by
    rw [word_loss]
    rfl
  refine ⟨?_, fun s t y hy hc => split_lower s.index t.index y hy hc,
    fun s t y hy => split_upper s.index t.index y hy, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s⟩ y
    fin_cases s
    · rfl
    · exact vertical.idempotent y
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, sites_dist]
    norm_num [toggle, pairSite, Prod.dist_eq, Real.dist_eq]
  · rw [loss_two]
    simp only [vertical, line_vec, vec_norm_sq]
    norm_num
  · rw [vec_norm_sq]
    linarith
  · simp only [vertical, line_vec, vec_sub, vec_norm_sq]
    norm_num
    linarith
  · rw [loss_two]
    simp only [vertical, line_vec, vec_norm_sq]
    norm_num
  · rw [vec_norm_sq]
    linarith

end Floor

section Length

/-- The vectors `(1, 0)`, `(2, 1)`, `(3, 4)`. -/
noncomputable def ladderVec : Fin 3 → Plane
  | 0 => vec 1 0
  | 1 => vec 2 1
  | 2 => vec 3 4

/-- The lines through `ladderVec`. -/
noncomputable def ladder (s : Sites axisSite) : Projection Plane := line (ladderVec s.index)

/-- The parameter sequence `0, 1, 2, 1, 0, 0, ...`. -/
def outBack : ℕ → Sites axisSite
  | 1 => ⟨1⟩
  | 2 => ⟨2⟩
  | 3 => ⟨1⟩
  | _ => ⟨0⟩

private theorem ladder_gap (s t : Fin 3) :
    ‖ladderVec s - line (ladderVec t) (ladderVec s)‖ ^ 2 ≤
      8 / 25 * dist (axisSite s) (axisSite t) * ‖ladderVec s‖ ^ 2 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [ladderVec, axisSite, line_vec, vec_sub, vec_norm_sq, Prod.dist_eq, Real.dist_eq]

/-- Length control. The lines `ladder` through `(1, 0)`, `(2, 1)`, `(3, 4)` at the sites
`(0, 0)`, `(1, 0)`, `(2, 0)` have `‖y - ladder t y‖ ^ 2 ≤ 8/25 * dist s t * ‖y‖ ^ 2` for every
field `y` fixed by `ladder s`. The closed word `outBack` through sites `1`, `2`, `1`, `0` has
variation `4` and moves the unit field `(1, 0)`, fixed by `ladder (outBack 0)`, by `9/25`. The
bound of `closed_word_le` is `32/25`. The same expression with the word length `4` in place of
`Nat.clog 2 4` is `2`. -/
theorem tree_beats_length :
    (∀ s t y, ladder s y = y → ‖y - ladder t y‖ ^ 2 ≤ 8 / 25 * dist s t * ‖y‖ ^ 2) ∧
      outBack 4 = outBack 0 ∧
      ∑ k ∈ Finset.range 4, dist (outBack k) (outBack (k + 1)) = 4 ∧
      ladder (outBack 0) (vec 1 0) = vec 1 0 ∧ ‖vec 1 0‖ = 1 ∧
      ‖wordMap (visits (fun k => ladder (outBack k)) 0 4) (vec 1 0) - vec 1 0‖ = 9 / 25 ∧
      min 2 ((8 / 25 : ℝ) * Nat.clog 2 4 * 4 / 2) * ‖vec 1 0‖ = 32 / 25 ∧
      min 2 ((8 / 25 : ℝ) * 4 * 4 / 2) * ‖vec 1 0‖ = 2 := by
  refine ⟨fun s t y hy => line_gap_le _ (ladder t) _ (ladder_gap s.index t.index) y hy, rfl, ?_,
    ?_, norm_one_zero, ?_, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, sites_dist]
    norm_num [outBack, axisSite, Prod.dist_eq, Real.dist_eq]
  · simp only [ladder, outBack, ladderVec, line_vec]
    norm_num
  · simp only [visits, wordMap_cons, wordMap_nil, ladder, outBack, ladderVec, line_vec, vec_sub,
      vec_norm]
    norm_num
  · rw [clog_four, norm_one_zero]
    norm_num
  · rw [norm_one_zero]
    norm_num

end Length

section Consecutive

/-- The vectors `(1, 0)`, `(4, 1)`, `(2, 1)`, `(1, 1)`, `(1, 2)`, `(1, 4)`, `(0, 1)`, `(-1, 4)`,
`(-1, 2)`, `(-1, 1)`, `(-2, 1)`, `(-4, 1)` at positions `0`, ..., `11`, and `(1, 0)` at every later
position. -/
noncomputable def fanVec : ℕ → Plane
  | 1 => vec 4 1
  | 2 => vec 2 1
  | 3 => vec 1 1
  | 4 => vec 1 2
  | 5 => vec 1 4
  | 6 => vec 0 1
  | 7 => vec (-1) 4
  | 8 => vec (-1) 2
  | 9 => vec (-1) 1
  | 10 => vec (-2) 1
  | 11 => vec (-4) 1
  | _ => vec 1 0

/-- The lines through `fanVec`. -/
noncomputable def fan (k : ℕ) : Projection Plane := line (fanVec k)

/-- The costs `1/17`, `4/85`, `1/10`, `1/10`, `4/85`, `1/17`, repeated twice, and `1/10` from
position `12` on. -/
noncomputable def fanCost : ℕ → ℝ
  | 0 | 5 | 6 | 11 => 1 / 17
  | 1 | 4 | 7 | 10 => 4 / 85
  | _ => 1 / 10

private theorem fan_forward (k : ℕ) (hk : k < 12) :
    ‖fanVec k - line (fanVec (k + 1)) (fanVec k)‖ ^ 2 = fanCost k * ‖fanVec k‖ ^ 2 := by
  interval_cases k <;> norm_num [fanVec, fanCost, line_vec, vec_sub, vec_norm_sq]

private theorem fan_backward (k : ℕ) (hk : k < 12) :
    ‖fanVec (k + 1) - line (fanVec k) (fanVec (k + 1))‖ ^ 2 =
      fanCost k * ‖fanVec (k + 1)‖ ^ 2 := by
  interval_cases k <;> norm_num [fanVec, fanCost, line_vec, vec_sub, vec_norm_sq]

private theorem clog_twelve : Nat.clog 2 12 = 4 := by
  have upper : Nat.clog 2 12 ≤ 4 := Nat.clog_le_of_le_pow (by norm_num)
  have lower : 3 < Nat.clog 2 12 := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  omega

/-- Consecutive-gap control. For `k < 12`, every field `y` fixed by `fan k` has
`‖y - fan (k + 1) y‖ ^ 2 = fanCost k * ‖y‖ ^ 2`, and every field `z` fixed by `fan (k + 1)` has
`‖z - fan k z‖ ^ 2 = fanCost k * ‖z‖ ^ 2`. The costs over `k < 12` sum to `14/17`, and
`fan 12 = fan 0`. The word `visits fan 0 12` moves the unit field `(1, 0)`, fixed by `fan 0`, by
`86212849/52200625`, and `min 2 (1 * Nat.clog 2 12 * (14/17) / 2)` is `28/17`. The field `(1, 0)`
has `‖(1, 0) - fan 6 (1, 0)‖ ^ 2 = 1`, while the costs over `k < 6` sum to `7/17`. -/
theorem fan_consecutive :
    (∀ k < 12, ∀ y, fan k y = y → ‖y - fan (k + 1) y‖ ^ 2 = fanCost k * ‖y‖ ^ 2) ∧
      (∀ k < 12, ∀ z, fan (k + 1) z = z → ‖z - fan k z‖ ^ 2 = fanCost k * ‖z‖ ^ 2) ∧
      ∑ k ∈ Finset.range 12, fanCost k = 14 / 17 ∧ fan 12 = fan 0 ∧
      fan 0 (vec 1 0) = vec 1 0 ∧ ‖vec 1 0‖ = 1 ∧
      ‖wordMap (visits fan 0 12) (vec 1 0) - vec 1 0‖ = 86212849 / 52200625 ∧
      min 2 ((1 : ℝ) * Nat.clog 2 12 * (14 / 17) / 2) * ‖vec 1 0‖ = 28 / 17 ∧
      ‖vec 1 0 - fan 6 (vec 1 0)‖ ^ 2 = 1 ∧ ∑ k ∈ Finset.range 6, fanCost k = 7 / 17 := by
  refine ⟨fun k hk y hy => line_gap_eq _ (fan (k + 1)) _ (fan_forward k hk) y hy,
    fun k hk z hz => line_gap_eq _ (fan k) _ (fan_backward k hk) z hz, ?_, rfl, ?_,
    norm_one_zero, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [fanCost]
  · simp only [fan, fanVec, line_vec]
    norm_num
  · norm_num [visits, wordMap_cons, wordMap_nil, fan, fanVec, line_vec, vec_sub, vec_norm]
  · rw [clog_twelve, norm_one_zero]
    norm_num
  · simp only [fan, fanVec, line_vec, vec_sub, vec_norm_sq]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [fanCost]

/-- The bound of `closed_visits_le` with constant `1` fails if its gap bounds are assumed only
between consecutive positions. It is false that for every sequence `q` of projections on the
plane, every `l` with `0 ≤ l k` for all `k`, and every `m` with `q m = q 0`, if for `k < m` every
field `y` fixed by `q k` has `‖y - q (k + 1) y‖ ^ 2 ≤ l k * ‖y‖ ^ 2` and every field `z` fixed by
`q (k + 1)` has `‖z - q k z‖ ^ 2 ≤ l k * ‖z‖ ^ 2`, then every field `y` fixed by `q 0` has
`‖wordMap (visits q 0 m) y - y‖ ≤ min 2 (1 * Nat.clog 2 m * (∑ k ∈ Finset.range m, l k) / 2) * ‖y‖`.
-/
theorem consecutive_gaps_fail :
    ¬ ∀ (q : ℕ → Projection Plane) (l : ℕ → ℝ) (m : ℕ), (∀ k, 0 ≤ l k) →
      (∀ k < m, ∀ y, q k y = y → ‖y - q (k + 1) y‖ ^ 2 ≤ l k * ‖y‖ ^ 2) →
      (∀ k < m, ∀ z, q (k + 1) z = z → ‖z - q k z‖ ^ 2 ≤ l k * ‖z‖ ^ 2) →
      q m = q 0 → ∀ y, q 0 y = y →
        ‖wordMap (visits q 0 m) y - y‖ ≤
          min 2 ((1 : ℝ) * Nat.clog 2 m * (∑ k ∈ Finset.range m, l k) / 2) * ‖y‖ := by
  intro bound
  obtain ⟨forward, backward, total, closed, start, -, moved, value, -, -⟩ := fan_consecutive
  have cost : ∀ k, 0 ≤ fanCost k := by
    intro k
    unfold fanCost
    split <;> norm_num
  have h := bound fan fanCost 12 cost (fun k hk y hy => (forward k hk y hy).le)
    (fun k hk z hz => (backward k hk z hz).le) closed (vec 1 0) start
  rw [moved, total, value] at h
  norm_num at h

end Consecutive

section Depth

/-- The corners `(0, 0)`, `(1/2, 1/2)`, `(1, 0)`, `(1/2, -1/2)`. -/
noncomputable def corner : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1 / 2, 1 / 2)
  | 2 => (1, 0)
  | 3 => (1 / 2, -1 / 2)

/-- The vectors `(1, 0)`, `(1, 1)`, `(0, 1)`, `(-1, 1)`. -/
noncomputable def compassVec : Fin 4 → Plane
  | 0 => vec 1 0
  | 1 => vec 1 1
  | 2 => vec 0 1
  | 3 => vec (-1) 1

/-- The lines through `compassVec`. -/
noncomputable def compass (s : Sites corner) : Projection Plane := line (compassVec s.index)

/-- The parameter sequence `0, 1, 2, 3, 0, 0, ...`. -/
def around : ℕ → Sites corner
  | 1 => ⟨1⟩
  | 2 => ⟨2⟩
  | 3 => ⟨3⟩
  | _ => ⟨0⟩

private theorem compass_gap (s t : Fin 4) :
    ‖compassVec s - line (compassVec t) (compassVec s)‖ ^ 2 =
      1 * dist (corner s) (corner t) * ‖compassVec s‖ ^ 2 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [compassVec, corner, line_vec, vec_sub, vec_norm_sq, Prod.dist_eq, Real.dist_eq]

private theorem compass_word :
    ‖wordMap (visits (fun k => compass (around k)) 0 4) (vec 1 0) - vec 1 0‖ = 5 / 4 := by
  simp only [visits, wordMap_cons, wordMap_nil, compass, around, compassVec, line_vec, vec_sub,
    vec_norm]
  norm_num

private theorem compass_variation :
    ∑ k ∈ Finset.range 4, dist (around k) (around (k + 1)) = 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sites_dist]
  norm_num [around, corner, Prod.dist_eq, Real.dist_eq]

/-- Depth control. The lines `compass` through `(1, 0)`, `(1, 1)`, `(0, 1)`, `(-1, 1)` at the
corners `(0, 0)`, `(1/2, 1/2)`, `(1, 0)`, `(1/2, -1/2)` have
`‖y - compass t y‖ ^ 2 = 1 * dist s t * ‖y‖ ^ 2` for every field `y` fixed by `compass s`. The
closed word `around` through corners `1`, `2`, `3`, `0` has variation `2` and moves the unit field
`(1, 0)`, fixed by `compass (around 0)`, by `5/4`. The bound of `closed_word_le` is `2`. For
every `κ < 5/4`, the same expression with `κ` in place of `Nat.clog 2 4` is less than `5/4`. -/
theorem depth_needed :
    (∀ s t y, compass s y = y → ‖y - compass t y‖ ^ 2 = 1 * dist s t * ‖y‖ ^ 2) ∧
      around 4 = around 0 ∧
      ∑ k ∈ Finset.range 4, dist (around k) (around (k + 1)) = 2 ∧
      compass (around 0) (vec 1 0) = vec 1 0 ∧ ‖vec 1 0‖ = 1 ∧
      ‖wordMap (visits (fun k => compass (around k)) 0 4) (vec 1 0) - vec 1 0‖ = 5 / 4 ∧
      min 2 ((1 : ℝ) * Nat.clog 2 4 * 2 / 2) * ‖vec 1 0‖ = 2 ∧
      ∀ κ : ℝ, κ < 5 / 4 → min 2 (1 * κ * 2 / 2) * ‖vec 1 0‖ < 5 / 4 := by
  refine ⟨fun s t y hy => line_gap_eq _ (compass t) _ (compass_gap s.index t.index) y hy, rfl,
    compass_variation, ?_, norm_one_zero, compass_word, ?_, ?_⟩
  · simp only [compass, around, compassVec, line_vec]
    norm_num
  · rw [clog_four, norm_one_zero]
    norm_num
  · intro κ small
    rw [norm_one_zero, mul_one]
    exact (min_le_right _ _).trans_lt (by linarith)

/-- For every `κ < 5/4` the bound of `closed_word_le` with `κ` in place of `Nat.clog 2 m` fails.
It is false that for every family `P` of projections on the plane over a pseudometric space,
every `0 ≤ c` with `‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2` for all fields `y` fixed by `P s`,
every parameter sequence `t` with `t m = t 0`, and every field `y` fixed by `P (t 0)`, the word
visiting `P (t 1)`, ..., `P (t m)` moves `y` by at most `min 2 (c * κ * 𝒱 / 2) * ‖y‖`, where `𝒱`
is the sum of `dist (t k) (t (k + 1))` over `k < m`. -/
theorem constant_depth_fails (κ : ℝ) (small : κ < 5 / 4) :
    ¬ ∀ (ι : Type) [PseudoMetricSpace ι] (P : ι → Projection Plane) (c : ℝ), 0 ≤ c →
      (∀ s t y, P s y = y → ‖y - P t y‖ ^ 2 ≤ c * dist s t * ‖y‖ ^ 2) →
      ∀ (t : ℕ → ι) (m : ℕ), t m = t 0 → ∀ y, P (t 0) y = y →
        ‖wordMap (visits (fun k => P (t k)) 0 m) y - y‖ ≤
          min 2 (c * κ * (∑ k ∈ Finset.range m, dist (t k) (t (k + 1))) / 2) * ‖y‖ := by
  intro bound
  obtain ⟨gap, closed, variation, start, -, moved, -, below⟩ := depth_needed
  have h := bound (Sites corner) compass 1 zero_le_one (fun s t y hy => (gap s t y hy).le)
    around 4 closed (vec 1 0) start
  rw [moved, variation] at h
  exact absurd h (not_le.mpr (below κ small))

end Depth

end Max.RemeshingProjectionTreeControls

/-- info: 'Max.RemeshingProjectionTreeControls.three_point_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.three_point_attained

/-- info: 'Max.RemeshingProjectionTreeControls.floor_needs_common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.floor_needs_common

/-- info: 'Max.RemeshingProjectionTreeControls.tree_beats_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.tree_beats_length

/-- info: 'Max.RemeshingProjectionTreeControls.depth_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.depth_needed

/-- info: 'Max.RemeshingProjectionTreeControls.constant_depth_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.constant_depth_fails

/-- info: 'Max.RemeshingProjectionTreeControls.fan_consecutive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.fan_consecutive

/-- info: 'Max.RemeshingProjectionTreeControls.consecutive_gaps_fail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionTreeControls.consecutive_gaps_fail
