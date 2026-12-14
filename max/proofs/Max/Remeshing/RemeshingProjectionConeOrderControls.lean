import Max.Remeshing.RemeshingProjectionConeOrder
import Max.Remeshing.RemeshingProjectionOrderControls

/-! # Controls for order certificates in acute cones

Each of the first six controls drops one hypothesis of `cone_read_sq_le`, proves that every other
hypothesis holds, and exhibits an input at which the squared read exceeds `⟪p, p - T p⟫_ℝ` times
the drop `‖x‖ ^ 2 - ‖T x‖ ^ 2`. Acuteness is dropped for a wedge in the plane, the positivity of
the adjoint and of the map itself for a simplicial cone in three-dimensional Euclidean space, and
the forward defect, the backward defect and the contraction for the cone of vectors with
nonnegative coordinates in the plane. In the controls without acuteness and without the backward
defect the squared read also exceeds `‖p‖ ^ 2` times the drop. In the controls without either
positivity and without the forward defect the drop is zero and the read is one, so no coefficient
works.

For the words `word a b` of `RemeshingProjectionOrderControls` with `0 ≤ a`, `0 ≤ b`, and
`a ^ 2 + b ^ 2 = 1`, the hypotheses of `closed_read_le_of_order_sharp` hold with the weights
`weight a b` and `q = slope a b`, `⟪q, q - W q⟫_ℝ = a ^ 2`, and the bound of that theorem is an
equality at the input `axis 0`. For `0 < b` the coefficient `a ^ 2` is below `‖q‖ ^ 2 = 1`, and the
absolute signed read at `axis 0` is below the bound of `closed_read_le_of_order`. For the
`1 × 1` matrix `1 / 2` and the weight `1`, the hypotheses of `read_sq_le_of_orthant` hold, the
coefficient `p ⬝ᵥ (p - T *ᵥ p)` is `1 / 2`, and every squared read is `1 / 3` times the drop.
-/

namespace Max.RemeshingProjectionConeOrderControls

open RemeshingProjectionCycle RemeshingProjectionOrder RemeshingProjectionConeOrder
open RemeshingProjectionOrderControls Matrix
open scoped InnerProductSpace

set_option autoImplicit false

section Plane

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)` of the plane. -/
noncomputable def vec (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

theorem vec_eta (y : Plane) : y = vec (y 0) (y 1) := by
  ext i
  fin_cases i <;> rfl

theorem vec_inner (a b c d : ℝ) : ⟪vec a b, vec c d⟫_ℝ = a * c + b * d := by
  rw [vec, vec, inner_toLp]
  simp [dotProduct, Fin.sum_univ_two]

theorem vec_norm_sq (a b : ℝ) : ‖vec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [vec, norm_toLp_sq]
  simp [Fin.sum_univ_two]

theorem vec_sub (a b c d : ℝ) : vec a b - vec c d = vec (a - c) (b - d) := by
  rw [vec, vec, vec, ← WithLp.toLp_sub]
  congr 1
  ext i
  fin_cases i <;> simp

theorem vec_add (a b c d : ℝ) : vec a b + vec c d = vec (a + c) (b + d) := by
  rw [vec, vec, vec, ← WithLp.toLp_add]
  congr 1
  ext i
  fin_cases i <;> simp

theorem vec_smul (r a b : ℝ) : r • vec a b = vec (r * a) (r * b) := by
  rw [vec, vec, ← WithLp.toLp_smul]
  congr 1
  ext i
  fin_cases i <;> simp

theorem matrixMap_vec (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    matrixMap M (vec a b) = vec (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b) := by
  rw [matrixMap_apply, vec, WithLp.ofLp_toLp]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem vec_mem_orthant (a b : ℝ) : vec a b ∈ (orthant : Set Plane) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨ha, hb⟩ i
    fin_cases i
    · exact ha
    · exact hb

private theorem norm_le_of_sq {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  nlinarith

/-- In the plane let `K` be the wedge `|y 1| ≤ 3 * y 0`, let `T = diag(1/2, -1/2)`, which is its
own adjoint, `p = (1, 1)`, and `x = (1, 3)`. Then `K` is closed under addition and under
multiplication by positive reals, `T` maps `K` into `K`, `p ∈ K`, `p - T p ∈ K`, and
`‖T y‖ ≤ ‖y‖` for every `y`, so every hypothesis of `cone_read_sq_le` with `T' = T` holds except
acuteness, which fails for `(1, 3)` and `(1, -3)`, both in `K`. Here `⟪p, p - T p⟫_ℝ = ‖p‖ ^ 2`,
the squared read is `25`, the drop is `15 / 2`, and `25` exceeds `⟪p, p - T p⟫_ℝ` times the drop
and `‖p‖ ^ 2` times the drop. -/
theorem acute_needed :
    let K : Set Plane := {y | |y 1| ≤ 3 * y 0}
    let T := matrixMap (!![1 / 2, 0; 0, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)
    let p := vec 1 1
    let x := vec 1 3
    (∀ u ∈ K, ∀ v ∈ K, u + v ∈ K) ∧ (∀ c : ℝ, 0 < c → ∀ u ∈ K, c • u ∈ K) ∧
      (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T z⟫_ℝ) ∧ (∀ u ∈ K, T u ∈ K) ∧ p ∈ K ∧ p - T p ∈ K ∧
      (∀ y, ‖T y‖ ≤ ‖y‖) ∧ vec 1 3 ∈ K ∧ vec 1 (-3) ∈ K ∧ ⟪vec 1 3, vec 1 (-3)⟫_ℝ < 0 ∧
      ⟪p, p - T p⟫_ℝ = ‖p‖ ^ 2 ∧ ⟪p, x - T x⟫_ℝ ^ 2 = 25 ∧ ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 15 / 2 ∧
      ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 ∧
      ‖p‖ ^ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro K T p x
  have hT (a b : ℝ) : T (vec a b) = vec (a / 2) (-(b / 2)) := by
    simp only [T]
    rw [matrixMap_vec]
    congr 1 <;> simp <;> ring
  have mem (a b : ℝ) : vec a b ∈ K ↔ |b| ≤ 3 * a := Iff.rfl
  have px : p - T p = vec (1 / 2) (3 / 2) := by
    simp only [p]
    rw [hT, vec_sub]
    norm_num
  have xx : x - T x = vec (1 / 2) (9 / 2) := by
    simp only [x]
    rw [hT, vec_sub]
    norm_num
  refine ⟨fun u hu v hv => ?_, fun c hc u hu => ?_, fun y z => ?_, fun u hu => ?_, ?_, ?_,
    fun y => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vec_eta u, vec_eta v, vec_add, mem]
    have hu' : |u 1| ≤ 3 * u 0 := hu
    have hv' : |v 1| ≤ 3 * v 0 := hv
    exact (abs_add_le _ _).trans (by linarith)
  · rw [vec_eta u, vec_smul, mem, abs_mul, abs_of_pos hc]
    have hu' : |u 1| ≤ 3 * u 0 := hu
    nlinarith
  · rw [matrixMap_adjoint]
    congr 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [vec_eta u, hT, mem, abs_neg, abs_div, abs_two]
    have hu' : |u 1| ≤ 3 * u 0 := hu
    linarith
  · rw [mem]
    norm_num
  · rw [px, mem]
    norm_num [abs_of_pos]
  · rw [vec_eta y, hT]
    refine norm_le_of_sq (norm_nonneg _) ?_
    rw [vec_norm_sq, vec_norm_sq]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rw [mem]
    norm_num
  · rw [mem]
    norm_num
  · rw [vec_inner]
    norm_num
  · rw [px, vec_inner, vec_norm_sq]
    norm_num
  · rw [xx, vec_inner]
    norm_num
  · rw [hT, vec_norm_sq, vec_norm_sq]
    norm_num
  · rw [px, xx, vec_inner, vec_inner, hT, vec_norm_sq, vec_norm_sq]
    norm_num
  · rw [xx, vec_inner, hT, vec_norm_sq, vec_norm_sq, vec_norm_sq]
    norm_num

/-- In the plane with `K = orthant`, let `T` send `(a, b)` to `(0, a)`, let `T'` be the map of
`Tᵀ`, `p = (2, 1)`, and `x = (1, 0)`. Every hypothesis of `cone_read_sq_le` holds except the
forward defect: `p - T p = (2, -1)` is not in `K`. The drop at `x` is zero and the read is one,
so for every real `C` the squared read exceeds `C` times the drop. -/
theorem forward_needed :
    let T := matrixMap (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    let T' := matrixMap (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    let p := vec 2 1
    let x := vec 1 0
    (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, u + v ∈ orthant) ∧
      (∀ c : ℝ, 0 < c → ∀ u ∈ (orthant : Set Plane), c • u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, 0 ≤ ⟪u, v⟫_ℝ) ∧
      (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T' z⟫_ℝ) ∧ (∀ u ∈ (orthant : Set Plane), T u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), T' u ∈ orthant) ∧ p ∈ (orthant : Set Plane) ∧
      p - T' p ∈ (orthant : Set Plane) ∧ (∀ y, ‖T y‖ ≤ ‖y‖) ∧ p - T p ∉ (orthant : Set Plane) ∧
      ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 ∧ ⟪p, x - T x⟫_ℝ = 1 ∧
      ∀ C : ℝ, C * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro T T' p x
  have hT (a b : ℝ) : T (vec a b) = vec 0 a := by
    simp only [T]
    rw [matrixMap_vec]
    congr 1 <;> simp
  have hT' (a b : ℝ) : T' (vec a b) = vec b 0 := by
    simp only [T']
    rw [matrixMap_vec]
    congr 1 <;> simp
  have drop : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 := by
    rw [hT, vec_norm_sq, vec_norm_sq]
    norm_num
  have read : ⟪p, x - T x⟫_ℝ = 1 := by
    rw [hT, vec_sub, vec_inner]
    norm_num
  refine ⟨orthant_add, orthant_smul, orthant_acute, fun y z => matrixMap_adjoint _ y z,
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> simp),
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> simp), ?_, ?_, fun y => ?_,
    ?_, drop, read, fun C => ?_⟩
  · rw [vec_mem_orthant]
    norm_num
  · rw [hT', vec_sub, vec_mem_orthant]
    norm_num
  · rw [vec_eta y, hT]
    refine norm_le_of_sq (norm_nonneg _) ?_
    rw [vec_norm_sq, vec_norm_sq]
    nlinarith [sq_nonneg (y 1)]
  · rw [hT, vec_sub, vec_mem_orthant]
    norm_num
  · rw [drop, read]
    norm_num

/-- In the plane with `K = orthant`, let `T` be the map of `!![0, 1/2; 0, 1/2]`, `T'` the map of
its transpose, `p = (3, 1)`, and `x = (3, -2)`. Every hypothesis of `cone_read_sq_le` holds
except the backward defect: `p - T' p = (3, -1)` is not in `K`. Here `⟪p, p - T p⟫_ℝ = 8`,
`‖p‖ ^ 2 = 10`, the read is `11`, the drop is `11`, and `121` exceeds `⟪p, p - T p⟫_ℝ` times the
drop and `‖p‖ ^ 2` times the drop. -/
theorem backward_needed :
    let T := matrixMap (!![0, 1 / 2; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)
    let T' := matrixMap (!![0, 1 / 2; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    let p := vec 3 1
    let x := vec 3 (-2)
    (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, u + v ∈ orthant) ∧
      (∀ c : ℝ, 0 < c → ∀ u ∈ (orthant : Set Plane), c • u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, 0 ≤ ⟪u, v⟫_ℝ) ∧
      (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T' z⟫_ℝ) ∧ (∀ u ∈ (orthant : Set Plane), T u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), T' u ∈ orthant) ∧ p ∈ (orthant : Set Plane) ∧
      p - T p ∈ (orthant : Set Plane) ∧ (∀ y, ‖T y‖ ≤ ‖y‖) ∧ p - T' p ∉ (orthant : Set Plane) ∧
      ⟪p, p - T p⟫_ℝ = 8 ∧ ‖p‖ ^ 2 = 10 ∧ ⟪p, x - T x⟫_ℝ = 11 ∧ ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 11 ∧
      ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 ∧
      ‖p‖ ^ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro T T' p x
  have hT (a b : ℝ) : T (vec a b) = vec (b / 2) (b / 2) := by
    simp only [T]
    rw [matrixMap_vec]
    congr 1 <;> simp <;> ring
  have hT' (a b : ℝ) : T' (vec a b) = vec 0 ((a + b) / 2) := by
    simp only [T']
    rw [matrixMap_vec]
    congr 1 <;> simp
    ring
  have coefficient : ⟪p, p - T p⟫_ℝ = 8 := by
    rw [hT, vec_sub, vec_inner]
    norm_num
  have norm : ‖p‖ ^ 2 = 10 := by
    rw [vec_norm_sq]
    norm_num
  have read : ⟪p, x - T x⟫_ℝ = 11 := by
    rw [hT, vec_sub, vec_inner]
    norm_num
  have drop : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 11 := by
    rw [hT, vec_norm_sq, vec_norm_sq]
    norm_num
  refine ⟨orthant_add, orthant_smul, orthant_acute, fun y z => matrixMap_adjoint _ y z,
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> norm_num),
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> norm_num), ?_, ?_,
    fun y => ?_, ?_, coefficient, norm, read, drop, ?_, ?_⟩
  · rw [vec_mem_orthant]
    norm_num
  · rw [hT, vec_sub, vec_mem_orthant]
    norm_num
  · rw [vec_eta y, hT]
    refine norm_le_of_sq (norm_nonneg _) ?_
    rw [vec_norm_sq, vec_norm_sq]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rw [hT', vec_sub, vec_mem_orthant]
    norm_num
  · rw [coefficient, read, drop]
    norm_num
  · rw [norm, read, drop]
    norm_num

/-- In the plane with `K = orthant`, let `T = diag(0, 2)`, which is its own transpose,
`p = (1, 0)`, and `x = (1, 1)`. Every hypothesis of `cone_read_sq_le` with `T'` the map of `Tᵀ`
holds except the contraction, which fails at `(0, 1)`. Here `⟪p, p - T p⟫_ℝ = 1`, the read is `1`,
and the drop is `-2`. -/
theorem contraction_needed :
    let T := matrixMap (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)
    let T' := matrixMap (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    let p := vec 1 0
    let x := vec 1 1
    (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, u + v ∈ orthant) ∧
      (∀ c : ℝ, 0 < c → ∀ u ∈ (orthant : Set Plane), c • u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), ∀ v ∈ orthant, 0 ≤ ⟪u, v⟫_ℝ) ∧
      (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T' z⟫_ℝ) ∧ (∀ u ∈ (orthant : Set Plane), T u ∈ orthant) ∧
      (∀ u ∈ (orthant : Set Plane), T' u ∈ orthant) ∧ p ∈ (orthant : Set Plane) ∧
      p - T p ∈ (orthant : Set Plane) ∧ p - T' p ∈ (orthant : Set Plane) ∧
      ‖vec 0 1‖ ^ 2 < ‖T (vec 0 1)‖ ^ 2 ∧ ⟪p, p - T p⟫_ℝ = 1 ∧ ⟪p, x - T x⟫_ℝ = 1 ∧
      ‖x‖ ^ 2 - ‖T x‖ ^ 2 = -2 ∧ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro T T' p x
  have hT (a b : ℝ) : T (vec a b) = vec 0 (2 * b) := by
    simp only [T]
    rw [matrixMap_vec]
    congr 1 <;> simp
  have hT' (a b : ℝ) : T' (vec a b) = vec 0 (2 * b) := by
    simp only [T']
    rw [matrixMap_vec]
    congr 1 <;> simp
  have coefficient : ⟪p, p - T p⟫_ℝ = 1 := by
    rw [hT, vec_sub, vec_inner]
    norm_num
  have read : ⟪p, x - T x⟫_ℝ = 1 := by
    rw [hT, vec_sub, vec_inner]
    norm_num
  have drop : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = -2 := by
    rw [hT, vec_norm_sq, vec_norm_sq]
    norm_num
  refine ⟨orthant_add, orthant_smul, orthant_acute, fun y z => matrixMap_adjoint _ y z,
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> norm_num),
    orthant_positive (fun i j => by fin_cases i <;> fin_cases j <;> norm_num), ?_, ?_, ?_, ?_,
    coefficient, read, drop, ?_⟩
  · rw [vec_mem_orthant]
    norm_num
  · rw [hT, vec_sub, vec_mem_orthant]
    norm_num
  · rw [hT', vec_sub, vec_mem_orthant]
    norm_num
  · rw [hT, vec_norm_sq, vec_norm_sq]
    norm_num
  · rw [coefficient, read, drop]
    norm_num

end Plane

section Space

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point `(a, b, c)` of `Space`. -/
noncomputable def vec3 (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

theorem vec3_eta (y : Space) : y = vec3 (y 0) (y 1) (y 2) := by
  ext i
  fin_cases i <;> rfl

theorem vec3_inner (a b c d e f : ℝ) : ⟪vec3 a b c, vec3 d e f⟫_ℝ = a * d + b * e + c * f := by
  rw [vec3, vec3, inner_toLp]
  simp [dotProduct, Fin.sum_univ_three]

theorem vec3_norm_sq (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [vec3, norm_toLp_sq]
  simp [Fin.sum_univ_three]

theorem vec3_sub (a b c d e f : ℝ) : vec3 a b c - vec3 d e f = vec3 (a - d) (b - e) (c - f) := by
  rw [vec3, vec3, vec3, ← WithLp.toLp_sub]
  congr 1
  ext i
  fin_cases i <;> simp

theorem vec3_add (a b c d e f : ℝ) : vec3 a b c + vec3 d e f = vec3 (a + d) (b + e) (c + f) := by
  rw [vec3, vec3, vec3, ← WithLp.toLp_add]
  congr 1
  ext i
  fin_cases i <;> simp

theorem vec3_smul (r a b c : ℝ) : r • vec3 a b c = vec3 (r * a) (r * b) (r * c) := by
  rw [vec3, vec3, ← WithLp.toLp_smul]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The cone of `(a, b, c)` with `0 ≤ c`, `c ≤ a`, and `c ≤ b`, spanned by `(1, 0, 0)`,
`(0, 1, 0)`, and `(1, 1, 1)`. -/
def skew : Set Space := {y | 0 ≤ y 2 ∧ y 2 ≤ y 0 ∧ y 2 ≤ y 1}

theorem vec3_mem_skew (a b c : ℝ) : vec3 a b c ∈ skew ↔ 0 ≤ c ∧ c ≤ a ∧ c ≤ b := Iff.rfl

theorem skew_add : ∀ u ∈ skew, ∀ v ∈ skew, u + v ∈ skew := fun u hu v hv => by
  rw [vec3_eta u, vec3_eta v, vec3_add, vec3_mem_skew]
  obtain ⟨u2, u0, u1⟩ := hu
  obtain ⟨v2, v0, v1⟩ := hv
  exact ⟨by linarith, by linarith, by linarith⟩

theorem skew_smul : ∀ c : ℝ, 0 < c → ∀ u ∈ skew, c • u ∈ skew := fun c hc u hu => by
  rw [vec3_eta u, vec3_smul, vec3_mem_skew]
  obtain ⟨u2, u0, u1⟩ := hu
  exact ⟨by positivity, mul_le_mul_of_nonneg_left u0 hc.le,
    mul_le_mul_of_nonneg_left u1 hc.le⟩

theorem skew_acute : ∀ u ∈ skew, ∀ v ∈ skew, 0 ≤ ⟪u, v⟫_ℝ := fun u hu v hv => by
  rw [vec3_eta u, vec3_eta v, vec3_inner]
  obtain ⟨u2, u0, u1⟩ := hu
  obtain ⟨v2, v0, v1⟩ := hv
  have a0 : 0 ≤ u 0 * v 0 := mul_nonneg (u2.trans u0) (v2.trans v0)
  have a1 : 0 ≤ u 1 * v 1 := mul_nonneg (u2.trans u1) (v2.trans v1)
  have a2 : 0 ≤ u 2 * v 2 := mul_nonneg u2 v2
  linarith

/-- The matrix `!![1/2, 1/2, -1/2; 0, 0, 1/2; 0, 0, 1/2]`. -/
noncomputable def skewStep : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, -1 / 2; 0, 0, 1 / 2; 0, 0, 1 / 2]

theorem skewStep_apply (a b c : ℝ) :
    matrixMap skewStep (vec3 a b c) = vec3 ((a + b - c) / 2) (c / 2) (c / 2) := by
  rw [matrixMap_apply, vec3, WithLp.ofLp_toLp]
  congr 1
  ext i
  fin_cases i <;> simp [skewStep, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem skewStep_transpose_apply (a b c : ℝ) :
    matrixMap skewStepᵀ (vec3 a b c) = vec3 (a / 2) (a / 2) ((b + c - a) / 2) := by
  rw [matrixMap_apply, vec3, WithLp.ofLp_toLp]
  congr 1
  ext i
  fin_cases i <;> simp [skewStep, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem skewStep_drop (y : Space) :
    ‖y‖ ^ 2 - ‖matrixMap skewStep y‖ ^ 2 =
        1 / 4 * (y 0 + y 1 + y 2) ^ 2 + 1 / 2 * (y 0 - y 1) ^ 2 ∧
      ‖y‖ ^ 2 - ‖matrixMap skewStepᵀ y‖ ^ 2 =
        1 / 4 * (y 0 + y 1 + y 2) ^ 2 + 1 / 2 * (y 1 - y 2) ^ 2 := by
  rw [vec3_eta y, skewStep_apply, skewStep_transpose_apply, vec3_norm_sq, vec3_norm_sq,
    vec3_norm_sq]
  constructor <;> simp [vec3] <;> ring

/-- In `Space` with `K = skew`, let `T` be the map of `skewStep`, `T'` the map of its transpose,
`p = (1, 1, 0)`, and `x = (1, 1, -2)`. Every hypothesis of `cone_read_sq_le` holds except the
positivity of `T'`: `(0, 1, 0)` is in `K` and its image `(0, 0, 1/2)` is not. The drop at `x` is
zero and the read is one, so for every real `C` the squared read exceeds `C` times the drop. -/
theorem positiveAdjoint_needed :
    let T := matrixMap skewStep
    let T' := matrixMap skewStepᵀ
    let p := vec3 1 1 0
    let x := vec3 1 1 (-2)
    (∀ u ∈ skew, ∀ v ∈ skew, u + v ∈ skew) ∧ (∀ c : ℝ, 0 < c → ∀ u ∈ skew, c • u ∈ skew) ∧
      (∀ u ∈ skew, ∀ v ∈ skew, 0 ≤ ⟪u, v⟫_ℝ) ∧ (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T' z⟫_ℝ) ∧
      (∀ u ∈ skew, T u ∈ skew) ∧ p ∈ skew ∧ p - T p ∈ skew ∧ p - T' p ∈ skew ∧
      (∀ y, ‖T y‖ ≤ ‖y‖) ∧ vec3 0 1 0 ∈ skew ∧ T' (vec3 0 1 0) ∉ skew ∧
      ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 ∧ ⟪p, x - T x⟫_ℝ = 1 ∧
      ∀ C : ℝ, C * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro T T' p x
  have drop : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 := by
    rw [(skewStep_drop x).1]
    simp [x, vec3]
    norm_num
  have read : ⟪p, x - T x⟫_ℝ = 1 := by
    simp only [T, x, p]
    rw [skewStep_apply, vec3_sub, vec3_inner]
    norm_num
  refine ⟨skew_add, skew_smul, skew_acute, fun y z => matrixMap_adjoint _ y z, fun u hu => ?_,
    ?_, ?_, ?_, fun y => ?_, ?_, ?_, drop, read, fun C => ?_⟩
  · simp only [T]
    rw [vec3_eta u, skewStep_apply, vec3_mem_skew]
    obtain ⟨u2, u0, u1⟩ := hu
    exact ⟨by linarith, by linarith, le_rfl⟩
  · rw [vec3_mem_skew]
    norm_num
  · simp only [T, p]
    rw [skewStep_apply, vec3_sub, vec3_mem_skew]
    norm_num
  · simp only [T', p]
    rw [skewStep_transpose_apply, vec3_sub, vec3_mem_skew]
    norm_num
  · refine norm_le_of_sq (norm_nonneg _) ?_
    have h := (skewStep_drop y).1
    nlinarith [sq_nonneg (y 0 + y 1 + y 2), sq_nonneg (y 0 - y 1)]
  · rw [vec3_mem_skew]
    norm_num
  · simp only [T']
    rw [skewStep_transpose_apply, vec3_mem_skew]
    norm_num
  · rw [drop, read]
    norm_num

/-- In `Space` with `K = skew`, let `T` be the map of the transpose of `skewStep`, `T'` the map
of `skewStep`, `p = (1, 1, 0)`, and `x = (-2, 1, 1)`. Every hypothesis of `cone_read_sq_le` holds
except the positivity of `T`: `(1, 0, 0)` is in `K` and its image `(1/2, 1/2, -1/2)` is not. The
drop at `x` is zero and the read is one, so for every real `C` the squared read exceeds `C` times
the drop. -/
theorem positive_needed :
    let T := matrixMap skewStepᵀ
    let T' := matrixMap skewStep
    let p := vec3 1 1 0
    let x := vec3 (-2) 1 1
    (∀ u ∈ skew, ∀ v ∈ skew, u + v ∈ skew) ∧ (∀ c : ℝ, 0 < c → ∀ u ∈ skew, c • u ∈ skew) ∧
      (∀ u ∈ skew, ∀ v ∈ skew, 0 ≤ ⟪u, v⟫_ℝ) ∧ (∀ y z, ⟪T y, z⟫_ℝ = ⟪y, T' z⟫_ℝ) ∧
      (∀ u ∈ skew, T' u ∈ skew) ∧ p ∈ skew ∧ p - T p ∈ skew ∧ p - T' p ∈ skew ∧
      (∀ y, ‖T y‖ ≤ ‖y‖) ∧ vec3 1 0 0 ∈ skew ∧ T (vec3 1 0 0) ∉ skew ∧
      ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 ∧ ⟪p, x - T x⟫_ℝ = 1 ∧
      ∀ C : ℝ, C * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪p, x - T x⟫_ℝ ^ 2 := by
  intro T T' p x
  have drop : ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 0 := by
    rw [(skewStep_drop x).2]
    simp [x, vec3]
    norm_num
  have read : ⟪p, x - T x⟫_ℝ = 1 := by
    simp only [T, x, p]
    rw [skewStep_transpose_apply, vec3_sub, vec3_inner]
    norm_num
  refine ⟨skew_add, skew_smul, skew_acute,
    fun y z => by rw [matrixMap_adjoint, transpose_transpose], fun u hu => ?_, ?_, ?_, ?_,
    fun y => ?_, ?_, ?_, drop, read, fun C => ?_⟩
  · simp only [T']
    rw [vec3_eta u, skewStep_apply, vec3_mem_skew]
    obtain ⟨u2, u0, u1⟩ := hu
    exact ⟨by linarith, by linarith, le_rfl⟩
  · rw [vec3_mem_skew]
    norm_num
  · simp only [T, p]
    rw [skewStep_transpose_apply, vec3_sub, vec3_mem_skew]
    norm_num
  · simp only [T', p]
    rw [skewStep_apply, vec3_sub, vec3_mem_skew]
    norm_num
  · refine norm_le_of_sq (norm_nonneg _) ?_
    have h := (skewStep_drop y).2
    nlinarith [sq_nonneg (y 0 + y 1 + y 2), sq_nonneg (y 1 - y 2)]
  · rw [vec3_mem_skew]
    norm_num
  · simp only [T]
    rw [skewStep_transpose_apply, vec3_mem_skew]
    norm_num
  · rw [drop, read]
    norm_num

end Space

section Sharp

/-- For `0 ≤ a`, `0 ≤ b`, and `a ^ 2 + b ^ 2 = 1`, with `w = word a b unit` and `q = slope a b`,
the hypotheses of `closed_read_le_of_order_sharp` for the frames `chain a b`, the steps
`steps a b`, the weights `weight a b`, the read `q`, and the input `axis 0` hold,
`⟪q, q - wordMap w q⟫_ℝ = a ^ 2`, and at `axis 0` the absolute signed read of `q` equals the root of
`⟪q, q - wordMap w q⟫_ℝ` times the root of twice the loss. -/
theorem sharp_attained {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a ^ 2 + b ^ 2 = 1) :
    let w := word a b unit
    let q := slope a b
    Orthonormal ℝ (chain a b 0) ∧ chain a b w.length = chain a b 0 ∧
      (∀ k (hk : k < w.length) j,
        w[k] (chain a b k j) = ∑ i, steps a b k i j • chain a b (k + 1) i) ∧
      (∀ k < w.length, ∀ i j, 0 ≤ steps a b k i j) ∧
      (∀ k < w.length, steps a b k *ᵥ weight a b k ≤ weight a b (k + 1)) ∧
      (∀ k < w.length, (steps a b k)ᵀ *ᵥ weight a b (k + 1) ≤ weight a b k) ∧
      weight a b w.length = weight a b 0 ∧ 0 ≤ weight a b 0 ∧
      q = ∑ j, weight a b 0 j • chain a b 0 j ∧ (∀ j, ⟪q, chain a b 0 j⟫_ℝ = weight a b 0 j) ∧
      axis 0 ∈ Submodule.span ℝ (Set.range (chain a b 0)) ∧ ⟪q, q - wordMap w q⟫_ℝ = a ^ 2 ∧
      |⟪q, wordMap w (axis 0) - axis 0⟫_ℝ| =
        Real.sqrt ⟪q, q - wordMap w q⟫_ℝ * Real.sqrt (2 * loss w (axis 0)) := by
  intro w q
  obtain ⟨-, orthonormal, closed, transport, -, -⟩ := word_frames unit
  obtain ⟨nonneg, forward, backward, periodic, read, -, -, energy, ratio⟩ :=
    ratio_family ha hb unit
  have field : q = ∑ j, weight a b 0 j • chain a b 0 j := by
    simp [q, slope, weight, chain, Fin.sum_univ_two]
  have coefficient : ⟪q, q - wordMap w q⟫_ℝ = a ^ 2 := by
    obtain ⟨signed, -⟩ := word_coordinates unit q a b
    obtain ⟨s0, s1, -, -, -, -, -⟩ := slope_values a b 0 0
    have e : ⟪q, q - wordMap w q⟫_ℝ = -⟪q, wordMap w q - q⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    change ⟪q, wordMap (word a b unit) q - q⟫_ℝ = _ at signed
    rw [e, signed, real_inner_comm, s0, real_inner_comm, s1]
    linear_combination (-b ^ 2) * unit
  refine ⟨orthonormal 0, closed, transport, nonneg, forward, backward, periodic,
    fun j => by fin_cases j <;> simp [weight, ha, hb], field, read,
    Submodule.subset_span ⟨0, rfl⟩, coefficient, ?_⟩
  rw [ratio, coefficient, Real.sqrt_sq ha, energy]
  obtain ⟨-, -, -, -, -, unitNorm, -, -, -⟩ := ratio_family ha hb unit
  rw [unitNorm]
  ring

/-- For `0 ≤ a`, `0 < b`, and `a ^ 2 + b ^ 2 = 1`, with `w = word a b unit` and `q = slope a b`,
`⟪q, q - wordMap w q⟫_ℝ < ‖q‖ ^ 2`, and at the input `axis 0` the absolute signed read of `q` is
strictly below `‖∑ j, weight a b 0 j • chain a b 0 j‖` times the root of twice the loss. -/
theorem coefficient_improves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (unit : a ^ 2 + b ^ 2 = 1) :
    let w := word a b unit
    let q := slope a b
    ⟪q, q - wordMap w q⟫_ℝ < ‖q‖ ^ 2 ∧
      |⟪q, wordMap w (axis 0) - axis 0⟫_ℝ| <
        ‖∑ j, weight a b 0 j • chain a b 0 j‖ * Real.sqrt (2 * loss w (axis 0)) := by
  intro w q
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, coefficient, -⟩ := sharp_attained ha hb.le unit
  obtain ⟨-, -, -, -, -, unitNorm, -, energy, ratio⟩ := ratio_family ha hb.le unit
  have a1 : a < 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · change ⟪q, q - wordMap w q⟫_ℝ < ‖slope a b‖ ^ 2
    rw [coefficient, norm_slope_sq, unit]
    nlinarith
  · rw [ratio, unitNorm, energy, Real.sqrt_one, mul_one, mul_one]
    exact a1

/-- For the `1 × 1` matrix `T = !![1/2]` and the weight `p = ![1]`, the hypotheses of
`read_sq_le_of_orthant` hold, `p ⬝ᵥ (p - T *ᵥ p) = 1 / 2`, and for every `x` the squared read
`(p ⬝ᵥ (x - T *ᵥ x)) ^ 2` is `1 / 3` times `∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2`. -/
theorem coefficient_not_attained :
    let T : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
    let p : Fin 1 → ℝ := ![1]
    (∀ i j, 0 ≤ T i j) ∧ 0 ≤ p ∧ T *ᵥ p ≤ p ∧ Tᵀ *ᵥ p ≤ p ∧
      (∀ y, ∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2) ∧ p ⬝ᵥ (p - T *ᵥ p) = 1 / 2 ∧
      ∀ x, (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 = 1 / 3 * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  intro T p
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun y => ?_, ?_, fun x => ?_⟩
  · fin_cases i
    fin_cases j
    norm_num [T]
  · fin_cases i
    norm_num [p]
  · fin_cases i
    norm_num [T, p, mulVec, dotProduct]
  · fin_cases i
    norm_num [T, p, mulVec, dotProduct]
  · simp [T, mulVec, dotProduct]
    nlinarith [sq_nonneg (y 0)]
  · norm_num [T, p, mulVec, dotProduct]
  · simp [T, p, mulVec, dotProduct]
    ring

end Sharp

end Max.RemeshingProjectionConeOrderControls

/-- info: 'Max.RemeshingProjectionConeOrderControls.acute_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.acute_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.forward_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.forward_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.backward_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.backward_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.contraction_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.contraction_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.positiveAdjoint_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.positiveAdjoint_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.positive_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.positive_needed

/-- info: 'Max.RemeshingProjectionConeOrderControls.sharp_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.sharp_attained

/-- info: 'Max.RemeshingProjectionConeOrderControls.coefficient_improves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.coefficient_improves

/-- info: 'Max.RemeshingProjectionConeOrderControls.coefficient_not_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrderControls.coefficient_not_attained
