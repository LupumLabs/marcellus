import Max.Remeshing.RemeshingProjectionConeOrderControls
import Max.Remeshing.RemeshingProjectionPowers
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Return verdicts do not pass to repetitions

`hyperplane n` is the projector onto the orthogonal complement of a vector `n` with
`⟪n, n⟫_ℝ ≠ 0`. In three-dimensional Euclidean space `planeWord` projects onto the complements of
`(1, 0, 1)`, `(1, 2, 2)`, and `(0, 0, 1)`, in this order. On the plane of the vectors
`(a, b, 0)` it acts by `M / 9` with `M = !![5, -2; 1, 5]`. For every input `x` in that plane,
`‖W x‖ ^ 2 ≤ ⟪x, W x⟫_ℝ`, where `W` is the word map, so the return is firmly nonexpansive there,
and by `read_le_of_firm` every read `g` has `|⟪g, W x - x⟫_ℝ| ≤ ‖g‖ * √(2 L(x))`, where `L` is the
loss. The word `repeatBlock planeWord 5` of fifteen projections is not firmly nonexpansive at
`(1, 1, 0)`, and the word `repeatBlock planeWord 6` of eighteen projections violates that bound
for the read `(1, 0, 0)` at the input `(1, 0, 0)`. So a verdict on one return does not pass to
its repetitions. Per-step certificates with one comparison field do compose, by
`cone_order_of_steps` and `order_of_steps`.

The `2 × 2` matrix `M / 81` satisfies `‖T c‖ ^ 2 ≤ ⟪c, T c⟫_ℝ` for every `c` in the plane, its
fifth power violates this at `(1, 1)`, and for its sixth power the squared read of `e = (1, 0)` at
the input `e` exceeds `‖e‖ ^ 2` times the drop.

If a real `2 × 2` matrix `T` has `T.trace ^ 2 < 4 * T.det` and `e ≠ 0`, then by `spectral_read`
some power `T ^ n` with `0 < n` has `e ⬝ᵥ (T ^ n *ᵥ e) < 0`, and the squared read of `e` at the
input `e` exceeds `e ⬝ᵥ e` times the drop. For `planeWord`, `planeWord_every_read` gives, for
every nonzero `e = (a, b, 0)`, a positive `n` such that `repeatBlock planeWord n` violates the bound
`|⟪e, W x - x⟫_ℝ| ≤ ‖e‖ * √(2 L(x))` at `x = e`.
-/

namespace Max.RemeshingProjectionReturnControls

open RemeshingProjectionCycle RemeshingProjectionPowers RemeshingProjectionConeOrder
open RemeshingProjectionConeOrderControls
open scoped InnerProductSpace

set_option autoImplicit false

section Hyperplane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projector onto the orthogonal complement of `n`, for `⟪n, n⟫_ℝ ≠ 0`. -/
noncomputable def hyperplane (n : H) (hn : ⟪n, n⟫_ℝ ≠ 0) : Projection H where
  toLinearMap :=
    { toFun := fun x => x - (⟪n, x⟫_ℝ / ⟪n, n⟫_ℝ) • n
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun a x => by
        simp only [real_inner_smul_right, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  symmetric := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm n x]
    ring
  idempotent := fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right]
    rw [div_mul_cancel₀ _ hn, sub_self, zero_div, zero_smul, sub_zero]

theorem hyperplane_apply (n : H) (hn : ⟪n, n⟫_ℝ ≠ 0) (x : H) :
    hyperplane n hn x = x - (⟪n, x⟫_ℝ / ⟪n, n⟫_ℝ) • n := rfl

/-- If `‖wordMap w x‖ ^ 2 ≤ ⟪x, wordMap w x⟫_ℝ`, then every read `g` has
`|⟪g, wordMap w x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss w x)`. -/
theorem read_le_of_firm (w : List (Projection H)) (g x : H)
    (firm : ‖wordMap w x‖ ^ 2 ≤ ⟪x, wordMap w x⟫_ℝ) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖g‖ * Real.sqrt (2 * loss w x) := by
  have residual : ‖wordMap w x - x‖ ^ 2 ≤ 2 * loss w x := by
    rw [word_loss, norm_sub_sq_real, real_inner_comm]
    linarith
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (wordMap w x - x))]
  exact Real.sqrt_le_sqrt residual

end Hyperplane

section Planes

/-- The coordinates of `M ^ n (a, b) / s ^ n` with `M = !![5, -2; 1, 5]`. -/
noncomputable def returnCoords (s : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, c => c
  | n + 1, c => ((5 * (returnCoords s n c).1 - 2 * (returnCoords s n c).2) / s,
      ((returnCoords s n c).1 + 5 * (returnCoords s n c).2) / s)

private theorem normal_values :
    ⟪vec3 0 0 1, vec3 0 0 1⟫_ℝ = 1 ∧ ⟪vec3 1 0 1, vec3 1 0 1⟫_ℝ = 2 ∧
      ⟪vec3 1 2 2, vec3 1 2 2⟫_ℝ = 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [vec3_inner] <;> norm_num

/-- The projectors onto the complements of `(1, 0, 1)`, `(1, 2, 2)`, and `(0, 0, 1)`, in this
order. -/
noncomputable def planeWord : List (Projection Space) :=
  [hyperplane (vec3 1 0 1) (by rw [normal_values.2.1]; norm_num),
    hyperplane (vec3 1 2 2) (by rw [normal_values.2.2]; norm_num),
    hyperplane (vec3 0 0 1) (by rw [normal_values.1]; norm_num)]

/-- `planeWord` sends `(a, b, 0)` to `((5 * a - 2 * b) / 9, (a + 5 * b) / 9, 0)`. -/
theorem planeWord_return (a b : ℝ) :
    wordMap planeWord (vec3 a b 0) = vec3 ((5 * a - 2 * b) / 9) ((a + 5 * b) / 9) 0 := by
  simp only [planeWord, wordMap_cons, wordMap_nil, hyperplane_apply, vec3_inner, vec3_smul,
    vec3_sub]
  congr 1 <;> ring

theorem planeWord_pow (n : ℕ) (a b : ℝ) :
    (wordMap planeWord ^ n) (vec3 a b 0) =
      vec3 (returnCoords 9 n (a, b)).1 (returnCoords 9 n (a, b)).2 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, planeWord_return]
    rfl

/-- For every `x = (a, b, 0)`, `‖wordMap planeWord x‖ ^ 2 ≤ ⟪x, wordMap planeWord x⟫_ℝ`. -/
theorem planeWord_firm (a b : ℝ) :
    ‖wordMap planeWord (vec3 a b 0)‖ ^ 2 ≤ ⟪vec3 a b 0, wordMap planeWord (vec3 a b 0)⟫_ℝ := by
  rw [planeWord_return, vec3_norm_sq, vec3_inner]
  nlinarith [sq_nonneg (38 * a + b), sq_nonneg b]

/-- `planeWord` has three projections, and on the plane of the vectors `(a, b, 0)` it acts by
`!![5, -2; 1, 5] / 9`. For every `x = (a, b, 0)`, `‖W x‖ ^ 2 ≤ ⟪x, W x⟫_ℝ` with
`W = wordMap planeWord`, and every read `g` has `|⟪g, W x - x⟫_ℝ| ≤ ‖g‖ * √(2 * loss planeWord x)`.
The word `repeatBlock planeWord 5` has fifteen projections, and at `x = (1, 1, 0)` its word map
`W₅` has `⟪x, W₅ x⟫_ℝ = -131 / 6561 < ‖W₅ x‖ ^ 2`. The word `repeatBlock planeWord 6` has
eighteen projections, its word map `W₆` sends `e = (1, 0, 0)` to
`(-1633 / 531441, 13870 / 531441, 0)`, and `|⟪e, W₆ e - e⟫_ℝ|` exceeds
`‖e‖ * √(2 * loss (repeatBlock planeWord 6) e)`. -/
theorem return_verdict_not_repeated :
    planeWord.length = 3 ∧
      (∀ a b, wordMap planeWord (vec3 a b 0) = vec3 ((5 * a - 2 * b) / 9) ((a + 5 * b) / 9) 0) ∧
      (∀ a b, ‖wordMap planeWord (vec3 a b 0)‖ ^ 2 ≤
        ⟪vec3 a b 0, wordMap planeWord (vec3 a b 0)⟫_ℝ) ∧
      (∀ (g : Space) a b, |⟪g, wordMap planeWord (vec3 a b 0) - vec3 a b 0⟫_ℝ| ≤
        ‖g‖ * Real.sqrt (2 * loss planeWord (vec3 a b 0))) ∧
      (repeatBlock planeWord 5).length = 15 ∧
      ⟪vec3 1 1 0, wordMap (repeatBlock planeWord 5) (vec3 1 1 0)⟫_ℝ = -131 / 6561 ∧
      ⟪vec3 1 1 0, wordMap (repeatBlock planeWord 5) (vec3 1 1 0)⟫_ℝ <
        ‖wordMap (repeatBlock planeWord 5) (vec3 1 1 0)‖ ^ 2 ∧
      (repeatBlock planeWord 6).length = 18 ∧
      wordMap (repeatBlock planeWord 6) (vec3 1 0 0) =
        vec3 (-1633 / 531441) (13870 / 531441) 0 ∧
      ‖vec3 1 0 0‖ * Real.sqrt (2 * loss (repeatBlock planeWord 6) (vec3 1 0 0)) <
        |⟪vec3 1 0 0, wordMap (repeatBlock planeWord 6) (vec3 1 0 0) - vec3 1 0 0⟫_ℝ| := by
  have fifth : wordMap (repeatBlock planeWord 5) (vec3 1 1 0) =
      vec3 (-1511 / 19683) (1118 / 19683) 0 := by
    rw [repeatBlock_apply, planeWord_pow]
    norm_num [returnCoords]
  have sixth : wordMap (repeatBlock planeWord 6) (vec3 1 0 0) =
      vec3 (-1633 / 531441) (13870 / 531441) 0 := by
    rw [repeatBlock_apply, planeWord_pow]
    norm_num [returnCoords]
  have fifthRead : ⟪vec3 1 1 0, wordMap (repeatBlock planeWord 5) (vec3 1 1 0)⟫_ℝ =
      -131 / 6561 := by
    rw [fifth, vec3_inner]
    norm_num
  have unit : ‖vec3 1 0 0‖ = 1 := by
    have h : ‖vec3 1 0 0‖ ^ 2 = 1 := by
      rw [vec3_norm_sq]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]
  have sixthRead :
      ⟪vec3 1 0 0, wordMap (repeatBlock planeWord 6) (vec3 1 0 0) - vec3 1 0 0⟫_ℝ =
        -533074 / 531441 := by
    rw [sixth, vec3_sub, vec3_inner]
    norm_num
  refine ⟨rfl, planeWord_return, planeWord_firm,
    fun g a b => read_le_of_firm planeWord g _ (planeWord_firm a b), rfl, fifthRead, ?_, rfl,
    sixth, ?_⟩
  · rw [fifthRead]
    have := sq_nonneg ‖wordMap (repeatBlock planeWord 5) (vec3 1 1 0)‖
    linarith
  · have energy : 2 * loss (repeatBlock planeWord 6) (vec3 1 0 0) ≤ 1 := by
      rw [word_loss, unit]
      have := sq_nonneg ‖wordMap (repeatBlock planeWord 6) (vec3 1 0 0)‖
      linarith
    have root : Real.sqrt (2 * loss (repeatBlock planeWord 6) (vec3 1 0 0)) ≤ 1 :=
      (Real.sqrt_le_sqrt energy).trans_eq Real.sqrt_one
    rw [unit, one_mul, sixthRead, abs_of_neg (by norm_num)]
    linarith

end Planes

section Matrix

/-- The matrix `!![5, -2; 1, 5] / 81` acting on the plane. -/
noncomputable def slowReturn : Module.End ℝ Plane :=
  matrixMap (!![5 / 81, -2 / 81; 1 / 81, 5 / 81] : Matrix (Fin 2) (Fin 2) ℝ)

theorem slowReturn_apply (a b : ℝ) :
    slowReturn (vec a b) = vec ((5 * a - 2 * b) / 81) ((a + 5 * b) / 81) := by
  rw [slowReturn, matrixMap_vec]
  congr 1 <;> simp <;> ring

theorem slowReturn_pow (n : ℕ) (a b : ℝ) :
    (slowReturn ^ n) (vec a b) = vec (returnCoords 81 n (a, b)).1 (returnCoords 81 n (a, b)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, slowReturn_apply]
    rfl

/-- `T = slowReturn` satisfies `‖T c‖ ^ 2 ≤ ⟪c, T c⟫_ℝ` for every `c` in the plane. At
`c = (1, 1)`, `⟪c, T ^ 5 c⟫_ℝ = -131 / 387420489 < ‖T ^ 5 c‖ ^ 2`. At `e = (1, 0)`,
`T ^ 6 e = (-1633 / 81 ^ 6, 13870 / 81 ^ 6)` and `‖e‖ ^ 2 * (‖e‖ ^ 2 - ‖T ^ 6 e‖ ^ 2)` is below
`⟪e, e - T ^ 6 e⟫_ℝ ^ 2`. -/
theorem slow_return :
    (∀ c, ‖slowReturn c‖ ^ 2 ≤ ⟪c, slowReturn c⟫_ℝ) ∧
      ⟪vec 1 1, (slowReturn ^ 5) (vec 1 1)⟫_ℝ = -131 / 387420489 ∧
      ⟪vec 1 1, (slowReturn ^ 5) (vec 1 1)⟫_ℝ < ‖(slowReturn ^ 5) (vec 1 1)‖ ^ 2 ∧
      (slowReturn ^ 6) (vec 1 0) = vec (-1633 / 81 ^ 6) (13870 / 81 ^ 6) ∧
      ‖vec 1 0‖ ^ 2 * (‖vec 1 0‖ ^ 2 - ‖(slowReturn ^ 6) (vec 1 0)‖ ^ 2) <
        ⟪vec 1 0, vec 1 0 - (slowReturn ^ 6) (vec 1 0)⟫_ℝ ^ 2 := by
  have fifth : (slowReturn ^ 5) (vec 1 1) = vec (-1511 / 1162261467) (1118 / 1162261467) := by
    rw [slowReturn_pow]
    norm_num [returnCoords]
  have sixth : (slowReturn ^ 6) (vec 1 0) = vec (-1633 / 81 ^ 6) (13870 / 81 ^ 6) := by
    rw [slowReturn_pow]
    norm_num [returnCoords]
  have fifthRead : ⟪vec 1 1, (slowReturn ^ 5) (vec 1 1)⟫_ℝ = -131 / 387420489 := by
    rw [fifth, vec_inner]
    norm_num
  refine ⟨fun c => ?_, fifthRead, ?_, sixth, ?_⟩
  · rw [vec_eta c, slowReturn_apply, vec_norm_sq, vec_inner]
    nlinarith [sq_nonneg (758 * c 0 - 71 * c 1), sq_nonneg (c 1)]
  · rw [fifthRead]
    have := sq_nonneg ‖(slowReturn ^ 5) (vec 1 1)‖
    linarith
  · rw [sixth, vec_sub, vec_inner, vec_norm_sq, vec_norm_sq]
    norm_num

end Matrix

section Spectral

open Matrix

private theorem sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem trace_pow_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (nonreal : T.trace ^ 2 < 4 * T.det) :
    ∃ σ θ : ℝ, 0 < σ ∧ 0 < θ ∧ θ < Real.pi ∧
      ∀ k : ℕ, (T ^ k).trace = 2 * σ ^ k * Real.cos (k * θ) := by
  have δpos : 0 < T.det := by nlinarith [sq_nonneg T.trace]
  set σ := Real.sqrt T.det with hσ
  have σpos : 0 < σ := Real.sqrt_pos.mpr δpos
  have σsq : σ ^ 2 = T.det := Real.sq_sqrt δpos.le
  set c := T.trace / (2 * σ) with hc
  have csq : c ^ 2 < 1 := by
    rw [hc, div_pow, div_lt_one (by positivity), mul_pow, σsq]
    linarith
  have c1 : -1 < c ∧ c < 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  set θ := Real.arccos c with hθ
  have cosθ : Real.cos θ = c := Real.cos_arccos c1.1.le c1.2.le
  refine ⟨σ, θ, σpos, Real.arccos_pos.mpr c1.2, Real.arccos_lt_pi.mpr c1.1, ?_⟩
  have trace1 : T.trace = 2 * σ * Real.cos θ := by
    rw [cosθ, hc]
    field_simp
  have recur (k : ℕ) :
      (T ^ (k + 2)).trace = T.trace * (T ^ (k + 1)).trace - T.det * (T ^ k).trace := by
    have h : T ^ (k + 2) = T ^ k * (T * T) := by rw [pow_add, sq]
    rw [h, sq_fin_two, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, trace_sub, trace_smul,
      trace_smul, ← pow_succ, smul_eq_mul, smul_eq_mul]
  have both (k : ℕ) : (T ^ k).trace = 2 * σ ^ k * Real.cos (k * θ) ∧
      (T ^ (k + 1)).trace = 2 * σ ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) := by
    induction k with
    | zero =>
      constructor
      · simp [Matrix.trace_one]
      · simp [trace1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [recur, ih.1, ih.2, trace1, ← σsq]
      have e1 : ((k + 1 + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast
        ring
      have e0 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast
        ring
      rw [e1, e0, Real.cos_add, Real.cos_sub]
      ring
  exact fun k => (both k).1

private theorem trace_neg (T : Matrix (Fin 2) (Fin 2) ℝ) (nonreal : T.trace ^ 2 < 4 * T.det) :
    ∃ k : ℕ, 0 < k ∧ (T ^ k).trace < 0 := by
  obtain ⟨σ, θ, σpos, θpos, θlt, formula⟩ := trace_pow_eq T nonreal
  set k := ⌊Real.pi / (2 * θ)⌋₊ + 1 with hk
  have hk' : (k : ℝ) = ⌊Real.pi / (2 * θ)⌋₊ + 1 := by
    rw [hk]
    push_cast
    ring
  have above : Real.pi / 2 < k * θ := by
    have h := Nat.lt_floor_add_one (Real.pi / (2 * θ))
    calc
      Real.pi / 2 = Real.pi / (2 * θ) * θ := by field_simp
      _ < k * θ := by
        rw [hk']
        exact mul_lt_mul_of_pos_right h θpos
  have below : k * θ < Real.pi + Real.pi / 2 := by
    have h := Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * θ))
    have le : (k : ℝ) * θ ≤ Real.pi / 2 + θ := by
      rw [hk']
      calc
        ((⌊Real.pi / (2 * θ)⌋₊ : ℝ) + 1) * θ ≤ (Real.pi / (2 * θ) + 1) * θ :=
          mul_le_mul_of_nonneg_right (by linarith) θpos.le
        _ = Real.pi / 2 + θ := by field_simp
    linarith
  refine ⟨k, Nat.succ_pos _, ?_⟩
  rw [formula]
  have cos := Real.cos_neg_of_pi_div_two_lt_of_lt above below
  have scale : 0 < 2 * σ ^ k := by positivity
  nlinarith

/-- Let `T` be a real `2 × 2` matrix with `T.trace ^ 2 < 4 * T.det` and let `e ≠ 0`. Then some
`n` with `0 < n` has `e ⬝ᵥ (T ^ n *ᵥ e) < 0`, and for that `n`,
`(e ⬝ᵥ e) * (e ⬝ᵥ e - (T ^ n *ᵥ e) ⬝ᵥ (T ^ n *ᵥ e)) < (e ⬝ᵥ (e - T ^ n *ᵥ e)) ^ 2`. -/
theorem spectral_read (T : Matrix (Fin 2) (Fin 2) ℝ) (nonreal : T.trace ^ 2 < 4 * T.det)
    (e : Fin 2 → ℝ) (he : e ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ e ⬝ᵥ (T ^ n *ᵥ e) < 0 ∧
      (e ⬝ᵥ e) * (e ⬝ᵥ e - (T ^ n *ᵥ e) ⬝ᵥ (T ^ n *ᵥ e)) < (e ⬝ᵥ (e - T ^ n *ᵥ e)) ^ 2 := by
  obtain ⟨k, kpos, neg⟩ := trace_neg T nonreal
  have δpos : 0 < T.det := by nlinarith [sq_nonneg T.trace]
  have nn (v : Fin 2 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have e0 : 0 < e ⬝ᵥ e := by
    rcases (nn e).eq_or_lt with h | h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) he
    · exact h
  have double : T ^ (2 * k) =
      (T ^ k).trace • T ^ k - (T ^ k).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [two_mul, pow_add, sq_fin_two]
  have u2 : e ⬝ᵥ (T ^ (2 * k) *ᵥ e) =
      (T ^ k).trace * (e ⬝ᵥ (T ^ k *ᵥ e)) - T.det ^ k * (e ⬝ᵥ e) := by
    rw [double, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, det_pow, smul_eq_mul, smul_eq_mul]
  have negative : ∃ n : ℕ, 0 < n ∧ e ⬝ᵥ (T ^ n *ᵥ e) < 0 := by
    by_cases h : e ⬝ᵥ (T ^ k *ᵥ e) < 0
    · exact ⟨k, kpos, h⟩
    · refine ⟨2 * k, by omega, ?_⟩
      rw [u2]
      have : 0 < T.det ^ k * (e ⬝ᵥ e) := by positivity
      nlinarith
  obtain ⟨n, npos, hn⟩ := negative
  refine ⟨n, npos, hn, ?_⟩
  have image := nn (T ^ n *ᵥ e)
  rw [dotProduct_sub]
  nlinarith

/-- The matrix `!![5/9, -2/9; 1/9, 5/9]`. -/
noncomputable def planeReturn : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 9, -2 / 9; 1 / 9, 5 / 9]

private theorem planeWord_matrix (n : ℕ) (a b : ℝ) :
    (wordMap planeWord ^ n) (vec3 a b 0) =
      vec3 ((planeReturn ^ n *ᵥ ![a, b]) 0) ((planeReturn ^ n *ᵥ ![a, b]) 1) 0 := by
  induction n with
  | zero => simp [vec3]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, planeWord_return, pow_succ', ← mulVec_mulVec]
    congr 1 <;> simp [planeReturn, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- For every `(a, b) ≠ (0, 0)` there is `n` with `0 < n` such that, with `e = (a, b, 0)` and
`w = repeatBlock planeWord n`, `‖e‖ * √(2 * loss w e)` is below `|⟪e, wordMap w e - e⟫_ℝ|`. -/
theorem planeWord_every_read {a b : ℝ} (nonzero : (a, b) ≠ (0, 0)) :
    ∃ n : ℕ, 0 < n ∧
      ‖vec3 a b 0‖ * Real.sqrt (2 * loss (repeatBlock planeWord n) (vec3 a b 0)) <
        |⟪vec3 a b 0, wordMap (repeatBlock planeWord n) (vec3 a b 0) - vec3 a b 0⟫_ℝ| := by
  have he : (![a, b] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    exact nonzero (Prod.ext (congrFun h 0) (congrFun h 1))
  have nonreal : planeReturn.trace ^ 2 < 4 * planeReturn.det := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [planeReturn]
  obtain ⟨n, npos, -, bound⟩ := spectral_read planeReturn nonreal ![a, b] he
  refine ⟨n, npos, ?_⟩
  set v := planeReturn ^ n *ᵥ ![a, b] with hv
  have image : wordMap (repeatBlock planeWord n) (vec3 a b 0) = vec3 (v 0) (v 1) 0 := by
    rw [repeatBlock_apply, planeWord_matrix]
  have read : ⟪vec3 a b 0, wordMap (repeatBlock planeWord n) (vec3 a b 0) - vec3 a b 0⟫_ℝ =
      -(![a, b] ⬝ᵥ (![a, b] - v)) := by
    rw [image, vec3_sub, vec3_inner]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have energy : 2 * loss (repeatBlock planeWord n) (vec3 a b 0) =
      ![a, b] ⬝ᵥ ![a, b] - v ⬝ᵥ v := by
    rw [word_loss, image, vec3_norm_sq, vec3_norm_sq]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have norm : ‖vec3 a b 0‖ = Real.sqrt (![a, b] ⬝ᵥ ![a, b]) := by
    rw [← Real.sqrt_sq (norm_nonneg _), vec3_norm_sq]
    simp [dotProduct, Fin.sum_univ_two, sq]
  have nonneg : 0 ≤ ![a, b] ⬝ᵥ ![a, b] :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [read, abs_neg, norm, energy, ← Real.sqrt_mul nonneg, ← Real.sqrt_sq_eq_abs]
  have drop : 0 ≤ ![a, b] ⬝ᵥ ![a, b] - v ⬝ᵥ v := by
    rw [← energy]
    linarith [loss_nonnegative (repeatBlock planeWord n) (vec3 a b 0)]
  exact Real.sqrt_lt_sqrt (mul_nonneg nonneg drop) bound

end Spectral

end Max.RemeshingProjectionReturnControls

/-- info: 'Max.RemeshingProjectionReturnControls.read_le_of_firm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionReturnControls.read_le_of_firm

/-- info: 'Max.RemeshingProjectionReturnControls.return_verdict_not_repeated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionReturnControls.return_verdict_not_repeated

/-- info: 'Max.RemeshingProjectionReturnControls.slow_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionReturnControls.slow_return

/-- info: 'Max.RemeshingProjectionReturnControls.spectral_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionReturnControls.spectral_read

/-- info: 'Max.RemeshingProjectionReturnControls.planeWord_every_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionReturnControls.planeWord_every_read
