import Max.Remeshing.RemeshingProjectionNested
import Max.Remeshing.RemeshingProjectionConeOrderControls

/-! # Controls for nested two-letter families

All controls live in the Euclidean plane `Plane`. `axisLine` is the projection onto the first
axis, `slopeLine t` the projection onto the line through `(1, t)`, and `tiltLine` the projection
onto the line through `(3, 4)`.

`two_sharp`: for every real `t`, the word `[axisLine, slopeLine t]`, the read `(0, 1)` and the
input `(1, -t)` satisfy `⟪g, W x - x⟫_ℝ ^ 2 = (2 + t ^ 2) / (1 + t ^ 2) * ‖g‖ ^ 2 * (2 * loss w x)`.
By `two_least`, for every `K < 2` some `t` gives a squared read above
`K * ‖g‖ ^ 2 * (2 * loss w x)`, so the constant `2` of `nested_read_sq_le_two` cannot be lowered
for the class of all pairs of projections.

`tilt_violates`: for the word `[axisLine, tiltLine]`, the read `g = (8, -5)` and the input
`(-47, 20)`, the squared read exceeds `‖g‖ ^ 2 * (2 * loss w x)`. `tilt_return_nonneg`: every word
`w` over `axisLine`, `tiltLine` and the identity has `0 ≤ ⟪g, W g⟫_ℝ`. So for this read the
hypothesis `⟪x, W x⟫_ℝ < 0` of `negative_return_refutes`, with `K` the whole plane and `x = g`,
holds for no word (`tilt_no_negative_return`), although the bound with constant one fails.
-/

namespace Max.RemeshingProjectionNestedControls

open Function RemeshingProjectionCycle RemeshingProjectionReturnControls
open RemeshingProjectionConeOrderControls RemeshingProjectionNested
open scoped InnerProductSpace

set_option autoImplicit false

section Lines

/-- `hyperplane (vec a b)` in coordinates. -/
theorem hyperplane_vec (a b u v : ℝ) (h : ⟪vec a b, vec a b⟫_ℝ ≠ 0) :
    hyperplane (vec a b) h (vec u v) = vec (u - (a * u + b * v) / (a * a + b * b) * a)
      (v - (a * u + b * v) / (a * a + b * b) * b) := by
  rw [hyperplane_apply, vec_inner, vec_inner, vec_smul, vec_sub]

/-- The projection onto the first axis. -/
noncomputable def axisLine : Projection Plane :=
  hyperplane (vec 0 1) (by rw [vec_inner]; norm_num)

/-- The projection onto the line through `(1, t)`. -/
noncomputable def slopeLine (t : ℝ) : Projection Plane :=
  hyperplane (vec (-t) 1) (by rw [vec_inner]; exact ne_of_gt (by nlinarith [sq_nonneg t]))

/-- The projection onto the line through `(3, 4)`. -/
noncomputable def tiltLine : Projection Plane :=
  hyperplane (vec (-4) 3) (by rw [vec_inner]; norm_num)

/-- `axisLine` in coordinates. -/
theorem axisLine_vec (u v : ℝ) : axisLine (vec u v) = vec u 0 := by
  rw [axisLine, hyperplane_vec]
  congr 1 <;> ring

/-- `slopeLine t` in coordinates. -/
theorem slopeLine_vec (t u v : ℝ) :
    slopeLine t (vec u v) = vec ((u + t * v) / (1 + t ^ 2)) (t * (u + t * v) / (1 + t ^ 2)) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have h2 : (-t * -t + 1 * 1 : ℝ) ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg t])
  rw [slopeLine, hyperplane_vec]
  congr 1 <;> field_simp <;> ring

/-- `tiltLine` in coordinates. -/
theorem tiltLine_vec (u v : ℝ) :
    tiltLine (vec u v) = vec ((9 * u + 12 * v) / 25) ((12 * u + 16 * v) / 25) := by
  rw [tiltLine, hyperplane_vec]
  congr 1 <;> ring

end Lines

section Sharp

/-- The endpoint of the word of `two_sharp`. -/
theorem sharp_word (t : ℝ) :
    wordMap [axisLine, slopeLine t] (vec 1 (-t)) = vec (1 / (1 + t ^ 2)) (t / (1 + t ^ 2)) := by
  simp only [wordMap_cons, wordMap_nil, axisLine_vec, slopeLine_vec]
  congr 1 <;> ring

/-- Twice the loss of the word of `two_sharp`. -/
theorem sharp_loss (t : ℝ) :
    2 * loss [axisLine, slopeLine t] (vec 1 (-t)) = t ^ 2 * (t ^ 2 + 2) / (1 + t ^ 2) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [word_loss, sharp_word, vec_norm_sq, vec_norm_sq]
  field_simp
  ring

/-- For every real `t`, the squared read of `(0, 1)` at the input `(1, -t)` under the word
`[axisLine, slopeLine t]` is `(2 + t ^ 2) / (1 + t ^ 2)` times `‖(0, 1)‖ ^ 2 * (2 * loss w x)`. -/
theorem two_sharp (t : ℝ) :
    ⟪vec 0 1, wordMap [axisLine, slopeLine t] (vec 1 (-t)) - vec 1 (-t)⟫_ℝ ^ 2 =
      (2 + t ^ 2) / (1 + t ^ 2) * ‖vec 0 1‖ ^ 2 *
        (2 * loss [axisLine, slopeLine t] (vec 1 (-t))) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [sharp_loss, sharp_word, vec_sub, vec_inner, vec_norm_sq]
  field_simp
  ring

/-- For every `K < 2` some member of the family of `two_sharp` has squared read above
`K * ‖g‖ ^ 2 * (2 * loss w x)`. -/
theorem two_least (K : ℝ) (hK : K < 2) :
    ∃ t : ℝ, K * ‖vec 0 1‖ ^ 2 * (2 * loss [axisLine, slopeLine t] (vec 1 (-t))) <
      ⟪vec 0 1, wordMap [axisLine, slopeLine t] (vec 1 (-t)) - vec 1 (-t)⟫_ℝ ^ 2 := by
  refine ⟨2 - K, ?_⟩
  rw [two_sharp, sharp_loss, vec_norm_sq]
  have ht : 0 < 2 - K := by linarith
  have hL : 0 < (2 - K) ^ 2 * ((2 - K) ^ 2 + 2) / (1 + (2 - K) ^ 2) := by positivity
  refine mul_lt_mul_of_pos_right ?_ hL
  have hc : K < (2 + (2 - K) ^ 2) / (1 + (2 - K) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos ht (by nlinarith [sq_nonneg (2 - K - 1 / 2)] :
      (0 : ℝ) < 1 - (2 - K) + (2 - K) ^ 2)]
  norm_num
  exact hc

end Sharp

section Tilt

/-- For the read `(8, -5)`, the word `[axisLine, tiltLine]` and the input `(-47, 20)`, the squared
read exceeds `‖g‖ ^ 2 * (2 * loss w x)`. -/
theorem tilt_violates :
    ‖vec 8 (-5)‖ ^ 2 * (2 * loss [axisLine, tiltLine] (vec (-47) 20)) <
      ⟪vec 8 (-5), wordMap [axisLine, tiltLine] (vec (-47) 20) - vec (-47) 20⟫_ℝ ^ 2 := by
  rw [word_loss]
  simp only [wordMap_cons, wordMap_nil, axisLine_vec, tiltLine_vec]
  rw [vec_sub, vec_inner, vec_norm_sq, vec_norm_sq, vec_norm_sq]
  norm_num

private theorem tilt_axis_iterate (k : ℕ) (a b : ℝ) :
    (fun z => tiltLine (axisLine z))^[k + 1] (vec a b) =
      vec ((9 / 25) ^ k * (9 * a / 25)) ((9 / 25) ^ k * (12 * a / 25)) := by
  induction k with
  | zero =>
    simp only [zero_add, iterate_one, axisLine_vec, tiltLine_vec]
    congr 1 <;> ring
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    simp only [axisLine_vec, tiltLine_vec]
    congr 1 <;> ring

private theorem axis_tilt_iterate (k : ℕ) (a b : ℝ) :
    (fun z => axisLine (tiltLine z))^[k + 1] (vec a b) =
      vec ((9 / 25) ^ k * ((9 * a + 12 * b) / 25)) 0 := by
  induction k with
  | zero =>
    simp only [zero_add, iterate_one, axisLine_vec, tiltLine_vec]
    congr 1
    ring
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    simp only [axisLine_vec, tiltLine_vec]
    congr 1
    ring

/-- Every word over `axisLine`, `tiltLine` and the identity has `0 ≤ ⟪g, W g⟫_ℝ` for
`g = (8, -5)`. -/
theorem tilt_return_nonneg (w : List (Projection Plane))
    (members : ∀ r ∈ w, r = axisLine ∨ r = tiltLine ∨ ∀ y, r y = y) :
    0 ≤ ⟪vec 8 (-5), wordMap w (vec 8 (-5))⟫_ℝ := by
  obtain ⟨n, u, hu, h⟩ := alternation_normal_form axisLine tiltLine w members
  rw [(h _).1]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases hu with rfl | rfl
    · rw [alternation_even]
      cases k with
      | zero => exact real_inner_self_nonneg
      | succ k =>
        rw [tilt_axis_iterate, vec_inner]
        have : (0 : ℝ) ≤ (9 / 25) ^ k := by positivity
        nlinarith
    · rw [alternation_even]
      cases k with
      | zero => exact real_inner_self_nonneg
      | succ k =>
        rw [axis_tilt_iterate, vec_inner]
        have : (0 : ℝ) ≤ (9 / 25) ^ k := by positivity
        nlinarith
  · have firm : ‖wordMap u (vec 8 (-5))‖ ^ 2 ≤ ⟪vec 8 (-5), wordMap u (vec 8 (-5))⟫_ℝ := by
      rcases hu with rfl | rfl
      · exact alternation_odd_firm _ _ k _
      · exact alternation_odd_firm _ _ k _
    exact (sq_nonneg _).trans firm

/-- For `g = (8, -5)` and `K` the whole plane, no word over `axisLine`, `tiltLine` and the identity
satisfies the hypothesis `⟪x, W x⟫_ℝ < 0` of `negative_return_refutes`, where `x` is the projection
of `g` onto `K`. -/
theorem tilt_no_negative_return (w : List (Projection Plane))
    (members : ∀ r ∈ w, r = axisLine ∨ r = tiltLine ∨ ∀ y, r y = y) :
    ¬ ⟪(⊤ : Submodule ℝ Plane).starProjection (vec 8 (-5)),
        wordMap w ((⊤ : Submodule ℝ Plane).starProjection (vec 8 (-5)))⟫_ℝ < 0 := by
  rw [Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
  exact not_lt.mpr (tilt_return_nonneg w members)

end Tilt

end Max.RemeshingProjectionNestedControls

/-- info: 'Max.RemeshingProjectionNestedControls.two_least' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNestedControls.two_least

/-- info: 'Max.RemeshingProjectionNestedControls.tilt_violates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNestedControls.tilt_violates

/-- info: 'Max.RemeshingProjectionNestedControls.tilt_return_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionNestedControls.tilt_return_nonneg
