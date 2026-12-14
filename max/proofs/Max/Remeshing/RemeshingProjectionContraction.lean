import Max.Remeshing.RemeshingProjectionNested
import Mathlib.Analysis.Convex.Jensen

/-! # Read bounds from a contraction and along a segment of returns

`read_sq_le_of_contraction`: if `q < 1` and the word map `W` of `w` satisfies
`‖W x‖ ≤ q * ‖x‖` at the input `x`, every read `g` has
`⟪g, W x - x⟫_ℝ ^ 2 ≤ (1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x)`. No sign condition on `q` is
assumed: for `x ≠ 0` the contraction forces `0 ≤ q`, and for `x = 0` both sides vanish.
`read_sq_le_of_contraction_fixed` replaces `‖g‖` by `‖g - z‖` for every `z` that each letter of
`w` fixes, through `displacement_orthogonal`.

`read_sq_le_segment`: if `0 ≤ c`, `0 ≤ t ≤ 1` and two vectors `a`, `b` satisfy
`⟪g, a - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a‖ ^ 2)` and the same with `b`, then so does
`t • a + (1 - t) • b`. `read_sq_le_convex` is the finite form: for weights `w i ≥ 0` on a finset
`s` with `∑ i ∈ s, w i = 1`, `0 ≤ c`, and vectors `a i` that each satisfy the bound, so does
`∑ i ∈ s, w i • a i`. The proof is Jensen's inequality for the convex function
`v ↦ ⟪g, v - x⟫_ℝ ^ 2 + c * ‖v‖ ^ 2` (`read_convexOn`). `read_sq_le_convex_maps` states it for maps
`T i : H → H` that each satisfy the bound at `x`, and `read_sq_le_convex_words` for word maps with
`2 * loss` on the right; no linearity of the `T i` is used.

`alternation_even_of_collapse`: let `q (p (q (p x))) = θ • q (p x)` for one real `θ`. If
`⟪g, x⟫_ℝ ^ 2 ≤ c * ‖x‖ ^ 2` and the word `[p, q]` satisfies the bound with constant `c` at `x`,
then every alternation `alternation p q (2 * k + 2)` satisfies it at `x`. No bound on `θ` and no
sign of `c` is assumed. By `alternation_collapse_apply` the word map of that alternation sends `x`
to `θ ^ k • q (p x)`.
-/

namespace Max.RemeshingProjectionContraction

open Function RemeshingProjectionCycle RemeshingProjectionNested
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Contraction

private theorem inner_sq_le (g v : H) : ⟪g, v⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := abs_real_inner_le_norm g v
  calc ⟪g, v⟫_ℝ ^ 2 = |⟪g, v⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖g‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖g‖ ^ 2 * ‖v‖ ^ 2 := by ring

/-- If `q < 1` and `‖wordMap w x‖ ≤ q * ‖x‖`, every read `g` has
`⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ (1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x)`. -/
theorem read_sq_le_of_contraction (w : List (Projection H)) (g x : H) {q : ℝ} (hq1 : q < 1)
    (contract : ‖wordMap w x‖ ≤ q * ‖x‖) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ (1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x) := by
  set y := wordMap w x with hy
  have hloss : 2 * loss w x = ‖x‖ ^ 2 - ‖y‖ ^ 2 := word_loss w x
  have h1q : 0 < 1 - q := by linarith
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · have x0 : x = 0 := norm_eq_zero.mp h0.symm
    have y0 : y = 0 := by
      rw [hy, x0, map_zero]
    have hl : 2 * loss w x = 0 := by rw [hloss, y0, x0, norm_zero]; ring
    have d0 : y - x = 0 := by rw [y0, x0, sub_zero]
    rw [d0, inner_zero_right, hl, mul_zero]
    norm_num
  · have hq0 : 0 ≤ q := by
      have := (norm_nonneg y).trans contract
      exact nonneg_of_mul_nonneg_left this hpos
    have tri : ‖y - x‖ ≤ (1 + q) * ‖x‖ := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ q * ‖x‖ + ‖x‖ := by linarith
        _ = (1 + q) * ‖x‖ := by ring
    have tri2 : ‖y - x‖ ^ 2 ≤ ((1 + q) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) tri 2
    have hy2 : ‖y‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg y) contract 2
      nlinarith
    have key : ((1 + q) * ‖x‖) ^ 2 ≤ (1 + q) / (1 - q) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
      nlinarith [mul_le_mul_of_nonneg_left hy2 (by linarith : (0 : ℝ) ≤ 1 + q)]
    calc ⟪g, y - x⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖y - x‖ ^ 2 := inner_sq_le g _
      _ ≤ ‖g‖ ^ 2 * ((1 + q) / (1 - q) * (‖x‖ ^ 2 - ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (tri2.trans key) (sq_nonneg _)
      _ = (1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x) := by rw [hloss]; ring

/-- If `q < 1`, `‖wordMap w x‖ ≤ q * ‖x‖` and every letter of `w` fixes `z`, every read `g` has
`⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ (1 + q) / (1 - q) * ‖g - z‖ ^ 2 * (2 * loss w x)`. -/
theorem read_sq_le_of_contraction_fixed (w : List (Projection H)) (g x z : H) {q : ℝ}
    (hq1 : q < 1) (fixed : ∀ p ∈ w, p z = z) (contract : ‖wordMap w x‖ ≤ q * ‖x‖) :
    ⟪g, wordMap w x - x⟫_ℝ ^ 2 ≤ (1 + q) / (1 - q) * ‖g - z‖ ^ 2 * (2 * loss w x) := by
  have e : ⟪g, wordMap w x - x⟫_ℝ = ⟪g - z, wordMap w x - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm (wordMap w x - x) z, displacement_orthogonal w x z fixed,
      sub_zero]
  rw [e]
  exact read_sq_le_of_contraction w (g - z) x hq1 contract

end Contraction

section Segment

/-- If `0 ≤ c`, `0 ≤ t ≤ 1`, `⟪g, a - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a‖ ^ 2)` and
`⟪g, b - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖b‖ ^ 2)`, the same bound holds for `t • a + (1 - t) • b`. -/
theorem read_sq_le_segment (g x a b : H) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : ⟪g, a - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a‖ ^ 2))
    (hb : ⟪g, b - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖b‖ ^ 2)) :
    ⟪g, t • a + (1 - t) • b - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖t • a + (1 - t) • b‖ ^ 2) := by
  have hv : t • a + (1 - t) • b - x = t • (a - x) + (1 - t) • (b - x) := by module
  have read : ⟪g, t • a + (1 - t) • b - x⟫_ℝ = t * ⟪g, a - x⟫_ℝ + (1 - t) * ⟪g, b - x⟫_ℝ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have norm : ‖t • a + (1 - t) • b‖ ^ 2 =
      t * ‖a‖ ^ 2 + (1 - t) * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    ring
  rw [read, norm]
  set A := ⟪g, a - x⟫_ℝ
  set B := ⟪g, b - x⟫_ℝ
  have h1t : 0 ≤ 1 - t := by linarith
  have ea := mul_le_mul_of_nonneg_left ha ht
  have eb := mul_le_mul_of_nonneg_left hb h1t
  have extra := mul_nonneg (mul_nonneg ht h1t)
    (add_nonneg (mul_nonneg hc (sq_nonneg ‖a - b‖)) (sq_nonneg (A - B)))
  nlinarith [ea, eb, extra]

/-- For `0 ≤ c`, `v ↦ ⟪g, v - x⟫_ℝ ^ 2 + c * ‖v‖ ^ 2` is convex on `H`. -/
theorem read_convexOn (g x : H) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ fun v : H => ⟪g, v - x⟫_ℝ ^ 2 + c * ‖v‖ ^ 2 := by
  refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ => ?_⟩
  have hx : x = α • x + β • x := by rw [← add_smul, hαβ, one_smul]
  have hv : α • a + β • b - x = α • (a - x) + β • (b - x) := by
    rw [smul_sub, smul_sub,
      show α • a + β • b - x = α • a + β • b - (α • x + β • x) by rw [← hx]]
    abel
  have read : ⟪g, α • a + β • b - x⟫_ℝ = α * ⟪g, a - x⟫_ℝ + β * ⟪g, b - x⟫_ℝ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have norm : ‖α • a + β • b‖ ^ 2 =
      α ^ 2 * ‖a‖ ^ 2 + 2 * (α * β) * ⟪a, b⟫_ℝ + β ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ]
    ring
  have diff := norm_sub_sq_real a b
  simp only [smul_eq_mul]
  rw [read, norm]
  set A := ⟪g, a - x⟫_ℝ
  set B := ⟪g, b - x⟫_ℝ
  have hb' : β = 1 - α := by linarith
  subst hb'
  have extra := mul_nonneg (mul_nonneg hα hβ)
    (add_nonneg (mul_nonneg hc (sq_nonneg ‖a - b‖)) (sq_nonneg (A - B)))
  rw [diff] at extra
  nlinarith [extra]

/-- For weights `w i ≥ 0` on `s` with `∑ i ∈ s, w i = 1` and `0 ≤ c`, if every `a i` with
`i ∈ s` satisfies `⟪g, a i - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a i‖ ^ 2)`, so does
`∑ i ∈ s, w i • a i`. -/
theorem read_sq_le_convex {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → H) (g x : H)
    {c : ℝ} (hc : 0 ≤ c) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, ⟪g, a i - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a i‖ ^ 2)) :
    ⟪g, ∑ i ∈ s, w i • a i - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖∑ i ∈ s, w i • a i‖ ^ 2) := by
  have jensen := (read_convexOn g x hc).map_sum_le hw0 hw1 (fun i _ => Set.mem_univ (a i))
  have each : ∀ i ∈ s, w i • (⟪g, a i - x⟫_ℝ ^ 2 + c * ‖a i‖ ^ 2) ≤ w i • (c * ‖x‖ ^ 2) :=
    fun i hi => by
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [ha i hi]) (hw0 i hi)
  have total := Finset.sum_le_sum each
  simp only [smul_eq_mul] at total jensen
  rw [← Finset.sum_mul, hw1, one_mul] at total
  linarith

/-- For weights `w i ≥ 0` on `s` with `∑ i ∈ s, w i = 1`, `0 ≤ c`, and maps `T i : H → H` with
`⟪g, T i x - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖T i x‖ ^ 2)` for `i ∈ s`, the map
`S y = ∑ i ∈ s, w i • T i y` satisfies the same bound at `x`. -/
theorem read_sq_le_convex_maps {ι : Type*} (s : Finset ι) (w : ι → ℝ) (T : ι → H → H)
    (g x : H) {c : ℝ} (hc : 0 ≤ c) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, ⟪g, T i x - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖T i x‖ ^ 2)) :
    let S : H → H := fun y => ∑ i ∈ s, w i • T i y
    ⟪g, S x - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖S x‖ ^ 2) :=
  read_sq_le_convex s w (fun i => T i x) g x hc hw0 hw1 hT

/-- For weights `w i ≥ 0` on `s` with `∑ i ∈ s, w i = 1`, `0 ≤ c`, and words `ws i` with
`⟪g, wordMap (ws i) x - x⟫_ℝ ^ 2 ≤ c * (2 * loss (ws i) x)` for `i ∈ s`, the vector
`S = ∑ i ∈ s, w i • wordMap (ws i) x` satisfies `⟪g, S - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖S‖ ^ 2)`. -/
theorem read_sq_le_convex_words {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ws : ι → List (Projection H)) (g x : H) {c : ℝ} (hc : 0 ≤ c) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1)
    (hT : ∀ i ∈ s, ⟪g, wordMap (ws i) x - x⟫_ℝ ^ 2 ≤ c * (2 * loss (ws i) x)) :
    ⟪g, ∑ i ∈ s, w i • wordMap (ws i) x - x⟫_ℝ ^ 2 ≤
      c * (‖x‖ ^ 2 - ‖∑ i ∈ s, w i • wordMap (ws i) x‖ ^ 2) :=
  read_sq_le_convex s w (fun i => wordMap (ws i) x) g x hc hw0 hw1 fun i hi => by
    have h := hT i hi
    rwa [word_loss] at h

end Segment

section Collapse

private theorem proj_inner_self (p : Projection H) (z : H) : ⟪z, p z⟫_ℝ = ‖p z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p.symmetric, p.idempotent]

private theorem iterate_collapse (p q : Projection H) (θ : ℝ) (x : H)
    (collapse : q (p (q (p x))) = θ • q (p x)) (k : ℕ) :
    (fun z => q (p z))^[k + 1] x = θ ^ k • q (p x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, p.toLinearMap.map_smul, q.toLinearMap.map_smul]
    change θ ^ k • q (p (q (p x))) = θ ^ (k + 1) • q (p x)
    rw [collapse, smul_smul, pow_succ]

/-- If `q (p (q (p x))) = θ • q (p x)`, then
`wordMap (alternation p q (2 * k + 2)) x = θ ^ k • q (p x)`. -/
theorem alternation_collapse_apply (p q : Projection H) (θ : ℝ) (x : H)
    (collapse : q (p (q (p x))) = θ • q (p x)) (k : ℕ) :
    wordMap (alternation p q (2 * k + 2)) x = θ ^ k • q (p x) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, alternation_even, iterate_collapse p q θ x collapse]

/-- Let `q (p (q (p x))) = θ • q (p x)`. If `⟪g, x⟫_ℝ ^ 2 ≤ c * ‖x‖ ^ 2` and
`⟪g, wordMap [p, q] x - x⟫_ℝ ^ 2 ≤ c * (2 * loss [p, q] x)`, then for every `k` the word
`alternation p q (2 * k + 2)` satisfies the same bound at `x`. -/
theorem alternation_even_of_collapse (p q : Projection H) (θ : ℝ) (g x : H)
    (collapse : q (p (q (p x))) = θ • q (p x)) {c : ℝ}
    (zero : ⟪g, x⟫_ℝ ^ 2 ≤ c * ‖x‖ ^ 2)
    (two : ⟪g, wordMap [p, q] x - x⟫_ℝ ^ 2 ≤ c * (2 * loss [p, q] x)) (k : ℕ) :
    ⟪g, wordMap (alternation p q (2 * k + 2)) x - x⟫_ℝ ^ 2 ≤
      c * (2 * loss (alternation p q (2 * k + 2)) x) := by
  set a := q (p x) with ha
  have word : wordMap (alternation p q (2 * k + 2)) x = θ ^ k • a :=
    alternation_collapse_apply p q θ x collapse k
  rw [word_loss, word]
  have two' : ⟪g, a - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖a‖ ^ 2) := by
    have e : wordMap [p, q] x = a := rfl
    rw [word_loss, e] at two
    exact two
  by_cases a0 : a = 0
  · rw [a0, smul_zero, zero_sub, inner_neg_right, neg_sq, norm_zero]
    simpa using zero
  · have apos : 0 < ‖a‖ := norm_pos_iff.mpr a0
    have qa : q a = a := q.idempotent (p x)
    have hθ0 : 0 ≤ θ := by
      have e : θ * ‖a‖ ^ 2 = ‖p a‖ ^ 2 := by
        calc θ * ‖a‖ ^ 2 = ⟪a, θ • a⟫_ℝ := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          _ = ⟪a, q (p a)⟫_ℝ := by rw [collapse]
          _ = ⟪q a, p a⟫_ℝ := (q.symmetric a (p a)).symm
          _ = ‖p a‖ ^ 2 := by rw [qa, proj_inner_self]
      have : 0 ≤ θ * ‖a‖ ^ 2 := by rw [e]; positivity
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hθ1 : θ ≤ 1 := by
      have e : ‖q (p a)‖ ^ 2 = θ ^ 2 * ‖a‖ ^ 2 := by
        rw [collapse, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have c1 := q.sq_contraction (p a)
      have c2 := p.sq_contraction a
      have hsq : θ ^ 2 ≤ 1 := by
        have : θ ^ 2 * ‖a‖ ^ 2 ≤ 1 * ‖a‖ ^ 2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      nlinarith
    have x0 : x ≠ 0 := by
      intro hx
      apply a0
      rw [ha, hx, map_zero, map_zero]
    have hc : 0 ≤ c := by
      have xpos : 0 < ‖x‖ ^ 2 := by positivity
      have : 0 ≤ c * ‖x‖ ^ 2 := (sq_nonneg _).trans zero
      exact nonneg_of_mul_nonneg_left this xpos
    have hb : ⟪g, (0 : H) - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖(0 : H)‖ ^ 2) := by
      rw [zero_sub, inner_neg_right, neg_sq, norm_zero]
      simpa using zero
    have seg := read_sq_le_segment g x a 0 hc (pow_nonneg hθ0 k) (pow_le_one₀ hθ0 hθ1) two' hb
    rwa [smul_zero, add_zero] at seg

end Collapse

end Max.RemeshingProjectionContraction

/-- info: 'Max.RemeshingProjectionContraction.read_sq_le_of_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContraction.read_sq_le_of_contraction

/-- info: 'Max.RemeshingProjectionContraction.read_sq_le_of_contraction_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContraction.read_sq_le_of_contraction_fixed

/-- info: 'Max.RemeshingProjectionContraction.read_sq_le_segment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContraction.read_sq_le_segment

/-- info: 'Max.RemeshingProjectionContraction.alternation_even_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContraction.alternation_even_of_collapse

/-- info: 'Max.RemeshingProjectionContraction.read_sq_le_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContraction.read_sq_le_convex
