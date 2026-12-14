import Navier.UnitSignCapture.Capacity.Bridge
import Navier.Semantics.UnitSign.Charge

/-! Quadratic factors at the `i128` word. Independent of the extracted code, stated for the
`i128` range; the kernel form is in
`Capacity/Model/Complete.lean`.

`quadratic_rejected`: a rejected cell of an integer quadratic positive on `[0, 1]` gives
`h 2 > 0`, `Δ = 4 h_0 h_2 - h_1^2 > 0` and the cleared one-circle inequality.
`disc_ge_three`: `Δ > 0` gives `Δ ≥ 3`. `quadratic_leafFits`: the round-two bound on a leaf
below a rejected parent. `quadratic_greedy`: with coefficients below `2^42` in absolute value,
the greedy tiling has at most 43 leaves of depth at most 42, each with `LeafFits Fits` and
`ControlsPass`. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial Navier.Semantics.UnitSign Greedy

set_option autoImplicit false

theorem realPoly_two (h : ℕ → ℤ) :
    realPoly h 2 = C (h 0 : ℝ) + C (h 1 : ℝ) * X + C (h 2 : ℝ) * X ^ 2 := by
  simp [realPoly, Finset.sum_range_succ]

theorem realPoly_two_eval (h : ℕ → ℤ) (u : ℝ) :
    (realPoly h 2).eval u = h 0 + h 1 * u + h 2 * u ^ 2 := by
  rw [realPoly_two]
  simp

/-- For integers: `0 < 4 * h0 * h2 - h1 ^ 2 → 3 ≤ 4 * h0 * h2 - h1 ^ 2`. -/
theorem disc_ge_three {h0 h1 h2 : ℤ} (pos : 0 < 4 * h0 * h2 - h1 ^ 2) :
    3 ≤ 4 * h0 * h2 - h1 ^ 2 := by
  have square : h1 ^ 2 % 4 = 0 ∨ h1 ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one h1 with e | e
    · left
      obtain ⟨k, rfl⟩ : ∃ k, h1 = 2 * k := ⟨h1 / 2, by omega⟩
      ring_nf
      omega
    · right
      obtain ⟨k, rfl⟩ : ∃ k, h1 = 2 * k + 1 := ⟨h1 / 2, by omega⟩
      ring_nf
      omega
  have split : 4 * h0 * h2 = 4 * (h0 * h2) := by ring
  rw [split] at pos ⊢
  omega

/-- With `realPoly h 2` positive on `[0, 1]` and `c ∈ Rejected 2 (realPoly h 2)`: `0 < h 2`,
`0 < 4 * h 0 * h 2 - h 1 ^ 2` and
`(h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1)) ^ 2 +
(4 * h 0 * h 2 - h 1 ^ 2) * 4 ^ (c.depth + 1) < 4 * h 2 ^ 2`. -/
theorem quadratic_rejected {h : ℕ → ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly h 2).eval u) {c : Leaf}
    (hc : c ∈ Rejected 2 (realPoly h 2)) :
    0 < h 2 ∧ 0 < 4 * h 0 * h 2 - h 1 ^ 2 ∧
      (h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1)) ^ 2 +
        (4 * h 0 * h 2 - h 1 ^ 2) * 4 ^ (c.depth + 1) < 4 * h 2 ^ 2 := by
  obtain ⟨valid, reject⟩ := hc
  obtain ⟨low0, high1⟩ := Charge.cell_bounds valid
  have hw := c.width_pos
  have lowIn : c.low ∈ Set.Icc (0 : ℝ) 1 := ⟨low0, by unfold Leaf.high at high1; linarith⟩
  have highIn : c.low + c.width ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, high1⟩
  have equiv := passes_two_iff_disc_free (realPoly_natDegree h 2) hw (hpos _ lowIn)
    (hpos _ highIn)
  have notPass : ¬ Passes 2 (realPoly h 2) c.low c.width := reject
  rw [equiv] at notPass
  push Not at notPass
  obtain ⟨z, root, inside⟩ := notPass
  have h0pos : (0 : ℝ) < h 0 := by
    have := hpos 0 ⟨le_rfl, zero_le_one⟩
    rwa [realPoly_two_eval, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero] at this
  -- the root as a complex quadratic equation
  have rootEq : (h 0 : ℂ) + (h 1 : ℂ) * z + (h 2 : ℂ) * z ^ 2 = 0 := by
    have := OneCircle.isRoot_map_iff.mp root
    rw [realPoly_two] at this
    simpa using this
  set x := z.re
  set y := z.im
  have reEq : (h 0 : ℝ) + h 1 * x + h 2 * (x ^ 2 - y ^ 2) = 0 := by
    have := congrArg Complex.re rootEq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.zero_re] at this
    rw [← this]
    simp only [x, y]
    ring
  have imEq : (h 1 : ℝ) * y + 2 * h 2 * x * y = 0 := by
    have := congrArg Complex.im rootEq
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.zero_im] at this
    rw [← this]
    simp only [x, y]
    ring
  -- the root is not real
  have yne : y ≠ 0 := by
    intro y0
    have hz : z.im = 0 := y0
    have real := Charge.eval_of_isRoot_real root hz
    have mem := Charge.re_mem inside
    have pos := hpos z.re ⟨by linarith [mem.1], by linarith [mem.2]⟩
    linarith
  have vertex : (h 1 : ℝ) + 2 * h 2 * x = 0 := by
    have : ((h 1 : ℝ) + 2 * h 2 * x) * y = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right yne
  have disc : 4 * (h 2 : ℝ) ^ 2 * y ^ 2 = 4 * h 0 * h 2 - h 1 ^ 2 := by
    linear_combination (-4 * (h 2 : ℝ)) * reEq + ((h 1 : ℝ) + 2 * h 2 * x) * vertex
  have h2ne : (h 2 : ℝ) ≠ 0 := by
    intro zero
    rw [zero] at vertex reEq
    have h1z : (h 1 : ℝ) = 0 := by linarith
    rw [h1z] at reEq
    linarith
  have discPos : (0 : ℝ) < 4 * h 0 * h 2 - h 1 ^ 2 := by
    rw [← disc]
    have : (0 : ℝ) < y ^ 2 := by positivity
    have : (0 : ℝ) < (h 2 : ℝ) ^ 2 := by positivity
    positivity
  have h2pos : (0 : ℝ) < h 2 := by
    by_contra nonpos
    push Not at nonpos
    nlinarith [sq_nonneg (h 1 : ℝ)]
  -- the disc condition, cleared
  have sq : (x - (c.low + c.width / 2)) ^ 2 + y ^ 2 < (c.width / 2) ^ 2 := by
    have normSq : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ ^ 2 =
        (x - (c.low + c.width / 2)) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [← normSq]
    exact pow_lt_pow_left₀ inside (norm_nonneg _) two_ne_zero
  set P : ℝ := 2 ^ (c.depth + 1) with hP
  have Ppos : (0 : ℝ) < P := by positivity
  have mid : c.low + c.width / 2 = (2 * c.index + 1) / P := by
    rw [hP, Leaf.low, Leaf.width, pow_succ]
    field_simp
  have half : c.width / 2 = 1 / P := by
    rw [hP, Leaf.width, pow_succ]
    field_simp
  rw [mid, half] at sq
  have cleared : ((h 1 : ℝ) * P + 2 * h 2 * (2 * c.index + 1)) ^ 2 +
      (4 * h 0 * h 2 - h 1 ^ 2) * P ^ 2 < 4 * (h 2 : ℝ) ^ 2 := by
    have scaled := mul_lt_mul_of_pos_left sq
      (show (0 : ℝ) < 4 * (h 2 : ℝ) ^ 2 * P ^ 2 by positivity)
    have e1 : 4 * (h 2 : ℝ) ^ 2 * P ^ 2 * ((x - (2 * c.index + 1) / P) ^ 2 + y ^ 2) =
        (2 * h 2 * x * P - 2 * h 2 * (2 * c.index + 1)) ^ 2 +
          4 * (h 2 : ℝ) ^ 2 * y ^ 2 * P ^ 2 := by
      field_simp
      ring
    have e2 : 4 * (h 2 : ℝ) ^ 2 * P ^ 2 * (1 / P) ^ 2 = 4 * (h 2 : ℝ) ^ 2 := by
      field_simp
    rw [e1, e2, disc, show (2 : ℝ) * h 2 * x = -h 1 by linarith] at scaled
    nlinarith [scaled]
  refine ⟨by exact_mod_cast h2pos, by exact_mod_cast discPos, ?_⟩
  have castP : ((2 : ℤ) ^ (c.depth + 1) : ℝ) = P := by rw [hP]; push_cast; rfl
  have cast4 : ((4 : ℤ) ^ (c.depth + 1) : ℝ) = P ^ 2 := by
    rw [hP, ← pow_mul, mul_comm, pow_mul]
    push_cast
    norm_num
  have : (((h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1)) ^ 2 +
      (4 * h 0 * h 2 - h 1 ^ 2) * 4 ^ (c.depth + 1) : ℤ) : ℝ) < ((4 * h 2 ^ 2 : ℤ) : ℝ) := by
    push_cast
    rw [show ((2 : ℝ) ^ (c.depth + 1)) = P from rfl, show ((4 : ℝ) ^ (c.depth + 1)) = P ^ 2 by
      rw [hP, ← pow_mul, mul_comm, pow_mul]; norm_num]
    exact cleared
  exact_mod_cast this

/-! The words of a quadratic leaf. -/

private theorem split_abs {c v E : ℤ} (hc : 0 < c) (hE : c * v = E) : c * |v| = |E| := by
  rw [← hE, abs_mul, abs_of_pos hc]

/-- With `0 < h2`, `h2 < 2 ^ 42`, `|h1| < 2 ^ 42`, `0 ≤ s`, `s < 2 ^ 43`,
`3 * X ≤ 4 * h1 ^ 2 * h2 ^ 2` and `12 * h2 * S ≤ 120 * h2 ^ 2 + 12 * h2 * (|h1| * s) + 12 * X`:
`S ≤ 2 ^ 127 - 1`. -/
private theorem cancel_slot {h1 h2 s X S : ℤ} (h2pos : 0 < h2) (h2lt : h2 < 2 ^ 42)
    (h1lt : |h1| < 2 ^ 42) (s0 : 0 ≤ s) (slt : s < 2 ^ 43) (X3 : 3 * X ≤ 4 * h1 ^ 2 * h2 ^ 2)
    (bound : 12 * h2 * S ≤ 120 * h2 ^ 2 + 12 * h2 * (|h1| * s) + 12 * X) :
    S ≤ 2 ^ 127 - 1 := by
  have hh1 : h1 ^ 2 ≤ 2 ^ 84 := by
    rw [← sq_abs]
    have := mul_le_mul h1lt.le h1lt.le (abs_nonneg h1) (by positivity)
    nlinarith
  have hY : h1 ^ 2 * h2 ≤ 2 ^ 126 := by
    have := mul_le_mul hh1 h2lt.le h2pos.le (by positivity)
    linarith
  have hX : 12 * X ≤ h2 * (16 * 2 ^ 126) := by
    have e : 4 * h1 ^ 2 * h2 ^ 2 = 4 * h2 * (h1 ^ 2 * h2) := by ring
    have : 3 * X ≤ 4 * h2 * (h1 ^ 2 * h2) := by linarith
    have := mul_le_mul_of_nonneg_left hY (show (0 : ℤ) ≤ 4 * h2 by positivity)
    linarith
  have hA : 120 * h2 ^ 2 ≤ h2 * (120 * 2 ^ 42) := by nlinarith
  have hB : 12 * h2 * (|h1| * s) ≤ h2 * (12 * (2 ^ 42 * 2 ^ 43)) := by
    have : |h1| * s ≤ 2 ^ 42 * 2 ^ 43 := mul_le_mul h1lt.le slt.le s0 (by positivity)
    nlinarith
  have target : 12 * h2 * S ≤ 12 * h2 * (2 ^ 127 - 1) := by
    have : h2 * (120 * 2 ^ 42) + h2 * (12 * (2 ^ 42 * 2 ^ 43)) + h2 * (16 * 2 ^ 126) ≤
        12 * h2 * (2 ^ 127 - 1) := by nlinarith
    linarith
  exact le_of_mul_le_mul_left target (by positivity)

/-- Under the hypotheses listed in the statement (in particular `|e_0|, |e_1| < 4 h_2` with
`e_0 = 2 h_2 a + h_1 s`, `e_1 = e_0 + 2 h_2`, and `Δ s^2 < 4 h_2^2`), the sums of absolute values
of the three nonzero slots of round two are at most `2 ^ 127 - 1`. -/
private theorem round_two {h0 h1 h2 a s : ℤ} (h2pos : 0 < h2) (h2lt : h2 < 2 ^ 42)
    (h1lt : |h1| < 2 ^ 42) (s0 : 0 ≤ s) (slt : s < 2 ^ 43)
    (D0 : 0 ≤ (4 * h0 * h2 - h1 ^ 2) * s ^ 2) (Dlt : (4 * h0 * h2 - h1 ^ 2) * s ^ 2 < 4 * h2 ^ 2)
    (X3 : 3 * (h1 ^ 2 * s ^ 2) ≤ 4 * h1 ^ 2 * h2 ^ 2)
    (e0 : |2 * h2 * a + h1 * s| < 4 * h2) (e1 : |2 * h2 * (a + 1) + h1 * s| < 4 * h2) :
    |a * (a * h2 + h1 * s)| + |h0 * s ^ 2| ≤ 2 ^ 127 - 1 ∧
      |a * ((a + 1) * h2 + h1 * s)| + |(a + 1) * (a * h2 + h1 * s)| + |h0 * (s ^ 2 * 2)| ≤
        2 ^ 127 - 1 ∧
      |(a + 1) * ((a + 1) * h2 + h1 * s)| + |h0 * s ^ 2| ≤ 2 ^ 127 - 1 := by
  have c4 : (0 : ℤ) < 4 * h2 := by positivity
  have k0a := split_abs c4 (show 4 * h2 * (a * (a * h2 + h1 * s)) =
    (2 * h2 * a + h1 * s) ^ 2 - h1 ^ 2 * s ^ 2 by ring)
  have k0b := split_abs c4 (show 4 * h2 * (h0 * s ^ 2) =
    (4 * h0 * h2 - h1 ^ 2) * s ^ 2 + h1 ^ 2 * s ^ 2 by ring)
  have k1a := split_abs c4 (show 4 * h2 * (a * ((a + 1) * h2 + h1 * s)) =
    (2 * h2 * a + h1 * s) * (2 * h2 * (a + 1) + h1 * s) - 2 * h2 * (h1 * s) - h1 ^ 2 * s ^ 2 by
      ring)
  have k1b := split_abs c4 (show 4 * h2 * ((a + 1) * (a * h2 + h1 * s)) =
    (2 * h2 * a + h1 * s) * (2 * h2 * (a + 1) + h1 * s) + 2 * h2 * (h1 * s) - h1 ^ 2 * s ^ 2 by
      ring)
  have k1c := split_abs c4 (show 4 * h2 * (h0 * (s ^ 2 * 2)) =
    2 * ((4 * h0 * h2 - h1 ^ 2) * s ^ 2 + h1 ^ 2 * s ^ 2) by ring)
  have k2a := split_abs c4 (show 4 * h2 * ((a + 1) * ((a + 1) * h2 + h1 * s)) =
    (2 * h2 * (a + 1) + h1 * s) ^ 2 - h1 ^ 2 * s ^ 2 by ring)
  have hs1 : |h1 * s| = |h1| * s := by rw [abs_mul, abs_of_nonneg s0]
  have hsign : |2 * h2 * (h1 * s)| = 2 * h2 * (|h1| * s) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * h2), hs1]
  have X0 : 0 ≤ h1 ^ 2 * s ^ 2 := by positivity
  have sq0 : (2 * h2 * a + h1 * s) ^ 2 ≤ 16 * h2 ^ 2 := by
    rw [← sq_abs]
    have := mul_le_mul e0.le e0.le (abs_nonneg _) (by positivity)
    nlinarith
  have sq1 : (2 * h2 * (a + 1) + h1 * s) ^ 2 ≤ 16 * h2 ^ 2 := by
    rw [← sq_abs]
    have := mul_le_mul e1.le e1.le (abs_nonneg _) (by positivity)
    nlinarith
  have prod : |(2 * h2 * a + h1 * s) * (2 * h2 * (a + 1) + h1 * s)| ≤ 16 * h2 ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul e0.le e1.le (abs_nonneg _) (by positivity)
    nlinarith
  have three (p q r : ℤ) : |p - q - r| ≤ |p| + |q| + |r| := by
    have := abs_add_three p (-q) (-r)
    rw [abs_neg, abs_neg, show p + -q + -r = p - q - r by ring] at this
    exact this
  have three' (p q r : ℤ) : |p + q - r| ≤ |p| + |q| + |r| := by
    have := abs_add_three p q (-r)
    rw [abs_neg, show p + q + -r = p + q - r by ring] at this
    exact this
  have t4 := three ((2 * h2 * a + h1 * s) * (2 * h2 * (a + 1) + h1 * s)) (2 * h2 * (h1 * s))
    (h1 ^ 2 * s ^ 2)
  have t5 := three' ((2 * h2 * a + h1 * s) * (2 * h2 * (a + 1) + h1 * s)) (2 * h2 * (h1 * s))
    (h1 ^ 2 * s ^ 2)
  rw [hsign, abs_of_nonneg X0] at t4 t5
  generalize 2 * h2 * a + h1 * s = E0 at *
  generalize 2 * h2 * (a + 1) + h1 * s = E1 at *
  generalize h1 ^ 2 * s ^ 2 = X at *
  generalize (4 * h0 * h2 - h1 ^ 2) * s ^ 2 = Dv at *
  have t1 : |E0 ^ 2 - X| ≤ 16 * h2 ^ 2 + X := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg E0, sq_nonneg h2]
  have t2 : |E1 ^ 2 - X| ≤ 16 * h2 ^ 2 + X := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg E1, sq_nonneg h2]
  have t3 : |Dv + X| ≤ 4 * h2 ^ 2 + X := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have t6 : |2 * (Dv + X)| ≤ 8 * h2 ^ 2 + 2 * X := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have nonneg : 0 ≤ h2 * (|h1| * s) := by positivity
  have h2sq := sq_nonneg h2
  refine ⟨cancel_slot h2pos h2lt h1lt s0 slt X3 ?_, cancel_slot h2pos h2lt h1lt s0 slt X3 ?_,
    cancel_slot h2pos h2lt h1lt s0 slt X3 ?_⟩
  · rw [show 12 * h2 * (|a * (a * h2 + h1 * s)| + |h0 * s ^ 2|) =
      3 * (4 * h2 * |a * (a * h2 + h1 * s)|) + 3 * (4 * h2 * |h0 * s ^ 2|) by ring, k0a, k0b]
    linarith
  · rw [show 12 * h2 * (|a * ((a + 1) * h2 + h1 * s)| + |(a + 1) * (a * h2 + h1 * s)| +
        |h0 * (s ^ 2 * 2)|) = 3 * (4 * h2 * |a * ((a + 1) * h2 + h1 * s)|) +
        3 * (4 * h2 * |(a + 1) * (a * h2 + h1 * s)|) + 3 * (4 * h2 * |h0 * (s ^ 2 * 2)|) by ring,
      k1a, k1b, k1c]
    linarith
  · rw [show 12 * h2 * (|(a + 1) * ((a + 1) * h2 + h1 * s)| + |h0 * s ^ 2|) =
      3 * (4 * h2 * |(a + 1) * ((a + 1) * h2 + h1 * s)|) + 3 * (4 * h2 * |h0 * s ^ 2|) by ring,
      k2a, k0b]
    linarith

/-- With `|h 1| < 2 ^ 42`, `h 2 < 2 ^ 42`, `0 < h 2`, `3 ≤ 4 * h 0 * h 2 - h 1 ^ 2`,
`(4 * h 0 * h 2 - h 1 ^ 2) * s ^ 2 < 4 * h 2 ^ 2`, `0 ≤ a`, `a + 1 ≤ s`,
`|2 * h 2 * a + h 1 * s| < 4 * h 2` and `|2 * h 2 * (a + 1) + h 1 * s| < 4 * h 2`:
`LeafFits Fits h 2 a s`. -/
theorem quadratic_leafFits {h : ℕ → ℤ} {a s : ℤ} (h1lt : |h 1| < 2 ^ 42) (h2lt : h 2 < 2 ^ 42)
    (h2pos : 0 < h 2) (disc3 : 3 ≤ 4 * h 0 * h 2 - h 1 ^ 2)
    (cleared : (4 * h 0 * h 2 - h 1 ^ 2) * s ^ 2 < 4 * h 2 ^ 2) (ha : 0 ≤ a) (has : a + 1 ≤ s)
    (e0 : |2 * h 2 * a + h 1 * s| < 4 * h 2) (e1 : |2 * h 2 * (a + 1) + h 1 * s| < 4 * h 2) :
    LeafFits Fits h 2 a s := by
  have s0 : 0 ≤ s := by linarith
  have three : 3 * s ^ 2 ≤ 4 * h 2 ^ 2 := by nlinarith [sq_nonneg s]
  have slt : s < 2 ^ 43 := by nlinarith
  have D0 : 0 ≤ (4 * h 0 * h 2 - h 1 ^ 2) * s ^ 2 := by positivity
  have X3 : 3 * (h 1 ^ 2 * s ^ 2) ≤ 4 * h 1 ^ 2 * h 2 ^ 2 := by nlinarith [sq_nonneg (h 1)]
  obtain ⟨r0, r1, r2⟩ := round_two h2pos h2lt h1lt s0 slt D0 cleared X3 e0 e1
  have ok : ∀ x : ℤ, |x| ≤ 2 ^ 127 - 1 → Fits x := fun x hx => fits_of_abs hx
  have b1 : |h 1 * s| ≤ 2 ^ 85 := by
    rw [abs_mul, abs_of_nonneg s0]
    have := mul_le_mul h1lt.le slt.le s0 (by positivity)
    linarith
  have b2 : |a * h 2| ≤ 2 ^ 85 := by
    rw [abs_mul, abs_of_nonneg ha, abs_of_pos h2pos]
    have := mul_le_mul (show a ≤ 2 ^ 43 by linarith) h2lt.le h2pos.le (by positivity)
    linarith
  have b3 : |(a + 1) * h 2| ≤ 2 ^ 85 := by
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos h2pos]
    have := mul_le_mul (show a + 1 ≤ 2 ^ 43 by linarith) h2lt.le h2pos.le (by positivity)
    linarith
  have b4 : s * s ≤ 2 ^ 86 := by nlinarith
  have A10 : accCoef h 2 a s 1 0 = a * h 2 + h 1 * s := by
    simp [accCoef, stepCoef, prev, powerCoef]
  have A11 : accCoef h 2 a s 1 1 = (a + 1) * h 2 + h 1 * s := by
    simp [accCoef, stepCoef, prev, powerCoef]
  have A1 (k : ℕ) (big : 2 ≤ k) : accCoef h 2 a s 1 k = 0 := accCoef_high h 2 a s (by omega)
  have A0 (k : ℕ) (big : 1 ≤ k) : accCoef h 2 a s 0 k = 0 := accCoef_high h 2 a s (by omega)
  have P (m k : ℕ) (big : m < k) : powerCoef s m k = 0 := by
    rw [powerCoef_eq, Nat.choose_eq_zero_of_lt big]
    simp
  refine ⟨fits_of_abs (by rw [abs_of_nonneg (by linarith)]; linarith), fun m hm => ?_⟩
  interval_cases m
  · refine ⟨stepFits_of_abs ok (Or.inr (P 0 32 (by norm_num))) fun k _ => ?_,
      stepFits_of_abs ok (Or.inr (A0 32 (by norm_num))) fun k _ => ?_⟩
    · rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | big
      · simp [powerCoef, prev, abs_of_nonneg s0]; linarith
      · simp [powerCoef, prev, abs_of_nonneg s0]; linarith
      · simp only [prev, P 0 k (by omega), P 0 (k - 1) (by omega), if_neg (show k ≠ 0 by omega)]
        norm_num
    · rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | big
      · simp [accCoef, powerCoef_eq, prev]
        rw [abs_mul] at b1 b2
        linarith
      · simp [accCoef, powerCoef_eq, prev]
        rw [abs_mul] at b1 b3
        linarith
      · simp only [prev, A0 k (by omega), A0 (k - 1) (by omega), if_neg (show k ≠ 0 by omega),
          P 1 k (by omega)]
        norm_num
  · refine ⟨stepFits_of_abs ok (Or.inr (P 1 32 (by norm_num))) fun k _ => ?_,
      stepFits_of_abs ok (Or.inr (A1 32 (by norm_num))) fun k _ => ?_⟩
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | big
      · simp [powerCoef_eq, prev, abs_of_nonneg s0]; nlinarith
      · simp [powerCoef_eq, prev, abs_of_nonneg s0]; nlinarith
      · simp [powerCoef_eq, prev, abs_of_nonneg s0]; nlinarith
      · simp only [prev, P 1 k (by omega), P 1 (k - 1) (by omega), if_neg (show k ≠ 0 by omega)]
        norm_num
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | big
      · simpa [prev, A10, powerCoef_eq] using r0
      · simpa [prev, A10, A11, powerCoef_eq] using r1
      · simpa [prev, A11, A1 2 le_rfl, powerCoef_eq] using r2
      · simp only [prev, A1 k (by omega), A1 (k - 1) (by omega), if_neg (show k ≠ 0 by omega),
          P 2 k (by omega)]
        norm_num

/-! The greedy tiling. -/

private theorem rejected_bounds {h : ℕ → ℤ} (height : ∀ i ≤ 2, |h i| < 2 ^ 42)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly h 2).eval u) {c : Leaf}
    (hc : c ∈ Rejected 2 (realPoly h 2)) :
    c.depth ≤ 41 ∧ |h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1)| < 2 * h 2 := by
  obtain ⟨h2pos, discPos, ineq⟩ := quadratic_rejected hpos hc
  have disc3 := disc_ge_three discPos
  have h2lt : h 2 < 2 ^ 42 := lt_of_le_of_lt (le_abs_self _) (height 2 le_rfl)
  have p4 : (0 : ℤ) < 4 ^ (c.depth + 1) := by positivity
  have sq0 := sq_nonneg (h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1))
  constructor
  · by_contra deep
    have : (4 : ℤ) ^ 43 ≤ 4 ^ (c.depth + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · have small : (h 1 * 2 ^ (c.depth + 1) + 2 * h 2 * (2 * c.index + 1)) ^ 2 < (2 * h 2) ^ 2 := by
      nlinarith
    exact abs_lt_of_sq_lt_sq' small (by positivity) |> abs_lt.mpr

/-- With `∀ i ≤ 2, |h i| < 2 ^ 42` and `realPoly h 2` positive on `[0, 1]`: the greedy tiling
`tiling 2 (realPoly h 2)` is a dyadic tiling of at most 43 leaves, and every leaf has depth at
most 42, index below `2 ^ depth`, `LeafFits Fits h 2 index (2 ^ depth)` and
`ControlsPass (accCoef h 2 index (2 ^ depth) 2) 2`. -/
theorem quadratic_greedy {h : ℕ → ℤ} (height : ∀ i ≤ 2, |h i| < 2 ^ 42)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (realPoly h 2).eval u) :
    DyadicTiling (tiling 2 (realPoly h 2)) ∧ (tiling 2 (realPoly h 2)).length ≤ 43 ∧
      ∀ l ∈ tiling 2 (realPoly h 2), l.depth ≤ 42 ∧ l.index < 2 ^ l.depth ∧
        LeafFits Fits h 2 l.index (2 ^ l.depth) ∧
          ControlsPass (accCoef h 2 l.index (2 ^ l.depth) 2) 2 := by
  have hdeg := realPoly_natDegree h 2
  have hfin := rejected_finite hdeg hpos
  obtain ⟨ht, hacc, hlen, -, -⟩ := greedy_tiling hdeg hfin
  -- at most one rejected cell per depth, all of depth at most 41
  have count : (Rejected 2 (realPoly h 2)).ncard ≤ 42 := by
    have maps : ∀ c ∈ Rejected 2 (realPoly h 2), c.depth ∈ (Finset.range 42 : Set ℕ) := by
      intro c hc
      simp only [Finset.coe_range, Set.mem_Iio]
      have := (rejected_bounds height hpos hc).1
      omega
    have inj : Set.InjOn Leaf.depth (Rejected 2 (realPoly h 2)) := by
      intro c hc c' hc' same
      have b := (rejected_bounds height hpos hc).2
      have b' := (rejected_bounds height hpos hc').2
      rw [same] at b
      have h2pos := (quadratic_rejected hpos hc).1
      obtain ⟨b1, b2⟩ := abs_lt.mp b
      obtain ⟨b1', b2'⟩ := abs_lt.mp b'
      have key : (h 1 * 2 ^ (c'.depth + 1) + 2 * h 2 * (2 * c.index + 1)) -
          (h 1 * 2 ^ (c'.depth + 1) + 2 * h 2 * (2 * c'.index + 1)) =
          4 * h 2 * ((c.index : ℤ) - c'.index) := by ring
      generalize hd : (c.index : ℤ) - c'.index = d at key
      have up : 4 * h 2 * d < 4 * h 2 * 1 := by linarith
      have down : 4 * h 2 * (-1) < 4 * h 2 * d := by linarith
      have d1 := lt_of_mul_lt_mul_left up (by positivity)
      have d2 := lt_of_mul_lt_mul_left down (by positivity)
      have : c.index = c'.index := by
        have : (c.index : ℤ) - c'.index = 0 := by omega
        omega
      exact leaf_eq same this
    have := Set.ncard_le_ncard_of_injOn Leaf.depth maps inj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this
  refine ⟨ht, by omega, fun l hl => ?_⟩
  have valid := tiling_valid ht l hl
  have pass : ControlsPass (accCoef h 2 l.index (2 ^ l.depth) 2) 2 :=
    (controlsPass_iff h (by norm_num) l.depth l.index).2 (hacc l hl)
  rcases Nat.eq_zero_or_pos l.depth with zero | positive
  · -- the root
    have index0 : l.index = 0 := by rw [zero, pow_zero] at valid; omega
    refine ⟨by omega, valid, ?_, pass⟩
    rw [zero, index0]
    refine leafFits_of_majorant (B := 2 ^ 127 - 1) (fun x hx => fits_of_abs hx) (H := 2 ^ 42)
      (by norm_num) (by norm_num) (fun j hj => (height j hj).le) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold leafMajorant
    norm_num
  · -- the parent is rejected
    have parent : (⟨l.depth - 1, l.index / 2⟩ : Leaf) ∈ Rejected 2 (realPoly h 2) := by
      have mem : l ∈ build (Rejected 2 (realPoly h 2)) (Rejected 2 (realPoly h 2)).ncard root := hl
      refine build_ancestors mem _ (below_root_iff.mpr ?_) ⟨by simp, ?_⟩ ?_
      · simp only
        rw [show 2 ^ l.depth = 2 * 2 ^ (l.depth - 1) by
          rw [← pow_succ']; congr 1; omega] at valid
        omega
      · simp only [show l.depth - (l.depth - 1) = 1 by omega, pow_one]
      · intro same
        have := congrArg Leaf.depth same
        simp at this
        omega
    obtain ⟨h2pos, discPos, ineq⟩ := quadratic_rejected hpos parent
    obtain ⟨depthLe, near⟩ := rejected_bounds height hpos parent
    simp only [show l.depth - 1 + 1 = l.depth by omega] at ineq near
    refine ⟨by simp at depthLe; omega, valid, ?_, pass⟩
    have h2lt : h 2 < 2 ^ 42 := lt_of_le_of_lt (le_abs_self _) (height 2 le_rfl)
    have four : (4 : ℤ) ^ l.depth = (2 ^ l.depth) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [four] at ineq
    have cleared : (4 * h 0 * h 2 - h 1 ^ 2) * (2 ^ l.depth) ^ 2 < 4 * h 2 ^ 2 := by
      nlinarith [sq_nonneg (h 1 * 2 ^ l.depth + 2 * h 2 * (2 * ((l.index / 2 : ℕ) : ℤ) + 1))]
    have split : (l.index : ℤ) = 2 * ((l.index / 2 : ℕ) : ℤ) ∨
        (l.index : ℤ) = 2 * ((l.index / 2 : ℕ) : ℤ) + 1 := by omega
    have e0 : |2 * h 2 * l.index + h 1 * 2 ^ l.depth| < 4 * h 2 := by
      rw [abs_lt] at near ⊢
      rcases split with e | e <;> rw [e] <;> constructor <;> nlinarith [near.1, near.2]
    have e1 : |2 * h 2 * (l.index + 1) + h 1 * 2 ^ l.depth| < 4 * h 2 := by
      rw [abs_lt] at near ⊢
      rcases split with e | e <;> rw [e] <;> constructor <;> nlinarith [near.1, near.2]
    exact quadratic_leafFits (lt_of_le_of_lt (le_refl _) (height 1 (by norm_num))) h2lt h2pos
      (disc_ge_three discPos) cleared (by positivity)
      (by have : (l.index : ℤ) < 2 ^ l.depth := by exact_mod_cast valid
          linarith) e0 e1

end Navier.UnitSignCapture.Capacity
