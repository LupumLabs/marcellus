import Navier.Semantics.UnitSign.Curvature
import Navier.Semantics.UnitSign.DepthLower.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Linear certificate size at coefficient height one.

`P_d = G + X^d`, `G = (1 - X + X^2)(1 - X^2 - X^3)^2 = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8`,
`d ≥ 9`: coefficients in `{-1, 0, 1}`, degree `d`, positive on `[0, 1]` (`heightOne_family`).
At the root `α ∈ (2/3, 4/5)` of `q = 1 - X^2 - X^3`, `P(α) = α^d` and
`P''(α) ≥ 2 h(α) q'(α)^2 ≥ 1`, `h = 1 - X + X^2`. The integer
`2^(3D) q(n / 2^D) = 2^(3D) - n^2 2^D - n^3` is never `0`: it is odd, or `n` is even and it is
eight times the same expression at `n / 2` and `D - 1`. And
`q(e) = -(e - α)(e + α + e^2 + e α + α^2)` with the second factor at most `5` on `[0, 1]`, so
`α` is at distance at least `2^(-3D) / 5` from `2^(-D) ℤ` (`root_grid_gap`). By the depth bound, every leaf
of depth `D` holding `α` and accepted at a formal degree in `[d, R]` has
`1 ≤ 25 R (R - 1) 2^(6D) α^d` (`heightOne_leaf_root`), so
`5^d < 25 R (R - 1) 64^D 4^d` (`heightOne_leaf`) and the tiling has more than
`(d log₂ (5/4) - 2 log₂ R - log₂ 25) / 6 + 1` leaves (`heightOne_leaves_log`), at formal degrees
chosen per leaf in `[d, R]`; on `Positive`-shape certificates (`heightOne_certificate`). The
coefficient in the leaf bound is `log₂ (5/4) / 6 ≈ 0.054`. `positiveShape_pass` shows that a
`Positive`-shape certificate tests a positive multiple of its input. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Curvature

set_option autoImplicit false

noncomputable section

namespace LowerFamilies

/-- The cubic `1 - X^2 - X^3` has no zero on the dyadic grid: the integer
`2^(3D) - n^2 2^D - n^3 = 2^(3D) q(n / 2^D)` is odd, or `n` is even and it is eight times the
same expression at `n / 2` and `D - 1`; by induction it is never `0`. -/
theorem cubic_grid_ne_zero (D : ℕ) (n : ℤ) : (2 : ℤ) ^ (3 * D) - n ^ 2 * 2 ^ D - n ^ 3 ≠ 0 := by
  induction D generalizing n with
  | zero =>
    have h : Even (n * (n + 1)) := Int.even_mul_succ_self n
    have e : (2 : ℤ) ^ (3 * 0) - n ^ 2 * 2 ^ 0 - n ^ 3 = 1 - n * (n * (n + 1)) := by ring
    rw [e]
    intro h0
    have : Even (n * (n * (n + 1))) := h.mul_left n
    obtain ⟨k, hk⟩ := this
    omega
  | succ D ih =>
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have e : (2 : ℤ) ^ (3 * (D + 1)) - (m + m) ^ 2 * 2 ^ (D + 1) - (m + m) ^ 3 =
          8 * (2 ^ (3 * D) - m ^ 2 * 2 ^ D - m ^ 3) := by ring
      rw [e]
      exact mul_ne_zero (by norm_num) (ih m)
    · have e : (2 : ℤ) ^ (3 * (D + 1)) - (2 * m + 1) ^ 2 * 2 ^ (D + 1) - (2 * m + 1) ^ 3 =
          2 * (2 ^ (3 * D + 2) - (2 * m + 1) ^ 2 * 2 ^ D - 4 * m ^ 3 - 6 * m ^ 2 - 3 * m) - 1 := by
        ring
      rw [e]
      omega

/-- The real cubic `q = 1 - X^2 - X^3` at a dyadic point: `|q(n / 2^D)| ≥ 2^(-3D)`. -/
theorem cubic_grid_abs (D : ℕ) (n : ℤ) :
    1 / (2 : ℝ) ^ (3 * D) ≤ |1 - ((n : ℝ) / 2 ^ D) ^ 2 - ((n : ℝ) / 2 ^ D) ^ 3| := by
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have hz := cubic_grid_ne_zero D n
  have hz1 : (1 : ℝ) ≤ |(((2 : ℤ) ^ (3 * D) - n ^ 2 * 2 ^ D - n ^ 3 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have e : 1 - ((n : ℝ) / 2 ^ D) ^ 2 - ((n : ℝ) / 2 ^ D) ^ 3 =
      (((2 : ℤ) ^ (3 * D) - n ^ 2 * 2 ^ D - n ^ 3 : ℤ) : ℝ) / 2 ^ (3 * D) := by
    push_cast
    rw [show (2 : ℝ) ^ (3 * D) = (2 ^ D) ^ 3 by rw [← pow_mul, mul_comm]]
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (3 * D))]
  exact div_le_div_of_nonneg_right hz1 (by positivity)

/-- The root `α` of `1 - X^2 - X^3` in `(2/3, 4/5)` lies at distance at least `2^(-3D) / 5`
from every point of `2^(-D) ℤ`: `q(e) = -(e - α)(e + α + e^2 + e α + α^2)` and the second factor
is at most `5` on `[0, 1]`; points outside `[0, 1]` are farther than `1/5`. -/
theorem root_grid_gap {α : ℝ} (hα : α ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5))
    (hq : 1 - α ^ 2 - α ^ 3 = 0) (D : ℕ) (n : ℤ) :
    1 / (5 * (2 : ℝ) ^ (3 * D)) ≤ |α - n / 2 ^ D| := by
  set e : ℝ := n / 2 ^ D
  have hD : (1 : ℝ) ≤ 2 ^ (3 * D) := one_le_pow₀ (by norm_num)
  have hsmall : 1 / (5 * (2 : ℝ) ^ (3 * D)) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases he : e ∈ Set.Icc (0 : ℝ) 1
  · have hfac : 1 - e ^ 2 - e ^ 3 = (α - e) * (e + α + e ^ 2 + e * α + α ^ 2) := by
      linear_combination hq
    have hb : 0 ≤ e + α + e ^ 2 + e * α + α ^ 2 := by
      have := he.1
      have := hα.1
      positivity
    have hb5 : e + α + e ^ 2 + e * α + α ^ 2 ≤ 5 := by
      have h1 := he.2
      have h0 := he.1
      have := hα.2
      have := hα.1
      nlinarith
    have hg := cubic_grid_abs D n
    rw [hfac, abs_mul, abs_of_nonneg hb] at hg
    have h5 : 1 / (2 : ℝ) ^ (3 * D) ≤ |α - e| * 5 :=
      hg.trans (mul_le_mul_of_nonneg_left hb5 (abs_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h5
    linarith
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at he
    refine hsmall.trans ?_
    rcases he with he | he
    · rw [abs_of_pos (by linarith [hα.1])]
      linarith [hα.1]
    · rw [abs_of_neg (by linarith [hα.2])]
      linarith [hα.2]

/-- Second derivative of `h q^2` is `2 h q'^2` plus a multiple of `q`. -/
theorem second_mul_sq (h q : ℝ[X]) :
    derivative (derivative (h * q ^ 2)) =
      2 * h * derivative q ^ 2 + q * (derivative (derivative h) * q +
        4 * derivative h * derivative q + 2 * h * derivative (derivative q)) := by
  simp only [pow_two, derivative_mul, derivative_add]
  ring

/-- `X^d` has nonnegative second derivative on `[0, ∞)`. -/
theorem second_X_pow_nonneg (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (derivative (derivative (X ^ d : ℝ[X]))).eval u := by
  simp only [derivative_X_pow, derivative_C_mul, eval_mul, eval_C, eval_pow, eval_X]
  positivity

/-- `G = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8 = (1 - X + X^2)(1 - X^2 - X^3)^2`. -/
theorem heightOne_factor :
    (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 : ℝ[X]) =
      (1 - X + X ^ 2) * (1 - X ^ 2 - X ^ 3) ^ 2 := by
  ring

/-- The real root of `1 - X^2 - X^3` in `(2/3, 4/5)`. -/
theorem heightOne_root : ∃ α : ℝ, α ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5) ∧ 1 - α ^ 2 - α ^ 3 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => 1 - x ^ 2 - x ^ 3) (Set.Icc (2 / 3) (4 / 5)) := by
    fun_prop
  obtain ⟨α, hα, he⟩ := intermediate_value_Ioo' (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  exact ⟨α, hα, he⟩

theorem heightOne_value (d : ℕ) {α : ℝ} (hq : 1 - α ^ 2 - α ^ 3 = 0) :
    (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]).eval α = α ^ d := by
  rw [heightOne_factor]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  rw [hq]
  ring

theorem heightOne_second (d : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5))
    (hq : 1 - α ^ 2 - α ^ 3 = 0) :
    1 ≤ (derivative (derivative
      (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]))).eval α := by
  have hq1 : derivative (1 - X ^ 2 - X ^ 3 : ℝ[X]) = -(C 2 * X) - C 3 * X ^ 2 := by
    simp only [derivative_sub, derivative_one, derivative_X_pow, zero_sub]
    norm_num
  have hX := second_X_pow_nonneg d (by linarith [hα.1] : (0 : ℝ) ≤ α)
  rw [heightOne_factor, derivative_add, derivative_add, eval_add, second_mul_sq, hq1]
  simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_one, eval_X, eval_pow,
    eval_ofNat]
  rw [hq, zero_mul, add_zero]
  have h1 := hα.1
  have hh : 3 / 4 ≤ 1 - α + α ^ 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
  have hd : 16 / 9 ≤ (-(2 * α) - 3 * α ^ 2) ^ 2 := by nlinarith
  nlinarith

/-- The cofactor of a valid `Positive`-shape certificate is a positive multiple of the input. -/
theorem positiveShape_cofactor {c : Certificate} {p : ℚ[X]} (hc : c.Valid p)
    (hs : c.PositiveShape) : ∃ q : ℚ, 0 < q ∧ c.cofactor = C q * p := by
  obtain ⟨ha, hb, hd, hne⟩ := hs
  have hsC : c.square = C (c.square.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have hs0 : c.square.coeff 0 ≠ 0 := by
    intro h0
    apply hne
    rw [hsC, h0, C_0]
  have hf := hc.factor
  rw [ha, hb, pow_zero, pow_zero, one_mul, one_mul, hsC, ← C_pow] at hf
  set k := c.square.coeff 0 ^ 2
  have hk : 0 < k := by positivity
  have hcof : c.cofactor = C (c.scale / k) * p := by
    have : C k * c.cofactor = C k * (C (c.scale / k) * p) := by
      rw [← hf, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hk.ne']
    exact mul_left_cancel₀ (by simpa using hk.ne') this
  exact ⟨c.scale / k, div_pos hc.scale_pos hk, hcof⟩

/-- A valid `Positive`-shape certificate tests a positive multiple of its input: every leaf
passes for the input itself at the certificate's formal degree. -/
theorem positiveShape_pass {c : Certificate} {p : ℚ[X]} (hc : c.Valid p)
    (hs : c.PositiveShape) :
    (p.map (algebraMap ℚ ℝ)).natDegree ≤ c.degree ∧
      ∀ l ∈ c.leaves, LeafPositive c.degree (p.map (algebraMap ℚ ℝ)) l := by
  obtain ⟨q, hq, hcof⟩ := positiveShape_cofactor hc hs
  refine ⟨?_, fun l hl => ?_⟩
  · rw [natDegree_map]
    have := hc.degree_le
    rwa [hcof, natDegree_C_mul hq.ne'] at this
  · have h := hc.leaves_pass l hl
    rw [hcof, Polynomial.map_mul, map_C] at h
    have hq' : (0 : ℝ) < algebraMap ℚ ℝ q := by
      rw [eq_ratCast]
      exact_mod_cast hq
    exact (DepthLower.passes_C_mul_iff hq' _ _ _).mp h

end LowerFamilies

open LowerFamilies

/-- W4, root form. Let `P = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^d` and `α ∈ (2/3, 4/5)` the
root of `1 - X^2 - X^3`. Every dyadic tiling whose leaves pass for `P` at formal degrees chosen
per leaf in `[natDegree P, R]` has a leaf of depth `D` holding `α` with
`1 ≤ 25 R (R - 1) 2^(6D) α^d`, and at least `D + 1` leaves. -/
theorem heightOne_leaf_root {d R : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5))
    (hq : 1 - α ^ 2 - α ^ 3 = 0) {leaves : List Leaf} (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N,
      (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]).natDegree ≤ N ∧ N ≤ R ∧
        LeafPositive N (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d) l) :
    ∃ l ∈ leaves, α ∈ Set.Icc l.low l.high ∧
      1 ≤ 25 * (R * (R - 1)) * 2 ^ (6 * l.depth) * α ^ d ∧ l.depth + 1 ≤ leaves.length := by
  obtain ⟨l, hl, hx⟩ := ht.covers α ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨N, hN, hNR, hpass⟩ := hacc l hl
  refine ⟨l, hl, hx, ?_, tiling_depth_succ_le_length ht hl⟩
  set D := l.depth
  have hg : (0 : ℝ) < 1 / (5 * 2 ^ (3 * D)) := by positivity
  have key := curvature_grid hN hpass.1 hg hx (root_grid_gap hα hq D)
  rw [heightOne_value d hq] at key
  have h1 := heightOne_second d hα hq
  rw [abs_of_nonneg (by linarith)] at key
  have hmono := degree_factor_mono hNR
  have hαd : 0 ≤ α ^ d := pow_nonneg (by linarith [hα.1]) d
  have hsq : (1 / (5 * (2 : ℝ) ^ (3 * D))) ^ 2 * (25 * 2 ^ (6 * D)) = 1 := by
    rw [show (2 : ℝ) ^ (6 * D) = (2 ^ (3 * D)) ^ 2 by rw [← pow_mul]; ring_nf]
    field_simp
    ring
  have hg2 : 0 ≤ (1 / (5 * (2 : ℝ) ^ (3 * D))) ^ 2 := sq_nonneg _
  have step : (1 / (5 * (2 : ℝ) ^ (3 * D))) ^ 2 ≤ R * (R - 1) * α ^ d := by
    calc
      _ ≤ (derivative (derivative
          (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]))).eval α *
            (1 / (5 * (2 : ℝ) ^ (3 * D))) ^ 2 := le_mul_of_one_le_left hg2 h1
      _ ≤ N * (N - 1) * α ^ d := key
      _ ≤ R * (R - 1) * α ^ d := mul_le_mul_of_nonneg_right hmono hαd
  have h25 : (0 : ℝ) ≤ 25 * 2 ^ (6 * D) := by positivity
  calc
    (1 : ℝ) = (1 / (5 * (2 : ℝ) ^ (3 * D))) ^ 2 * (25 * 2 ^ (6 * D)) := hsq.symm
    _ ≤ R * (R - 1) * α ^ d * (25 * 2 ^ (6 * D)) := mul_le_mul_of_nonneg_right step h25
    _ = _ := by ring

namespace LowerFamilies

theorem heightOne_natDegree_real {d : ℕ} (hd : 9 ≤ d) :
    (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]).natDegree = d := by
  have h8 : (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 : ℝ[X]).natDegree ≤ 8 := by
    compute_degree
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]

/-- From `1 ≤ 25 R (R - 1) 2^(6D) α^d` with `α < 4/5` to integers. -/
theorem heightOne_integer {d R D : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) {α : ℝ}
    (hα : α ∈ Set.Ioo (2 / 3 : ℝ) (4 / 5))
    (h : 1 ≤ 25 * ((R : ℝ) * (R - 1)) * 2 ^ (6 * D) * α ^ d) :
    5 ^ d < 25 * (R * (R - 1)) * 64 ^ D * 4 ^ d := by
  have hR1 : (0 : ℝ) ≤ (R : ℝ) - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hlt : α ^ d < (4 / 5) ^ d := pow_lt_pow_left₀ hα.2 (by linarith [hα.1]) (by omega)
  have hK : 0 ≤ 25 * ((R : ℝ) * (R - 1)) * 2 ^ (6 * D) := by positivity
  have hKpos : 0 < 25 * ((R : ℝ) * (R - 1)) * 2 ^ (6 * D) := by
    rcases eq_or_lt_of_le hK with h0 | h0
    · rw [← h0, zero_mul] at h
      norm_num at h
    · exact h0
  have h1 : 1 < 25 * ((R : ℝ) * (R - 1)) * 2 ^ (6 * D) * (4 / 5) ^ d :=
    lt_of_le_of_lt h (mul_lt_mul_of_pos_left hlt hKpos)
  have h5 : (0 : ℝ) < 5 ^ d := by positivity
  have h2 : (5 : ℝ) ^ d < 25 * ((R : ℝ) * (R - 1)) * 64 ^ D * 4 ^ d := by
    have e : 25 * ((R : ℝ) * (R - 1)) * 2 ^ (6 * D) * (4 / 5) ^ d * 5 ^ d =
        25 * ((R : ℝ) * (R - 1)) * 64 ^ D * 4 ^ d := by
      rw [pow_mul, div_pow]
      field_simp
      norm_num
    have := mul_lt_mul_of_pos_right h1 h5
    rw [one_mul, e] at this
    exact this
  have : ((5 ^ d : ℕ) : ℝ) < ((25 * (R * (R - 1)) * 64 ^ D * 4 ^ d : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hR]
    exact h2
  exact_mod_cast this

end LowerFamilies

/-- W4, integer form. For `d ≥ 9` and every dyadic tiling whose leaves pass for
`P = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^d` at formal degrees chosen per leaf in
`[d, R]`: some leaf of depth `D` has `5^d < 25 R (R - 1) 64^D 4^d`, and the tiling has at least
`D + 1` leaves. -/
theorem heightOne_leaf {d R : ℕ} (hd : 9 ≤ d) {leaves : List Leaf} (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N, d ≤ N ∧ N ≤ R ∧
      LeafPositive N (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d) l) :
    ∃ l ∈ leaves, 5 ^ d < 25 * (R * (R - 1)) * 64 ^ l.depth * 4 ^ d ∧
      l.depth + 1 ≤ leaves.length := by
  obtain ⟨α, hα, hq⟩ := heightOne_root
  have hacc' : ∀ l ∈ leaves, ∃ N,
      (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]).natDegree ≤ N ∧ N ≤ R ∧
        LeafPositive N (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d) l := by
    intro l hl
    obtain ⟨N, hN, hNR, hp⟩ := hacc l hl
    exact ⟨N, (heightOne_natDegree_real hd).le.trans hN, hNR, hp⟩
  obtain ⟨l, hl, -, h1, hlen⟩ := heightOne_leaf_root hα hq ht hacc'
  obtain ⟨N, hN, hNR, -⟩ := hacc l hl
  exact ⟨l, hl, heightOne_integer (by omega) (by omega) hα h1, hlen⟩

/-- W4, logarithmic form: under the same hypotheses the tiling has more than
`(d log₂ (5/4) - 2 log₂ R - log₂ 25) / 6 + 1` leaves. -/
theorem heightOne_leaves_log {d R : ℕ} (hd : 9 ≤ d) {leaves : List Leaf}
    (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N, d ≤ N ∧ N ≤ R ∧
      LeafPositive N (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d) l) :
    (d * Real.logb 2 (5 / 4) - 2 * Real.logb 2 R - Real.logb 2 25) / 6 + 1 <
      leaves.length := by
  obtain ⟨l, hl, hlt, hlen⟩ := heightOne_leaf hd ht hacc
  obtain ⟨N, hN, hNR, -⟩ := hacc l hl
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR' : (0 : ℝ) < R := by linarith
  have hreal : (5 : ℝ) ^ d < 25 * ((R : ℝ) * (R - 1)) * 64 ^ l.depth * 4 ^ d := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hlt
    push_cast [Nat.cast_sub (by omega : 1 ≤ R)] at h
    exact h
  have hsq : 25 * ((R : ℝ) * (R - 1)) * 64 ^ l.depth * 4 ^ d ≤
      25 * (R : ℝ) ^ 2 * 64 ^ l.depth * 4 ^ d := by
    have : (R : ℝ) * (R - 1) ≤ R ^ 2 := by nlinarith
    gcongr
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  have hfrac : ((5 : ℝ) / 4) ^ d < 25 * R ^ 2 * 2 ^ (6 * l.depth) := by
    rw [div_pow, div_lt_iff₀ h4, pow_mul]
    norm_num
    linarith
  have := Real.logb_lt_logb (b := 2) one_lt_two (by positivity) hfrac
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two] at this
  have hlen' : (l.depth : ℝ) + 1 ≤ leaves.length := by exact_mod_cast hlen
  push_cast at this
  linarith

/-- W4, the family. For `d ≥ 9`, `P = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^d` over `ℤ` has
every coefficient in `{-1, 0, 1}`, degree `d`, and is positive on `[0, 1]`; over `ℝ` it is
`(1 - X + X^2)(1 - X^2 - X^3)^2 + X^d`. -/
theorem heightOne_family {d : ℕ} (hd : 9 ≤ d) :
    (∀ i, |(1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℤ[X]).coeff i| ≤ 1) ∧
      (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℤ[X]).natDegree = d ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < aeval u (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℤ[X])) ∧
      (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℝ[X]) =
        (1 - X + X ^ 2) * (1 - X ^ 2 - X ^ 3) ^ 2 + X ^ d := by
  refine ⟨fun i => ?_, ?_, fun u hu => ?_, by rw [heightOne_factor]⟩
  · simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    by_cases h0 : i = 0
    · subst h0; simp [show ¬ (0 = d) by omega]
    by_cases h1 : i = 1
    · subst h1; simp [show ¬ (1 = d) by omega]
    by_cases h2 : i = 2
    · subst h2; simp [show ¬ (2 = d) by omega]
    by_cases h4 : i = 4
    · subst h4; simp [show ¬ (4 = d) by omega]
    by_cases h5 : i = 5
    · subst h5; simp [show ¬ (5 = d) by omega]
    by_cases h7 : i = 7
    · subst h7; simp [show ¬ (7 = d) by omega]
    by_cases h8 : i = 8
    · subst h8; simp [show ¬ (8 = d) by omega]
    split_ifs <;> simp_all
  · have h8 : (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 : ℤ[X]).natDegree ≤ 8 := by
      compute_degree
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  · have e : aeval u (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℤ[X]) =
        (1 - u + u ^ 2) * (1 - u ^ 2 - u ^ 3) ^ 2 + u ^ d := by
      simp only [map_add, map_sub, map_one, map_pow, aeval_X]
      ring
    rw [e]
    have hh : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      simp [show d ≠ 0 by omega]
    · have := pow_pos h0 d
      positivity

/-- W4 on certificates: for `d ≥ 9`, every valid `Positive`-shape certificate of the rational
`P = 1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^d` with formal degree at most `R` has more than
`(d log₂ (5/4) - 2 log₂ R - log₂ 25) / 6 + 1` leaves, and a leaf of depth `D` with
`5^d < 25 R (R - 1) 64^D 4^d`. Linear in `d` at coefficient height one for every polynomial
cap on the formal degree. -/
theorem heightOne_certificate {d R : ℕ} (hd : 9 ≤ d) {c : Certificate}
    (hc : c.Valid (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d))
    (hs : c.PositiveShape) (hR : c.degree ≤ R) :
    (∃ l ∈ c.leaves, 5 ^ d < 25 * (R * (R - 1)) * 64 ^ l.depth * 4 ^ d ∧
        l.depth + 1 ≤ c.leaves.length) ∧
      (d * Real.logb 2 (5 / 4) - 2 * Real.logb 2 R - Real.logb 2 25) / 6 + 1 <
        c.leaves.length := by
  obtain ⟨hdeg, hpass⟩ := positiveShape_pass hc hs
  have hmap : ((1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d : ℚ[X]).map
      (algebraMap ℚ ℝ)) = 1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d := by
    simp
  rw [hmap, heightOne_natDegree_real hd] at hdeg
  rw [hmap] at hpass
  have hacc : ∀ l ∈ c.leaves, ∃ N, d ≤ N ∧ N ≤ R ∧
      LeafPositive N (1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ d) l :=
    fun l hl => ⟨c.degree, hdeg, hR, hpass l hl⟩
  exact ⟨heightOne_leaf hd hc.tiling hacc, heightOne_leaves_log hd hc.tiling hacc⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.heightOne_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.heightOne_family

/-- info: 'Navier.Semantics.UnitSign.heightOne_leaf_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.heightOne_leaf_root

/-- info: 'Navier.Semantics.UnitSign.heightOne_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.heightOne_leaf

/-- info: 'Navier.Semantics.UnitSign.heightOne_leaves_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.heightOne_leaves_log

/-- info: 'Navier.Semantics.UnitSign.heightOne_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.heightOne_certificate

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.root_grid_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.root_grid_gap

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.positiveShape_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.positiveShape_pass
