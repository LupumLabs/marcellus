import Navier.Semantics.UnitSign.Lens.Sector
import Navier.Semantics.UnitSign.OneCircle
import Navier.Semantics.UnitSign.Greedy
import Mathlib.Analysis.Real.Pi.Bounds

/-! Lens rejection (report section 2.1). Let `natDegree p ≤ N` and `w = b - a`. On `[a, b]` the
ray transform `F(T) = ∑ C(N, k) b_k T^k` of the degree-`N` Bernstein coefficients equals
`(1 + T)^N p(a + w T / (1 + T))` for real `T ≠ -1` (`OneCircle.ray_eval`); clearing denominators
gives the polynomial identity `F(T) = ∑_i p_i (a (1 + T) + w T)^i (1 + T)^(N - i)`
(`Lens.ray_eq_sum`), valid at every `T`. At the complex point `V = (z - a) / (b - z)`, `z ≠ b`, it
gives `F(V) = (w / (b - z))^N p(z)` (`Lens.ray_aeval`). A passing cell has `F` with nonnegative
coefficients and `F(0) = p(a) > 0`, so by the sector lemma no root `z ≠ b` of `p` has
`|arg V| < π / N`: a root in that lens forces rejection. A root at an end is in the lens
(`V = 0`, also for `z = b` by the convention `x / 0 = 0`) and is rejected by the end test.

At formal degree `2` the lens is the open diameter disc, off the two ends; with
`passes_two_iff_disc_free` this restates the exact degree-two test. -/

namespace Navier.Semantics.UnitSign

open Polynomial Complex Finset OneCircle

set_option autoImplicit false

noncomputable section

namespace Lens

/-- The ray transform as an explicit polynomial in `T`. -/
theorem ray_eq_sum {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (l w : ℝ) :
    ray N p l w = ∑ i ∈ range (N + 1),
      C (p.coeff i) * (C l * (1 + X) + C w * X) ^ i * (1 + X) ^ (N - i) := by
  refine ray_eq hN fun T hT => ?_
  have hT' : 1 + T ≠ 0 := by linarith
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN), mul_sum, eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
  have hpow : (1 + T) ^ N = (1 + T) ^ i * (1 + T) ^ (N - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  have hlin : l * (1 + T) + w * T = (1 + T) * (l + w * (T / (1 + T))) := by
    field_simp
  rw [hpow, hlin, mul_pow]
  ring

/-- Complex evaluation of the ray at the cell coordinate of `z`. -/
theorem ray_aeval {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (l w : ℝ) {z : ℂ}
    (hz : (l : ℂ) + w - z ≠ 0) :
    aeval ((z - l) / (l + w - z)) (ray N p l w) = (w / (l + w - z)) ^ N * aeval z p := by
  set V := (z - l) / ((l : ℂ) + w - z)
  set ρ := (w : ℂ) / ((l : ℂ) + w - z)
  have h1 : 1 + V = ρ := by
    simp only [V, ρ]
    field_simp
    ring
  have h2 : (l : ℂ) * (1 + V) + w * V = ρ * z := by
    simp only [V, ρ]
    field_simp
    ring
  rw [ray_eq_sum hN, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hN), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, Complex.real_smul,
    Complex.coe_algebraMap]
  rw [h2, h1, mul_pow, show ρ ^ N = ρ ^ i * ρ ^ (N - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
  ring

theorem ray_coeff_eq {N : ℕ} (p : ℝ[X]) (l w : ℝ) (n : ℕ) :
    (ray N p l w).coeff n =
      if h : n ≤ N then N.choose n * restricted N p l w ⟨n, Nat.lt_succ_of_le h⟩ else 0 := by
  split_ifs with h
  · exact ray_coeff N p l w ⟨n, Nat.lt_succ_of_le h⟩
  · rw [ray, finsetSum_coeff]
    refine sum_eq_zero fun k _ => ?_
    rw [coeff_C_mul_X_pow, if_neg]
    have := k.isLt
    omega

theorem ray_natDegree (N : ℕ) (p : ℝ[X]) (l w : ℝ) : (ray N p l w).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [ray_coeff_eq, dif_neg (by omega)]

/-- On a passing cell the ray has nonnegative coefficients and positive constant term. -/
theorem ray_signs {N : ℕ} {p : ℝ[X]} {l w : ℝ} (h : Passes N p l w) :
    (∀ n, 0 ≤ (ray N p l w).coeff n) ∧ 0 < (ray N p l w).coeff 0 := by
  constructor
  · intro n
    rw [ray_coeff_eq]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (h.1 _)
    · exact le_rfl
  · rw [ray_coeff_eq, dif_pos (Nat.zero_le N), Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact h.2.1

theorem aeval_ofReal (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

end Lens

open Lens

/-- Lens rejection: a root `z` of `p` whose cell coordinate `(z - a) / (b - z)` has
`|arg| < π / N` forces the cell `[a, b]` to fail the leaf test at formal degree `N`. -/
theorem lens_rejects {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {a b : ℝ} {z : ℂ}
    (hz : aeval z p = 0) (hlens : |((z - a) / (b - z)).arg| < Real.pi / N) :
    ¬ Passes N p a (b - a) := by
  intro hpass
  by_cases hzb : z = b
  · have hlast := hpass.2.2
    rw [restricted_last hN, show a + (b - a) = b by ring] at hlast
    rw [hzb, aeval_ofReal] at hz
    exact hlast.ne' (by exact_mod_cast hz)
  · have hne : (a : ℂ) + ((b - a : ℝ) : ℂ) - z ≠ 0 := by
      push_cast
      rw [show (a : ℂ) + (b - a) - z = b - z by ring]
      exact sub_ne_zero.mpr (Ne.symm hzb)
    obtain ⟨hc, h0⟩ := ray_signs hpass
    have hv := sector_root_free (ray_natDegree N p a (b - a)) hc h0
      (v := (z - a) / (a + ((b - a : ℝ) : ℂ) - z)) (by
        rw [show (a : ℂ) + ((b - a : ℝ) : ℂ) - z = b - z by push_cast; ring]
        exact hlens)
    rw [ray_aeval hN a (b - a) hne, hz, mul_zero] at hv
    exact hv rfl

/-- Rational sufficient form: `z = x + i y` with `a < x < b`, `y > 0` and
`y (1 / (x - a) + 1 / (b - x)) < π₀ / N` for some `π₀ ≤ π`. -/
theorem lens_rejects_of_lt {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {a b : ℝ} {z : ℂ}
    (hz : aeval z p = 0) (hxa : a < z.re) (hxb : z.re < b) (hy : 0 < z.im) {π₀ : ℝ}
    (hπ : π₀ ≤ Real.pi) (h : z.im * (1 / (z.re - a) + 1 / (b - z.re)) < π₀ / N) :
    ¬ Passes N p a (b - a) := by
  refine lens_rejects hN hz ?_
  have ha := Real.arctan_pos.mpr (div_pos hy (sub_pos.mpr hxa))
  have hb := Real.arctan_pos.mpr (div_pos hy (sub_pos.mpr hxb))
  have ha' := arctan_le_self (div_pos hy (sub_pos.mpr hxa)).le
  have hb' := arctan_le_self (div_pos hy (sub_pos.mpr hxb)).le
  rw [cell_arg hxa hxb hy, abs_of_pos (add_pos ha hb)]
  calc Real.arctan (z.im / (z.re - a)) + Real.arctan (z.im / (b - z.re))
      ≤ z.im / (z.re - a) + z.im / (b - z.re) := add_le_add ha' hb'
    _ = z.im * (1 / (z.re - a) + 1 / (b - z.re)) := by ring
    _ < π₀ / N := h
    _ ≤ Real.pi / N := div_le_div_of_nonneg_right hπ (Nat.cast_nonneg N)

/-- The rational form with `π₀ = 3`. -/
theorem lens_rejects_of_lt_three {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {a b : ℝ} {z : ℂ}
    (hz : aeval z p = 0) (hxa : a < z.re) (hxb : z.re < b) (hy : 0 < z.im)
    (h : z.im * (1 / (z.re - a) + 1 / (b - z.re)) < 3 / N) :
    ¬ Passes N p a (b - a) :=
  lens_rejects_of_lt hN hz hxa hxb hy Real.pi_gt_three.le h

/-- Lens rejection on a dyadic cell of `[0, 1]`. -/
theorem lens_rejected {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {c : Leaf}
    (hc : c.index < 2 ^ c.depth) {z : ℂ} (hz : aeval z p = 0)
    (hlens : |((z - c.low) / (c.high - z)).arg| < Real.pi / N) : c ∈ Greedy.Rejected N p := by
  refine ⟨hc, fun hpos => lens_rejects hN hz hlens ?_⟩
  have h : c.high - c.low = c.width := by unfold Leaf.high; ring
  rw [h]
  exact hpos

/-- At angle `π / 2` the lens is the open diameter disc, off the two ends. -/
theorem lens_two_iff_disc {a b : ℝ} (hab : a < b) {z : ℂ} (ha : z ≠ a) (hb : z ≠ b) :
    |((z - a) / (b - z)).arg| < Real.pi / 2 ↔ ‖z - ((a + (b - a) / 2 : ℝ) : ℂ)‖ < (b - a) / 2 := by
  have hbz : (b : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hza : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr ha
  have hn : 0 < Complex.normSq ((b : ℂ) - z) := Complex.normSq_pos.mpr hbz
  have hre : ((z - a) / (b - z)).re =
      ((z.re - a) * (b - z.re) - z.im ^ 2) / Complex.normSq ((b : ℂ) - z) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have key := outside_iff (l := a) (w := b - a) (by linarith) z
  rw [Outside] at key
  rw [abs_arg_lt_pi_div_two_iff, or_iff_left (div_ne_zero hza hbz), hre,
    div_pos_iff_of_pos_right hn]
  constructor
  · intro h
    by_contra h'
    have h2 := key.mp (not_lt.mp h')
    nlinarith
  · intro h
    by_contra h'
    have h2 := key.mpr (by nlinarith [not_lt.mp h'])
    linarith

/-- L4, the exact degree-two test in lens form: for `natDegree p ≤ 2` and positive ends,
`[a, b]` passes at formal degree `2` iff no root of `p` lies in the lens of angle `π / 2`. -/
theorem passes_two_iff_lens_free {p : ℝ[X]} (hp : p.natDegree ≤ 2) {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : 0 < p.eval b) :
    Passes 2 p a (b - a) ↔ ∀ z : ℂ, aeval z p = 0 → ¬ |((z - a) / (b - z)).arg| < Real.pi / 2 := by
  rw [passes_two_iff_disc_free hp (sub_pos.mpr hab) ha (by rwa [add_sub_cancel])]
  refine forall_congr' fun z => ?_
  rw [isRoot_map_iff]
  refine imp_congr_right fun hz => ?_
  have hza : z ≠ a := fun h => by
    rw [h, aeval_ofReal] at hz
    exact ha.ne' (by exact_mod_cast hz)
  have hzb : z ≠ b := fun h => by
    rw [h, aeval_ofReal] at hz
    exact hb.ne' (by exact_mod_cast hz)
  rw [lens_two_iff_disc hab hza hzb, not_lt]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.lens_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.lens_rejects

/-- info: 'Navier.Semantics.UnitSign.lens_rejects_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.lens_rejects_of_lt

/-- info: 'Navier.Semantics.UnitSign.lens_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.lens_rejected

/-- info: 'Navier.Semantics.UnitSign.lens_two_iff_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.lens_two_iff_disc

/-- info: 'Navier.Semantics.UnitSign.passes_two_iff_lens_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_two_iff_lens_free
