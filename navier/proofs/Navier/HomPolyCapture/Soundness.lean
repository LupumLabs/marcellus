import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Navier.HomPolyCapture.Types
import Navier.HomPolyCapture.Funs

/-!
# Conditional Mathematical Soundness Lemmas for `NavierHomPolyCapture`

Provides the mathematical soundness layer accompanying the Aeneas-extracted
`NavierHomPolyCapture` fixed-width kernels:

- **Direct extracted-type bridges:** `i256Val_nonneg_iff` directly interprets
  the Aeneas-extracted `hom_poly.kernel.I256` structure.
- **Conditional mathematical soundness lemmas** over `ℤ`, `ℚ`, and `ℝ`:
  assuming the algebraic identities, dominance conditions, and balance
  inequalities verified by the extracted Rust kernels hold, these theorems
  prove the corresponding continuum conclusions:
  1. `homEval_nonneg_of_controls_nonneg` & `homEval_pos_of_controls_pos`
  2. `homEval_elevate_one_eq`
  3. `outward_dyadic_bracket_sound` & `signed_outward_dyadic_bracket_sound`
  4. `relative_gap_le_sound`
  5. `dual_price_lp_sound`
  6. `b2_star_pointwise_duality_sound` (shared-denominator rational local potential)
  7. `radii_polynomial_contraction_sound` (dyadic Banach radii-polynomial contraction)
  8. `hom_matrix_factor_dd_sound` (homogeneous-Bernstein factor + weak-DD matrix PSD)
  9. `continuous_time_barrier_cap_sound` (ODE comparison for continuation cap balances)

**Remaining verification obligation:** Functional-refinement proofs showing
that each extracted monadic function in `Navier.HomPolyCapture.Funs` returning
`ok HomStatus.Ok` entails the algebraic premises of the corresponding lemma
above remain future work.
-/

namespace Navier.HomPolyCapture.Soundness

set_option autoImplicit false

open NavierHomPolyCapture

/-- Unsigned integer value of a 4-limb little-endian base-`2^64` array. -/
def mag4Val (limbs : Aeneas.Std.Array Aeneas.Std.U64 4#usize) : ℕ :=
  (limbs.val[0]?.map (·.val) |>.getD 0)
    + (limbs.val[1]?.map (·.val) |>.getD 0) * 2 ^ 64
    + (limbs.val[2]?.map (·.val) |>.getD 0) * 2 ^ 128
    + (limbs.val[3]?.map (·.val) |>.getD 0) * 2 ^ 192

/-- Signed integer value of an extracted `I256` word. -/
def i256Val (w : hom_poly.kernel.I256) : ℤ :=
  if w.negative then -(mag4Val w.limbs : ℤ) else (mag4Val w.limbs : ℤ)

/-- Canonical `I256` invariant: negative zero is disallowed. -/
def i256Canonical (w : hom_poly.kernel.I256) : Prop :=
  w.negative = false ∨ mag4Val w.limbs ≠ 0

/-- For every canonical extracted `I256`, `w.negative = false ↔ 0 ≤ i256Val w`. -/
theorem i256Val_nonneg_iff {w : hom_poly.kernel.I256} (hcan : i256Canonical w) :
    w.negative = false ↔ 0 ≤ i256Val w := by
  unfold i256Val
  cases hn : w.negative with
  | false =>
    simp
  | true =>
    rcases hcan with hfalse | hnz
    · rw [hn] at hfalse
      cases hfalse
    · simp only [Bool.true_eq_false, ↓reduceIte, false_iff, not_le]
      have hpos : 0 < mag4Val w.limbs := Nat.pos_of_ne_zero hnz
      omega

/-- Homogeneous Bernstein evaluation `h_m(a)(u) = ∑_{k=0}^m a_k u^k (1 - u)^(m - k)`. -/
def homEval (m : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), a k * u ^ k * (1 - u) ^ (m - k)

/-- Nonnegative homogeneous controls imply `h_m(a)(u) ≥ 0` everywhere on `[0, 1]`. -/
theorem homEval_nonneg_of_controls_nonneg {m : ℕ} {a : ℕ → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ k ≤ m, 0 ≤ a k) :
    0 ≤ homEval m a u := by
  unfold homEval
  refine Finset.sum_nonneg ?_
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1mu : 0 ≤ 1 - u := by linarith
  exact mul_nonneg (mul_nonneg (ha k hkm) (pow_nonneg hu0 k)) (pow_nonneg h1mu (m - k))

/-- Nonnegative homogeneous controls with strictly positive endpoints `a 0 > 0`
and `a m > 0` imply strict positivity `h_m(a)(u) > 0` on the closed interval `[0, 1]`. -/
theorem homEval_pos_of_controls_pos {m : ℕ} {a : ℕ → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ k ≤ m, 0 ≤ a k)
    (h0 : 0 < a 0) (hm : 0 < a m) :
    0 < homEval m a u := by
  unfold homEval
  have hterm_nn : ∀ k ∈ Finset.range (m + 1), 0 ≤ a k * u ^ k * (1 - u) ^ (m - k) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_nonneg (mul_nonneg (ha k hkm) (pow_nonneg hu0 k)) (pow_nonneg (by linarith) (m - k))
  by_cases hu_eq1 : u = 1
  · have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hpos : 0 < a m * u ^ m * (1 - u) ^ (m - m) := by
      simp [hu_eq1, hm]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm_nn hmem)
  · have h1mu_pos : 0 < 1 - u := by
      have : u < 1 := lt_of_le_of_ne hu1 hu_eq1
      linarith
    have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hpos : 0 < a 0 * u ^ 0 * (1 - u) ^ (m - 0) := by
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact mul_pos h0 (pow_pos h1mu_pos m)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm_nn hmem)

/-- One-step homogeneous elevation rule `a'[0] = a[0]`, `a'[k] = a[k] + a[k - 1]`,
`a'[m + 1] = a[m]` preserves polynomial evaluation identically. -/
def elevateOne (m : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then a 0
  else if k ≤ m then a k + a (k - 1)
  else if k = m + 1 then a m
  else 0

theorem homEval_elevate_one_eq (m : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    homEval (m + 1) (elevateOne m a) u = homEval m a u := by
  have hmul :
      homEval m a u =
        (∑ k ∈ Finset.range (m + 1), a k * u ^ k * (1 - u) ^ (m + 1 - k))
        + (∑ k ∈ Finset.range (m + 1), a k * u ^ (k + 1) * (1 - u) ^ (m - k)) := by
    have h1 : homEval m a u = homEval m a u * ((1 - u) + u) := by ring
    rw [h1, mul_add]
    unfold homEval
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [pow_succ]
      ring
  rw [hmul]
  unfold homEval
  -- Split `range (m + 2)` into `0`, `1..=m`, and `m + 1`.
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hfirst_split :
      ∑ k ∈ Finset.range (m + 1), a k * u ^ k * (1 - u) ^ (m + 1 - k) =
        (∑ k ∈ Finset.range m, a (k + 1) * u ^ (k + 1) * (1 - u) ^ (m - k))
        + a 0 * u ^ 0 * (1 - u) ^ (m + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    have : m + 1 - (k + 1) = m - k := by omega
    rw [this]
  have hsecond_split :
      ∑ k ∈ Finset.range (m + 1), a k * u ^ (k + 1) * (1 - u) ^ (m - k) =
        (∑ k ∈ Finset.range m, a k * u ^ (k + 1) * (1 - u) ^ (m - k))
        + a m * u ^ (m + 1) * (1 - u) ^ 0 := by
    rw [Finset.sum_range_succ]
    simp
  rw [hfirst_split, hsecond_split]
  have hmid :
      ∑ k ∈ Finset.range m, elevateOne m a (k + 1) * u ^ (k + 1) * (1 - u) ^ (m + 1 - (k + 1)) =
        (∑ k ∈ Finset.range m, a (k + 1) * u ^ (k + 1) * (1 - u) ^ (m - k))
        + (∑ k ∈ Finset.range m, a k * u ^ (k + 1) * (1 - u) ^ (m - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hle : k + 1 ≤ m := hkm
    have helev : elevateOne m a (k + 1) = a (k + 1) + a k := by
      unfold elevateOne
      simp [hle]
    have hexp : m + 1 - (k + 1) = m - k := by omega
    rw [helev, hexp]
    ring
  have he0 : elevateOne m a 0 = a 0 := by unfold elevateOne; simp
  have hem : elevateOne m a (m + 1) = a m := by
    unfold elevateOne
    have hnotle : ¬ m + 1 ≤ m := by omega
    simp [hnotle]
  rw [hmid, he0, hem]
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero]
  ring

/-- Soundness of outward dyadic price enclosure (`check_outward_dyadic_bracket`):
integer cross-multiplied bounds certify an exact rational bracket of width `<= 2^-F`. -/
theorem outward_dyadic_bracket_sound
    {num den floorA ceilB : ℕ} {shiftF : ℕ}
    (hden : 0 < den)
    (hlo : floorA * den ≤ 2 ^ shiftF * num)
    (hhi : 2 ^ shiftF * num ≤ ceilB * den)
    (htight : ceilB ≤ floorA + 1) :
    ((floorA : ℚ) / (2 ^ shiftF : ℚ) ≤ (num : ℚ) / (den : ℚ)) ∧
    ((num : ℚ) / (den : ℚ) ≤ (ceilB : ℚ) / (2 ^ shiftF : ℚ)) ∧
    (((ceilB : ℚ) - (floorA : ℚ)) / (2 ^ shiftF : ℚ) ≤ 1 / (2 ^ shiftF : ℚ)) := by
  have h2pos : (0 : ℚ) < (2 ^ shiftF : ℚ) := by positivity
  have hdpos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hlo_q : (floorA : ℚ) * (den : ℚ) ≤ (2 ^ shiftF : ℚ) * (num : ℚ) := by
    exact_mod_cast hlo
  have hhi_q : (2 ^ shiftF : ℚ) * (num : ℚ) ≤ (ceilB : ℚ) * (den : ℚ) := by
    exact_mod_cast hhi
  have htight_q : (ceilB : ℚ) ≤ (floorA : ℚ) + 1 := by
    exact_mod_cast htight
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ h2pos hdpos]
    linarith
  · rw [div_le_div_iff₀ hdpos h2pos]
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) h2pos.le

/-- Soundness of the dual-price LP observation combiner (`check_dual_price_bound`):
for any nonnegative mode errors `e k ≤ a k` and tail error `eTail ≥ 0` sharing global
budget `∑ k, e k + eTail ≤ r`, any dual price `y ≥ tailSup` yields
`∑ k, f k * e k + tailSup * eTail ≤ y * r + ∑ k, max 0 (f k - y) * a k`. -/
theorem dual_price_lp_sound {n : ℕ}
    (f a e : Fin n → ℝ) (y tailSup r eTail : ℝ)
    (hy_nn : 0 ≤ y) (hy_tail : tailSup ≤ y)
    (he_nn : ∀ k, 0 ≤ e k) (he_cap : ∀ k, e k ≤ a k)
    (hetail_nn : 0 ≤ eTail)
    (hbudget : (∑ k : Fin n, e k) + eTail ≤ r) :
    (∑ k : Fin n, f k * e k) + tailSup * eTail ≤
      y * r + ∑ k : Fin n, max 0 (f k - y) * a k := by
  have hmode : ∀ k : Fin n, f k * e k ≤ y * e k + max 0 (f k - y) * a k := by
    intro k
    have hdiff : f k - y ≤ max 0 (f k - y) := le_max_right 0 (f k - y)
    have hmax_nn : 0 ≤ max 0 (f k - y) := le_max_left 0 (f k - y)
    have h1 : (f k - y) * e k ≤ max 0 (f k - y) * e k :=
      mul_le_mul_of_nonneg_right hdiff (he_nn k)
    have h2 : max 0 (f k - y) * e k ≤ max 0 (f k - y) * a k :=
      mul_le_mul_of_nonneg_left (he_cap k) hmax_nn
    linarith
  have hsum :
      ∑ k : Fin n, f k * e k ≤
        (∑ k : Fin n, y * e k) + ∑ k : Fin n, max 0 (f k - y) * a k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => hmode k)
  have htail : tailSup * eTail ≤ y * eTail :=
    mul_le_mul_of_nonneg_right hy_tail hetail_nn
  have hglob : (∑ k : Fin n, y * e k) + y * eTail ≤ y * r := by
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hbudget hy_nn
  linarith

/-- Soundness of `check_signed_outward_dyadic_bracket`: signed integer cross-multiplied
bounds certify an exact signed rational enclosure of width `<= 2^-F`. -/
theorem signed_outward_dyadic_bracket_sound
    {num floorA ceilB : ℤ} {den shiftF : ℕ}
    (hden : 0 < den)
    (hlo : floorA * (den : ℤ) ≤ (2 ^ shiftF : ℤ) * num)
    (hhi : (2 ^ shiftF : ℤ) * num ≤ ceilB * (den : ℤ))
    (htight : ceilB ≤ floorA + 1) :
    ((floorA : ℚ) / (2 ^ shiftF : ℚ) ≤ (num : ℚ) / (den : ℚ)) ∧
    ((num : ℚ) / (den : ℚ) ≤ (ceilB : ℚ) / (2 ^ shiftF : ℚ)) ∧
    (((ceilB : ℚ) - (floorA : ℚ)) / (2 ^ shiftF : ℚ) ≤ 1 / (2 ^ shiftF : ℚ)) := by
  have h2pos : (0 : ℚ) < (2 ^ shiftF : ℚ) := by positivity
  have hdpos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hlo_q : (floorA : ℚ) * (den : ℚ) ≤ (2 ^ shiftF : ℚ) * (num : ℚ) := by
    exact_mod_cast hlo
  have hhi_q : (2 ^ shiftF : ℚ) * (num : ℚ) ≤ (ceilB : ℚ) * (den : ℚ) := by
    exact_mod_cast hhi
  have htight_q : (ceilB : ℚ) ≤ (floorA : ℚ) + 1 := by
    exact_mod_cast htight
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ h2pos hdpos]
    linarith
  · rw [div_le_div_iff₀ hdpos h2pos]
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) h2pos.le

/-- Soundness of `check_relative_gap_le`: positive `lLo` and integer cross-multiplication
`(uHi - lLo) * epsDen <= epsNum * lLo` certify `(uHi - lLo) / lLo <= epsNum / epsDen`. -/
theorem relative_gap_le_sound
    {lLo uHi epsNum epsDen : ℕ}
    (hl : 0 < lLo) (hd : 0 < epsDen) (hle : lLo ≤ uHi)
    (hcross : (uHi - lLo) * epsDen ≤ epsNum * lLo) :
    ((uHi : ℚ) - (lLo : ℚ)) / (lLo : ℚ) ≤ (epsNum : ℚ) / (epsDen : ℚ) := by
  have hlq : (0 : ℚ) < (lLo : ℚ) := by exact_mod_cast hl
  have hdq : (0 : ℚ) < (epsDen : ℚ) := by exact_mod_cast hd
  have hcq : ((uHi : ℚ) - (lLo : ℚ)) * (epsDen : ℚ) ≤ (epsNum : ℚ) * (lLo : ℚ) := by
    have hnat : ((uHi - lLo : ℕ) : ℚ) * (epsDen : ℚ) ≤ (epsNum : ℚ) * (lLo : ℚ) := by
      exact_mod_cast hcross
    rwa [Nat.cast_sub hle] at hnat
  rw [div_le_div_iff₀ hlq hdq]
  exact hcq

/-- Pointwise soundness of Contract B2* (shared-denominator rational local potential):
for `D > 0`, `d > 0`, positive mass `m > 0`, `S >= 0`, `v >= 0`, rate inequality
`2 S N - M >= 0`, and Wronskian state obligation
`(A' D - A D') - (M' D - M D') * x - d * m * S * N^2 >= 0`,
dividing by `d * D^2 > 0` proves pointwise duality for `P = M / D` and `Q = (A / D)' / d`. -/
theorem b2_star_pointwise_duality_sound
    {D D' M M' A A' N S d m x v : ℝ}
    (hD : 0 < D) (hd : 0 < d) (hm : 0 < m) (hS : 0 ≤ S) (hv : 0 ≤ v)
    (hrate : 0 ≤ 2 * S * N - M)
    (hstate : 0 ≤ (A' * D - A * D') - (M' * D - M * D') * x - d * m * S * N ^ 2) :
    ((M' * D - M * D') / (d * D ^ 2)) * x + (M / D) * v - (A' * D - A * D') / (d * D ^ 2)
      ≤ S * v ^ 2 / m := by
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hdD2 : 0 < d * D ^ 2 := mul_pos hd hD2
  have hstate_div :
      ((M' * D - M * D') / (d * D ^ 2)) * x - (A' * D - A * D') / (d * D ^ 2)
        ≤ -(m * S * (N / D) ^ 2) := by
    have hdiv : 0 ≤ ((A' * D - A * D') - (M' * D - M * D') * x - d * m * S * N ^ 2) / (d * D ^ 2) :=
      div_nonneg hstate (le_of_lt hdD2)
    have hid :
        ((A' * D - A * D') - (M' * D - M * D') * x - d * m * S * N ^ 2) / (d * D ^ 2)
          = -(((M' * D - M * D') / (d * D ^ 2)) * x - (A' * D - A * D') / (d * D ^ 2))
              - m * S * (N / D) ^ 2 := by
      field_simp [ne_of_gt hd, ne_of_gt hD]
      ring
    linarith
  have hrate_div : (M / D) * v ≤ 2 * S * (N / D) * v := by
    have hdiv : 0 ≤ (2 * S * N - M) / D * v :=
      mul_nonneg (div_nonneg hrate (le_of_lt hD)) hv
    have hid : (2 * S * N - M) / D * v = 2 * S * (N / D) * v - (M / D) * v := by
      field_simp [ne_of_gt hD]
    linarith
  have hcomp : 2 * S * (N / D) * v - m * S * (N / D) ^ 2 ≤ S * v ^ 2 / m := by
    have hsq : 0 ≤ S * (v - m * (N / D)) ^ 2 / m :=
      div_nonneg (mul_nonneg hS (sq_nonneg _)) (le_of_lt hm)
    have hid :
        S * (v - m * (N / D)) ^ 2 / m
          = S * v ^ 2 / m - (2 * S * (N / D) * v - m * S * (N / D) ^ 2) := by
      field_simp [ne_of_gt hm]
      ring
    linarith
  linarith

/-- Soundness of `check_radii_polynomial_contraction`: the integer dyadic inequalities
`2^(2G) y + 2^G z1 r + z2 r^2 <= 2^(2G) r` and `2^G z1 + 2 z2 r < 2^(2G)` certify both
ball invariance `Y + Z1 R + Z2 R^2 <= R` and strict contraction `Z1 + 2 Z2 R < 1` over `ℚ`. -/
theorem radii_polynomial_contraction_sound
    {y z1 z2 r G : ℕ}
    (hinv : 2 ^ (2 * G) * y + 2 ^ G * z1 * r + z2 * r ^ 2 ≤ 2 ^ (2 * G) * r)
    (hcon : 2 ^ G * z1 + 2 * z2 * r < 2 ^ (2 * G)) :
    let scale : ℚ := (2 ^ G : ℚ)
    let Y : ℚ := (y : ℚ) / scale
    let Z1 : ℚ := (z1 : ℚ) / scale
    let Z2 : ℚ := (z2 : ℚ) / scale
    let R : ℚ := (r : ℚ) / scale
    (Y + Z1 * R + Z2 * R ^ 2 ≤ R) ∧ (Z1 + 2 * Z2 * R < 1) := by
  intro scale Y Z1 Z2 R
  have hs_pos : (0 : ℚ) < scale := by positivity
  have hs2_pos : (0 : ℚ) < scale ^ 2 := sq_pos_of_pos hs_pos
  have hs2_eq : scale ^ 2 = (2 ^ (2 * G) : ℚ) := by
    dsimp only [scale]
    rw [← pow_mul]
    ring_nf
  have hinv_q : (2 ^ (2 * G) : ℚ) * (y : ℚ) + (2 ^ G : ℚ) * (z1 : ℚ) * (r : ℚ) + (z2 : ℚ) * (r : ℚ) ^ 2
      ≤ (2 ^ (2 * G) : ℚ) * (r : ℚ) := by exact_mod_cast hinv
  have hcon_q : (2 ^ G : ℚ) * (z1 : ℚ) + 2 * (z2 : ℚ) * (r : ℚ) < (2 ^ (2 * G) : ℚ) := by
    exact_mod_cast hcon
  constructor
  · have h1 :
        Y + Z1 * R + Z2 * R ^ 2
          = ((2 ^ (2 * G) : ℚ) * (y : ℚ) + (2 ^ G : ℚ) * (z1 : ℚ) * (r : ℚ) + (z2 : ℚ) * (r : ℚ) ^ 2)
              / (scale * scale ^ 2) := by
      dsimp only [Y, Z1, Z2, R]
      rw [← hs2_eq]
      dsimp only [scale]
      field_simp [ne_of_gt hs_pos]
    have h2 : R = ((2 ^ (2 * G) : ℚ) * (r : ℚ)) / (scale * scale ^ 2) := by
      dsimp only [R]
      rw [← hs2_eq]
      field_simp [ne_of_gt hs_pos]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hinv_q (mul_pos hs_pos hs2_pos).le
  · have h1 : Z1 + 2 * Z2 * R = ((2 ^ G : ℚ) * (z1 : ℚ) + 2 * (z2 : ℚ) * (r : ℚ)) / scale ^ 2 := by
      dsimp only [Z1, Z2, R, scale]
      field_simp [ne_of_gt hs_pos]
    rw [h1, div_lt_one hs2_pos, hs2_eq]
    exact hcon_q

/-- Soundness of `check_fraction_reduction`: multiplication-only verification of
`rawNum = redNum * g` and `rawDen = redDen * g` (`redDen > 0`, `g > 0`) certifies
exact rational equality `rawNum / rawDen = redNum / redDen` with zero GCD. -/
theorem fraction_reduction_sound
    {rawNum redNum : ℤ} {rawDen redDen g : ℕ}
    (hred : 0 < redDen) (hg : 0 < g)
    (hden : rawDen = redDen * g)
    (hnum : rawNum = redNum * (g : ℤ)) :
    (rawNum : ℚ) / (rawDen : ℚ) = (redNum : ℚ) / (redDen : ℚ) := by
  have hred_ne : (redDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hred
  have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg
  have hden_q : (rawDen : ℚ) = (redDen : ℚ) * (g : ℚ) := by exact_mod_cast hden
  have hnum_q : (rawNum : ℚ) = (redNum : ℚ) * (g : ℚ) := by exact_mod_cast hnum
  rw [hden_q, hnum_q]
  field_simp [hred_ne, hg_ne]

/-- Soundness of `check_hom_endpoint_match`: cross-multiplied integer equality
`leftNum * rightDen = rightNum * leftDen` (`leftDen > 0`, `rightDen > 0`) certifies
projective-gauge inter-piece trace equality `leftNum / leftDen = rightNum / rightDen`. -/
theorem hom_endpoint_match_sound
    {leftNum rightNum : ℤ} {leftDen rightDen : ℕ}
    (hl : 0 < leftDen) (hr : 0 < rightDen)
    (hcross : leftNum * (rightDen : ℤ) = rightNum * (leftDen : ℤ)) :
    (leftNum : ℚ) / (leftDen : ℚ) = (rightNum : ℚ) / (rightDen : ℚ) := by
  have hl_ne : (leftDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
  have hr_ne : (rightDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hcross_q : (leftNum : ℚ) * (rightDen : ℚ) = (rightNum : ℚ) * (leftDen : ℚ) := by
    exact_mod_cast hcross
  rw [div_eq_div_iff hl_ne hr_ne]
  exact hcross_q

/-- Soundness of `hom_add_dyadic_aligned`: coefficientwise dyadic shift-aligned combination
`c_k = 2^sa * a_k + sgn * 2^sb * b_k` evaluates pointwise to `2^sa * h_m(a)(u) + sgn * 2^sb * h_m(b)(u)`. -/
theorem dyadic_aligned_linear_comb_sound
    (m sa sb : ℕ) (sgn : ℝ) (a b : ℕ → ℝ) (u : ℝ) :
    homEval m (fun k => (2 ^ sa : ℝ) * a k + sgn * (2 ^ sb : ℝ) * b k) u =
      (2 ^ sa : ℝ) * homEval m a u + sgn * (2 ^ sb : ℝ) * homEval m b u := by
  unfold homEval
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

/-- Soundness of the small-`H^1` viscous absorption inequalities checked by
`check_energy_enstrophy_substep`: strict integer cross-multiplied bounds certify
`C_2 R_1 < ν` and `3 C_σ R_1 < ν` with positive residual viscosity margin `μ_1 > 0`. -/
theorem energy_enstrophy_viscous_absorption_sound
    {nuScaled qCap c2Num c2Den cSigmaNum cSigmaDen G : ℕ}
    (hc2Den : 0 < c2Den) (hcsDen : 0 < cSigmaDen)
    (hc2 : c2Num * qCap < nuScaled * c2Den)
    (hcs : 3 * (cSigmaNum * qCap) < nuScaled * cSigmaDen) :
    let scale : ℚ := (2 ^ G : ℚ)
    let nu : ℚ := (nuScaled : ℚ) / scale
    let R1 : ℚ := (qCap : ℚ) / scale
    let C2 : ℚ := (c2Num : ℚ) / (c2Den : ℚ)
    let Cs : ℚ := (cSigmaNum : ℚ) / (cSigmaDen : ℚ)
    (C2 * R1 < nu) ∧ (3 * Cs * R1 < nu) ∧ (0 < nu - C2 * R1) := by
  intro scale nu R1 C2 Cs
  have hs_pos : (0 : ℚ) < scale := by positivity
  have hc2_pos : (0 : ℚ) < (c2Den : ℚ) := by exact_mod_cast hc2Den
  have hcs_pos : (0 : ℚ) < (cSigmaDen : ℚ) := by exact_mod_cast hcsDen
  have hc2_q : (c2Num : ℚ) * (qCap : ℚ) < (nuScaled : ℚ) * (c2Den : ℚ) := by exact_mod_cast hc2
  have hcs_q : 3 * ((cSigmaNum : ℚ) * (qCap : ℚ)) < (nuScaled : ℚ) * (cSigmaDen : ℚ) := by
    exact_mod_cast hcs
  have h1 : C2 * R1 < nu := by
    dsimp only [C2, R1, nu]
    have hmul :
        (c2Num : ℚ) / (c2Den : ℚ) * ((qCap : ℚ) / scale)
          = ((c2Num : ℚ) * (qCap : ℚ)) / ((c2Den : ℚ) * scale) := by ring
    have hnu : (nuScaled : ℚ) / scale = ((nuScaled : ℚ) * (c2Den : ℚ)) / ((c2Den : ℚ) * scale) := by
      field_simp [ne_of_gt hc2_pos, ne_of_gt hs_pos]
    rw [hmul, hnu]
    exact div_lt_div_of_pos_right hc2_q (mul_pos hc2_pos hs_pos)
  have h2 : 3 * Cs * R1 < nu := by
    dsimp only [Cs, R1, nu]
    have hmul :
        3 * ((cSigmaNum : ℚ) / (cSigmaDen : ℚ)) * ((qCap : ℚ) / scale)
          = (3 * ((cSigmaNum : ℚ) * (qCap : ℚ))) / ((cSigmaDen : ℚ) * scale) := by ring
    have hnu :
        (nuScaled : ℚ) / scale = ((nuScaled : ℚ) * (cSigmaDen : ℚ)) / ((cSigmaDen : ℚ) * scale) := by
      field_simp [ne_of_gt hcs_pos, ne_of_gt hs_pos]
    rw [hmul, hnu]
    exact div_lt_div_of_pos_right hcs_q (mul_pos hcs_pos hs_pos)
  exact ⟨h1, h2, by linarith⟩

/-- Soundness of `check_mixed_dual_terminal_bound`: integer cross-multiplied checks on
dyadic grid `2^-G` certify both the squared mixed-norm linear traction bound and the
min-form quadratic pressure radius, plus their additive total witness `E_tot >= E_lin + E_p`. -/
theorem mixed_dual_terminal_bound_sound
    {G r0 r1 r2 alpha0 alpha1 alpha2 dualSqNum dualSqDen eLin
      areaGNum areaGDen pCoeffNum pCoeffDen rProd eP eTot : ℕ}
    (hd : 0 < dualSqDen) (ha : 0 < areaGDen) (hp : 0 < pCoeffDen)
    (hlin : (alpha0 * r0 ^ 2 + alpha1 * r1 ^ 2 + alpha2 * r2 ^ 2) * dualSqNum ≤ eLin ^ 2 * dualSqDen)
    (hpress : areaGNum * pCoeffNum * rProd ≤ 2 ^ (G + 1) * eP * (areaGDen * pCoeffDen))
    (htot : eLin + eP ≤ eTot) :
    let scale : ℚ := (2 ^ G : ℚ)
    let R0 : ℚ := (r0 : ℚ) / scale
    let R1 : ℚ := (r1 : ℚ) / scale
    let R2 : ℚ := (r2 : ℚ) / scale
    let D2 : ℚ := (dualSqNum : ℚ) / (dualSqDen : ℚ)
    let Elin : ℚ := (eLin : ℚ) / scale
    let Ep : ℚ := (eP : ℚ) / scale
    let Etot : ℚ := (eTot : ℚ) / scale
    (D2 * ((alpha0 : ℚ) * R0 ^ 2 + (alpha1 : ℚ) * R1 ^ 2 + (alpha2 : ℚ) * R2 ^ 2) ≤ Elin ^ 2) ∧
    ((1 / 2 : ℚ) * ((areaGNum : ℚ) / (areaGDen : ℚ)) * ((pCoeffNum : ℚ) / (pCoeffDen : ℚ))
        * ((rProd : ℚ) / scale ^ 2) ≤ Ep) ∧
    (Elin + Ep ≤ Etot) := by
  intro scale R0 R1 R2 D2 Elin Ep Etot
  have hs_pos : (0 : ℚ) < scale := by positivity
  have hs2_pos : (0 : ℚ) < scale ^ 2 := sq_pos_of_pos hs_pos
  have hd_pos : (0 : ℚ) < (dualSqDen : ℚ) := by exact_mod_cast hd
  have ha_pos : (0 : ℚ) < (areaGDen : ℚ) := by exact_mod_cast ha
  have hp_pos : (0 : ℚ) < (pCoeffDen : ℚ) := by exact_mod_cast hp
  have hlin_q :
      (((alpha0 : ℚ) * (r0 : ℚ) ^ 2 + (alpha1 : ℚ) * (r1 : ℚ) ^ 2 + (alpha2 : ℚ) * (r2 : ℚ) ^ 2)
        * (dualSqNum : ℚ)) ≤ (eLin : ℚ) ^ 2 * (dualSqDen : ℚ) := by exact_mod_cast hlin
  have hpress_q :
      (areaGNum : ℚ) * (pCoeffNum : ℚ) * (rProd : ℚ)
        ≤ (2 ^ (G + 1) : ℚ) * (eP : ℚ) * ((areaGDen : ℚ) * (pCoeffDen : ℚ)) := by
    exact_mod_cast hpress
  have htot_q : (eLin : ℚ) + (eP : ℚ) ≤ (eTot : ℚ) := by exact_mod_cast htot
  refine ⟨?_, ?_, ?_⟩
  · have hlhs :
        D2 * ((alpha0 : ℚ) * R0 ^ 2 + (alpha1 : ℚ) * R1 ^ 2 + (alpha2 : ℚ) * R2 ^ 2)
          = (((alpha0 : ℚ) * (r0 : ℚ) ^ 2 + (alpha1 : ℚ) * (r1 : ℚ) ^ 2 + (alpha2 : ℚ) * (r2 : ℚ) ^ 2)
              * (dualSqNum : ℚ)) / ((dualSqDen : ℚ) * scale ^ 2) := by
      dsimp only [D2, R0, R1, R2]
      field_simp [ne_of_gt hd_pos, ne_of_gt hs_pos]
    have hrhs :
        Elin ^ 2 = ((eLin : ℚ) ^ 2 * (dualSqDen : ℚ)) / ((dualSqDen : ℚ) * scale ^ 2) := by
      dsimp only [Elin]
      field_simp [ne_of_gt hd_pos, ne_of_gt hs_pos]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hlin_q (mul_pos hd_pos hs2_pos).le
  · have hpow : (2 ^ (G + 1) : ℚ) = 2 * scale := by
      dsimp only [scale]
      rw [pow_succ]
      ring
    have hdenom_pos : (0 : ℚ) < 2 * (areaGDen : ℚ) * (pCoeffDen : ℚ) * scale ^ 2 := by
      positivity
    have hlhs :
        (1 / 2 : ℚ) * ((areaGNum : ℚ) / (areaGDen : ℚ)) * ((pCoeffNum : ℚ) / (pCoeffDen : ℚ))
          * ((rProd : ℚ) / scale ^ 2)
          = ((areaGNum : ℚ) * (pCoeffNum : ℚ) * (rProd : ℚ))
              / (2 * (areaGDen : ℚ) * (pCoeffDen : ℚ) * scale ^ 2) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hp_pos, ne_of_gt hs_pos]
    have hrhs :
        Ep = ((2 ^ (G + 1) : ℚ) * (eP : ℚ) * ((areaGDen : ℚ) * (pCoeffDen : ℚ)))
              / (2 * (areaGDen : ℚ) * (pCoeffDen : ℚ) * scale ^ 2) := by
      dsimp only [Ep]
      rw [hpow]
      field_simp [ne_of_gt ha_pos, ne_of_gt hp_pos, ne_of_gt hs_pos]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hpress_q hdenom_pos.le
  · dsimp only [Elin, Ep, Etot]
    rw [← add_div]
    exact div_le_div_of_nonneg_right htot_q hs_pos.le

/-- Soundness of `check_dwr_signed_margin`: if exact terminal traction `jExact` lies
within `eTot = eAdj + eNl + eTerm + eP` of `jRef + defectCorrection`, then the signed
fixed-width upper/lower margin checks certify `jExact <= target` or `target <= jExact`. -/
theorem dwr_signed_margin_sound
    {jExact jRef defectCorrection target : ℤ} {eAdj eNl eTerm eP : ℕ}
    (hencl : |jExact - (jRef + defectCorrection)| ≤ (eAdj + eNl + eTerm + eP : ℤ)) :
    (((jRef + defectCorrection) + (eAdj + eNl + eTerm + eP : ℤ) ≤ target) → jExact ≤ target) ∧
    ((target ≤ (jRef + defectCorrection) - (eAdj + eNl + eTerm + eP : ℤ)) → target ≤ jExact) := by
  have habs := abs_le.mp hencl
  constructor
  · intro hup
    linarith
  · intro hlo
    linarith

/-- Conditional mathematical soundness lemma for `check_hom_matrix_factor_dd`:
assuming a symmetric polynomial matrix `M(u)` satisfies the homogeneous factor +
weakly diagonally-dominant residual identity
`h * M(u) = sum_{j=0}^m R_j u^j (1 - u)^(m - j) + sum_t w_t u^{a_t} (1 - u)^{b_t} f_t(u) f_t(u)^T`
with `h > 0`, `w_t >= 0`, and every symmetric residual slice `R_j` weakly diagonally dominant
with nonnegative diagonal, then `x^T M(u) x >= 0` for all `u in [0, 1]` and all `x : Fin n -> ℝ`.

(Functional refinement from `hom_poly.kernel.check_hom_matrix_factor_dd ... = ok HomStatus.Ok`
to the premises `hRsym`, `hRdd`, and `hid` is an explicit remaining verification obligation.) -/
theorem hom_matrix_factor_dd_sound {n m r : ℕ}
    (h : ℝ) (hh : 0 < h)
    (M : ℝ → Fin n → Fin n → ℝ)
    (R : Fin (m + 1) → Fin n → Fin n → ℝ)
    (w : Fin r → ℝ) (a b : Fin r → ℕ) (f : Fin r → ℝ → Fin n → ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (hRsym : ∀ k i j, R k i j = R k j i)
    (hRdd : ∀ k i, (∑ j ∈ Finset.univ.erase i, |R k i j|) ≤ R k i i)
    (hid : ∀ u i j,
      h * M u i j =
        (∑ k : Fin (m + 1), R k i j * u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ))) +
        (∑ t : Fin r, w t * u ^ (a t) * (1 - u) ^ (b t) * f t u i * f t u j))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j := by
  have h1mu : 0 ≤ 1 - u := by linarith
  have hdd_quad : ∀ k : Fin (m + 1),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * R k i j * x j := by
    intro k
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, x i * R k i j * x j =
          (∑ i : Fin n, R k i i * (x i) ^ 2) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R k i j * x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j => x i * R k i j * x j) (Finset.mem_univ i)]
      ring_nf
    have h2 :
        ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          -(|R k i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤ x i * R k i j * x j := by
      intro i j _
      have habs : -( |R k i j| * |x i| * |x j| ) ≤ x i * R k i j * x j := by
        have hle := neg_abs_le (x i * R k i j * x j)
        rw [abs_mul, abs_mul] at hle
        linarith
      have ham : 2 * |x i| * |x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
        have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
        have hxi : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
        have hxj : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
        nlinarith
      have hmul : |R k i j| * (2 * |x i| * |x j|) ≤ |R k i j| * ((x i) ^ 2 + (x j) ^ 2) :=
        mul_le_mul_of_nonneg_left ham (abs_nonneg _)
      linarith
    have hsum_off :
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R k i j * x j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j hj => h2 i j hj
    have hsplit :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * ((x i) ^ 2 + (x j) ^ 2) / 2 =
          ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R k i j|) * (x i) ^ 2 := by
      have hsym_abs :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * (x j) ^ 2 =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * (x i) ^ 2 := by
        have hrewrite : ∀ g : Fin n → Fin n → ℝ,
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) =
              ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
                g p.1 p.2 := by
          intro g
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp [ne_comm]
        rw [hrewrite (fun i j => |R k i j| * (x j) ^ 2),
            hrewrite (fun i j => |R k i j| * (x i) ^ 2)]
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact hp.symm
        · intro p1 _ p2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
          exact hq.symm
        · intro p _
          dsimp only
          rw [hRsym k p.1 p.2]
      have hexp :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * ((x i) ^ 2 + (x j) ^ 2) / 2 =
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * (x i) ^ 2) / 2 +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R k i j| * (x j) ^ 2) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hexp, hsym_abs]
      have hhalf : ∀ z : ℝ, z / 2 + z / 2 = z := fun z => by ring
      rw [hhalf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have hdiag_ge :
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R k i j|) * (x i) ^ 2 ≤
          ∑ i : Fin n, R k i i * (x i) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRdd k i) (sq_nonneg _)
    linarith
  have hscaled : 0 ≤ h * ∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j := by
    have hexpand :
        h * ∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j =
          (∑ k : Fin (m + 1),
            u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)) *
              (∑ i : Fin n, ∑ j : Fin n, x i * R k i j * x j)) +
          (∑ t : Fin r,
            w t * u ^ (a t) * (1 - u) ^ (b t) * (∑ i : Fin n, x i * f t u i) ^ 2) := by
      rw [Finset.mul_sum]
      have hinner : ∀ i : Fin n,
          h * ∑ j : Fin n, x i * M u i j * x j =
            (∑ k : Fin (m + 1),
              u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)) * ∑ j : Fin n, x i * R k i j * x j) +
            (∑ t : Fin r,
              w t * u ^ (a t) * (1 - u) ^ (b t) * (x i * f t u i) * ∑ j : Fin n, x j * f t u j) := by
        intro i
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin n,
            h * (x i * M u i j * x j) =
              (∑ k : Fin (m + 1), u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)) * (x i * R k i j * x j)) +
              (∑ t : Fin r, w t * u ^ (a t) * (1 - u) ^ (b t) * (x i * f t u i) * (x j * f t u j)) := by
          intro j
          have hmul : h * (x i * M u i j * x j) = x i * (h * M u i j) * x j := by ring
          rw [hmul, hid u i j, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
              Finset.mul_sum, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_; ring
          · refine Finset.sum_congr rfl fun t _ => ?_; ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.mul_sum]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sq, Finset.sum_mul]
        have : ∑ i : Fin n, w t * u ^ (a t) * (1 - u) ^ (b t) * (x i * f t u i) *
            ∑ j : Fin n, x j * f t u j =
            w t * u ^ (a t) * (1 - u) ^ (b t) *
              ∑ i : Fin n, (x i * f t u i) * ∑ j : Fin n, x j * f t u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [this, ← Finset.sum_mul]
    rw [hexpand]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg h1mu _)) (hdd_quad k)
    · refine Finset.sum_nonneg fun t _ => ?_
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw t) (pow_nonneg hu0 _)) (pow_nonneg h1mu _))
        (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right hscaled hh

/-- Conditional continuous-time ODE comparison lemma for `check_continuous_cap_balance`:
if `P : ℝ → ℝ` is nonnegative and differentiable on `[0, h]` (`h ≥ 0`) with
`P 0 ≤ P_prev ≤ P_cap` and `P' s + D * P s ≤ G` (`D ≥ 0, G ≥ 0`) on `[0, h]`,
then `P t ≤ P_cap` for all `t ∈ [0, h]` whenever either:
1. conservative no-damping-credit step: `P_prev + h * G ≤ P_cap`, or
2. exact Nagumo invariant-barrier condition: `G ≤ D * P_cap`. -/
theorem continuous_time_barrier_cap_sound
    (P P' : ℝ → ℝ) (h D G P_prev P_cap : ℝ)
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (h0 : P 0 ≤ P_prev) (hmono : P_prev ≤ P_cap)
    (hnonneg : ∀ s ∈ Set.Icc 0 h, 0 ≤ P s)
    (hderiv : ∀ s ∈ Set.Icc 0 h, HasDerivAt P (P' s) s)
    (hineq : ∀ s ∈ Set.Icc 0 h, P' s + D * P s ≤ G)
    (hcond : P_prev + h * G ≤ P_cap ∨ G ≤ D * P_cap) :
    ∀ t ∈ Set.Icc 0 h, P t ≤ P_cap := by
  intro t ht
  rcases hcond with hstep | hnagumo
  · let Q : ℝ → ℝ := fun s => P s - G * s
    have hQhas : ∀ s ∈ Set.Icc 0 h, HasDerivAt Q (P' s - G) s := by
      intro s hs
      have h1 : HasDerivAt (fun r : ℝ => G * r) G s := by
        simpa using (hasDerivAt_id s).const_mul G
      exact (hderiv s hs).fun_sub h1
    have hQcont : ContinuousOn Q (Set.Icc 0 h) := fun s hs =>
      (hQhas s hs).continuousAt.continuousWithinAt
    have hQdiff : DifferentiableOn ℝ Q (interior (Set.Icc 0 h)) := fun s hs =>
      (hQhas s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hQnonpos : ∀ s ∈ interior (Set.Icc 0 h), deriv Q s ≤ 0 := by
      intro s hs
      have hs' : s ∈ Set.Icc 0 h := interior_subset hs
      rw [(hQhas s hs').deriv]
      have hDP : 0 ≤ D * P s := mul_nonneg hD (hnonneg s hs')
      linarith [hineq s hs']
    have hQanti : AntitoneOn Q (Set.Icc 0 h) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hQcont hQdiff hQnonpos
    have hQt : Q t ≤ Q 0 := hQanti (Set.left_mem_Icc.mpr hh) ht ht.1
    dsimp only [Q] at hQt
    have hGt : G * t ≤ h * G := by
      have := mul_le_mul_of_nonneg_left ht.2 hG
      linarith
    linarith
  · let E : ℝ → ℝ := fun s => Real.exp (D * s) * (P s - P_cap)
    have hEhas : ∀ s ∈ Set.Icc 0 h,
        HasDerivAt E (Real.exp (D * s) * (P' s + D * P s - D * P_cap)) s := by
      intro s hs
      have hmulD : HasDerivAt (fun r : ℝ => D * r) D s := by
        simpa using (hasDerivAt_id s).const_mul D
      have hexp_d : HasDerivAt (fun r : ℝ => Real.exp (D * r)) (Real.exp (D * s) * D) s :=
        (Real.hasDerivAt_exp (D * s)).comp s hmulD
      have hsub_d : HasDerivAt (fun r : ℝ => P r - P_cap) (P' s) s := by
        simpa only [sub_zero] using (hderiv s hs).fun_sub (hasDerivAt_const s P_cap)
      have hprod := hexp_d.fun_mul hsub_d
      have hval :
          Real.exp (D * s) * D * (P s - P_cap) + Real.exp (D * s) * P' s =
            Real.exp (D * s) * (P' s + D * P s - D * P_cap) := by ring
      simpa only [E, hval] using hprod
    have hEcont : ContinuousOn E (Set.Icc 0 h) := fun s hs =>
      (hEhas s hs).continuousAt.continuousWithinAt
    have hEdiff : DifferentiableOn ℝ E (interior (Set.Icc 0 h)) := fun s hs =>
      (hEhas s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hEnonpos : ∀ s ∈ interior (Set.Icc 0 h), deriv E s ≤ 0 := by
      intro s hs
      have hs' : s ∈ Set.Icc 0 h := interior_subset hs
      rw [(hEhas s hs').deriv]
      have hfac : P' s + D * P s - D * P_cap ≤ 0 := by linarith [hineq s hs']
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hfac
    have hEanti : AntitoneOn E (Set.Icc 0 h) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hEcont hEdiff hEnonpos
    have hEt : E t ≤ E 0 := hEanti (Set.left_mem_Icc.mpr hh) ht ht.1
    dsimp only [E] at hEt
    rw [mul_zero, Real.exp_zero, one_mul] at hEt
    have hEt0 : Real.exp (D * t) * (P t - P_cap) ≤ 0 := by linarith
    have hdiff : P t - P_cap ≤ 0 :=
      nonpos_of_mul_nonpos_right hEt0 (Real.exp_pos (D * t))
    linarith

end Navier.HomPolyCapture.Soundness
