import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Arithmetic.IntegerAmgm
import Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks

/-!
# Denominator-Free Integer AM-GM, Schur, and Stengle Positivity Benchmarks

Mechanizes zero-denominator integer AM-GM proofs of Motzkin's sextic, Choi's
3- and 4-variable quartics, the repository's 4-variable `p4Poly` benchmark,
Robinson's ternary sextic (both 6-branch Schur split and 6-square Reznick
identity), and Stengle's odd-power fallback over any linearly ordered ring.
-/

namespace Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

set_option autoImplicit false

open scoped BigOperators
open Max.Arithmetic.IntegerAmgm

/-- Motzkin polynomial `M(x, y) = x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2`. -/
def motzkin (x y : ℝ) : ℝ :=
  x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * x ^ 2 * y ^ 2

/-- H3a (Zero-denominator integer AM-GM proof of Motzkin via `amgm_circuit_nonneg`). -/
theorem motzkin_nonneg_amgm (x y : ℝ) : 0 ≤ motzkin x y := by
  let w : Fin 3 → ℕ := ![1, 1, 1]
  let c : Fin 3 → ℝ := ![1, 1, 1]
  let u : Fin 3 → ℝ := ![x ^ 4 * y ^ 2, x ^ 2 * y ^ 4, 1]
  have hW : ∑ j : Fin 3, w j = 3 := by simp [w, Fin.sum_univ_three]
  have h := amgm_circuit_nonneg (w := w) (c := c) (u := u) (B := 3) (v := x ^ 2 * y ^ 2)
    (fun j => by fin_cases j <;> simp [w])
    (by omega)
    (fun j => by fin_cases j <;> simp [c])
    (fun j => by fin_cases j <;> simp [u] <;> positivity)
    (by norm_num)
    (by
      rw [hW, Fin.prod_univ_three]
      simp only [u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one, mul_one]
      rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 * y ^ 2)]
      ring)
    (by
      rw [hW, Fin.prod_univ_three, Fin.prod_univ_three]
      simp [w, c])
  have hsum : ∑ j : Fin 3, c j * u j = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 := by
    simp [c, u, Fin.sum_univ_three]
  rw [hsum, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 * y ^ 2)] at h
  unfold motzkin
  linarith

/-- Dehomogenized Choi polynomial `C(x, y, z) = 1 + x^2 y^2 + y^2 z^2 + z^2 x^2 - 4 x y z`. -/
def choi3 (x y z : ℝ) : ℝ :=
  1 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 - 4 * x * y * z

/-- H3a (Zero-denominator integer AM-GM proof of Choi via `amgm_circuit_nonneg`). -/
theorem choi3_nonneg_amgm (x y z : ℝ) : 0 ≤ choi3 x y z := by
  let w : Fin 4 → ℕ := ![1, 1, 1, 1]
  let c : Fin 4 → ℝ := ![1, 1, 1, 1]
  let u : Fin 4 → ℝ := ![1, x ^ 2 * y ^ 2, y ^ 2 * z ^ 2, z ^ 2 * x ^ 2]
  have hW : ∑ j : Fin 4, w j = 4 := by simp [w, Fin.sum_univ_four]
  have h := amgm_circuit_nonneg (w := w) (c := c) (u := u) (B := 4) (v := x * y * z)
    (fun j => by fin_cases j <;> simp [w])
    (by omega)
    (fun j => by fin_cases j <;> simp [c])
    (fun j => by fin_cases j <;> simp [u] <;> positivity)
    (by norm_num)
    (by
      rw [hW, Fin.prod_univ_four]
      simp only [u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one, one_mul]
      calc |x * y * z| ^ 4 = (|x * y * z| ^ 2) ^ 2 := by ring
        _ = ((x * y * z) ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 2 * y ^ 2 * (y ^ 2 * z ^ 2) * (z ^ 2 * x ^ 2) := by ring)
    (by
      rw [hW, Fin.prod_univ_four, Fin.prod_univ_four]
      simp [w, c])
  have hsum : ∑ j : Fin 4, c j * u j = 1 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 := by
    simp [c, u, Fin.sum_univ_four]
  rw [hsum] at h
  have hle : x * y * z ≤ |x * y * z| := le_abs_self _
  unfold choi3
  linarith

/-- Dehomogenized 3-variable Choi pullback `C(x^2 - 2, y, z) ≥ 0` without denominators. -/
theorem pullback_choi3_nonneg (x y z : ℝ) : 0 ≤ choi3 (x ^ 2 - 2) y z :=
  choi3_nonneg_amgm (x ^ 2 - 2) y z

/-- 4-variable Choi form `C_4(u) = u_0^2 u_1^2 + u_1^2 u_2^2 + u_2^2 u_0^2 + u_3^4 - 4 u_0 u_1 u_2 u_3`. -/
def choi4 (u : Fin 4 → ℝ) : ℝ :=
  (u 0) ^ 2 * (u 1) ^ 2 + (u 1) ^ 2 * (u 2) ^ 2 + (u 2) ^ 2 * (u 0) ^ 2 + (u 3) ^ 4 -
    4 * u 0 * u 1 * u 2 * u 3

theorem choi4_nonneg (u : Fin 4 → ℝ) : 0 ≤ choi4 u := by
  let w : Fin 4 → ℕ := ![1, 1, 1, 1]
  let c : Fin 4 → ℝ := ![1, 1, 1, 1]
  let m : Fin 4 → ℝ :=
    ![(u 0) ^ 2 * (u 1) ^ 2, (u 1) ^ 2 * (u 2) ^ 2, (u 2) ^ 2 * (u 0) ^ 2, (u 3) ^ 4]
  have hW : ∑ j : Fin 4, w j = 4 := by simp [w, Fin.sum_univ_four]
  have h := amgm_circuit_nonneg (w := w) (c := c) (u := m) (B := 4) (v := u 0 * u 1 * u 2 * u 3)
    (fun j => by fin_cases j <;> simp [w])
    (by omega)
    (fun j => by fin_cases j <;> simp [c])
    (fun j => by fin_cases j <;> simp [m] <;> positivity)
    (by norm_num)
    (by
      rw [hW, Fin.prod_univ_four]
      simp only [m, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one]
      calc |u 0 * u 1 * u 2 * u 3| ^ 4 = (|u 0 * u 1 * u 2 * u 3| ^ 2) ^ 2 := by ring
        _ = ((u 0 * u 1 * u 2 * u 3) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (u 0) ^ 2 * (u 1) ^ 2 * ((u 1) ^ 2 * (u 2) ^ 2) *
            ((u 2) ^ 2 * (u 0) ^ 2) * (u 3) ^ 4 := by ring)
    (by
      rw [hW, Fin.prod_univ_four, Fin.prod_univ_four]
      simp [w, c])
  have hsum : ∑ j : Fin 4, c j * m j =
      (u 0) ^ 2 * (u 1) ^ 2 + (u 1) ^ 2 * (u 2) ^ 2 + (u 2) ^ 2 * (u 0) ^ 2 + (u 3) ^ 4 := by
    simp [c, m, Fin.sum_univ_four]
  rw [hsum] at h
  have hle : u 0 * u 1 * u 2 * u 3 ≤ |u 0 * u 1 * u 2 * u 3| := le_abs_self _
  unfold choi4
  linarith

/-- H3a (Zero-denominator integer AM-GM proof of the repository's 4-variable `p4Poly` benchmark):
combines `choi4_nonneg` at `![x^2 - 2, y, z, w]` with nonnegativity of the four even powers
`(x^2 - 2)^4 + y^6 + z^6 + w^6`. -/
theorem p4Poly_nonneg_amgm (x y z w : ℝ) :
    0 ≤ Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.p4Poly x y z w := by
  have hchoi : 0 ≤ choi4 ![x ^ 2 - 2, y, z, w] := choi4_nonneg ![x ^ 2 - 2, y, z, w]
  have heq :
      Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.p4Poly x y z w =
        choi4 ![x ^ 2 - 2, y, z, w] + (x ^ 2 - 2) ^ 4 + y ^ 6 + z ^ 6 + w ^ 6 := by
    simp [Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.p4Poly,
      Max.Hypotheses.NonSos.DegenerateZerosAndPullbacks.choiForm, choi4]
    ring
  rw [heq]
  have heven : 0 ≤ (x ^ 2 - 2) ^ 4 + y ^ 6 + z ^ 6 + w ^ 6 := by positivity
  linarith

/-- Robinson ternary sextic `R(x, y, z)`. -/
def robinson (x y z : ℝ) : ℝ :=
  x ^ 6 + y ^ 6 + z ^ 6 -
    (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + y ^ 4 * z ^ 2 + y ^ 2 * z ^ 4 +
      z ^ 4 * x ^ 2 + z ^ 2 * x ^ 4) + 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- H3a (Positive 6-branch Schur split): `R(x, y, z) ≥ 0` everywhere on `ℝ³`. -/
theorem robinson_schur_identity (x y z : ℝ) :
    robinson x y z =
      (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2 - z ^ 2) +
        z ^ 2 * (x ^ 2 - z ^ 2) * (y ^ 2 - z ^ 2) := by
  unfold robinson
  ring

private lemma robinson_nonneg_of_ordered {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : c ≤ b) (h2 : b ≤ a) :
    0 ≤ (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
  have h3 : 0 ≤ a + b - c := by linarith
  have h4 : 0 ≤ a - c := by linarith
  have h5 : 0 ≤ b - c := by linarith
  have h6 : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg (sq_nonneg _) h3
  have h7 : 0 ≤ c * (a - c) * (b - c) := mul_nonneg (mul_nonneg hc h4) h5
  linarith

theorem robinson_nonneg (x y z : ℝ) : 0 ≤ robinson x y z := by
  have hsym_xy : ∀ a b c : ℝ, robinson a b c = robinson b a c := fun a b c => by
    unfold robinson; ring
  have hsym_yz : ∀ a b c : ℝ, robinson a b c = robinson a c b := fun a b c => by
    unfold robinson; ring
  have hcore : ∀ a b c : ℝ, c ^ 2 ≤ b ^ 2 → b ^ 2 ≤ a ^ 2 → 0 ≤ robinson a b c := by
    intro a b c hcb hba
    rw [robinson_schur_identity]
    exact robinson_nonneg_of_ordered (sq_nonneg a) (sq_nonneg c) hcb hba
  rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
  · rcases le_total (y ^ 2) (z ^ 2) with hyz | hzy
    · rw [hsym_xy, hsym_yz, hsym_xy]
      exact hcore z y x hxy hyz
    · rcases le_total (x ^ 2) (z ^ 2) with hxz | hzx
      · rw [hsym_xy, hsym_yz]
        exact hcore y z x hxz hzy
      · rw [hsym_xy]
        exact hcore y x z hzx hxy
  · rcases le_total (x ^ 2) (z ^ 2) with hxz | hzx
    · rw [hsym_yz, hsym_xy]
      exact hcore z x y hyx hxz
    · rcases le_total (y ^ 2) (z ^ 2) with hyz | hzy
      · rw [hsym_yz]
        exact hcore x z y hyz hzx
      · exact hcore x y z hzy hyx

/-- H3a (Positive 6-square Reznick multiplier identity for Robinson). -/
theorem robinson_reznick_six_squares (x y z : ℝ) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2) * robinson x y z =
      ((x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - z ^ 2)) ^ 2 +
      ((y ^ 2 - z ^ 2) * (y ^ 2 + z ^ 2 - x ^ 2)) ^ 2 +
      ((z ^ 2 - x ^ 2) * (z ^ 2 + x ^ 2 - y ^ 2)) ^ 2 +
      2 * (x * y * (x ^ 2 - y ^ 2)) ^ 2 +
      2 * (y * z * (y ^ 2 - z ^ 2)) ^ 2 +
      2 * (z * x * (z ^ 2 - x ^ 2)) ^ 2 := by
  unfold robinson
  ring

/-- H3a (Stengle odd-power fallback): in any linearly ordered commutative ring,
`f^(2 * μ + 1) + a1 * f = a2` with `a1, a2 ≥ 0` forces `0 ≤ f` with zero topology. -/
theorem stengle_odd_power_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {f a1 a2 : R} (μ : ℕ) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (heq : f ^ (2 * μ + 1) + a1 * f = a2) :
    0 ≤ f := by
  by_contra hlt
  push Not at hlt
  have hpow : f ^ (2 * μ + 1) < 0 := by
    rw [pow_succ, pow_mul]
    have hsq : 0 < (f ^ 2) ^ μ := pow_pos (by rw [sq]; exact mul_self_pos.mpr (ne_of_lt hlt)) μ
    exact mul_neg_of_pos_of_neg hsq hlt
  have hmul : a1 * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha1 (le_of_lt hlt)
  linarith

end Max.Hypotheses.Sonc.IntegerAmgmBenchmarks
