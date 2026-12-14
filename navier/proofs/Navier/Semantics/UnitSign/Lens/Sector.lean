import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Sector lemma (report section 2.1): a real polynomial of formal degree `R` with nonnegative
coefficients and a positive constant term has no zero `v` with `|arg v| < π / R`. Rotating
`Q(v) = ∑ c_k r^k e^{i k θ}` by `e^{-i R θ / 2}` gives real part `∑ c_k r^k cos ((k - R/2) θ)`,
and every cosine is positive since `|(k - R/2) θ| ≤ R |θ| / 2 < π / 2`. Only the constant
term needs to be positive; the leading coefficient may vanish (formal degree above the degree).

The open sector is sharp: `1 + X^R` vanishes at `e^{i π / R}` on the boundary ray.

The angle of the cell coordinate `v = (z - a) / (b - z)` of a point `z = x + i y` with
`a < x < b`, `y > 0` is `arctan (y / (x - a)) + arctan (y / (b - x))`, at most
`y / (x - a) + y / (b - x)`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Complex Finset

set_option autoImplicit false

noncomputable section

namespace Lens

/-- One rotated term: `re (e^{-i R θ / 2} (r e^{i θ})^k) = r^k cos ((k - R/2) θ)`. -/
theorem rotated_re (R k : ℕ) (r θ : ℝ) :
    (exp (((-(R * θ / 2) : ℝ) : ℂ) * I) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ k).re =
      r ^ k * Real.cos ((k - R / 2) * θ) := by
  have h : exp (((-(R * θ / 2) : ℝ) : ℂ) * I) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ k =
      ((r ^ k : ℝ) : ℂ) * exp ((((k - R / 2) * θ : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Cosines on the sector: `|(k - R/2) θ| < π / 2` for `k ≤ R` and `|θ| < π / R`. -/
theorem cos_pos_sector {R k : ℕ} (hk : k ≤ R) {θ : ℝ} (hθ : |θ| < Real.pi / R) :
    0 < Real.cos ((k - R / 2) * θ) := by
  have hR : (0 : ℝ) < R := by
    rcases Nat.eq_zero_or_pos R with rfl | h
    · simp only [Nat.cast_zero, div_zero] at hθ
      exact absurd hθ (not_lt.mpr (abs_nonneg θ))
    · exact_mod_cast h
  have hk' : (k : ℝ) ≤ R := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcoef : |(k : ℝ) - R / 2| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hprod : |((k : ℝ) - R / 2) * θ| < Real.pi / 2 := by
    rw [abs_mul]
    calc |(k : ℝ) - R / 2| * |θ| ≤ R / 2 * |θ| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg θ)
      _ < R / 2 * (Real.pi / R) := mul_lt_mul_of_pos_left hθ (by positivity)
      _ = Real.pi / 2 := by field_simp
  obtain ⟨h1, h2⟩ := abs_lt.mp hprod
  exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

theorem sector_ne_zero {R : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ R)
    (hcoeff : ∀ k, 0 ≤ Q.coeff k) (h0 : 0 < Q.coeff 0) {v : ℂ}
    (hv : |v.arg| < Real.pi / R) : aeval v Q ≠ 0 := by
  set θ := v.arg
  set r := ‖v‖
  have hv' : v = (r : ℂ) * exp ((θ : ℂ) * I) := (norm_mul_exp_arg_mul_I v).symm
  have hsum : aeval v Q = ∑ k ∈ range (R + 1), (Q.coeff k : ℂ) * v ^ k := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul]
  have hterm (k : ℕ) :
      (exp (((-(R * θ / 2) : ℝ) : ℂ) * I) * ((Q.coeff k : ℂ) * v ^ k)).re =
        Q.coeff k * (r ^ k * Real.cos ((k - R / 2) * θ)) := by
    rw [mul_left_comm, re_ofReal_mul, hv', rotated_re]
  have hpos : 0 < (exp (((-(R * θ / 2) : ℝ) : ℂ) * I) * aeval v Q).re := by
    rw [hsum, mul_sum, re_sum]
    simp_rw [hterm]
    refine sum_pos' (fun k hk => ?_) ⟨0, mem_range.mpr (Nat.succ_pos R), ?_⟩
    · have hk' : k ≤ R := Nat.le_of_lt_succ (mem_range.mp hk)
      exact mul_nonneg (hcoeff k) (mul_nonneg (pow_nonneg (norm_nonneg v) k)
        (cos_pos_sector hk' hv).le)
    · rw [pow_zero, one_mul]
      exact mul_pos h0 (cos_pos_sector (Nat.zero_le R) hv)
  intro hzero
  rw [hzero, mul_zero, zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem boundary_arg {R : ℕ} (hR : 0 < R) :
    (exp (((Real.pi / R : ℝ) : ℂ) * I)).arg = Real.pi / R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpi := Real.pi_pos
  rw [arg_exp_mul_I, toIocMod_eq_self]
  constructor
  · have : 0 < Real.pi / R := by positivity
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem boundary_root {R : ℕ} (hR : 0 < R) :
    aeval (exp (((Real.pi / R : ℝ) : ℂ) * I)) (1 + X ^ R : ℝ[X]) = 0 := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [map_add, map_one, map_pow, aeval_X, ← exp_nat_mul,
    show (R : ℂ) * (((Real.pi / R : ℝ) : ℂ) * I) = Real.pi * I by push_cast; field_simp,
    exp_pi_mul_I]
  ring

theorem arctan_le_self {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  have h0 : 0 < Real.arctan t := Real.arctan_pos.mpr ht
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.lt_tan h0 h1
  rw [Real.tan_arctan] at h2
  exact h2.le

theorem arg_eq_arctan {w : ℂ} (h : 0 < w.re) : w.arg = Real.arctan (w.im / w.re) := by
  rw [arg_of_re_nonneg h.le, Real.arctan_eq_arcsin]
  congr 1
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw => by simp [hw] at h
  have hs : √(1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linear_combination hn
  rw [hs]
  field_simp

/-- The angle of the cell coordinate `(z - a) / (b - z)` for `z` above the open cell. -/
theorem cell_arg {a b : ℝ} {z : ℂ} (hxa : a < z.re) (hxb : z.re < b) (hy : 0 < z.im) :
    ((z - a) / (b - z)).arg = Real.arctan (z.im / (z.re - a)) +
      Real.arctan (z.im / (b - z.re)) := by
  have hza : z - a ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hbz : (b : ℂ) - z ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hn : 0 < Complex.normSq ((b : ℂ) - z) := Complex.normSq_pos.mpr hbz
  have h1 : (z - a).arg = Real.arctan (z.im / (z.re - a)) := by
    rw [arg_eq_arctan (by simpa using hxa)]
    simp
  have h2 : ((b : ℂ) - z)⁻¹.arg = Real.arctan (z.im / (b - z.re)) := by
    have hre : 0 < (((b : ℂ) - z)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos (by simpa using hxb) hn
    rw [arg_eq_arctan hre, Complex.inv_re, Complex.inv_im]
    congr 1
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have ha := Real.arctan_pos.mpr (div_pos hy (sub_pos.mpr hxa))
  have hb := Real.arctan_pos.mpr (div_pos hy (sub_pos.mpr hxb))
  have ha' := Real.arctan_lt_pi_div_two (z.im / (z.re - a))
  have hb' := Real.arctan_lt_pi_div_two (z.im / (b - z.re))
  rw [div_eq_mul_inv, arg_mul hza (inv_ne_zero hbz), h1, h2]
  rw [h1, h2]
  constructor <;> linarith [Real.pi_pos]

end Lens

open Lens

/-- Sector lemma: a real polynomial of formal degree `R` (`natDegree Q ≤ R`) with nonnegative
coefficients and a positive constant term has no zero `v` with `|arg v| < π / R`. -/
theorem sector_root_free {R : ℕ} {Q : ℝ[X]} (hdeg : Q.natDegree ≤ R)
    (hcoeff : ∀ k, 0 ≤ Q.coeff k) (h0 : 0 < Q.coeff 0) {v : ℂ}
    (hv : |v.arg| < Real.pi / R) : aeval v Q ≠ 0 :=
  sector_ne_zero hdeg hcoeff h0 hv

/-- Sharpness of the open sector: `1 + X^R` has degree `R`, nonnegative coefficients, constant
and leading coefficient `1`, and the zero `e^{i π / R}` of argument exactly `π / R`; so for every
`φ > π / R` the sector `|arg v| < φ` contains a zero. -/
theorem sector_sharp {R : ℕ} (hR : 0 < R) :
    (1 + X ^ R : ℝ[X]).natDegree = R ∧ (∀ k, 0 ≤ (1 + X ^ R : ℝ[X]).coeff k) ∧
      (1 + X ^ R : ℝ[X]).coeff 0 = 1 ∧ (1 + X ^ R : ℝ[X]).leadingCoeff = 1 ∧
      aeval (exp (((Real.pi / R : ℝ) : ℂ) * I)) (1 + X ^ R : ℝ[X]) = 0 ∧
      (exp (((Real.pi / R : ℝ) : ℂ) * I)).arg = Real.pi / R ∧
      ∀ φ : ℝ, Real.pi / R < φ →
        ∃ v : ℂ, |v.arg| < φ ∧ aeval v (1 + X ^ R : ℝ[X]) = 0 := by
  have hcomm : (1 + X ^ R : ℝ[X]) = X ^ R + C 1 := by rw [C_1, add_comm]
  have hpos : 0 < Real.pi / R := by have := Real.pi_pos; positivity
  refine ⟨by rw [hcomm, natDegree_X_pow_add_C], fun k => ?_, ?_, ?_, boundary_root hR,
    boundary_arg hR, fun φ hφ => ⟨_, ?_, boundary_root hR⟩⟩
  · rw [coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> norm_num
  · rw [coeff_add, coeff_one, coeff_X_pow, if_pos rfl, if_neg (Nat.pos_iff_ne_zero.mp hR).symm]
    norm_num
  · rw [hcomm, leadingCoeff_X_pow_add_C hR]
  · rw [boundary_arg hR, abs_of_pos hpos]
    exact hφ

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.sector_root_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.sector_root_free

/-- info: 'Navier.Semantics.UnitSign.Lens.cell_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Lens.cell_arg

/-- info: 'Navier.Semantics.UnitSign.sector_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.sector_sharp
