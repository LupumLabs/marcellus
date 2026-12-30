import Max.Hypotheses.PolyMax.Meridian.Layers.Basic
import Mathlib.Analysis.Analytic.Binomial

/-! # The angular polynomial of a meridional Coulomb layer

The two binomial series have exponents one half and three halves.
Reading each degree from low to high powers of the complex variable
gives strictly decreasing positive coefficients. Multiplication by
one minus the angular variable witnesses exclusion of the log cut.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Finset Complex Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

private theorem step (a : ℝ) (j : ℕ) :
    (j + 1 : ℝ) * Ring.multichoose a (j+1) = Ring.multichoose a j * (a+j) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (j+1)
  rw [ascPochhammer_succ_right, Polynomial.smeval_mul,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Nat.factorial_succ] at h
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Polynomial.smeval_add,
    Polynomial.smeval_X, Polynomial.smeval_natCast] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j.factorial : ℝ) ≠ 0)
  linear_combination h

private theorem pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < Ring.multichoose a j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := step a j
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos ih (by positivity) :
      (j + 1 : ℝ) * Ring.multichoose a (j+1) > 0) (by positivity)

def coeff (k j : ℕ) : ℝ :=
  Ring.multichoose (1/2 : ℝ) j * Ring.multichoose (3/2 : ℝ) (k-j)

theorem coeff_pos (k j : ℕ) : 0 < coeff k j :=
  mul_pos (pos (by norm_num) _) (pos (by norm_num) _)

theorem coeff_lt {k j : ℕ} (h : j < k) : coeff k (j+1) < coeff k j := by
  let m := k - (j+1)
  have e : k-j = m+1 := by unfold m; omega
  unfold coeff
  rw [e]
  refine mul_lt_mul ?_ (le_of_lt ?_) (pos (by norm_num) _) (pos (by norm_num) _).le
  · apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ j+1)
    rw [step]
    nlinarith [pos (a := 1/2) (by norm_num) j]
  · apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ m+1)
    rw [step]
    nlinarith [pos (a := 3/2) (by norm_num) m]

def layer (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (k+1), (coeff k j : ℂ) * z^j * (conj z)^(k-j)

def angular (k : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (k+1), (coeff k j : ℂ) * w^j

theorem continuous_layer (k : ℕ) : Continuous (layer k) := by unfold layer; fun_prop

theorem continuous_angular (k : ℕ) : Continuous (angular k) := by unfold angular; fun_prop

theorem layer_factor (k : ℕ) {z : ℂ} (nz : z ≠ 0) :
    layer k z = (conj z)^k * angular k (z / conj z) := by
  unfold layer angular
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have nc : conj z ≠ 0 := by simpa using nz
  rw [div_pow, pow_sub₀ _ nc h]
  ring

private theorem re_lt {w : ℂ} (hw : ‖w‖ = 1) (ne : w ≠ 1) : w.re < 1 := by
  refine lt_of_le_of_ne ((re_le_norm w).trans_eq hw) fun e => ne ?_
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply, hw, e] at h
  exact Complex.ext e (show w.im = 0 by nlinarith)

private theorem positive_aux (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1) (ne : w ≠ 1)
    (n : ℕ) (hn : n ≤ k) :
    let y := ((1-w) * ∑ j ∈ range (n+1), (coeff k j : ℂ) * w^j).re
    coeff k n * (1 - (w^(n+1)).re) ≤ y ∧
    (n ≠ 0 → coeff k n * (1 - (w^(n+1)).re) < y) := by
  induction n with
  | zero => simp [mul_re, mul_comm]
  | succ n ih =>
    specialize ih (by omega)
    have step' : coeff k (n+1) * (1-(w^(n+1)).re) <
        ((1-w) * ∑ j ∈ range (n+1), (coeff k j : ℂ) * w^j).re := by
      have lt := coeff_lt (show n < k by omega)
      by_cases h : n = 0
      · subst n
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right lt (sub_pos.mpr
          (by simpa using re_lt hw ne))) ih.1
      · have le : (w^(n+1)).re ≤ 1 := (re_le_norm _).trans_eq (by rw [norm_pow,hw,one_pow])
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right lt.le (sub_nonneg.mpr le)) (ih.2 h)
    rw [sum_range_succ, mul_add, add_re,
      show (1-w) * (↑(coeff k (n+1)) * w^(n+1)) =
        ↑(coeff k (n+1)) * (w^(n+1) - w^(n+1+1)) by ring]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re] at step' ⊢
    constructor <;> intros <;> linarith

theorem angular_slit (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : angular k w ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases ne : w = 1
  · subst w
    left
    simp only [angular, one_pow, mul_one, re_sum, ofReal_re]
    exact sum_pos (fun j _ => coeff_pos k j) nonempty_range_add_one
  have strict : 0 < ((1-w) * angular k w).re := by
    have f := positive_aux k hw ne k le_rfl
    by_cases h : k = 0
    · subst k
      refine lt_of_lt_of_le ?_ f.1
      simpa using mul_pos (coeff_pos 0 0) (sub_pos.mpr (re_lt hw ne))
    have le : (w^(k+1)).re ≤ 1 := (re_le_norm _).trans_eq (by rw [norm_pow,hw,one_pow])
    exact lt_of_le_of_lt (mul_nonneg (coeff_pos _ _).le (sub_nonneg.mpr le)) (f.2 h)
  apply or_iff_not_imp_right.mpr
  intro h
  rw [mul_re, not_ne_iff.mp h, mul_zero, sub_zero, sub_re, one_re] at strict
  exact pos_of_mul_pos_right strict (sub_pos.mpr (re_lt hw ne)).le

/-- A uniform margin from the logarithm cut. In particular the angular
factor stays uniformly away from zero, including at the two axis rays. -/
theorem angular_margin (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ u : ℂ,
      ‖u - angular k w‖ < ε → u ∈ slitPlane := by
  have h : ∀ᶠ e : ℂ in 𝓝 0, ∀ w ∈ Metric.sphere (0 : ℂ) 1, e + angular k w ∈ slitPlane := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    apply (continuous_fst.add ((continuous_angular k).comp continuous_snd)).continuousAt.eventually
    exact isOpen_slitPlane.mem_nhds (by
      simpa using angular_slit k (mem_sphere_zero_iff_norm.mp hw))
  obtain ⟨ε,hε,good⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,fun w hw u hu => ?_⟩
  simpa using good (a := u - angular k w) (Metric.mem_ball.mpr (by simpa using hu))
    w (mem_sphere_zero_iff_norm.mpr hw)

theorem layer_mul_pow (k : ℕ) {z : ℂ} (nz : z ≠ 0) :
    layer k z * z^k = (‖z‖ : ℂ)^(2*k) * angular k (z / conj z) := by
  rw [layer_factor k nz, mul_right_comm, ← mul_pow, Complex.conj_mul', pow_mul]

theorem layer_smul (k : ℕ) (r : ℝ) (z : ℂ) :
    layer k (r*z) = (r : ℂ)^k * layer k z := by
  unfold layer
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have eq : (r : ℂ) ^ k = (r : ℂ)^j * (r : ℂ)^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [eq, map_mul, conj_ofReal, mul_pow, mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Meridian.Layers
