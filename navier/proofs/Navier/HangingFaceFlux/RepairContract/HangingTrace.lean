import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Order.Interval.Set.Infinite
import Navier.HangingFaceFlux.FrozenTrace.Flux

/-! Exact dyadic half-edge admission and failures of aggregate balance. -/

open MeasureTheory Polynomial Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract

noncomputable section

section Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The parent parameter runs from 0 to 1. Each half has its own parameter on [0,1]. -/
def lowerHalf (p : K[X]) : K[X] := p.comp (C (1 / 2) * X)

def upperHalf (p : K[X]) : K[X] := p.comp (C (1 / 2) * (X + 1))

/-- Recover the parent normal polynomial from the entire lower trace. -/
def coarseFromLower (lower : K[X]) : K[X] := lower.comp (C 2 * X)

@[simp] theorem coarseFromLower_lowerHalf (p : K[X]) : coarseFromLower (lowerHalf p) = p := by
  simp only [coarseFromLower, lowerHalf, comp_assoc, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul]
  norm_num

@[simp] theorem lowerHalf_coarseFromLower (lower : K[X]) : lowerHalf (coarseFromLower lower) = lower := by
  simp only [lowerHalf, coarseFromLower, comp_assoc, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul]
  norm_num

@[simp] theorem upperHalf_coarseFromLower (lower : K[X]) :
    upperHalf (coarseFromLower lower) = taylor 1 lower := by
  simp only [upperHalf, coarseFromLower, taylor_apply, C_1, comp_assoc, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul]
  norm_num

theorem upperHalf_eq_translate (p : K[X]) : upperHalf p = taylor 1 (lowerHalf p) := by
  rw [← upperHalf_coarseFromLower, coarseFromLower_lowerHalf]

/-- The parent restriction has a unique inverse on compatible ordered half traces. -/
theorem compatible_halves_iff (lower upper : K[X]) :
    (∃! p, lowerHalf p = lower ∧ upperHalf p = upper) ↔ upper = taylor 1 lower := by
  constructor
  · rintro ⟨p, ⟨hl, hu⟩, _⟩
    rw [← hl, ← hu, ← upperHalf_eq_translate]
  · intro h
    refine ⟨coarseFromLower lower, ⟨lowerHalf_coarseFromLower _, ?_⟩, ?_⟩
    · rw [upperHalf_coarseFromLower, h]
    · intro p hp
      rw [← hp.1, coarseFromLower_lowerHalf]

omit [CharZero K] in
private theorem degree_linear_scale (c : K) (hc : c ≠ 0) : (C c * X).natDegree = 1 := by
  rw [natDegree_mul (C_ne_zero.mpr hc) X_ne_zero, natDegree_C, natDegree_X, zero_add]

@[simp] theorem degree_lowerHalf (p : K[X]) : (lowerHalf p).natDegree = p.natDegree := by
  rw [lowerHalf, natDegree_comp, degree_linear_scale _ (by norm_num), mul_one]

@[simp] theorem degree_coarseFromLower (p : K[X]) : (coarseFromLower p).natDegree = p.natDegree := by
  rw [coarseFromLower, natDegree_comp, degree_linear_scale _ (by norm_num), mul_one]

/-- With represented degree bounds, checking the k+1 translated coefficients is sufficient. -/
theorem compatible_halves_of_degree_iff (k : ℕ) (lower upper : K[X])
    (hl : lower.natDegree ≤ k) (hu : upper.natDegree ≤ k) :
    (∃ p, p.natDegree ≤ k ∧ lowerHalf p = lower ∧ upperHalf p = upper) ↔
      ∀ j : Fin (k + 1), upper.coeff j = (taylor 1 lower).coeff j := by
  constructor
  · rintro ⟨p, _, hpl, hpu⟩ j
    rw [← hpl, ← hpu, ← upperHalf_eq_translate]
  · intro h
    refine ⟨coarseFromLower lower, by simpa using hl, lowerHalf_coarseFromLower _, ?_⟩
    rw [upperHalf_coarseFromLower]
    ext j
    by_cases hj : j ≤ k
    · exact (h ⟨j, Nat.lt_succ_of_le hj⟩).symm
    · have hi : k < j := Nat.lt_of_not_ge hj
      rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)]
      simpa using hl.trans_lt hi

omit [CharZero K] in
/-- The coefficient check can use a fixed loop and the binomial translation weights. -/
theorem translated_coeff_of_degree (p : K[X]) {k : ℕ} (hp : p.natDegree ≤ k) (j : ℕ) :
    (taylor 1 p).coeff j = ∑ i ∈ Finset.range (k + 1), (i.choose j : K) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply]
  simp only [Polynomial.sum_def, eval_finsetSum, eval_monomial, one_pow, mul_one]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hp))
  · intro i _ hi
    rw [notMem_support_iff.mp hi, mul_zero]

/-- Degree-one admission is one exact coefficient addition and two comparisons. -/
theorem affine_halves_iff (a b c d : K) :
    (∃! p, lowerHalf p = C a + C b * X ∧ upperHalf p = C c + C d * X) ↔
      c = a + b ∧ d = b := by
  rw [compatible_halves_iff]
  have translate : taylor 1 (C a + C b * X) = C (a + b) + C b * X := by
    simp only [taylor_apply, C_1, add_comp, C_comp, mul_comp, X_comp, C_add]
    ring
  rw [translate]
  constructor
  · intro h
    constructor
    · simpa using congrArg (fun p : K[X] => p.coeff 0) h
    · simpa using congrArg (fun p : K[X] => p.coeff 1) h
  · rintro ⟨rfl, rfl⟩
    rfl

end Polynomial

/-- Two constant opposing half traces conserve the coarse total and have no parent polynomial. -/
theorem aggregate_balance_counterexample :
    ((∫ _ : ℝ in 0..(1 / 2 : ℝ), (1 : ℝ)) + (∫ _ : ℝ in (1 / 2 : ℝ)..1, (-1 : ℝ))) = 0 ∧
      ¬ ∃ p : ℝ[X], lowerHalf p = 1 ∧ upperHalf p = -1 := by
  constructor
  · norm_num [intervalIntegral.integral_const]
  · rintro ⟨p, hl, hu⟩
    rw [upperHalf_eq_translate, hl] at hu
    norm_num at hu

/-- A zero polynomial trace on any positive-length frozen portion fixes the entire coarse trace. -/
theorem trace_zero_of_open_interval (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : ∀ y ∈ Ioo a b, p.eval y = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  exact (Set.Ioo_infinite hab).mono fun _ hy => h _ hy

open FrozenTrace

/-- The coarse west cell and just its lower fine neighbor form the partially frozen patch. -/
theorem partial_freeze_net_balance :
    (∫ _ : ℂ in (square west).cell, (1 : ℝ)) +
      (∫ _ : ℂ in (square (.inr (0, 0))).cell, (-4 : ℝ)) = 0 := by
  rw [Square.integral_one]
  calc
    _ = (square west).side ^ 2 +
        (-4 : ℝ) * ∫ _ : ℂ in (square (.inr (0, 0))).cell, (1 : ℝ) := by
      rw [← integral_const_mul]
      simp
    _ = 0 := by
      rw [Square.integral_one]
      norm_num [square, west, oldSquare, childSquare]

/-- Freezing the upper right half to zero forces zero flux on the lower half too.
The unit load on the coarse leaf cannot then satisfy its divergence identity. -/
theorem partial_freeze_impossible {t : ℂ → ℂ} {p : ℝ[X]} {U : Set ℂ}
    (hU : IsOpen U) (hbox : (square west).closed ⊆ U) (smooth : ContDiffOn ℝ 1 t U)
    (divergence : EqOn (planarDivergence t) (fun _ => 1) (square west).interior)
    (left : ∀ y ∈ Icc (1 : ℝ) 2, (t ⟨0, y⟩).re = 0)
    (bottom : ∀ x ∈ Icc (0 : ℝ) 1, (t ⟨x, 1⟩).im = 0)
    (top : ∀ x ∈ Icc (0 : ℝ) 1, (t ⟨x, 2⟩).im = 0)
    (right : ∀ y ∈ Icc (1 : ℝ) 2, (t ⟨1, y⟩).re = p.eval y)
    (upperFrozen : ∀ y ∈ Icc (3 / 2 : ℝ) 2, (t ⟨1, y⟩).re = 0) : False := by
  have hp : p = 0 :=
    trace_zero_of_open_interval p (a := 3 / 2) (b := 2) (by norm_num) fun y hy => by
      rw [← right y ⟨by linarith [hy.1], hy.2.le⟩, upperFrozen y ⟨hy.1.le, hy.2.le⟩]
  have rightZero : ∀ y ∈ Icc (1 : ℝ) 2, (t ⟨1, y⟩).re = 0 := by
    intro y hy
    rw [right y hy, hp, eval_zero]
  have hrectangle : Icc (0 : ℝ) 1 ×ℂ Icc (1 : ℝ) 2 ⊆ U := by
    norm_num [square, Square.closed, Square.right, Square.top, west, oldSquare] at hbox
    exact hbox
  have fluxBalance := integral_planarDivergence_box
    (F := t) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) hU hrectangle smooth
  have edgeZero {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = 0) :
      (∫ x in a..b, f x) = 0 := by
    calc
      _ = ∫ _ : ℝ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rwa [uIcc_of_le hab]
      _ = 0 := intervalIntegral.integral_zero
  rw [edgeZero (by norm_num) rightZero, edgeZero (by norm_num) left,
    edgeZero (by norm_num) top, edgeZero (by norm_num) bottom] at fluxBalance
  have hvolume : (∫ z in (square west).closed, planarDivergence t z) = 1 := by
    let s := square west
    calc
      _ = ∫ z in s.interior, planarDivergence t z :=
        setIntegral_congr_set (s.cell_ae_closed.symm.trans s.cell_ae_interior)
      _ = ∫ _ : ℂ in s.interior, (1 : ℝ) := setIntegral_congr_fun s.measurable_interior divergence
      _ = ∫ _ : ℂ in s.cell, (1 : ℝ) := setIntegral_congr_set s.cell_ae_interior.symm
      _ = 1 := by rw [Square.integral_one]; norm_num [s, square, west, oldSquare]
  have one : (∫ z in Icc (0 : ℝ) 1 ×ℂ Icc (1 : ℝ) 2, planarDivergence t z) = 1 := by
    norm_num [square, Square.closed, Square.right, Square.top, west, oldSquare] at hvolume
    exact hvolume
  linarith

end

end Navier.HangingFaceFlux.RepairContract
