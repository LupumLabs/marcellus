import Navier.Semantics.CartesianProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Finite squared-norm pressure bounds. Coercivity is an explicit premise here;
the periodic source topology discharges it separately. No floating enclosure or
native acceptance claim follows from these exact-real implications alone.
-/

namespace Navier.Semantics.PressureBounds

open Finset

noncomputable section

variable {cells faces : ℕ}

def squareSum (q : Fin cells → ℝ) : ℝ := ∑ i, q i ^ 2

def mean (q : Fin cells → ℝ) : ℝ := (∑ i, q i) / cells

def centered (q : Fin cells → ℝ) : Fin cells → ℝ := fun i => q i - mean q

def reanchor (q : Fin cells → ℝ) (anchor : Fin cells) : Fin cells → ℝ :=
  fun i => q i - q anchor

theorem squareSum_nonnegative (q : Fin cells → ℝ) : 0 ≤ squareSum q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem centered_total (positive : 0 < cells) (q : Fin cells → ℝ) :
    ∑ i, centered q i = 0 := by
  have nonzero : (cells : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)
  simp only [centered, mean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem reanchor_centered (q : Fin cells → ℝ) (anchor : Fin cells) :
    reanchor (centered q) anchor = reanchor q anchor := by
  funext i
  simp only [reanchor, centered]
  ring

theorem squareSum_reanchor (q : Fin cells → ℝ) (zero_total : ∑ i, q i = 0)
    (anchor : Fin cells) :
    squareSum (reanchor q anchor) = squareSum q + cells * q anchor ^ 2 := by
  have expand (i : Fin cells) : (q i - q anchor) ^ 2 =
      q i ^ 2 - 2 * q anchor * q i + q anchor ^ 2 := by ring
  simp only [squareSum, reanchor, expand, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, zero_total, mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem mean_zero_evaluation (positive : 0 < cells) (q : Fin cells → ℝ)
    (zero_total : ∑ i, q i = 0) (anchor : Fin cells) :
    cells * q anchor ^ 2 ≤ (cells - 1 : ℝ) * squareSum q := by
  have removed : (∑ i ∈ univ.erase anchor, q i) = -q anchor := by
    have split := sum_erase_add univ (fun i => q i) (mem_univ anchor)
    rw [zero_total] at split
    linarith
  have removed_squares : (∑ i ∈ univ.erase anchor, q i ^ 2) =
      squareSum q - q anchor ^ 2 := by
    have split := sum_erase_add univ (fun i => q i ^ 2) (mem_univ anchor)
    change _ = squareSum q at split
    linarith
  have count : ((univ.erase anchor).card : ℝ) = cells - 1 := by
    rw [card_erase_of_mem (mem_univ anchor), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have cs := sum_mul_sq_le_sq_mul_sq (univ.erase anchor) (fun i => q i) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one,
    removed, removed_squares, count, neg_sq] at cs
  nlinarith

/-- The factor `cells` is the square of the worst-case anchor amplification. -/
theorem squareSum_reanchor_le (positive : 0 < cells) (q : Fin cells → ℝ)
    (zero_total : ∑ i, q i = 0) (anchor : Fin cells) :
    squareSum (reanchor q anchor) ≤ cells * squareSum q := by
  rw [squareSum_reanchor q zero_total anchor]
  have bound := mean_zero_evaluation positive q zero_total anchor
  linarith

theorem pointwise_reanchor_sq_le (q : Fin cells → ℝ) (anchor i : Fin cells) :
    reanchor q anchor i ^ 2 ≤ 2 * squareSum q := by
  by_cases same : i = anchor
  · simp [reanchor, same, squareSum_nonnegative]
  · have pair : q i ^ 2 + q anchor ^ 2 ≤ squareSum q := by
      have first := single_le_sum (f := fun j : Fin cells => q j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ anchor)
      have second := single_le_sum (s := univ.erase anchor) (f := fun j : Fin cells => q j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨same, mem_univ i⟩)
      have split := sum_erase_add univ (fun j => q j ^ 2) (mem_univ anchor)
      change _ = squareSum q at split
      linarith
    change (q i - q anchor) ^ 2 ≤ _
    nlinarith [sq_nonneg (q i + q anchor)]

def MeanZeroCoercivity (m : CartesianProjection.Model cells faces) (ell : ℝ) : Prop :=
  ∀ q : Fin cells → ℝ, (∑ i, q i = 0) → ell * squareSum q ≤ ∑ f, m.gradient q f ^ 2

theorem gradient_centered (m : CartesianProjection.Model cells faces) (q : Fin cells → ℝ) :
    m.gradient (centered q) = m.gradient q := by
  funext f
  simp only [CartesianProjection.Model.gradient, centered]
  ring

theorem laplacian_centered (m : CartesianProjection.Model cells faces) (q : Fin cells → ℝ) :
    m.laplacian (centered q) = m.laplacian q := by
  unfold CartesianProjection.Model.laplacian
  rw [gradient_centered]

/-- Squared inverse estimate avoids introducing rounded roots or divisions. -/
theorem laplacian_inverse_sq (m : CartesianProjection.Model cells faces)
    (ell : ℝ) (positive : 0 < ell) (coercive : MeanZeroCoercivity m ell)
    (q : Fin cells → ℝ) (zero_total : ∑ i, q i = 0) :
    ell ^ 2 * squareSum q ≤ squareSum (m.laplacian q) := by
  have energy := m.laplacian_energy q
  have lower := coercive q zero_total
  have cs := sum_mul_sq_le_sq_mul_sq univ q (m.laplacian q)
  change (∑ i, q i * m.laplacian q i) ^ 2 ≤
    squareSum q * squareSum (m.laplacian q) at cs
  by_cases zero : squareSum q = 0
  · rw [zero, mul_zero]
    exact squareSum_nonnegative _
  · have norm_positive : 0 < squareSum q := lt_of_le_of_ne (squareSum_nonnegative q) (Ne.symm zero)
    rw [← energy] at lower
    have squared := pow_le_pow_left₀ (by positivity : 0 ≤ ell * squareSum q) lower 2
    have multiplied : squareSum q * (ell ^ 2 * squareSum q) ≤
        squareSum q * squareSum (m.laplacian q) := by nlinarith
    exact (mul_le_mul_iff_right₀ norm_positive).mp (by simpa only [mul_comm] using multiplied)

theorem centered_laplacian_inverse_sq (positive_cells : 0 < cells)
    (m : CartesianProjection.Model cells faces) (ell : ℝ) (positive : 0 < ell)
    (coercive : MeanZeroCoercivity m ell) (q : Fin cells → ℝ) :
    ell ^ 2 * squareSum (centered q) ≤ squareSum (m.laplacian q) := by
  simpa only [laplacian_centered] using
    laplacian_inverse_sq m ell positive coercive (centered q) (centered_total positive_cells q)

theorem scaled_laplacian_inverse_sq (positive_cells : 0 < cells)
    (m : CartesianProjection.Model cells faces) (ell : ℝ) (positive : 0 < ell)
    (coercive : MeanZeroCoercivity m ell) (k : ℝ) (q residual : Fin cells → ℝ)
    (equation : residual = k • m.laplacian q) :
    (k * ell) ^ 2 * squareSum (centered q) ≤ squareSum residual := by
  have lower := centered_laplacian_inverse_sq positive_cells m ell positive coercive q
  have scaled := mul_le_mul_of_nonneg_left lower (sq_nonneg k)
  have residual_norm : squareSum residual = k ^ 2 * squareSum (m.laplacian q) := by
    rw [equation]
    simp only [squareSum, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  rw [residual_norm]
  nlinarith

theorem anchored_scaled_laplacian_inverse_sq (positive_cells : 0 < cells)
    (m : CartesianProjection.Model cells faces) (ell : ℝ) (positive : 0 < ell)
    (coercive : MeanZeroCoercivity m ell) (k : ℝ) (q residual : Fin cells → ℝ)
    (equation : residual = k • m.laplacian q) (anchor : Fin cells) (anchored : q anchor = 0) :
    (k * ell) ^ 2 * squareSum q ≤ cells * squareSum residual := by
  have gauge := squareSum_reanchor_le positive_cells (centered q)
    (centered_total positive_cells q) anchor
  rw [reanchor_centered] at gauge
  have same : reanchor q anchor = q := by funext i; simp [reanchor, anchored]
  rw [same] at gauge
  have scaled := mul_le_mul_of_nonneg_left gauge (sq_nonneg (k * ell))
  have lower := scaled_laplacian_inverse_sq positive_cells m ell positive coercive k q residual equation
  have total := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg cells)
  nlinarith

theorem pointwise_scaled_laplacian_inverse_sq (positive_cells : 0 < cells)
    (m : CartesianProjection.Model cells faces) (ell : ℝ) (positive : 0 < ell)
    (coercive : MeanZeroCoercivity m ell) (k : ℝ) (q residual : Fin cells → ℝ)
    (equation : residual = k • m.laplacian q) (anchor : Fin cells) (anchored : q anchor = 0)
    (i : Fin cells) : (k * ell) ^ 2 * q i ^ 2 ≤ 2 * squareSum residual := by
  have point := pointwise_reanchor_sq_le (centered q) anchor i
  rw [reanchor_centered] at point
  simp only [reanchor, anchored, sub_zero] at point
  have scaled := mul_le_mul_of_nonneg_left point (sq_nonneg (k * ell))
  have lower := scaled_laplacian_inverse_sq positive_cells m ell positive coercive k q residual equation
  linarith

/-- A mean-zero pressure whose anchor conversion attains the factor exactly. -/
def anchorExtremizer (anchor : Fin cells) (i : Fin cells) : ℝ :=
  if i = anchor then cells - 1 else -1

theorem anchorExtremizer_total (anchor : Fin cells) :
    ∑ i, anchorExtremizer anchor i = 0 := by
  have formula (i : Fin cells) : anchorExtremizer anchor i =
      -1 + if i = anchor then (cells : ℝ) else 0 := by
    simp only [anchorExtremizer]
    split_ifs <;> ring
  simp [formula, sum_add_distrib]

theorem anchorExtremizer_squareSum (anchor : Fin cells) :
    squareSum (anchorExtremizer anchor) = cells * (cells - 1 : ℝ) := by
  have formula (i : Fin cells) : anchorExtremizer anchor i ^ 2 =
      1 + if i = anchor then (cells : ℝ) ^ 2 - 2 * cells else 0 := by
    simp only [anchorExtremizer]
    split_ifs <;> ring
  simp only [squareSum, formula, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true]
  ring

theorem anchor_amplification_sharp (anchor : Fin cells) :
    squareSum (reanchor (anchorExtremizer anchor) anchor) =
      cells * squareSum (anchorExtremizer anchor) := by
  rw [squareSum_reanchor _ (anchorExtremizer_total anchor) anchor,
    anchorExtremizer_squareSum]
  simp only [anchorExtremizer, ite_true]
  ring

end
end Navier.Semantics.PressureBounds

/-- info: 'Navier.Semantics.PressureBounds.centered_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.centered_total

/-- info: 'Navier.Semantics.PressureBounds.squareSum_reanchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.squareSum_reanchor

/-- info: 'Navier.Semantics.PressureBounds.mean_zero_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.mean_zero_evaluation

/-- info: 'Navier.Semantics.PressureBounds.squareSum_reanchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.squareSum_reanchor_le

/-- info: 'Navier.Semantics.PressureBounds.pointwise_reanchor_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.pointwise_reanchor_sq_le

/-- info: 'Navier.Semantics.PressureBounds.laplacian_inverse_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.laplacian_inverse_sq

/-- info: 'Navier.Semantics.PressureBounds.scaled_laplacian_inverse_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.scaled_laplacian_inverse_sq

/-- info: 'Navier.Semantics.PressureBounds.anchored_scaled_laplacian_inverse_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.anchored_scaled_laplacian_inverse_sq

/-- info: 'Navier.Semantics.PressureBounds.pointwise_scaled_laplacian_inverse_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.pointwise_scaled_laplacian_inverse_sq

/-- info: 'Navier.Semantics.PressureBounds.anchor_amplification_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PressureBounds.anchor_amplification_sharp
