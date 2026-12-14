import Max.Hypotheses.Electrostatics.TwoShellMoments
import Mathlib.Tactic.Module

/-! # The eighteen-site harmonic formula

The signed-axis and signed-pair rule reproduces all degree-seven harmonic
polynomials precisely when two scalar equations hold. We prove necessity
using explicit harmonic tests in degrees four and six. Sufficiency uses
the dual Laplacian certificate in `TwoShellMoments`. A third test witnesses
failure at degree eight for every positive choice of masses.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

/-- Real part of `(x + i y)^4`. -/
def quartic : Poly := X 4 0 0 + X 0 4 0 + (-6 : ℝ) • X 2 2 0

/-- A cyclic polynomial whose mixed terms cancel the pure fourth powers
and the three mixed quadratic products in the Laplacian. -/
def sextic : Poly := X 6 0 0 + X 0 6 0 + X 0 0 6 +
  (-15 : ℝ) • (X 4 2 0 + X 0 4 2 + X 2 0 4) + (90 : ℝ) • X 2 2 2

/-- Real part of `(x + i y)^8`. -/
def octic : Poly := X 8 0 0 + X 0 8 0 + (-28 : ℝ) • (X 6 2 0 + X 2 6 0) +
  (70 : ℝ) • X 4 4 0

theorem quartic_harmonic : laplacian quartic = 0 := by
  norm_num [quartic, laplacian_X, laplaceMono, second]
  module

theorem sextic_harmonic : laplacian sextic = 0 := by
  norm_num [sextic, laplacian_X, laplaceMono, second]
  module

theorem octic_harmonic : laplacian octic = 0 := by
  norm_num [octic, laplacian_X, laplaceMono, second]
  module

theorem quartic_error (α t : ℝ) (ht : 0 ≤ t) :
    error α t quartic = (4 * α - (1 - α) * t ^ 2) / 6 := by
  have h4 : scale t ^ 4 = (t / 2) ^ 2 := by rw [← scale_sq ht, ← pow_mul]
  norm_num [quartic, error_X, moment, signedPower]
  linear_combination -2/3 * (1 - α) * h4

theorem sextic_error (α t : ℝ) (ht : 0 ≤ t) :
    error α t sextic = (8 * α - 13 * (1 - α) * t ^ 3) / 8 := by
  have h6 : scale t ^ 6 = (t / 2) ^ 3 := by rw [← scale_sq ht, ← pow_mul]
  norm_num [sextic, error_X, moment, signedPower]
  linear_combination -13 * (1 - α) * h6

theorem octic_error (α t : ℝ) :
    error α t octic = 2 / 3 * α + 6 * (1 - α) * scale t ^ 8 := by
  norm_num [octic, error_X, moment, signedPower]
  ring

theorem reproduces_iff_moments (α t : ℝ) (ht : 0 ≤ t) {n : ℕ} (hn : n ≤ 7) :
    Reproduces (node t) (weight α) n ↔
      (4 ≤ n → 4 * α = (1 - α) * t ^ 2) ∧ (6 ≤ n → 8 * α = 13 * (1 - α) * t ^ 3) := by
  refine ⟨fun h => ?_, fun h => reproduces_of_moments ht hn h.1 h.2⟩
  rw [reproduces_iff] at h
  constructor
  · intro h4
    have hd : DegreeLE quartic n := by
      unfold quartic
      repeat' first | apply DegreeLE.add | apply DegreeLE.smul | apply degree_X | omega
    have eq := h quartic hd quartic_harmonic
    rw [quartic_error _ _ ht] at eq
    linarith
  · intro h6
    have hd : DegreeLE sextic n := by
      unfold sextic
      repeat' first | apply DegreeLE.add | apply DegreeLE.smul | apply degree_X | omega
    have eq := h sextic hd sextic_harmonic
    rw [sextic_error _ _ ht] at eq
    linarith

theorem exact_iff (α t : ℝ) (ht : 0 ≤ t) :
    Exact α t ↔ 4 * α = (1 - α) * t ^ 2 ∧ 8 * α = 13 * (1 - α) * t ^ 3 := by
  simpa [Exact] using reproduces_iff_moments α t ht (le_refl 7)

theorem exact_example : Exact (1 / 170) (2 / 13) := by
  rw [exact_iff _ _ (by norm_num)]
  norm_num

theorem exact_iff_parameters {α t : ℝ} (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) :
    Exact α t ↔ α = 1 / 170 ∧ t = 2 / 13 := by
  constructor
  · intro h
    obtain ⟨h4, h6⟩ := (exact_iff α t ht.le).mp h
    have eq : ((1 - α) * t ^ 2) * (13 * t - 2) = 0 := by
      linear_combination 2 * h4 - h6
    have hp := mul_pos (sub_pos.mpr hα') (pow_pos ht 2)
    have ht' : t = 2 / 13 := by linarith [(mul_eq_zero.mp eq).resolve_left hp.ne']
    rw [ht'] at h4
    exact ⟨by linarith, ht'⟩
  · rintro ⟨rfl, rfl⟩
    exact exact_example

theorem fails_eight {α t : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ¬ Reproduces (node t) (weight α) 8 := by
  rw [reproduces_iff]
  intro h
  have hd : DegreeLE octic 8 := by
    unfold octic
    repeat' first | apply DegreeLE.add | apply DegreeLE.smul | apply degree_X | decide
  have eq := h octic hd octic_harmonic
  rw [octic_error] at eq
  have hle := mul_nonneg (sub_pos.mpr hα').le (show 0 ≤ scale t ^ 8 by positivity)
  linarith

/-- The quartic alone accepts `α = 1/17`, `t = 1/2`. The sextic rejects it. -/
theorem quartic_only :
    Reproduces (node (1 / 2)) (weight (1 / 17)) 5 ∧
    ¬ Reproduces (node (1 / 2)) (weight (1 / 17)) 6 := by
  rw [reproduces_iff_moments _ _ (by norm_num) (by decide),
    reproduces_iff_moments _ _ (by norm_num) (by decide)]
  norm_num

theorem atom_values :
    scale (2 / 13) = 1 / Real.sqrt 13 ∧
    (∀ i, weight (1 / 170) (.inl i) = 1 / 1020) ∧
    (∀ i, weight (1 / 170) (.inr i) = 169 / 2040) := by
  unfold scale
  rw [show (2 : ℝ) / 13 / 2 = 1 / 13 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  norm_num [weight]

/-- The two squared radii are both attained. Every atom has positive mass
and every harmonic polynomial of total degree at most seven is reproduced.
The same rule fails at degree eight. -/
theorem eighteen :
    Fintype.card Site = 18 ∧
    Function.Injective (node (2 / 13)) ∧
    (∀ i, node (2 / 13) i ≠ 0) ∧
    Set.range (radiusSq ∘ node (2 / 13)) = {1, 2 / 13} ∧
    (∀ i, 0 < weight (1 / 170) i) ∧
    (∑ i, weight (1 / 170) i) = 1 ∧
    Reproduces (node (2 / 13)) (weight (1 / 170)) 7 ∧
    ¬ Reproduces (node (2 / 13)) (weight (1 / 170)) 8 := by
  have ht : 0 < (2 : ℝ) / 13 := by norm_num
  have hα : 0 < (1 : ℝ) / 170 := by norm_num
  have hα' : (1 : ℝ) / 170 < 1 := by norm_num
  exact ⟨site_card, node_injective ht (by norm_num), node_ne_zero ht, radii ht.le,
    weight_pos hα hα', mass _, exact_example, fails_eight hα hα'⟩

end
end Max.Hypotheses.Electrostatics.TwoShell
