import Mhd.NativeCt.ModalHeatGramian
import Mathlib.Analysis.Real.Sqrt

/-! # Signed directional correction of a modal heat form

The reference and proposal share the declared modal operator. The reference
solves the Lyapunov equation for the supplied load. The observation is an
arbitrary symmetric form, including a sum of two real outer products for a
complex starting state. A physical application supplies the true channel load
and observation for its window.
-/

namespace Mhd.ModalHeatDirectional

open Matrix
open Mhd.ModalHeatGramian

noncomputable section

/-- Frobenius adjoint of `lyapunov`. Transposing the generator reverses the
signed exchange. -/
def adjointLyapunov (a d w : ℝ) (H : Form) : Form := lyapunov a d (-w) H

theorem adjointLyapunov_matrix (a d w : ℝ) (H : Form) :
    (adjointLyapunov a d w H).matrix = generator a d w * H.matrix + H.matrix * (generator a d w)ᵀ := by
  have htranspose : generator a d (-w) = (generator a d w)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [generator]
  rw [adjointLyapunov, lyapunov_matrix, htranspose, transpose_transpose]

theorem pairing_adjointLyapunov (a d w : ℝ) (H X : Form) :
    pairing H (lyapunov a d w X) = pairing (adjointLyapunov a d w H) X := by
  unfold pairing adjointLyapunov lyapunov
  ring

/-- The adjoint residual is `-L*(H) - Y` for observation `Y`. -/
def adjointResidual (a d w : ℝ) (H Y : Form) : Form :=
  ((⟨0, 0, 0⟩ : Form).sub (adjointLyapunov a d w H)).sub Y

/-- Physical minus proposal equals the signed contraction with the primal
residual plus the adjoint residual paired with proposal minus reference. -/
theorem physical_correction (a d w : ℝ) (g G rhs H Y : Form)
    (hG : lyapunov a d w G = rhs) :
    pairing Y G - pairing Y g = pairing H (residual a d w g rhs) +
      pairing (adjointResidual a d w H Y) (g.sub G) := by
  rw [ModalHeatGramian.residual, ← hG, ← lyapunov_sub, pairing_adjointLyapunov]
  simp only [pairing, adjointResidual, Form.sub]
  ring

/-- A witness whose adjoint residual vanishes gives the exact correction. -/
theorem exact_adjoint_correction (a d w : ℝ) (g G rhs H Y : Form)
    (hG : lyapunov a d w G = rhs) (hH : adjointResidual a d w H Y = ⟨0, 0, 0⟩) :
    pairing Y G - pairing Y g = pairing H (residual a d w g rhs) := by
  rw [physical_correction a d w g G rhs H Y hG, hH]
  simp [pairing]

/-- Norm dual to the damping weights in the Frobenius pairing. -/
def dualDampingNorm (a d : ℝ) (S : Form) : ℝ := Real.sqrt (dualDampingSq a d S)

private theorem dualDampingSq_nonneg {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (S : Form) :
    0 ≤ dualDampingSq a d S := by
  have hs : 0 < a + d := add_pos ha hd
  unfold dualDampingSq
  positivity

/-- Bound the action of any symmetric load on the primal form error. -/
theorem abs_residual_pairing_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (g G rhs S : Form) (hG : lyapunov a d w G = rhs) :
    |pairing S (g.sub G)| ≤ dualDampingNorm a d S * dualDampingNorm a d (residual a d w g rhs) / 2 := by
  have hW : dampingSq a d (g.sub G) ≤ dualDampingSq a d (residual a d w g rhs) / 4 := by
    simpa only [lyapunov_sub, hG, ModalHeatGramian.residual] using
      weighted_lyapunov_norm_bound ha hd w (g.sub G)
  have hS := dualDampingSq_nonneg ha hd S
  have hR := dualDampingSq_nonneg ha hd (residual a d w g rhs)
  have hSq : pairing S (g.sub G) ^ 2 ≤
      (dualDampingNorm a d S * dualDampingNorm a d (residual a d w g rhs) / 2) ^ 2 := by
    calc
      _ = pairing (g.sub G) S ^ 2 := by unfold pairing; ring
      _ ≤ dampingSq a d (g.sub G) * dualDampingSq a d S := weighted_pairing_sq_le ha hd _ _
      _ ≤ dualDampingSq a d (residual a d w g rhs) / 4 * dualDampingSq a d S :=
        mul_le_mul_of_nonneg_right hW hS
      _ = _ := by
        simp only [dualDampingNorm, div_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hR]
        ring
  have hRadius : 0 ≤ dualDampingNorm a d S * dualDampingNorm a d (residual a d w g rhs) / 2 := by
    unfold dualDampingNorm
    positivity
  exact (sq_le_sq₀ (abs_nonneg _) hRadius).1 (by simpa only [sq_abs] using hSq)

/-- The inexact adjoint adds only the product of the two residual norms,
scaled by one half, to the signed contraction. -/
theorem correction_remainder_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (g G rhs H Y : Form) (hG : lyapunov a d w G = rhs) :
    |pairing Y G - pairing Y g - pairing H (residual a d w g rhs)| ≤
      dualDampingNorm a d (adjointResidual a d w H Y) *
        dualDampingNorm a d (residual a d w g rhs) / 2 := by
  rw [physical_correction a d w g G rhs H Y hG, add_sub_cancel_left]
  exact abs_residual_pairing_le ha hd w g G rhs _ hG

/-- Membership in the supplied independent box for the three residual entries. -/
def inResidualBox (lower upper R : Form) : Prop :=
  (lower.x ≤ R.x ∧ R.x ≤ upper.x) ∧ (lower.y ≤ R.y ∧ R.y ≤ upper.y) ∧
    (lower.z ≤ R.z ∧ R.z ≤ upper.z)

/-- Lower endpoint of the signed contraction over a residual box. -/
def lowerCorrection (H lower upper : Form) : ℝ :=
  min (H.x * lower.x) (H.x * upper.x) + 2 * min (H.y * lower.y) (H.y * upper.y) +
    min (H.z * lower.z) (H.z * upper.z)

/-- Upper endpoint of the signed contraction over a residual box. -/
def upperCorrection (H lower upper : Form) : ℝ :=
  max (H.x * lower.x) (H.x * upper.x) + 2 * max (H.y * lower.y) (H.y * upper.y) +
    max (H.z * lower.z) (H.z * upper.z)

private theorem signed_mul_bounds {c lower r upper : ℝ} (hlo : lower ≤ r) (hhi : r ≤ upper) :
    min (c * lower) (c * upper) ≤ c * r ∧ c * r ≤ max (c * lower) (c * upper) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo hc),
      (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi hc),
      (mul_le_mul_of_nonpos_left hlo hc).trans (le_max_left _ _)⟩

theorem signed_box_pairing (H lower upper R : Form) (hbox : inResidualBox lower upper R) :
    lowerCorrection H lower upper ≤ pairing H R ∧ pairing H R ≤ upperCorrection H lower upper := by
  obtain ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩ := hbox
  obtain ⟨hxl, hxu⟩ := signed_mul_bounds (c := H.x) hxl hxu
  obtain ⟨hyl, hyu⟩ := signed_mul_bounds (c := H.y) hyl hyu
  obtain ⟨hzl, hzu⟩ := signed_mul_bounds (c := H.z) hzl hzu
  unfold lowerCorrection upperCorrection pairing
  constructor <;> linarith only [hxl, hxu, hyl, hyu, hzl, hzu]

/-- Combine an outward box for the primal residual with a certified radius
for the adjoint remainder. The two signed endpoints are ready for comparison
with the desired tolerance. -/
theorem correction_in_signed_box {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (g G rhs H Y lower upper : Form) (hG : lyapunov a d w G = rhs)
    (hbox : inResidualBox lower upper (residual a d w g rhs)) (radius : ℝ)
    (hRadius : dualDampingNorm a d (adjointResidual a d w H Y) *
      dualDampingNorm a d (residual a d w g rhs) / 2 ≤ radius) :
    lowerCorrection H lower upper - radius ≤ pairing Y G - pairing Y g ∧
      pairing Y G - pairing Y g ≤ upperCorrection H lower upper + radius := by
  obtain ⟨hlo, hhi⟩ := signed_box_pairing H lower upper _ hbox
  obtain ⟨hleft, hright⟩ := abs_le.mp ((correction_remainder_le ha hd w g G rhs H Y hG).trans hRadius)
  exact ⟨by linarith only [hlo, hleft], by linarith only [hhi, hright]⟩

end

/-- What an outer interval establishes about the closed tolerance band. -/
inductive ToleranceDecision where
  | pass
  | fail
  | unresolved
  deriving DecidableEq

/-- Exact outer endpoints for physical minus candidate and a nonnegative tolerance. -/
structure ToleranceQuery where
  lower : ℚ
  upper : ℚ
  tolerance : ℚ
  ordered : lower ≤ upper
  tolerance_nonneg : 0 ≤ tolerance

namespace ToleranceQuery

def enclosure (q : ToleranceQuery) : Set ℝ := Set.Icc (q.lower : ℝ) (q.upper : ℝ)

/-- The tolerance band is closed, so failure requires strict separation. -/
def decide (q : ToleranceQuery) : ToleranceDecision :=
  if -q.tolerance ≤ q.lower ∧ q.upper ≤ q.tolerance then .pass
  else if q.upper < -q.tolerance ∨ q.tolerance < q.lower then .fail
  else .unresolved

private theorem pass_endpoints (q : ToleranceQuery) :
    q.decide = .pass ↔ -(q.tolerance : ℝ) ≤ q.lower ∧ (q.upper : ℝ) ≤ q.tolerance := by
  simp only [← Rat.cast_neg, Rat.cast_le]
  unfold decide
  split_ifs <;> simp_all

private theorem fail_endpoints (q : ToleranceQuery) :
    q.decide = .fail ↔ (q.upper : ℝ) < -(q.tolerance : ℝ) ∨ (q.tolerance : ℝ) < q.lower := by
  simp only [← Rat.cast_neg, Rat.cast_lt]
  unfold decide
  split_ifs with hInside hApart
  · have hNotApart : ¬ (q.upper < -q.tolerance ∨ q.tolerance < q.lower) := by
      rintro (hLeft | hRight)
      · exact (not_lt_of_ge (hInside.1.trans q.ordered)) hLeft
      · exact (not_lt_of_ge (q.ordered.trans hInside.2)) hRight
    simp [hNotApart]
  · simp [hApart]
  · simp [hApart]

/-- Pass means every real error admitted by the enclosure meets the tolerance. -/
theorem decide_eq_pass_iff (q : ToleranceQuery) :
    q.decide = .pass ↔ ∀ e ∈ q.enclosure, |e| ≤ (q.tolerance : ℝ) := by
  rw [q.pass_endpoints]
  have hOrdered : (q.lower : ℝ) ≤ q.upper := by exact_mod_cast q.ordered
  constructor
  · rintro ⟨hlo, hhi⟩ e he
    exact abs_le.mpr ⟨hlo.trans he.1, he.2.trans hhi⟩
  · intro hall
    exact ⟨(abs_le.mp (hall _ ⟨le_rfl, hOrdered⟩)).1,
      (abs_le.mp (hall _ ⟨hOrdered, le_rfl⟩)).2⟩

/-- Failure means every real error admitted by the enclosure exceeds the tolerance. -/
theorem decide_eq_fail_iff (q : ToleranceQuery) :
    q.decide = .fail ↔ ∀ e ∈ q.enclosure, (q.tolerance : ℝ) < |e| := by
  rw [q.fail_endpoints]
  constructor
  · rintro (hLeft | hRight) e he
    · exact lt_abs.mpr (Or.inr (by linarith only [he.2, hLeft]))
    · exact lt_abs.mpr (Or.inl (hRight.trans_le he.1))
  · intro hall
    by_contra hApart
    have hOrdered : (q.lower : ℝ) ≤ q.upper := by exact_mod_cast q.ordered
    have hTolerance : (0 : ℝ) ≤ q.tolerance := by exact_mod_cast q.tolerance_nonneg
    have hAbove : -(q.tolerance : ℝ) ≤ q.upper := le_of_not_gt fun h => hApart (Or.inl h)
    have hBelow : (q.lower : ℝ) ≤ q.tolerance := le_of_not_gt fun h => hApart (Or.inr h)
    let e := max (q.lower : ℝ) (-(q.tolerance : ℝ))
    have he : e ∈ q.enclosure := ⟨le_max_left _ _, max_le hOrdered hAbove⟩
    have hWithin : |e| ≤ (q.tolerance : ℝ) :=
      abs_le.mpr ⟨le_max_right _ _, max_le hBelow (neg_le_self hTolerance)⟩
    exact (not_lt_of_ge hWithin) (hall e he)

/-- An unresolved enclosure admits a real value on each side of the tolerance test.
These are witnesses about the enclosure alone. -/
theorem decide_eq_unresolved_iff (q : ToleranceQuery) :
    q.decide = .unresolved ↔
      (∃ e ∈ q.enclosure, |e| ≤ (q.tolerance : ℝ)) ∧
        (∃ e ∈ q.enclosure, (q.tolerance : ℝ) < |e|) := by
  have hCases : q.decide = .unresolved ↔ q.decide ≠ .pass ∧ q.decide ≠ .fail := by
    cases q.decide <;> simp
  simp only [hCases, ne_eq, q.decide_eq_pass_iff, q.decide_eq_fail_iff]
  push Not
  exact and_comm

end ToleranceQuery

namespace Controls

/-- Reversing exchange in the adjoint flips the mixed correction and fails
the exact witness equation for the original operator. -/
theorem reversed_exchange_fails :
    let g : Form := ⟨0, -1 / 4, 1 / 2⟩
    let G : Form := ⟨1 / 4, 0, 1 / 4⟩
    let Y := outerForm 0 1
    let H : Form := ⟨1 / 8, -1 / 8, 3 / 8⟩
    let reversed : Form := ⟨1 / 8, 1 / 8, 3 / 8⟩
    let rhs := lyapunov 1 1 1 G
    let R := residual 1 1 1 g rhs
    R = ⟨0, 1, 0⟩ ∧
      adjointResidual 1 1 1 H Y = ⟨0, 0, 0⟩ ∧
      adjointResidual 1 1 (-1) reversed Y = ⟨0, 0, 0⟩ ∧
      adjointResidual 1 1 1 reversed Y ≠ ⟨0, 0, 0⟩ ∧
      pairing Y G - pairing Y g = -1 / 4 ∧ pairing H R = -1 / 4 ∧ pairing reversed R = 1 / 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> norm_num [ModalHeatGramian.residual, lyapunov, Form.sub]
  · ext <;> norm_num [adjointResidual, adjointLyapunov, lyapunov, Form.sub, outerForm]
  · ext <;> norm_num [adjointResidual, adjointLyapunov, lyapunov, Form.sub, outerForm]
  · intro h
    have hx := congrArg Form.x h
    norm_num [adjointResidual, adjointLyapunov, lyapunov, Form.sub, outerForm] at hx
  · norm_num [pairing, outerForm]
  · norm_num [pairing, ModalHeatGramian.residual, lyapunov, Form.sub]
  · norm_num [pairing, ModalHeatGramian.residual, lyapunov, Form.sub]

/-- At a touching endpoint the closed band allows equality. The same two
endpoints pass with a wider band and fail with a strictly narrower one. -/
theorem tolerance_boundary_controls :
    let wide : ToleranceQuery := ⟨-1 / 2, -1 / 3, 1 / 2, by norm_num, by norm_num⟩
    let touching := {wide with tolerance := 1 / 3, tolerance_nonneg := by norm_num}
    let narrow := {wide with tolerance := 1 / 4, tolerance_nonneg := by norm_num}
    wide.decide = .pass ∧ touching.decide = .unresolved ∧ narrow.decide = .fail := by
  norm_num [ToleranceQuery.decide]

end Controls

/-- info: 'Mhd.ModalHeatDirectional.adjointLyapunov_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjointLyapunov_matrix
/-- info: 'Mhd.ModalHeatDirectional.physical_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_correction
/-- info: 'Mhd.ModalHeatDirectional.exact_adjoint_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_adjoint_correction
/-- info: 'Mhd.ModalHeatDirectional.correction_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_remainder_le
/-- info: 'Mhd.ModalHeatDirectional.correction_in_signed_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_in_signed_box
/-- info: 'Mhd.ModalHeatDirectional.Controls.reversed_exchange_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.reversed_exchange_fails
/-- info: 'Mhd.ModalHeatDirectional.ToleranceQuery.decide_eq_pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ToleranceQuery.decide_eq_pass_iff
/-- info: 'Mhd.ModalHeatDirectional.ToleranceQuery.decide_eq_fail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ToleranceQuery.decide_eq_fail_iff
/-- info: 'Mhd.ModalHeatDirectional.ToleranceQuery.decide_eq_unresolved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ToleranceQuery.decide_eq_unresolved_iff

end Mhd.ModalHeatDirectional
