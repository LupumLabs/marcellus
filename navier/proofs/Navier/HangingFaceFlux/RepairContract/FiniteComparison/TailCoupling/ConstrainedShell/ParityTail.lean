import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two parity anchors and one-sided degree debits in a common retained mass space. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

noncomputable section

private theorem square_root_debit {degree : ℕ} (supported : 2 ≤ degree) :
    (1 : ℝ) / (degree * Real.sqrt degree) ≤
      2 * (1 / Real.sqrt degree - 1 / Real.sqrt (degree + 2)) := by
  let p : ℝ := degree
  let s := Real.sqrt p
  let t := Real.sqrt (p + 2)
  change (1 : ℝ) / (p * s) ≤ 2 * (1 / s - 1 / t)
  have two : 2 ≤ p := by
    change (2 : ℝ) ≤ (degree : ℝ)
    exact_mod_cast supported
  have hp : 0 < p := by linarith only [two]
  have hs : 0 < s := Real.sqrt_pos_of_pos hp
  have ht : 0 < t := Real.sqrt_pos_of_pos (by linarith only [hp])
  have hst : 0 < s + t := add_pos hs ht
  have ss : s ^ 2 = p := Real.sq_sqrt hp.le
  have tt : t ^ 2 = p + 2 := Real.sq_sqrt (by linarith only [hp])
  have ordered : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have step : t - s = 2 / (s + t) := by
    apply (eq_div_iff hst.ne').mpr
    nlinarith only [ss, tt]
  have product : t * (s + t) ≤ 4 * p := by
    nlinarith only [mul_le_mul_of_nonneg_right ordered ht.le, tt, two]
  calc
    _ ≤ 4 / (s * t * (s + t)) := by
      apply (div_le_div_iff₀ (mul_pos hp hs) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left product hs.le]
    _ = 2 * (1 / s - 1 / t) := by
      calc
        _ = 2 * ((2 / (s + t)) / (s * t)) := by
          field_simp [hs.ne', ht.ne', hst.ne']
          ring
        _ = 2 * (1 / s - 1 / t) := by
          rw [← step]
          field_simp [hs.ne', ht.ne']

private def degreeReserve (coefficient : ℝ) (degree : ℕ) : ℝ :=
  2 * coefficient / Real.sqrt degree

private theorem degreeReserve_nonneg {coefficient : ℝ} (nonnegative : 0 ≤ coefficient) (degree : ℕ) :
    0 ≤ degreeReserve coefficient degree :=
  div_nonneg (mul_nonneg (by norm_num) nonnegative) (Real.sqrt_nonneg _)

private theorem degreeReserve_debit {coefficient : ℝ} (nonnegative : 0 ≤ coefficient)
    {degree : ℕ} (supported : 2 ≤ degree) :
    coefficient / (degree * Real.sqrt degree) ≤
      degreeReserve coefficient degree - degreeReserve coefficient (degree + 2) := by
  calc
    _ = coefficient * (1 / (degree * Real.sqrt degree)) := (mul_one_div _ _).symm
    _ ≤ coefficient * (2 * (1 / Real.sqrt degree - 1 / Real.sqrt (degree + 2))) :=
      mul_le_mul_of_nonneg_left (square_root_debit supported) nonnegative
    _ = _ := by
      unfold degreeReserve
      push_cast
      ring

/-- A single retained norm and direction must be used at both anchors and each later degree. -/
theorem retained_floor_of_parity_anchors {V : Type*} [SeminormedAddCommGroup V]
    (score : ℕ → V → ℝ) {onset : ℕ} (supported : 2 ≤ onset) {coefficient floor : ℝ}
    (nonnegative : 0 ≤ coefficient)
    (firstAnchor : ∀ q, (floor + 2 * coefficient / Real.sqrt onset) * ‖q‖ ^ 2 ≤ score onset q)
    (nextAnchor : ∀ q, (floor + 2 * coefficient / Real.sqrt onset) * ‖q‖ ^ 2 ≤ score (onset + 1) q)
    (increment : ∀ p, onset ≤ p → ∀ q,
      score p q - (coefficient / (p * Real.sqrt p)) * ‖q‖ ^ 2 ≤ score (p + 2) q) :
    ∀ p, onset ≤ p → ∀ q, floor * ‖q‖ ^ 2 ≤ score p q := by
  intro p hOnset q
  have onsetPositive : 0 < (onset : ℝ) := by exact_mod_cast (show 0 < onset by omega)
  have reserve_le : degreeReserve coefficient (onset + 1) ≤ degreeReserve coefficient onset := by
    unfold degreeReserve
    apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) nonnegative)
      (Real.sqrt_pos_of_pos onsetPositive)
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have first : (floor + degreeReserve coefficient onset) * ‖q‖ ^ 2 ≤ score onset q := firstAnchor q
  have second : (floor + degreeReserve coefficient (onset + 1)) * ‖q‖ ^ 2 ≤ score (onset + 1) q :=
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl floor) reserve_le) (sq_nonneg _)).trans (nextAnchor q)
  have lift (n : ℕ) : (floor + degreeReserve coefficient (onset + n)) * ‖q‖ ^ 2 ≤ score (onset + n) q := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [Nat.add_zero] using first
    | one => exact second
    | more n ih _ =>
      have later : onset + (n + 2) = (onset + n) + 2 := (Nat.add_assoc _ _ _).symm
      rw [later]
      have stepLower := increment (onset + n) (by omega) q
      have debit := mul_le_mul_of_nonneg_right
        (degreeReserve_debit nonnegative (supported.trans (Nat.le_add_right onset n))) (sq_nonneg ‖q‖)
      simp only [sub_mul, add_mul] at ih ⊢ debit
      linarith only [stepLower, debit, ih]
  have reached := lift (p - onset)
  have index : onset + (p - onset) = p := by omega
  rw [index] at reached
  exact (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (degreeReserve_nonneg nonnegative p)) (sq_nonneg ‖q‖)).trans reached

/-- Charge a strict inverse budget after the directional degree bound has been checked. -/
theorem preferred_schur_deficit_of_retained_floor {V : Type*} [SeminormedAddCommGroup V]
    (retained schur : V → ℝ) {c : ℝ} (budget : c < 143 / 5000)
    (floor : ∀ q, -(1 / 100 : ℝ) * ‖q‖ ^ 2 ≤ retained q)
    (checked : ∀ q, retained q - c * ‖q‖ ^ 2 ≤ schur q) {q : V} (positive : 0 < ‖q‖) :
    -(193 / 5000 : ℝ) * ‖q‖ ^ 2 < schur q := by
  have strict := mul_lt_mul_of_pos_right budget (sq_pos_of_pos positive)
  linarith only [strict, floor q, checked q]

namespace DegreeTailControls

/-- A degree-two anchor can leave the other parity unconstrained even with zero debit. -/
theorem single_anchor_false_pass :
    ∃ score : ℕ → ℝ, score 2 = 0 ∧ (∀ p, score (p + 2) = score p) ∧ score 3 < 0 := by
  refine ⟨fun p => if p % 2 = 0 then 0 else -1, by norm_num, ?_, by norm_num⟩
  intro p
  dsimp only
  rw [show (p + 2) % 2 = p % 2 by omega]

private def reorderedForm (p : ℕ) (q : ℝ × ℝ) : ℝ :=
  if (p / 2) % 2 = 0 then q.1 ^ 2 else q.2 ^ 2

/-- Reordering the same two physical directions can create a fixed adverse increment. -/
theorem incompatible_frames_false_alarm (p : ℕ) :
    (∀ q, reorderedForm (p + 2) (q.2, q.1) = reorderedForm p q) ∧
      ∃ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 ∧ reorderedForm (p + 2) q - reorderedForm p q = -1 := by
  unfold reorderedForm
  by_cases first : (p / 2) % 2 = 0
  · have next : ((p + 2) / 2) % 2 ≠ 0 := by omega
    refine ⟨fun _ => by rw [if_neg next, if_pos first], ⟨1, 0⟩, by norm_num, ?_⟩
    rw [if_neg next, if_pos first]
    norm_num
  · have next : ((p + 2) / 2) % 2 = 0 := by omega
    refine ⟨fun _ => by rw [if_pos next, if_neg first], ⟨0, 1⟩, by norm_num, ?_⟩
    rw [if_pos next, if_neg first]
    norm_num

open scoped BigOperators

private def movingLoad (p j : ℕ) : ℝ := if j = p then 1 / 2 else 0

/-- Every fixed coordinate window can vanish while the complete Gram stays positive. -/
theorem fixed_window_misses_load {width degree : ℕ} (outside : width ≤ degree) :
    (∀ j ∈ Finset.range width, movingLoad degree j = 0) ∧
      ∑ j ∈ Finset.range (degree + 1), movingLoad degree j ^ 2 = 1 / 4 := by
  refine ⟨fun j member => if_neg ((Finset.mem_range.mp member).trans_le outside).ne, ?_⟩
  rw [Finset.sum_eq_single degree]
  · norm_num [movingLoad]
  · intro j _ different
    simp [movingLoad, different]
  · simp

end DegreeTailControls
end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
