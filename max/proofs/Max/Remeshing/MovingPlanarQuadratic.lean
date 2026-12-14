import Max.Remeshing.MovingPlanar
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact strict sign checks for rational quadratics on closed rational slabs. -/

namespace Max.MovingPlanar.Quadratic

set_option autoImplicit false

variable (q : Quadratic)

theorem eval_cast (t : ℚ) : ((q.eval t : ℚ) : ℝ) = q.eval (t : ℝ) := by
  simp [eval, pow_two]

/-- The vertex value scaled by four times the leading coefficient, when that
coefficient is nonzero. -/
def vertexMargin : ℚ := 4 * q.quadratic * q.constant - q.linear ^ 2

private theorem scaledEval (t : ℝ) :
    (4 * (q.quadratic : ℝ)) * q.eval t =
      (2 * (q.quadratic : ℝ) * t + (q.linear : ℝ)) ^ 2 + (q.vertexMargin : ℝ) := by
  simp [eval, vertexMargin, pow_two]
  ring

private theorem chordEval (lo hi t : ℝ) :
    (hi - lo) * q.eval t =
      (hi - t) * q.eval lo + (t - lo) * q.eval hi +
        (-(q.quadratic : ℝ)) * (hi - lo) * (t - lo) * (hi - t) := by
  simp only [eval]
  ring

private theorem eval_pos_of_nonpositive_leading {lo hi t : ℝ} (ha : (q.quadratic : ℝ) ≤ 0)
    (hlo : 0 < q.eval lo) (hhi : 0 < q.eval hi) (htlo : lo ≤ t) (hthi : t ≤ hi) :
    0 < q.eval t := by
  rcases htlo.eq_or_lt with rfl | hlt
  · exact hlo
  have width : 0 < hi - lo := sub_pos.mpr (hlt.trans_le hthi)
  have h1 : 0 ≤ (hi - t) * q.eval lo := mul_nonneg (sub_nonneg.mpr hthi) hlo.le
  have h2 : 0 < (t - lo) * q.eval hi := mul_pos (sub_pos.mpr hlt) hhi
  have h3 : 0 ≤ (-(q.quadratic : ℝ)) * (hi - lo) * (t - lo) * (hi - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) width.le) (sub_nonneg.mpr hlt.le))
      (sub_nonneg.mpr hthi)
  apply (mul_pos_iff_of_pos_left width).mp
  rw [q.chordEval]
  linarith

private theorem eval_le_of_vertex_left {lo t : ℝ} (ha : 0 < (q.quadratic : ℝ))
    (hto : lo ≤ t) (hv : -(q.linear : ℝ) ≤ 2 * (q.quadratic : ℝ) * lo) :
    q.eval lo ≤ q.eval t := by
  have ha₂ : 0 ≤ 2 * (q.quadratic : ℝ) := by positivity
  have hmono := mul_le_mul_of_nonneg_left hto ha₂
  have hpos : 0 ≤ 2 * (q.quadratic : ℝ) * lo + (q.linear : ℝ) := by linarith
  have hshift : 2 * (q.quadratic : ℝ) * lo + (q.linear : ℝ) ≤
      2 * (q.quadratic : ℝ) * t + (q.linear : ℝ) := by linarith
  have hsquare := (sq_le_sq₀ hpos (hpos.trans hshift)).mpr hshift
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4 * (q.quadratic : ℝ))).mp
  rw [q.scaledEval, q.scaledEval]
  linarith

private theorem eval_le_of_vertex_right {hi t : ℝ} (ha : 0 < (q.quadratic : ℝ))
    (hto : t ≤ hi) (hv : 2 * (q.quadratic : ℝ) * hi ≤ -(q.linear : ℝ)) :
    q.eval hi ≤ q.eval t := by
  have ha₂ : 0 ≤ 2 * (q.quadratic : ℝ) := by positivity
  have hmono := mul_le_mul_of_nonneg_left hto ha₂
  have hpos : 0 ≤ -(2 * (q.quadratic : ℝ) * hi + (q.linear : ℝ)) := by linarith
  have hshift : -(2 * (q.quadratic : ℝ) * hi + (q.linear : ℝ)) ≤
      -(2 * (q.quadratic : ℝ) * t + (q.linear : ℝ)) := by linarith
  have hsquare := (sq_le_sq₀ hpos (hpos.trans hshift)).mpr hshift
  simp only [neg_sq] at hsquare
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4 * (q.quadratic : ℝ))).mp
  rw [q.scaledEval, q.scaledEval]
  linarith

private theorem eval_pos_of_margin {t : ℝ} (ha : 0 < (q.quadratic : ℝ))
    (hmargin : 0 < (q.vertexMargin : ℝ)) : 0 < q.eval t := by
  apply (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * (q.quadratic : ℝ))).mp
  rw [q.scaledEval]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) hmargin

/-- The endpoint tests also cover singleton slabs. The vertex guard uses multiplication and
adds a strict minimum test only for a positive leading coefficient and an interior vertex. -/
def checkPositiveOn (lo hi : ℚ) : Bool :=
  decide (lo ≤ hi ∧ 0 < q.eval lo ∧ 0 < q.eval hi ∧
    (0 < q.quadratic → 2 * q.quadratic * lo < -q.linear →
      -q.linear < 2 * q.quadratic * hi → 0 < q.vertexMargin))

theorem checkPositiveOn_eq_true_iff (lo hi : ℚ) :
    q.checkPositiveOn lo hi = true ↔
      lo ≤ hi ∧ ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → 0 < q.eval t := by
  simp only [checkPositiveOn, decide_eq_true_eq]
  constructor
  · rintro ⟨order, hlo, hhi, hvertex⟩
    refine ⟨order, fun t htlo hthi => ?_⟩
    have hloR : 0 < q.eval (lo : ℝ) := by
      rw [← q.eval_cast]
      exact Rat.cast_pos.mpr hlo
    have hhiR : 0 < q.eval (hi : ℝ) := by
      rw [← q.eval_cast]
      exact Rat.cast_pos.mpr hhi
    by_cases ha : 0 < q.quadratic
    · have haR : 0 < (q.quadratic : ℝ) := Rat.cast_pos.mpr ha
      by_cases hl : 2 * q.quadratic * lo < -q.linear
      · by_cases hr : -q.linear < 2 * q.quadratic * hi
        · exact q.eval_pos_of_margin haR (Rat.cast_pos.mpr (hvertex ha hl hr))
        · have outside : 2 * (q.quadratic : ℝ) * (hi : ℝ) ≤ -(q.linear : ℝ) := by
            exact_mod_cast le_of_not_gt hr
          exact hhiR.trans_le (q.eval_le_of_vertex_right haR hthi outside)
      · have outside : -(q.linear : ℝ) ≤ 2 * (q.quadratic : ℝ) * (lo : ℝ) := by
          exact_mod_cast le_of_not_gt hl
        exact hloR.trans_le (q.eval_le_of_vertex_left haR htlo outside)
    · exact q.eval_pos_of_nonpositive_leading (Rat.cast_nonpos.mpr (le_of_not_gt ha))
        hloR hhiR htlo hthi
  · rintro ⟨order, hpos⟩
    have orderR : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast order
    refine ⟨order, ?_, ?_, ?_⟩
    · apply (Rat.cast_pos (K := ℝ)).mp
      rw [q.eval_cast]
      exact hpos lo le_rfl orderR
    · apply (Rat.cast_pos (K := ℝ)).mp
      rw [q.eval_cast]
      exact hpos hi orderR le_rfl
    · intro ha hl hr
      have haR : 0 < (q.quadratic : ℝ) := Rat.cast_pos.mpr ha
      have ha₂ : 0 < 2 * (q.quadratic : ℝ) := by positivity
      let vertex : ℝ := -(q.linear : ℝ) / (2 * (q.quadratic : ℝ))
      have hlR : 2 * (q.quadratic : ℝ) * (lo : ℝ) < -(q.linear : ℝ) := by exact_mod_cast hl
      have hrR : -(q.linear : ℝ) < 2 * (q.quadratic : ℝ) * (hi : ℝ) := by exact_mod_cast hr
      have hvl : (lo : ℝ) ≤ vertex := (le_div_iff₀ ha₂).mpr (by simpa [mul_comm] using hlR.le)
      have hvh : vertex ≤ (hi : ℝ) := (div_le_iff₀ ha₂).mpr (by simpa [mul_comm] using hrR.le)
      have hvzero : 2 * (q.quadratic : ℝ) * vertex + (q.linear : ℝ) = 0 := by
        dsimp [vertex]
        rw [mul_div_cancel₀ _ ha₂.ne', neg_add_cancel]
      have scaledPos := mul_pos (by positivity : 0 < 4 * (q.quadratic : ℝ)) (hpos vertex hvl hvh)
      rw [q.scaledEval, hvzero, zero_pow (by decide : 2 ≠ 0), zero_add] at scaledPos
      exact Rat.cast_pos.mp scaledPos

/-- Coefficientwise negation, used by the strict negative slab check. -/
def neg : Quadratic := ⟨-q.constant, -q.linear, -q.quadratic⟩

@[simp] theorem eval_neg {F : Type*} [Field F] [CharZero F] (t : F) :
    q.neg.eval t = -(q.eval t) := by
  simp [neg, eval]
  ring

def checkNegativeOn (lo hi : ℚ) : Bool := q.neg.checkPositiveOn lo hi

theorem checkNegativeOn_eq_true_iff (lo hi : ℚ) :
    q.checkNegativeOn lo hi = true ↔
      lo ≤ hi ∧ ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → q.eval t < 0 := by
  simp only [checkNegativeOn, checkPositiveOn_eq_true_iff, eval_neg, neg_pos]

def checkIdenticallyZero : Bool :=
  decide (q.constant = 0 ∧ q.linear = 0 ∧ q.quadratic = 0)

theorem checkIdenticallyZero_eq_true_iff : q.checkIdenticallyZero = true ↔ ∀ t : ℝ, q.eval t = 0 := by
  simp only [checkIdenticallyZero, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hb, ha⟩ t
    simp [eval, hc, hb, ha]
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hneg := h (-1)
    norm_num [eval] at h0 h1 hneg
    have hc : (q.constant : ℝ) = 0 := by exact_mod_cast h0
    have hb : (q.linear : ℝ) = 0 := by linarith
    have ha : (q.quadratic : ℝ) = 0 := by linarith
    exact ⟨by exact_mod_cast hc, by exact_mod_cast hb, by exact_mod_cast ha⟩

end Max.MovingPlanar.Quadratic
