import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur
import Mathlib.Tactic.FieldSimp

/-! # Supporting lines in the fifth power of the distance ratio

For a mark at the observation midpoint, two angular squares leave a single
scalar function to majorize. The supports below are global in the positive
ratio, with strict inequality away from the chosen ratio. The gap identities
are checked by polynomial arithmetic, including when that ratio is one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSupport

set_option autoImplicit false
noncomputable section

/-- A geometric sum of length two. -/
def P (t : ℝ) := 1 + t

/-- A geometric sum of length three. -/
def Q (t : ℝ) := 1 + t + t ^ 2

/-- A geometric sum of length five. -/
def R (t : ℝ) := 1 + t + t ^ 2 + t ^ 3 + t ^ 4

/-- The angular square coefficient after removing the root at ratio one. -/
def H (t : ℝ) := P t * Q t

variable {s t : ℝ}

theorem P_pos (ht : 0 < t) : 0 < P t := by unfold P; positivity

theorem Q_pos (ht : 0 < t) : 0 < Q t := by unfold Q; positivity

theorem R_pos (ht : 0 < t) : 0 < R t := by unfold R; positivity

theorem H_pos (ht : 0 < t) : 0 < H t := mul_pos (P_pos ht) (Q_pos ht)

private def dP (s : ℝ) := 2 * s + 4 * s ^ 2 + 6 * s ^ 3 + 3 * s ^ 4

private def dQ (s : ℝ) := 3 * s ^ 2 + 6 * s ^ 3 + 4 * s ^ 4 + 2 * s ^ 5

private def gapP (s t : ℝ) :=
  dP s * t ^ 4 +
  (2 * s + 8 * s ^ 2 + 14 * s ^ 3 + 15 * s ^ 4 + 6 * s ^ 5) * t ^ 3 +
  (4 * s ^ 2 + 14 * s ^ 3 + 19 * s ^ 4 + 14 * s ^ 5 + 4 * s ^ 6) * t ^ 2 +
  (6 * s ^ 3 + 15 * s ^ 4 + 14 * s ^ 5 + 8 * s ^ 6 + 2 * s ^ 7) * t +
  3 * s ^ 4 + 6 * s ^ 5 + 4 * s ^ 6 + 2 * s ^ 7

private def gapQ (s t : ℝ) :=
  dQ s * t ^ 5 +
  (3 * s ^ 2 + 12 * s ^ 3 + 16 * s ^ 4 + 10 * s ^ 5 + 4 * s ^ 6) * t ^ 4 +
  (3 * s ^ 2 + 12 * s ^ 3 + 25 * s ^ 4 + 28 * s ^ 5 + 16 * s ^ 6 + 6 * s ^ 7) * t ^ 3 +
  (6 * s ^ 3 + 16 * s ^ 4 + 28 * s ^ 5 + 25 * s ^ 6 + 12 * s ^ 7 + 3 * s ^ 8) * t ^ 2 +
  (4 * s ^ 4 + 10 * s ^ 5 + 16 * s ^ 6 + 12 * s ^ 7 + 3 * s ^ 8) * t +
  2 * s ^ 5 + 4 * s ^ 6 + 6 * s ^ 7 + 3 * s ^ 8

/-- Global supporting line in the fifth power, strict away from s. -/
def Strict (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ m : ℝ, ∀ t > 0, t ≠ s → f t < f s + m * (t ^ 5 - s ^ 5)

private theorem support (hs : 0 < s) (F : ℝ → ℝ) (d : ℝ)
    (pos : ∀ t, 0 < t → 0 < F t)
    (gap : ∀ t > 0, t ≠ s →
      0 < 5 * s ^ 4 * F s * (R s * F t - F s * R t) + (t ^ 5 - s ^ 5) * d * F t) :
    Strict (fun t => R t / F t) s := by
  refine ⟨d / (5 * s ^ 4 * F s ^ 2), ?_⟩
  intro t ht ne
  have a := pos s hs
  have b := pos t ht
  field_simp
  linarith only [gap t ht ne]

theorem first (hs : 0 < s) : Strict (fun t => R t / P t) s := by
  apply support hs P (dP s) (fun _ => P_pos)
  intro t ht ne
  have e : 5 * s ^ 4 * P s * (R s * P t - P s * R t) + (t ^ 5 - s ^ 5) * dP s * P t =
      (t - s) ^ 2 * gapP s t := by unfold P R gapP dP; ring
  rw [e]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by unfold gapP dP; positivity)

theorem second (hs : 0 < s) : Strict (fun t => R t / Q t) s := by
  apply support hs Q (dQ s) (fun _ => Q_pos)
  intro t ht ne
  have e : 5 * s ^ 4 * Q s * (R s * Q t - Q s * R t) + (t ^ 5 - s ^ 5) * dQ s * Q t =
      (t - s) ^ 2 * gapQ s t := by unfold Q R gapQ dQ; ring
  rw [e]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by unfold gapQ dQ; positivity)

theorem powers (hs : 0 < s) : Strict (fun t => t ^ 2 + t ^ 3) s := by
  refine ⟨(2 * s + 3 * s ^ 2) / (5 * s ^ 4), ?_⟩
  intro t ht ne
  have e :
      5 * s ^ 4 * (s ^ 2 + s ^ 3 - (t ^ 2 + t ^ 3)) + (2 * s + 3 * s ^ 2) * (t ^ 5 - s ^ 5) =
      (t - s) ^ 2 * ((2 * s + 3 * s ^ 2) * t ^ 3 + (4 * s ^ 2 + 6 * s ^ 3) * t ^ 2 +
        (6 * s ^ 3 + 4 * s ^ 4) * t + 3 * s ^ 4 + 2 * s ^ 5) := by ring
  have k := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have g : 0 < 5 * s ^ 4 * (s ^ 2 + s ^ 3 - (t ^ 2 + t ^ 3)) +
      (2 * s + 3 * s ^ 2) * (t ^ 5 - s ^ 5) := by rw [e]; positivity
  field_simp
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [g]

/-- Scalar cost of completing both angular squares, including the two diagonal terms. -/
def cost (N b t : ℝ) :=
  (1 + t ^ 2 + t ^ 3 + t ^ 5) / 2 +
    2 * N ^ 2 * (R t / P t - 1) + 2 * b ^ 2 * (R t / P t + R t / Q t + t ^ 5 - 1)

theorem strict (hs : 0 < s) (N b : ℝ) : Strict (cost N b) s := by
  obtain ⟨d,h⟩ := powers hs
  obtain ⟨u,p⟩ := first hs
  obtain ⟨v,q⟩ := second hs
  refine ⟨(1 + d) / 2 + 2 * N ^ 2 * u + 2 * b ^ 2 * (u + v + 1), ?_⟩
  intro t ht ne
  have a := mul_le_mul_of_nonneg_left (p t ht ne).le (sq_nonneg N)
  have c := mul_le_mul_of_nonneg_left (p t ht ne).le (sq_nonneg b)
  have e := mul_le_mul_of_nonneg_left (q t ht ne).le (sq_nonneg b)
  unfold cost
  linarith only [a,c,e,h t ht ne]

/-- Two free diagonal coefficients achieve exact contact at the chosen ratio. -/
theorem line (hs : 0 < s) (N b : ℝ) :
    ∃ C W : ℝ, cost N b s = C + W * s ^ 5 ∧
      ∀ t > 0, t ≠ s → cost N b t < C + W * t ^ 5 := by
  obtain ⟨m,h⟩ := strict hs N b
  refine ⟨cost N b s - m * s ^ 5,m,(sub_add_cancel _ _).symm,?_⟩
  intro t ht ne
  exact (h t ht ne).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSupport
