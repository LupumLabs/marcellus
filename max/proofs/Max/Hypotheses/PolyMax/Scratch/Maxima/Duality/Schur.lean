import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Certifying a symmetric quadratic form along the positive ray

For the radial problem a rational multiplier gives a three by three matrix.
It suffices to prove its determinant nonnegative and to check two strict
inequalities at its positive roots and one reference point. This avoids bounds
for all the principal minors away from the contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur

set_option autoImplicit false
noncomputable section

/-- Symmetric coefficients in the order of the first two diagonal entries,
their mixed entry, the two last-column entries and the final diagonal. -/
structure Block where
  x : ℝ
  y : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  c : ℝ

/-- The symmetric three-dimensional quadratic form. -/
def form (B : Block) (u v w : ℝ) : ℝ :=
  B.x * u ^ 2 + 2 * B.z * u * v + B.y * v ^ 2 +
    2 * (B.p * u + B.q * v) * w + B.c * w ^ 2

/-- Determinant of the symmetric matrix. -/
def det (B : Block) : ℝ :=
  (B.x * B.y - B.z ^ 2) * B.c -
    (B.y * B.p ^ 2 - 2 * B.z * B.p * B.q + B.x * B.q ^ 2)

/-- Trace of the Schur complement multiplied by the last diagonal entry. -/
def pivot (B : Block) : ℝ := B.c * (B.x + B.y) - B.p ^ 2 - B.q ^ 2

/-- Two strict scalar inequalities tested at isolated points. -/
def Good (B : Block) : Prop := 0 < B.c ∧ 0 < pivot B

private theorem binary {a b c : ℝ} (h : 0 < a + b) (e : 0 ≤ a * b - c ^ 2)
    (u v : ℝ) : 0 ≤ a * u ^ 2 + 2 * c * u * v + b * v ^ 2 := by
  by_cases ha : 0 < a
  · apply nonneg_of_mul_nonneg_right _ ha
    rw [show a * (a * u ^ 2 + 2 * c * u * v + b * v ^ 2) =
      (a * u + c * v) ^ 2 + (a * b - c ^ 2) * v ^ 2 by ring]
    positivity
  have hb : 0 < b := by linarith
  apply nonneg_of_mul_nonneg_right _ hb
  rw [show b * (a * u ^ 2 + 2 * c * u * v + b * v ^ 2) =
    (c * u + b * v) ^ 2 + (a * b - c ^ 2) * u ^ 2 by ring]
  positivity

/-- The two strict pivots and a weak determinant certify semidefiniteness. -/
theorem form_nonneg {B : Block} (h : Good B) (e : 0 ≤ det B) (u v w : ℝ) :
    0 ≤ form B u v w := by
  let a := B.c * B.x - B.p ^ 2
  let b := B.c * B.y - B.q ^ 2
  let c := B.c * B.z - B.p * B.q
  have hab : 0 < a + b := h.2.trans_eq (by unfold pivot a b; ring)
  have hd : 0 ≤ a * b - c ^ 2 :=
    (mul_nonneg h.1.le e).trans_eq (by unfold det a b c; ring)
  apply nonneg_of_mul_nonneg_right _ h.1
  exact (add_nonneg (binary hab hd u v)
    (sq_nonneg (B.p * u + B.q * v + B.c * w))).trans_eq (by unfold a b c form; ring)

/-- A first loss of one of the two strict inequalities requires determinant zero. -/
theorem boundary {B : Block} (e : 0 ≤ det B) (h : min B.c (pivot B) = 0) :
    det B = 0 := by
  have hc : 0 ≤ B.c := h.ge.trans (min_le_left _ _)
  have hp : 0 ≤ pivot B := h.ge.trans (min_le_right _ _)
  rcases hc.eq_or_lt with he | h₀
  · unfold pivot at hp
    rw [← he] at hp
    have h₁ : B.p = 0 := by nlinarith [sq_nonneg B.q]
    have h₂ : B.q = 0 := by nlinarith [sq_nonneg B.p]
    simp [det, h₁, h₂, ← he]
  have he : pivot B = 0 := by
    apply le_antisymm _ hp
    by_contra! ht
    exact (lt_min h₀ ht).ne h.symm
  by_contra hne
  have hd := mul_pos h₀ (lt_of_le_of_ne e (Ne.symm hne))
  have id : pivot B ^ 2 =
      (B.c * (B.x - B.y) - B.p ^ 2 + B.q ^ 2) ^ 2 +
      4 * (B.c * B.z - B.p * B.q) ^ 2 + 4 * (B.c * det B) := by
    unfold pivot det
    ring
  rw [he] at id
  linarith only [id, hd, sq_nonneg (B.c * (B.x - B.y) - B.p ^ 2 + B.q ^ 2),
    sq_nonneg (B.c * B.z - B.p * B.q)]

/-- It suffices to test the two pivots at the determinant roots and a reference
point. A path on the positive ray needs no a priori regularity at zero. -/
theorem path {F : ℝ → Block}
    (hc : ContinuousOn (fun t => (F t).c) (Set.Ioi 0))
    (hp : ContinuousOn (fun t => pivot (F t)) (Set.Ioi 0))
    (h₁ : Good (F 1)) (hd : ∀ t > 0, 0 ≤ det (F t))
    (roots : ∀ t > 0, det (F t) = 0 → Good (F t)) :
    ∀ t > 0, Good (F t) := by
  intro t ht
  rw [Good, ← lt_min_iff]
  by_contra! h
  obtain ⟨s, hs, eq⟩ := isPreconnected_Ioi.intermediate_value
    (show t ∈ Set.Ioi (0 : ℝ) from ht)
    (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
    (hc.inf hp) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h, (lt_min h₁.1 h₁.2).le⟩)
  have h₀ := roots s hs (boundary (hd _ hs) eq)
  exact (lt_min h₀.1 h₀.2).ne eq.symm

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur
