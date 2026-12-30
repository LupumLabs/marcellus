import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur

/-! # A finite test for all positive semidefinite blocks

The compact ray problem can produce singular pivots. Testing all principal
minors keeps the characterization exact even when the last diagonal is zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMinors

open Schur

set_option autoImplicit false
noncomputable section

/-- A real symmetric block is positive semidefinite. -/
def PSD (B : Block) : Prop := ∀ x y w, 0 ≤ form B x y w

/-- The seven nonempty principal minors in dimension three. -/
structure Minors (B : Block) : Prop where
  first : 0 ≤ B.x
  second : 0 ≤ B.y
  last : 0 ≤ B.c
  top : B.z ^ 2 ≤ B.x * B.y
  left : B.p ^ 2 ≤ B.x * B.c
  right : B.q ^ 2 ≤ B.y * B.c
  full : 0 ≤ det B

/-- Semidefiniteness in dimension two, including the zero form. -/
def Binary (a b c : ℝ) : Prop := ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2

variable {a b c : ℝ} {B : Block}

theorem binary_iff : Binary a b c ↔ 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0
    have hc : 0 ≤ c := by simpa using h 0 1
    refine ⟨ha, hc, ?_⟩
    rcases ha.eq_or_lt with z | pos
    · subst a
      have hb : b = 0 := by
        by_contra ne
        have k := h (-(c + 1) / (2 * b)) 1
        rw [zero_mul, zero_add, mul_div_cancel₀ _ (by positivity : 2 * b ≠ 0)] at k
        linarith
      rw [hb]
      simp
    apply le_of_mul_le_mul_left _ pos
    linarith only [h (-b) a]
  rintro ⟨ha,hc,e⟩ x y
  rcases ha.eq_or_lt with z | pos
  · subst a
    have hb : b = 0 := by nlinarith
    rw [hb]
    simp [mul_nonneg hc (sq_nonneg y)]
  apply nonneg_of_mul_nonneg_right _ pos
  have d := mul_nonneg (sub_nonneg.mpr e) (sq_nonneg y)
  linarith only [d, sq_nonneg (a * x + b * y)]

theorem PSD.top (h : PSD B) : Binary B.x B.z B.y := by
  intro x y
  simpa [form] using h x y 0

theorem PSD.left (h : PSD B) : Binary B.x B.p B.c := by
  intro x w
  simpa [form, mul_assoc] using h x 0 w

theorem PSD.right (h : PSD B) : Binary B.y B.q B.c := by
  intro y w
  simpa [form, mul_assoc] using h 0 y w

private theorem square (B : Block) (x y w : ℝ) :
    B.c * form B x y w =
      (B.c * B.x - B.p ^ 2) * x ^ 2 +
      2 * (B.c * B.z - B.p * B.q) * x * y + (B.c * B.y - B.q ^ 2) * y ^ 2 +
      (B.p * x + B.q * y + B.c * w) ^ 2 := by unfold form; ring

private theorem identity (B : Block) :
    (B.c * B.x - B.p ^ 2) * (B.c * B.y - B.q ^ 2) -
      (B.c * B.z - B.p * B.q) ^ 2 = B.c * det B := by unfold det; ring

theorem PSD.minors (h : PSD B) : Minors B := by
  obtain ⟨a,b,d⟩ := binary_iff.mp h.top
  obtain ⟨_,c,g⟩ := binary_iff.mp h.left
  obtain ⟨_,_,j⟩ := binary_iff.mp h.right
  refine ⟨a, b, c, d, g, j, ?_⟩
  rcases c.eq_or_lt with e | pos
  · have hp : B.p = 0 := by rw [← e] at g; nlinarith
    have hq : B.q = 0 := by rw [← e] at j; nlinarith
    simp [det, hp, hq, ← e]
  have k : Binary (B.c * B.x - B.p ^ 2) (B.c * B.z - B.p * B.q)
      (B.c * B.y - B.q ^ 2) := by
    intro x y
    have w := mul_nonneg pos.le (h x y (-(B.p * x + B.q * y) / B.c))
    rw [square, mul_div_cancel₀ _ pos.ne', add_neg_cancel] at w
    simpa using w
  apply nonneg_of_mul_nonneg_right _ pos
  rw [← identity]
  exact sub_nonneg.mpr (binary_iff.mp k).2.2

theorem Minors.psd (h : Minors B) : PSD B := by
  intro x y w
  rcases h.last.eq_or_lt with e | pos
  · have hp : B.p = 0 := by have := h.left; rw [← e] at this; nlinarith
    have hq : B.q = 0 := by have := h.right; rw [← e] at this; nlinarith
    simpa [form, hp, hq, ← e] using (binary_iff.mpr ⟨h.first,h.second,h.top⟩) x y
  have k : Binary (B.c * B.x - B.p ^ 2) (B.c * B.z - B.p * B.q)
      (B.c * B.y - B.q ^ 2) := by
    apply binary_iff.mpr
    refine ⟨sub_nonneg.mpr (by rw [mul_comm]; exact h.left),
      sub_nonneg.mpr (by rw [mul_comm]; exact h.right), ?_⟩
    rw [← sub_nonneg, identity]
    exact mul_nonneg h.last h.full
  apply nonneg_of_mul_nonneg_right _ pos
  rw [square]
  exact add_nonneg (k x y) (sq_nonneg _)

/-- Finite algebraic criterion without any strictness restriction. -/
theorem psd_iff : PSD B ↔ Minors B := ⟨PSD.minors, Minors.psd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMinors
