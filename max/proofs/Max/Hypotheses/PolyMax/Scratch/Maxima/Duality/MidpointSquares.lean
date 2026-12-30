import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSupport
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Angular

/-! # Two angular squares for a marked observation midpoint

The automatic zero and the midpoint zero have ratio one and opposite
angular coordinates. Four free coefficients remain after normalizing.
Two make the squares vanish at a prescribed third point. The other two
give a supporting line to the scalar cost in the fifth power of the ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSquares

open Jet Angular MidpointSupport

set_option autoImplicit false
noncomputable section

/-- Two common off-diagonal and gradient parameters, then two diagonal terms. -/
structure Data where
  N : ℝ
  b : ℝ
  C : ℝ
  W : ℝ

/-- The functional has first diagonal coefficient one. -/
def weights (D : Data) : Weights := ⟨-1,D.N - D.b,1,D.b,D.C,1,D.b,D.W⟩

/-- The mixed term is measured against the signed angular component y. -/
def raw (D : Data) (t x y : ℝ) :=
  (1 - t) ^ 2 * H t + 2 * (1 - t) * y * (D.N * t * Q t - D.b * R t * x) +
    (D.C + D.W * t ^ 5 - (1 + t ^ 5)) * y ^ 2

/-- The first angular square controls the vertical direction. -/
def vertical (D : Data) (t y : ℝ) := (1 - t) * H t + 2 * D.N * t * Q t * y

/-- The second angular square controls the horizontal direction. -/
def horizontal (D : Data) (t x y : ℝ) := (1 - t) * H t * x - 2 * D.b * R t * y

/-- The residual after subtracting the cost from the supporting line. -/
def gap (D : Data) (t : ℝ) := D.C + D.W * t ^ 5 - cost D.N D.b t

/-- Exact solution at one prescribed angular point. -/
structure Contact (D : Data) (s u v : ℝ) : Prop where
  left : vertical D s v = 0
  right : horizontal D s u v = 0
  touch : gap D s = 0
  strict : ∀ t > 0, t ≠ s → 0 < gap D t

variable {D : Data} {s u v t x y : ℝ} {d θ : Jet.V}

theorem exists_contact (hs : 0 < s) (hv : v ≠ 0) (u : ℝ) : ∃ D, Contact D s u v := by
  let N := -((1 - s) * H s) / (2 * s * Q s * v)
  let b := ((1 - s) * H s * u) / (2 * R s * v)
  obtain ⟨C,W,h,g⟩ := line hs N b
  refine ⟨⟨N,b,C,W⟩, ?_, ?_, sub_eq_zero.mpr h.symm, fun t ht ne => sub_pos.mpr (g t ht ne)⟩
  · have := Q_pos hs
    simp only [vertical, N]
    field_simp
    ring
  have := R_pos hs
  simp only [horizontal, b]
  field_simp
  ring

theorem evaluated (D : Data) (hd : d ≠ 0) (t : ℝ) (hθ : radius d * radius θ = 1) :
    Pencil.radial d (test d (weights D)) t θ =
      raw D t (dot d θ) (dot (twist d) θ) := by
  rw [Angular.expand hd]
  simp only [weights, raw, H, P, Q, R]
  linear_combination (1 + t ^ 5) * Angular.unit hθ

private theorem cost_eq (ht : 0 < t) (N b : ℝ) :
    cost N b t = 1 + t ^ 5 - (1 - t) ^ 2 * H t / 2 +
      2 * ((N * t * Q t) ^ 2 + (b * R t) ^ 2) / H t := by
  have a := P_pos ht
  have c := Q_pos ht
  unfold cost H
  field_simp
  unfold P Q R
  ring

/-- The angular sum of squares holds on the complete unit circle. -/
theorem squares (D : Data) (ht : 0 < t) (unit : x ^ 2 + y ^ 2 = 1) :
    2 * H t * raw D t x y = vertical D t y ^ 2 + horizontal D t x y ^ 2 +
      2 * H t * gap D t * y ^ 2 := by
  have hp := H_pos ht
  unfold gap
  rw [cost_eq ht]
  unfold raw vertical horizontal
  field_simp
  linear_combination -((1 - t) ^ 2 * H t ^ 2) * unit

theorem Contact.nonnegative (h : Contact D s u v) (ht : 0 < t)
    (unit : x ^ 2 + y ^ 2 = 1) : 0 ≤ raw D t x y := by
  have hp := H_pos ht
  have g : 0 ≤ gap D t := by
    by_cases ne : t = s
    · rw [ne,h.touch]
    exact (h.strict t ht ne).le
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * H t by positivity)
  rw [squares D ht unit]
  positivity

theorem Contact.zero (h : Contact D s u v) (hs : 0 < s) (unit : u ^ 2 + v ^ 2 = 1) :
    raw D s u v = 0 := by
  apply mul_left_cancel₀ (mul_pos (by norm_num) (H_pos hs) : 0 < 2 * H s).ne'
  rw [squares D hs unit,h.left,h.right,h.touch]
  ring

theorem axis (D : Data) (x : ℝ) : raw D 1 x 0 = 0 := by simp [raw]

/-- Away from ratio one there is exactly one contact when s differs from one. -/
theorem Contact.unique (h : Contact D s u v) (ht : 0 < t) (ne : t ≠ 1)
    (unit : x ^ 2 + y ^ 2 = 1) (eq : raw D t x y = 0) : t = s ∧ x = u ∧ y = v := by
  have hp := H_pos ht
  have nz := mul_ne_zero (sub_ne_zero.mpr ne.symm) hp.ne'
  have e := squares D ht unit
  rw [eq,mul_zero] at e
  have hy : y ≠ 0 := by
    intro h0
    have a : 0 < vertical D t y ^ 2 := by
      rw [h0]
      exact sq_pos_of_ne_zero (by simpa [vertical] using nz)
    rw [h0] at a e
    nlinarith [sq_nonneg (horizontal D t x 0)]
  have ts : t = s := by
    by_contra bad
    have pos := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
      (h.strict t ht bad)) (sq_pos_of_ne_zero hy)
    nlinarith [sq_nonneg (vertical D t y), sq_nonneg (horizontal D t x y)]
  subst s
  rw [h.touch] at e
  have a : vertical D t y = 0 := by nlinarith [sq_nonneg (horizontal D t x y)]
  have b : horizontal D t x y = 0 := by nlinarith [sq_nonneg (vertical D t y)]
  have c := h.left
  unfold vertical at a c
  have f : 2 * D.N * t * Q t ≠ 0 := by intro k; rw [k,zero_mul,add_zero] at a; exact nz a
  have yv : y = v := mul_left_cancel₀ f (by linarith)
  rw [yv] at b
  have j := h.right
  unfold horizontal at b j
  exact ⟨rfl,mul_left_cancel₀ nz (by linarith),yv⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSquares
