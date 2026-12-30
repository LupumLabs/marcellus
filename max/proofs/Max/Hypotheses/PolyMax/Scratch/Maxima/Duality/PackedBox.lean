import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedExpr

/-! # Three charts for polynomial positivity on the bounded parameters

Map the open unit intervals in h and z and the interval (-1,1) in u into
positive orthant coordinates. For determinants with interior double zeros
at z = h, separate the two orders first. On either chart the contact becomes
the face with third coordinate zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedBox

open Packed PackedExpr

set_option autoImplicit false

/-- Three choices for the test parameter, independent or on either side. -/
inductive Order where
  | free | above | below

/-- Packed numerator and denominator polynomials in the chosen chart. -/
def chart (b : ℕ) (o : Order) : Context :=
  let one := term b 1 0
  let X := term b 1 (1, 0, 0)
  let Y := term b 1 (0, 1, 0)
  let W := term b 1 (0, 0, 1)
  let H := one + X
  let U := one + Y
  match o with
  | .free => ⟨X, Y + -one, W, H, U, one + W⟩
  | .above => ⟨X, Y + -one, X * (one + W), H, U, one + X * (one + W)⟩
  | .below => ⟨X, Y + -one, X, H, U, one + W + X⟩

/-- A finite integer computation for one expression in one chart. -/
def Pass (b : ℕ) (o : Order) (e : E) := Valid b (compile b (chart b o) e).p

instance (b : ℕ) (o : Order) (e : E) : Decidable (Pass b o e) := by unfold Pass; infer_instance

noncomputable section

variable {b : ℕ} {e : E} {h u z : ℝ}

private theorem basics (b : ℕ) (X Y W : ℝ) :
    Correct b (X, Y, W) X (term b 1 (1, 0, 0)) ∧
    Correct b (X, Y, W) Y (term b 1 (0, 1, 0)) ∧
    Correct b (X, Y, W) W (term b 1 (0, 0, 1)) ∧
    Correct b (X, Y, W) 1 (term b 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [value] using single b 1 (X, Y, W) (1, 0, 0)
  · simpa [value] using single b 1 (X, Y, W) (0, 1, 0)
  · simpa [value] using single b 1 (X, Y, W) (0, 0, 1)
  · simpa using const b 1 (X, Y, W)

/-- Conditions on the contact parameters shared by the three charts. -/
structure Inside (h u : ℝ) : Prop where
  lo : 0 < h
  hi : h < 1
  left : -1 < u
  right : u < 1

private theorem coordinates (a : Inside h u) :
    0 < h / (1 - h) ∧ 0 < (1 + u) / (1 - u) ∧
    h * (1 + h / (1 - h)) = h / (1 - h) ∧
    u * (1 + (1 + u) / (1 - u)) = (1 + u) / (1 - u) + -1 := by
  have hx := sub_pos.mpr a.hi
  have hy := sub_pos.mpr a.right
  refine ⟨div_pos a.lo hx, div_pos (by linarith [a.left]) hy, ?_, ?_⟩ <;> field_simp <;> ring

/-- A strictly positive polynomial in the open box. -/
theorem positive (a : Inside h u) (lo : 0 < z) (hi : z < 1) (test : Pass b .free e) :
    0 < eval (h, u, z) e := by
  let X := h / (1 - h)
  let Y := (1 + u) / (1 - u)
  let W := z / (1 - z)
  obtain ⟨hx, hy, eh, eu⟩ := coordinates a
  have hw : 0 < W := div_pos lo (sub_pos.mpr hi)
  have ez : z * (1 + W) = W := by
    have := sub_pos.mpr hi
    unfold W; field_simp; ring
  obtain ⟨fx, fy, fw, one⟩ := basics b X Y W
  have r : Realizes b (chart b .free) (X, Y, W) (h, u, z) (1 + X, 1 + Y, 1 + W) := by
    refine ⟨?_, ?_, ?_, one.add fx, one.add fy, one.add fw⟩
    · exact eh.symm ▸ fx
    · exact eu.symm ▸ fy.add one.neg
    · exact ez.symm ▸ fw
  exact (r.sign test (add_pos one_pos hx) (add_pos one_pos hy) (add_pos one_pos hw)
    hx hy hw.le).2 hw

/-- Positivity above the contact, with a weak sign at the contact. -/
theorem upper (a : Inside h u) (le : h ≤ z) (hi : z < 1) (test : Pass b .above e) :
    0 ≤ eval (h, u, z) e ∧ (h < z → 0 < eval (h, u, z) e) := by
  let X := h / (1 - h)
  let Y := (1 + u) / (1 - u)
  let W := (z - h) / (h * (1 - z))
  obtain ⟨hx, hy, eh, eu⟩ := coordinates a
  have hd := mul_pos a.lo (sub_pos.mpr hi)
  have hw : 0 ≤ W := div_nonneg (sub_nonneg.mpr le) hd.le
  have ez : z * (1 + X * (1 + W)) = X * (1 + W) := by
    have := sub_pos.mpr hi
    have := sub_pos.mpr a.hi
    have := a.lo
    unfold W X; field_simp; ring
  obtain ⟨fx, fy, fw, one⟩ := basics b X Y W
  have r : Realizes b (chart b .above) (X, Y, W) (h, u, z)
      (1 + X, 1 + Y, 1 + X * (1 + W)) := by
    refine ⟨?_, ?_, ?_, one.add fx, one.add fy, one.add (fx.mul (one.add fw))⟩
    · exact eh.symm ▸ fx
    · exact eu.symm ▸ fy.add one.neg
    · exact ez.symm ▸ fx.mul (one.add fw)
  have hw' := add_pos_of_pos_of_nonneg one_pos hw
  obtain ⟨nn, pos⟩ := r.sign test (add_pos one_pos hx) (add_pos one_pos hy)
    (add_pos one_pos (mul_pos hx hw')) hx hy hw
  exact ⟨nn, fun lt => pos (div_pos (sub_pos.mpr lt) hd)⟩

/-- Strict positivity below the contact. -/
theorem lower (a : Inside h u) (lo : 0 < z) (lt : z < h) (test : Pass b .below e) :
    0 < eval (h, u, z) e := by
  let X := h / (1 - h)
  let Y := (1 + u) / (1 - u)
  let W := (h - z) / (z * (1 - h))
  obtain ⟨hx, hy, eh, eu⟩ := coordinates a
  have hw : 0 < W := div_pos (sub_pos.mpr lt) (mul_pos lo (sub_pos.mpr a.hi))
  have ez : z * (1 + W + X) = X := by
    have := sub_pos.mpr a.hi
    unfold W X; field_simp; ring
  obtain ⟨fx, fy, fw, one⟩ := basics b X Y W
  have r : Realizes b (chart b .below) (X, Y, W) (h, u, z) (1 + X, 1 + Y, 1 + W + X) := by
    refine ⟨?_, ?_, ?_, one.add fx, one.add fy, (one.add fw).add fx⟩
    · exact eh.symm ▸ fx
    · exact eu.symm ▸ fy.add one.neg
    · exact ez.symm ▸ fx
  exact (r.sign test (add_pos one_pos hx) (add_pos one_pos hy)
    (add_pos (add_pos one_pos hw) hx) hx hy hw.le).2 hw

/-- A pair of finite tests isolates all possible zeros to the diagonal. -/
theorem diagonal (a : Inside h u) (lo : 0 < z) (hi : z < 1)
    (up : Pass b .above e) (down : Pass b .below e) :
    0 ≤ eval (h, u, z) e ∧ (eval (h, u, z) e = 0 → z = h) := by
  rcases lt_or_ge z h with lt | ge
  · have pos := lower a lo lt down
    exact ⟨pos.le, fun he => (pos.ne' he).elim⟩
  obtain ⟨nn, pos⟩ := upper a ge hi up
  exact ⟨nn, fun he => le_antisymm (not_lt.mp fun lt => (pos lt).ne' he) ge⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedBox
