import Navier.Semantics.UnitSign.WeightedObstruction.Reduction

/-! The plane curve of the reduction is birational to `Y^2 = X^3 + 1`, and the consequences of
its rational points.

`(V, y) ↦ (1 / V, (2 V y + V^2 - V/2) / V^2)` and `(X, Y) ↦ (1 / X, (Y - 1) / (2 X) + 1/4)` are
mutually inverse off `V = 0`, `X = 0` and carry `Curve` to `Y^2 = X^3 + 1`
(`curve_iff_mordell`, `mordell_iff_curve`): with `w = 2 V y + V^2 - V/2`,
`w^2 - V^4 - V = V (4 V y^2 + 4 V (V - 1/2) y - V^2 + V/4 - 1)`.

`MordellPoints` is the plain proposition that the affine rational points of `Y^2 = X^3 + 1` are
`(-1, 0)`, `(0, ±1)`, `(2, ±3)` (rank zero, torsion of order six). It is a hypothesis here, not an
axiom. Only its consequence `0 < X → X = 2` is used: the points of `Curve` with `V > 0` are then
`(1/2, ±3/4)` (`curve_points`), where `32 V y^2 = 9`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

/-- The affine rational points of `Y^2 = X^3 + 1` are `(-1, 0)`, `(0, ±1)`, `(2, ±3)`. -/
def MordellPoints : Prop :=
  ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
    (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3))

/-- The five points do lie on the curve. -/
theorem mordellPoints_on_curve :
    (0 : ℚ) ^ 2 = (-1) ^ 3 + 1 ∧ (1 : ℚ) ^ 2 = 0 ^ 3 + 1 ∧ (-1 : ℚ) ^ 2 = 0 ^ 3 + 1 ∧
      (3 : ℚ) ^ 2 = 2 ^ 3 + 1 ∧ (-3 : ℚ) ^ 2 = 2 ^ 3 + 1 := by
  norm_num

/-- The map from `Curve` to `Y^2 = X^3 + 1`. -/
def toMordell (V y : ℚ) : ℚ × ℚ := (1 / V, (2 * V * y + V ^ 2 - V / 2) / V ^ 2)

/-- The inverse map. -/
def ofMordell (x Y : ℚ) : ℚ × ℚ := (1 / x, (Y - 1) / (2 * x) + 1 / 4)

theorem curve_iff_mordell {V y : ℚ} (hV : V ≠ 0) :
    Curve V y ↔ (toMordell V y).2 ^ 2 = (toMordell V y).1 ^ 3 + 1 := by
  have key : (toMordell V y).2 ^ 2 - ((toMordell V y).1 ^ 3 + 1) =
      (4 * V * y ^ 2 + 4 * V * (V - 1 / 2) * y - (V ^ 2 - V / 4 + 1)) / V ^ 3 := by
    simp only [toMordell]
    field_simp
    ring
  rw [Curve, ← sub_eq_zero, ← sub_eq_zero (a := (toMordell V y).2 ^ 2), key,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hV)]

theorem mordell_iff_curve {x Y : ℚ} (hx : x ≠ 0) :
    Y ^ 2 = x ^ 3 + 1 ↔ Curve (ofMordell x Y).1 (ofMordell x Y).2 := by
  have key : 4 * (ofMordell x Y).1 * (ofMordell x Y).2 ^ 2 +
      4 * (ofMordell x Y).1 * ((ofMordell x Y).1 - 1 / 2) * (ofMordell x Y).2 -
      ((ofMordell x Y).1 ^ 2 - (ofMordell x Y).1 / 4 + 1) = (Y ^ 2 - (x ^ 3 + 1)) / x ^ 3 := by
    simp only [ofMordell]
    field_simp
    ring
  rw [Curve, ← sub_eq_zero, ← sub_eq_zero (a := 4 * _ * _ ^ 2 + _), key, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 3 hx)]

theorem ofMordell_toMordell {V y : ℚ} (hV : V ≠ 0) :
    ofMordell (toMordell V y).1 (toMordell V y).2 = (V, y) := by
  simp only [toMordell, ofMordell, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring

theorem toMordell_ofMordell {x Y : ℚ} (hx : x ≠ 0) :
    toMordell (ofMordell x Y).1 (ofMordell x Y).2 = (x, Y) := by
  simp only [toMordell, ofMordell, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp
    ring

/-- Under `MordellPoints` the points of `Curve` with `V > 0` are `(1/2, ±3/4)`. -/
theorem curve_points (hE : MordellPoints) {V y : ℚ} (hV : 0 < V) (h : Curve V y) :
    V = 1 / 2 ∧ (y = 3 / 4 ∨ y = -3 / 4) := by
  have hm := (curve_iff_mordell hV.ne').mp h
  have hx : 0 < (toMordell V y).1 := by simp only [toMordell]; positivity
  have h2 : (toMordell V y).1 = 2 := by
    rcases hE _ _ hm with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · linarith
    · linarith
    · exact h1
  have hV2 : V = 1 / 2 := by
    simp only [toMordell] at h2
    field_simp at h2
    linarith
  refine ⟨hV2, ?_⟩
  subst hV2
  unfold Curve at h
  have : (y - 3 / 4) * (y + 3 / 4) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.mp this with h3 | h3
  · left
    linarith
  · right
    linarith

/-- Under `MordellPoints`, one square per group for `cubic d` (`d ≠ 0, 6`) leaves a reserve at
most `λ (d - 8)` at the certificate's own scale `λ = K / s^2`, `s` the constant square: the
`V = 0` stratum gives `λ (d - 8)`, the curve points give `λ (d - 9)`. -/
theorem offset_le (hE : MordellPoints) {d : ℚ} (hd0 : d ≠ 0) (hd6 : d ≠ 6)
    {c : WeightedCertificate} (hc : c.Valid (cubic d)) (h₁ : OneSquare c.first)
    (h₂ : OneSquare c.second) : c.offset ≤ c.scale / c.square.coeff 0 ^ 2 * (d - 8) := by
  obtain ⟨hlam, hid, hd₁, hd₂⟩ := flat_identity hd0 hd6 hc
  set lam := c.scale / c.square.coeff 0 ^ 2
  obtain ⟨a, F, -, hF, hsF⟩ := h₁.linear hd₁
  obtain ⟨b, G, hb, hG, hsG⟩ := h₂.linear hd₂
  rw [hsF, hsG] at hid
  rcases coeff_reduction hlam hb hF hG hid with h | ⟨V, y, hV, hcurve, h⟩
  · exact h.le
  · obtain ⟨rfl, hy⟩ := curve_points hE hV hcurve
    have hy2 : y ^ 2 = 9 / 16 := by rcases hy with rfl | rfl <;> norm_num
    rw [h, hy2]
    nlinarith

end WeightedObstruction

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.curve_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.curve_points

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.offset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.offset_le
