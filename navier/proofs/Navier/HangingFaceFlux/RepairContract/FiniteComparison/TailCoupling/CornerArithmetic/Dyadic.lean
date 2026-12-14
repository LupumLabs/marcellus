import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.Energy
import Mathlib.Tactic.NormNum

/-! Integer numerators for dyadic nodal values and positive power-of-two side widths. -/

open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic
namespace Dyadic

def decode (bits : ℕ) (v : ℤ) : ℚ := (v : ℚ) / 2 ^ bits

def energyScale (bits shift : ℕ) : ℚ := 2 ^ (2 * bits + shift + 1)

theorem energyScale_pos (bits shift : ℕ) : 0 < energyScale bits shift :=
  pow_pos (by decide) _

/-- Here `ex` and `ey` are the power-of-two exponents of the side widths before decoding. -/
def gradientNumerator (shift ex ey : ℕ) (d : ℤ × ℤ) : ℤ :=
  d.1 ^ 2 * 2 ^ (shift + ey - ex) + d.2 ^ 2 * 2 ^ (shift + ex - ey)

def crossNumerator (shift : ℕ) (dχ dψ : ℤ × ℤ) : ℤ :=
  (dχ.2 * dψ.1 - dχ.1 * dψ.2) * 2 ^ shift

def rectangleGradientNumerator (shift ex ey : ℕ) (u : CellNodes ℤ) : ℤ :=
  gradientNumerator shift ex ey (Triangle.lower.differences u) +
    gradientNumerator shift ex ey (Triangle.upper.differences u)

def rectangleCrossNumerator (shift : ℕ) (χ ψ : CellNodes ℤ) : ℤ :=
  crossNumerator shift (Triangle.lower.differences χ) (Triangle.lower.differences ψ) +
    crossNumerator shift (Triangle.upper.differences χ) (Triangle.upper.differences ψ)

private theorem differences_decode (t : Triangle) (bits : ℕ) (u : CellNodes ℤ) :
    t.differences (u.map (decode bits)) =
      (decode bits (t.differences u).1, decode bits (t.differences u).2) := by
  cases t <;> simp [Triangle.differences, CellNodes.map, decode, sub_div]

private theorem scaled_axis (bits coordinateBits shift along across : ℕ)
    (h : along ≤ shift + across) (d : ℤ) :
    energyScale bits shift *
      (((2 : ℚ) ^ across / 2 ^ coordinateBits) /
        (2 * ((2 : ℚ) ^ along / 2 ^ coordinateBits)) * decode bits d ^ 2) =
      (d : ℚ) ^ 2 * 2 ^ (shift + across - along) := by
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  rw [energyScale, pow_add _ (2 * bits + shift) 1, pow_one, pow_add _ (2 * bits) shift,
    Nat.mul_comm 2 bits, pow_mul, pow_sub₀ _ htwo h, pow_add _ shift across, decode]
  field_simp

/-- The exponent bounds prevent truncation by natural-number subtraction. -/
theorem scaledGradientEnergy (t : Triangle) (s : Sides) (bits coordinateBits shift ex ey : ℕ)
    (hx : s.width = (2 : ℚ) ^ ex / 2 ^ coordinateBits)
    (hy : s.height = (2 : ℚ) ^ ey / 2 ^ coordinateBits)
    (hex : ex ≤ shift + ey) (hey : ey ≤ shift + ex) (u : CellNodes ℤ) :
    energyScale bits shift * t.gradientEnergy s (u.map (decode bits)) =
      (gradientNumerator shift ex ey (t.differences u) : ℚ) := by
  rw [Triangle.gradientEnergy_eq, differences_decode, hx, hy, mul_add]
  simpa only [gradientNumerator, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
    congrArg₂ (· + ·) (scaled_axis bits coordinateBits shift ex ey hex (t.differences u).1)
      (scaled_axis bits coordinateBits shift ey ex hey (t.differences u).2)

/-- The signed cross numerator uses the same scale for any positive side widths. -/
theorem scaledRotatedCross (t : Triangle) (s : Sides) (bits shift : ℕ) (χ ψ : CellNodes ℤ) :
    energyScale bits shift * t.rotatedCross s (χ.map (decode bits)) (ψ.map (decode bits)) =
      (crossNumerator shift (t.differences χ) (t.differences ψ) : ℚ) := by
  rw [Triangle.rotatedCross_eq, differences_decode, differences_decode]
  simp only [energyScale, crossNumerator, decode, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat]
  rw [pow_add _ (2 * bits + shift) 1, pow_one, pow_add _ (2 * bits) shift,
    Nat.mul_comm 2 bits, pow_mul]
  field_simp

theorem scaledRectangleEnergy (s : Sides) (bits coordinateBits shift ex ey : ℕ)
    (hx : s.width = (2 : ℚ) ^ ex / 2 ^ coordinateBits)
    (hy : s.height = (2 : ℚ) ^ ey / 2 ^ coordinateBits)
    (hex : ex ≤ shift + ey) (hey : ey ≤ shift + ex) (u : CellNodes ℤ) :
    energyScale bits shift * s.rectangleEnergy (u.map (decode bits)) =
      (rectangleGradientNumerator shift ex ey u : ℚ) := by
  simp only [Sides.rectangleEnergy, rectangleGradientNumerator, mul_add, Int.cast_add,
    scaledGradientEnergy _ s bits coordinateBits shift ex ey hx hy hex hey]

theorem scaledRectangleCross (s : Sides) (bits shift : ℕ) (χ ψ : CellNodes ℤ) :
    energyScale bits shift * s.rectangleCross (χ.map (decode bits)) (ψ.map (decode bits)) =
      (rectangleCrossNumerator shift χ ψ : ℚ) := by
  simp only [Sides.rectangleCross, rectangleCrossNumerator, mul_add, Int.cast_add,
    scaledRotatedCross]

end Dyadic

namespace Grid

variable {nx ny : ℕ}

/-- The exponents are linked to the actual spacings, and all integer shift counts are valid. -/
structure DyadicLayout (grid : Grid nx ny) where
  coordinateBits : ℕ
  shift : ℕ
  ex : Fin nx → ℕ
  ey : Fin ny → ℕ
  width_eq (i : Fin nx) : grid.x i.succ - grid.x i.castSucc = (2 : ℚ) ^ ex i / 2 ^ coordinateBits
  height_eq (j : Fin ny) : grid.y j.succ - grid.y j.castSucc = (2 : ℚ) ^ ey j / 2 ^ coordinateBits
  ex_le (i : Fin nx) (j : Fin ny) : ex i ≤ shift + ey j
  ey_le (i : Fin nx) (j : Fin ny) : ey j ≤ shift + ex i

def decodeNodes (bits : ℕ) (u : NodalValues ℤ nx ny) : NodalValues ℚ nx ny :=
  fun i j => Dyadic.decode bits (u i j)

@[simp] theorem cellNodes_decodeNodes (bits : ℕ) (u : NodalValues ℤ nx ny) (c : Cell nx ny) :
    cellNodes (decodeNodes bits u) c = (cellNodes u c).map (Dyadic.decode bits) := rfl

namespace DyadicLayout

variable {grid : Grid nx ny} (layout : DyadicLayout grid)

def fieldNumerator (inQ : Cell nx ny → Bool) (χ : NodalValues ℤ nx ny) : ℤ :=
  ∑ c, if inQ c then
    Dyadic.rectangleGradientNumerator layout.shift (layout.ex c.1) (layout.ey c.2) (cellNodes χ c)
  else 0

def comparisonNumerator (ψ : NodalValues ℤ nx ny) : ℤ :=
  ∑ c, Dyadic.rectangleGradientNumerator layout.shift (layout.ex c.1) (layout.ey c.2) (cellNodes ψ c)

def crossNumerator (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℤ nx ny) : ℤ :=
  ∑ c, if inQ c then Dyadic.rectangleCrossNumerator layout.shift (cellNodes χ c) (cellNodes ψ c)
  else 0

private theorem scaledRectangleEnergy_at (bits : ℕ) (u : NodalValues ℤ nx ny) (c : Cell nx ny) :
    Dyadic.energyScale bits layout.shift * (grid.sides c).rectangleEnergy
        (cellNodes (decodeNodes bits u) c) =
      (Dyadic.rectangleGradientNumerator layout.shift (layout.ex c.1) (layout.ey c.2)
        (cellNodes u c) : ℚ) := by
  rw [cellNodes_decodeNodes]
  exact Dyadic.scaledRectangleEnergy (grid.sides c) bits layout.coordinateBits layout.shift
    (layout.ex c.1) (layout.ey c.2) (layout.width_eq c.1) (layout.height_eq c.2)
    (layout.ex_le c.1 c.2) (layout.ey_le c.1 c.2) (cellNodes u c)

theorem scaledFieldEnergy (bits : ℕ) (inQ : Cell nx ny → Bool) (χ : NodalValues ℤ nx ny) :
    Dyadic.energyScale bits layout.shift * grid.fieldEnergy inQ (decodeNodes bits χ) =
      (layout.fieldNumerator inQ χ : ℚ) := by
  simp only [Grid.fieldEnergy, fieldNumerator, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases inQ c
  · simp
  · exact layout.scaledRectangleEnergy_at bits χ c

theorem scaledComparisonEnergy (bits : ℕ) (ψ : NodalValues ℤ nx ny) :
    Dyadic.energyScale bits layout.shift * grid.comparisonEnergy (decodeNodes bits ψ) =
      (layout.comparisonNumerator ψ : ℚ) := by
  simp only [Grid.comparisonEnergy, comparisonNumerator, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun c _ => layout.scaledRectangleEnergy_at bits ψ c

theorem scaledCrossEnergy (bits : ℕ) (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℤ nx ny) :
    Dyadic.energyScale bits layout.shift * grid.crossEnergy inQ (decodeNodes bits χ) (decodeNodes bits ψ) =
      (layout.crossNumerator inQ χ ψ : ℚ) := by
  simp only [Grid.crossEnergy, crossNumerator, Finset.mul_sum, Int.cast_sum, cellNodes_decodeNodes]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases inQ c <;> simp [Dyadic.scaledRectangleCross]

end DyadicLayout
end Grid

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic
