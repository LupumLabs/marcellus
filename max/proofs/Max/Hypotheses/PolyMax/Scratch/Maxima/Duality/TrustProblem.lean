import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBasis
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowChart

/-! # The compact problem without angular variables

The exact criterion is pointwise in the four original positions. It does
not discard equal radii, zero gradient coefficients or singular pivots.
For each radius there is one free real multiplier and no angular quantifier.
The remaining global existence problem is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProblem

open Jet Cone Exclusion Inversion WindowBlock WindowChart TrustRay TrustBasis
open Rectangle (direction)
open Angular (test)

set_option autoImplicit false
noncomputable section

variable {x y a b z : V} {W : Data}

/-- The explicit eight coefficients must be nonzero as a tuple, solve the
two contact equations and pass the real principal minor test at every radius. -/
structure Solution (W : Data) (p : Pair) : Prop where
  ne : physical W ≠ 0
  first : Touch W p.1
  second : Touch W p.2
  sign : Test W

/-- A compact scalar contact tests the actual inverted source. -/
theorem touch_coord (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    Touch W (coordRay x y z) ↔
    Pencil.value (y - x) (test (y - x) (weights W)) (chart x y z) = 0 := by
  rw [coordRay, touch_iff (sub_ne_zero.mpr xy.symm) (ratio_pos zx zy)
    (Rectangle.unit xy zx zy), direction, smul_inv_smul₀ (ratio_pos zx zy).ne']

/-- Exact transfer for a specified coefficient vector. -/
theorem solution_iff (opp : Opposite a b x y) :
    Solution W (params x y a b) ↔ Certificate x y a b (test (y - x) (weights W)) := by
  obtain ⟨xy,ax,ay,bx,by'⟩ := distinct opp
  have hd := sub_ne_zero.mpr xy.symm
  rw [Pencil.certificate_iff opp, Pencil.Fits, nonzero_iff hd, positive_iff hd,
    ← touch_coord xy ax ay, ← touch_coord xy bx by']
  exact ⟨fun h => ⟨h.ne,h.sign,h.first,h.second⟩,
    fun h => ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩⟩

/-- A compact solution is equivalent to the original search over the entire
dual jet space. The forced uniform zeros give the eight coordinates. -/
theorem exists_iff (opp : Opposite a b x y) :
    (∃ L, Certificate x y a b L) ↔ ∃ W, Solution W (params x y a b) := by
  constructor
  · rintro ⟨L,c⟩
    obtain ⟨W,rfl⟩ := realize (sub_ne_zero.mpr (distinct opp).1.symm)
      (Far.uniform_zero (Limits.extend c))
    exact ⟨W, (solution_iff opp).mpr c⟩
  rintro ⟨W,h⟩
  exact ⟨_,(solution_iff opp).mp h⟩

/-- Open univariate problem with free pointwise multiplier. -/
def Compact : Prop := ∀ a b x y, a ≠ b → Opposite a b x y →
  ∃ W, Solution W (params x y a b)

/-- Exact global reduction without a genericity hypothesis. -/
theorem separates_iff : Separates ↔ Compact := by
  unfold Separates Compact
  exact ⟨fun h a b x y ne opp => (exists_iff opp).mp (h a b x y ne opp),
    fun h a b x y ne opp => (exists_iff opp).mpr (h a b x y ne opp)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProblem
