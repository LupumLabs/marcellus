import Max.Hypotheses.PolyMax.Witness.Polar

/-! # Finite tests for a rational root box

The 2D probes at distance D times the radius enclose the entire D-dimensional
cube by convexity. Independent choices for the three position slots and
one direction suffice. No square roots or matrix inversions are tested.
-/

namespace Max.Hypotheses.PolyMax.Witness

open Lift

set_option autoImplicit false

variable {σ ι R : Type*}

/-- Coordinates use the sup norm. The matrix approximates a left inverse
of the derivative at the center. -/
structure Box (σ R : Type*) where
  center : σ → R
  radius : R
  left : σ → σ → R

variable [CommRing R]

def applyRows [Fintype σ] (a : σ → σ → R) (v : σ → R) : σ → R :=
  fun i => ∑ j, a i j * v j

def probe [Fintype σ] [DecidableEq σ] (x : σ → R) (r : R) (b : σ × Bool) : σ → R :=
  x + Pi.single b.1 (if b.2 then (Fintype.card σ : R) * r else -((Fintype.card σ : R) * r))

variable [Fintype ι]

def defect (p : ι → Fin 3 → R) (q : ι → R) (L : Coord ι → Coord ι → R)
    (a b c d : Coord ι → R) : Coord ι → R :=
  d - applyRows L (polar p q a b c d)

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The inverse-distance coordinates remain positive on the whole box.
The other tests bound the center correction and the derivative of the
iteration. Strict margins make the passing data open over the reals. -/
def Passes [DecidableEq ι] (p : ι → Fin 3 → R) (q : ι → R) (B : Box (Coord ι) R) : Prop :=
  0 < B.radius ∧
  (∀ i, B.radius < B.center (.inr i)) ∧
  (∀ i, 2 * |applyRows B.left (system p q B.center) i| < B.radius) ∧
  ∀ a b c d i, 2 * |defect p q B.left
    (probe B.center B.radius a) (probe B.center B.radius b) (probe B.center B.radius c)
    (probe 0 1 d) i| < 1

/-- One coordinate gap separates two closed boxes. -/
def Apart (A B : Box σ R) : Prop :=
  ∃ i, A.radius + B.radius < |A.center i - B.center i|

instance [Fintype σ] (A B : Box σ ℚ) : Decidable (Apart A B) := by
  unfold Apart
  infer_instance

instance [DecidableEq ι] (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ) :
    Decidable (Passes p q B) := by
  unfold Passes
  infer_instance

end Max.Hypotheses.PolyMax.Witness
