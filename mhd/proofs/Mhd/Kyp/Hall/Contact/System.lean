import Mhd.Frontiers.HallSplitInversion
import Mathlib.Data.Fin.VecNotation

/-!
# Scaled secants for the split Hall contact

The first six components of a secant give the design displacement per
unit of contrast gap. The seventh is the penalty per unit of gap.
-/

namespace Mhd.HallContrast.Continuation
noncomputable section

abbrev Vec := Fin 7 → ℝ

def center : Vec :=
  ![0.0282668, 0.0025733, 0.0417561, 0.0175392, 0.1957544, -0.2211308, 0.3914248]

def InBox (v : Vec) : Prop := ∀ i, |v i - center i| ≤ 0.001

def design (A : SplitContact) (δ : ℝ) (v : Vec) : SplitDesign :=
  ⟨⟨A.p.X + δ * v 0, A.p.Y + δ * v 1, A.p.Z + δ * v 4, A.p.L + δ * v 5⟩,
   A.q.X + δ * v 2, A.q.Y + δ * v 3⟩

/-- The four slow partial derivatives, with the shared coordinates held fixed. -/
def fx (P : SplitDesign) (ε : ℝ) := -4 * (left P.slow 1 ε).b
def gx (P : SplitDesign) (ε : ℝ) :=
  4 * (right P.slow 1 ε).b + 2 * (right P.slow 1 ε).d
def fy (P : SplitDesign) (ε : ℝ) :=
  (left P.slow 1 ε).a * (4/3 - ε*10/3*P.slow.Y) -
    2 * (left P.slow 1 ε).d * (1 - ε*5/2*(P.slow.Z*4/3))
def gy (P : SplitDesign) (ε : ℝ) :=
  (right P.slow 1 ε).a * (-4/3 - ε*10/3*P.slow.Y) +
    5 * (right P.slow 1 ε).d * ε * (P.slow.Z*4/3-P.slow.L)

def residual (P : SplitDesign) (c ε : ℝ) : Vec :=
  ![(left P.slow 1 ε).det, (right P.slow 1 ε).det,
    (left P.fast (ratio c) ε).det, (right P.fast (ratio c) ε).a,
    (right P.fast (ratio c) ε).d, (right P.fast (ratio c) ε).b,
    fx P ε * gy P ε - fy P ε * gx P ε]

end
end Mhd.HallContrast.Continuation
