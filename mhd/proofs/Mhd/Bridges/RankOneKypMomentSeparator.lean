import Mhd.Bridges.RankOneKypMomentSeparatorData
import Mhd.Bridges.RankOneKypMomentAffine
import Mhd.Bridges.RankOneKypMomentSparse

/-! A single normalized affine separator for three closed outer regions. -/

namespace Mhd.RankOneKypMomentCover.Separator

open Aeneas Aeneas.Std
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel

/-- The trace of a rank-one Gram factor is the squared length of its column. -/
def trace : Contraction → ℕ
  | .minusG₁ | .g₂ => 1
  | .self _ v | .mixed v => ∑ i : Fin 3, ∑ j : Fin 3, (v (i,j)).natAbs ^ 2
  | .y _ v => ∑ i, (v i).natAbs ^ 2

def budget (rs : List Row) : ℕ := (rs.map fun r => r.weight * trace r.direction).sum

def scale (n : ℕ) (rs : List Row) : List Row := rs.map fun r => { r with weight := n * r.weight }

def leftMass : ℕ := 999990417094
def rightMass : ℕ := 999989906966

theorem budgets : budget left = leftMass ∧ budget right = rightMass ∧
    budget constant = 10000028884 := by decide +kernel

/-- Clear both trace denominators and the margin 1/20000 before interpolation. -/
def leftRows := scale (20000 * rightMass) left
def rightRows := scale (20000 * leftMass) right
def margin := leftMass * rightMass
def first := Sparse.shifted leftRows margin
def last := Sparse.shifted rightRows margin

private def fast (k : Fin 8) : Cell :=
  ⟨⟨193152#u32, 211200#u32⟩, ![⟨38400#u32,44800#u32⟩, ⟨44800#u32,51200#u32⟩,
    ⟨51200#u32,57600#u32⟩, ⟨57600#u32,64000#u32⟩, ⟨64000#u32,70400#u32⟩,
    ⟨70400#u32,76800#u32⟩, ⟨76800#u32,83200#u32⟩, ⟨83200#u32,89600#u32⟩] k⟩

def boxes : Fin 11 → Cell :=
  ![fast 0, fast 1, fast 2, fast 3, fast 4, fast 5, fast 6, fast 7,
    ⟨⟨192000#u32,193152#u32⟩,⟨38400#u32,48000#u32⟩⟩,
    ⟨⟨192000#u32,193152#u32⟩,⟨48000#u32,57600#u32⟩⟩,
    ⟨⟨192000#u32,193152#u32⟩,⟨72768#u32,89600#u32⟩⟩]

end Mhd.RankOneKypMomentCover.Separator
