import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Nearest-neighbor shifts of the amplitude-six cyclic Fourier field. -/

namespace Navier.CyclicTail

abbrev Wave := Fin 3 → ℤ
abbrev Vec := EuclideanSpace ℝ (Fin 3)

def sign (s : Bool) : ℤ := if s then 1 else -1

def neighbor (k : Wave) (j : Fin 3) (s : Bool) : Wave :=
  fun i => if i = j then k i - sign s else k i

def weight (k : Wave) : ℤ := ∑ i, k i ^ 2

def tail (k : Wave) : Prop := ∃ j, 2 < (k j).natAbs

instance (k : Wave) : Decidable (tail k) := by unfold tail; infer_instance

@[simp] theorem neighbor_reverse (k : Wave) (j : Fin 3) (s : Bool) :
    neighbor (neighbor k j s) j (!s) = k := by
  funext i
  by_cases h : i = j <;> cases s <;> simp [neighbor, sign, h]

end Navier.CyclicTail
