import Mhd.Bridges.HallLayer.Finish
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Integer evidence for one complete periodic line. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std
open Mhd.Generated.HallLayer

def energy (s : Sample) : ℕ := s.residual_y.val ^ 2 + s.residual_z.val ^ 2

variable {n : ℕ}

/-- A partial scan cannot exceed any common upper bounds on all rows. -/
def WithinPeaks (s : Fin n → Sample) (a : Peaks) : Prop :=
  ∀ Y Z K : ℕ, (∀ i, (s i).jump_y.val ≤ Y ∧ (s i).jump_z.val ≤ Z ∧ (s i).material.val ≤ K) →
    a.y.val ≤ Y ∧ a.z.val ≤ Z ∧ a.k.val ≤ K

structure Measured (s : Fin n → Sample) (a : Peaks) : Prop where
  sum : a.sum.val = ∑ i, energy (s i)
  y : ∀ i, (s i).jump_y.val ≤ a.y.val
  z : ∀ i, (s i).jump_z.val ≤ a.z.val
  k : 2 < n → ∀ i, (s i).material.val ≤ a.k.val
  short : n ≤ 2 → a.k.val = 0
  tight : WithinPeaks s a

def Rows (p : Parameters) (x : Fin n → Layer) (s : Fin n → Sample) : Prop :=
  ∀ i, let prev := (finRotate n).symm
       let next := finRotate n
       Matches p (x (prev (prev i))) (x (prev i)) (x i) (x (next i)) (x (next (next i))) (s i)

def values (line : Slice Layer) (i : Fin line.length) : Layer := line.val.get i

def Evidence (p : Parameters) (x : Fin n → Layer) (b : Bounds) : Prop :=
  0 < n ∧ 0 < p.denominator.val ∧ 0 < p.aspect.val ∧
  ∃ (s : Fin n → Sample) (a : Peaks), Rows p x s ∧ Measured s a ∧ Finished p a b.radius b n

end Mhd.LayerCertificate
