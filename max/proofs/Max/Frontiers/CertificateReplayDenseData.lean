import Max.Generated.CertificateReplaySource
import Mathlib.Algebra.BigOperators.Fin

/-! Cleared integer equations checked by the dense replay. -/

namespace Max.CertificateReplayDense

open Aeneas Aeneas.Std
open MaxCertificateReplaySource.certificate_replay

set_option autoImplicit false

def word (xs : Slice I32) (i : Nat) : Int :=
  (xs.val[i]?.getD 0#i32).val

def entry (n : Nat) (xs : Slice I32) (i j : Nat) : Int :=
  word xs (i * n + j)

def weight (xs : Slice U32) (i : Nat) : Int :=
  (xs.val[i]?.getD 0#u32).val

def square (n : Nat) (xs : Slice I32) : Prop := xs.length = n * n

def gramShape (n : Nat) (g : Gram) : Prop := square n g.factor ∧ g.weights.length = n

def normShape (n : Nat) (v : Norm) : Prop :=
  square n v.map ∧ square n v.mass_image ∧ gramShape n v.slack

def inverseShape (n : Nat) (operator mass : Slice I32) (w : InverseDefect) : Prop :=
  square n operator ∧ square n mass ∧ square n w.preconditioner ∧
    gramShape n w.mass_slack ∧ normShape n w.defect ∧ normShape n w.inverse

def product (n : Nat) (a b : Slice I32) (i j : Nat) : Int :=
  ∑ k ∈ Finset.range n, entry n a i k * entry n b k j

def gram (n : Nat) (g : Gram) (i j : Nat) : Int :=
  ∑ k ∈ Finset.range n, entry n g.factor k i * entry n g.factor k j * weight g.weights k

def pairing (n : Nat) (a b : Slice I32) (i j : Nat) : Int :=
  ∑ k ∈ Finset.range n, entry n a k i * entry n b k j

def entries (n : Nat) (p : Nat → Nat → Prop) : Prop := ∀ i < n, ∀ j < n, p i j

def productEntry (n : Nat) (s : Int) (a b c : Slice I32) (defect : Bool) (i j : Nat) : Prop :=
  if defect then product n a b i j + entry n c i j * s = (if i = j then s * s else 0)
  else product n a b i j = entry n c i j * s

def massEntry (n : Nat) (s : Int) (m : Slice I32) (floor : Nat) (g : Gram)
    (i j : Nat) : Prop :=
  gram n g i j = (entry n m i j - (if i = j then (floor : Int) else 0)) * s * s

def normEntry (n : Nat) (s : Int) (m : Slice I32) (v : Norm) (i j : Nat) : Prop :=
  gram n v.slack i j = (v.limit.val : Int) * v.limit.val * entry n m i j -
    s * pairing n v.map v.mass_image i j

structure WitnessEquations (n : Nat) (s : Int) (operator metric : Slice I32)
    (w : InverseDefect) : Prop where
  massFloor : 0 < w.mass_floor.val
  defectLimit : (w.defect.limit.val : Int) < s
  inverseLimit : 0 < w.inverse.limit.val
  marginPositive : 0 < w.margin.val
  threshold : (w.margin.val : Int) * w.inverse.limit.val ≤ (s - w.defect.limit.val) * s
  mass : entries n (massEntry n s metric w.mass_floor.val w.mass_slack)
  defect : entries n (productEntry n s w.preconditioner operator w.defect.map true)
  inverse : entries n (productEntry n s w.preconditioner metric w.inverse.map false)
  defectImage : entries n (productEntry n s metric w.defect.map w.defect.mass_image false)
  inverseImage : entries n (productEntry n s metric w.inverse.map w.inverse.mass_image false)
  defectNorm : entries n (normEntry n s metric w.defect)
  inverseNorm : entries n (normEntry n s metric w.inverse)

end Max.CertificateReplayDense
