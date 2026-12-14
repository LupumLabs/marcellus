import Navier.HomPolyCapture.Meaning.StrictProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! # Rational upper bounds through the captured unsigned product checker -/

namespace Navier.HomPolyCapture.Meaning

open Aeneas Aeneas.Std NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)

set_option autoImplicit false

private def word (n : ℕ) : Array U64 4#usize :=
  Array.make 4#usize [⟨BitVec.ofNat 64 n⟩, ⟨BitVec.ofNat 64 (n / 2^64)⟩,
    ⟨BitVec.ofNat 64 (n / 2^128)⟩, ⟨BitVec.ofNat 64 (n / 2^192)⟩]

structure StrictRatio where
  num : ℕ
  den : ℕ
  units : ℕ
  scale : ℕ

namespace StrictRatio

variable (p : StrictRatio)

def Accepted : Prop :=
  hom_poly.kernel.check_u512_product_lt_shifted (word p.num) (word p.scale) 0#u32
    (word p.units) (word p.den) 0#u32 true = Result.ok hom_poly.kernel.HomStatus.Ok

/-- Equality after decoding excludes truncation of any operand. -/
def Fits : Prop :=
  mag4Val (word p.num) = p.num ∧ mag4Val (word p.den) = p.den ∧
  mag4Val (word p.units) = p.units ∧ mag4Val (word p.scale) = p.scale

theorem accepted_iff (fit : p.Fits) :
    p.Accepted ↔ p.num * p.scale < p.units * p.den := by
  obtain ⟨n, d, u, s⟩ := fit
  rw [Accepted, strict_product_iff, n, s, u, d]

theorem bound {e : ℝ} (fit : p.Fits) (ok : p.Accepted)
    (scale : 0 < p.scale) (eq : e = (p.num : ℝ) / p.den) :
    e < (p.units : ℝ) / p.scale := by
  have lt := (p.accepted_iff fit).mp ok
  have den : 0 < p.den := Nat.pos_of_ne_zero fun hz => by simp [hz] at lt
  rw [eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast lt

end StrictRatio

end Navier.HomPolyCapture.Meaning

/-- info: 'Navier.HomPolyCapture.Meaning.StrictRatio.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.StrictRatio.bound
