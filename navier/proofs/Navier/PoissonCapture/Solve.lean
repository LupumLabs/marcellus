import Navier.PoissonCapture.Symbol

/-! A pair contains two real lines. Only the first real entry is constant.
Synthesis multiplies by the transform size, hence the negative reciprocal. -/

namespace Navier.PoissonCapture

open Aeneas Aeneas.Std Result WP NavierPoissonCapture

set_option autoImplicit false
noncomputable section

def add : core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (x + y)⟩
def neg : core.ops.arith.Neg ℝ ℝ := ⟨fun x => ok (-x)⟩

def answer (cells rhs eigen : ℝ) : ℝ := -(rhs / cells) / eigen

theorem scale (cells : ℝ) : mode.scale byte neg div cells = ok (-1 / cells) := by
  simp [mode.scale, byte, neg, div]

theorem solve (rhs cells eigen : ℝ) (tiny : ℝ → Bool) :
    mode.solve cp mul div (BuiltinFn _ _) rhs (-1 / cells) eigen (fun x => ok (tiny x)) =
      ok (answer cells rhs eigen) := by
  simp only [mode.solve, BuiltinFn, mul, div, bind_tc_ok, answer]
  split <;> congr 1 <;> simp only [div_eq_mul_inv] <;> ring

def coefficient (origin : Bool) (cells rhs eigen : ℝ) :=
  if origin then 0 else answer cells rhs eigen

theorem pair (origin : Bool) (cells u v along shift : ℝ) (other : Option ℝ) (tiny : ℝ → Bool) :
    (do
      let s ← mode.scale byte neg div cells
      mode.pair cp byte add mul div (BuiltinFn _ _) origin (u, v) along (shift, other) s
        (fun x => ok (tiny x))) = ok
      (coefficient origin cells u (along + shift),
       answer cells v (along + other.getD shift)) := by
  rw [scale]
  cases origin <;> cases other <;>
    simp only [mode.pair, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, add,
      solve, byte, coefficient, Option.getD] <;> simp

theorem equation {cells : ℝ} (hc : 0 < cells) (rhs : ℝ) {e : ℝ} (he : e ≠ 0) :
    -(cells * e) * answer cells rhs e = rhs := by
  unfold answer
  field_simp

/-- No denominator at a live paired entry can vanish. An odd last line
uses the real shift for its zero padding. -/
theorem pair_equations (origin : Bool) {cells : ℝ} (hc : 0 < cells)
    (u v along shift : ℝ) (other : Option ℝ) (tiny : ℝ → Bool)
    (alone : along + shift = 0 ↔ origin = true)
    (partner : ∀ y, other = some y → along + y ≠ 0)
    (paired : origin = true → other ≠ none) :
    (do
      let s ← mode.scale byte neg div cells
      mode.pair cp byte add mul div (BuiltinFn _ _) origin (u, v) along (shift, other) s
        (fun x => ok (tiny x))) ⦃ p =>
        (origin = true → p.1 = 0) ∧
        -(cells * (along + shift)) * p.1 = (if origin then 0 else u) ∧
        -(cells * (along + other.getD shift)) * p.2 = v ⦄ := by
  have live : along + other.getD shift ≠ 0 := by
    cases other
    case none => exact fun h => paired (alone.mp h) rfl
    case some y => exact partner y rfl
  rw [pair, spec_ok]
  refine ⟨fun h => if_pos h, ?_, equation hc _ live⟩
  by_cases zero : origin = true
  · simp [coefficient, zero]
  · simp only [coefficient, if_neg zero]
    exact equation hc _ (alone.not.mpr zero)

end
/-- info: 'Navier.PoissonCapture.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair

/-- info: 'Navier.PoissonCapture.pair_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_equations

end Navier.PoissonCapture
