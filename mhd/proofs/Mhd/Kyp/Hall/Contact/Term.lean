import Mhd.Certificates.Arithmetic.Band
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Exact divided differences for polynomial expressions

The mixed-point product rule uses the first factor at the start and
the second factor at the end. It gives an exact difference identity at
arbitrary pairs. A common interval evaluation therefore controls every
pair in a box without smoothness or a mean-value argument.
-/

namespace Mhd.HallContrast.Continuation

open Mhd.Certificates

inductive Term where
  | var (i : Fin 8)
  | num (n : ℕ)
  | inv (n : ℕ) (hn : 0 < n)
  | add (a b : Term)
  | neg (a : Term)
  | mul (a b : Term)

namespace Term

instance (n : ℕ) : OfNat Term n := ⟨.num n⟩
instance : Add Term := ⟨.add⟩
instance : Neg Term := ⟨.neg⟩
instance : Sub Term := ⟨fun a b => .add a (.neg b)⟩
instance : Mul Term := ⟨.mul⟩

abbrev Input := Fin 8 → ℝ
abbrev Box := Fin 8 → Band

noncomputable def value (x : Input) : Term → ℝ
  | .var i => x i
  | .num n => n
  | .inv n _ => 1/n
  | .add a b => value x a + value x b
  | .neg a => -value x a
  | .mul a b => value x a * value x b

def range (x : Box) : Term → Band
  | .var i => x i
  | .num n => .pt n
  | .inv n _ => .pt 1 n
  | .add a b => (range x a).add (range x b)
  | .neg a => (range x a).neg
  | .mul a b => (range x a).mul (range x b)

noncomputable def slope (x y d : Input) : Term → ℝ
  | .var i => d i
  | .num _ => 0
  | .inv _ _ => 0
  | .add a b => slope x y d a + slope x y d b
  | .neg a => -slope x y d a
  | .mul a b => value x a * slope x y d b + slope x y d a * value y b

def bound (x y d : Box) : Term → Band
  | .var i => d i
  | .num _ => .pt 0
  | .inv _ _ => .pt 0
  | .add a b => (bound x y d a).add (bound x y d b)
  | .neg a => (bound x y d a).neg
  | .mul a b => ((range x a).mul (bound x y d b)).add ((bound x y d a).mul (range y b))

def Contains (a : Box) (x : Input) := ∀ i, (a i).Holds (x i)

variable {a b c : Box} {x y d : Input}

theorem range_sound (hx : Contains a x) (p : Term) :
    (range a p).Holds (value x p) := by
  induction p with
  | var i => exact hx i
  | num n => simpa only [range, value, Int.cast_natCast, Nat.cast_one, div_one]
      using Band.point (n : ℤ) 1 (by decide)
  | inv n hn => simpa only [range, value, Int.cast_one] using Band.point 1 n hn
  | add _ _ ha hb => exact ha.add hb
  | neg _ ha => exact ha.neg
  | mul _ _ ha hb => exact ha.mul hb

theorem bound_sound (hx : Contains a x) (hy : Contains b y) (hd : Contains c d)
    (p : Term) : (bound a b c p).Holds (slope x y d p) := by
  induction p with
  | var i => exact hd i
  | num _ | inv _ _ => exact Band.zero
  | add _ _ ha hb => exact ha.add hb
  | neg _ ha => exact ha.neg
  | mul f g ha hb => exact ((range_sound hx f).mul hb).add (ha.mul (range_sound hy g))

theorem difference {t : ℝ} (h : ∀ i, y i - x i = t * d i) (p : Term) :
    value y p - value x p = t * slope x y d p := by
  induction p with
  | var i => exact h i
  | num _ | inv _ _ => simp only [value, slope, sub_self, mul_zero]
  | add f g hf hg =>
    rw [value, value, slope]
    linear_combination hf + hg
  | neg f hf =>
    rw [value, value, slope]
    linear_combination -hf
  | mul f g hf hg =>
    rw [value, value, slope]
    linear_combination value y g * hf + value x f * hg

theorem combination (x y : Input) (d : Fin 7 → Input) (w : Fin 7 → ℝ) (p : Term) :
    slope x y (fun i => ∑ j, d j i * w j) p = ∑ j, slope x y (d j) p * w j := by
  induction p with
  | var i => rfl
  | num _ | inv _ _ => simp [slope]
  | add f g hf hg => simp only [slope, hf, hg, add_mul, Finset.sum_add_distrib]
  | neg f hf => simp only [slope, hf, neg_mul, Finset.sum_neg_distrib]
  | mul f g hf hg =>
    simp only [slope, hf, hg, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Term
end Mhd.HallContrast.Continuation
