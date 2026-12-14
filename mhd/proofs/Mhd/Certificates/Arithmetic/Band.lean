import Mhd.Certificates.Arithmetic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer representation of signed rational enclosures

Each interval has two signed numerators and a common denominator.
Operations propagate denominators exactly. A positive denominator is
part of the interpretation, so that no quotient by zero is certified.
-/

namespace Mhd.Certificates

structure Band where
  lo : ℤ
  hi : ℤ
  den : ℕ

namespace Band

def pt (a : ℤ) (d : ℕ := 1) : Band := ⟨a, a, d⟩

def add (a b : Band) : Band :=
  ⟨a.lo*b.den + b.lo*a.den, a.hi*b.den + b.hi*a.den, a.den*b.den⟩

def neg (a : Band) : Band := ⟨-a.hi, -a.lo, a.den⟩

def mul (a b : Band) : Band :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s), a.den*b.den⟩

def small (a : Band) (n : ℕ) : Bool :=
  decide (0 < n ∧ 0 < a.den ∧ a.lo ≤ a.hi) &&
  decide (-(a.den : ℤ) ≤ a.lo*n) && decide (a.hi*n ≤ a.den)

structure Holds (a : Band) (x : ℝ) : Prop where
  pos : 0 < (a.den : ℝ)
  bounds : Bounds x ((a.lo : ℝ) / a.den) ((a.hi : ℝ) / a.den)

variable {a b : Band} {x y : ℝ}

theorem point (a : ℤ) (d : ℕ) (hd : 0 < d) :
    (pt a d).Holds ((a : ℝ)/d) :=
  ⟨by exact_mod_cast hd, Bounds.lit _⟩

theorem zero : (pt 0).Holds 0 := by
  simpa using point 0 1 (by decide)

theorem one : (pt 1).Holds 1 := by
  simpa using point 1 1 (by decide)

theorem Holds.neg (hx : a.Holds x) : a.neg.Holds (-x) := by
  refine ⟨hx.pos, ?_⟩
  simpa only [Band.neg, Int.cast_neg, neg_div] using hx.bounds.neg

theorem Holds.add (hx : a.Holds x) (hy : b.Holds y) : (a.add b).Holds (x+y) := by
  have ha := hx.pos
  have hb := hy.pos
  refine ⟨by simpa only [Band.add, Nat.cast_mul] using mul_pos ha hb, ?_⟩
  simp only [Band.add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  apply (hx.bounds.add hy.bounds).widen <;> apply le_of_eq <;> field_simp

theorem Holds.mul (hx : a.Holds x) (hy : b.Holds y) : (a.mul b).Holds (x*y) := by
  have hd := mul_pos hx.pos hy.pos
  refine ⟨by simpa only [Band.mul, Nat.cast_mul] using hd, ?_⟩
  simp only [Band.mul, Nat.cast_mul, Int.cast_min, Int.cast_max, Int.cast_mul]
  apply hx.bounds.mul hy.bounds
  all_goals rw [div_mul_div_comm]
  all_goals apply div_le_div_of_nonneg_right _ hd.le
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem Holds.abs (hx : a.Holds x) {n : ℕ} (hn : 0 < n) (hs : a.small n = true) :
    |x| ≤ 1 / (n : ℝ) := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs
  have he : 0 < (n : ℝ) := by exact_mod_cast hn
  apply hx.bounds.abs_le
  · rw [← neg_div, div_le_div_iff₀ he hx.pos, neg_one_mul]
    exact_mod_cast hs.1.2
  · rw [div_le_div_iff₀ hx.pos he, one_mul]
    exact_mod_cast hs.2

end Band
end Mhd.Certificates
