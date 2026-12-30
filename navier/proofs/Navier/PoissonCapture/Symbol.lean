import Navier.PoissonCapture.Funs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Frequencies and the second-difference symbol. The trigonometric model
uses real angles. Floating point evaluation is a separate boundary. -/

namespace Navier.PoissonCapture

open Aeneas Aeneas.Std Result WP NavierPoissonCapture
open scoped Real

set_option autoImplicit false
noncomputable section

def frequency (n : ℕ) (walls : Bool) (k : ℕ) :=
  if walls then k else min k (n - k)

theorem wave {n k : Usize} (walls : Bool) (live : k.val < n.val) :
    mode.wave n walls k ⦃ out =>
      out.val = frequency n.val walls k.val ∧ (out.val = 0 ↔ k.val = 0) ∧
      out.val < n.val ∧ (walls = false → 2 * out.val ≤ n.val) ⦄ := by
  by_cases w : walls = true
  · simp [mode.wave, frequency, live, w]
  ·
    obtain ⟨q, run, value⟩ := spec_imp_exists (Usize.div_spec n (y := 2#usize) (by decide))
    change q.val = n.val / 2 at value
    simp only [mode.wave, if_neg w, run, bind_tc_ok, frequency]
    split
    next first =>
      rw [spec_ok]
      have low : k.val ≤ q.val := by scalar_tac
      omega
    next second =>
      obtain ⟨r, sub, hr, _⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := k) live.le)
      rw [sub, spec_ok]
      have high : q.val < k.val := by scalar_tac
      omega

def cp : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
def byte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
def mul : core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (x * y)⟩
def div : core.ops.arith.Div ℝ ℝ ℝ := ⟨fun x y => ok (x / y)⟩

def angle (n : ℕ) (walls : Bool) (k : ℕ) : ℝ :=
  (if walls then π / n / 2 else π / n) * k

def eigen (n : ℕ) (h : ℝ) (walls : Bool) (k : ℕ) : ℝ :=
  4 * (1 / h)^2 * Real.sin (angle n walls k)^2

theorem folded (n k : ℕ) (walls : Bool) (hk : k < n) :
    Real.sin (angle n walls (frequency n walls k)) = Real.sin (angle n walls k) := by
  by_cases lower : k ≤ n - k
  · simp [frequency, min_eq_left lower]
  cases walls
  case true => simp [frequency]
  case false =>
    have pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have eq : angle n false (frequency n false k) = π - angle n false k := by
      simp only [angle, frequency, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_ge lower),
        Nat.cast_sub hk.le]
      field_simp
    rw [eq, Real.sin_pi_sub]

theorem symbol {n k : Usize} (h : ℝ) (walls : Bool) (hk : k.val < n.val) :
    (do
      let f ← mode.wave n walls k
      mode.symbol cp byte mul div (BuiltinFn _ _) (π / n.val) (1/h) walls f.val
        (fun x => ok (Real.sin x))) ⦃ x => x = eigen n.val h walls k.val ⦄ := by
  obtain ⟨f, run, val, _⟩ := spec_imp_exists (wave walls hk)
  unfold eigen
  rw [← folded n.val k.val walls hk]
  cases walls <;>
    simp [mode.symbol, run, val, byte, div, mul, BuiltinFn, angle, pow_two]

theorem angle_range {n k : ℕ} (walls : Bool) (hk : k < n) (pos : 0 < k) :
    0 < angle n walls k ∧ angle n walls k < π := by
  have pn : 0 < n := by omega
  have small : (k : ℝ) < n := by exact_mod_cast hk
  have lt : π / n * (k:ℝ) < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < (n:ℝ))]
    exact mul_lt_mul_of_pos_left small Real.pi_pos
  cases walls <;> simp only [angle, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> first | positivity | exact lt | linarith [Real.pi_pos]

theorem eigen_range {n k : ℕ} {h : ℝ} (walls : Bool) (hk : k < n) (hh : 0 < h) :
    0 ≤ eigen n h walls k ∧ (eigen n h walls k = 0 ↔ k = 0) := by
  by_cases zero : k = 0
  · simp [zero, eigen, angle]
  have a := angle_range walls hk (Nat.pos_of_ne_zero zero)
  have sin := Real.sin_pos_of_pos_of_lt_pi a.1 a.2
  have pos : 0 < eigen n h walls k := by unfold eigen; positivity
  exact ⟨pos.le, iff_of_false pos.ne' zero⟩

end
/-- info: 'Navier.PoissonCapture.wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wave

/-- info: 'Navier.PoissonCapture.symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symbol

/-- info: 'Navier.PoissonCapture.eigen_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eigen_range

end Navier.PoissonCapture
