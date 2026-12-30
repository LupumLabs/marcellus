import Navier.CellCapture.Selection
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Before final binary64 rounding, the kinetic energy lost along
a row of unit cells is one eighth of the sum of the squared face jumps. The boundary
term vanishes for a periodic row or an impermeable pair of walls. -/

namespace Navier.CellCapture

open Aeneas Aeneas.Std Result NavierCellCapture Finset

set_option autoImplicit false
noncomputable section

def energy (n : ℕ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ range n, v i ^ 2 / 2

def centre (a b : ℕ → ℝ) (i : ℕ) : ℝ := (a i + b i) / 2

def loss (n : ℕ) (a b : ℕ → ℝ) : ℝ := ∑ i ∈ range n, (b i - a i) ^ 2 / 8

theorem loss_nonneg (n : ℕ) (a b : ℕ → ℝ) : 0 ≤ loss n a b := by
  exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem loss_zero (n : ℕ) (a b : ℕ → ℝ) :
    loss n a b = 0 ↔ ∀ i < n, a i = b i := by
  rw [loss, sum_eq_zero_iff_of_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))]
  constructor
  · intro h i hi
    have hz := h i (mem_range.mpr hi)
    have diff : (b i - a i) ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp diff)).symm
  · intro h i hi
    rw [h i (mem_range.mp hi), sub_self]
    norm_num

private theorem balance {n : ℕ} {a b u v : ℕ → ℝ}
    (pairs : ∀ i < n, a i = u i ∧ a i = v i ∧ b i = v (i+1))
    (ends : v n = v 0) :
    energy n (centre a b) + loss n a b = energy n u := by
  have boundary : (∑ i ∈ range n, (v (i+1)^2 / 4 - v i^2 / 4)) = 0 := by
    rw [sum_range_sub (fun i => v i^2 / 4), ends, sub_self]
  unfold energy loss
  rw [← sum_add_distrib]
  conv_rhs => rw [← add_zero (∑ i ∈ range n, u i ^ 2 / 2), ← boundary, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨lo, first, last⟩ := pairs i (mem_range.mp hi)
  rw [centre, ← lo, ← first, last]
  ring

/-- Any successful observations of the captured selector, with a reader
defined only on the stored faces. A walled row stores zero at its start. -/
theorem captured_energy {R : Type} (reader : core.ops.function.Fn R Usize ℝ)
    (r : R) (n : Usize) (periodic : Bool) (u a b : ℕ → ℝ)
    (positive : 0 < n.val) (wall : periodic = false → u 0 = 0)
    (read : ∀ j : Usize, j.val < n.val → reader.call r j = ok (u j.val))
    (observed : ∀ i : Usize, i.val < n.val →
      pair.faces reader i n periodic 0 r =
        ok (Std.Array.make 2#usize [a i.val, b i.val])) :
    energy n.val (centre a b) + loss n.val a b = energy n.val u ∧
    energy n.val (centre a b) ≤ energy n.val u ∧
    (energy n.val (centre a b) = energy n.val u ↔ ∀ i < n.val, a i = b i) := by
  let v := edge n.val periodic 0 u
  have ends : v n.val = v 0 := by
    cases periodic
    · simp [v, edge, positive, wall rfl]
    · simp [v, edge, positive]
  have pairs (i : ℕ) (hi : i < n.val) : a i = u i ∧ a i = v i ∧ b i = v (i+1) := by
    let j : Usize := UScalar.ofNatCore i (hi.trans n.hBounds)
    have h := (observed j hi).symm.trans (faces_spec reader r j n periodic 0 u hi read)
    have values := congrArg (fun xs => xs.val) (Result.ok.inj h)
    simp only [Std.Array.make, j, UScalar.ofNatCore_val_eq, List.cons.injEq, and_true] at values
    exact ⟨values.1, by simpa [v, edge, hi] using values.1, values.2⟩
  have total := balance pairs ends
  refine ⟨total, by linarith [loss_nonneg n.val a b], ?_⟩
  rw [← loss_zero]
  constructor <;> intro h <;> linarith

end

/-- info: 'Navier.CellCapture.captured_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_energy

end Navier.CellCapture
