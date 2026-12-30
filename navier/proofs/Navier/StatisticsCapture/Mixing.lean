import Navier.StatisticsCapture.Volume
import Navier.CellCapture.Selection

/-! Exact cell centring preserves the bulk velocity. Rearranging a dye
field preserves its variance. Replacing a pair by their mean need not. -/

namespace Navier.StatisticsCapture

open Aeneas Aeneas.Std Result Finset NavierCellCapture
open Navier.CellCapture (edge faces_spec)
open RealModel (m2 mean centered)

set_option autoImplicit false
noncomputable section

/-- For a row along the component axis, the sum of the real midpoints
equals the sum of the stored faces. Both normal walls must be closed. -/
theorem face_mean {R : Type} (reader : core.ops.function.Fn R Usize ℝ)
    (r : R) (n : Usize) (periodic : Bool) (u : ℕ → ℝ)
    (positive : 0 < n.val) (wall : periodic = false → u 0 = 0)
    (read : ∀ j : Usize, j.val < n.val → reader.call r j = ok (u j.val)) :
    let v := edge n.val periodic 0 u
    (∀ i : Usize, i.val < n.val → pair.faces reader i n periodic 0 r =
      ok (Std.Array.make 2#usize [u i.val, v (i.val+1)])) ∧
    (∑ i ∈ range n.val, (u i + v (i+1)) / 2) = ∑ i ∈ range n.val, u i := by
  intro v
  refine ⟨fun i hi => faces_spec reader r i n periodic 0 u hi read, ?_⟩
  have ends : v n.val = v 0 := by
    cases periodic
    · simp [v, edge, positive, wall rfl]
    · simp [v, edge, positive]
  have boundary : (∑ i ∈ range n.val, (v (i+1) / 2 - v i / 2)) = 0 := by
    rw [sum_range_sub (fun i => v i / 2), ends, sub_self]
  conv_rhs => rw [← add_zero (∑ i ∈ range n.val, u i), ← boundary, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have value : v i = u i := if_pos (mem_range.mp hi)
  rw [value]
  ring

def variance (xs : List ℝ) := m2 xs / xs.length

theorem rearrangement {xs ys : List ℝ} (same : xs.Perm ys) :
    mean xs = mean ys ∧ variance xs = variance ys := by
  have avg : mean xs = mean ys := by rw [mean, mean, same.sum_eq, same.length_eq]
  refine ⟨avg, ?_⟩
  rw [variance, variance, m2, m2, avg, centered, centered, same.length_eq,
    (same.map fun x => (x - mean ys)^2).sum_eq]

/-- An ideal pair average removes exactly the unresolved contrast.
This is a comparison of samples, with no time-stepping assumption. -/
theorem pair_mixing (x y : ℝ) (rest : List ℝ) :
    let c := (x + y) / 2
    let n := ((x :: y :: rest).length : ℝ)
    mean (x :: y :: rest) = mean (c :: c :: rest) ∧
    variance (x :: y :: rest) =
      variance (c :: c :: rest) + (x-y)^2 / (2*n) := by
  intro c n
  have avg : mean (x :: y :: rest) = mean (c :: c :: rest) := by
    simp only [mean, List.sum_cons, List.length_cons]
    congr 1
    dsimp only [c]
    ring
  refine ⟨avg, ?_⟩
  rw [variance, variance, m2, m2, avg, centered, centered]
  simp only [List.map_cons, List.sum_cons]
  change _ / n = _ / n + _
  rw [div_mul_eq_div_div, ← add_div]
  congr 1
  dsimp only [c]
  ring

end

/-- info: 'Navier.StatisticsCapture.face_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_mean

/-- info: 'Navier.StatisticsCapture.rearrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rearrangement

/-- info: 'Navier.StatisticsCapture.pair_mixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_mixing

end Navier.StatisticsCapture
