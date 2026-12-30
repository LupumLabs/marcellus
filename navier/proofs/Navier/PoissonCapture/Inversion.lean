import Navier.PoissonCapture.Stencil

/-! The real analysis uses unweighted Hartley and cosine sums. A nonzero
cosine needs both reflected frequencies during synthesis. -/

namespace Navier.PoissonCapture

open Finset Real
open scoped Real
set_option autoImplicit false
noncomputable section

def multiplicity (walls : Bool) (k : ℕ) : ℝ :=
  if walls ∧ k ≠ 0 then 2 else 1

private def step (n m : ℕ) := π / n * m

private theorem turn {n : ℕ} (hn : 0 < n) (m : ℕ) :
    step n m * n = m * π := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold step
  field_simp

/-- Sum a half-integral number of periods. The endpoint term distinguishes
even from odd half-turns. -/
private theorem cosine_sum {n m : ℕ} (hm : m < 2 * n) :
    ∑ k : Fin n, cos (step n m * k.val) =
      (if m = 0 then (n : ℝ) else 0) + (1 - cos (m * π)) / 2 := by
  by_cases z : m = 0
  · simp [z, step]
  have hn : 0 < n := by omega
  let a := step n m
  have middle : 0 < a / 2 ∧ a / 2 < π := by
    have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    have h : (m : ℝ) < 2 * n := by exact_mod_cast hm
    dsimp [a, step]
    constructor
    · positivity
    · field_simp
      linarith
  have hs := sin_pos_of_pos_of_lt_pi middle.1 middle.2
  let f (k : ℕ) := sin (a * k - a / 2)
  have diff (k : ℕ) : 2 * sin (a / 2) * cos (a * k) = f (k + 1) - f k := by
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [show a * (k + 1) - a / 2 = a * k + a / 2 by ring, sin_add, sin_sub]
    ring
  rw [if_neg z, zero_add]
  apply mul_left_cancel₀ (show 2 * sin (a / 2) ≠ 0 by positivity)
  rw [mul_sum, ← Finset.sum_range (fun k => 2 * sin (a / 2) * cos (a * k))]
  simp_rw [diff]
  rw [sum_range_sub]
  simp only [f, a, turn hn, Nat.cast_zero, mul_zero, zero_sub, sin_sub, sin_zero, cos_zero,
    sin_nat_mul_pi, zero_mul]
  ring

private theorem sine_sum {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ k : Fin n, sin (step n (2 * m) * k.val) = 0 := by
  let a := step n (2 * m)
  have eq : a * n = m * (2 * π) := by
    rw [show a = step n (2 * m) by rfl, turn hn, Nat.cast_mul, Nat.cast_ofNat]
    ring
  let f (k : ℕ) := sin (a * k)
  have both : ∑ k ∈ range (n + 1), f k = 0 := by
    have flip : ∑ k ∈ range (n + 1), f (n + 1 - 1 - k) =
        ∑ k ∈ range (n + 1), -f k := by
      refine sum_congr rfl fun k hk => ?_
      have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      simp only [f, Nat.add_sub_cancel, Nat.cast_sub le, mul_sub, eq, sin_nat_mul_two_pi_sub]
    rw [sum_range_reflect, sum_neg_distrib] at flip
    linarith
  rw [sum_range_succ, show f n = 0 by simp only [f, a, turn hn, sin_nat_mul_pi], add_zero,
    Finset.sum_range] at both
  exact both

/-- A mode contributes once for Hartley, twice for a nonconstant cosine.
The two cosine endpoint corrections have opposite parity. -/
private theorem ordered {n : ℕ} (walls : Bool) (i j : Fin n) (h : j ≤ i) :
    ∑ k : Fin n, multiplicity walls k.val * basis n walls k.val i.val *
      basis n walls k.val j.val = if i = j then (n : ℝ) else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have sub : ((i.val - j.val : ℕ) : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub h
  have diag : i.val - j.val = 0 ↔ i = j := by omega
  cases walls
  case false =>
    have terms (k : Fin n) :
        multiplicity false k.val * basis n false k.val i.val * basis n false k.val j.val =
          cos (step n (2 * (i.val - j.val)) * k.val) +
          sin (step n (2 * (i.val + j.val)) * k.val) := by
      let a := 2 * (i.val : ℝ) * (π / n * k.val)
      let b := 2 * (j.val : ℝ) * (π / n * k.val)
      have diff : step n (2 * (i.val - j.val)) * k.val = a - b := by
        simp only [step, Nat.cast_mul, Nat.cast_ofNat, sub, a, b]
        ring
      have add : step n (2 * (i.val + j.val)) * k.val = a + b := by
        simp only [step, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, a, b]
        ring
      rw [diff, add, cos_sub, sin_add]
      simp [multiplicity, basis, angle, a, b]
      ring
    simp_rw [terms]
    rw [sum_add_distrib, cosine_sum (by omega), sine_sum hn]
    have twice : ((2 * (i.val - j.val) : ℕ) : ℝ) * π =
        ((i.val - j.val : ℕ) : ℝ) * (2 * π) := by push_cast; ring
    rw [twice, cos_nat_mul_two_pi]
    simp [diag]
  case true =>
    have terms (k : Fin n) :
        multiplicity true k.val * basis n true k.val i.val * basis n true k.val j.val =
          cos (step n (i.val - j.val) * k.val) +
          cos (step n (i.val + j.val + 1) * k.val) - (if k = ⟨0, hn⟩ then 1 else 0) := by
      by_cases z : k.val = 0
      · have : k = ⟨0, hn⟩ := Fin.ext z
        simp [this, constant, multiplicity]
      have ne : k ≠ ⟨0, hn⟩ := fun e => z (congrArg Fin.val e)
      let a := (2 * (i.val : ℝ) + 1) * (π / n / 2 * k.val)
      let b := (2 * (j.val : ℝ) + 1) * (π / n / 2 * k.val)
      have diff : step n (i.val - j.val) * k.val = a - b := by
        simp only [step, sub, a, b]
        ring
      have add : step n (i.val + j.val + 1) * k.val = a + b := by
        simp only [step, Nat.cast_add, Nat.cast_one, a, b]
        ring
      rw [diff, add, cos_sub, cos_add, if_neg ne]
      simp [multiplicity, basis, angle, z, a, b]
      ring
    simp_rw [terms]
    rw [sum_sub_distrib, sum_add_distrib, cosine_sum (by omega), cosine_sum (by omega)]
    have parity : cos (((i.val + j.val + 1 : ℕ) : ℝ) * π) =
        -cos (((i.val - j.val : ℕ) : ℝ) * π) := by
      rw [sub, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, cos_add_pi,
        add_mul, sub_mul, cos_add, cos_sub, sin_nat_mul_pi]
      ring
    rw [parity, if_neg (by omega : i.val + j.val + 1 ≠ 0)]
    simp only [diag, sum_ite_eq', mem_univ, if_true]
    ring

theorem reconstruct_axis {n : ℕ} (walls : Bool) (i j : Fin n) :
    ∑ k : Fin n, multiplicity walls k.val * basis n walls k.val i.val *
      basis n walls k.val j.val = if i = j then (n : ℝ) else 0 := by
  rcases le_total j i with h | h
  · exact ordered walls i j h
  · simp only [@eq_comm _ i j]
    rw [← ordered walls j i h]
    exact sum_congr rfl fun _ _ => by ring

end
/-- info: 'Navier.PoissonCapture.reconstruct_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reconstruct_axis

end Navier.PoissonCapture
