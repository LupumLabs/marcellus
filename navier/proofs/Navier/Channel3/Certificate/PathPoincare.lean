import Navier.Channel3.Certificate.PressureCoordinates
import Navier.Semantics.CyclicPoincare
import Navier.Semantics.ProductPoincare
import Mathlib.Data.Fin.Rev

/-! Reflection of a closed row path into a cycle of twice its length. -/

open Finset

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PathPoincare

noncomputable section

def next {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

def previous {n : Nat} (i : Fin n) : Fin n :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else i

def reflectIndex (n : Nat) (i : Fin (n + n)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else ⟨n + n - 1 - i.val, by have := i.isLt; omega⟩

def reflected {n : Nat} (q : Fin n → ℝ) : Fin (n + n) → ℝ := fun i => q (reflectIndex n i)

theorem next_val {n : Nat} (i : Fin n) : (next i).val = if i.val + 1 < n then i.val + 1 else i.val := by
  unfold next
  split_ifs <;> rfl

theorem previous_val {n : Nat} (i : Fin n) : (previous i).val = if 0 < i.val then i.val - 1 else i.val := by
  unfold previous
  split_ifs <;> rfl

theorem reflectIndex_val (n : Nat) (i : Fin (n + n)) :
    (reflectIndex n i).val = if i.val < n then i.val else n + n - 1 - i.val := by
  unfold reflectIndex
  split_ifs <;> rfl

theorem reflect_left {n : Nat} (i : Fin n) : reflectIndex n (Fin.castAdd n i) = i := by
  apply Fin.ext
  simp only [reflectIndex, Fin.val_castAdd, i.isLt, ↓reduceDIte]

theorem reflect_right {n : Nat} (i : Fin n) : reflectIndex n (Fin.natAdd n i) = Fin.rev i := by
  apply Fin.ext
  have no : ¬n + i.val < n := by omega
  simp only [reflectIndex, Fin.val_natAdd, no, ↓reduceDIte, Fin.val_rev]
  omega

theorem sum_halves {n : Nat} (f : Fin (n + n) → ℝ) :
    (∑ i, f i) = (∑ i : Fin n, f (Fin.castAdd n i)) + ∑ i : Fin n, f (Fin.natAdd n i) := by
  simpa only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using
    (Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) f).symm

theorem reflected_sum {n : Nat} (q : Fin n → ℝ) : (∑ i, reflected q i) = 2 * ∑ i, q i := by
  rw [sum_halves]
  simp only [reflected, reflect_left, reflect_right]
  have reverse := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) q
  change (∑ i, q (Fin.rev i)) = ∑ i, q i at reverse
  change (∑ i, q i) + (∑ i, q (Fin.rev i)) = _
  rw [reverse]
  ring

theorem reflected_squares {n : Nat} (q : Fin n → ℝ) : (∑ i, reflected q i ^ 2) = 2 * ∑ i, q i ^ 2 := by
  exact reflected_sum (fun i => q i ^ 2)

theorem reflected_mean {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (∑ i, reflected q i) / (n + n : Nat) = (∑ i, q i) / (n : ℝ) := by
  rw [reflected_sum, Nat.cast_add]
  have nonzero : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positive)
  field_simp
  ring

theorem reflected_variance {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (∑ i, (reflected q i - (∑ j, reflected q j) / (n + n : Nat)) ^ 2) =
      2 * ∑ i, (q i - (∑ j, q j) / (n : ℝ)) ^ 2 := by
  rw [reflected_mean positive]
  exact reflected_sum (fun i => (q i - (∑ j, q j) / (n : ℝ)) ^ 2)

theorem next_castSucc {n : Nat} (i : Fin n) : next (Fin.castSucc i) = i.succ := by
  apply Fin.ext
  have bound : i.val + 1 < n + 1 := by omega
  simp only [next, Fin.val_castSucc, bound, ↓reduceDIte, Fin.val_succ]

theorem next_last (n : Nat) : next (Fin.last n) = Fin.last n := by
  simp only [next, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

theorem previous_zero (n : Nat) : previous (0 : Fin (n + 1)) = 0 := by
  simp only [previous, Fin.val_zero, lt_self_iff_false, ↓reduceDIte]

theorem previous_succ {n : Nat} (i : Fin n) : previous i.succ = Fin.castSucc i := by
  apply Fin.ext
  simp only [previous, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc]

theorem previous_energy {n : Nat} (q : Fin n → ℝ) :
    (∑ i, (q (previous i) - q i) ^ 2) = ∑ i, (q (next i) - q i) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [previous_zero, previous_succ, next_castSucc, next_last, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    apply sum_congr rfl
    intro i _
    ring

theorem reflected_next_left {n : Nat} (i : Fin n) :
    reflectIndex n (finRotate (n + n) (Fin.castAdd n i)) = next i := by
  apply Fin.ext
  rw [reflectIndex_val, next_val]
  simp only [PressureCoordinates.rotate_val, Navier.Channel3.periodicDigit,
    Fin.val_castAdd, ↓reduceIte]
  split_ifs <;> have := i.isLt <;> omega

theorem reflected_next_right {n : Nat} (i : Fin n) :
    reflectIndex n (finRotate (n + n) (Fin.natAdd n i)) = previous (Fin.rev i) := by
  apply Fin.ext
  rw [reflectIndex_val, previous_val]
  simp only [PressureCoordinates.rotate_val, Navier.Channel3.periodicDigit,
    Fin.val_natAdd, Fin.val_rev, ↓reduceIte]
  split_ifs <;> have := i.isLt <;> omega

theorem reflected_energy {n : Nat} (q : Fin n → ℝ) :
    (∑ i, (reflected q (finRotate (n + n) i) - reflected q i) ^ 2) =
      2 * ∑ i, (q (next i) - q i) ^ 2 := by
  rw [sum_halves]
  simp only [reflected, reflected_next_left, reflect_left, reflected_next_right, reflect_right]
  have reverse := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
    (fun i => (q (previous i) - q i) ^ 2)
  change (∑ i, (q (previous (Fin.rev i)) - q (Fin.rev i)) ^ 2) = ∑ i, (q (previous i) - q i) ^ 2 at reverse
  change (∑ i, (q (next i) - q i) ^ 2) + (∑ i, (q (previous (Fin.rev i)) - q (Fin.rev i)) ^ 2) = _
  rw [reverse, previous_energy]
  ring

theorem poincare {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (4 / (n : ℝ) ^ 2) * Navier.Semantics.ProductPoincare.variance q ≤
      Navier.Semantics.ProductPoincare.edgeEnergy next q := by
  letI : NeZero (n + n) := ⟨by omega⟩
  have cycle := Navier.Semantics.CyclicPoincare.poincare (reflected q)
  rw [reflected_variance positive, reflected_energy] at cycle
  have nonzero : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positive)
  have coefficient : 16 / ((n + n : Nat) : ℝ) ^ 2 = 4 / (n : ℝ) ^ 2 := by
    rw [Nat.cast_add]
    field_simp
    ring
  rw [coefficient] at cycle
  simp only [Navier.Semantics.ProductPoincare.variance, Navier.Semantics.ProductPoincare.mean,
    Navier.Semantics.ProductPoincare.edgeEnergy, Fintype.card_fin]
  linarith

end
end Navier.Channel3.Certificate.PathPoincare
