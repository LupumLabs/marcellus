import Mhd.Hall.Layer.Data
import Mhd.Hall.HallFrozenStencil

/-!
# Error estimates on a periodic Hall layer

After cancellation of the number of tangential copies, the squared error
on one line bounds the sum of the four samples in a jump. Only a period
of three can cause overlap in a nonzero stencil.
-/

namespace Mhd.HallLayer

open HallAdjoint (Triple dot)
open HallAdjoint.Periodic (pair)
open HallMidpoint NativeHallGuide

variable {n ny nz : ℕ} {k y z u v : Fin n → ℝ} {r K J : ℝ}

theorem densityL2_field_sub_sq (ny nz : ℕ) (y z u v : Fin n → ℝ) :
    densityL2 (field ny nz y z - field ny nz u v) ^ 2 =
      (ny : ℝ) * nz * ∑ i, ((y i - u i) ^ 2 + (z i - v i) ^ 2) := by
  rw [densityL2_sq]
  simp [field, pair, dot, Fintype.sum_prod_type, ← sq, Finset.mul_sum, mul_assoc, mul_add]

theorem densityL2_two_smul_sq {S : Type*} [Fintype S] (x : Density S) :
    densityL2 ((2 : ℝ) • x) ^ 2 = 4 * densityL2 x ^ 2 := by
  rw [densityL2_sq, densityL2_sq, pair, pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [dot, smul_eq_mul]
  ring

/-- Cancel the volume and the number of tangential copies in the native
guide estimate. The right side uses one line of residual samples. -/
theorem line_error (m : Grid (Site n ny nz)) (hny : 0 < ny) (hnz : 0 < nz)
    (g : Triple) (h : ℝ) {a b c d : Fin n → ℝ}
    (solve : guidePreconditioner m (material ny nz k) g h (field ny nz u v) =
      field ny nz a b)
    (trial : guidePreconditioner m (material ny nz k) g h (field ny nz y z) =
      field ny nz c d) :
    ∑ i, ((y i - u i) ^ 2 + (z i - v i) ^ 2) ≤
      ∑ i, ((c i - a i) ^ 2 + (d i - b i) ^ 2) := by
  have ht := nativeSize_le_guidePreconditioner m (material ny nz k) g h
    (field ny nz y z - field ny nz u v)
  rw [map_sub, trial, solve] at ht
  have hs := pow_le_pow_left₀ (nativeSize_nonneg m _) ht 2
  rw [nativeSize_eq_densityL2, nativeSize_eq_densityL2, mul_pow, mul_pow,
    densityL2_field_sub_sq, densityL2_field_sub_sq, Real.sq_sqrt m.volume_pos.le] at hs
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hs m.volume_pos) (by positivity)

/-- On one or two cells, the two neighbors of every site coincide. -/
theorem flux_eq_zero_of_le_two (hn : n ≤ 2) (k y : Fin n → ℝ) (i : Fin n) :
    flux k y i = 0 := by
  have he : finRotate n i = (finRotate n).symm i := by
    interval_cases n <;> fin_cases i <;> rfl
  rw [flux, he, sub_self, mul_zero]

theorem bend_eq_zero_of_le_two (hn : n ≤ 2) (k y : Fin n → ℝ) (i : Fin n) :
    bend k y i = 0 := by
  rw [bend, flux_eq_zero_of_le_two hn, flux_eq_zero_of_le_two hn, sub_self]

theorem jump_eq_zero_of_le_two (hn : n ≤ 2) (k y : Fin n → ℝ) (i : Fin n) :
    jump k y i = 0 := by
  rw [jump, flux_eq_zero_of_le_two hn, flux_eq_zero_of_le_two hn, sub_self]

/-- Four distinct samples cost a factor of two. A three-cell period
can use one of the samples twice. -/
def jumpFactor (n : ℕ) : ℕ := if n = 3 then 3 else 2

private theorem rotate_step (i : Fin n) :
    (finRotate n i).val = i.val + 1 ∨ ((finRotate n i).val = 0 ∧ i.val + 1 = n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [coe_finRotate]
  split
  · rename_i h
    right
    rw [h, Fin.val_last]
    exact ⟨rfl, rfl⟩
  · exact Or.inl rfl

private theorem four_sq (a b c d : ℝ) :
    (|a| + |b| + (|c| + |d|)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2)) := by
  linarith only [sq_nonneg (|a| - |b|), sq_nonneg (|c| - |d|),
    sq_nonneg (|a| + |b| - (|c| + |d|)), sq_abs a, sq_abs b, sq_abs c, sq_abs d]

private theorem stencil_sum (hn : 2 < n) (hr : 0 ≤ r) (e : Fin n → ℝ)
    (he : ∑ j, e j ^ 2 ≤ r ^ 2) (i : Fin n) :
    |e (finRotate n (finRotate n i))| + |e i| +
      (|e (finRotate n i)| + |e ((finRotate n).symm i)|) ≤ (jumpFactor n : ℝ) * r := by
  have sub (S : Finset (Fin n)) : ∑ j ∈ S, e j ^ 2 ≤ r ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ ↦ sq_nonneg (e j))).trans he
  have h₁ := rotate_step ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h₁
  have h₂ := rotate_step i
  have h₃ := rotate_step (finRotate n i)
  let a := finRotate n (finRotate n i)
  let c := finRotate n i
  let d := (finRotate n).symm i
  change c.val = _ ∨ c.val = _ ∧ _ at h₂
  change a.val = c.val + 1 ∨ a.val = 0 ∧ c.val + 1 = n at h₃
  change i.val = d.val + 1 ∨ i.val = 0 ∧ d.val + 1 = n at h₁
  apply le_of_sq_le_sq _ (by positivity)
  refine (four_sq (e a) (e i) (e c) (e d)).trans ?_
  by_cases h : n = 3
  · have hab := sub {a, i}
    have hcd := sub {c, d}
    rw [Finset.sum_pair (by omega)] at hab hcd
    rw [jumpFactor, if_pos h, Nat.cast_ofNat]
    linarith only [hab, hcd, sq_nonneg r]
  · have hall := sub {a, i, c, d}
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)] at hall
    rw [jumpFactor, if_neg h, Nat.cast_ofNat]
    linarith only [hall]

/-- The material bound is needed only when the centered difference is active. -/
theorem jump_transfer (hr : 0 ≤ r) (hK : 0 ≤ K) (hk : 2 < n → ∀ i, |k i| ≤ K)
    (hy : ∀ i, |jump k y i| ≤ J) (he : ∑ i, (y i - u i) ^ 2 ≤ r ^ 2) (i : Fin n) :
    |jump k u i| ≤ J + (jumpFactor n : ℝ) * K * r := by
  rcases le_or_gt n 2 with hn | hn
  · rw [jump_eq_zero_of_le_two hn]
    exact (jump_eq_zero_of_le_two hn k y i ▸ hy i : |(0 : ℝ)| ≤ J).trans
      (le_add_of_nonneg_right (by positivity))
  let e (j : Fin n) := y j - u j
  have hf (j : Fin n) : |flux k y j - flux k u j| ≤
      K * (|e (finRotate n j)| + |e ((finRotate n).symm j)|) := by
    rw [flux, flux, ← mul_sub, sub_sub_sub_comm, abs_mul]
    exact mul_le_mul (hk hn _) (abs_sub _ _) (abs_nonneg _) hK
  have hj : |jump k y i - jump k u i| ≤ (jumpFactor n : ℝ) * K * r := by
    rw [jump, jump, sub_sub_sub_comm]
    refine ((abs_sub _ _).trans (add_le_add (hf _) (hf _))).trans ?_
    rw [Equiv.symm_apply_apply, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (stencil_sum hn hr e he i) hK).trans_eq (by ring)
  rw [← sub_sub_cancel (jump k y i) (jump k u i)]
  exact (abs_sub _ _).trans (add_le_add (hy i) hj)

end Mhd.HallLayer
