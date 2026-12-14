import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Exact positive definiteness checks for integer matrices stored by upper triangle. -/

namespace Mhd.Certificates.PositiveDefinite

variable {n : ℕ}

/-- Interpret just the upper triangle, counting each off-diagonal term twice. -/
noncomputable def quad (a : Fin n → Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (a (min i j) (max i j) : ℝ) * x i * x j

/-- Schur complement times the current pivot. This uses no division. -/
private def step (a : Fin (n + 1) → Fin (n + 1) → ℤ) (i j : Fin n) : ℤ :=
  a 0 0 * a i.succ j.succ - a 0 i.succ * a 0 j.succ

/-- Accept precisely when every successive scaled pivot is positive. -/
def check : {n : ℕ} → (Fin n → Fin n → ℤ) → Bool
  | 0, _ => true
  | _ + 1, a => decide (0 < a 0 0) && check (step a)

section
variable (a : Fin (n + 1) → Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ)

private theorem quad_split :
    quad a x = a 0 0 * x 0 * x 0 + (∑ i : Fin n, (a 0 i.succ : ℝ) * x i.succ) * x 0 +
      ((∑ i : Fin n, (a 0 i.succ : ℝ) * x i.succ) * x 0 +
        quad (fun i j : Fin n => a i.succ j.succ) (x ∘ Fin.succ)) := by
  simp only [quad, Fin.sum_univ_succ, Finset.sum_add_distrib, Finset.sum_mul, Function.comp_apply,
    min_eq_left (Fin.zero_le _), max_eq_right (Fin.zero_le _), min_eq_right (Fin.zero_le _),
    max_eq_left (Fin.zero_le _)]
  congr 2
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases le_total i j with h | h
    · rw [min_eq_left (Fin.succ_le_succ_iff.mpr h), min_eq_left h,
        max_eq_right (Fin.succ_le_succ_iff.mpr h), max_eq_right h]
    · rw [min_eq_right (Fin.succ_le_succ_iff.mpr h), min_eq_right h,
        max_eq_left (Fin.succ_le_succ_iff.mpr h), max_eq_left h]

private theorem quad_step :
    quad (step a) (x ∘ Fin.succ) =
      (a 0 0 : ℝ) * quad (fun i j : Fin n => a i.succ j.succ) (x ∘ Fin.succ) -
      (∑ i : Fin n, (a 0 i.succ : ℝ) * x i.succ)^2 := by
  rw [quad, quad, sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [step, Function.comp_apply, Int.cast_sub, Int.cast_mul]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

private theorem complete_square :
    (a 0 0 : ℝ) * quad a x =
      ((a 0 0 : ℝ) * x 0 + ∑ i : Fin n, (a 0 i.succ : ℝ) * x i.succ)^2 +
      quad (step a) (x ∘ Fin.succ) := by
  rw [quad_split a x, quad_step a x]
  ring
end

/-- Every accepted matrix is strictly positive on nonzero real vectors. -/
theorem quad_pos {a : Fin n → Fin n → ℤ} (h : check a = true)
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < quad a x := by
  induction n with
  | zero => exact (hx (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : (0 : ℝ) < a 0 0 := Int.cast_pos.mpr h.1
    apply pos_of_mul_pos_right _ hp.le
    rw [complete_square]
    by_cases ht : x ∘ Fin.succ = 0
    · have hs : ∀ i : Fin n, x i.succ = 0 := fun i => congrFun ht i
      have h0 : x 0 ≠ 0 := fun hz => hx (funext (Fin.cases hz hs))
      simp only [hs, mul_zero, Finset.sum_const_zero, add_zero, ht, quad, Pi.zero_apply]
      exact sq_pos_of_ne_zero (mul_ne_zero hp.ne' h0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (ih h.2 _ ht)

/-- Soundness for a coefficient of a nonnegative linear combination. -/
theorem quad_nonneg {a : Fin n → Fin n → ℤ} (h : check a = true)
    (x : Fin n → ℝ) : 0 ≤ quad a x := by
  by_cases hx : x = 0
  · simp [hx, quad]
  · exact (quad_pos h x hx).le

/-- Conversely, a positive definite form passes every scaled pivot check. -/
theorem check_iff {a : Fin n → Fin n → ℤ} :
    check a = true ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quad a x := by
  refine ⟨quad_pos, ?_⟩
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    have hp : (0 : ℝ) < a 0 0 := by
      let e : Fin (n + 1) → ℝ := Fin.cons 1 0
      have he : e ≠ 0 := fun he => one_ne_zero (α := ℝ) (by simpa [e] using congrFun he 0)
      have hq := h e he
      rw [quad_split] at hq
      simpa [e, quad, Function.comp_def] using hq
    rw [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Int.cast_pos.mp hp, ih ?_⟩
    intro x hx
    let b : ℝ := ∑ i : Fin n, (a 0 i.succ : ℝ) * x i
    let y : Fin (n + 1) → ℝ := Fin.cons (-b / (a 0 0 : ℝ)) x
    have ht : y ∘ Fin.succ = x := by ext i; simp [y]
    have hy : y ≠ 0 := fun hz => hx (by rw [← ht, hz]; rfl)
    have hq := mul_pos hp (h y hy)
    rw [complete_square, ht] at hq
    have hz : (a 0 0 : ℝ) * y 0 + ∑ i : Fin n, (a 0 i.succ : ℝ) * y i.succ = 0 := by
      simp only [y, Fin.cons_succ, Fin.cons_zero, mul_div_cancel₀ _ hp.ne', b, neg_add_cancel]
    simpa [hz] using hq

end Mhd.Certificates.PositiveDefinite
