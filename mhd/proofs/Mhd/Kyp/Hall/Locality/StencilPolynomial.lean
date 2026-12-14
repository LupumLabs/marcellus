import Mhd.Kyp.Hall.Locality.RealWaves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev divided differences on the physical cycle

The quotient by the squared frequency is a polynomial. Evaluate it by
a three-term recurrence on fields, avoiding any division by a frequency
or any extension from the live space. Each step adds at most two sites.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Stencil
noncomputable section

open Matrix Mhd.HallCycle Polynomial.Chebyshev

def cheb (a : ℝ) (n : ℕ) := (T ℝ n).eval a

private theorem cheb_step (a : ℝ) (n : ℕ) :
    cheb a (n+2) = 2*a*cheb a (n+1) - cheb a n := by
  unfold cheb
  push_cast
  rw [T_add_two]
  simp

def symbol (a s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a+1
  | n+2 => 2*(a-(a+1)*s^2)*symbol a s (n+1) - symbol a s n + 2*(a+1)*cheb a (n+1)

theorem symbol_spec (a s : ℝ) (n : ℕ) :
    s^2*symbol a s n = cheb a n - cheb (a-(a+1)*s^2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symbol,cheb]
  | one => simp [symbol,cheb]; ring
  | more n h k =>
    rw [symbol,cheb_step,cheb_step]
    linear_combination 2*(a-(a+1)*s^2)*k - h

variable {m : ℕ} [NeZero (2*m)]

/-- The polynomial in the negative square of the centered difference. -/
def kernel (m : ℕ) [NeZero (2*m)] (a : ℝ) : ℕ → Field m →ₗ[ℝ] Field m
  | 0 => 0
  | 1 => (a+1) • LinearMap.id
  | n+2 => (2*a) • kernel m a (n+1) +
      (2*(a+1)) • ((centeredMap m).comp ((centeredMap m).comp (kernel m a (n+1)))) -
      kernel m a n + (2*(a+1)*cheb a (n+1)) • LinearMap.id

private theorem step (a : ℝ) (n : ℕ) (v : Field m) :
    kernel m a (n+2) v = (2*a) • kernel m a (n+1) v +
      (2*(a+1)) • C (C (kernel m a (n+1) v)) -
      kernel m a n v + (2*(a+1)*cheb a (n+1)) • v := by
  rw [kernel]
  rfl

theorem pairing {s : ℝ} {u : Field m} (h : C (C u) = (-(s^2)) • u)
    (a : ℝ) (n : ℕ) (v : Field m) :
    u ⬝ᵥ kernel m a n v = symbol a s n * (u ⬝ᵥ v) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [kernel,symbol]
  | one => simp [kernel,symbol,dotProduct_smul]
  | more n h₁ h₂ =>
    rw [step,symbol]
    simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,C_skew,h,
      smul_dotProduct,h₁,h₂]
    ring

/-- Propagating a boundary by one centered difference costs one site,
including through the periodic boundary. -/
theorem propagate {R : ℕ} {j : Index m} {v : Field m}
    (h : ∀ i : Index m, R < distance i j → v i.2 = 0) :
    ∀ i : Index m, R+1 < distance i j → C v i.2 = 0 := by
  intro i hi
  have hm : 2*m ≠ 0 := NeZero.ne _
  have shift (k : Fin (2*m)) : (k+1).val = k.val+1 ∨ (k+1).val = 0 ∧ k.val+1 = 2*m := by
    rw [Fin.val_add,show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega)]
    rcases lt_or_eq_of_le (show k.val+1 ≤ 2*m by omega) with hl|he
    · exact Or.inl (Nat.mod_eq_of_lt hl)
    · simp [he]
  have hr := shift i.2
  have hl := shift (i.2-1)
  rw [sub_add_cancel] at hl
  simp only [distance,lt_min_iff] at hi
  have h₁ := h (i.1,i.2+1) (by simp only [distance,lt_min_iff]; omega)
  have h₂ := h (i.1,i.2-1) (by simp only [distance,lt_min_iff]; omega)
  change v (i.2+1) = 0 at h₁
  change v (i.2-1) = 0 at h₂
  simp [C,h₁,h₂]

theorem support {j : Index m} {v : Field m}
    (h : ∀ i : Index m, 0 < distance i j → v i.2 = 0) (a : ℝ) (n : ℕ) :
    ∀ i : Index m, 2*n < distance i j → kernel m a (n+1) v i.2 = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i hi
    simp [kernel,h i (by omega)]
  | one =>
    intro i hi
    have h₁ : ∀ k : Index m, 0 < distance k j → kernel m a 1 v k.2 = 0 := by
      intro k hk
      simp [kernel,h k hk]
    rw [step]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h₁ i (by omega),
      propagate (propagate h₁) i (by omega),h i (by omega)]
    simp [kernel]
  | more n h₁ h₂ =>
    intro i hi
    rw [step]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h₂ i (by omega),
      propagate (propagate h₂) i (by omega),h₁ i (by omega),h i (by omega)]
    ring

end
end Mhd.Kyp.Hall.Model.Cycle.Stencil
