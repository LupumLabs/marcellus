import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBounds
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrial

/-! # Relative errors in the force residual and Jacobian

All three estimates use the unperturbed positive mass. An arbitrary
site-dependent relative perturbation is allowed, including a different
perturbation at each point of a separating sphere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventError

open Finset EventModel EventTrial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {w : Fin n → ℝ} {η C : ℝ}

theorem relative (off : ∀ j, x ≠ p j) (near : Near p x w η) (j : Fin n) :
    |w j - exactInput p x j| ≤ η * exactInput p x j := by
  have h := dist_ne_zero.mpr (off j)
  have eq : w j - exactInput p x j =
      (dist x (p j)^5 * w j - 1) * exactInput p x j := by
    unfold exactInput
    field_simp
  have pos : 0 ≤ exactInput p x j := by unfold exactInput; positivity
  rw [eq,abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (near j) pos

variable (q : Fin n → ℝ) (i : Fin n)

theorem weighted (f : Fin n → ℝ)
    (hf : ∀ j, |f j| ≤ C * massTerm x (p i) (p j))
    (hw : ∀ j, |w j| ≤ η * exactInput p x j) :
    |∑ j, q j * w j * f j| ≤ η * C * mass p q i x (exactInput p x) := by
  unfold mass
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |q j| * (η * exactInput p x j) * (C * massTerm x (p i) (p j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)) (hf j)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hw j)))
    _ = _ := by ring

theorem change (f : Fin n → ℝ)
    (hf : ∀ j, |f j| ≤ C * massTerm x (p i) (p j))
    (off : ∀ j, x ≠ p j) (near : Near p x w η) :
    |(∑ j, q j * w j * f j) - ∑ j, q j * exactInput p x j * f j| ≤
      η * C * mass p q i x (exactInput p x) := by
  rw [← sum_sub_distrib]
  simpa only [mul_sub,sub_mul] using
    weighted q i f hf (w := fun j => w j - exactInput p x j) (relative off near)

theorem scale (off : ∀ j, x ≠ p j) (near : Near p x w η) :
    |mass p q i x w - mass p q i x (exactInput p x)| ≤ η * mass p q i x (exactInput p x) := by
  have h := change (fun j => |q j|) i (C := 1) (fun j => massTerm x (p i) (p j))
    (fun j => by rw [one_mul,abs_of_nonneg (EventBounds.weight ..)]) off near
  simpa only [mass,abs_abs,mul_one] using h

theorem force (off : ∀ j, x ≠ p j) (near : Near p x w η) (u : Axis) :
    |residual p q i x w u - residual p q i x (exactInput p x) u| ≤
      η * (2 * dist x (p i)) * mass p q i x (exactInput p x) :=
  change q i (fun j => forceTerm x (p i) (p j) u) (fun _ => EventBounds.force ..) off near

theorem jac (off : ∀ j, x ≠ p j) (near : Near p x w η) (u v : Axis) :
    |matrix p q i x w u v - matrix p q i x (exactInput p x) u v| ≤
      η * (8 * dist x (p i)^2) * mass p q i x (exactInput p x) :=
  change q i (fun j => jacTerm x (p i) (p j) u v) (fun _ => EventBounds.jac ..) off near

theorem baseline (p : Fin n → Space) (x : Space) (u v : Axis) :
    |matrix p q i x (exactInput p x) u v| ≤
      8 * dist x (p i)^2 * mass p q i x (exactInput p x) := by
  have h : ∀ j, |exactInput p x j| ≤ 1 * exactInput p x j :=
    fun j => by rw [one_mul,abs_of_nonneg (by unfold exactInput; positivity)]
  simpa only [matrix,Matrix.of_apply,one_mul] using
    weighted q i (fun j => jacTerm x (p i) (p j) u v)
      (fun _ => EventBounds.jac ..) h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventError
