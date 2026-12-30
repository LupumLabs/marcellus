import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalTail
import Max.Hypotheses.PolyMax.Conditioned.Components.Patch

/-! # One approximation for the entire signed Coulomb field

The site positions alone determine the scales. All signed loads use
the same approximation, with error measured against the nearest-site
distance times the unsigned inverse-cube slope of the current load.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalForce

open Electrostatics Conditioned InvCube Resolution.SplitScale JointGlobalScale
  JointGlobalTail Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

def argument (p : Fin n → Space) (x : Space) (i : Fin n) :=
  1 - dist x (p i)^2 / upper p x i ^ 2

def kernel (p : Fin n → Space) (D : ℕ) (x : Space) (i : Fin n) :=
  truncation (D+1) (argument p x i) / upper p x i ^ 3

def approx (p : Fin n → Space) (q : Fin n → ℝ) (D : ℕ) (x : Space) :=
  ∑ i, (q i * kernel p D x i) • (x-p i)

variable [NeZero n]

theorem scalar (off : ∀ i, x ≠ p i) (i : Fin n) (L : ℕ) :
    |1 / dist x (p i)^3 - kernel p (steps L) x i| ≤
      eps L * gap p x / dist x (p i)^4 := by
  have dp := dist_pos.mpr (off i)
  have gp := gap_pos off
  have up := upper_pos off i
  have h := defect off i
  have pay := JointGlobalTail.error L gp dp h.1 h.2.1 h.2.2
  have eq : 1 / dist x (p i)^3 = value (argument p x i) / upper p x i ^ 3 := by
    rw [argument,value_scaled (by positivity),Real.sqrt_sq up.le,Real.sqrt_sq dp.le]
    field_simp
  rw [eq,kernel,← sub_div,abs_div,abs_of_pos (pow_pos up _)]
  apply (div_le_div_of_nonneg_right pay (by positivity : 0 ≤ upper p x i ^ 3)).trans
  rw [div_div]
  have lo := pow_le_pow_left₀ dp.le (bounds off i).1 3
  have ep := eps_pos L
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact (show dist x (p i)^4 = dist x (p i) * dist x (p i)^3 by ring).trans_le
    (mul_le_mul_of_nonneg_left lo dp.le)

theorem term (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) :
    ‖weight p q x i • (x-p i) - (q i * kernel p (steps L) x i) • (x-p i)‖ ≤
      eps L * gap p x * (|q i| / dist x (p i)^3) := by
  have dp := dist_pos.mpr (off i)
  rw [weight,← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm x (p i),
    show q i / dist x (p i)^3 = q i * (1 / dist x (p i)^3) by ring,
    ← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scalar off i L)
    (abs_nonneg _)) dp.le).trans_eq ?_
  field_simp

theorem estimate (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (L : ℕ) :
    ‖field p q x - approx p q (steps L) x‖ ≤ eps L * scale p q x := by
  rw [field,approx,← sum_sub_distrib,scale_eq,← mul_assoc,Conditioned.slope,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ => term off q i L)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalForce
