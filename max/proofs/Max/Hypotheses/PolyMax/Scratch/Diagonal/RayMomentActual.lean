import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentError
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquator

/-! # One universal comparison constant for physical arrays

The first three differentiated kernels have simultaneous bounds.
On each half-gap ball the scaled derivatives cost 16, 32 and 64
times the same constant times the grouped slope. The constant is
independent of the already grouped charges and of the plan.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentActual

open Resolution.BranchCuspKernel Resolution.BranchCuspImplicit
open RayEquatorMixed RayMomentBase RaySplit RaySignedPlan
open scoped Resolution.BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {x y c : Space} {s : Finset (Fin n)}
  {q : Fin n → ℝ} {a : Plan n l} {C : ℝ}

structure Constants (C : ℝ) : Prop where
  first : Bounds L 3 C
  second : Bounds B 4 C
  third : Bounds D 5 C

theorem universal : ∃ C, Constants C := by
  have first := radial_deriv radial
  have second := radial_deriv first
  obtain ⟨u,hu⟩ := bounds first
  obtain ⟨v,hv⟩ := bounds second
  obtain ⟨w,hw⟩ := bounds (radial_deriv second)
  exact ⟨max u (max v w),enlarge hu (le_max_left ..),
    enlarge hv (le_max_of_le_right (le_max_left ..)),
    enlarge hw (le_max_of_le_right (le_max_right ..))⟩

theorem first (p : Fin n → Space) (q : Fin n → ℝ) : Sources p q L (J p q) :=
  sources_deriv radial (sources p q)

theorem second (p : Fin n → Space) (q : Fin n → ℝ) : Sources p q B (H p q) :=
  sources_deriv (radial_deriv radial) (first p q)

theorem third (p : Fin n → Space) (q : Fin n → ℝ) : Sources p q D (T p q) :=
  sources_deriv (radial_deriv (radial_deriv radial)) (second p q)

theorem jac (b : Constants C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (q : Fin n → ℝ) (a : Plan n l) :
    ‖J p (add q a) y‖ ≤ 16*C * RayMomentBase.gauge p q a x c s := by
  simpa only [pow_zero,one_mul,show (2:ℝ)^(0+4) = 16 by norm_num] using
    (RayMomentWindow.bound (k := 0) b.first h hy (first p (add q a)))

theorem hess (b : Constants C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (q : Fin n → ℝ) (a : Plan n l) :
    dist x c * ‖H p (add q a) y‖ ≤ 32*C * RayMomentBase.gauge p q a x c s := by
  simpa only [pow_one,show (2:ℝ)^(1+4) = 32 by norm_num] using
    (RayMomentWindow.bound (k := 1) b.second h hy (second p (add q a)))

theorem tri (b : Constants C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (q : Fin n → ℝ) (a : Plan n l) :
    dist x c^2 * ‖T p (add q a) y‖ ≤ 64*C * RayMomentBase.gauge p q a x c s := by
  simpa only [show (2:ℝ)^(2+4) = 64 by norm_num] using
    (RayMomentWindow.bound (k := 2) b.third h hy (third p (add q a)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentActual
