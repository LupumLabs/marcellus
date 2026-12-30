import Max.Hypotheses.PolyMax.SignSpread.EventDet
import Max.Hypotheses.PolyMax.SignSpread.EventPhysical
import Max.Hypotheses.PolyMax.Conditioned.Components

/-! # A uniform determinant error in units of the unsigned slope cubed

Use the same anchored inverse cubes as the field approximation. The
matrix is evaluated at the specified physical strengths. No derivative
of the approximate field or inverse of the spatial Jacobian is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedJacobian

open Electrostatics Conditioned Packing.Charts SignSpread
open EventModel EventTrial EventPhysical Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {w : Fin n → ℝ} {η ε : ℝ}
  {c : Chart Space} {P : Polynomial ℝ}

def estimate (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (w : Fin n → ℝ) : Mat :=
  Matrix.of fun a b => ∑ j, q j * w j * tidal x (p j) a b

theorem exact_det (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) :
    (estimate p q x (exactInput p x)).det = (fderiv ℝ (field p q) x).det := by
  have eq : estimate p q x (exactInput p x) = coeff p q x := by
    ext a b
    exact (entries off q a b).symm
  rw [eq,coeff,LinearMap.det_toMatrix]

private theorem weighted (off : ∀ j, x ≠ p j) (q : Fin n → ℝ)
    (small : ∀ j, |w j| ≤ η * exactInput p x j) (a b : Axis) :
    |estimate p q x w a b| ≤ η * (4 * slope p q x) := by
  unfold Conditioned.slope
  rw [estimate,Matrix.of_apply,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (small j) (abs_nonneg _))
    (EventBounds.tide ..) (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      ((abs_nonneg _).trans (small j)))).trans_eq ?_
  have nz := dist_ne_zero.mpr (off j)
  rw [exactInput]
  field_simp

theorem entry_error (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (near : Near p x w η)
    (a b : Axis) :
    |estimate p q x w a b - estimate p q x (exactInput p x) a b| ≤
      η * (4 * slope p q x) := by
  have h := weighted off q (w := fun j => w j - exactInput p x j)
    (EventError.relative off near) a b
  simpa only [estimate,Matrix.of_apply,mul_sub,sub_mul,sum_sub_distrib] using h

theorem error (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (near : Near p x w η)
    (small : η ≤ 1) :
    |(estimate p q x w).det - (fderiv ℝ (field p q) x).det| ≤
      4608 * η * slope p q x ^ 3 := by
  let A := estimate p q x w
  let B := estimate p q x (exactInput p x)
  let M := 4 * slope p q x
  have base (a b) : |B a b| ≤ M := by
    have hw : ∀ j, |exactInput p x j| ≤ 1 * exactInput p x j := by
      intro j
      rw [one_mul,abs_of_nonneg (by unfold exactInput; positivity)]
    simpa only [one_mul] using weighted off q hw a b
  have err (a b) : |A a b - B a b| ≤ η * M := entry_error off q near a b
  have pos : 0 ≤ M := (abs_nonneg _).trans (base 0 0)
  have up (a b) : |A a b| ≤ 2*M := by
    have h := (abs_sub_abs_le_abs_sub _ _).trans (err a b)
    linarith only [h,base a b,mul_le_mul_of_nonneg_right small pos]
  rw [← exact_det off]
  refine (EventDet.lipschitz A B up (fun a b => (base a b).trans (by linarith)) err).trans_eq ?_
  unfold M
  ring

def matrixAt (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) := estimate p q x (trial c P p x)

def unsigned (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) := ∑ i, |q i| * kernel c P (p i) x

theorem size (h : Accurate P ε) (g : Domain p c x) (q : Fin n → ℝ) :
    slope p q x ≤ 2 * unsigned c P p q x ∧ unsigned c P p q x ≤ 2 * slope p q x := by
  obtain ⟨l,u⟩ := h.size g q
  rw [Conditioned.size,mul_left_comm 2] at l u
  exact ⟨le_of_mul_le_mul_left l g.radial,le_of_mul_le_mul_left u g.radial⟩

theorem determinant (h : Accurate P ε) (fine : 84*ε ≤ 1)
    (g : Domain p c x) (q : Fin n → ℝ) :
    |(matrixAt c P p q x).det - (fderiv ℝ (field p q) x).det| ≤
      387072 * ε * slope p q x ^ 3 := by
  have rel (z : ℝ) (lo : 1/8 ≤ z) (hi : z ≤ 12) :
      |(Real.sqrt z)^3 * P.eval z - 1| ≤ ε*12 :=
    (h.error _ lo hi).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_le]; constructor <;> linarith) h.nonneg)
  have nw := accurate rel (by linarith [h.nonneg]) g
  exact (error g.away q nw (by linarith)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedJacobian
