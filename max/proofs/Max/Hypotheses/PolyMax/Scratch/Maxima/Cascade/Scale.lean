import Max.Hypotheses.PolyMax.Offplane.Split.Stable
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit.Stability

/-! # Inserting a small charge near a regular equilibrium

At a background root s, insert a source at s + t a of strength t³ c.
The field at s + t z divided by t is the sum of a difference quotient
and the field of one source at a. Its limiting equation uses only the
linearization at s. These identities are for positive scale t.

A zero strength at scale zero adds no field. It still affects which
locations are admissible as equilibria, so the domain is kept explicit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Scale

open Electrostatics Challenge Filter Topology Offplane
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}

def point (s : Space) (t : ℝ) (z : Space) := s + t • z

def insert (p : Fin n → Space) (s a : Space) (t : ℝ) : Fin (n+1) → Space :=
  Fin.cons (point s t a) p

def load (q : Fin n → ℝ) (c t : ℝ) : Fin (n+1) → ℝ := Fin.cons (t^3*c) q

def mass (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := ∑ j, weight p q x j

def force (a : Space) (c : ℝ) := field (fun _ : Unit => a) (fun _ => c)

def model (L : Space →L[ℝ] Space) (a : Space) (c : ℝ) (z : Space) := L z + force a c z

def scaled (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c t : ℝ) (z : Space) :=
  t⁻¹ • field p q (point s t z) + force a c z

theorem force_apply (a : Space) (c : ℝ) (z : Space) :
    force a c z = (c / dist z a ^ 3) • (z - a) := by simp [force, field, weight]

theorem force_smooth (c : ℝ) (h : z ≠ a) : AnalyticAt ℝ (force a c) z :=
  analyticAt_field (fun _ => h) _

theorem force_deriv (c : ℝ) (h : z ≠ a) (w : Space) :
    fderiv ℝ (force a c) z w = (c / dist z a ^ 3) • w -
      (3*c / dist z a ^ 5 * ⟪z-a,w⟫) • (z-a) := by
  rw [force, fderiv_field (fun _ => h), jacobian_apply]
  simp

theorem field_eq (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c t : ℝ) (x : Space) :
    field (insert p s a t) (load q c t) x =
      field p q x + (t^3*c / dist x (point s t a) ^ 3) • (x - point s t a) := by
  simp [field, weight, insert, load, Fin.sum_univ_succ, add_comm]

theorem field_zero (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c : ℝ) :
    field (insert p s a 0) (load q c 0) = field p q := by
  funext x
  simp [field_eq]

theorem coeff (ht : 0 < t) (s a z : Space) (c : ℝ) :
    t^3*c / dist (point s t z) (point s t a) ^ 3 = c / dist z a ^ 3 := by
  rw [point, point, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht.le, mul_pow, ← dist_eq_norm, mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]

theorem mass_eq (ht : 0 < t) (p : Fin n → Space) (q : Fin n → ℝ) (s a z : Space) (c : ℝ) :
    mass (insert p s a t) (load q c t) (point s t z) =
    mass p q (point s t z) + c / dist z a ^ 3 := by
  unfold mass
  rw [Fin.sum_univ_succ]
  simp only [weight, insert, load, Fin.cons_zero, Fin.cons_succ, coeff ht]
  exact add_comm ..

theorem scaled_eq (ht : 0 < t) (p : Fin n → Space) (q : Fin n → ℝ)
    (s a : Space) (c : ℝ) (z : Space) :
    scaled p q s a c t z =
      t⁻¹ • field (insert p s a t) (load q c t) (point s t z) := by
  rw [field_eq, coeff ht, smul_add, scaled, force_apply]
  congr 1
  rw [point, point, add_sub_add_left_eq_sub, ← smul_sub, smul_comm _ t,
    inv_smul_smul₀ ht.ne']

theorem off (ht : 0 < t) (h : z ≠ a) (away : ∀ i, point s t z ≠ p i) :
    ∀ i, point s t z ≠ insert p s a t i := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [insert, Fin.cons_zero, point, point, ne_eq, add_right_inj]
    exact fun e => h (smul_right_injective _ ht.ne' e)
  | succ i => exact away i

theorem point_deriv (s z : Space) (t : ℝ) :
    HasFDerivAt (point s t) (t • ContinuousLinearMap.id ℝ Space) z :=
  ((hasFDerivAt_id z).const_smul t).const_add s

/-- The two powers of the linear scale in the derivative cancel exactly. -/
theorem derivative {f : Space → Space} (ht : t ≠ 0)
    (h : DifferentiableAt ℝ f (point s t z)) :
    HasFDerivAt (fun u => t⁻¹ • f (point s t u)) (fderiv ℝ f (point s t z)) z := by
  convert! (h.hasFDerivAt.comp z (point_deriv s z t)).const_smul t⁻¹ using 1
  ext w
  simp [inv_smul_smul₀ ht]

theorem physical_deriv (ht : 0 < t) (h : z ≠ a)
    (away : ∀ i, point s t z ≠ p i) (q : Fin n → ℝ) (c : ℝ) :
    fderiv ℝ (scaled p q s a c t) z =
      fderiv ℝ (field (insert p s a t) (load q c t)) (point s t z) := by
  rw [show scaled p q s a c t = _ from funext (scaled_eq ht p q s a c)]
  exact (derivative ht.ne' (analyticAt_field (off ht h away) _).differentiableAt).fderiv

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Scale
