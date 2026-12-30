import Max.Hypotheses.PolyMax.Squarefree.Pencil
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Transverse real planes for a squarefree homogeneous polynomial

For a homogeneous form a parallel affine line parametrizes a projective
line except for the point at infinity. Choosing the first direction away
from the hypersurface handles that point, and Euler's identity turns the
affine certificate into a statement about both planar derivatives.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type*} {k : ℕ}

private theorem homogeneous_eval {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous k)
    (s : ℂ) (z : σ → ℂ) : eval (s • z) p = s ^ k * eval z p := by
  rw [p.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    prod_mul_distrib, prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hm]
  ring

theorem eval_lift (p : MvPolynomial σ ℝ) (v : σ → ℝ) :
    eval (fun i => (v i : ℂ)) (lift p) = ↑(eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lift]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, Complex.ofReal_mul]; simp [lift]

variable [Fintype σ] {p : MvPolynomial σ ℝ}

theorem directional_smul (hp : p.IsHomogeneous (k + 1)) (s : ℂ)
    (z : σ → ℂ) (v : σ → ℝ) :
    directional p (s • z) v = s ^ k * directional p z v := by
  rw [directional, directional, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [homogeneous_eval ((hp.pderiv (i := i)).map Complex.ofRealHom),
    Nat.add_sub_cancel, mul_left_comm]

/-- The two planar derivatives have no common nontrivial complex zero. -/
def Transverse (p : MvPolynomial σ ℝ) (v w : σ → ℝ) : Prop :=
  ∀ s t : ℂ, let z := fun i => s * w i + t * v i
             directional p z v = 0 → directional p z w = 0 → s = 0 ∧ t = 0

private theorem euler_plane (hp : p.IsHomogeneous (k + 1))
    (v w : σ → ℝ) (s t : ℂ) :
    let z := fun i => s * w i + t * v i
    s * directional p z w + t * directional p z v = (↑(k + 1 : ℕ) : ℂ) * eval z (lift p) := by
  intro z
  have h := congrArg (eval z) (hp.map Complex.ofRealHom).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, pderiv_map, map_natCast, nsmul_eq_mul] at h
  rw [directional, directional, lift, ← h, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by dsimp [z, lift]; ring

/-- Fix a direction outside the real cone. Every second direction off a proper
real algebraic set satisfies the complex derivative test. For a linear form
this test alone does not imply independence of the two directions. -/
theorem transverse_generic (hp : p.IsHomogeneous (k + 1)) (sq : Squarefree p)
    {v : σ → ℝ} (hv : eval v p ≠ 0) :
    ∃ d : MvPolynomial σ ℝ, d ≠ 0 ∧ ∀ w, eval w d ≠ 0 → Transverse p v w := by
  obtain ⟨d, hd, h⟩ := pencil_transverse sq v
  refine ⟨d, hd, ?_⟩
  intro w hw s t z dv dw
  have zero : eval z (lift p) = 0 := by
    have e := euler_plane hp v w s t
    change s * directional p z w + t * directional p z v = _ at e
    rw [dv, dw, mul_zero, mul_zero, zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  by_cases hs : s = 0
  · refine ⟨hs, ?_⟩
    have ez : z = t • (fun i => (v i : ℂ)) := by ext i; simp [z, hs]
    rw [ez, homogeneous_eval (hp.map Complex.ofRealHom), eval_lift] at zero
    exact eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp zero).resolve_right (Complex.ofReal_ne_zero.mpr hv))
  let u := fun i => (w i : ℂ) + (t / s) * v i
  have ez : z = s • u := by
    funext i
    change s * w i + t * v i = s * (w i + t / s * v i)
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs]
  rw [ez, homogeneous_eval (hp.map Complex.ofRealHom)] at zero
  rw [ez, directional_smul hp] at dv
  exact (h w hw (t / s) ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hs))
    ((mul_eq_zero.mp dv).resolve_left (pow_ne_zero _ hs))).elim

end
end Max.Hypotheses.PolyMax.HarmonicForm
