import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDerivative

/-! # Directional derivatives of the actual finite-source field

The order m directional derivative of the axial field is minus (m+1)!
times the coefficient of order m+1 in the potential. The factor gap^(m−1)
converts this coefficient to a common weighted angular sum with weights
qᵢ / rᵢ³. Every identity is off the sources. The derivatives are actual
iterated real derivatives on a line, including at order zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveAxial

open Electrostatics Conditioned SplitScale HeightAdaptiveKernel HeightAdaptiveOrder
open HeightAdaptiveDerivative NormedSpace Finset Filter
open scoped RealInnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t : ℝ}

def curve (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (t : ℝ) :=
  ⟪field p q (x+t • e),e⟫

def series (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (k : ℕ) (t : ℝ) :=
  ∑ i, q i * term k e (x+t • e-p i)

theorem start (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (t : ℝ) :
    curve p q x e t = -series p q x e 1 t := by
  simp only [curve,field,weight,series,first,sum_inner,real_inner_smul_left,dist_eq_norm,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem differentiate (off : ∀ i, x + t • e ≠ p i) (unit : ‖e‖ = 1)
    (q : Fin n → ℝ) (k : ℕ) :
    HasDerivAt (series p q x e k) (((k:ℝ)+1)*series p q x e (k+1) t) t := by
  have dx (i : Fin n) : HasDerivAt (fun s => x + s • e - p i) e t := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' t).smul_const e).const_add x).sub_const (p i))
  unfold series
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((derivative (dx i) (sub_ne_zero.mpr (off i)) unit k).const_mul _).congr_deriv
    (by ring)

theorem formula (off : ∀ i, x + t • e ≠ p i) (unit : ‖e‖ = 1)
    (q : Fin n → ℝ) (k : ℕ) :
    iteratedDeriv k (curve p q x e) t =
      -((k+1).factorial : ℝ)*series p q x e (k+1) t := by
  induction k generalizing t with
  | zero => simp [start]
  | succ k ih =>
    have safe : ∀ᶠ s in 𝓝 t, ∀ i, x + s • e ≠ p i := by
      apply eventually_all.mpr
      intro i
      exact (show ContinuousAt (fun s : ℝ => x + s • e) t by fun_prop).eventually_ne (off i)
    have eq : iteratedDeriv k (curve p q x e) =ᶠ[𝓝 t]
        fun s => -((k+1).factorial : ℝ)*series p q x e (k+1) s :=
      safe.mono fun _ hs => ih hs
    have d := ((differentiate off unit q (k+1)).const_mul _).congr_of_eventuallyEq eq
    rw [iteratedDeriv_succ,d.deriv,Nat.factorial_succ (k+1)]
    push_cast
    ring

variable [NeZero n]

theorem weighted (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (d : ℕ) (e : Space) :
    gap p x ^ d * series p q x e (d+2) 0 = response p q x (HeightAdaptiveOrder.kernel d e) := by
  simp only [series,response,zero_smul,add_zero,term,HeightAdaptiveOrder.kernel,mul_sum,
    NormedSpace.normalize,real_inner_smul_left,inv_mul_eq_div,dist_eq_norm]
  apply sum_congr rfl
  intro i _
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  simp only [pow_succ,div_pow]
  field_simp

theorem identity (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (q : Fin n → ℝ) (d : ℕ) :
    gap p x ^ d * iteratedDeriv (d+1) (curve p q x e) 0 =
      -((d+2).factorial : ℝ) * response p q x (HeightAdaptiveOrder.kernel d e) := by
  rw [formula (t := 0) (by simpa only [zero_smul,add_zero] using off) unit,
    ← weighted off q d e]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveAxial
