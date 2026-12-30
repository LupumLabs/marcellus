import Max.Hypotheses.PolyMax.Projective.Derivative

/-! # Smooth dependence on the nodes, coefficients and exponents -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d : Fin n → ℝ} {y : Fin b → ℂ}

theorem noPole_open (d : Fin n → ℝ) : IsOpen {y : Fin b → ℂ | NoPole d y} := by
  simp only [NoPole,setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact isOpen_ne_fun (by unfold form; fun_prop) continuous_const

theorem smooth_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : E → Fin n → ℝ} {R : E → Fin b → ℝ} {Y : E → Fin b → ℂ}
    {x : E} {k : WithTop ℕ∞}
    (dd : ContDiffAt ℝ k D x) (dc : ContDiffAt ℝ k C x)
    (dr : ContDiffAt ℝ k R x) (dy : ContDiffAt ℝ k Y x)
    (hn : NoPole (D x) (Y x)) :
    ContDiffAt ℝ k (fun t => system (D t) (C t) (R t) (Y t)) x := by
  have linear (i : Fin b) (j : Fin n) :
      ContDiffAt ℝ k (fun t => form (D t j) (Y t i)) x := by
    exact contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp dd j)).mul
        (contDiffAt_pi.mp dy i))
  have pow (i : Fin b) (j : Fin n) :
      ContDiffAt ℝ k (fun t => factor (D t j) (R t i) (Y t i)) x :=
    ((linear i j).norm_sq ℝ).rpow (by fun_prop)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn i j)))
  have w (j : Fin n) : ContDiffAt ℝ k (fun t => weights (D t) (C t) (R t) (Y t) j) x := by
    unfold weights
    exact (contDiffAt_pi.mp dc j).mul (contDiffAt_prod fun i _ => pow i j)
  apply contDiffAt_pi.mpr
  intro i
  unfold system row
  simp only [div_eq_mul_inv]
  exact ContDiffAt.sum fun j _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x (w j)).mul ((linear i j).inv (hn i j))

theorem smooth (c : Fin n → ℝ) (r : Fin b → ℝ) (hn : NoPole d y) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (system d c r) y :=
  smooth_family (D := fun _ => d) (C := fun _ => c) (R := fun _ => r) (Y := id)
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hn

theorem jacobian_apply {c : Fin n → ℝ} {r : Fin b → ℝ} (hn : NoPole d y)
    (root : system d c r y = 0) (v : Fin b → ℂ) (i : Fin b) :
    fderiv ℝ (system d c r) y v i =
      slope d (weights d c r y) y i * (v i + interaction r y v i) := by
  have line : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have h := ((smooth c r hn (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have atZero : HasFDerivAt (system d c r) (fderiv ℝ (system d c r) y)
      (y + (0:ℝ) • v) := by simpa using h
  exact congrFun ((HasFDerivAt.comp_hasDerivAt (l := system d c r) (f := fun t : ℝ => y + t • v)
    0 atZero line).unique (derivative hn root v)) i

end
end Max.Hypotheses.PolyMax.Projective
