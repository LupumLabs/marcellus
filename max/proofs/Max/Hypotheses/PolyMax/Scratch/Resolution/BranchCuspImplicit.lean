import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspSmooth

/-! # First and second derivatives of the implicit axial lift

Differentiate the field and height identities on the open target. The
second derivative of the reduced scalar field is the directional second
field derivative paired with the velocity. The acceleration term drops
out by symmetry, even when the derivative along the weak axis is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspImplicit

open Electrostatics BranchChartLine BranchCuspSmooth Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t : ℝ}

/-- First spatial derivative of the field. -/
def J (p : Fin n → Space) (q : Fin n → ℝ) := fderiv ℝ (field p q)

/-- Second spatial derivative of the field. -/
def H (p : Fin n → Space) (q : Fin n → ℝ) := fderiv ℝ (J p q)

/-- Third spatial derivative of the field. -/
def T (p : Fin n → Space) (q : Fin n → ℝ) := fderiv ℝ (H p q)

variable [NeZero n] (c : Param p q x e L M)

/-- Velocity with respect to signed axial height. -/
def vel := deriv (path c)

/-- Acceleration with respect to signed axial height. -/
def acc := deriv (vel c)

theorem velocity (ht : t • e ∈ c.P.target) : HasDerivAt (path c) (vel c t) t :=
  (smooth c ht).differentiableAt.hasDerivAt

theorem acceleration (ht : t • e ∈ c.P.target) : HasDerivAt (vel c) (acc c t) t :=
  (smooth c ht).deriv.differentiableAt.hasDerivAt

theorem forward (ht : t • e ∈ c.P.target) : ⟪e,vel c t⟫ = 1 := by
  have d := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t ((velocity c ht).sub_const x)
  exact d.unique ((hasDerivAt_id' t).congr_of_eventuallyEq
    ((open_target c ht).mono fun _ h => axial c h))

theorem orthogonal (ht : t • e ∈ c.P.target) : ⟪e,acc c t⟫ = 0 := by
  have d := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (acceleration c ht)
  exact d.unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    ((open_target c ht).mono fun _ h => forward c h))

theorem first (ht : t • e ∈ c.P.target) :
    J p q (path c t) (vel c t) = deriv (residual c) t • e := by
  have d := (analyticAt_field (away c ht) q).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (velocity c ht)
  have r := (scalar c ht).differentiableAt.hasDerivAt.smul_const e
  exact d.unique (r.congr_of_eventuallyEq ((open_target c ht).mono fun _ h => lifted c h))

theorem second (ht : t • e ∈ c.P.target) :
    H p q (path c t) (vel c t) (vel c t) + J p q (path c t) (acc c t) =
      deriv (deriv (residual c)) t • e := by
  have d := ((analyticAt_field (away c ht) q).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (velocity c ht)).clm_apply (acceleration c ht)
  have r := (scalar c ht).deriv.differentiableAt.hasDerivAt.smul_const e
  exact d.unique (r.congr_of_eventuallyEq ((open_target c ht).mono fun _ h => first c h))

theorem reduced (ht : t • e ∈ c.P.target) :
    deriv (deriv (residual c)) t =
      ⟪vel c t,H p q (path c t) (vel c t) (vel c t)⟫ := by
  have cross : ⟪vel c t,J p q (path c t) (acc c t)⟫ = 0 := by
    rw [J,← symmetric_fderiv_field (away c ht) q]
    change ⟪J p q (path c t) (vel c t),acc c t⟫ = 0
    rw [first c ht,real_inner_smul_left,orthogonal c ht,mul_zero]
  have h := congrArg (fun z => ⟪vel c t,z⟫) (second c ht)
  simp only [inner_add_right,cross,add_zero,real_inner_smul_right] at h
  rw [real_inner_comm e (vel c t),forward c ht,mul_one] at h
  exact h.symm

theorem linear_vel (ht : t • e ∈ c.P.target) : linear c (path c t) (vel c t) = e := by
  change ⟪e,vel c t⟫ • e + c.B (J p q (path c t) (vel c t)) = e
  rw [forward c ht,one_smul,first c ht,map_smul,c.inv.zero,smul_zero,add_zero]

theorem linear_acc (ht : t • e ∈ c.P.target) : linear c (path c t) (acc c t) =
    -c.B (H p q (path c t) (vel c t) (vel c t)) := by
  change ⟪e,acc c t⟫ • e + c.B (J p q (path c t) (acc c t)) = _
  rw [orthogonal c ht,zero_smul,zero_add,eq_neg_iff_add_eq_zero,add_comm,← map_add,
    second c ht,map_smul,c.inv.zero,smul_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspImplicit
