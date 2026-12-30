import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProduct
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePower

/-! # The signed scalar response at the first unresolved order

At height scale R let W be the degree d+1 coefficient in the
transverse restriction. Multiplying the reduced order 2d+1 by R
gives the same straight response less (d+1)⟪W,B W⟫. The correction
can have either sign and may itself vanish in an isotropic direction
of the inverse. There is no division by the axial eigenvalue.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendResponse

open BranchChartLine BranchBendForce BranchBendOrder BranchBendNewton
open HeightAdaptiveAxial HeightAdaptivePower
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} (C : Param p q x e L M)

def sideways (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (R : ℝ) (k : ℕ) :=
  (R^k / (k.factorial:ℝ)) • iteratedDeriv k (transverse p q x e) 0

def response (R : ℝ) (d : ℕ) :=
  let w := sideways p q x e R (d+1)
  R * coefficient p q x R (2*d+1) e - ((d:ℝ)+1) * ⟪w,C.B w⟫

theorem derivative (low : Quiet (transverse p q x e) (d+1)) :
    iteratedDeriv (2*d+1) (residual C) 0 =
      iteratedDeriv (2*d+1) (curve p q x e) 0 -
      ((2*d+1).choose d:ℝ) * ⟪iteratedDeriv (d+1) (transverse p q x e) 0,
        C.B (iteratedDeriv (d+1) (transverse p q x e) 0)⟫ := by
  have an := smooth C.root.1 q e
  have a : ContDiffAt ℝ ω (deriv (transverse p q x e)) 0 := an.deriv.contDiffAt
  have b : ContDiffAt ℝ ω (fun t => C.B (transverse p q x e t)) 0 :=
    C.B.contDiff.contDiffAt.comp 0 an.contDiffAt
  rw [BranchBendCorrected.transfer C low le_rfl]
  change iteratedDeriv (2*d+1) (curve p q x e -
    fun t => ⟪deriv (transverse p q x e) t,C.B (transverse p q x e t)⟫) 0 = _
  rw [iteratedDeriv_sub (scalar C.root.1 q e).contDiffAt (a.inner ℝ b).analyticAt.contDiffAt,
    BranchBendProduct.leading C.B an low]

private theorem scale (R : ℝ) (d : ℕ) :
    R * (R^(2*d+1) / ((2*d+1).factorial:ℝ)) * ((2*d+1).choose d:ℝ) =
      ((d:ℝ)+1) * (R^(d+1) / ((d+1).factorial:ℝ))^2 := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2*d+1 by omega)
  rw [show 2*d+1-d = d+1 by omega] at eq
  have h : ((2*d+1).choose d:ℝ) * (d.factorial:ℝ) * ((d+1).factorial:ℝ) =
      ((2*d+1).factorial:ℝ) := by exact_mod_cast eq
  have aux : ((2*d+1).choose d:ℝ) / ((2*d+1).factorial:ℝ) =
      ((d:ℝ)+1) / ((d+1).factorial:ℝ)^2 := by
    rw [div_eq_div_iff (by positivity) (by positivity),← h,Nat.factorial_succ d]
    push_cast
    ring
  calc
    _ = R^((d+1)*2) * (((2*d+1).choose d:ℝ) / ((2*d+1).factorial:ℝ)) := by
      rw [show (d+1)*2 = 2*d+1+1 by omega,pow_succ _ (2*d+1)]
      ring
    _ = _ := by rw [aux,pow_mul,div_pow]; ring

theorem measured (low : Quiet (transverse p q x e) (d+1)) (R : ℝ) :
    R * (R^(2*d+1) / ((2*d+1).factorial:ℝ) * iteratedDeriv (2*d+1) (residual C) 0) =
      response C R d := by
  rw [derivative C low,response,coefficient]
  dsimp only [sideways]
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  linear_combination -⟪iteratedDeriv (d+1) (transverse p q x e) 0,
    C.B (iteratedDeriv (d+1) (transverse p q x e) 0)⟫ * scale R d

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendResponse
