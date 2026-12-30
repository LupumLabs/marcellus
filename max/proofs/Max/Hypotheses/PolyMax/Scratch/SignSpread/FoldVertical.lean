import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDemand
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldForce

/-! # Exact conversion of the determinant row to a fixed-strength derivative

The adjusted matrix equals D⁴ times the field Jacobian, so its
determinant carries D¹². At zero determinant the derivative of
this prefactor drops out. At the critical axis, variation of the
demanded strength drops out as well.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldVertical

open Electrostatics Challenge Folds FoldSection FoldScale FoldControl FoldDemand

set_option autoImplicit false
noncomputable section

open EventModel EventPhysical EventZeros Resolution.SplitScale Filter Topology

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x v : Space}

theorem scale (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    (mat p q i x).det = dist x (p i)^12 * moving p q i x := by
  rw [mat,matrix_eq off,Matrix.det_smul,Fintype.card_fin,moving,FoldDemand.det,r2]
  ring

variable [NeZero n]

theorem identity (z : Vanishing p q i x) (crit : Critical (height p q i x) x v) :
    fderiv ℝ (volume p q i x) 0 v = dist x (p i)^12 * gap p x *
      fderiv ℝ (FoldDemand.det p (adjusted p q i x)) x v := by
  have zero : (mat p q i x).det = 0 := z.2.2
  rw [scale z.1,mul_eq_zero,or_iff_right (pow_ne_zero _ (dist_ne_zero.mpr (z.1 i)))] at zero
  have eq : (fun y => (mat p q i y).det) =ᶠ[𝓝 x]
      fun y => dist y (p i)^12 * moving p q i y := by
    have off : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
      eventually_all.mpr fun j => continuousAt_id.eventually_ne (z.1 j)
    exact off.mono fun _ hy => scale hy q i
  obtain ⟨d,fixed⟩ := freeze crit
  have dh := (differentiableAt_id.dist ℝ (differentiableAt_const _) (z.1 i)).pow 12
  have h := (dh.hasFDerivAt.fun_mul d.hasFDerivAt).congr_of_eventuallyEq eq
  have at0 {f : Space → ℝ} {L : Space →L[ℝ] ℝ} (k : HasFDerivAt f L x) :
      HasFDerivAt f L (point p x 0) := by
    rwa [FoldNull.base]
  have route := (at0 h).comp 0 (FoldNull.diff p x)
  have same : fderiv ℝ (volume p q i x) 0 = _ := route.fderiv
  rw [same,zero,zero_smul,add_zero,ContinuousLinearMap.comp_apply,_root_.smul_apply,
    _root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,fixed]
  simp [mul_assoc]

def Change (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (δ : ℝ) :=
  δ * massAt p q i x ^ 3 ≤ gap p x * dist x (p i)^6 *
    |fderiv ℝ (FoldDemand.det p (adjusted p q i x)) x v|

theorem iff (z : Vanishing p q i x) (crit : Critical (height p q i x) x v) (δ : ℝ) :
    Change p q i x v δ ↔ δ * third p q i x ≤ |fderiv ℝ (volume p q i x) 0 v| := by
  have d := dist_pos.mpr (z.1 i)
  rw [identity z crit,abs_mul,abs_of_pos (show 0 < dist x (p i)^12 * gap p x from
    mul_pos (by positivity) (gap_pos z.1)),Change,third]
  conv => lhs; rw [← mul_le_mul_iff_right₀ (show 0 < dist x (p i)^6 by positivity)]
  ring_nf

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldVertical
