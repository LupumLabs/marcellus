import Navier.Semantics.FreeSurfaceSurfaceActiveWork

/-! Absolute affine velocity and exactly integrated quadratic height histories.
Restriction translates the same polynomial and retains the original rate; it
does not recompute a projected rate at the new left endpoint. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveHistory
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments FreeSurfaceSurfaceActiveWork
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def normalCoefficients (a : Coeff) : Height := ![a 4,a 5]

structure History where
  anchor : ℝ
  initial : Coeff
  rate : Coeff
  initialHeight : Height

def velocityAt (h : History) (t : ℝ) (i : Fin 6) : ℝ := h.initial i+(t-h.anchor)*h.rate i
def heightAt (h : History) (t : ℝ) (j : Fin 2) : ℝ :=
  h.initialHeight j+(t-h.anchor)*normalCoefficients h.initial j+
    (t-h.anchor)^2/2*normalCoefficients h.rate j
def restrict (h : History) (s : ℝ) : History :=
  ⟨s,velocityAt h s,h.rate,heightAt h s⟩
def projected (anchor : ℝ) (a : Coeff) (z n : Height) (s : Shear) : History :=
  ⟨anchor,a,linearRate a z n s,z⟩

theorem at_anchor (h : History) : velocityAt h h.anchor=h.initial := by
  funext i
  simp [velocityAt]
theorem heightAt_anchor (h : History) : heightAt h h.anchor=h.initialHeight := by
  funext j
  simp [heightAt]
theorem restrict_rate (h : History) (s : ℝ) : (restrict h s).rate=h.rate := rfl
theorem restrict_at (h : History) (s t : ℝ) : velocityAt (restrict h s) t=velocityAt h t := by
  funext i
  simp only [velocityAt,restrict]
  ring
theorem restrict_heightAt (h : History) (s t : ℝ) : heightAt (restrict h s) t=heightAt h t := by
  funext j
  fin_cases j <;> simp [heightAt,restrict,normalCoefficients,velocityAt] <;> ring

theorem at_derivative (h : History) (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun r => velocityAt h r i) (h.rate i) t := by
  convert! (hasDerivAt_const t (h.initial i)).add
    (((hasDerivAt_id t).sub_const h.anchor).mul_const (h.rate i)) using 1
  simp

theorem heightAt_derivative (h : History) (t : ℝ) (j : Fin 2) :
    HasDerivAt (fun r => heightAt h r j) (normalCoefficients (velocityAt h t) j) t := by
  have affine := (hasDerivAt_id t).sub_const h.anchor
  convert! ((hasDerivAt_const t (h.initialHeight j)).add
    (affine.mul_const (normalCoefficients h.initial j))).add
      (((affine.pow 2).div_const 2).mul_const (normalCoefficients h.rate j)) using 1
  fin_cases j <;> simp [normalCoefficients,velocityAt]

theorem exact_reference_kinematics (h : History) (t x y : ℝ) :
    HasDerivAt (fun r => height (heightAt h r) x y) (topNormal (velocityAt h t) x y) t := by
  convert! ((heightAt_derivative h t 0).mul_const (Real.cos x)).add
    ((heightAt_derivative h t 1).mul_const (Real.cos (2*y))) using 1

theorem restoring_exchange (h : History) (t : ℝ) :
    HasDerivAt (fun r => potential (heightAt h r))
      (restoringWork (heightAt h t) (velocityAt h t)) t := by
  convert! (((heightAt_derivative h t 0).pow 2).div_const 2).add
    ((((heightAt_derivative h t 1).pow 2).const_mul 5).div_const 4) using 1
  simp [normalCoefficients,restoringWork]
  ring

theorem projected_initial_equation (anchor : ℝ) (a b : Coeff) (z n : Height) (s : Shear) :
    mass (projected anchor a z n s).rate b+stiffness a b+restoringWork z b=work n s b :=
  projected_linear_equation a b z n s

def unitNormal : Height := fun _ => 1
def unitShear : Shear := fun _ => 1
def mixedFromRest : History := projected 0 0 0 unitNormal unitShear

theorem mixedFromRest_rate (i : Fin 6) : mixedFromRest.rate i=
    if i=0 then 3 else if i=1 then 3 else if i=2 then 3 else
      if i=3 then -210/317 else if i=4 then 225/317 else 15/8 := by
  have same := congrFun (from_rest_rates unitNormal unitShear) i
  simpa [mixedFromRest,projected,unitNormal,unitShear] using same

theorem mixedFromRest_heights (t : ℝ) :
    heightAt mixedFromRest t=![225*t^2/634,15*t^2/16] := by
  have initial : mixedFromRest.initial=0 := rfl
  have initialHeight : mixedFromRest.initialHeight=0 := rfl
  have anchor : mixedFromRest.anchor=0 := rfl
  have first : mixedFromRest.rate 4=225/317 := by
    rw [mixedFromRest_rate]
    norm_num [Fin.ext_iff]
  have second : mixedFromRest.rate 5=15/8 := by
    rw [mixedFromRest_rate]
    norm_num [Fin.ext_iff]
  funext j
  fin_cases j <;>
    norm_num [heightAt,initial,initialHeight,anchor,normalCoefficients,first,second] <;> ring

theorem mixedFromRest_both_heights_positive {t : ℝ} (positive : 0<t) :
    0<heightAt mixedFromRest t 0 ∧ 0<heightAt mixedFromRest t 1 := by
  rw [mixedFromRest_heights]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor <;> positivity

end
end Navier.Semantics.FreeSurfaceSurfaceActiveHistory
