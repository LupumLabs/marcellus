import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! Exact L² change on each pair of old fine neighbors, including the area factor. -/

open MeasureTheory Set
namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open FrozenTrace (Square)
noncomputable section

def Faces.difference (a b : Faces) : Faces :=
  ⟨a.west-b.west,a.east-b.east,a.south-b.south,a.north-b.north⟩

def Faces.meanSq (a : Faces) : ℝ :=
  (a.west^2+a.west*a.east+a.east^2 + a.south^2+a.south*a.north+a.north^2)/3

private def affineValue (a b l h x : ℝ) : ℝ := a+(b-a)*((x-l)/h)

private theorem affine_sq (a b l h : ℝ) (hh : h ≠ 0) :
    (∫ x in l..l+h, (affineValue a b l h x)^2) = h*(a^2+a*b+b^2)/3 := by
  let t (x : ℝ) := (x-l)/h
  let F (x : ℝ) := h*(a^2*t x + a*(b-a)*(t x)^2 + (b-a)^2*(t x)^3/3)
  have hd (x : ℝ) : HasDerivAt F ((affineValue a b l h x)^2) x := by
    have ht : HasDerivAt t (1/h) x := (hasDerivAt_id x |>.sub_const l).div_const h
    have d := (((ht.const_mul (a^2)).add ((ht.pow 2).const_mul (a*(b-a)))).add
      (((ht.pow 3).const_mul ((b-a)^2)).div_const 3)).const_mul h
    apply d.congr_deriv
    dsimp [affineValue,t]
    field_simp
    ring
  have hc : Continuous (fun x => (affineValue a b l h x)^2) := by unfold affineValue; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  dsimp [F,t]
  simp [hh]
  ring

/-- The exact physical squared norm of the field reconstructed from the four face values. -/
theorem Faces.integral_sq (a : Faces) (K : Square) :
    (∫ z in K.cell, ‖a.onSquare K z‖^2) = K.side^2 * a.meanSq := by
  let g (x : ℝ) := (affineValue a.west a.east K.left K.side x)^2
  let h (y : ℝ) := (affineValue a.south a.north K.bottom K.side y)^2
  have hg : Continuous g := by unfold g affineValue; fun_prop
  have hh : Continuous h := by unfold h affineValue; fun_prop
  have he (z : ℂ) : ‖a.onSquare K z‖^2 = g z.re*1 + 1*h z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval,g,h,affineValue,pow_two]
  simp_rw [he]
  rw [integral_add (f := fun z : ℂ => g z.re*1) (g := fun z : ℂ => 1*h z.im) (K.integrable_cell ((hg.comp Complex.continuous_re).mul
    continuous_const).continuousOn) (K.integrable_cell (continuous_const.mul
      (hh.comp Complex.continuous_im)).continuousOn),
    K.integral_separated g (fun _ => 1), K.integral_separated (fun _ => 1) h]
  simp [g,h,Square.right,Square.top,affine_sq _ _ _ _ K.side_pos.ne',Faces.meanSq]
  ring

private theorem onSquare_difference (a b : Faces) (K : Square) (z : ℂ) :
    a.onSquare K z - b.onSquare K z = (a.difference b).onSquare K z := by
  apply Complex.ext <;> dsimp [Faces.onSquare,Faces.difference,Faces.parent,PhysicalRT0.ParentRT0.eval] <;>
    ring

theorem Faces.difference_integral (a b : Faces) (K : Square) :
    (∫ z in K.cell, ‖a.onSquare K z-b.onSquare K z‖^2) = K.side^2 * (a.difference b).meanSq := by
  simp_rw [onSquare_difference]
  exact Faces.integral_sq _ _

theorem Side.global_difference_mass (s : Side) (a b : Faces) :
    ((s.globalFaces a).difference (s.globalFaces b)).meanSq = (a.difference b).meanSq := by
  cases s <;> dsimp [Side.globalFaces,Faces.difference,Faces.meanSq] <;> ring

namespace NeighborPair

def changeSq (p t : NeighborPair) (s : Side) : ℝ :=
  (∫ z in (s.square 0).cell,
    ‖(s.globalFaces t.lower).onSquare (s.square 0) z -
      (s.globalFaces p.lower).onSquare (s.square 0) z‖^2) +
  (∫ z in (s.square 1).cell,
    ‖(s.globalFaces t.upper).onSquare (s.square 1) z -
      (s.globalFaces p.upper).onSquare (s.square 1) z‖^2)

/-- Each of the two squares has area 1/4. The exact total cost of transferring the flux
defect across the shared face is δ²/3 on every side of the normalized parent. -/
theorem project_changeSq (p : NeighborPair) (s : Side) : p.changeSq p.project s = p.delta^2/3 := by
  have h (i : Fin 2) : (s.square i).side = 1/2 := by cases s <;> rfl
  simp only [changeSq,Faces.difference_integral,s.global_difference_mass,h]
  dsimp [Faces.difference,Faces.meanSq,project,mean,delta]
  ring

end NeighborPair
end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
