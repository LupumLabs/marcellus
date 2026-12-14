import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Streams
import Navier.HangingFaceFlux.RepairContract.TargetGap.Fields

/-! Change of variables in the actual cell L² energies of the four reflections. -/

open MeasureTheory Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
open FrozenTrace (Square)
noncomputable section

def axisSign (a : Option ℝ) : ℝ := a.elim 1 (fun _ => -1)

private theorem axis_deriv (a : Option ℝ) (π : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun z => axis a (π z)) (axisSign a • π) z := by
  cases a with
  | none => simpa [axis,axisSign] using π.hasFDerivAt (x := z)
  | some d => simpa [axis,axisSign] using (π.hasFDerivAt (x := z)).const_sub d

theorem chart_isometry (a b : Option ℝ) : Isometry (chart a b) := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  cases a <;> cases b <;> simp [Complex.sq_norm,Complex.normSq_apply,chart,axis] <;> ring

/-- Reflection in x reverses the second curl component and reflection in y reverses
the first. The underlying scalar stream is composed without an extra sign. -/
theorem reflected_rot (u : Stream) (a b : Option ℝ) (z : ℂ) :
    rot (reflect u a b) z =
      ⟨axisSign b * (rot u (chart a b z)).re,axisSign a * (rot u (chart a b z)).im⟩ := by
  have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((axis_deriv a Complex.reCLM z).prodMk (axis_deriv b Complex.imCLM z))
  change HasFDerivAt (chart a b) _ z at hd
  have h := ((stream_smooth u).differentiable one_ne_zero (chart a b z)).hasFDerivAt.comp z hd
  change HasFDerivAt (reflect u a b).val _ z at h
  have y : Complex.equivRealProdCLM.symm (0,1) = Complex.I := rfl
  have x : Complex.equivRealProdCLM.symm (1,0) = 1 := rfl
  have ny : Complex.equivRealProdCLM.symm (0,-1) = -Complex.I := by apply Complex.ext <;> norm_num
  have nx : Complex.equivRealProdCLM.symm (-1,0) = -1 := by apply Complex.ext <;> norm_num
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [rot,h.fderiv,axisSign,ContinuousLinearMap.comp_apply,x,y,nx,ny]

theorem reflected_density (u : Stream) (a b : Option ℝ) (z : ℂ) :
    ‖rot (reflect u a b) z‖^2 = ‖rot u (chart a b z)‖^2 := by
  rw [reflected_rot]
  cases a <;> cases b <;> simp [axisSign,Complex.sq_norm,Complex.normSq_apply]

private def rect (f : ℂ → ℝ) (x X y Y : ℝ) : ℝ :=
  ∫ t in y..Y, ∫ s in x..X, f ⟨s,t⟩

private theorem integral_rect (K : Square) (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ z in K.cell, f z) = rect f K.left K.right K.bottom K.top := by
  let g := fun p : ℝ × ℝ => f ⟨p.1,p.2⟩
  have hg : Continuous g := hf.comp Complex.equivRealProdCLM.symm.continuous
  have hx : K.left ≤ K.right := by unfold Square.right; linarith [K.side_pos]
  have hy : K.bottom ≤ K.top := by unfold Square.top; linarith [K.side_pos]
  rw [Square.cell,RectGrid.integral_reProdIm_eq_prod,rect,intervalIntegral.integral_of_le hy]
  simp_rw [intervalIntegral.integral_of_le hx]
  change (∫ xy in _ ×ˢ _, g xy ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm g (by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

private def lower (a : Option ℝ) (l h : ℝ) : ℝ := a.elim l (· - h)
private def upper (a : Option ℝ) (l h : ℝ) : ℝ := a.elim h (· - l)

private theorem rect_chart (f : ℂ → ℝ) (a b : Option ℝ) (x X y Y : ℝ) :
    rect (f ∘ chart a b) x X y Y =
    rect f (lower a x X) (upper a x X) (lower b y Y) (upper b y Y) := by
  have hx (t : ℝ) : (∫ s in x..X, f ⟨axis a s,t⟩) =
      ∫ s in lower a x X..upper a x X, f ⟨s,t⟩ := by
    cases a with
    | none => rfl
    | some d => exact intervalIntegral.integral_comp_sub_left (fun s => f ⟨s,t⟩) d
  unfold rect
  change (∫ t in y..Y, ∫ s in x..X, f ⟨axis a s,axis b t⟩) = _
  simp_rw [hx]
  cases b with
  | none => rfl
  | some d =>
    exact intervalIntegral.integral_comp_sub_left (fun t => ∫ s in lower a x X..upper a x X, f ⟨s,t⟩) d

private def density (u : Stream) (z : ℂ) := ‖rot u z‖^2

private theorem base (c : Cell) (u : Stream) : ‖fieldCell c u‖^2 =
    rect (density u) (square c).left (square c).right (square c).bottom (square c).top :=
  (cell_energy c u).trans (integral_rect _ _ ((rot_continuous u).norm.pow 2))

private theorem mirrored (c : Cell) (u : Stream) (a b : Option ℝ) : ‖fieldCell c (reflect u a b)‖^2 =
    rect (density u) (lower a (square c).left (square c).right) (upper a (square c).left (square c).right)
      (lower b (square c).bottom (square c).top) (upper b (square c).bottom (square c).top) := by
  rw [base (u := reflect u a b)]
  have h : density (reflect u a b) = density u ∘ chart a b := funext (reflected_density u a b)
  rw [h,rect_chart]

private theorem quarter_sum (u : Stream) :
    rect (density u) 0 1 0 1 =
    rect (density u) 0 (1/2) 0 (1/2) + rect (density u) 0 (1/2) (1/2) 1 +
    rect (density u) (1/2) 1 0 (1/2) + rect (density u) (1/2) 1 (1/2) 1 := by
  have hc : Continuous (density u) := (rot_continuous u).norm.pow 2
  have h := TargetGap.integral_square_sum hc
  simp only [integral_rect _ _ hc,Fintype.sum_prod_type,Fin.sum_univ_two] at h
  norm_num [TargetGap.unitSquare,TargetGap.box,TargetGap.lo,Square.right,Square.top] at h
  linarith only [h]

/-- The physical squared norm on all remaining cells, with exact multiplicity in the
fixed order C, LL, LR, UR, UL. The first comparison is one reflected full square
restricted to four children. The three copies in the second comparison have equal area. -/
theorem extend_energy (i : Fin 4) (u : Stream) :
    ‖tail i.succ (field (extend i u))‖^2 =
      reflectionMultiplicity i * ‖fieldCell i.castSucc u‖^2 := by
  have five (f : Cell → ℝ) : ∑ c, f c = f 0+(f 1+(f 2+(f 3+f 4))) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl
  rw [base i.castSucc u,PiLp.norm_sq_eq_of_L2,five]
  fin_cases i <;> dsimp [tail,field_apply,extend,reflectionMultiplicity]
  all_goals simp only [map_zero,norm_zero,zero_pow two_ne_zero,add_zero,zero_add,one_mul,mirrored]
  all_goals dsimp [square,Square.right,Square.top,lower,upper]
  all_goals norm_num
  all_goals linarith only [quarter_sum u]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
