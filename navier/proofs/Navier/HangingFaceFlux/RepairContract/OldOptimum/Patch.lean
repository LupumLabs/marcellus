import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Parent
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Minima

/-! Coarsening the split square in physical RT₀. Traces use positive coordinate normals. -/

open InnerProductSpace Set

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open TargetGap (Field Scalar HasH1Gradient conformingGradients gradientField)
open FiniteComparison.SplitRT0 (cellDivergence horizontalComponent verticalComponent)

noncomputable section

/-- Physical normal values on the four entire sides of an axis-aligned square. -/
@[ext] structure Faces where
  west : ℝ
  east : ℝ
  south : ℝ
  north : ℝ

def Faces.parent (b : Faces) : ParentRT0 :=
  ⟨b.west, b.east-b.west, b.south, b.north-b.south⟩

def parentFaces (p : ParentRT0) : Faces :=
  ⟨p.xConst, p.xConst+p.xSlope, p.yConst, p.yConst+p.ySlope⟩

theorem parentFaces_parent (b : Faces) : parentFaces b.parent = b := by
  ext <;> simp [parentFaces, Faces.parent]

theorem parent_parentFaces (p : ParentRT0) : (parentFaces p).parent = p := by
  cases p
  simp [parentFaces, Faces.parent]

/-- Both half-edge restrictions are the same constant. The source is one old-cell constant. -/
def Faces.data (b : Faces) (f : ℝ) : Data :=
  ⟨fun _ => f, fun _ => b.west, fun _ => b.east, fun _ => b.south, fun _ => b.north⟩

def halfMean (a : Fin 2 → ℝ) : ℝ := (a 0 + a 1)/2

def averagedFaces (d : Data) : Faces :=
  ⟨halfMean d.west, halfMean d.east, halfMean d.south, halfMean d.north⟩

@[simp] theorem averaged_data (b : Faces) (f : ℝ) : averagedFaces (b.data f) = b := by
  ext <;> dsimp [averagedFaces, Faces.data, halfMean] <;> ring

/-- Sum the four physical cell balances with weight 1/4. Internal half-edges cancel. -/
theorem aggregate_balance {d : Data} {u : Coeff} (hu : Admits d u) :
    (d.source (0,0) + d.source (0,1) + d.source (1,0) + d.source (1,1))/4 =
    (averagedFaces d).east - (averagedFaces d).west +
      ((averagedFaces d).north - (averagedFaces d).south) := by
  have h00 := hu.source 0 0
  have h01 := hu.source 0 1
  have h10 := hu.source 1 0
  have h11 := hu.source 1 1
  have hx0 := hu.internalX 0
  have hx1 := hu.internalX 1
  have hy0 := hu.internalY 0
  have hy1 := hu.internalY 1
  have hw0 := hu.west 0
  have hw1 := hu.west 1
  have he0 := hu.east 0
  have he1 := hu.east 1
  have hs0 := hu.south 0
  have hs1 := hu.south 1
  have hn0 := hu.north 0
  have hn1 := hu.north 1
  dsimp [averagedFaces, halfMean]
  simp only [cellDivergence, horizontalComponent, verticalComponent, one_mul, neg_one_mul]
    at h00 h01 h10 h11 hx0 hx1 hy0 hy1 hw0 hw1 he0 he1 hs0 hs1 hn0 hn1
  linarith only [h00,h01,h10,h11,hx0,hx1,hy0,hy1,hw0,hw1,he0,he1,hs0,hs1,hn0,hn1]

theorem mean_parent_admits {d : Data} {u : Coeff} {f : ℝ} (hu : Admits d u)
    (hf : ∀ c, d.source c = f) :
    (averagedFaces d).parent.Admitted ((averagedFaces d).data f) := by
  have h := aggregate_balance hu
  simp only [hf] at h
  constructor
  · intro c
    change (averagedFaces d).east - _ + (_ - _) = f
    linarith only [h]
  · intro j; rfl
  · intro j; dsimp [Faces.parent, Faces.data]; ring
  · intro i; rfl
  · intro i; dsimp [Faces.parent, Faces.data]; ring

theorem coarsen_admits {b : Faces} {u : Coeff} {f : ℝ} (hu : Admits (b.data f) u) :
    b.parent.Admitted (b.data f) := by
  simpa only [averaged_data] using mean_parent_admits hu (f := f) (fun _ => rfl)

/-- Every coarse RT₀ field is an actual gradient of a single scalar quadratic. -/
def parentPotential (p : ParentRT0) (z : ℂ) : ℝ :=
  p.xConst*z.re + p.xSlope*z.re^2*(2:ℝ)⁻¹ + p.yConst*z.im + p.ySlope*z.im^2*(2:ℝ)⁻¹

theorem potential_smooth (p : ParentRT0) : ContDiff ℝ 1 (parentPotential p) := by
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  unfold parentPotential
  fun_prop

theorem potential_gradient (p : ParentRT0) (z : ℂ) :
    FrozenTrace.gradient (parentPotential p) z = p.eval z := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have d := (((dx.const_mul p.xConst).add (((dx.pow 2).const_mul p.xSlope).mul_const (2:ℝ)⁻¹)).add
    (dy.const_mul p.yConst)).add (((dy.pow 2).const_mul p.ySlope).mul_const (2:ℝ)⁻¹)
  change HasFDerivAt (parentPotential p) _ z at d
  apply Complex.ext <;> simp [FrozenTrace.gradient, d.fderiv, ParentRT0.eval, add_apply,
    smul_apply, smul_eq_mul] <;> ring

theorem parent_gradient (p : ParentRT0) :
    fluxField p.restrict ∈ conformingGradients := by
  have he : fluxPiece p.restrict = fun _ => FrozenTrace.gradient (parentPotential p) := by
    funext c z; rw [p.restriction_eq, potential_gradient]
  have eqf : fluxField p.restrict = gradientField (parentPotential p) (potential_smooth p) := by
    unfold fluxField gradientField
    congr 1
  exact eqf ▸ TargetGap.gradient_mem _ _

/-- The scalar-and-gradient H¹ graph projects continuously into the closed gradient space. -/
theorem h1_gradient_mem {v : Scalar} {q : Field} (h : HasH1Gradient v q) :
    q ∈ conformingGradients.topologicalClosure := by
  let s : Set (Scalar × Field) := {p | ∃ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u),
    p = (TargetGap.scalarField u hu.continuous, gradientField u hu)}
  have hs : MapsTo Prod.snd s (conformingGradients : Set Field) := by
    rintro _ ⟨u,hu,rfl⟩; exact TargetGap.gradient_mem u hu
  exact hs.closure continuous_snd h

/-- Exact difference with the same source and boundary is orthogonal to every H¹ gradient. -/
theorem residual_orthogonal {b : Faces} {f : ℝ} {u : Coeff}
    (hu : Admits (b.data f) u) :
    fluxField u - fluxField b.parent.restrict ∈ conformingGradients.topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  exact nested ((discrete_relative (b.parent.restriction_admits (coarsen_admits hu)) _).1 ⟨u,hu,rfl⟩)

/-- Coarsening improves the squared distance by exactly the squared norm of its supported
difference. This holds for every admitted fresh candidate with one whole-face trace. -/
theorem patch_pythagoras {b : Faces} {f : ℝ} {u : Coeff} {q : Field}
    (hu : Admits (b.data f) u) (hq : q ∈ conformingGradients.topologicalClosure) :
    ‖q-fluxField u‖^2 = ‖q-fluxField b.parent.restrict‖^2 +
      ‖fluxField b.parent.restrict-fluxField u‖^2 := by
  have hs := conformingGradients.le_topologicalClosure (parent_gradient b.parent)
  have hr := (conformingGradients.topologicalClosureᗮ).neg_mem (residual_orthogonal hu)
  rw [neg_sub] at hr
  simpa only [sub_add_sub_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.inner_right_of_mem_orthogonal (conformingGradients.topologicalClosure.sub_mem hq hs) hr)

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
