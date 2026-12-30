import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSix
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # A twice differentiable parametrization with prescribed unit tangent

Use the coordinate in a unit spatial kernel direction as the curve
parameter. Surjectivity in strength and position is enough to cover
all nearby solutions by this chart. Its strength derivative vanishes
and its spatial derivative is the chosen vector with its original sign.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldParameter

open Filter Topology ContinuousLinearMap

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

abbrev X := ℝ × Space

structure Chart (F : X → Space) (z : X) (v : Space) (A : X →L[ℝ] ℝ)
    (γ : ℝ → X) : Prop where
  back : ∀ᶠ y in 𝓝 z, F y = 0 → γ (A y) = y
  center : γ (A z) = z
  smooth : ContDiffAt ℝ 2 γ (A z)
  speed : HasDerivAt γ ((0:ℝ),v) (A z)
  branch : ∀ᶠ r in 𝓝 (A z), A (γ r) = r ∧ F (γ r) = 0

theorem curve {F : X → Space} {z : X} {v : Space} (sm : ContDiffAt ℝ 2 F z)
    (zero : F z = 0) (onto : Function.Surjective (fderiv ℝ F z))
    (one : ‖v‖^2 = 1) (ker : fderiv ℝ F z (0,v) = 0) :
    ∃ A γ, Chart F z v A γ := by
  let A := (innerSL ℝ v).comp (snd ℝ ℝ Space)
  let G (y : X) := (A y,F y)
  let T := A.prod (fderiv ℝ F z)
  have unit : T (0,v) = (1,0) := by
    change (⟪v,v⟫,fderiv ℝ F z (0,v)) = _
    rw [real_inner_self_eq_norm_sq,one,ker]
  have surj : Function.Surjective T.toLinearMap := by
    rintro ⟨s,y⟩
    obtain ⟨u,hu⟩ := onto y
    refine ⟨u + (s-A u) • ((0:ℝ),v),?_⟩
    change T _ = _
    rw [map_add,map_smul,unit]
    change (A u,fderiv ℝ F z u) + _ = _
    simp [hu]
  have inj := (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mpr surj
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have cd : ContDiffAt ℝ 2 G z := A.contDiff.contDiffAt.prodMk sm
  have h : HasFDerivAt G (e : X →L[ℝ] X) z :=
    A.hasFDerivAt.prodMk (sm.differentiableAt (by norm_num)).hasFDerivAt
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let J := cd.localInverse h nz
  have strict := cd.hasStrictFDerivAt' h nz
  let γ := fun r : ℝ => J (r,0)
  have left : ∀ᶠ y in 𝓝 z, F y = 0 → γ (A y) = y := by
    filter_upwards [strict.eventually_left_inverse] with y hy eq
    change J (A y,0) = y
    rw [← eq]
    exact hy
  have base := left.self_of_nhds zero
  have center : G z = (A z,0) := Prod.ext rfl zero
  have sectionSmooth : ContDiffAt ℝ 2 J (A z,0) := center ▸ cd.to_localInverse h nz
  have smooth : ContDiffAt ℝ 2 γ (A z) :=
    sectionSmooth.comp (f := fun r : ℝ => (r,(0:Space))) (A z)
      (contDiffAt_id.prodMk contDiffAt_const)
  have slice : HasDerivAt (fun r : ℝ => (r,(0:Space))) (1,0) (A z) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have near : Tendsto (fun r : ℝ => (r,(0:Space))) (𝓝 (A z)) (𝓝 (G z)) :=
    center.symm ▸ slice.continuousAt.tendsto
  have eq : G ∘ γ =ᶠ[𝓝 (A z)] fun r : ℝ => (r,(0:Space)) :=
    near.eventually strict.eventually_right_inverse
  have slope := (smooth.differentiableAt nz).hasDerivAt
  have atBase : HasFDerivAt G (e : X →L[ℝ] X) (γ (A z)) := base.symm ▸ h
  have val : T (deriv γ (A z)) = (1,0) :=
    (atBase.comp_hasDerivAt _ slope).unique (slice.congr_of_eventuallyEq eq)
  have speed : deriv γ (A z) = ((0:ℝ),v) := inj (val.trans unit.symm)
  rw [speed] at slope
  exact ⟨A,γ,left,base,smooth,slope,eq.mono fun _ k =>
    ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldParameter
