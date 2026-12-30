import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Equal-dimensional coordinates for a parametric zero set

At a submersion the kernel of the joint derivative has the dimension
of the parameter space. Use any coordinates on that kernel, paired with
the equation, as an inverse function chart.
-/

namespace Max.Hypotheses.PolyMax.Parametric

open Filter Topology ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : E × V → V} {z : E × V}

theorem joint_coordinates (smooth : ContDiffAt ℝ 1 F z)
    (onto : Function.Surjective (fderiv ℝ F z)) :
    ∃ (A : E × V →L[ℝ] E) (H : E × V → E × V),
      ∀ᶠ y in 𝓝 z, H (A y, F y) = y ∧ DifferentiableAt ℝ H (A y, F y) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ V
  let B := fderiv ℝ F z
  have hf : HasFDerivAt F B z := (smooth.differentiableAt one_ne_zero).hasFDerivAt
  let K := LinearMap.ker B.toLinearMap
  have dim : Module.finrank ℝ K = Module.finrank ℝ E := by
    have h := B.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,add_comm] at h
    exact Nat.add_right_cancel h
  let φ := LinearEquiv.ofFinrankEq K E dim
  obtain ⟨R,inv⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let A := (φ.toLinearMap.comp R).toContinuousLinearMap
  let G (y : E × V) := (A y, F y)
  let T := A.prod B
  have ker : LinearMap.ker T.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun y hy => ?_
    have h : y ∈ K := congrArg Prod.snd hy
    have eq : φ (R y) = 0 := congrArg Prod.fst hy
    have fixed : R y = ⟨y,h⟩ := LinearMap.congr_fun inv ⟨y,h⟩
    rw [fixed] at eq
    exact congrArg Subtype.val (φ.map_eq_zero_iff.mp eq)
  let e := ContinuousLinearEquiv.ofBijective T ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have cd : ContDiffAt ℝ 1 G z := A.contDiff.contDiffAt.prodMk smooth
  have hd : HasFDerivAt G (e : _ →L[ℝ] _) z := A.hasFDerivAt.prodMk hf
  let H := cd.localInverse hd one_ne_zero
  have ch : ContDiffAt ℝ 1 H (G z) := cd.to_localInverse hd one_ne_zero
  exact ⟨A, H, (cd.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse |>.and
    ((cd.continuousAt.eventually (ch.eventually (by simp))).mono fun _ h =>
      h.differentiableAt one_ne_zero)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem joint_surjective (smooth : ContDiffAt ℝ 1 F z)
    (onto : Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1)) :
    Function.Surjective (fderiv ℝ F z) := by
  have h : HasFDerivAt (fun t => F (t,z.2)) ((fderiv ℝ F z).comp (inl ℝ E V)) z.1 :=
    (smooth.differentiableAt one_ne_zero).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
  rw [h.fderiv] at onto
  exact fun w => by obtain ⟨t,ht⟩ := onto w; exact ⟨(t,0),ht⟩

theorem coordinates (smooth : ContDiffAt ℝ 1 F z)
    (onto : Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1)) :
    ∃ (A : E × V →L[ℝ] E) (H : E × V → E × V),
      ∀ᶠ y in 𝓝 z, H (A y, F y) = y ∧ DifferentiableAt ℝ H (A y, F y) :=
  joint_coordinates smooth (joint_surjective smooth onto)

def projection (H : E × V → E × V) (u : E) := (H (u,0)).1

omit [FiniteDimensional ℝ E] in
/-- On the zero slice, a vertical tangent produces a nonzero kernel
vector of the projection back to parameter space. -/
theorem spatial_regular {A : E × V →L[ℝ] E} {H : E × V → E × V}
    (diff : DifferentiableAt ℝ F z) (zero : F z = 0)
    (inverse : ∀ᶠ y in 𝓝 z, H (A y, F y) = y)
    (hd : DifferentiableAt ℝ H (A z, F z))
    (inj : Function.Injective (fderiv ℝ (projection H) (A z))) :
    Function.Bijective (fderiv ℝ (fun x => F (z.1,x)) z.2) := by
  let B := fderiv ℝ F z
  have dp : HasFDerivAt (fun x => F (z.1,x)) (B.comp (inr ℝ E V)) z.2 :=
    diff.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  rw [dp.fderiv]
  suffices h : LinearMap.ker (B.comp (inr ℝ E V)).toLinearMap = ⊥ from
    ⟨LinearMap.ker_eq_bot.mp h, LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp h)⟩
  refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
  change B (0,x) = 0 at hx
  have dg := A.hasFDerivAt.prodMk diff.hasFDerivAt
  have ider := (hd.hasFDerivAt.comp z dg).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq inverse)
  have eq : fderiv ℝ H (A z,F z) (A (0,x), B (0,x)) = (0,x) :=
    DFunLike.congr_fun ider (0,x)
  rw [hx, zero] at eq
  rw [zero] at hd
  have derH : HasFDerivAt (fun u => H (u,0))
      ((fderiv ℝ H (A z,0)).comp (inl ℝ E V)) (A z) :=
    hd.hasFDerivAt.comp (A z) (hasFDerivAt_prodMk_left (A z) (0 : V))
  have der := derH.fst
  have tangent : fderiv ℝ (projection H) (A z) (A (0,x)) = 0 := by
    change fderiv ℝ (fun y => (H (y,0)).1) (A z) (A (0,x)) = 0
    rw [der.fderiv]
    exact congrArg Prod.fst eq
  rw [inj (tangent.trans (map_zero _).symm), show ((0:E),(0:V)) = 0 from rfl, map_zero] at eq
  exact congrArg Prod.snd eq.symm

end
end Max.Hypotheses.PolyMax.Parametric
