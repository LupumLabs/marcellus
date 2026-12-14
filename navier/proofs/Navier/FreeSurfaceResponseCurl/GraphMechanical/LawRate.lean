import Navier.FreeSurfaceResponseCurl.GraphMechanical.Geometry

/-! Physical-time derivatives of the gravitational and capillary storage. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization GraphStress
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def gravityScale (p : Parameters) : ℝ := p.physical.1.density * p.physical.1.gravity

def heightSlopeSquare (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  slopeSquare (heightGradient eta x)

def slopeRateProduct (eta e : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  heightGradient eta x ⬝ᵥ heightGradient e x

def capillaryEnergyDensity (model : SurfaceModel) (p : Parameters) (eta : Horizontal → ℝ)
    (x : Horizontal) : ℝ :=
  p.physical.1.surfaceTension * (model.area (heightSlopeSquare eta x) - 1)

def capillaryPowerDensity (model : SurfaceModel) (p : Parameters) (eta e : Horizontal → ℝ)
    (x : Horizontal) : ℝ :=
  p.physical.1.surfaceTension * model.slopeFactor (heightSlopeSquare eta x) * slopeRateProduct eta e x

def gravitationalEnergy (p : Parameters) (eta : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => gravityScale p / 2 * eta x ^ 2)

def capillaryEnergy (model : SurfaceModel) (p : Parameters) (eta : Horizontal → ℝ) : ℝ :=
  normalizedMean p (capillaryEnergyDensity model p eta)

def gravitationalPower (p : Parameters) (eta e : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => gravityScale p * eta x * e x)

def capillaryPower (model : SurfaceModel) (p : Parameters) (eta e : Horizontal → ℝ) : ℝ :=
  normalizedMean p (capillaryPowerDensity model p eta e)

theorem heightSlopeSquare_nonneg (eta : Horizontal → ℝ) (x : Horizontal) :
    0 ≤ heightSlopeSquare eta x := slopeSquare_nonneg _

theorem heightSlopeSquare_smooth {eta : Horizontal → ℝ} (heta : ContDiff ℝ ∞ eta) :
    ContDiff ℝ ∞ (heightSlopeSquare eta) :=
  slopeSquare_smooth (GraphKinetic.horizontalPartial_smooth heta)

theorem slopeRateProduct_smooth {eta e : Horizontal → ℝ}
    (heta : ContDiff ℝ ∞ eta) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (slopeRateProduct eta e) := by
  unfold slopeRateProduct dotProduct
  exact ContDiff.sum fun j _ =>
    (GraphKinetic.horizontalPartial_smooth heta j).mul (GraphKinetic.horizontalPartial_smooth he j)

theorem capillaryEnergyDensity_continuous (model : SurfaceModel) (p : Parameters)
    {eta : Horizontal → ℝ} (heta : ContDiff ℝ ∞ eta) :
    Continuous (capillaryEnergyDensity model p eta) :=
  ((model.area_smooth (heightSlopeSquare_smooth heta) (heightSlopeSquare_nonneg eta)).continuous.sub
    continuous_const).const_mul _

theorem capillaryPowerDensity_continuous (model : SurfaceModel) (p : Parameters)
    {eta e : Horizontal → ℝ} (heta : ContDiff ℝ ∞ eta) (he : ContDiff ℝ ∞ e) :
    Continuous (capillaryPowerDensity model p eta e) :=
  ((model.slopeFactor_smooth (heightSlopeSquare_smooth heta) (heightSlopeSquare_nonneg eta)).continuous.const_mul _).mul
    (slopeRateProduct_smooth heta he).continuous

private abbrev TimePoint := ℝ × Horizontal

private def jointDirectional (f : TimePoint → ℝ) (d q : TimePoint) : ℝ :=
  fderiv ℝ f q d

private theorem jointDirectional_smooth {f : TimePoint → ℝ} (hf : ContDiff ℝ ∞ f) (d : TimePoint) :
    ContDiff ℝ ∞ (jointDirectional f d) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem jointDirectional_commute {f : TimePoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (d₁ d₂ q : TimePoint) :
    jointDirectional (jointDirectional f d₁) d₂ q = jointDirectional (jointDirectional f d₂) d₁ q := by
  have diff := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have apply_derivative (a b : TimePoint) : jointDirectional (jointDirectional f a) b q =
      fderiv ℝ (fderiv ℝ f) q b a := by
    unfold jointDirectional
    rw [fderiv_clm_apply diff (differentiableAt_const a)]
    simp
  rw [apply_derivative, apply_derivative]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) d₂ d₁

private def timeAxis : TimePoint := (1, 0)

private def spatialAxis (j : Fin 2) : TimePoint := (0, Pi.single j 1)

private theorem timeDirectional_hasDerivAt {f : TimePoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Horizontal) :
    HasDerivAt (fun u => f (u, x)) (jointDirectional f timeAxis (t, x)) t :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))

private theorem spatialDirectional_eq {f : TimePoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Horizontal) (j : Fin 2) :
    jointDirectional f (spatialAxis j) (t, x) = horizontalPartial (fun y => f (t, y)) x j := by
  have line : HasDerivAt (fun u : ℝ => (t, x + u • Pi.single j 1)) (spatialAxis j) 0 := by
    simpa only [spatialAxis, one_smul] using
      (hasDerivAt_const (0 : ℝ) t).prodMk (((hasDerivAt_id' (0 : ℝ)).smul_const
        (Pi.single j (1 : ℝ))).const_add x)
  have base : (t, x + (0 : ℝ) • Pi.single j 1) = (t, x) := by simp
  have h := ((hf.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) line base.symm
  exact h.deriv.symm

private def graphTimeRate (eta : ℝ → Horizontal → ℝ) (t : ℝ) (x : Horizontal) : ℝ :=
  jointDirectional eta.uncurry timeAxis (t, x)

private theorem graphTimeRate_smooth {eta : ℝ → Horizontal → ℝ}
    (smooth : ContDiff ℝ ∞ (Function.uncurry eta)) :
    ContDiff ℝ ∞ (Function.uncurry (graphTimeRate eta)) :=
  jointDirectional_smooth smooth timeAxis

private theorem graphTimeRate_hasDerivAt {eta : ℝ → Horizontal → ℝ}
    (smooth : ContDiff ℝ ∞ (Function.uncurry eta)) (t : ℝ) (x : Horizontal) :
    HasDerivAt (fun u => eta u x) (graphTimeRate eta t x) t :=
  timeDirectional_hasDerivAt smooth t x

private theorem slope_joint_smooth {eta : ℝ → Horizontal → ℝ}
    (smooth : ContDiff ℝ ∞ (Function.uncurry eta)) (j : Fin 2) :
    ContDiff ℝ ∞ (fun q : TimePoint => heightGradient (eta q.1) q.2 j) := by
  change ContDiff ℝ ∞ (fun q : TimePoint => horizontalPartial (fun y => eta.uncurry (q.1, y)) q.2 j)
  simp_rw [← spatialDirectional_eq smooth]
  exact jointDirectional_smooth smooth _

private theorem slope_time_hasDerivAt {eta : ℝ → Horizontal → ℝ}
    (smooth : ContDiff ℝ ∞ (Function.uncurry eta)) (t : ℝ) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun u => heightGradient (eta u) x j)
      (heightGradient (graphTimeRate eta t) x j) t := by
  have d := timeDirectional_hasDerivAt (jointDirectional_smooth smooth (spatialAxis j)) t x
  rw [jointDirectional_commute smooth, spatialDirectional_eq (jointDirectional_smooth smooth timeAxis)] at d
  simp_rw [spatialDirectional_eq smooth] at d
  exact d

theorem gravitationalEnergy_hasDerivAt (p : Parameters) (eta : ℝ → Horizontal → ℝ) (t₀ : ℝ)
    (e : Horizontal → ℝ) (smoothEta : ContDiff ℝ ∞ (Function.uncurry eta))
    (rateEta : ∀ x, HasDerivAt (fun t => eta t x) (e x) t₀) :
    HasDerivAt (fun t => gravitationalEnergy p (eta t)) (gravitationalPower p (eta t₀) e) t₀ := by
  let f (t : ℝ) (x : Horizontal) := gravityScale p / 2 * eta t x ^ 2
  let ft (t : ℝ) (x : Horizontal) := gravityScale p * eta t x * graphTimeRate eta t x
  have cf : Continuous f.uncurry := (smoothEta.continuous.pow 2).const_mul _
  have cft : Continuous ft.uncurry :=
    (smoothEta.continuous.const_mul _).mul (graphTimeRate_smooth smoothEta).continuous
  have df (t : ℝ) (x : Horizontal) : HasDerivAt (fun u => f u x) (ft t x) t := by
    have d := ((graphTimeRate_hasDerivAt smoothEta t x).fun_pow 2).const_mul (gravityScale p / 2)
    convert d using 1 <;> try rfl
    simp [ft]
    ring
  have contact : graphTimeRate eta t₀ = e :=
    funext fun x => (graphTimeRate_hasDerivAt smoothEta t₀ x).unique (rateEta x)
  have d := GraphKinetic.normalizedMean_hasDerivAt p t₀ cf cft df
  change HasDerivAt (fun t => gravitationalEnergy p (eta t))
    (normalizedMean p (fun x => gravityScale p * eta t₀ x * graphTimeRate eta t₀ x)) t₀ at d
  rw [contact] at d
  exact d

theorem capillaryEnergy_hasDerivAt (model : SurfaceModel) (p : Parameters)
    (eta : ℝ → Horizontal → ℝ) (t₀ : ℝ) (e : Horizontal → ℝ)
    (smoothEta : ContDiff ℝ ∞ (Function.uncurry eta))
    (rateEta : ∀ x, HasDerivAt (fun t => eta t x) (e x) t₀) :
    HasDerivAt (fun t => capillaryEnergy model p (eta t)) (capillaryPower model p (eta t₀) e) t₀ := by
  let q (t : ℝ) := heightSlopeSquare (eta t)
  let r (t : ℝ) := graphTimeRate eta t
  let f (t : ℝ) := capillaryEnergyDensity model p (eta t)
  let ft (t : ℝ) := capillaryPowerDensity model p (eta t) (r t)
  have smoothQ : ContDiff ℝ ∞ q.uncurry := slopeSquare_smooth (slope_joint_smooth smoothEta)
  have cf : Continuous f.uncurry :=
    ((model.area_smooth smoothQ (fun a => heightSlopeSquare_nonneg (eta a.1) a.2)).continuous.sub
      continuous_const).const_mul _
  have smoothProduct : ContDiff ℝ ∞ (fun a : TimePoint => slopeRateProduct (eta a.1) (r a.1) a.2) := by
    unfold slopeRateProduct dotProduct
    exact ContDiff.sum fun j _ => (slope_joint_smooth smoothEta j).mul
      (slope_joint_smooth (graphTimeRate_smooth smoothEta) j)
  have cft : Continuous ft.uncurry :=
    ((model.slopeFactor_smooth smoothQ (fun a => heightSlopeSquare_nonneg (eta a.1) a.2)).continuous.const_mul _).mul
      smoothProduct.continuous
  have df (t : ℝ) (x : Horizontal) : HasDerivAt (fun u => f u x) (ft t x) t := by
    have dq : HasDerivAt (fun u => q u x) (2 * slopeRateProduct (eta t) (r t) x) t := by
      have sum := ((slope_time_hasDerivAt smoothEta t x 0).fun_pow 2).fun_add
        ((slope_time_hasDerivAt smoothEta t x 1).fun_pow 2)
      convert sum using 1 <;> try rfl
      simp [slopeRateProduct, dotProduct, Fin.sum_univ_two, r]
      ring
    have dA := (model.area_hasDerivAt (heightSlopeSquare_nonneg (eta t) x)).comp t dq
    have d := (dA.sub_const 1).const_mul p.physical.1.surfaceTension
    convert d using 1 <;> try rfl
    unfold ft capillaryPowerDensity
    ring
  have contact : r t₀ = e :=
    funext fun x => (graphTimeRate_hasDerivAt smoothEta t₀ x).unique (rateEta x)
  have d := GraphKinetic.normalizedMean_hasDerivAt p t₀ cf cft df
  change HasDerivAt (fun t => capillaryEnergy model p (eta t))
    (capillaryPower model p (eta t₀) (r t₀)) t₀ at d
  rwa [contact] at d

/-- Both energies use the same held graph and its independently supplied
physical-time rate. This applies to the true square root and to the polynomial. -/
theorem potentialEnergy_hasDerivAt (model : SurfaceModel) (p : Parameters)
    (eta : ℝ → Horizontal → ℝ) (t₀ : ℝ) (e : Horizontal → ℝ)
    (smoothEta : ContDiff ℝ ∞ (Function.uncurry eta))
    (rateEta : ∀ x, HasDerivAt (fun t => eta t x) (e x) t₀) :
    HasDerivAt (fun t => gravitationalEnergy p (eta t) + capillaryEnergy model p (eta t))
      (gravitationalPower p (eta t₀) e + capillaryPower model p (eta t₀) e) t₀ :=
  (gravitationalEnergy_hasDerivAt p eta t₀ e smoothEta rateEta).fun_add
    (capillaryEnergy_hasDerivAt model p eta t₀ e smoothEta rateEta)

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
