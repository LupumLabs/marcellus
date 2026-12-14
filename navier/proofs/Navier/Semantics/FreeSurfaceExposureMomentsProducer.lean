import Navier.Semantics.FreeSurfaceExposureMomentsCatalogue
import Navier.Semantics.FreeSurfaceExposureMomentsTime
import Navier.FreeSurfaceResponse.ExposureCovariance.Sound

/-! The exposure mean is the shutter mean of rectangle means over
clipped cells: positive, normalized and linear on jointly continuous fields, so its raw moments
form an admissible source; under a physical-time partition witness it is the uniform average over
the rectangle and the exposure interval (`exposureMean_partition`). For a given acquisition `A`,
words that enclose the moments of `A` (`Acquisition.Encloses`) and a surface equal to the stage
interpolant of `A` on each clipped cell (`SurfaceIsInterpolant`) make a successful `decide` true of
`A.change surface` (`verdict_true_of_producer`). Nothing here says which acquisition a claim names:
the link from a claim's words to an acquisition is made in the producer model. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Set FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible)
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ExposureCovariance (MomentEvidence ExposureClaim ExposureWitness
  ExposureEvidence ExposureVerdict Outcome exposureChange decide_sound)

set_option autoImplicit false

noncomputable section

/-! ### The exposure mean -/

theorem rectangle_mean_nonneg (R : Rectangle) {f : Horizontal → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ R.mean f := by
  unfold Rectangle.mean
  refine mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (R.positive 0)).le) ?_
  refine intervalIntegral.integral_nonneg (R.positive 0).le fun u _ => ?_
  refine mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (R.positive 1)).le) ?_
  exact intervalIntegral.integral_nonneg (R.positive 1).le fun v _ => h _

variable {ι : Type*} [Fintype ι]

/-- A space-time field: cell, local time, point. -/
abbrev Field (ι : Type*) := ι → ℝ → Horizontal → ℝ

/-- Joint continuity in local time and point, per cell. -/
def Joint (F : Field ι) : Prop := ∀ c, Continuous fun p : ℝ × Horizontal => F c p.1 p.2

/-- `Σ_c ν_c ∫ R.mean (F c θ) dθ`: rectangle uniform times the cell mixture. -/
def exposureMean (R : Rectangle) (S : Shutter ι) (F : Field ι) : ℝ :=
  S.mean fun c θ => R.mean (F c θ)

section Mean

variable (R : Rectangle) (S : Shutter ι)

omit [Fintype ι] in
theorem Joint.slice {F : Field ι} (hF : Joint F) (c : ι) (θ : ℝ) : Continuous (F c θ) :=
  (hF c).comp (by fun_prop : Continuous fun x : Horizontal => (θ, x))

omit [Fintype ι] in
theorem Joint.mean_continuous {F : Field ι} (hF : Joint F) (c : ι) :
    Continuous fun θ => R.mean (F c θ) := by
  unfold Rectangle.mean
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ u => (R.upper 1 - R.lower 1)⁻¹ * ∫ v in R.lower 1..R.upper 1, F c θ ![u, v]) ?_ _ _)
  have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => F c q.1.1 ![q.1.2, q.2] :=
    (hF c).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, ![q.1.2, q.2]))
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun v => F c p.1 ![p.2, v]) h2 _ _)

theorem exposureMean_add {F G : Field ι} (hF : Joint F) (hG : Joint G) :
    exposureMean R S (fun c θ x => F c θ x + G c θ x) = exposureMean R S F + exposureMean R S G := by
  simp only [exposureMean, Shutter.mean, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have e : (fun θ => R.mean (fun x => F c θ x + G c θ x)) =
      fun θ => R.mean (F c θ) + R.mean (G c θ) := by
    funext θ
    exact R.mean_add (hF.slice c θ) (hG.slice c θ)
  rw [e, intervalIntegral.integral_add ((hF.mean_continuous R c).intervalIntegrable _ _)
    ((hG.mean_continuous R c).intervalIntegrable _ _)]

theorem exposureMean_smul (a : ℝ) (F : Field ι) :
    exposureMean R S (fun c θ x => a * F c θ x) = a * exposureMean R S F := by
  simp only [exposureMean, Shutter.mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (fun θ => R.mean (fun x => a * F c θ x)) = fun θ => a * R.mean (F c θ) := by
    funext θ
    exact R.mean_smul a (F c θ)
  rw [e, intervalIntegral.integral_const_mul]
  ring

theorem exposureMean_const (a : ℝ) : exposureMean R S (fun _ _ _ => a) = a := by
  simp only [exposureMean, Rectangle.mean_const, Shutter.mean_const]

theorem exposureMean_nonneg {F : Field ι} (h : ∀ c θ x, 0 ≤ F c θ x) : 0 ≤ exposureMean R S F := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg (S.nonneg c) ?_
  exact intervalIntegral.integral_nonneg (S.ordered c) fun θ _ => rectangle_mean_nonneg R (h c θ)

/-- Fields equal on every clipped cell have equal exposure means. -/
theorem exposureMean_congr {F G : Field ι}
    (h : ∀ c, ∀ θ ∈ Icc (S.start c) (S.stop c), F c θ = G c θ) :
    exposureMean R S F = exposureMean R S G := by
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (S.ordered c)] at hθ
  simp only [h c θ hθ]

/-- Under a partition witness the exposure mean of a field `Φ` given in physical time is the
uniform average over `[a, b]` of its rectangle means, when that average is interval integrable. -/
theorem exposureMean_partition {origin : ι → ℝ} {a b : ℝ} (h : S.Partitions origin a b)
    {Φ : ℝ → Horizontal → ℝ}
    (hΦ : IntervalIntegrable (fun t => R.mean (Φ t)) MeasureTheory.volume a b) :
    exposureMean R S (fun c θ x => Φ (origin c + S.dur c * θ) x) =
      (b - a)⁻¹ * ∫ t in a..b, R.mean (Φ t) :=
  h.mean_eq hΦ

/-- `E[(α r + β s + γ)²]` by linearity. -/
theorem exposureMean_square {r s : Field ι} (hr : Joint r) (hs : Joint s) (α β γ : ℝ) :
    exposureMean R S (fun c θ x => (α * r c θ x + β * s c θ x + γ) ^ 2) =
      α ^ 2 * exposureMean R S (fun c θ x => r c θ x * r c θ x) +
        2 * α * β * exposureMean R S (fun c θ x => r c θ x * s c θ x) +
        β ^ 2 * exposureMean R S (fun c θ x => s c θ x * s c θ x) +
        2 * α * γ * exposureMean R S r + 2 * β * γ * exposureMean R S s + γ ^ 2 := by
  have jrr : Joint fun c θ x => r c θ x * r c θ x := fun c => (hr c).mul (hr c)
  have jrs : Joint fun c θ x => r c θ x * s c θ x := fun c => (hr c).mul (hs c)
  have jss : Joint fun c θ x => s c θ x * s c θ x := fun c => (hs c).mul (hs c)
  have jsc (a : ℝ) {F : Field ι} (hF : Joint F) : Joint fun c θ x => a * F c θ x :=
    fun c => continuous_const.mul (hF c)
  have jadd {F G : Field ι} (hF : Joint F) (hG : Joint G) : Joint fun c θ x => F c θ x + G c θ x :=
    fun c => (hF c).add (hG c)
  have e : (fun c θ x => (α * r c θ x + β * s c θ x + γ) ^ 2) = fun c θ x =>
      α ^ 2 * (r c θ x * r c θ x) + 2 * α * β * (r c θ x * s c θ x) +
        β ^ 2 * (s c θ x * s c θ x) + 2 * α * γ * r c θ x + 2 * β * γ * s c θ x + γ ^ 2 := by
    funext c θ x
    ring
  have j1 := jsc (α ^ 2) jrr
  have j2 := jsc (2 * α * β) jrs
  have j3 := jsc (β ^ 2) jss
  have j4 := jsc (2 * α * γ) hr
  have j5 := jsc (2 * β * γ) hs
  have j6 : Joint fun (_ : ι) (_ : ℝ) (_ : Horizontal) => γ ^ 2 := fun _ => continuous_const
  rw [e, exposureMean_add R S (jadd (jadd (jadd (jadd j1 j2) j3) j4) j5) j6,
    exposureMean_add R S (jadd (jadd (jadd j1 j2) j3) j4) j5,
    exposureMean_add R S (jadd (jadd j1 j2) j3) j4, exposureMean_add R S (jadd j1 j2) j3,
    exposureMean_add R S j1 j2, exposureMean_smul, exposureMean_smul, exposureMean_smul,
    exposureMean_smul, exposureMean_smul, exposureMean_const]

/-- The raw exposure moments of jointly continuous fields form an admissible source. -/
theorem exposure_admissible {r s : Field ι} (hr : Joint r) (hs : Joint s) :
    let E := exposureMean R S
    Admissible (E (fun c θ x => r c θ x * r c θ x) - E r ^ 2)
      (E (fun c θ x => s c θ x * s c θ x) - E s ^ 2)
      (E (fun c θ x => r c θ x * s c θ x) - E r * E s) := by
  intro E
  have sq (α β γ : ℝ) := exposureMean_square R S hr hs α β γ
  have nn (α β γ : ℝ) : 0 ≤ exposureMean R S (fun c θ x => (α * r c θ x + β * s c θ x + γ) ^ 2) :=
    exposureMean_nonneg R S fun _ _ _ => sq_nonneg _
  have v1 := nn 1 0 (-E r)
  have v2 := nn 0 1 (-E s)
  rw [sq] at v1 v2
  have quadratic : ∀ t : ℝ, 0 ≤ (E (fun c θ x => r c θ x * r c θ x) - E r ^ 2) * (t * t) +
      2 * (E (fun c θ x => r c θ x * s c θ x) - E r * E s) * t +
      (E (fun c θ x => s c θ x * s c θ x) - E s ^ 2) := by
    intro t
    have h := nn t 1 (-(t * E r + E s))
    rw [sq] at h
    simp only [E] at *
    linarith [h]
  refine ⟨by simp only [E] at *; linarith, by simp only [E] at *; linarith, ?_⟩
  have hd := discrim_le_zero quadratic
  rw [discrim] at hd
  nlinarith

end Mean

/-! ### The acquisition and its fields -/

/-- An acquisition: rectangle (radians, a lift of the torus window), shutter (clipped cells and
their durations), `k0`, mask, direction, and per cell, mode and phase the stage interpolant's
coefficients (`eulerCoefficients` or `radauCoefficients` of the stage heights). -/
structure Acquisition (ι : Type*) [Fintype ι] where
  rectangle : Rectangle
  shutter : Shutter ι
  k0 : ℝ
  mask : CatalogueObservation.Mask
  direction : Horizontal
  stage : ι → Fin 3 → Fin 2 → Fin 3 → ℝ

namespace Acquisition

variable (A : Acquisition ι)

/-- Interpolated catalogue amplitudes on cell `c` at local time `θ`. -/
def amplitude (c : ι) (θ : ℝ) : CatalogueObservation.Coefficients :=
  fun i p => quadratic (A.stage c i p) θ

/-- Retained slope field of given amplitudes. -/
def retainedOf (a : ι → ℝ → CatalogueObservation.Coefficients) : Field ι :=
  fun c θ x => CatalogueObservation.directionSlope A.k0 (CatalogueObservation.retain A.mask (a c θ))
    A.direction x

/-- Omitted slope field of given amplitudes. -/
def omittedOf (a : ι → ℝ → CatalogueObservation.Coefficients) : Field ι :=
  fun c θ x => CatalogueObservation.directionSlope A.k0 (CatalogueObservation.omitted A.mask (a c θ))
    A.direction x

/-- The surface's variance correction `V(r + s) - V(r)` under the exposure mean. -/
def change (a : ι → ℝ → CatalogueObservation.Coefficients) : ℝ :=
  (exposureMean A.rectangle A.shutter (fun c θ x => (A.retainedOf a c θ x + A.omittedOf a c θ x) ^ 2) -
      exposureMean A.rectangle A.shutter (fun c θ x => A.retainedOf a c θ x + A.omittedOf a c θ x) ^ 2) -
    (exposureMean A.rectangle A.shutter (fun c θ x => A.retainedOf a c θ x ^ 2) -
      exposureMean A.rectangle A.shutter (A.retainedOf a) ^ 2)

/-- `E r` of the interpolated fields. -/
def meanR : ℝ := exposureMean A.rectangle A.shutter (A.retainedOf A.amplitude)

/-- `E s`. -/
def meanS : ℝ := exposureMean A.rectangle A.shutter (A.omittedOf A.amplitude)

/-- `E[r s]`. -/
def cross : ℝ := exposureMean A.rectangle A.shutter
  (fun c θ x => A.retainedOf A.amplitude c θ x * A.omittedOf A.amplitude c θ x)

/-- `E[s^2]`. -/
def squareS : ℝ := exposureMean A.rectangle A.shutter (fun c θ x => A.omittedOf A.amplitude c θ x ^ 2)

/-- `Var r`. -/
def varR : ℝ :=
  exposureMean A.rectangle A.shutter (fun c θ x => A.retainedOf A.amplitude c θ x ^ 2) - A.meanR ^ 2

/-- The enclosure premise for one acquisition: the words enclose the four raw moments of the
interpolated fields and the retained variance. -/
def Encloses (w : MomentEvidence) : Prop := w.Encloses A.meanR A.meanS A.cross A.squareS A.varR

end Acquisition

/-- Physical premise: on each clipped cell the surface's catalogue amplitudes are the stage
interpolant. -/
def SurfaceIsInterpolant (A : Acquisition ι) (surface : ι → ℝ → CatalogueObservation.Coefficients) :
    Prop :=
  ∀ c, ∀ θ ∈ Icc (A.shutter.start c) (A.shutter.stop c), surface c θ = A.amplitude c θ

theorem directionSlope_formula (k0 : ℝ) (a : CatalogueObservation.Coefficients) (d x : Horizontal) :
    CatalogueObservation.directionSlope k0 a d x = k0 * ∑ i, Real.sqrt 2 *
      directionFactor (responseBand.frequency i).wavevector d *
        (-a i 0 * Real.sin (angle (responseBand.frequency i).wavevector x) +
          a i 1 * Real.cos (angle (responseBand.frequency i).wavevector x)) := by
  simp [CatalogueObservation.directionSlope, bandSlope, FreeSurfaceHorizontalRealization.slope,
    CatalogueObservation.phases]

theorem retain_apply (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients)
    (i : Fin 3) (p : Fin 2) :
    CatalogueObservation.retain mask a i p = (if mask i then 1 else 0) * a i p := by
  simp only [CatalogueObservation.retain]
  split_ifs <;> simp

theorem omitted_apply (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients)
    (i : Fin 3) (p : Fin 2) :
    CatalogueObservation.omitted mask a i p = (if mask i then 0 else 1) * a i p := by
  simp only [CatalogueObservation.omitted]
  split_ifs <;> simp

theorem Acquisition.retained_joint (A : Acquisition ι) : Joint (A.retainedOf A.amplitude) := by
  intro c
  simp only [Acquisition.retainedOf, directionSlope_formula, retain_apply, Acquisition.amplitude,
    quadratic, angle]
  fun_prop

theorem Acquisition.omitted_joint (A : Acquisition ι) : Joint (A.omittedOf A.amplitude) := by
  intro c
  simp only [Acquisition.omittedOf, directionSlope_formula, omitted_apply, Acquisition.amplitude,
    quadratic, angle]
  fun_prop

/-- The interpolated moments form an admissible source. -/
theorem Acquisition.admissible (A : Acquisition ι) :
    Admissible A.varR (A.squareS - A.meanS ^ 2) (A.cross - A.meanR * A.meanS) := by
  have adm := exposure_admissible A.rectangle A.shutter A.retained_joint A.omitted_joint
  simp only at adm
  have q : ∀ F : Field ι, exposureMean A.rectangle A.shutter (fun c θ x => F c θ x ^ 2) =
      exposureMean A.rectangle A.shutter (fun c θ x => F c θ x * F c θ x) := fun F => by
    simp only [sq]
  simp only [Acquisition.varR, Acquisition.squareS, Acquisition.cross, Acquisition.meanR,
    Acquisition.meanS, q]
  exact adm

/-- Under `SurfaceIsInterpolant` the surface's variance correction is `2 m + t` of the
interpolated raw moments. -/
theorem Acquisition.change_eq (A : Acquisition ι)
    {surface : ι → ℝ → CatalogueObservation.Coefficients} (hsurf : SurfaceIsInterpolant A surface) :
    A.change surface = exposureChange A.meanR A.meanS A.cross A.squareS := by
  have tr : ∀ c, ∀ θ ∈ Icc (A.shutter.start c) (A.shutter.stop c),
      A.retainedOf surface c θ = A.retainedOf A.amplitude c θ := fun c θ hθ => by
    unfold Acquisition.retainedOf
    rw [hsurf c θ hθ]
  have ts : ∀ c, ∀ θ ∈ Icc (A.shutter.start c) (A.shutter.stop c),
      A.omittedOf surface c θ = A.omittedOf A.amplitude c θ := fun c θ hθ => by
    unfold Acquisition.omittedOf
    rw [hsurf c θ hθ]
  have cg (Φ : ℝ → ℝ → ℝ) : exposureMean A.rectangle A.shutter
      (fun c θ x => Φ (A.retainedOf surface c θ x) (A.omittedOf surface c θ x)) =
      exposureMean A.rectangle A.shutter
        (fun c θ x => Φ (A.retainedOf A.amplitude c θ x) (A.omittedOf A.amplitude c θ x)) :=
    exposureMean_congr _ _ fun c θ hθ => by rw [tr c θ hθ, ts c θ hθ]
  have hr := A.retained_joint
  have hs := A.omitted_joint
  have m1 := cg fun u v => (u + v) ^ 2
  have m2 := cg fun u v => u + v
  have m3 := cg fun u _ => u ^ 2
  have m4 := cg fun u _ => u
  have sq1 := exposureMean_square A.rectangle A.shutter hr hs 1 1 0
  have sq2 := exposureMean_square A.rectangle A.shutter hr hs 1 0 0
  have ad := exposureMean_add A.rectangle A.shutter hr hs
  simp only [one_mul, zero_mul, add_zero, mul_zero, mul_one] at sq1 sq2
  have q : ∀ F : Field ι, exposureMean A.rectangle A.shutter (fun c θ x => F c θ x ^ 2) =
      exposureMean A.rectangle A.shutter (fun c θ x => F c θ x * F c θ x) := fun F => by
    simp only [sq]
  have e4 : exposureMean A.rectangle A.shutter (fun c θ x => A.retainedOf surface c θ x) =
      exposureMean A.rectangle A.shutter (A.retainedOf surface) := rfl
  unfold Acquisition.change exposureChange Acquisition.meanR Acquisition.meanS Acquisition.cross
    Acquisition.squareS
  rw [m1, m2, m3, ← e4, m4, sq1, sq2, ad, q (A.omittedOf A.amplitude)]
  ring

/-! ### Composition with the consumer -/

section Compose

variable {Pa Li Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Li] [DecidableEq Ma]
  [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]

/-- For a given acquisition `A`: words that enclose the moments of `A` (`hw`, `producer`), a
surface equal to the stage interpolant of `A` on each clipped cell (`hsurf`), and a successful
`decide` (`h`) give agreeing identities and an interval and verdict true of `A.change surface`. It
says nothing about which acquisition a claim names. -/
theorem verdict_true_of_producer {claim : ExposureClaim Pa Li Ma Re Sh Di}
    {witness : ExposureWitness Pa Li Ma Re Sh Di} {out : Outcome} (A : Acquisition ι)
    {w : MomentEvidence} (hw : witness.evidence = .Moments w) (producer : A.Encloses w)
    {surface : ι → ℝ → CatalogueObservation.Coefficients} (hsurf : SurfaceIsInterpolant A surface)
    (h : Navier.FreeSurfaceResponse.ExposureCovariance.decide claim witness = .ok out) :
    claim.identity = witness.identity ∧
      (out.interval.lower : ℝ) / 2 ^ out.interval.fractional_bits ≤ A.change surface ∧
      A.change surface ≤ (out.interval.upper : ℝ) / 2 ^ out.interval.fractional_bits ∧
      (out.verdict = .Accept →
        |A.change surface| ≤ claim.tolerance.numerator / 2 ^ out.interval.fractional_bits) ∧
      (out.verdict = .Violation →
        (claim.tolerance.numerator : ℝ) / 2 ^ out.interval.fractional_bits < |A.change surface|) := by
  have enc : witness.evidence.Encloses A.meanR A.meanS A.cross A.squareS A.varR := by
    rw [hw]
    exact producer
  obtain ⟨hid, _, lo, hi, _, acc, vio⟩ := decide_sound h A.admissible enc
  rw [A.change_eq hsurf]
  exact ⟨hid, lo, hi, acc, vio⟩

end Compose

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.rectangle_mean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.rectangle_mean_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Joint.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Joint.slice

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Joint.mean_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Joint.mean_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_add

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_smul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_const

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_congr

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_partition

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposureMean_square

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.exposure_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.exposure_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_formula

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.retain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.retain_apply

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.omitted_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.omitted_apply

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.retained_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.retained_joint

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.omitted_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.omitted_joint

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.change_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.change_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.verdict_true_of_producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.verdict_true_of_producer
