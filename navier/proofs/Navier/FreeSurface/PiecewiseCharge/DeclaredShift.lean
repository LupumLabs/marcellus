import Navier.FreeSurface.PiecewiseCharge.DeclaredDefect

/-! A reference shifted by a time primitive.

The stored quadratic `C` of a two-stage collocation has the time defect `p θ ρ`,
`p θ = (θ - 1/3)(θ - 1)`. Its primitive from the cell start, `P θ = θ (θ - 1) ^ 2 / 3`, vanishes at
both cell ends (`shiftProfile_zero`, `shiftProfile_one`), so for any fixed direction `ψ` the reference
`U = C + D P θ • ψ` (`shifted`) has the rate `dC + p θ • ψ` and the values of `C` at both ends
(`shifted_start`, `shifted_stop`): consumers keep reading `C`, `‖U - C‖ ≤ (4/81) D ‖ψ‖`.

* The residual is linear (`shift_residual`): against the load plus the declared load
  `λ + p θ • ψ_v + D P θ • μ` (`shiftedLoad`) the residual of `U` is that of `C` against the load
  plus `λ`, plus `D P θ` times the fixed functional `actualResidual (massDual μ) ψ 0`. The
  kinematic discrepancy gains `p θ • ψ_η - D P θ • tr ψ_v` (`shift_kinematic`).
* The charge (`shifted_full_charge`): Minkowski in time with `∫ (D P) ^ 2 = D ^ 3 / 945` gives
  `∫ ‖r_U‖ ^ 2 ≤ (√I + D √(D / 945) L)` squared, `I` any charge of `C` against `λ`, `L` above the
  functional. The declared charge of the constant packet of `ψ` (`shiftPacket`: `ψ` at all three
  nodes, no traction) against constant words `μ` bounds `D` times its square (`shiftPacket_functional`).
* The price (`shiftedLoad_integral_le`): `∫ ‖λ + p θ • ψ_v + D P θ • μ‖` is at most the price of
  `λ + p θ • ψ_v` plus `(D ^ 2 / 36) ‖μ‖`, by `∫ D P = D ^ 2 / 36`. For the words of the stepper,
  `λ = declaredLoad Λ` and `ψ_v` of `Primal` words `β` (`shiftDirection`), the first is the declared
  load of the words `Λ + (β / 3, 0, 0)` (`declaredLoad_shift`), priced by `declaredKinetic`.
* The kinematic term (`shifted_kinematic_le`): with `ψ_η` the rational height words `h`, the
  discrepancy is `-(κ - h p)` per phase minus `D P τ`, `τ = tr ψ_v`, so its integral is at most
  `√(D K_h) + (D ^ 2 / 36) √R ‖τ‖`, `K_h = shiftedModeK` the kinematic moment of `κ - h p`. At
  `h = k2`, the curvature of the trace of `C`, the quadratic part of `κ` cancels.
* The drift on `U` (`shiftedMismatch_le`, `shiftedTraction_le`): the mismatch is that of `C`
  against `λ + p θ • ψ_v` plus `∫ D P ‖driftChannel ψ - μ‖`, and the traction root that of `C`
  plus `(4/81) D` times the traction root of `ψ`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredShift

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftLoad Navier.Semantics.DriftTube
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open DriftEnvelope DriftAllowanceRows DriftDeclared DeclaredCharge DeclaredDefect
open Navier.Semantics.DriftDeclared (poloidalH_norm_le)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The profiles -/

/-- The defect profile of a two-stage collocation: `p θ = (θ - 1/3)(θ - 1)`. -/
def defectProfile (θ : ℝ) : ℝ := (θ - 1 / 3) * (θ - 1)

/-- The shift profile, the primitive of `p` from `0`: `P θ = θ (θ - 1) ^ 2 / 3`. -/
def shiftProfile (θ : ℝ) : ℝ := θ * (θ - 1) ^ 2 / 3

/-- `P' = p`. -/
theorem shiftProfile_hasDerivAt (θ : ℝ) : HasDerivAt shiftProfile (defectProfile θ) θ := by
  have h := ((hasDerivAt_id' θ).mul (((hasDerivAt_id' θ).sub_const 1).pow 2)).div_const 3
  exact h.congr_deriv (by simp only [defectProfile, Pi.pow_apply]; push_cast; ring)

theorem shiftProfile_zero : shiftProfile 0 = 0 := by norm_num [shiftProfile]

theorem shiftProfile_one : shiftProfile 1 = 0 := by norm_num [shiftProfile]

theorem shiftProfile_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ shiftProfile θ := by
  unfold shiftProfile
  positivity

/-- `P ≤ 4/81` up to `θ = 4/3`, with equality at `θ = 1/3`: `4/81 - P = (3θ - 1) ^ 2 (4 - 3θ) / 81`. -/
theorem shiftProfile_le {θ : ℝ} (h : θ ≤ 4 / 3) : shiftProfile θ ≤ 4 / 81 := by
  unfold shiftProfile
  nlinarith [mul_nonneg (sq_nonneg (3 * θ - 1)) (by linarith : (0 : ℝ) ≤ 4 - 3 * θ)]

theorem shiftProfile_third : shiftProfile (1 / 3) = 4 / 81 := by norm_num [shiftProfile]

/-- `∫₀¹ P = 1/36`. -/
theorem shiftProfile_integral : ∫ θ in (0 : ℝ)..1, shiftProfile θ = 1 / 36 := by
  have F (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 / 12 - 2 * x ^ 3 / 9 + x ^ 2 / 6)
      (shiftProfile x) x := by
    have h := (((hasDerivAt_pow 4 x).div_const 12).sub
      (((hasDerivAt_pow 3 x).const_mul 2).div_const 9)).add ((hasDerivAt_pow 2 x).div_const 6)
    exact h.congr_deriv (by simp only [shiftProfile]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F x)
    ((by unfold shiftProfile; fun_prop : Continuous shiftProfile).intervalIntegrable _ _)]
  norm_num

/-- `∫₀¹ P ^ 2 = 1/945`. -/
theorem shiftProfile_sq_integral : ∫ θ in (0 : ℝ)..1, shiftProfile θ ^ 2 = 1 / 945 := by
  have F (x : ℝ) : HasDerivAt
      (fun x : ℝ => x ^ 7 / 63 - 2 * x ^ 6 / 27 + 2 * x ^ 5 / 15 - x ^ 4 / 9 + x ^ 3 / 27)
      (shiftProfile x ^ 2) x := by
    have h := (((((hasDerivAt_pow 7 x).div_const 63).sub
      (((hasDerivAt_pow 6 x).const_mul 2).div_const 27)).add
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 15)).sub
      ((hasDerivAt_pow 4 x).div_const 9)).add ((hasDerivAt_pow 3 x).div_const 27)
    exact h.congr_deriv (by simp only [shiftProfile]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F x)
    ((by unfold shiftProfile; fun_prop : Continuous fun θ => shiftProfile θ ^ 2).intervalIntegrable
      _ _)]
  norm_num

/-! ### The weight in physical time -/

/-- The shift weight of a cell from `s` of duration `D`: `D P ((t - s) / D)`. -/
def shiftWeight (D s t : ℝ) : ℝ := D * shiftProfile ((t - s) / D)

/-- The rate of the shift weight is the defect profile. -/
theorem shiftWeight_hasDerivAt {D : ℝ} (hD : D ≠ 0) (s t : ℝ) :
    HasDerivAt (shiftWeight D s) (defectProfile ((t - s) / D)) t := by
  have h := ((shiftProfile_hasDerivAt ((t - s) / D)).comp t
    (((hasDerivAt_id t).sub_const s).div_const D)).const_mul D
  exact h.congr_deriv (by field_simp)

theorem shiftWeight_continuous (D s : ℝ) : Continuous (shiftWeight D s) := by
  unfold shiftWeight shiftProfile
  fun_prop

theorem defectProfile_continuous (D s : ℝ) : Continuous fun t => defectProfile ((t - s) / D) := by
  unfold defectProfile
  fun_prop

/-- The shift weight vanishes at the cell start. -/
theorem shiftWeight_start (D s : ℝ) : shiftWeight D s s = 0 := by
  simp [shiftWeight, shiftProfile]

/-- The shift weight vanishes at the cell end. -/
theorem shiftWeight_stop {D : ℝ} (hD : D ≠ 0) (s : ℝ) : shiftWeight D s (s + D) = 0 := by
  simp only [shiftWeight, add_sub_cancel_left, div_self hD, shiftProfile_one, mul_zero]

theorem shiftWeight_nonneg {D s t : ℝ} (hD : 0 < D) (ht : s ≤ t) : 0 ≤ shiftWeight D s t :=
  mul_nonneg hD.le (shiftProfile_nonneg (div_nonneg (sub_nonneg.mpr ht) hD.le))

/-- On the cell the shift weight is at most `(4/81) D`. -/
theorem shiftWeight_le {D s t : ℝ} (hD : 0 < D) (ht : t ≤ s + D) :
    shiftWeight D s t ≤ 4 / 81 * D := by
  have : (t - s) / D ≤ 4 / 3 := by
    rw [div_le_iff₀ hD]
    linarith
  unfold shiftWeight
  nlinarith [shiftProfile_le this]

/-- `∫ D P = D ^ 2 / 36` over the cell. -/
theorem shiftWeight_integral {D : ℝ} (hD : 0 < D) (s : ℝ) :
    ∫ t in s..s + D, shiftWeight D s t = D ^ 2 / 36 := by
  have h := physical_time_integral (fun θ => D * shiftProfile θ) D s hD.ne'
  rw [show (fun t => shiftWeight D s t) = fun t => D * shiftProfile ((t - s) / D) from rfl, h,
    intervalIntegral.integral_const_mul, shiftProfile_integral]
  ring

/-- `∫ (D P) ^ 2 = D ^ 3 / 945` over the cell. -/
theorem shiftWeight_sq_integral {D : ℝ} (hD : 0 < D) (s : ℝ) :
    ∫ t in s..s + D, shiftWeight D s t ^ 2 = D ^ 3 / 945 := by
  have h := physical_time_integral (fun θ => D ^ 2 * shiftProfile θ ^ 2) D s hD.ne'
  have rw' : (fun t => shiftWeight D s t ^ 2) = fun t => D ^ 2 * shiftProfile ((t - s) / D) ^ 2 := by
    funext t
    simp only [shiftWeight, mul_pow]
  rw [rw', h, intervalIntegral.integral_const_mul, shiftProfile_sq_integral]
  ring

/-! ### The shift identity -/

section Identity

variable (p : Point) (k : Frequency)

/-- **The shift identity.** Shifting the reference by `w • ψ` with rate `r • ψ` and the declared load
by `r • ψ_v + w • μ` adds `w` times the fixed functional `actualResidual (massDual μ) ψ 0`. -/
theorem shift_residual (f : StrongDual ℝ (V p k)) (lam mu : H p k) (C dC ψ : W p k) (w r : ℝ) :
    actualResidual p k
        (f + massDual p k (lam + r • inclusion p k (formVelocity p k ψ) + w • mu))
        (C + w • ψ) (dC + r • ψ) =
      actualResidual p k (f + massDual p k lam) C dC +
        w • actualResidual p k (massDual p k mu) ψ 0 := by
  ext v
  simp only [actualResidual, massDual, map_add, map_smul, map_zero, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.zero_comp, smul_eq_mul,
    zero_apply]
  ring

/-- **The shifted discrepancy.** The kinematic discrepancy gains the height rate `r ψ_η` and loses
`w` times the normal trace of `ψ_v`. -/
theorem shift_kinematic (C dC ψ : W p k) (w r : ℝ) :
    kinematicDiscrepancy p k (C + w • ψ) (dC + r • ψ) =
      kinematicDiscrepancy p k C dC + r • formPhysicalHeight p k ψ -
        w • normalTrace p k (inclusion p k (formVelocity p k ψ)) := by
  simp only [kinematicDiscrepancy, map_add, map_smul]
  abel

/-- The kinetic channel of the drift is linear in the reference. -/
theorem driftChannel_shift (c : DriftCoefficients) (C ψ : W p k) (w : ℝ) :
    driftChannel p k c (C + w • ψ) = driftChannel p k c C + w • driftChannel p k c ψ := by
  simp only [driftChannel, map_add, map_smul]

end Identity

/-! ### The shifted reference of a cell -/

/-- The stored quadratic of mode `m` shifted along `ψ`: `C + D P θ • ψ`. -/
def shifted (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (ψ : W (point c hc) (frequency m)) (t : ℝ) : W (point c hc) (frequency m) :=
  form c hc m start t + shiftWeight (c.duration : ℝ) start t • ψ

/-- The rate of the shifted reference: `dC + p θ • ψ`. -/
def shiftedRate (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (ψ : W (point c hc) (frequency m)) (t : ℝ) : W (point c hc) (frequency m) :=
  rate c hc m start t + defectProfile ((t - start) / (c.duration : ℝ)) • ψ

/-- The declared load of the shifted reference: a declared load `λ` of the stored quadratic, the
rate of the shift `p θ • ψ_v` and the rank-one load `D P θ • μ`. -/
def shiftedLoad (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (ψ : W (point c hc) (frequency m)) (lam : ℝ → H (point c hc) (frequency m))
    (mu : H (point c hc) (frequency m)) (t : ℝ) : H (point c hc) (frequency m) :=
  lam t + defectProfile ((t - start) / (c.duration : ℝ)) •
      Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ) +
    shiftWeight (c.duration : ℝ) start t • mu

section Cell

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (ψ : W (point c hc) (frequency m))

theorem shifted_derivative (t : ℝ) :
    HasDerivAt (shifted c hc m start ψ) (shiftedRate c hc m start ψ t) t :=
  (form_derivative c hc m start t).add
    ((shiftWeight_hasDerivAt (ne_of_gt (by exact_mod_cast hc.2)) start t).smul_const ψ)

theorem shifted_continuous : Continuous (shifted c hc m start ψ) :=
  (form_continuous c hc m start).add ((shiftWeight_continuous _ _).smul continuous_const)

theorem shiftedRate_continuous : Continuous (shiftedRate c hc m start ψ) :=
  (rate_continuous c hc m start).add ((defectProfile_continuous _ _).smul continuous_const)

/-- The shifted reference keeps the cell start. -/
theorem shifted_start : shifted c hc m start ψ start = form c hc m start start := by
  simp [shifted, shiftWeight_start]

/-- The shifted reference keeps the cell end. -/
theorem shifted_stop :
    shifted c hc m start ψ (start + (c.duration : ℝ)) = form c hc m start (start + (c.duration : ℝ)) := by
  simp [shifted, shiftWeight_stop (ne_of_gt (by exact_mod_cast hc.2 : (0 : ℝ) < c.duration))]

/-- The shift is `D P θ • ψ`. -/
theorem shifted_sub_form (t : ℝ) :
    shifted c hc m start ψ t - form c hc m start t = shiftWeight (c.duration : ℝ) start t • ψ := by
  simp [shifted]

/-- **The shifted residual on a cell.** Against the load plus the shifted declared load, the residual
of the shifted reference is that of the stored quadratic against the load plus `λ`, plus
`D P θ • actualResidual (massDual μ) ψ 0`. -/
theorem shifted_residual (f : StrongDual ℝ (V (point c hc) (frequency m)))
    (lam : ℝ → H (point c hc) (frequency m)) (mu : H (point c hc) (frequency m)) (t : ℝ) :
    actualResidual _ _ (f + massDual _ _ (shiftedLoad c hc m start ψ lam mu t))
        (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t) =
      actualResidual _ _ (f + massDual _ _ (lam t)) (form c hc m start t) (rate c hc m start t) +
        shiftWeight (c.duration : ℝ) start t • actualResidual _ _ (massDual _ _ mu) ψ 0 :=
  shift_residual _ _ f (lam t) mu _ _ ψ _ _

/-- **The shifted discrepancy on a cell.** -/
theorem shifted_discrepancy (t : ℝ) :
    kinematicDiscrepancy _ _ (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t) =
      discrepancy c hc m start t +
        defectProfile ((t - start) / (c.duration : ℝ)) • formPhysicalHeight _ _ ψ -
        shiftWeight (c.duration : ℝ) start t •
          normalTrace _ _ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
            (formVelocity _ _ ψ)) :=
  shift_kinematic _ _ _ _ ψ _ _

theorem shiftedLoad_memLp (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : H (point c hc) (frequency m)) :
    MemLp (shiftedLoad c hc m start ψ lam mu) 2 (timeMeasure start (start + (c.duration : ℝ))) :=
  (hlam.add (continuous_time_memLp ((defectProfile_continuous _ _).smul continuous_const))).add
    (continuous_time_memLp ((shiftWeight_continuous _ _).smul continuous_const))

/-- **The shifted charge.** For any declared load `λ` of the stored quadratic with charge `I` and
`L` above the fixed functional `actualResidual (massDual μ) ψ 0`, the residual of the shifted
reference against the load plus the shifted declared load is at most `(√I + D √(D / 945) L) ^ 2`
over the cell. -/
theorem shifted_full_charge (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : H (point c hc) (frequency m)) {I L : ℝ}
    (charged : ∫ t in start..start + (c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start t + massDual _ _ (lam t)) (form c hc m start t)
        (rate c hc m start t)‖ ^ 2 ≤ I)
    (functional : ‖actualResidual _ _ (massDual _ _ mu) ψ 0‖ ≤ L) :
    ∫ t in start..start + (c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start t + massDual _ _ (shiftedLoad c hc m start ψ lam mu t))
        (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t)‖ ^ 2 ≤
      (Real.sqrt I + (c.duration : ℝ) * Real.sqrt ((c.duration : ℝ) / 945) * L) ^ 2 := by
  set D : ℝ := (c.duration : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast hc.2
  have order : start ≤ start + D := le_add_of_nonneg_right hD.le
  have ha : start ∈ Icc start (start + D) := ⟨le_rfl, order⟩
  have hb : start + D ∈ Icc start (start + D) := ⟨order, le_rfl⟩
  set Φ := actualResidual _ _ (massDual _ _ mu) ψ 0
  have hf := continuous_time_memLp (a := start) (b := start + D) (load_continuous c hc m start)
  have hr := declared_residual_memLp _ _ hf hlam (form_continuous c hc m start)
    (rate_continuous c hc m start)
  have hU := declared_residual_memLp _ _ hf (shiftedLoad_memLp c hc m start ψ lam hlam mu)
    (shifted_continuous c hc m start ψ) (shiftedRate_continuous c hc m start ψ)
  have hg : MemLp (fun x => |shiftWeight D start x| * ‖Φ‖) 2 (timeMeasure start (start + D)) :=
    continuous_time_memLp (((shiftWeight_continuous _ _).abs).mul continuous_const)
  have pointwise (x : ℝ) : ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (shiftedLoad c hc m start ψ lam mu x))
        (shifted c hc m start ψ x) (shiftedRate c hc m start ψ x)‖ ^ 2 ≤
      (‖actualResidual _ _ (load c hc m start x + massDual _ _ (lam x)) (form c hc m start x)
        (rate c hc m start x)‖ + |shiftWeight D start x| * ‖Φ‖) ^ 2 := by
    rw [shifted_residual]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
    rw [norm_smul, Real.norm_eq_abs]
  have bound := intervalIntegral.integral_mono_on order
    (intervalIntegrable_of_time hU.norm.integrable_sq ha hb)
    (intervalIntegrable_of_time (hr.norm.add hg).integrable_sq ha hb) fun x _ => pointwise x
  have minkowski := integral_add_sq_le ha hb order hr.norm hg (fun _ => norm_nonneg _)
    (fun _ => by positivity)
  have shift : ∫ x in start..start + D, (|shiftWeight D start x| * ‖Φ‖) ^ 2 =
      ‖Φ‖ ^ 2 * (D ^ 3 / 945) := by
    rw [← shiftWeight_sq_integral hD start, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [mul_pow, sq_abs]
    ring
  have root : Real.sqrt (∫ x in start..start + D, (|shiftWeight D start x| * ‖Φ‖) ^ 2) ≤
      D * Real.sqrt (D / 945) * L := by
    rw [shift, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      show D ^ 3 / 945 = D ^ 2 * (D / 945) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hD.le]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left functional (mul_nonneg hD.le (Real.sqrt_nonneg _))
  have first := Real.sqrt_le_sqrt charged
  simp only [Pi.add_apply] at bound
  exact bound.trans (minkowski.trans (pow_le_pow_left₀ (by positivity) (add_le_add first root) 2))

/-! ### The price -/

/-- `∫ ‖D P θ • μ‖ = (D ^ 2 / 36) ‖μ‖` over the cell. -/
theorem shiftWeight_smul_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : 0 < D) (s : ℝ) (mu : E) :
    ∫ t in s..s + D, ‖shiftWeight D s t • mu‖ = D ^ 2 / 36 * ‖mu‖ := by
  have order : s ≤ s + D := le_add_of_nonneg_right hD.le
  rw [← shiftWeight_integral hD s, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le order] at ht
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (shiftWeight_nonneg hD ht.1)]

/-- **The price of the shifted load.** Over the cell the shifted declared load costs at most the
price `ρ` of `λ + p θ • ψ_v` plus `(D ^ 2 / 36) N`, `N ≥ ‖μ‖`. -/
theorem shiftedLoad_integral_le (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : H (point c hc) (frequency m)) {ρ N : ℝ}
    (price : ∫ t in start..start + (c.duration : ℝ), ‖lam t +
      defectProfile ((t - start) / (c.duration : ℝ)) •
        Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ)‖ ≤ ρ)
    (size : ‖mu‖ ≤ N) :
    ∫ t in start..start + (c.duration : ℝ), ‖shiftedLoad c hc m start ψ lam mu t‖ ≤
      ρ + (c.duration : ℝ) ^ 2 / 36 * N := by
  set D : ℝ := (c.duration : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast hc.2
  have order : start ≤ start + D := le_add_of_nonneg_right hD.le
  have ha : start ∈ Icc start (start + D) := ⟨le_rfl, order⟩
  have hb : start + D ∈ Icc start (start + D) := ⟨order, le_rfl⟩
  set v := Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ)
  have hpart : MemLp (fun t => lam t + defectProfile ((t - start) / D) • v) 2
      (timeMeasure start (start + D)) :=
    hlam.add (continuous_time_memLp ((defectProfile_continuous _ _).smul continuous_const))
  have iPart := intervalIntegrable_of_time (hpart.norm.integrable one_le_two) ha hb
  have iShift : IntervalIntegrable (fun t => ‖shiftWeight D start t • mu‖) volume start (start + D) :=
    ((shiftWeight_continuous _ _).smul continuous_const).norm.intervalIntegrable _ _
  have iLoad := intervalIntegrable_of_time
    ((shiftedLoad_memLp c hc m start ψ lam hlam mu).norm.integrable one_le_two) ha hb
  have split := intervalIntegral.integral_mono_on order iLoad (iPart.add iShift)
    fun t _ => norm_add_le (lam t + defectProfile ((t - start) / D) • v)
      (shiftWeight D start t • mu)
  rw [intervalIntegral.integral_add iPart iShift, shiftWeight_smul_integral hD] at split
  have : D ^ 2 / 36 * ‖mu‖ ≤ D ^ 2 / 36 * N :=
    mul_le_mul_of_nonneg_left size (by positivity)
  exact split.trans (add_le_add price this)

end Cell

/-! ### The direction from words -/

/-- The kinetic velocity of `Primal` words `β` per phase: the test velocity of curvature
`denote (derivativePieces (primalLocal β))` and no transverse part, as a declared load reads its
words. -/
def declaredVelocity (c : CellData) (hc : c.Valid) (m : Fin 3) (β : Fin 2 → Primal) :
    V (point c hc) (frequency m) :=
  testVelocity c hc m (fun p => denote (derivativePieces (primalLocal (β p)))) (fun _ => 0)

/-- The shift direction of `Primal` velocity words `β` and rational height words `h` per phase. -/
def shiftDirection (c : CellData) (hc : c.Valid) (m : Fin 3) (β : Fin 2 → Primal) (h : Fin 2 → ℚ) :
    W (point c hc) (frequency m) :=
  encodeForm _ _ (declaredVelocity c hc m β) (WithLp.toLp 2 fun p => (h p : ℝ))

/-- The declared words of the rate of the shift: `(β / 3, 0, 0)` at the nodes `0, 1/3, 1`, the load
`p θ β`. -/
def shiftWords (β : Fin 2 → Primal) : Fin 2 → Fin 3 → Primal := fun p => ![(1 / 3 : ℚ) • β p, 0, 0]

section Words

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)

theorem shiftDirection_velocity (β : Fin 2 → Primal) (h : Fin 2 → ℚ) :
    formVelocity _ _ (shiftDirection c hc m β h) = declaredVelocity c hc m β := rfl

theorem shiftDirection_height (β : Fin 2 → Primal) (h : Fin 2 → ℚ) :
    formPhysicalHeight _ _ (shiftDirection c hc m β h) = WithLp.toLp 2 fun p => (h p : ℝ) :=
  encodeForm_physicalHeight _ _ _ _

/-- The normal trace of the direction is the top value of its words per phase. -/
theorem shiftDirection_trace (β : Fin 2 → Primal) (h : Fin 2 → ℚ) :
    normalTrace _ _ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
      (formVelocity _ _ (shiftDirection c hc m β h))) =
      WithLp.toLp 2 fun p => ((∑ e, increments (primalLocal (β p)) e : ℚ) : ℝ) := by
  rw [shiftDirection_velocity, declaredVelocity, ← normalVelocityTrace_inclusion, normal_test]
  apply PiLp.ext
  intro p
  simp only [traceVector, PiLp.toLp_apply]
  rw [primal_canonical, trace_denote]

theorem derivativePieces_add (p q : Pieces) :
    derivativePieces (p + q) = derivativePieces p + derivativePieces q := by
  funext e
  simp only [derivativePieces, Pi.add_apply, Polynomial.derivative_add, mul_add]

theorem interpolate_add {E : Type*} [AddCommGroup E] [Module ℚ E] (a0 a1 a2 b0 b1 b2 : E) :
    interpolate (a0 + b0) (a1 + b1) (a2 + b2) = interpolate a0 a1 a2 + interpolate b0 b1 b2 := by
  funext i
  fin_cases i <;> simp [interpolate] <;> module

theorem declaredCurvature_add (a b : Fin 3 → Primal) (i : Fin 3) :
    declaredCurvature (a + b) i = declaredCurvature a i + declaredCurvature b i := by
  simp only [declaredCurvature, primalPowers, Pi.add_apply, interpolate_add, primalLocal_add,
    derivativePieces_add, denote_add]

theorem testVelocity_add (x x' : Fin 2 → L2) :
    testVelocity c hc m (fun p => x p + x' p) (fun _ => 0) =
      testVelocity c hc m x (fun _ => 0) + testVelocity c hc m x' (fun _ => 0) := by
  apply PiLp.ext
  intro p
  simp only [testVelocity, PiLp.add_apply, PiLp.toLp_apply, ← map_add]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data]

theorem testVelocity_smul (a : ℝ) (x : Fin 2 → L2) :
    testVelocity c hc m (fun p => a • x p) (fun _ => 0) = a • testVelocity c hc m x (fun _ => 0) := by
  apply PiLp.ext
  intro p
  simp only [testVelocity, PiLp.smul_apply, PiLp.toLp_apply, ← map_smul]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [data]

/-- Declared loads add with their words. -/
theorem declaredLoad_add (a b : Fin 2 → Fin 3 → Primal) (t : ℝ) :
    declaredLoad c hc m start (a + b) t =
      declaredLoad c hc m start a t + declaredLoad c hc m start b t := by
  simp only [declaredLoad, ← map_add, ← testVelocity_add]
  congr 2
  funext p
  simp only [Pi.add_apply, powerValue, declaredCurvature_add, smul_add]
  abel

/-- The words `(β / 3, 0, 0)` declare `p θ β`. -/
theorem declaredLoad_shiftWords (β : Fin 2 → Primal) (t : ℝ) :
    declaredLoad c hc m start (shiftWords β) t =
      defectProfile ((t - start) / (c.duration : ℝ)) •
        Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m β) := by
  rw [declaredLoad, declaredVelocity, ← map_smul, ← testVelocity_smul]
  congr 2
  funext p
  have curvature (i : Fin 3) : declaredCurvature (shiftWords β p) i =
      ((![1 / 3, -4 / 3, 1] i : ℚ) : ℝ) • denote (derivativePieces (primalLocal (β p))) := by
    have w0 : shiftWords β p 0 = (1 / 3 : ℚ) • β p := rfl
    have w1 : shiftWords β p 1 = 0 := rfl
    have w2 : shiftWords β p 2 = 0 := rfl
    rw [← denote_smul, ← derivativePieces_smul, ← primalLocal_smul]
    simp only [declaredCurvature, primalPowers, w0, w1, w2]
    congr 3
    fin_cases i <;> norm_num [interpolate, smul_smul]
  simp only [powerValue, curvature, smul_smul, ← add_smul, defectProfile]
  congr 1
  push_cast
  simp
  ring

/-- **The declared load of the shift from words.** The declared load of words `Λ` plus the rate
of a shift along words `β` is the declared load of `Λ + (β / 3, 0, 0)`. -/
theorem declaredLoad_shift (words : Fin 2 → Fin 3 → Primal) (β : Fin 2 → Primal) (t : ℝ) :
    declaredLoad c hc m start words t + defectProfile ((t - start) / (c.duration : ℝ)) •
        Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m β) =
      declaredLoad c hc m start (words + shiftWords β) t := by
  rw [declaredLoad_add, declaredLoad_shiftWords]

/-- Constant words declare a constant load: the kinetic velocity of the words. -/
theorem declaredLoad_constant (β : Fin 2 → Primal) (t : ℝ) :
    declaredLoad c hc m start (fun p _ => β p) t =
      Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m β) := by
  rw [declaredLoad, declaredVelocity]
  congr 2
  funext p
  have pz : primalLocal 0 = 0 := by simpa using primalLocal_smul 0 (0 : Primal)
  have zero (i : Fin 3) (hi : i ≠ 0) : declaredCurvature (fun _ => β p) i = 0 := by
    have : interpolate (β p) (β p) (β p) i = 0 := by
      fin_cases i
      · exact absurd rfl hi
      all_goals (simp [interpolate]; module)
    simp only [declaredCurvature, primalPowers, this, pz, derivativePieces_zero, denote_zero]
  simp only [powerValue, zero 1 (by decide), zero 2 (by decide), smul_zero, add_zero]
  simp only [declaredCurvature, primalPowers, interpolate]
  rfl

/-- **The size of a declared direction from the price kernel.** If the price of the constant
words `β` is at most `D N ^ 2`, `N ≥ 0`, the kinetic velocity of `β` has norm at most `N`. -/
theorem declaredVelocity_norm_le (β : Fin 2 → Primal) {N : ℝ} (word : 0 ≤ N)
    (row : (declaredKinetic c m (fun p _ => β p) : ℝ) ≤ (c.duration : ℝ) * N ^ 2) :
    ‖Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m β)‖ ≤ N := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have kinetic := declaredLoad_kinetic c hc m 0 (fun p _ => β p)
  simp only [declaredLoad_constant, intervalIntegral.integral_const, zero_add, sub_zero,
    smul_eq_mul] at kinetic
  have square : ‖Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
      (declaredVelocity c hc m β)‖ ^ 2 ≤ N ^ 2 := by
    have := kinetic.le.trans row
    exact le_of_mul_le_mul_left this hD
  exact (sq_le_sq₀ (norm_nonneg _) word).mp square

/-- **The price of the shifted load from words.** With the price row of the words
`Λ + (β / 3, 0, 0)`, `D · declaredKinetic ≤ ρ ^ 2`, `ρ ≥ 0`, and `N ≥ ‖μ‖`, the shifted declared
load of `λ = declaredLoad Λ` along `shiftDirection β h` costs at most `ρ + (D ^ 2 / 36) N`. At the
structured words `Λ = -(β / 3, 0, 0)` the first words are zero and `ρ = 0`. -/
theorem shiftedLoad_words_integral_le (words : Fin 2 → Fin 3 → Primal) (β : Fin 2 → Primal)
    (h : Fin 2 → ℚ) (mu : H (point c hc) (frequency m)) {ρ N : ℝ} (word : 0 ≤ ρ)
    (price : (c.duration : ℝ) * declaredKinetic c m (words + shiftWords β) ≤ ρ ^ 2)
    (size : ‖mu‖ ≤ N) :
    ∫ t in start..start + (c.duration : ℝ), ‖shiftedLoad c hc m start (shiftDirection c hc m β h)
      (declaredLoad c hc m start words) mu t‖ ≤ ρ + (c.duration : ℝ) ^ 2 / 36 * N := by
  refine shiftedLoad_integral_le c hc m start _ _
    (continuous_time_memLp (declaredLoad_continuous c hc m start words)) mu ?_ size
  simp only [shiftDirection_velocity, declaredLoad_shift]
  exact declaredLoad_integral_le c hc m start _ word price

end Words

/-! ### The kinematic term -/

/-- The kinematic polynomial of a phase after a height shift of rate `h p θ`: `κ - h p`. -/
def shiftedKappa (b : BlockData) (h : ℚ) : Fin 3 → ℚ := fun i => b.kappa i - h * ![1 / 3, -4 / 3, 1] i

/-- The kinematic moment of mode `m` after a height shift of rate words `h`: `modeK` with `κ - h p`
in place of `κ`. -/
def shiftedModeK (c : CellData) (m : Fin 3) (h : Fin 2 → ℚ) : ℚ :=
  ∑ p, c.duration * (parameterScales c.parameters m).R *
    scalarTimeMoment (shiftedKappa (c.block m p) (h p))

theorem shiftedKappa_curve (b : BlockData) (h : ℚ) (θ : ℝ) :
    scalarCurve (shiftedKappa b h) θ = scalarCurve b.kappa θ - h * defectProfile θ := by
  simp only [scalarCurve, shiftedKappa, powerValue, defectProfile, Rat.cast_sub, Rat.cast_mul]
  simp
  ring

/-- No height shift: `shiftedModeK` is `modeK`. -/
theorem shiftedModeK_zero (c : CellData) (m : Fin 3) : shiftedModeK c m 0 = modeK c m := by
  have unshifted (b : BlockData) : shiftedKappa b 0 = b.kappa := funext fun i => by
    simp [shiftedKappa]
  simp only [shiftedModeK, modeK, BlockData.K, Pi.zero_apply, unshifted]
  rfl

theorem shiftedModeK_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) (h : Fin 2 → ℚ) :
    0 ≤ shiftedModeK c m h :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hc.2.le
    (parameterScales_positive c.parameters hc.1 m).2.2.2.2.le) (scalar_time_nonneg _)

section Kinematic

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (ψ : W (point c hc) (frequency m))

/-- **The shifted discrepancy per phase.** With the height of `ψ` the rational words `h`, the
discrepancy of the shifted reference is `-(κ - h p)` minus `D P θ` times the trace of `ψ_v`. -/
theorem shifted_discrepancy_phase (h : Fin 2 → ℚ)
    (height : formPhysicalHeight _ _ ψ = WithLp.toLp 2 fun p => (h p : ℝ)) (t : ℝ) (p : Fin 2) :
    kinematicDiscrepancy _ _ (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t) p =
      -scalarCurve (shiftedKappa (c.block m p) (h p)) ((t - start) / (c.duration : ℝ)) -
        shiftWeight (c.duration : ℝ) start t *
          normalTrace _ _ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
            (formVelocity _ _ ψ)) p := by
  rw [shifted_discrepancy, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    discrepancy_phase, height, shiftedKappa_curve]
  simp only [smul_eq_mul]
  ring

/-- **The shifted kinematic term.** With the height of `ψ` the rational words `h` and `τ` above the
norm of the normal trace of `ψ_v`, the kinematic term of the shifted reference over the cell is at
most `√(D K_h) + (D ^ 2 / 36) √R τ`, `K_h = shiftedModeK c m h`. -/
theorem shifted_kinematic_le (h : Fin 2 → ℚ)
    (height : formPhysicalHeight _ _ ψ = WithLp.toLp 2 fun p => (h p : ℝ)) {τ : ℝ}
    (trace : ‖normalTrace _ _ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
      (formVelocity _ _ ψ))‖ ≤ τ) :
    ∫ t in start..start + (c.duration : ℝ), ‖physicalKinematicInsert (point c hc) (frequency m)
      (kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t))‖ ≤
      Real.sqrt ((c.duration : ℝ) * shiftedModeK c m h) +
        (c.duration : ℝ) ^ 2 / 36 * (Real.sqrt ((parameterScales c.parameters m).R : ℝ) * τ) := by
  set D : ℝ := (c.duration : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast hc.2
  have order : start ≤ start + D := le_add_of_nonneg_right hD.le
  set Rw : ℝ := ((parameterScales c.parameters m).R : ℝ)
  have hR : Real.sqrt (restoringWeight (point c hc) (frequency m)) = Real.sqrt Rw := by
    rw [restoring_parameter]
  set T := normalTrace _ _ (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
    (formVelocity _ _ ψ))
  set a : ℝ → PhaseVector := fun t => WithLp.toLp 2 fun p =>
    -scalarCurve (shiftedKappa (c.block m p) (h p)) ((t - start) / D)
  have ha : Continuous a := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    ((scalarCurve_continuous _).comp (by fun_prop : Continuous fun t : ℝ => (t - start) / D)).neg)
  have split (t : ℝ) : kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ t)
      (shiftedRate c hc m start ψ t) = a t - shiftWeight D start t • T := by
    apply PiLp.ext
    intro p
    rw [shifted_discrepancy_phase c hc m start ψ h height t p]
    simp only [a, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rfl
  have pointwise : ∀ t ∈ Icc start (start + D), ‖physicalKinematicInsert (point c hc) (frequency m)
      (kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t))‖ ≤
      Real.sqrt Rw * ‖a t‖ + Real.sqrt Rw * ‖T‖ * shiftWeight D start t := by
    intro t ht
    rw [physicalKinematicInsert_norm, hR, split]
    have w0 := shiftWeight_nonneg hD ht.1
    calc Real.sqrt Rw * ‖a t - shiftWeight D start t • T‖ ≤
        Real.sqrt Rw * (‖a t‖ + shiftWeight D start t * ‖T‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg w0]
      _ = _ := by ring
  have hf : Continuous fun t => Real.sqrt Rw * ‖a t‖ := continuous_const.mul ha.norm
  have hg : Continuous fun t => Real.sqrt Rw * ‖T‖ * shiftWeight D start t :=
    continuous_const.mul (shiftWeight_continuous _ _)
  have hk : Continuous fun t => ‖physicalKinematicInsert (point c hc) (frequency m)
      (kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ t) (shiftedRate c hc m start ψ t))‖ :=
    ((physicalKinematicInsert (point c hc) (frequency m)).continuous.comp
      (((formPhysicalHeight _ _).continuous.comp (shiftedRate_continuous c hc m start ψ)).sub
        ((normalTrace _ _).continuous.comp
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _).continuous.comp
            ((formVelocity _ _).continuous.comp (shifted_continuous c hc m start ψ)))))).norm
  have bound := intervalIntegral.integral_mono_on (μ := volume) order (hk.intervalIntegrable _ _)
    ((hf.add hg).intervalIntegrable _ _) pointwise
  simp only [Pi.add_apply] at bound
  have second : ∫ x in start..start + D, Real.sqrt Rw * ‖T‖ * shiftWeight D start x =
      Real.sqrt Rw * ‖T‖ * (D ^ 2 / 36) := by
    rw [intervalIntegral.integral_const_mul, shiftWeight_integral hD]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    second] at bound
  have hRw : (0 : ℝ) ≤ Rw := by
    show (0 : ℝ) ≤ ((parameterScales c.parameters m).R : ℝ)
    exact_mod_cast (parameterScales_positive c.parameters hc.1 m).2.2.2.2.le
  have squares : ∫ t in start..start + D, (Real.sqrt Rw * ‖a t‖) ^ 2 = shiftedModeK c m h := by
    set F : ℝ → ℝ := fun θ => ∑ p : Fin 2, Rw *
      scalarCurve (shiftedKappa (c.block m p) (h p)) θ ^ 2 with hF
    have pointwiseSq (t : ℝ) : (Real.sqrt Rw * ‖a t‖) ^ 2 = F ((t - start) / D) := by
      rw [mul_pow, Real.sq_sqrt hRw, PiLp.norm_sq_eq_of_L2, mul_sum]
      simp only [a, F, Real.norm_eq_abs, sq_abs, neg_sq]
    simp_rw [pointwiseSq]
    rw [physical_time_integral F D start hD.ne', hF]
    beta_reduce
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, scalar_time_denotes, shiftedModeK,
        Rat.cast_sum, Rat.cast_mul, mul_sum, Rw, hDdef]
      exact sum_congr rfl fun _ _ => by ring
    · intro p _
      exact (continuous_const.mul ((scalarCurve_continuous _).pow 2)).intervalIntegrable _ _
  have cs := integral_le_sqrt_duration order hf
  rw [add_sub_cancel_left, squares, ← Real.sqrt_mul hD.le] at cs
  have traced : Real.sqrt Rw * ‖T‖ ≤ Real.sqrt Rw * τ :=
    mul_le_mul_of_nonneg_left trace (Real.sqrt_nonneg _)
  calc _ ≤ _ := bound
    _ ≤ Real.sqrt (D * shiftedModeK c m h) + Real.sqrt Rw * τ * (D ^ 2 / 36) :=
        add_le_add cs (mul_le_mul_of_nonneg_right traced (by positivity))
    _ = _ := by ring

end Kinematic

/-! ### The drift on the shifted reference -/

section Drift

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (ψ : W (point c hc) (frequency m))

private theorem channel_memLp {a b Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖cf t‖ ≤ Cc) {C : ℝ → W (point c hc) (frequency m)}
    (hC : MemLp C 2 (timeMeasure a b)) :
    MemLp (fun x => driftChannel (point c hc) (frequency m) (cf x) (C x)) 2 (timeMeasure a b) :=
  (InnerProductSpace.toDual ℝ (H (point c hc) (frequency m))).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (bilinear_memLp (driftVolume (point c hc) (frequency m))
      (stateInclusion (point c hc) (frequency m)) measurable bounded hC)

/-- **The mismatch of the shifted reference.** For drift coefficients bounded on the cell and any
square integrable `λ`, the mismatch of the shifted declared load on the shifted reference is at
most the mismatch of `λ + p θ • ψ_v` on the stored quadratic plus `∫ D P ‖driftChannel ψ - μ‖`. -/
theorem shiftedMismatch_le {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : H (point c hc) (frequency m)) :
    declaredMismatch _ _ start (start + (c.duration : ℝ)) cf (shifted c hc m start ψ)
        (shiftedLoad c hc m start ψ lam mu) ≤
      cellMismatch c hc m start cf (fun t => lam t + defectProfile ((t - start) / (c.duration : ℝ)) •
          Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ)) +
        ∫ t in start..start + (c.duration : ℝ),
          shiftWeight (c.duration : ℝ) start t *
            ‖driftChannel _ _ (cf t) ψ - poloidalH (point c hc) (frequency m) mu‖ := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right hD.le
  have ha : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have hb : start + (c.duration : ℝ) ∈ Icc start (start + (c.duration : ℝ)) := ⟨order, le_rfl⟩
  have hlam' : MemLp (fun t => lam t + defectProfile ((t - start) / (c.duration : ℝ)) •
      Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ)) 2
      (timeMeasure start (start + (c.duration : ℝ))) :=
    hlam.add (continuous_time_memLp ((defectProfile_continuous _ _).smul continuous_const))
  have hA := (channel_memLp c hc m cf measurable bounded
    (continuous_time_memLp (form_continuous c hc m start))).sub
    ((poloidalH (point c hc) (frequency m)).comp_memLp' hlam')
  have hU := (channel_memLp c hc m cf measurable bounded
    (continuous_time_memLp (shifted_continuous c hc m start ψ))).sub
    ((poloidalH (point c hc) (frequency m)).comp_memLp'
      (shiftedLoad_memLp c hc m start ψ lam hlam mu))
  have hB := (channel_memLp c hc m cf measurable bounded (memLp_const ψ)).sub
    (memLp_const (poloidalH (point c hc) (frequency m) mu))
  have iA := intervalIntegrable_of_time (hA.norm.integrable one_le_two) ha hb
  have iU := intervalIntegrable_of_time (hU.norm.integrable one_le_two) ha hb
  have iB := (intervalIntegrable_of_time (hB.norm.integrable one_le_two) ha hb).continuousOn_mul
    (shiftWeight_continuous (c.duration : ℝ) start).continuousOn
  refine (intervalIntegral.integral_mono_on (μ := volume) order iU (iA.add iB) ?_).trans
    (le_of_eq (intervalIntegral.integral_add iA iB))
  intro x hx
  have split : driftChannel (point c hc) (frequency m) (cf x) (shifted c hc m start ψ x) -
      poloidalH (point c hc) (frequency m) (shiftedLoad c hc m start ψ lam mu x) =
      (driftChannel (point c hc) (frequency m) (cf x) (form c hc m start x) -
        poloidalH (point c hc) (frequency m) (lam x + defectProfile ((x - start) / (c.duration : ℝ)) •
          Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ))) +
      shiftWeight (c.duration : ℝ) start x • (driftChannel (point c hc) (frequency m) (cf x) ψ -
        poloidalH (point c hc) (frequency m) mu) := by
    simp only [shifted, shiftedLoad, driftChannel_shift, map_add, map_smul, smul_sub]
    abel
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [split]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (shiftWeight_nonneg hD hx.1)]

/-- **The rank-one part of the mismatch.** `∫ D P ‖driftChannel ψ - μ‖` is at most `(4/81) D` times
the integral of the channel of `ψ` plus `(D ^ 2 / 36) ‖μ‖`. -/
theorem shiftedMismatch_rank_le {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (mu : H (point c hc) (frequency m)) :
    ∫ t in start..start + (c.duration : ℝ), shiftWeight (c.duration : ℝ) start t *
        ‖driftChannel _ _ (cf t) ψ - poloidalH (point c hc) (frequency m) mu‖ ≤
      4 / 81 * (c.duration : ℝ) * (∫ t in start..start + (c.duration : ℝ),
          ‖driftChannel (point c hc) (frequency m) (cf t) ψ‖) +
        (c.duration : ℝ) ^ 2 / 36 * ‖mu‖ := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right hD.le
  have ha : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have hb : start + (c.duration : ℝ) ∈ Icc start (start + (c.duration : ℝ)) := ⟨order, le_rfl⟩
  have hC := channel_memLp c hc m cf measurable bounded (memLp_const ψ)
  have iC := intervalIntegrable_of_time (hC.norm.integrable one_le_two) ha hb
  have iB := (intervalIntegrable_of_time ((hC.sub (memLp_const (poloidalH (point c hc) (frequency m)
    mu))).norm.integrable one_le_two) ha hb).continuousOn_mul
      (shiftWeight_continuous (c.duration : ℝ) start).continuousOn
  have iW : IntervalIntegrable (fun x => shiftWeight (c.duration : ℝ) start x * ‖mu‖) volume start
      (start + (c.duration : ℝ)) :=
    ((shiftWeight_continuous _ _).mul continuous_const).intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_on (μ := volume) order iB
    ((iC.const_mul (4 / 81 * (c.duration : ℝ))).add iW) (by
      intro x hx
      have w0 := shiftWeight_nonneg hD hx.1
      have w1 := shiftWeight_le hD hx.2
      have triangle := (norm_sub_le (driftChannel (point c hc) (frequency m) (cf x) ψ)
        (poloidalH (point c hc) (frequency m) mu)).trans (add_le_add le_rfl (poloidalH_norm_le _ _ mu))
      have n0 := norm_nonneg (driftChannel (point c hc) (frequency m) (cf x) ψ)
      change shiftWeight (c.duration : ℝ) start x *
          ‖driftChannel (point c hc) (frequency m) (cf x) ψ - poloidalH (point c hc) (frequency m) mu‖ ≤
        4 / 81 * (c.duration : ℝ) * ‖driftChannel (point c hc) (frequency m) (cf x) ψ‖ +
          shiftWeight (c.duration : ℝ) start x * ‖mu‖
      nlinarith [mul_le_mul_of_nonneg_left triangle w0, mul_le_mul_of_nonneg_right w1 n0])
  rw [intervalIntegral.integral_add (iC.const_mul _) iW, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, shiftWeight_integral hD] at bound
  exact bound

private theorem traction_memLp {a b Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖cf t‖ ≤ Cc) {C : ℝ → W (point c hc) (frequency m)}
    (hC : MemLp C 2 (timeMeasure a b)) :
    MemLp (fun x => tangential (point c hc) (frequency m) (surface (cf x))
      (formPhysicalHeight (point c hc) (frequency m) (C x))) 2 (timeMeasure a b) :=
  bilinear_memLp ((tangential (point c hc) (frequency m)).bilinearComp surface
    (ContinuousLinearMap.id ℝ _)) (formPhysicalHeight (point c hc) (frequency m)) measurable bounded hC

/-- **The traction root of the shifted reference.** For drift coefficients bounded on the cell the
traction root of the shifted reference is at most that of the stored quadratic plus `(4/81) D` times
the traction root of the constant reference `ψ`. -/
theorem shiftedTraction_le {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc) :
    tractionRoot _ _ start (start + (c.duration : ℝ)) cf (shifted c hc m start ψ) ≤
      cellTraction c hc m start cf +
        4 / 81 * (c.duration : ℝ) * tractionRoot _ _ start (start + (c.duration : ℝ)) cf
          (fun _ => ψ) := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right hD.le
  have ha : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have hb : start + (c.duration : ℝ) ∈ Icc start (start + (c.duration : ℝ)) := ⟨order, le_rfl⟩
  have hU := traction_memLp c hc m cf measurable bounded
    (continuous_time_memLp (shifted_continuous c hc m start ψ))
  have hA := traction_memLp c hc m cf measurable bounded
    (continuous_time_memLp (form_continuous c hc m start))
  have hB := traction_memLp c hc m cf measurable bounded (memLp_const ψ)
  have hg := hB.norm.const_mul (4 / 81 * (c.duration : ℝ))
  have bound := intervalIntegral.integral_mono_on (μ := volume) order
    (intervalIntegrable_of_time hU.norm.integrable_sq ha hb)
    (intervalIntegrable_of_time (hA.norm.add hg).integrable_sq ha hb) (by
      intro x hx
      have w0 := shiftWeight_nonneg hD hx.1
      have w1 := shiftWeight_le hD hx.2
      simp only [Pi.add_apply, shifted, map_add, map_smul]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg w0]
      exact mul_le_mul_of_nonneg_right w1 (norm_nonneg _))
  have minkowski := integral_add_sq_le ha hb order hA.norm hg (fun _ => norm_nonneg _)
    (fun _ => by positivity)
  simp only [Pi.add_apply] at bound
  have scaled : Real.sqrt (∫ x in start..start + (c.duration : ℝ), (4 / 81 * (c.duration : ℝ) *
      ‖tangential (point c hc) (frequency m) (surface (cf x))
        (formPhysicalHeight (point c hc) (frequency m) ψ)‖) ^ 2) =
      4 / 81 * (c.duration : ℝ) * tractionRoot _ _ start (start + (c.duration : ℝ)) cf
        (fun _ => ψ) := by
    unfold tractionRoot
    have square : (fun x => (4 / 81 * (c.duration : ℝ) * ‖tangential (point c hc) (frequency m)
        (surface (cf x)) (formPhysicalHeight (point c hc) (frequency m) ψ)‖) ^ 2) =
        fun x => (4 / 81 * (c.duration : ℝ)) ^ 2 * ‖tangential (point c hc) (frequency m)
          (surface (cf x)) (formPhysicalHeight (point c hc) (frequency m) ψ)‖ ^ 2 :=
      funext fun _ => mul_pow _ _ _
    rw [square, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  unfold cellTraction
  rw [← scaled]
  unfold tractionRoot
  exact Real.sqrt_le_iff.mpr ⟨by positivity, bound.trans minkowski⟩

end Drift

/-! ### No wind -/

/-- With no drift the traction root vanishes. -/
theorem tractionRoot_calm (p : Point) (k : Frequency) (a b : ℝ) (C : ℝ → W p k) :
    tractionRoot p k a b (fun _ => 0) C = 0 := by
  simp [tractionRoot]

/-- With no drift the mismatch of a square integrable declared load is at most its integral. -/
theorem declaredMismatch_calm (p : Point) (k : Frequency) {a b : ℝ} (order : a ≤ b)
    (C : ℝ → W p k) (lam : ℝ → H p k) (hlam : MemLp lam 2 (timeMeasure a b)) :
    declaredMismatch p k a b (fun _ => 0) C lam ≤ ∫ t in a..b, ‖lam t‖ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, order⟩
  have hb : b ∈ Icc a b := ⟨order, le_rfl⟩
  unfold declaredMismatch
  simp only [driftChannel_zero, zero_sub, norm_neg]
  exact intervalIntegral.integral_mono_on order
    (intervalIntegrable_of_time (((poloidalH p k).comp_memLp' hlam).norm.integrable one_le_two)
      ha hb)
    (intervalIntegrable_of_time (hlam.norm.integrable one_le_two) ha hb)
    fun t _ => poloidalH_norm_le p k _

/-! ### The functional from a constant packet -/

/-- The constant packet of a shift: the parameters and duration of `c`; at the three nodes the
poloidal words `β`, no transverse words and the height words `h` on every mode; the dual words
`dual`; no traction. Its stored quadratic is the constant `shiftDirection`. -/
def shiftPacket (c : CellData) (β : Fin 3 → Fin 2 → Primal) (h : Fin 3 → Fin 2 → ℚ)
    (dual : Fin 3 → DualValues) : CellData where
  parameters := c.parameters
  duration := c.duration
  states := fun _ => { poloidal := β, transverse := fun _ _ => 0, height := h }
  dual := dual
  endpointLoad := fun _ _ _ _ => 0

theorem shiftPacket_valid {c : CellData} (hc : c.Valid) (β : Fin 3 → Fin 2 → Primal)
    (h : Fin 3 → Fin 2 → ℚ) (dual : Fin 3 → DualValues) : (shiftPacket c β h dual).Valid := hc

theorem interpolate_const {E : Type*} [AddCommGroup E] [Module ℚ E] (a : E) :
    interpolate a a a = ![a, 0, 0] := by
  funext i
  fin_cases i
  · rfl
  all_goals (simp [interpolate]; module)

theorem primalLocal_zero : primalLocal 0 = 0 := by simpa using primalLocal_smul 0 (0 : Primal)

theorem encodeForm_zero (p : Point) (k : Frequency) : encodeForm p k 0 0 = 0 := by
  apply form_ext p k
  · rfl
  · simp [encodeForm_heightEnergy]

section Packet

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (β : Fin 3 → Fin 2 → Primal)
  (h : Fin 3 → Fin 2 → ℚ) (dual : Fin 3 → DualValues)

theorem shiftPacket_coefficient (i : Fin 3) :
    coefficient (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m i =
      ![shiftDirection (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m (β m) (h m),
        0, 0] i := by
  have curvature (p : Fin 2) (j : Fin 3) :
      (((shiftPacket c β h dual).block m p).c j) =
        ![denote (derivativePieces (primalLocal (β m p))), 0, 0] j := by
    simp only [BlockData.c, BlockData.V, primalPowers, CellData.block, shiftPacket]
    rw [interpolate_const]
    fin_cases j <;> simp [primalLocal_zero, derivativePieces_zero, denote_zero]
  have rotation (p : Fin 2) (j : Fin 3) : (((shiftPacket c β h dual).block m p).d j) = 0 := by
    simp only [BlockData.d, BlockData.rotation, primalPowers, CellData.block, shiftPacket]
    rw [interpolate_const]
    fin_cases j <;> simp [primalLocal_zero, derivativePieces_zero, denote_zero]
  have height (p : Fin 2) (j : Fin 3) :
      (scalarPowers ((shiftPacket c β h dual).block m p).eta j : ℝ) = ![(h m p : ℝ), 0, 0] j := by
    simp only [scalarPowers, CellData.block, shiftPacket]
    rw [interpolate_const]
    fin_cases j <;> simp
  fin_cases i
  · simp only [coefficient, velocityCoefficient, heightCoefficient, curvature, rotation, height]
    rfl
  all_goals
    simp only [coefficient, velocityCoefficient, heightCoefficient, curvature, rotation, height]
    have z : (WithLp.toLp 2 ![(0 : L2), 0] : PiLp 2 (fun _ : Fin 2 => L2)) = 0 := by
      apply PiLp.ext
      intro j
      fin_cases j <;> rfl
    simp [data, z]
    exact encodeForm_zero _ _

/-- The stored quadratic of the constant packet is the shift direction at every time. -/
theorem shiftPacket_form (start t : ℝ) :
    form (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m start t =
      shiftDirection (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m (β m) (h m) := by
  unfold form powerValue
  rw [shiftPacket_coefficient c hc m β h dual 0, shiftPacket_coefficient c hc m β h dual 1,
    shiftPacket_coefficient c hc m β h dual 2]
  simp

/-- The constant packet does not move. -/
theorem shiftPacket_rate (start t : ℝ) :
    rate (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m start t = 0 := by
  unfold rate powerRate
  rw [shiftPacket_coefficient c hc m β h dual 1, shiftPacket_coefficient c hc m β h dual 2]
  simp

/-- The constant packet carries no traction. -/
theorem shiftPacket_load (start t : ℝ) :
    load (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m start t = 0 := by
  have zero (j : Fin 3) (θ : ℝ) : surfaceVector (shiftPacket c β h dual) m j θ = 0 := by
    apply PiLp.ext
    intro p
    simp [surfaceVector, shiftPacket, affinePowers, scalarCurve, powerValue]
  simp [load, zero, transverseWork, tractionLoad]

/-- **The functional from the declared charge of a constant packet.** If the declared charge of the
constant packet of the words `β`, `h` (any dual words) against the constant words `μw` is at most
`D L ^ 2`, `L ≥ 0`, then `L` bounds the fixed functional of the shift:
`‖actualResidual (massDual μ) (shiftDirection β h) 0‖ ≤ L`, `μ` the kinetic velocity of `μw`. -/
theorem shiftPacket_functional (μw : Fin 2 → Primal) {L : ℝ} (word : 0 ≤ L)
    (row : (modeDeclaredI (shiftPacket c β h dual) m (fun p _ => μw p) : ℝ) ≤
      (c.duration : ℝ) * L ^ 2) :
    ‖actualResidual (point c hc) (frequency m) (massDual (point c hc) (frequency m)
        (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m μw)))
      (shiftDirection c hc m (β m) (h m)) 0‖ ≤ L := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have charge := declared_full_charge (shiftPacket c β h dual) (shiftPacket_valid hc β h dual) m 0
    (fun p _ => μw p)
  simp only [shiftPacket_load c hc m β h dual, shiftPacket_rate c hc m β h dual,
    shiftPacket_form c hc m β h dual, declaredLoad_constant, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at charge
  have square := le_of_mul_le_mul_left (charge.trans row) hD
  exact (sq_le_sq₀ (norm_nonneg _) word).mp square

end Packet

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredShift

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.defectProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.defectProfile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_one

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_third

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_sq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftProfile_sq_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.defectProfile_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.defectProfile_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_start

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_stop

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_sq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_sq_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shift_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shift_residual

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shift_kinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shift_kinematic

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.driftChannel_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.driftChannel_shift

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedRate

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_derivative

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedRate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedRate_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_start

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_stop

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_sub_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_sub_form

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_residual

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_discrepancy

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_full_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_full_charge

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_smul_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWeight_smul_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_integral_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredVelocity

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftWords

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_velocity

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_height

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftDirection_trace

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.derivativePieces_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.derivativePieces_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.interpolate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.interpolate_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredCurvature_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredCurvature_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.testVelocity_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.testVelocity_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.testVelocity_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.testVelocity_smul

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_shiftWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_shiftWords

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_shift

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredLoad_constant

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredVelocity_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredVelocity_norm_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_words_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedLoad_words_integral_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedKappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedKappa

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedKappa_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedKappa_curve

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedModeK_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_discrepancy_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_discrepancy_phase

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_kinematic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shifted_kinematic_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedMismatch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedMismatch_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedMismatch_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedMismatch_rank_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedTraction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftedTraction_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.tractionRoot_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.tractionRoot_calm

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredMismatch_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.declaredMismatch_calm

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_valid

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.interpolate_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.interpolate_const

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.primalLocal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.primalLocal_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.encodeForm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.encodeForm_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_coefficient

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_form

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_rate

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_load

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShift.shiftPacket_functional
