import Navier.Semantics.TractionCapBoundary
import Navier.Semantics.TractionCapStationaryFootprint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A uniform physical-height envelope from periodic normalized L² error and
independently admitted global Euclidean slope bounds. Disk averages use the
whole translated disk, including points across a centered coordinate seam.
No slope, strong-solution, or optical-branch admission follows from energy. -/

namespace Navier.Semantics.FreeSurfaceOpticalHeight

open Set MeasureTheory TractionCapBoundary TractionCapStationaryMoments
open scoped ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def physicalPoint (L0 : ℝ) (x : Point) : Horizontal := L0 • WithLp.toLp 2 x

def angularPoint (L0 : ℝ) (X : Horizontal) : Point := WithLp.ofLp (L0⁻¹ • X)

def fundamentalArea (L0 : ℝ) : ℝ := (period * L0) ^ 2

def axis (i : Fin 2) : Horizontal := WithLp.toLp 2 (Pi.single i 1)

def PeriodicPhysical (L0 : ℝ) (f : Horizontal → ℝ) : Prop :=
  ∀ (i : Fin 2) (X : Horizontal), f (X + (period * L0) • axis i) = f X

def PeriodicAngular (f : Point → ℝ) : Prop :=
  (∀ v : ℝ, Function.Periodic (fun u => f ![u, v]) period) ∧
    (∀ u : ℝ, Function.Periodic (fun v => f ![u, v]) period)

def angularDisk (R : ℝ) : Set Point :=
  (WithLp.toLp 2 : Point → Horizontal) ⁻¹' Metric.ball 0 R

def diskKernel (R : ℝ) : Point → ℝ :=
  (angularDisk R).indicator (fun _ => period ^ 2 / (Real.pi * R ^ 2))

def diskAverage (L0 r : ℝ) (X : Horizontal) (q : Horizontal → ℝ) : ℝ :=
  ∫ x, diskKernel (r / L0) x * q (X + physicalPoint L0 x) ∂area

def errorRMS (L0 : ℝ) (q : Horizontal → ℝ) : ℝ :=
  Real.sqrt (∫ x, q (physicalPoint L0 x) ^ 2 ∂area)

theorem physicalPoint_apply (L0 : ℝ) (x : Point) (i : Fin 2) :
    physicalPoint L0 x i = L0 * x i := rfl

theorem physicalPoint_continuous (L0 : ℝ) : Continuous (physicalPoint L0) := by
  unfold physicalPoint
  fun_prop

theorem physicalPoint_add (L0 : ℝ) (x y : Point) :
    physicalPoint L0 (x + y) = physicalPoint L0 x + physicalPoint L0 y := by
  ext i
  simp [physicalPoint]

theorem physicalPoint_angularPoint {L0 : ℝ} (hL : L0 ≠ 0) (X : Horizontal) :
    physicalPoint L0 (angularPoint L0 X) = X := by
  ext i
  simp [physicalPoint, angularPoint, hL]

theorem angularPoint_physicalPoint {L0 : ℝ} (hL : L0 ≠ 0) (x : Point) :
    angularPoint L0 (physicalPoint L0 x) = x := by
  ext i
  simp [physicalPoint, angularPoint, hL]

/-- The norm here is the Euclidean physical norm; no sup norm on `Point` is used. -/
theorem physicalPoint_norm {L0 : ℝ} (hL : 0 ≤ L0) (x : Point) :
    ‖physicalPoint L0 x‖ = L0 * ‖(WithLp.toLp 2 x : Horizontal)‖ := by
  simp [physicalPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]

theorem fundamentalArea_pos {L0 : ℝ} (hL : 0 < L0) : 0 < fundamentalArea L0 := by
  exact sq_pos_of_pos (mul_pos period_pos hL)

theorem sqrt_fundamentalArea {L0 : ℝ} (hL : 0 ≤ L0) :
    Real.sqrt (fundamentalArea L0) = period * L0 := by
  rw [fundamentalArea, Real.sqrt_sq (mul_nonneg period_pos.le hL)]

/-- A differentiable global Euclidean gradient admission supplies the precise
Lipschitz admission used by the disk estimate. It remains independent of energy. -/
theorem lipschitz_of_gradient (f : Horizontal → ℝ) (gradient : Horizontal → Horizontal)
    (P : NNReal) (derivative : ∀ X, HasFDerivAt f (innerSL ℝ (gradient X)) X)
    (bound : ∀ X, ‖gradient X‖ ≤ (P : ℝ)) : LipschitzWith P f := by
  apply lipschitzWith_of_nnnorm_fderiv_le (fun X => (derivative X).differentiableAt)
  intro X
  change ‖fderiv ℝ f X‖ ≤ (P : ℝ)
  rw [(derivative X).fderiv, innerSL_apply_norm]
  exact bound X

theorem periodicPhysical_sub {L0 : ℝ} {f g : Horizontal → ℝ}
    (hf : PeriodicPhysical L0 f) (hg : PeriodicPhysical L0 g) :
    PeriodicPhysical L0 (fun X => f X - g X) := by
  intro i X
  change f (X + (period * L0) • axis i) - g (X + (period * L0) • axis i) = f X - g X
  rw [hf i X, hg i X]

theorem periodicPhysical_angular {L0 : ℝ} {f : Horizontal → ℝ}
    (hf : PeriodicPhysical L0 f) : PeriodicAngular (fun x => f (physicalPoint L0 x)) := by
  constructor
  · intro v u
    have shift : physicalPoint L0 (![u + period, v] : Point) =
        physicalPoint L0 (![u, v] : Point) + (period * L0) • axis 0 := by
      ext i
      fin_cases i
      · simp [physicalPoint, axis]
        ring
      · simp [physicalPoint, axis]
    change f (physicalPoint L0 ![u + period, v]) = f (physicalPoint L0 ![u, v])
    rw [shift, hf 0]
  · intro u v
    have shift : physicalPoint L0 (![u, v + period] : Point) =
        physicalPoint L0 (![u, v] : Point) + (period * L0) • axis 1 := by
      ext i
      fin_cases i
      · simp [physicalPoint, axis]
      · simp [physicalPoint, axis]
        ring
    change f (physicalPoint L0 ![u, v + period]) = f (physicalPoint L0 ![u, v])
    rw [shift, hf 1]

private theorem interval_mean_translate (f : ℝ → ℝ) (hp : Function.Periodic f period)
    (c : ℝ) : (∫ u in (-Real.pi)..Real.pi, f (u + c)) =
      ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [intervalIntegral.integral_comp_add_right]
  have h := hp.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  have right : -Real.pi + c + period = Real.pi + c := by unfold period; ring
  have centered : -Real.pi + period = Real.pi := by unfold period; ring
  simpa only [right, centered] using h

/-- Translation preserves the normalized full-period integral. The translated
integrand is evaluated across seams; it is never restricted to a cell fragment. -/
theorem integral_translate (f : Point → ℝ) (hc : Continuous f) (hp : PeriodicAngular f)
    (c : Point) : (∫ x, f (x + c) ∂area) = ∫ x, f x ∂area := by
  have inner (u : ℝ) : (∫ v in (-Real.pi)..Real.pi, f (![u, v] + c)) =
      ∫ v in (-Real.pi)..Real.pi, f ![u + c 0, v] := by
    have point (v : ℝ) : (![u, v] : Point) + c = ![u + c 0, v + c 1] := by
      ext i
      fin_cases i <;> rfl
    simp_rw [point]
    exact interval_mean_translate _ (hp.2 (u + c 0)) (c 1)
  have outer : Function.Periodic
      (fun u : ℝ => period⁻¹ * ∫ v in (-Real.pi)..Real.pi, f ![u, v]) period := by
    intro u
    apply congrArg (fun z : ℝ => period⁻¹ * z)
    apply intervalIntegral.integral_congr
    intro v _hv
    exact hp.1 v u
  rw [integral_area (by fun_prop), integral_area hc]
  calc
    _ = period⁻¹ * ∫ u in (-Real.pi)..Real.pi,
        period⁻¹ * ∫ v in (-Real.pi)..Real.pi, f ![u + c 0, v] := by
      congr 1
      apply intervalIntegral.integral_congr
      intro u _hu
      change period⁻¹ * (∫ v in (-Real.pi)..Real.pi, f (![u, v] + c)) = _
      rw [inner u]
    _ = _ := by rw [interval_mean_translate _ outer]


theorem angularDisk_measurable (R : ℝ) : MeasurableSet (angularDisk R) := by
  apply MeasurableSet.preimage measurableSet_ball
  exact (by fun_prop : Continuous (WithLp.toLp 2 : Point → Horizontal)).measurable

/-- An increment disk fits in a full fundamental cell. Its physical translate
can cross any seam because the field, not the disk, is translated. -/
theorem angularDisk_subset_centeredCell {R : ℝ} (hR : R ≤ Real.pi) :
    angularDisk R ⊆ TractionCapStationaryFootprint.centeredCell := by
  intro x hx i _hi
  have hn : ‖(WithLp.toLp 2 x : Horizontal)‖ < R := by
    simpa only [angularDisk, mem_preimage, Metric.mem_ball, dist_zero_right] using hx
  have hc : |x i| ≤ ‖(WithLp.toLp 2 x : Horizontal)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x : Horizontal) i
  have ha := abs_le.mp hc
  constructor <;> linarith

theorem angularDisk_volume (R : ℝ) :
    volume (angularDisk R) = ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi := by
  rw [angularDisk, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  exact EuclideanSpace.volume_ball_fin_two _ _

theorem angularDisk_area {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi) :
    area.real (angularDisk R) = R ^ 2 / (4 * Real.pi) := by
  rw [measureReal_def, TractionCapStationaryFootprint.area_eq_normalized_restrict,
    Measure.smul_apply, Measure.restrict_apply (angularDisk_measurable R),
    inter_eq_left.mpr (angularDisk_subset_centeredCell hR), angularDisk_volume]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal hR0.le]
  unfold period
  field_simp
  ring

theorem diskKernel_nonneg (R : ℝ) (x : Point) : 0 ≤ diskKernel R x := by
  by_cases hx : x ∈ angularDisk R
  · simp only [diskKernel, Set.indicator_of_mem hx]
    positivity
  · simp [diskKernel, hx]

theorem diskKernel_memLp (R : ℝ) : MemLp (diskKernel R) 2 area := by
  let C := period ^ 2 / (Real.pi * R ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply MemLp.of_bound ((measurable_const.indicator (angularDisk_measurable R)).aestronglyMeasurable) C
  apply Filter.Eventually.of_forall
  intro x
  change ‖(angularDisk R).indicator (fun _ => C) x‖ ≤ C
  by_cases hx : x ∈ angularDisk R
  · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hC]
    exact le_rfl
  · simpa only [Set.indicator_of_notMem hx, norm_zero] using hC

theorem diskKernel_mass {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi) :
    (∫ x, diskKernel R x ∂area) = 1 := by
  rw [diskKernel, integral_indicator_const _ (angularDisk_measurable R),
    angularDisk_area hR0 hR, smul_eq_mul]
  unfold period
  field_simp
  ring

theorem diskKernel_square_integral {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi) :
    (∫ x, diskKernel R x ^ 2 ∂area) = period ^ 2 / (Real.pi * R ^ 2) := by
  have identity : (fun x => diskKernel R x ^ 2) =
      (angularDisk R).indicator (fun _ => (period ^ 2 / (Real.pi * R ^ 2)) ^ 2) := by
    funext x
    by_cases hx : x ∈ angularDisk R <;> simp [diskKernel, hx]
  rw [identity, integral_indicator_const _ (angularDisk_measurable R),
    angularDisk_area hR0 hR, smul_eq_mul]
  unfold period
  field_simp
  ring


theorem periodicAngular_square {f : Point → ℝ} (hf : PeriodicAngular f) :
    PeriodicAngular (fun x => f x ^ 2) := by
  constructor
  · intro v u
    exact congrArg (fun z : ℝ => z ^ 2) (hf.1 v u)
  · intro u v
    exact congrArg (fun z : ℝ => z ^ 2) (hf.2 u v)

/-- The normalized error energy is independent of the physical center,
including centers on either side of the original angular seams. -/
theorem square_integral_translate {L0 : ℝ} (hL : L0 ≠ 0) (q : Horizontal → ℝ)
    (hc : Continuous q) (hp : PeriodicPhysical L0 q) (X : Horizontal) :
    (∫ x, q (X + physicalPoint L0 x) ^ 2 ∂area) =
      ∫ x, q (physicalPoint L0 x) ^ 2 ∂area := by
  let c := angularPoint L0 X
  have identity : (fun x => q (X + physicalPoint L0 x) ^ 2) =
      (fun x => q (physicalPoint L0 (x + c)) ^ 2) := by
    funext x
    rw [physicalPoint_add, physicalPoint_angularPoint hL, add_comm]
  rw [identity]
  exact integral_translate (fun x => q (physicalPoint L0 x) ^ 2)
    ((hc.comp (physicalPoint_continuous L0)).pow 2)
    (periodicAngular_square (periodicPhysical_angular hp)) c

theorem diskKernel_l2_norm {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi) :
    ‖(diskKernel_memLp R).toLp (diskKernel R)‖ = period / (Real.sqrt Real.pi * R) := by
  have squared := TractionCapStationaryFootprint.scalar_l2_norm_sq
    (diskKernel R) (diskKernel_memLp R)
  rw [diskKernel_square_integral hR0 hR] at squared
  have rhs_nonneg : 0 ≤ period / (Real.sqrt Real.pi * R) :=
    div_nonneg period_pos.le (mul_nonneg (Real.sqrt_nonneg _) hR0.le)
  have rhs_square : (period / (Real.sqrt Real.pi * R)) ^ 2 =
      period ^ 2 / (Real.pi * R ^ 2) := by
    simp only [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  nlinarith [norm_nonneg ((diskKernel_memLp R).toLp (diskKernel R))]

theorem disk_pairing_le {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi)
    (f : Point → ℝ) (hf : MemLp f 2 area) :
    (∫ x, diskKernel R x * |f x| ∂area) ≤
      (period / (Real.sqrt Real.pi * R)) * Real.sqrt (∫ x, f x ^ 2 ∂area) := by
  have holder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using diskKernel_memLp R)
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
  have product : (∫ x, ‖diskKernel R x‖ * ‖f x‖ ∂area) ≤
      ‖(diskKernel_memLp R).toLp (diskKernel R)‖ * ‖hf.toLp f‖ := by
    rw [TractionCapStationaryFootprint.scalar_l2_norm,
      TractionCapStationaryFootprint.scalar_l2_norm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two, one_div, Real.norm_eq_abs, sq_abs] using holder
  have identity : (fun x => ‖diskKernel R x‖ * ‖f x‖) =
      (fun x => diskKernel R x * |f x|) := by
    funext x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (diskKernel_nonneg R x)]
  rw [identity, diskKernel_l2_norm hR0 hR, TractionCapStationaryFootprint.scalar_l2_norm] at product
  exact product

private theorem pointwise_disk_bound {L0 r : ℝ} (hL : 0 < L0)
    (q : Horizontal → ℝ) (C : NNReal) (hq : LipschitzWith C q) (X : Horizontal)
    {x : Point} (hx : x ∈ angularDisk (r / L0)) :
    |q X| - (C : ℝ) * r ≤ |q (X + physicalPoint L0 x)| := by
  have hn : ‖(WithLp.toLp 2 x : Horizontal)‖ < r / L0 := by
    simpa only [angularDisk, mem_preimage, Metric.mem_ball, dist_zero_right] using hx
  have distance : dist X (X + physicalPoint L0 x) ≤ r := by
    rw [dist_eq_norm, show X - (X + physicalPoint L0 x) = -physicalPoint L0 x by abel,
      norm_neg, physicalPoint_norm hL.le]
    have h := (lt_div_iff₀ hL).mp hn
    nlinarith
  have error := hq.dist_le_mul_of_le distance
  change |q X - q (X + physicalPoint L0 x)| ≤ (C : ℝ) * r at error
  have triangle := abs_add_le (q X - q (X + physicalPoint L0 x)) (q (X + physicalPoint L0 x))
  rw [sub_add_cancel] at triangle
  linarith

/-- Pointwise height follows from a whole translated disk and a global
Lipschitz admission. The normalized L² integral remains the original full-cell
integral even when the physical disk crosses a periodic seam. -/
theorem uniform_height_envelope {L0 r E0 : ℝ} (hL : 0 < L0) (hr : 0 < r)
    (hrmax : r ≤ Real.pi * L0) (q : Horizontal → ℝ) (C : NNReal)
    (hq : LipschitzWith C q) (periodic : PeriodicPhysical L0 q)
    (hE0 : 0 ≤ E0)
    (square_bound : (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) ≤ E0 ^ 2) :
    ∀ X, |q X| ≤ (C : ℝ) * r +
      Real.sqrt (fundamentalArea L0) * E0 / (Real.sqrt Real.pi * r) := by
  intro X
  have hR0 : 0 < r / L0 := div_pos hr hL
  have hR : r / L0 ≤ Real.pi := (div_le_iff₀ hL).mpr hrmax
  let f : Point → ℝ := fun x => q (X + physicalPoint L0 x)
  have hc : Continuous f := hq.continuous.comp (continuous_const.add (physicalPoint_continuous L0))
  have hf : MemLp f 2 area := continuous_memLp hc
  have hk : Integrable (diskKernel (r / L0)) area :=
    MemLp.integrable (by norm_num) (diskKernel_memLp _)
  have hprod : Integrable (fun x => diskKernel (r / L0) x * |f x|) area :=
    memLp_one_iff_integrable.mp ((continuous_memLp hc.abs).mul (diskKernel_memLp _))
  have pointwise : ∀ x, diskKernel (r / L0) x * (|q X| - (C : ℝ) * r) ≤
      diskKernel (r / L0) x * |f x| := by
    intro x
    by_cases hx : x ∈ angularDisk (r / L0)
    · exact mul_le_mul_of_nonneg_left (pointwise_disk_bound hL q C hq X hx)
        (diskKernel_nonneg _ x)
    · simp only [diskKernel, Set.indicator_of_notMem hx, zero_mul]
      exact le_rfl
  have averaged := integral_mono (hk.mul_const _) hprod pointwise
  rw [integral_mul_const, diskKernel_mass hR0 hR, one_mul] at averaged
  have pairing := disk_pairing_le hR0 hR f hf
  have shifted : (∫ x, f x ^ 2 ∂area) = ∫ x, q (physicalPoint L0 x) ^ 2 ∂area :=
    square_integral_translate hL.ne' q hq.continuous periodic X
  rw [shifted] at pairing
  have root_le : Real.sqrt (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) ≤ E0 := by
    calc
      _ ≤ Real.sqrt (E0 ^ 2) := Real.sqrt_le_sqrt square_bound
      _ = E0 := Real.sqrt_sq hE0
  have coefficient_nonneg : 0 ≤ period / (Real.sqrt Real.pi * (r / L0)) :=
    div_nonneg period_pos.le (mul_nonneg (Real.sqrt_nonneg _) hR0.le)
  have scaled := mul_le_mul_of_nonneg_left root_le coefficient_nonneg
  have coefficient : (period / (Real.sqrt Real.pi * (r / L0))) * E0 =
      Real.sqrt (fundamentalArea L0) * E0 / (Real.sqrt Real.pi * r) := by
    rw [sqrt_fundamentalArea hL.le]
    field_simp
  rw [coefficient] at scaled
  linarith

/-- Exact and candidate global slope admissions contribute P + P, while
energy controls only their normalized height error. -/
theorem uniform_height_of_lipschitz {L0 r E0 : ℝ} (hL : 0 < L0) (hr : 0 < r)
    (hrmax : r ≤ Real.pi * L0) (eta zeta : Horizontal → ℝ) (P : NNReal)
    (eta_slope : LipschitzWith P eta) (zeta_slope : LipschitzWith P zeta)
    (eta_periodic : PeriodicPhysical L0 eta) (zeta_periodic : PeriodicPhysical L0 zeta)
    (hE0 : 0 ≤ E0)
    (square_bound : (∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) ≤ E0 ^ 2) :
    ∀ X, |eta X - zeta X| ≤ 2 * (P : ℝ) * r +
      Real.sqrt (fundamentalArea L0) * E0 / (Real.sqrt Real.pi * r) := by
  simpa only [NNReal.coe_add, two_mul] using
    uniform_height_envelope hL hr hrmax (fun X => eta X - zeta X) (P + P)
      (eta_slope.sub zeta_slope) (periodicPhysical_sub eta_periodic zeta_periodic) hE0 square_bound

/-- Physical Lebesgue area of every translated Euclidean disk. -/
theorem physical_disk_volume (X : Horizontal) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball X r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem angularDisk_physical_mem {L0 r : ℝ} (hL : 0 < L0) (X : Horizontal) (x : Point) :
    x ∈ angularDisk (r / L0) ↔ X + physicalPoint L0 x ∈ Metric.ball X r := by
  simp only [angularDisk, mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [dist_eq_norm,
    show X + physicalPoint L0 x - X = physicalPoint L0 x by abel,
    physicalPoint_norm hL.le]
  constructor
  · intro h
    have h' := (lt_div_iff₀ hL).mp h
    nlinarith
  · intro h
    apply (lt_div_iff₀ hL).mpr
    nlinarith

theorem angularDisk_image_physical {L0 r : ℝ} (hL : 0 < L0) (X : Horizontal) :
    (fun x => X + physicalPoint L0 x) '' angularDisk (r / L0) = Metric.ball X r := by
  ext Y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (angularDisk_physical_mem hL X x).mp hx
  · intro hY
    let x := angularPoint L0 (Y - X)
    have image : X + physicalPoint L0 x = Y := by
      rw [physicalPoint_angularPoint hL.ne']
      abel
    exact ⟨x, (angularDisk_physical_mem hL X x).mpr (image ▸ hY), image⟩

private theorem angular_disk_integral (L0 R : ℝ) (X : Horizontal) (q : Horizontal → ℝ) :
    (∫ x in angularDisk R, q (X + physicalPoint L0 x)) =
      ∫ Z in Metric.ball (0 : Horizontal) R, q (X + L0 • Z) := by
  let f : Horizontal → ℝ := (Metric.ball 0 R).indicator (fun Z => q (X + L0 • Z))
  have identity : (fun x : Point => f (WithLp.toLp 2 x)) =
      (angularDisk R).indicator (fun x => q (X + physicalPoint L0 x)) := by
    funext x
    by_cases hx : x ∈ angularDisk R
    · have hm : (WithLp.toLp 2 x : Horizontal) ∈ Metric.ball 0 R := hx
      simp [f, hx, hm, physicalPoint]
    · have hm : (WithLp.toLp 2 x : Horizontal) ∉ Metric.ball 0 R := hx
      simp [f, hx, hm]
  have preservingMap : MeasurePreserving (MeasurableEquiv.toLp 2 Point) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have preserving := preservingMap.integral_comp' f
  change (∫ x : Point, f (WithLp.toLp 2 x)) = ∫ y : Horizontal, f y at preserving
  rw [identity, integral_indicator (angularDisk_measurable R)] at preserving
  simpa only [f, integral_indicator measurableSet_ball] using preserving

private theorem physical_scaled_disk_integral {L0 : ℝ} (hL : 0 < L0)
    (R : ℝ) (X : Horizontal) (q : Horizontal → ℝ) :
    (∫ Z in Metric.ball (0 : Horizontal) R, q (X + L0 • Z)) =
      (L0 ^ 2)⁻¹ * ∫ Y in Metric.ball (0 : Horizontal) (L0 * R), q (X + Y) := by
  let f : Horizontal → ℝ := (Metric.ball 0 (L0 * R)).indicator (fun Y => q (X + Y))
  have identity : (fun Z => f (L0 • Z)) =
      (Metric.ball (0 : Horizontal) R).indicator (fun Z => q (X + L0 • Z)) := by
    funext Z
    have mem : L0 • Z ∈ Metric.ball (0 : Horizontal) (L0 * R) ↔ Z ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hL]
      constructor <;> intro h <;> nlinarith
    by_cases hZ : Z ∈ Metric.ball (0 : Horizontal) R
    · simp [f, hZ, mem.mpr hZ]
    · simp [f, hZ, mt mem.mp hZ]
  have scaled := Measure.integral_comp_smul_of_nonneg (volume : Measure Horizontal) f L0 (hR := hL.le)
  rw [identity, integral_indicator measurableSet_ball] at scaled
  simpa only [f, integral_indicator measurableSet_ball, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul] using scaled

private theorem physical_translated_disk_integral (r : ℝ) (X : Horizontal) (q : Horizontal → ℝ) :
    (∫ Y in Metric.ball (0 : Horizontal) r, q (X + Y)) = ∫ Y in Metric.ball X r, q Y := by
  let f : Horizontal → ℝ := (Metric.ball X r).indicator q
  have identity : (fun Y => f (X + Y)) =
      (Metric.ball (0 : Horizontal) r).indicator (fun Y => q (X + Y)) := by
    funext Y
    have mem : X + Y ∈ Metric.ball X r ↔ Y ∈ Metric.ball 0 r := by
      simp only [Metric.mem_ball, dist_eq_norm,
        show X + Y - X = Y by abel, sub_zero]
    by_cases hY : Y ∈ Metric.ball (0 : Horizontal) r
    · simp [f, hY, mem.mpr hY]
    · simp [f, hY, mt mem.mp hY]
  have translated := integral_add_left_eq_self (μ := (volume : Measure Horizontal)) f X
  rw [identity, integral_indicator measurableSet_ball] at translated
  simpa only [f, integral_indicator measurableSet_ball] using translated

/-- This is exactly the physical-area average over the entire translated disk;
normalization is by π r², with no clipping at a periodic seam. -/
theorem diskAverage_eq_physical_average {L0 r : ℝ} (hL : 0 < L0) (hr : 0 < r)
    (hrmax : r ≤ Real.pi * L0) (X : Horizontal) (q : Horizontal → ℝ) :
    diskAverage L0 r X q = (Real.pi * r ^ 2)⁻¹ * ∫ Y in Metric.ball X r, q Y := by
  have hR0 : 0 < r / L0 := div_pos hr hL
  have hR : r / L0 ≤ Real.pi := (div_le_iff₀ hL).mpr hrmax
  have identity : (fun x => diskKernel (r / L0) x * q (X + physicalPoint L0 x)) =
      (fun x => (period ^ 2 / (Real.pi * (r / L0) ^ 2)) *
        (angularDisk (r / L0)).indicator (fun x => q (X + physicalPoint L0 x)) x) := by
    funext x
    by_cases hx : x ∈ angularDisk (r / L0) <;> simp [diskKernel, hx]
  rw [diskAverage, identity, integral_const_mul, integral_indicator (angularDisk_measurable _),
    TractionCapStationaryFootprint.area_eq_normalized_restrict, Measure.restrict_smul,
    Measure.restrict_restrict (angularDisk_measurable _),
    inter_eq_left.mpr (angularDisk_subset_centeredCell hR), integral_smul_measure]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, smul_eq_mul]
  rw [angular_disk_integral, physical_scaled_disk_integral hL]
  have radius : L0 * (r / L0) = r := by field_simp
  rw [radius, physical_translated_disk_integral]
  unfold period
  field_simp

/-- This energy admission concerns exactly the original normalized projected
area. Multiplying by `fundamentalArea` restores unnormalized physical area. -/
theorem normalized_square_bound_of_energy {L0 rho g e yUpper : ℝ}
    (rho_pos : 0 < rho) (gravity_pos : 0 < g) (q : Horizontal → ℝ)
    (coercivity : rho * g * (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) ≤ e)
    (radius_bound : e ≤ yUpper ^ 2) :
    (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) ≤ (yUpper / Real.sqrt (rho * g)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (mul_pos rho_pos gravity_pos).le]
  apply (le_div_iff₀ (mul_pos rho_pos gravity_pos)).mpr
  nlinarith [coercivity.trans radius_bound]

theorem uniform_height_of_energy {L0 r rho g e yUpper : ℝ}
    (hL : 0 < L0) (hr : 0 < r) (hrmax : r ≤ Real.pi * L0)
    (rho_pos : 0 < rho) (gravity_pos : 0 < g) (y_nonneg : 0 ≤ yUpper)
    (eta zeta : Horizontal → ℝ) (P : NNReal)
    (eta_slope : LipschitzWith P eta) (zeta_slope : LipschitzWith P zeta)
    (eta_periodic : PeriodicPhysical L0 eta) (zeta_periodic : PeriodicPhysical L0 zeta)
    (coercivity : rho * g * (∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) ≤ e)
    (radius_bound : e ≤ yUpper ^ 2) :
    ∀ X, |eta X - zeta X| ≤ 2 * (P : ℝ) * r +
      Real.sqrt (fundamentalArea L0) * (yUpper / Real.sqrt (rho * g)) /
        (Real.sqrt Real.pi * r) := by
  apply uniform_height_of_lipschitz hL hr hrmax eta zeta P eta_slope zeta_slope
    eta_periodic zeta_periodic (div_nonneg y_nonneg (Real.sqrt_nonneg _))
  exact normalized_square_bound_of_energy rho_pos gravity_pos (fun X => eta X - zeta X)
    coercivity radius_bound

theorem uniform_height_of_sqrt_energy {L0 r rho g e yUpper : ℝ}
    (hL : 0 < L0) (hr : 0 < r) (hrmax : r ≤ Real.pi * L0)
    (rho_pos : 0 < rho) (gravity_pos : 0 < g)
    (eta zeta : Horizontal → ℝ) (P : NNReal)
    (eta_slope : LipschitzWith P eta) (zeta_slope : LipschitzWith P zeta)
    (eta_periodic : PeriodicPhysical L0 eta) (zeta_periodic : PeriodicPhysical L0 zeta)
    (coercivity : rho * g * (∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) ≤ e)
    (radius_bound : Real.sqrt e ≤ yUpper) :
    ∀ X, |eta X - zeta X| ≤ 2 * (P : ℝ) * r +
      Real.sqrt (fundamentalArea L0) * (yUpper / Real.sqrt (rho * g)) /
        (Real.sqrt Real.pi * r) := by
  have e_nonneg : 0 ≤ e :=
    (mul_nonneg (mul_pos rho_pos gravity_pos).le (integral_nonneg (fun _ => sq_nonneg _))).trans coercivity
  have y_nonneg : 0 ≤ yUpper := (Real.sqrt_nonneg e).trans radius_bound
  have squared : e ≤ yUpper ^ 2 := by
    nlinarith [Real.sq_sqrt e_nonneg, Real.sqrt_nonneg e]
  exact uniform_height_of_energy hL hr hrmax rho_pos gravity_pos y_nonneg eta zeta P
    eta_slope zeta_slope eta_periodic zeta_periodic coercivity squared

/-- Zero normalized error and a legitimate continuous representative give
pointwise equality. This is a spatial statement at the admitted state/time. -/
theorem zero_error_uniform {L0 : ℝ} (hL : 0 < L0) (q : Horizontal → ℝ) (C : NNReal)
    (hq : LipschitzWith C q) (periodic : PeriodicPhysical L0 q)
    (zero_error : (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) = 0) : ∀ X, q X = 0 := by
  intro X
  by_contra hne
  have positive : 0 < |q X| := abs_pos.mpr hne
  let r := min (Real.pi * L0) (|q X| / (2 * ((C : ℝ) + 1)))
  have hr : 0 < r := lt_min (mul_pos Real.pi_pos hL) (div_pos positive (by positivity))
  have hrmax : r ≤ Real.pi * L0 := min_le_left _ _
  have hsmall : r * (2 * ((C : ℝ) + 1)) ≤ |q X| :=
    (le_div_iff₀ (by positivity : 0 < 2 * ((C : ℝ) + 1))).mp (min_le_right _ _)
  have square_bound : (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) ≤ (0 : ℝ) ^ 2 := by
    rw [zero_error]
    norm_num
  have bound := uniform_height_envelope hL hr hrmax q C hq periodic (by norm_num) square_bound X
  simp only [mul_zero, zero_div, add_zero] at bound
  nlinarith

theorem scaled_radius_coefficient {L0 R : ℝ} (hL : 0 < L0) :
    Real.sqrt (fundamentalArea L0) / (Real.sqrt Real.pi * (L0 * R)) =
      period / (Real.sqrt Real.pi * R) := by
  rw [sqrt_fundamentalArea hL.le]
  field_simp

/-- The full physical fundamental cell corresponding to the frozen angular
cell. Its definition uses coordinates, never the sup norm as physical distance. -/
def physicalCell (L0 : ℝ) : Set Horizontal :=
  angularPoint L0 ⁻¹' TractionCapStationaryFootprint.centeredCell

theorem angularPoint_continuous (L0 : ℝ) : Continuous (angularPoint L0) := by
  unfold angularPoint
  fun_prop

theorem physicalCell_measurable (L0 : ℝ) : MeasurableSet (physicalCell L0) :=
  TractionCapStationaryFootprint.centeredCell_measurable.preimage
    (angularPoint_continuous L0).measurable

theorem physicalCell_coordinates {L0 : ℝ} (hL : 0 < L0) (X : Horizontal) :
    X ∈ physicalCell L0 ↔ ∀ i : Fin 2, -Real.pi * L0 < X i ∧ X i ≤ Real.pi * L0 := by
  simp only [physicalCell, mem_preimage, TractionCapStationaryFootprint.centeredCell,
    mem_pi, mem_univ, true_implies, mem_Ioc]
  have coordinate (i : Fin 2) : angularPoint L0 X i = X i / L0 := by
    simp [angularPoint, div_eq_mul_inv, mul_comm]
  simp_rw [coordinate, lt_div_iff₀ hL, div_le_iff₀ hL]

/-- Exact coordinate/measure bridge: the original angular probability integral
is physical projected Lebesgue area divided by A0 = (2π L0)². Every later energy
or checked-radius adapter must preserve this same normalization. -/
theorem normalized_integral_eq_physicalCell {L0 : ℝ} (hL : 0 < L0)
    (f : Horizontal → ℝ) :
    (∫ x, f (physicalPoint L0 x) ∂area) =
      (fundamentalArea L0)⁻¹ * ∫ X in physicalCell L0, f X := by
  let g : Horizontal → ℝ := (physicalCell L0).indicator f
  have identity : (fun x : Point => g (physicalPoint L0 x)) =
      TractionCapStationaryFootprint.centeredCell.indicator (fun x => f (physicalPoint L0 x)) := by
    funext x
    have mem : physicalPoint L0 x ∈ physicalCell L0 ↔
        x ∈ TractionCapStationaryFootprint.centeredCell := by
      rw [physicalCell, mem_preimage, angularPoint_physicalPoint hL.ne']
    by_cases hx : x ∈ TractionCapStationaryFootprint.centeredCell
    · simp [g, hx, mem.mpr hx]
    · simp [g, hx, mt mem.mp hx]
  have preservingMap : MeasurePreserving (MeasurableEquiv.toLp 2 Point) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have coordinate := preservingMap.integral_comp' (fun Z => g (L0 • Z))
  change (∫ x : Point, g (physicalPoint L0 x)) = ∫ Z : Horizontal, g (L0 • Z) at coordinate
  rw [identity, integral_indicator TractionCapStationaryFootprint.centeredCell_measurable] at coordinate
  have scaled := Measure.integral_comp_smul_of_nonneg (volume : Measure Horizontal) g L0 (hR := hL.le)
  rw [scaled] at coordinate
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, g,
    integral_indicator (physicalCell_measurable L0)] at coordinate
  rw [TractionCapStationaryFootprint.area_eq_normalized_restrict, integral_smul_measure]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, smul_eq_mul]
  rw [coordinate]
  simp only [fundamentalArea, mul_pow, mul_inv_rev, inv_pow]
  ring

end

end Navier.Semantics.FreeSurfaceOpticalHeight

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.axis

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicPhysical

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicAngular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicAngular

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_apply

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_continuous

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_add

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_angularPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_angularPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_physicalPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_norm

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea_pos

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.sqrt_fundamentalArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.sqrt_fundamentalArea

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.lipschitz_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.lipschitz_of_gradient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_sub

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_angular

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.integral_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.integral_translate

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_measurable

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_subset_centeredCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_subset_centeredCell

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_volume

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_area

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_memLp

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_mass

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_square_integral

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicAngular_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicAngular_square

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.square_integral_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.square_integral_translate

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physical_disk_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physical_disk_volume

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_physical_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_physical_mem

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_image_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_image_physical

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage_eq_physical_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage_eq_physical_average

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.zero_error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.zero_error_uniform

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.scaled_radius_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.scaled_radius_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_continuous

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_measurable

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.normalized_integral_eq_physicalCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.normalized_integral_eq_physicalCell
