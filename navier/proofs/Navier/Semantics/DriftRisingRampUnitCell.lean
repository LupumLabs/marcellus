import Navier.Semantics.DriftRisingRampCoefficients
import Navier.FreeSurface.PiecewiseCharge.ModalCandidate

/-! Explicit interval bounds on the first occupied cell of the original unit ramp. -/

namespace Navier.Semantics.DriftRisingRampUnitCell

open Set Filter MeasureTheory
open FreeSurfaceModeFamily (Point waveNumber waveNumber_sq waveSquare)
open FreeSurfaceVertical (L2 unitMeasure)
open FreeSurfacePrimitive (K Kstar K_norm_sq trace trace_bound one one_coe one_norm_sq)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open DriftRisingRamp
open DriftPort (kinematic jetKernel liftReal liftImag liftNorm)
open DriftLoad (DriftCoefficients windWave jet lift surface)
open DriftStepProfile (stepSpeed stepShear cut cutSlope cutCurve cutThird)
open Navier.FreeSurface.PiecewiseCharge (waveX waveY)
open Navier.FreeSurface.PiecewiseCharge.ModalCandidate (frequency)
open scoped Interval

set_option autoImplicit false

noncomputable section

/-- The stress rises from zero to one at time `71/32` in unit density. -/
def slope : ℝ := 32 / 71

/-- The first test cell has positive length and lies inside the original ramp. -/
def cellEnd : ℝ := 1 / 64

private theorem abs_add_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x + y| ≤ A + B :=
  (abs_add_le x y).trans (add_le_add hx hy)

private theorem abs_sub_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x - y| ≤ A + B := by
  rw [sub_eq_add_neg]
  exact abs_add_bound hx (by simpa only [abs_neg] using hy)

private theorem abs_mul_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem unit_step_speed_bound (p : Point) (depth : p.1.depth = 1)
    (nu : kinematic p = 1) {t s : ℝ} (time : 0 < t) (inside : s ∈ Icc (0 : ℝ) 1) :
    ‖unitSpeed p t (p.1.depth * (1 - s))‖ ≤ 2 := by
  have normalized (z : ℝ) : 1 - p.1.depth * (1 - z) / p.1.depth = z := by
    simp only [depth, one_mul, div_one]
    ring
  have shearBound (z : ℝ) : ‖stepShear p 1 t z‖ ≤ 2 := by
    obtain ⟨lower, upper⟩ := unitShear_bounds p time (p.1.depth * (1 - z))
    change 0 ≤ stepShear p (kinematic p)⁻¹ t (1 - p.1.depth * (1 - z) / p.1.depth) at lower
    change stepShear p (kinematic p)⁻¹ t (1 - p.1.depth * (1 - z) / p.1.depth) ≤
      2 * (kinematic p)⁻¹ at upper
    rw [normalized, nu, inv_one] at lower upper
    simpa only [Real.norm_eq_abs, abs_of_nonneg lower, mul_one] using upper
  change ‖stepSpeed p (kinematic p)⁻¹ t
    (1 - p.1.depth * (1 - s) / p.1.depth)‖ ≤ 2
  rw [normalized, stepSpeed, depth, one_mul, nu, inv_one]
  have integral := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := stepShear p 1 t) (a := 0) (b := s) (C := 2) fun z _ => shearBound z
  rw [sub_zero, abs_of_nonneg inside.1] at integral
  linarith [inside.2]

private theorem rising_integral_bound {f : ℝ → ℝ} {t : ℝ} (time : 0 < t)
    (inCell : t ≤ cellEnd) (base : ∀ r ∈ Ioc (0 : ℝ) t, ‖f r‖ ≤ 2) :
    |slope * ∫ r in 0..t, f r| ≤ cellEnd := by
  have positive : 0 ≤ slope := by norm_num [slope]
  have integral := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := t)
    (C := 2) fun r hr => base r (uIoc_of_le time.le ▸ hr)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg time.le] at integral
  rw [abs_mul, abs_of_nonneg positive]
  exact (mul_le_mul_of_nonneg_left integral positive).trans
    (by unfold slope cellEnd at *; linarith)

private theorem base_bounds (p : Point) (depth : p.1.depth = 1) (nu : kinematic p = 1)
    {t s : ℝ} (time : 0 < t) (inCell : t ≤ cellEnd) (inside : s ∈ Icc (0 : ℝ) 1) :
    |normalizedSpeed p slope t s| ≤ cellEnd ∧
    |normalizedShear p slope t s| ≤ cellEnd ∧ |normalizedCurvature p slope t s| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change |slope * ∫ r in 0..t, unitSpeed p r (p.1.depth * (1 - s))| ≤ _
    exact rising_integral_bound time inCell fun _ hr => unit_step_speed_bound p depth nu hr.1 inside
  · change |slope * ∫ r in 0..t, unitShear p r (p.1.depth * (1 - s))| ≤ _
    refine rising_integral_bound time inCell fun r hr => ?_
    obtain ⟨lower, upper⟩ := unitShear_bounds p hr.1 (p.1.depth * (1 - s))
    simpa only [Real.norm_eq_abs, abs_of_nonneg lower, nu, inv_one, mul_one] using upper
  · have size := unit_step_speed_bound p depth nu time inside
    rw [Real.norm_eq_abs] at size
    rw [normalizedCurvature, nu, div_one, abs_mul, abs_of_nonneg (by norm_num [slope] : 0 ≤ slope)]
    unfold slope
    linarith

private theorem cut_bounds (p : Point) (depth : p.1.depth = 1) {s : ℝ}
    (inside : s ∈ Icc (0 : ℝ) 1) :
    |cut s| ≤ 1 ∧ |cut s - 1| ≤ 1 ∧ |cutSlope p.1.depth s| ≤ 3 ∧
    |cutCurve p.1.depth s| ≤ 6 ∧ |cutThird p.1.depth| ≤ 6 := by
  have lower : 0 ≤ 1 - s := sub_nonneg.mpr inside.2
  have upper : 1 - s ≤ 1 := sub_le_self 1 inside.1
  have cube : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ lower upper
  have square : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ lower upper
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cut, abs_of_nonneg (sub_nonneg.mpr cube)]
    linarith [pow_nonneg lower 3]
  · rw [cut, show 1 - (1 - s) ^ 3 - 1 = -((1 - s) ^ 3) by ring, abs_neg,
      abs_of_nonneg (pow_nonneg lower 3)]
    exact cube
  · rw [cutSlope, depth, div_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (sq_nonneg (1 - s))]
    linarith
  · rw [cutCurve, depth, one_pow, div_one, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg lower]
    linarith
  · norm_num [cutThird, depth]

private theorem component_bounds (p : Point) (depth : p.1.depth = 1) (nu : kinematic p = 1)
    {t s Q : ℝ} (time : 0 < t) (inCell : t ≤ cellEnd) (inside : s ∈ Icc (0 : ℝ) 1)
    (Q₀ : 0 ≤ Q) (Q₅ : Q ≤ 5) :
    |jetX p slope t s| ≤ 4 * cellEnd ∧ |carry p slope t s| ≤ cellEnd ∧
    |liftXReal p slope t Q s| ≤ 6 + 44 * cellEnd ∧
    |liftXImag p slope t 1 s| ≤ 3 * cellEnd ^ 2 ∧
    |liftZReal p slope t 1 s| ≤ cellEnd ^ 2 ∧
    |liftZImag p slope t Q s| ≤ 17 * cellEnd := by
  obtain ⟨u, g, H⟩ := base_bounds p depth nu time inCell inside
  obtain ⟨chi, chiSub, chiSlope, chiCurve, chiThird⟩ := cut_bounds p depth inside
  have qAbs : |Q| ≤ 5 := by rwa [abs_of_nonneg Q₀]
  have uSq : |normalizedSpeed p slope t s ^ 2| ≤ cellEnd ^ 2 := by
    simpa only [pow_two] using abs_mul_bound u u
  have uChi := abs_mul_bound u chi
  have uSlope := abs_mul_bound u chiSlope
  have gChi := abs_mul_bound g chi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jetX
    linarith [abs_add_bound (abs_mul_bound chiSub g) uSlope]
  · unfold carry
    simpa only [mul_one] using uChi
  · rw [liftXReal, nu, one_mul, one_mul]
    have n₂ : |(-2 : ℝ)| ≤ 2 := by norm_num
    have three : |(3 : ℝ)| ≤ 3 := by norm_num
    have x := abs_sub_bound (abs_sub_bound (abs_mul_bound (abs_mul_bound n₂ H) chiSlope)
      (abs_mul_bound (abs_mul_bound three g) chiCurve)) (abs_mul_bound u chiThird)
    linarith [abs_add_bound x (abs_mul_bound qAbs (abs_add_bound gChi uSlope))]
  · rw [liftXImag, one_mul]
    exact (abs_mul_bound uSq chiSlope).trans_eq (mul_comm _ _)
  · rw [liftZReal, one_mul]
    simpa only [mul_one] using abs_mul_bound uSq chi
  · rw [liftZImag, nu, one_mul, one_mul, carry]
    have two : |(2 : ℝ)| ≤ 2 := by norm_num
    have first := abs_add_bound (abs_mul_bound (abs_mul_bound two g) chiSlope)
      (abs_mul_bound u chiCurve)
    linarith [abs_sub_bound first (abs_mul_bound qAbs uChi)]

private theorem norm_one : ‖one‖ = 1 := by
  nlinarith [one_norm_sq, norm_nonneg one]

private theorem profile_norm {v : L2} {f : ℝ → ℝ} {C : ℝ}
    (rep : (v : ℝ → ℝ) =ᵐ[unitMeasure] f) (cap : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ C) :
    ‖v‖ ≤ C := by
  have inside : ∀ᵐ s ∂unitMeasure, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have comparison : ∀ᵐ s ∂unitMeasure, ‖v s‖ ≤ C * ‖one s‖ := by
    filter_upwards [rep, one_coe, inside] with s hv hone hs
    simpa only [Real.norm_eq_abs, hv, hone, abs_one, mul_one] using cap s hs
  simpa only [norm_one, mul_one] using Lp.norm_le_mul_norm_of_ae_le_mul comparison

private theorem kernel_bound (v : L2) : ‖K v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((K_norm_sq v).trans (by nlinarith [sq_nonneg ‖v‖]))

private theorem adjoint_bound (v : L2) : ‖Kstar v‖ ≤ 2 * ‖v‖ := by
  change ‖trace v • one - K v‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
  linarith [trace_bound v, kernel_bound v]

private theorem windwise_parameters (m : Fin 3) (along : m ≠ 1) :
    windWave (frequency m) = 1 ∧ waveNumber (frequency m) ^ 2 ≤ 5 := by
  rw [waveNumber_sq]
  fin_cases m
  · norm_num [windWave, waveSquare, frequency, waveX, waveY]
  · exact (along rfl).elim
  · norm_num [windWave, waveSquare, frequency, waveX, waveY]

/-- The one original-ramp tuple used for each along-wind mode on the cell. -/
def coefficients (p : Point) (m : Fin 3) (t : ℝ) : DriftCoefficients :=
  profileCoefficients p 1 (frequency m) slope t

private theorem bounds_at (p : Point) (depth : p.1.depth = 1) (nu : kinematic p = 1)
    (m : Fin 3) (along : m ≠ 1) {t : ℝ} (time : 0 < t) (inCell : t ≤ cellEnd) :
    ‖jetKernel p (frequency m) (jet (coefficients p m t))‖ ≤ 9 / 64 ∧
    liftNorm p (frequency m) (lift (coefficients p m t)) ≤ 10 ∧
    |surface (coefficients p m t)| ≤ 1 / 64 := by
  let k := frequency m
  let Q := waveNumber k ^ 2
  let c := coefficients p m t
  obtain ⟨alpha, qBound⟩ := windwise_parameters m along
  have q₀ : 0 ≤ Q := sq_nonneg _
  have q₅ : Q ≤ 5 := qBound
  obtain ⟨jx, jCarry⟩ := jet_profile p 1 k slope time
  obtain ⟨xr, xi, zr, zi⟩ := lift_profile p 1 k slope time
  have localWind : windWave k = 1 := alpha
  simp only [one_mul] at xr zi
  simp only [one_mul, localWind] at xi zr
  have all (s : ℝ) (inside : s ∈ Icc (0 : ℝ) 1) :=
    component_bounds p depth nu time inCell inside q₀ q₅
  have jxCap : ‖(jet c).1‖ ≤ 4 * cellEnd := profile_norm jx fun s hs => (all s hs).1
  have jCarryCap : ‖(jet c).2‖ ≤ cellEnd := profile_norm jCarry fun s hs => (all s hs).2.1
  have xrCap : ‖(lift c).1.1‖ ≤ 6 + 44 * cellEnd := profile_norm xr fun s hs => (all s hs).2.2.1
  have xiCap : ‖(lift c).1.2‖ ≤ 3 * cellEnd ^ 2 := profile_norm xi fun s hs =>
    (all s hs).2.2.2.1
  have zrCap : ‖(lift c).2.1‖ ≤ cellEnd ^ 2 := profile_norm zr fun s hs => (all s hs).2.2.2.2.1
  have ziCap : ‖(lift c).2.2‖ ≤ 17 * cellEnd := profile_norm zi fun s hs => (all s hs).2.2.2.2.2
  have scaled {v : L2} {C : ℝ} (cap : ‖v‖ ≤ C) :
      ‖Q • v‖ ≤ 5 * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg q₀]
    exact mul_le_mul q₅ cap (norm_nonneg v) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · change ‖jetKernel p k (jet c)‖ ≤ _
    rw [jetKernel, depth, mul_one]
    have forward := scaled ((kernel_bound (jet c).2).trans jCarryCap)
    exact (norm_sub_le _ _).trans ((add_le_add jxCap forward).trans_eq (by norm_num [cellEnd]))
  · change liftNorm p k (lift c) ≤ _
    have realCap : ‖liftReal p k (lift c)‖ ≤ 6 + 214 * cellEnd := by
      rw [liftReal, depth, mul_one]
      have cap : ‖Kstar (lift c).2.2‖ ≤ 2 * (17 * cellEnd) :=
        (adjoint_bound (lift c).2.2).trans (mul_le_mul_of_nonneg_left ziCap (by norm_num))
      have vertical := scaled cap
      exact (norm_sub_le _ _).trans ((add_le_add xrCap vertical).trans_eq (by ring))
    have imagCap : ‖liftImag p k (lift c)‖ ≤ 13 * cellEnd ^ 2 := by
      rw [liftImag, depth, mul_one]
      have cap : ‖Kstar (lift c).2.1‖ ≤ 2 * cellEnd ^ 2 :=
        (adjoint_bound (lift c).2.1).trans (mul_le_mul_of_nonneg_left zrCap (by norm_num))
      have vertical := scaled cap
      exact (norm_add_le _ _).trans ((add_le_add xiCap vertical).trans_eq (by ring))
    rw [liftNorm]
    calc
      _ ≤ ‖liftReal p k (lift c)‖ + ‖liftImag p k (lift c)‖ :=
        (Real.sqrt_le_left (by positivity)).mpr (by
          nlinarith [mul_nonneg (norm_nonneg (liftReal p k (lift c)))
            (norm_nonneg (liftImag p k (lift c)))])
      _ ≤ 10 := (add_le_add realCap imagCap).trans (by norm_num [cellEnd])
  · change |surface (profileCoefficients p 1 k slope t)| ≤ _
    rw [surface_profile p 1 k slope time]
    have atSurface := (base_bounds p depth nu time inCell (s := 1) (by simp)).1
    change |speed p slope t (p.1.depth * (1 - 1))| ≤ cellEnd at atSurface
    simpa only [sub_self, mul_zero, cellEnd] using atSurface

/-- The jet, lift and surface of the exact ramp tuple on its first cell.
Unit length scaling is used for the actual model's two along-wind frequencies. -/
theorem cell_bounds (p : Point) (depth : p.1.depth = 1) (density : p.1.density = 1)
    (viscosity : p.1.viscosity = 1) (m : Fin 3) (along : m ≠ 1) :
    ∀ᵐ t ∂timeMeasure 0 cellEnd,
      ‖jetKernel p (frequency m) (jet (coefficients p m t))‖ ≤ 9 / 64 ∧
      liftNorm p (frequency m) (lift (coefficients p m t)) ≤ 10 ∧
      |surface (coefficients p m t)| ≤ 1 / 64 := by
  have nu : kinematic p = 1 := by simp [kinematic, viscosity, density]
  change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) cellEnd), _
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
    bounds_at p depth nu m along ht.1 ht.2.le

end
end Navier.Semantics.DriftRisingRampUnitCell

/-- info: 'Navier.Semantics.DriftRisingRampUnitCell.cell_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRampUnitCell.cell_bounds
