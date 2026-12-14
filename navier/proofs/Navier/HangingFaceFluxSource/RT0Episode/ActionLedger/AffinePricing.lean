import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift

/-! Wet affine transfer on one physical RT₀ square. Endpoint reciprocals give
an exact rational upper price for its action. An all-dry cell is admitted
separately by requiring that its field vanish. -/

open MeasureTheory Set
open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open FrozenTrace (Square)
open OldOptimum (Faces Side)
open RectangularSweep.RT0Representation (faceSmul)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.AffinePricing

open FiniteAction (actionDensity slabTime)
open PhaseLift (cellQuadratic phaseTime)

noncomputable section

/-- The mass at the normalized time of an affine transfer. -/
def affineMass (a b s : ℝ) : ℝ := (1 - s) * a + s * b

theorem affineMass_mem_endpoints (a b : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    affineMass a b s ∈ Icc (min a b) (max a b) := by
  have hleft := sub_nonneg.mpr hs.2
  constructor
  · calc
      min a b = (1 - s) * min a b + s * min a b := by ring
      _ ≤ affineMass a b s := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hleft)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.1)
  · calc
      affineMass a b s ≤ (1 - s) * max a b + s * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hleft)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
      _ = max a b := by ring

theorem affineMass_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc 0 1) :
    0 < affineMass a b s :=
  (lt_min ha hb).trans_le (affineMass_mem_endpoints a b hs).1

/-- The chord of the two endpoint reciprocals. -/
def reciprocalChord (a b s : ℝ) : ℝ := (1 - s) / a + s / b

def trapezoidFactor (a b : ℝ) : ℝ := (1 / a + 1 / b) / 2

/-- The reciprocal chord overcharge vanishes at the endpoints and is
quadratic in their difference. -/
theorem reciprocal_chord_gap {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc 0 1) :
    reciprocalChord a b s - 1 / affineMass a b s =
      s * (1 - s) * (a - b) ^ 2 / (a * b * affineMass a b s) := by
  have hm := affineMass_pos ha hb hs
  unfold reciprocalChord
  field_simp [ha.ne', hb.ne', hm.ne']
  unfold affineMass
  ring

theorem reciprocal_le_chord {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc 0 1) :
    1 / affineMass a b s ≤ reciprocalChord a b s := by
  apply sub_nonneg.mp
  rw [reciprocal_chord_gap ha hb hs]
  exact div_nonneg (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg ha.le hb.le) (affineMass_pos ha hb hs).le)

theorem trapezoidFactor_le_min_reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    trapezoidFactor a b ≤ 1 / min a b := by
  have hmin := lt_min ha hb
  have h₁ := div_le_div_of_nonneg_left (a := (1 : ℝ)) zero_le_one hmin (min_le_left a b)
  have h₂ := div_le_div_of_nonneg_left (a := (1 : ℝ)) zero_le_one hmin (min_le_right a b)
  unfold trapezoidFactor
  linarith only [h₁, h₂]

private theorem integral_phaseTime (f : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∫ t, f t ∂phaseTime d) = ∫ t in (0 : ℝ)..d, f t :=
  ((intervalIntegral.integral_of_le hd).trans integral_Ioc_eq_integral_Ioo).symm

private theorem reciprocal_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s => 1 / affineMass a b s) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply continuousOn_const.div (by unfold affineMass; fun_prop)
  exact fun s hs => (affineMass_pos ha hb hs).ne'

theorem reciprocal_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun s => 1 / affineMass a b s) slabTime :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (reciprocal_intervalIntegrable ha hb)

private theorem reciprocalChord_continuous (a b : ℝ) : Continuous (reciprocalChord a b) := by
  unfold reciprocalChord
  fun_prop

theorem reciprocalChord_integral (a b : ℝ) :
    (∫ s, reciprocalChord a b s ∂slabTime) = trapezoidFactor a b := by
  let primitive (s : ℝ) := (s - s ^ 2 / 2) / a + (s ^ 2 / 2) / b
  have deriv (s : ℝ) : HasDerivAt primitive (reciprocalChord a b s) s := by
    have dsq := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
    apply ((((hasDerivAt_id s).sub dsq).div_const a).add (dsq.div_const b)).congr_deriv
    unfold reciprocalChord
    norm_num
  rw [integral_phaseTime _ zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => deriv s) ((reciprocalChord_continuous a b).intervalIntegrable ..)]
  norm_num [primitive, trapezoidFactor]
  ring

/-- The exact unit-interval factor lies between the lower endpoint reciprocal
and the trapezoid price. The smaller endpoint mass gives the larger price. -/
theorem reciprocal_integral_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / max a b ≤ (∫ s, 1 / affineMass a b s ∂slabTime) ∧
      (∫ s, 1 / affineMass a b s ∂slabTime) ≤ trapezoidFactor a b ∧
      trapezoidFactor a b ≤ 1 / min a b := by
  refine ⟨?_, ?_, trapezoidFactor_le_min_reciprocal ha hb⟩
  · rw [integral_phaseTime _ zero_le_one]
    calc
      _ = ∫ _ : ℝ in (0 : ℝ)..1, (1 / max a b : ℝ) := by simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (continuous_const.intervalIntegrable ..) (reciprocal_intervalIntegrable ha hb)
        intro s hs
        exact div_le_div_of_nonneg_left zero_le_one (affineMass_pos ha hb (Ioo_subset_Icc_self hs))
          (affineMass_mem_endpoints a b (Ioo_subset_Icc_self hs)).2
  · rw [← reciprocalChord_integral, integral_phaseTime _ zero_le_one, integral_phaseTime _ zero_le_one]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (reciprocal_intervalIntegrable ha hb) ((reciprocalChord_continuous a b).intervalIntegrable ..)
      (fun _ hs => reciprocal_le_chord ha hb (Ioo_subset_Icc_self hs))

private theorem parabola_integral : (∫ s in (0 : ℝ)..1, s * (1 - s)) = 1 / 6 := by
  simp_rw [show ∀ s : ℝ, s * (1 - s) = s - s ^ 2 from fun s => by ring]
  have h₁ : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_sub h₁ h₂]
  norm_num

/-- A second-order upper bound on the excess of the trapezoid factor. -/
theorem trapezoid_error_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    trapezoidFactor a b - (∫ s, 1 / affineMass a b s ∂slabTime) ≤
      (a - b) ^ 2 / (6 * min a b ^ 3) := by
  have hmin := lt_min ha hb
  have hi := reciprocal_intervalIntegrable ha hb
  have hc : IntervalIntegrable (reciprocalChord a b) volume 0 1 :=
    (reciprocalChord_continuous a b).intervalIntegrable ..
  rw [← reciprocalChord_integral, integral_phaseTime _ zero_le_one, integral_phaseTime _ zero_le_one,
    ← intervalIntegral.integral_sub hc hi]
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, s * (1 - s) * ((a - b) ^ 2 / min a b ^ 3) := by
      have continuous : Continuous (fun s : ℝ => s * (1 - s) * ((a - b) ^ 2 / min a b ^ 3)) := by
        fun_prop
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hc.sub hi) (continuous.intervalIntegrable ..)
      intro s hs
      rw [reciprocal_chord_gap ha hb (Ioo_subset_Icc_self hs)]
      have hdenom : min a b ^ 3 ≤ a * b * affineMass a b s := by
        rw [pow_succ, pow_two]
        exact mul_le_mul (mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin.le ha.le)
          (affineMass_mem_endpoints a b (Ioo_subset_Icc_self hs)).1 hmin.le (mul_nonneg ha.le hb.le)
      calc
        _ ≤ s * (1 - s) * (a - b) ^ 2 / min a b ^ 3 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)) (sq_nonneg _))
            (pow_pos hmin _) hdenom
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, parabola_integral, mul_comm (6 : ℝ), ← div_div]
      ring

/-- Uniform density on the cell in physical time measured from the phase start. -/
def density (cell : Square) (a b duration t : ℝ) (_ : ℂ) : ℝ :=
  affineMass a b (t / duration) / cell.side ^ 2

/-- RT₀ current with a constant rate equal to the integrated faces divided
by the duration. -/
def current (cell : Square) (faces : Faces) (duration : ℝ) : ℂ → ℂ :=
  (faceSmul (1 / duration) faces).onSquare cell

def velocity (cell : Square) (faces : Faces) (a b duration t : ℝ) (z : ℂ) : ℂ :=
  (density cell a b duration t z)⁻¹ • current cell faces duration z

private theorem unit_parameter {duration t : ℝ} (hd : 0 < duration) (ht : t ∈ Icc 0 duration) :
    t / duration ∈ Icc 0 1 :=
  ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩

private theorem current_eq_smul (cell : Square) (faces : Faces) (duration : ℝ) (z : ℂ) :
    current cell faces duration z = (1 / duration) • faces.onSquare cell z := by
  apply Complex.ext <;> simp [current, faceSmul, Faces.onSquare, Faces.parent,
    PhysicalRT0.ParentRT0.eval, Complex.real_smul] <;> ring

/-- The endpoint incidence balance gives the local continuity equation. -/
theorem continuity (cell : Square) (faces : Faces) {a b duration : ℝ}
    (balance : b - a = -cell.side * faces.net) (hd : 0 < duration) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun u => density cell a b duration u z)
      (-planarDivergence (current cell faces duration) z) t := by
  have d := (hasDerivAt_id t).div_const duration
  apply ((((d.const_sub 1).mul_const a).add (d.mul_const b)).div_const (cell.side ^ 2)).congr_deriv
  rw [current, Faces.onSquare_divergence]
  have net : (faceSmul (1 / duration) faces).net = (1 / duration) * faces.net := by
    unfold faceSmul Faces.net
    ring
  rw [net]
  calc
    _ = (1 / duration) * (b - a) / cell.side ^ 2 := by ring
    _ = _ := by rw [balance]; field_simp [cell.side_pos.ne', hd.ne']

theorem density_mass (cell : Square) (a b duration t : ℝ) :
    (∫ z in cell.cell, density cell a b duration t z) = affineMass a b (t / duration) := by
  have h := integral_const_mul (μ := volume.restrict cell.cell)
    (affineMass a b (t / duration) / cell.side ^ 2) (fun _ : ℂ => (1 : ℝ))
  simp only [mul_one, cell.integral_one] at h
  unfold density
  rw [h]
  field_simp [cell.side_pos.ne']

theorem endpoint_masses (cell : Square) (a b : ℝ) {duration : ℝ} (hd : 0 < duration) :
    (∫ z in cell.cell, density cell a b duration 0 z) = a ∧
      (∫ z in cell.cell, density cell a b duration duration z) = b := by
  rw [density_mass, density_mass]
  simp [affineMass, hd.ne']

theorem current_trace (cell : Square) (faces : Faces) (side : Side) (duration r : ℝ) :
    PhaseLift.outwardTrace cell side (current cell faces duration) r =
      (1 / duration) * side.normal faces := by
  obtain ⟨west, east, south, north⟩ := faces.onSquare_faces cell r
  cases side <;> simp [PhaseLift.outwardTrace, current_eq_smul, Side.normal, west, east, south, north]

/-- Integrating the normal component over a subface and the phase recovers
the prescribed signed transfer on that subface. -/
theorem face_transfer (cell : Square) (faces : Faces) (side : Side) {duration : ℝ}
    (hd : 0 < duration) (lo hi : ℝ) :
    (∫ _t in (0 : ℝ)..duration, ∫ r in lo..hi,
      PhaseLift.outwardTrace cell side (current cell faces duration) r) =
        (hi - lo) * side.normal faces := by
  simp only [current_trace, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hd.ne']

theorem compatible_traces (cell₁ cell₂ : Square) (faces₁ faces₂ : Faces) (side₁ side₂ : Side)
    (compatible : side₁.normal faces₁ = -side₂.normal faces₂) (duration r₁ r₂ : ℝ) :
    PhaseLift.outwardTrace cell₁ side₁ (current cell₁ faces₁ duration) r₁ =
      -PhaseLift.outwardTrace cell₂ side₂ (current cell₂ faces₂ duration) r₂ := by
  rw [current_trace, current_trace, compatible, mul_neg]

/-- The constructed density and velocity realize the wet affine phase at
every time, including the endpoints. -/
theorem realizes_cell (cell : Square) (faces : Faces) {a b duration t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < duration) (ht : t ∈ Icc 0 duration) :
    RealizesCell cell (faceSmul (1 / duration) faces) (affineMass a b (t / duration))
      (density cell a b duration t) (velocity cell faces a b duration t) where
  integrable := cell.integrable_cell continuousOn_const
  nonneg := .of_forall fun _ => div_nonneg (affineMass_pos ha hb (unit_parameter hd ht)).le (sq_nonneg _)
  total := density_mass cell a b duration t
  momentum := .of_forall fun z => by
    have h : density cell a b duration t z ≠ 0 :=
      (div_pos (affineMass_pos ha hb (unit_parameter hd ht)) (sq_pos_of_pos cell.side_pos)).ne'
    rw [velocity, smul_smul, mul_inv_cancel₀ h, one_smul]
    rfl

private def timedFactor (a b duration t : ℝ) : ℝ :=
  (1 / affineMass a b (t / duration)) / duration ^ 2

private theorem timedFactor_integral {a b duration : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < duration) :
    Integrable (timedFactor a b duration) (phaseTime duration) ∧
      (∫ t, timedFactor a b duration t ∂phaseTime duration) =
        (∫ s, 1 / affineMass a b s ∂slabTime) / duration := by
  have hi := reciprocal_intervalIntegrable ha hb
  have scaled : IntervalIntegrable (fun t => 1 / affineMass a b (t / duration))
      volume 0 duration := by
    simpa only [div_eq_mul_inv, inv_inv, zero_mul, one_mul] using hi.comp_mul_right (c := duration⁻¹)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 (scaled.div_const _), ?_⟩
  rw [integral_phaseTime _ hd.le, integral_phaseTime _ zero_le_one]
  unfold timedFactor
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun s => 1 / affineMass a b s) hd.ne',
    zero_div, div_self hd.ne', smul_eq_mul]
  field_simp [hd.ne']

private theorem action_factor (cell : Square) (faces : Faces) {a b duration t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < duration) (ht : t ∈ Icc 0 duration) (z : ℂ) :
    actionDensity (density cell a b duration) (velocity cell faces a b duration) (t, z) =
      timedFactor a b duration t * (cell.side ^ 2 * ‖faces.onSquare cell z‖ ^ 2) := by
  have hm := affineMass_pos ha hb (unit_parameter hd ht)
  simp only [actionDensity, velocity, density, current_eq_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, timedFactor]
  field_simp [hm.ne', cell.side_pos.ne', hd.ne']

/-- Exact factorization of the physical space-time action on a wet affine
cell. The cell quadratic uses the prescribed integrated faces. -/
theorem physical_action (cell : Square) (faces : Faces) {a b duration : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < duration) :
    let energy := actionDensity (density cell a b duration) (velocity cell faces a b duration)
    let spacetime := (phaseTime duration).prod (volume.restrict cell.cell)
    Integrable energy spacetime ∧ (∫ tz, energy tz ∂spacetime) =
      cellQuadratic cell faces / duration * ∫ s, 1 / affineMass a b s ∂slabTime := by
  let spatial (z : ℂ) := cell.side ^ 2 * ‖faces.onSquare cell z‖ ^ 2
  have hc : Continuous (faces.onSquare cell) := by
    change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
    simp only [Faces.parent]
    fun_prop
  have hs : Integrable spatial (volume.restrict cell.cell) :=
    cell.integrable_cell (continuous_const.mul (hc.norm.pow 2)).continuousOn
  have ispace : (∫ z in cell.cell, spatial z) = cellQuadratic cell faces := by
    rw [PhaseLift.cellQuadratic_eq_integral]
    exact integral_const_mul _ _
  obtain ⟨ht, it⟩ := timedFactor_integral ha hb hd
  dsimp only
  have inside : ∀ᵐ t ∂phaseTime duration, t ∈ Ioo 0 duration := ae_restrict_mem measurableSet_Ioo
  have factor : actionDensity (density cell a b duration) (velocity cell faces a b duration)
      =ᵐ[(phaseTime duration).prod (volume.restrict cell.cell)]
        fun tz => timedFactor a b duration tz.1 * spatial tz.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := phaseTime duration)
      (ν := volume.restrict cell.cell)).ae inside] with tz htz
    exact action_factor cell faces ha hb hd (Ioo_subset_Icc_self htz) tz.2
  constructor
  · exact (ht.mul_prod hs).congr factor.symm
  · rw [integral_congr_ae factor, integral_prod_mul (μ := phaseTime duration)
      (ν := volume.restrict cell.cell) (timedFactor a b duration) spatial, it, ispace]
    ring

/-- The trapezoid price bounds physical action for two positive endpoint
masses and a positive phase duration. -/
theorem physical_action_le (cell : Square) (faces : Faces) {a b duration : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < duration) :
    let energy := actionDensity (density cell a b duration) (velocity cell faces a b duration)
    (∫ tz, energy tz ∂(phaseTime duration).prod (volume.restrict cell.cell)) ≤
      cellQuadratic cell faces / duration * trapezoidFactor a b := by
  dsimp only
  rw [(physical_action cell faces ha hb hd).2]
  have hq : 0 ≤ cellQuadratic cell faces := by
    rw [PhaseLift.cellQuadratic_eq_integral]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (reciprocal_integral_bounds ha hb).2.1 (div_nonneg hq hd.le)

/-- In an all-dry affine cell, even one physical realization forces the
submitted integrated field to vanish. -/
theorem all_dry_faces_eq_zero (cell : Square) (faces : Faces) {duration : ℝ} (hd : 0 < duration)
    {rho : ℂ → ℝ} {u : ℂ → ℂ}
    (realizes : RealizesCell cell (faceSmul (1 / duration) faces) 0 rho u) :
    faces = ⟨0, 0, 0, 0⟩ := by
  have hz := rt0_faces_eq_zero_of_mass_zero cell realizes.integrable realizes.nonneg
    realizes.total realizes.momentum
  cases faces
  simpa [faceSmul, one_div, mul_eq_zero, inv_ne_zero hd.ne'] using hz

/-- Constant zero density and velocity realize an all-dry zero field.
Their physical action is exactly zero. -/
theorem all_dry_zero_field (cell : Square) (duration : ℝ) :
    RealizesCell cell ⟨0, 0, 0, 0⟩ 0 0 0 ∧
      Integrable (actionDensity (fun _ _ => 0) (fun _ _ => 0))
        ((phaseTime duration).prod (volume.restrict cell.cell)) ∧
      (∫ tz, actionDensity (fun _ _ => 0) (fun _ _ => 0) tz
        ∂(phaseTime duration).prod (volume.restrict cell.cell)) = 0 := by
  constructor
  · refine ⟨by simp, .of_forall fun _ => le_rfl, by simp, .of_forall fun z => ?_⟩
    simp [Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval,
      show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · have zero : actionDensity (fun _ _ => 0) (fun _ _ => 0) = 0 := by
      funext tz
      simp [actionDensity]
    simp [zero]

end

/-- Exact arithmetic version of the wet price. The physical soundness
theorem requires positive endpoint masses and duration. -/
def rationalPrice (quadratic duration a b : ℚ) : ℚ :=
  quadratic / duration * ((1 / a + 1 / b) / 2)

theorem rationalPrice_cast (quadratic duration a b : ℚ) :
    (rationalPrice quadratic duration a b : ℝ) =
      (quadratic : ℝ) / duration * trapezoidFactor a b := by
  simp [rationalPrice, trapezoidFactor]

/-- Calculate the cell quadratic from rational side length and integrated
coordinate-normal values. -/
def rationalQuadratic (side west east south north : ℚ) : ℚ :=
  side ^ 4 * ((west ^ 2 + west * east + east ^ 2 + south ^ 2 + south * north + north ^ 2) / 3)

theorem rationalQuadratic_cast (cell : Square) {side : ℚ} (hside : cell.side = (side : ℝ))
    (west east south north : ℚ) :
    (rationalQuadratic side west east south north : ℝ) = cellQuadratic cell ⟨west, east, south, north⟩ := by
  simp [rationalQuadratic, cellQuadratic, Faces.meanSq, hside]

/-- The exact rational price bounds the action of the real affine realization
of rational masses, duration and normals. -/
theorem physical_action_le_rationalPrice (cell : Square) {side : ℚ} (hside : cell.side = (side : ℝ))
    (west east south north : ℚ) {a b duration : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < duration) :
    let faces : Faces := ⟨west, east, south, north⟩
    let energy := actionDensity (density cell a b duration) (velocity cell faces a b duration)
    (∫ tz, energy tz ∂(phaseTime duration).prod (volume.restrict cell.cell)) ≤
      (rationalPrice (rationalQuadratic side west east south north) duration a b : ℝ) := by
  dsimp only
  rw [rationalPrice_cast, rationalQuadratic_cast cell hside]
  exact physical_action_le cell _ (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hd)

/-- Half a unit across the east side of the donor and the west side of the
receiver has quadratic one twelfth in each unit cell. -/
theorem wet_pair_quadratics (donor receiver : Square) (hd : donor.side = 1) (hr : receiver.side = 1) :
    cellQuadratic donor ⟨0, 1 / 2, 0, 0⟩ = 1 / 12 ∧
      cellQuadratic receiver ⟨1 / 2, 0, 0, 0⟩ = 1 / 12 := by
  norm_num [cellQuadratic, Faces.meanSq, hd, hr]

/-- Two half-unit transfers over two half-intervals from amounts two and one
have exact wet trapezoid price seventeen thirty-sixths. -/
theorem wet_pair_price :
    rationalPrice (1 / 12) (1 / 2) 2 (3 / 2) +
      rationalPrice (1 / 12) (1 / 2) 1 (3 / 2) +
      rationalPrice (1 / 12) (1 / 2) (3 / 2) 1 +
      rationalPrice (1 / 12) (1 / 2) (3 / 2) 2 = 17 / 36 ∧
      (17 / 36 : ℚ) < 1 / 2 := by
  norm_num [rationalPrice]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.AffinePricing
