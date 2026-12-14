import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseAction
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Vacuum
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation

/-! # Cubic transfer on one physical RT₀ square

The four inputs are signed coordinate-normal densities integrated over the
phase. The outward trace changes sign on the west and south sides. -/

open MeasureTheory Set
open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open FrozenTrace (Square)
open OldOptimum (Faces Side)
open RectangularSweep.RT0Representation (faceSmul)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift

open FiniteAction

noncomputable section

/-- Physical time derivative of the rescaled cubic clock. -/
def rate (duration t : ℝ) : ℝ := speed (t / duration) / duration

/-- Spatially uniform cell density. The time coordinate starts at the start of the phase. -/
def density (cell : Square) (a b duration t : ℝ) (_ : ℂ) : ℝ :=
  phaseMass a b (t / duration) / cell.side ^ 2

/-- The physical RT₀ current in the cell at time `t`. -/
def current (cell : Square) (faces : Faces) (duration t : ℝ) (z : ℂ) : ℂ :=
  rate duration t • faces.onSquare cell z

private theorem rate_derivative (duration t : ℝ) :
    HasDerivAt (fun u => clock (u / duration)) (rate duration t) t := by
  apply ((clock_derivative _).comp t ((hasDerivAt_id t).div_const duration)).congr_deriv
  change speed (t / duration) * (1 / duration) = speed (t / duration) / duration
  ring

/-- The current is exactly the RT₀ reconstruction from its four instantaneous face values. -/
theorem current_eq_rt0 (cell : Square) (faces : Faces) (duration t : ℝ) :
    current cell faces duration t = (faceSmul (rate duration t) faces).onSquare cell := by
  funext z
  apply Complex.ext <;> simp [current, faceSmul, Faces.onSquare, Faces.parent,
    PhysicalRT0.ParentRT0.eval, Complex.real_smul] <;> ring

/-- Incidence balance gives the pointwise continuity equation throughout the phase. -/
theorem continuity (cell : Square) (faces : Faces) {a b : ℝ}
    (balance : b - a = -cell.side * faces.net) (duration t : ℝ) (z : ℂ) :
    HasDerivAt (fun u => density cell a b duration u z)
      (-planarDivergence (current cell faces duration t) z) t := by
  have d := rate_derivative duration t
  apply ((((d.const_sub 1).mul_const a).add (d.mul_const b)).div_const (cell.side ^ 2)).congr_deriv
  rw [current_eq_rt0, Faces.onSquare_divergence]
  have net : (faceSmul (rate duration t) faces).net = rate duration t * faces.net := by
    unfold faceSmul Faces.net
    ring
  rw [net]
  calc
    _ = rate duration t * (b - a) / cell.side ^ 2 := by ring
    _ = _ := by rw [balance]; field_simp [cell.side_pos.ne']

/-- The integral of the uniform density is the prescribed interpolated amount. -/
theorem density_mass (cell : Square) (a b duration t : ℝ) :
    (∫ z in cell.cell, density cell a b duration t z) = phaseMass a b (t / duration) := by
  have h := integral_const_mul (μ := volume.restrict cell.cell)
    (phaseMass a b (t / duration) / cell.side ^ 2) (fun _ : ℂ => (1 : ℝ))
  simp only [mul_one, cell.integral_one] at h
  unfold density
  rw [h]
  field_simp [cell.side_pos.ne']

/-- The outward component of a spatial vector field on the supporting line of a side,
at global tangential coordinate `r`. -/
def outwardTrace (cell : Square) (side : Side) (field : ℂ → ℂ) (r : ℝ) : ℝ :=
  match side with
  | .west => -(field ⟨cell.left, r⟩).re
  | .east => (field ⟨cell.right, r⟩).re
  | .south => -(field ⟨r, cell.bottom⟩).im
  | .north => (field ⟨r, cell.top⟩).im

/-- The actual trace is constant along the side and carries the physical time profile. -/
theorem current_trace (cell : Square) (faces : Faces) (side : Side) (duration t r : ℝ) :
    outwardTrace cell side (current cell faces duration t) r =
      rate duration t * side.normal faces := by
  obtain ⟨west, east, south, north⟩ := faces.onSquare_faces cell r
  cases side <;> simp [outwardTrace, current, Side.normal, west, east, south, north]

theorem rate_integral {duration : ℝ} (hd : 0 < duration) :
    (∫ t in (0 : ℝ)..duration, rate duration t) = 1 := by
  have hc : Continuous (rate duration) := by unfold rate speed; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rate_derivative duration t)
    (hc.intervalIntegrable ..)]
  norm_num [clock, hd.ne']

/-- A tangential subsegment from `lo` to `hi` carries exactly its length times the
submitted outward-normal density, integrated over the whole physical duration. -/
theorem face_transfer (cell : Square) (faces : Faces) (side : Side) {duration : ℝ}
    (hd : 0 < duration) (lo hi : ℝ) :
    (∫ t in (0 : ℝ)..duration, ∫ r in lo..hi, outwardTrace cell side (current cell faces duration t) r) =
      (hi - lo) * side.normal faces := by
  simp only [current_trace, intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [show ∀ t, (hi - lo) * (rate duration t * side.normal faces) =
      rate duration t * ((hi - lo) * side.normal faces) from fun t => by ring]
  rw [intervalIntegral.integral_mul_const, rate_integral hd, one_mul]

/-- Opposite outward traces stay compatible at every time and point of their
overlap. The tangential coordinates may differ across a periodic identification. -/
theorem compatible_traces (cell₁ cell₂ : Square) (faces₁ faces₂ : Faces) (side₁ side₂ : Side)
    (compatible : side₁.normal faces₁ = -side₂.normal faces₂) (duration t r₁ r₂ : ℝ) :
    outwardTrace cell₁ side₁ (current cell₁ faces₁ duration t) r₁ =
      -outwardTrace cell₂ side₂ (current cell₂ faces₂ duration t) r₂ := by
  rw [current_trace, current_trace, compatible, mul_neg]

/-- The masses at the two closed endpoints equal the input amounts. -/
theorem endpoint_masses (cell : Square) (a b : ℝ) {duration : ℝ} (hd : 0 < duration) :
    (∫ z in cell.cell, density cell a b duration 0 z) = a ∧
      (∫ z in cell.cell, density cell a b duration duration z) = b := by
  rw [density_mass, density_mass]
  simp [phaseMass, clock_endpoints.1, clock_endpoints.2, hd.ne']

private theorem unit_parameter {duration t : ℝ} (hd : 0 < duration) (ht : t ∈ Icc 0 duration) :
    t / duration ∈ Icc 0 1 := ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩

/-- An admitted signed face cannot reverse direction during a cubic phase. -/
theorem rate_nonneg {duration t : ℝ} (hd : 0 < duration) (ht : t ∈ Icc 0 duration) :
    0 ≤ rate duration t := by
  have hs := unit_parameter hd ht
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2)) hd.le

private theorem density_nonneg (cell : Square) {a b duration t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < duration) (ht : t ∈ Icc 0 duration) (z : ℂ) :
    0 ≤ density cell a b duration t z := by
  have hs := unit_parameter hd ht
  have lower := clock_increasing.monotoneOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hs hs.1
  have upper := clock_increasing.monotoneOn hs (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hs.2
  rw [clock_endpoints.1] at lower
  rw [clock_endpoints.2] at upper
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr upper) ha) (mul_nonneg lower hb)) (sq_nonneg _)

/-- Velocity equals the current divided by the uniform density, with value zero at vacuum. -/
def velocity (cell : Square) (faces : Faces) (a b duration t : ℝ) (z : ℂ) : ℂ :=
  (density cell a b duration t z)⁻¹ • current cell faces duration t z

private theorem zero_current (cell : Square) (duration t : ℝ) (z : ℂ) :
    current cell ⟨0, 0, 0, 0⟩ duration t z = 0 := by
  simp [current, Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval,
    show (⟨0, 0⟩ : ℂ) = 0 from rfl]

/-- Momentum holds on the closed phase. A nonzero field requires positive total
endpoint mass, and the cubic speed vanishes at both endpoints. -/
theorem momentum (cell : Square) (faces : Faces) {a b duration t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (wet : 0 < a + b ∨ faces = ⟨0, 0, 0, 0⟩)
    (hd : 0 < duration) (ht : t ∈ Icc 0 duration) (z : ℂ) :
    density cell a b duration t z • velocity cell faces a b duration t z =
      current cell faces duration t z := by
  by_cases hz : density cell a b duration t z = 0
  · rw [hz, zero_smul]
    rcases wet with hab | rfl
    · rcases ht.1.eq_or_lt with h₀ | h₀
      · simp [← h₀, current, rate, speed]
      rcases ht.2.eq_or_lt with h₁ | h₁
      · simp [h₁, current, rate, speed, hd.ne']
      have hm := phaseMass_pos ha hb hab ⟨div_pos h₀ hd, (div_lt_one hd).2 h₁⟩
      exact ((div_pos hm (sq_pos_of_pos cell.side_pos)).ne' hz).elim
    · exact (zero_current ..).symm
  · rw [velocity, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- At each time, the uniform density and velocity realize the four instantaneous
RT₀ face values and the prescribed cell mass. -/
theorem realizes_cell (cell : Square) (faces : Faces) {a b duration t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (wet : 0 < a + b ∨ faces = ⟨0, 0, 0, 0⟩)
    (hd : 0 < duration) (ht : t ∈ Icc 0 duration) :
    RealizesCell cell (faceSmul (rate duration t) faces) (phaseMass a b (t / duration))
      (density cell a b duration t) (velocity cell faces a b duration t) where
  integrable := cell.integrable_cell continuousOn_const
  nonneg := .of_forall fun z => density_nonneg cell ha hb hd ht z
  total := density_mass cell a b duration t
  momentum := .of_forall fun z => by
    rw [momentum cell faces ha hb wet hd ht, current_eq_rt0]

/-- The cell area times the squared spatial norm of its integrated field. -/
def cellQuadratic (cell : Square) (faces : Faces) : ℝ := cell.side ^ 4 * faces.meanSq

theorem cellQuadratic_eq_integral (cell : Square) (faces : Faces) :
    cellQuadratic cell faces = cell.side ^ 2 * ∫ z in cell.cell, ‖faces.onSquare cell z‖ ^ 2 := by
  rw [Faces.integral_sq, cellQuadratic]
  ring

private theorem action_factor (cell : Square) (faces : Faces) (a b duration : ℝ) (tz : ℝ × ℂ) :
    actionDensity (density cell a b duration) (velocity cell faces a b duration) tz =
      timedPhaseActionDensity a b duration tz.1 * (cell.side ^ 2 * ‖faces.onSquare cell tz.2‖ ^ 2) := by
  simp only [actionDensity, velocity, density, current, rate, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, timedPhaseActionDensity]
  by_cases hm : phaseMass a b (tz.1 / duration) = 0
  · simp [hm]
  · field_simp [hm, cell.side_pos.ne']

/-- Lebesgue time on the interior of the physical phase. -/
abbrev phaseTime (duration : ℝ) : Measure ℝ := volume.restrict (Ioo 0 duration)

/-- The constructed physical kinetic action is integrable on the space-time product.
Its integral is the exact cell quadratic divided by duration times the unit-phase integral.
The zero field also covers a cell that stays dry for the entire phase. -/
theorem physical_action (cell : Square) (faces : Faces) {a b duration : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (wet : 0 < a + b ∨ faces = ⟨0, 0, 0, 0⟩) (hd : 0 < duration) :
    let energy := actionDensity (density cell a b duration) (velocity cell faces a b duration)
    let spacetime := (phaseTime duration).prod (volume.restrict cell.cell)
    Integrable energy spacetime ∧ (∫ tz, energy tz ∂spacetime) =
      cellQuadratic cell faces / duration * ∫ s, phaseActionDensity a b s ∂slabTime := by
  dsimp only
  rcases wet with hab | rfl
  · obtain ⟨hint, hval⟩ := phaseAction_duration ha hb hab hd
    have ht : Integrable (timedPhaseActionDensity a b duration) (phaseTime duration) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 hint
    have it : (∫ t, timedPhaseActionDensity a b duration t ∂phaseTime duration) =
        (∫ s, phaseActionDensity a b s ∂slabTime) / duration :=
      ((intervalIntegral.integral_of_le hd.le).trans integral_Ioc_eq_integral_Ioo).symm.trans hval
    let spatial (z : ℂ) := cell.side ^ 2 * ‖faces.onSquare cell z‖ ^ 2
    have hc : Continuous (faces.onSquare cell) := by
      change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
      simp only [Faces.parent]
      fun_prop
    have hs : Integrable spatial (volume.restrict cell.cell) :=
      cell.integrable_cell (continuous_const.mul (hc.norm.pow 2)).continuousOn
    have ispace : (∫ z in cell.cell, spatial z) = cellQuadratic cell faces := by
      rw [cellQuadratic_eq_integral]
      exact integral_const_mul _ _
    constructor
    · exact (ht.mul_prod hs).congr (.of_forall fun tz => (action_factor cell faces a b duration tz).symm)
    · simp only [action_factor]
      rw [integral_prod_mul (μ := phaseTime duration) (ν := volume.restrict cell.cell)
        (timedPhaseActionDensity a b duration) spatial, it, ispace]
      ring
  · have hz : actionDensity (density cell a b duration) (velocity cell ⟨0, 0, 0, 0⟩ a b duration) = 0 := by
      funext tz
      simp [actionDensity, velocity, zero_current]
    simp [hz, cellQuadratic, Faces.meanSq]

/-- For a cell with positive total endpoint mass, the rational phase budget bounds
the physical action. When both endpoints are wet the smaller of the two bounds applies. -/
theorem physical_action_le (cell : Square) (faces : Faces) {a b duration : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hd : 0 < duration) :
    let energy := actionDensity (density cell a b duration) (velocity cell faces a b duration)
    (∫ tz, energy tz ∂(phaseTime duration).prod (volume.restrict cell.cell)) ≤
      cellQuadratic cell faces / duration *
        (if 0 < min a b then min (5 / (a + b)) (6 / (5 * min a b)) else 5 / (a + b)) := by
  dsimp only
  rw [(physical_action cell faces ha hb (.inl hab) hd).2]
  have hq : 0 ≤ cellQuadratic cell faces := by
    rw [cellQuadratic_eq_integral]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hq hd.le)
  split_ifs with hwet
  · exact le_min (phaseAction_le_five ha hb hab) (phaseAction_le_both_wet
      (hwet.trans_le (min_le_left a b)) (hwet.trans_le (min_le_right a b)))
  · exact phaseAction_le_five ha hb hab

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift
