import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls.Fixtures
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift

/-! Physical cubic bootstrap on the translated five-square periodic patch. The
simultaneous phase retains the exact signed ledger despite the dry ordinary inputs. -/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls

open Navier.HangingFaceFlux (planarDivergence)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)
open Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation (faceSmul)
open FiniteAction (actionDensity clock clock_endpoints clock_increasing slabTime)
open scoped BigOperators

noncomputable section

def bootstrapMass (c : Cell) (t : ℝ) : ℝ := phaseMass (bootstrapStart c) (bootstrapFinish c) t

def bootstrapRate (t : ℝ) (e : Edge) : ℝ := PhaseLift.rate 1 t * bootstrapLedger e

def bootstrapCurrent (t : ℝ) (c : Cell) : ℂ → ℂ :=
  PhaseLift.current (physicalSquare true c) (physicalFaces bootstrapSides c) 1 t

def bootstrapDensity (c : Cell) : ℝ → ℂ → ℝ :=
  PhaseLift.density (physicalSquare true c) (bootstrapStart c) (bootstrapFinish c) 1

def bootstrapVelocity (c : Cell) : ℝ → ℂ → ℂ :=
  PhaseLift.velocity (physicalSquare true c) (physicalFaces bootstrapSides c)
    (bootstrapStart c) (bootstrapFinish c) 1

theorem bootstrap_density_mass (c : Cell) (t : ℝ) :
    (∫ z in (physicalSquare true c).cell, bootstrapDensity c t z) = bootstrapMass c t := by
  simpa only [bootstrapDensity, bootstrapMass, div_one] using
    PhaseLift.density_mass (physicalSquare true c) (bootstrapStart c) (bootstrapFinish c) 1 t

theorem bootstrap_mass_endpoints (c : Cell) :
    bootstrapMass c 0 = bootstrapStart c ∧ bootstrapMass c 1 = bootstrapFinish c := by
  simp [bootstrapMass, phaseMass, clock_endpoints.1, clock_endpoints.2]

theorem bootstrap_interior_wet (c : Cell) {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < bootstrapMass c t := by
  obtain ⟨ha, hb, hab⟩ := bootstrap_wet_at_endpoint (R := ℝ) c
  exact phaseMass_pos ha hb hab ht

theorem bootstrap_realizes_cell (c : Cell) {t : ℝ} (ht : t ∈ Icc 0 1) :
    RealizesCell (physicalSquare true c)
      (physicalFaces (fun k s => PhaseLift.rate 1 t * bootstrapSides k s) c)
      (bootstrapMass c t) (bootstrapDensity c t) (bootstrapVelocity c t) := by
  obtain ⟨ha, hb, hab⟩ := bootstrap_wet_at_endpoint (R := ℝ) c
  simpa only [bootstrapMass, bootstrapDensity, bootstrapVelocity, faceSmul, physicalFaces, div_one] using
    PhaseLift.realizes_cell (physicalSquare true c) (physicalFaces bootstrapSides c)
      ha hb (.inl hab) zero_lt_one ht

/-- All four dry starts grow with the same quadratic leading term. -/
theorem bootstrap_quadratic_onset (c : Cell) (dry : (bootstrapStart c : ℝ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    bootstrapMass c t = t ^ 2 * (3 - 2 * t) ∧ t ^ 2 ≤ bootstrapMass c t := by
  have wet : (bootstrapFinish c : ℝ) = 1 := by
    fin_cases c <;> first | rfl | norm_num [bootstrapStart] at dry
  have eq : bootstrapMass c t = t ^ 2 * (3 - 2 * t) := by
    simp [bootstrapMass, phaseMass, dry, wet, clock]
    ring
  exact ⟨eq, by rw [eq]; nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2)]⟩

/-- The rate satisfies each signed edge total and vanishes on disabled edges. -/
theorem bootstrap_rate_sign (e : Edge) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ bootstrapRate t e * bootstrapLedger e ∧
      ((bootstrapLedger e : ℝ) = 0 → bootstrapRate t e = 0) := by
  have hs : 0 ≤ PhaseLift.rate 1 t := PhaseLift.rate_nonneg zero_lt_one ht
  refine ⟨?_, fun hz => by simp [bootstrapRate, hz]⟩
  simpa only [bootstrapRate, pow_two, mul_assoc] using
    mul_nonneg hs (sq_nonneg (bootstrapLedger e : ℝ))

theorem bootstrap_rate_integral (e : Edge) :
    (∫ t in (0 : ℝ)..1, bootstrapRate t e) = bootstrapLedger e := by
  simp only [bootstrapRate, intervalIntegral.integral_mul_const, PhaseLift.rate_integral zero_lt_one,
    one_mul]

theorem bootstrap_rate_matches (t : ℝ) :
    Matches (bootstrapRate t) (fun c s => PhaseLift.rate 1 t * bootstrapSides c s) :=
  bootstrap_matches.scale (PhaseLift.rate 1 t)

theorem bootstrap_current_eq (t : ℝ) (c : Cell) :
    bootstrapCurrent t c = fieldOn (fun k s => PhaseLift.rate 1 t * bootstrapSides k s) true c := by
  unfold bootstrapCurrent
  rw [PhaseLift.current_eq_rt0]
  rfl

/-- The actual RT₀ normal traces coincide on all ordinary and periodic segment pairs. -/
theorem bootstrap_pointwise_traces (t : ℝ) (e : Edge) (r : ℝ) :
    let q := fun c s => PhaseLift.rate 1 t * bootstrapSides c s
    normalAt q true (segment e).depart (segment e).axis.departSide r =
      normalAt q true (segment e).arrive (segment e).axis.arriveSide r :=
  (bootstrap_rate_matches t).physical_trace true e r

/-- The outward traces of the two actual currents cancel along each paired segment. -/
theorem bootstrap_outward_traces (t : ℝ) (e : Edge) (r : ℝ) :
    PhaseLift.outwardTrace (physicalSquare true (segment e).depart) (segment e).axis.departSide
        (bootstrapCurrent t (segment e).depart) r =
      -PhaseLift.outwardTrace (physicalSquare true (segment e).arrive) (segment e).axis.arriveSide
        (bootstrapCurrent t (segment e).arrive) r := by
  have h := bootstrap_pointwise_traces t e r
  cases ha : (segment e).axis <;>
    simpa [normalAt, PhaseLift.outwardTrace, bootstrap_current_eq, ha, Axis.departSide, Axis.arriveSide]
      using h

/-- Integration on the actual departing segment and unit slab recovers its submitted total. -/
theorem bootstrap_physical_face_transfer (e : Edge) :
    let f := placedSegment true e
    (∫ t in (0 : ℝ)..1, ∫ r in (f.lo : ℝ) / 2..(f.hi : ℝ) / 2,
      PhaseLift.outwardTrace (physicalSquare true (segment e).depart) (segment e).axis.departSide
        (bootstrapCurrent t (segment e).depart) r) = (bootstrapLedger e : ℝ) := by
  let f := placedSegment true e
  obtain ⟨hlt, hlen⟩ := (segments_at_faces true e).2.2.2
  have len : (f.hi : ℝ) / 2 - (f.lo : ℝ) / 2 = length e := by
    rw [← sub_div, ← Nat.cast_sub hlt.le, length, hlen]
  change (∫ t in (0 : ℝ)..1, ∫ r in (f.lo : ℝ) / 2..(f.hi : ℝ) / 2,
    PhaseLift.outwardTrace _ _ (bootstrapCurrent t (segment e).depart) r) = _
  unfold bootstrapCurrent
  rw [PhaseLift.face_transfer _ _ _ zero_lt_one, len, bootstrap_matches.depart]
  cases (segment e).axis <;> simp [Axis.departSide, Side.normal, physicalFaces]

/-- The time derivative of uniform density balances the divergence of the constructed field. -/
theorem bootstrap_continuity (c : Cell) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun u => bootstrapDensity c u z) (-planarDivergence (bootstrapCurrent t c) z) t := by
  apply PhaseLift.continuity
  have hf := congrFun (bootstrap_endpoint_balance (R := ℝ)) c
  change bootstrapStart c + balance bootstrapLedger c = (bootstrapFinish c : ℝ) at hf
  calc
    (bootstrapFinish c : ℝ) - bootstrapStart c = balance bootstrapLedger c := by linarith only [hf]
    _ = -(physicalSquare true c).side * (physicalFaces bootstrapSides c).net := by
      rw [bootstrap_matches.balance_eq_net, physicalSquare_side]
      rfl

theorem bootstrap_first_contact : bootstrapMass 1 (1 / 2) = 1 / 2 ∧
    ∀ t ∈ Ico (0 : ℝ) (1 / 2), bootstrapMass 1 t < 1 / 2 := by
  have h (t : ℝ) : bootstrapMass 1 t = clock t := by
    simp [bootstrapMass, phaseMass, bootstrapStart, bootstrapFinish]
  have mid : clock (1 / 2) = 1 / 2 := by norm_num [clock]
  refine ⟨by rw [h, mid], fun t ht => ?_⟩
  rw [h, ← mid]
  exact clock_increasing ⟨ht.1, ht.2.le.trans (by norm_num)⟩ (by constructor <;> norm_num) ht.2

theorem bootstrap_time_factor_integrable (c : Cell) :
    Integrable (phaseActionDensity (bootstrapStart c) (bootstrapFinish c)) slabTime := by
  obtain ⟨ha, hb, hab⟩ := bootstrap_wet_at_endpoint (R := ℝ) c
  exact phaseAction_integrable ha hb hab

/-- Price the five RT₀ cell forms with the measured cubic time factors. -/
theorem bootstrap_action_upper :
    (∑ c, localForm (bootstrapSides : SideValues ℝ) c *
      ∫ t, phaseActionDensity (bootstrapStart c) (bootstrapFinish c) t ∂slabTime) ≤ 2735 / 8 := by
  apply le_trans _ (show _ = (2735 / 8 : ℝ) from bootstrap_price).le
  apply Finset.sum_le_sum
  intro c _
  obtain ⟨ha, hb, hab⟩ := bootstrap_wet_at_endpoint (R := ℝ) c
  apply mul_le_mul_of_nonneg_left (phaseAction_le_five ha hb hab)
  fin_cases c <;> norm_num [bootstrap_forms]

def bootstrapCellEnergy (c : Cell) : ℝ × ℂ → ℝ :=
  actionDensity (bootstrapDensity c) (bootstrapVelocity c)

abbrev bootstrapSlabMeasure (c : Cell) : Measure (ℝ × ℂ) :=
  (PhaseLift.phaseTime 1).prod (volume.restrict (physicalSquare true c).cell)

/-- The priced forms are the spatial coefficients of the actual uniform lift. -/
theorem bootstrap_cell_physical_action (c : Cell) :
    Integrable (bootstrapCellEnergy c) (bootstrapSlabMeasure c) ∧
      (∫ tz, bootstrapCellEnergy c tz ∂bootstrapSlabMeasure c) =
        localForm (bootstrapSides : SideValues ℝ) c *
          ∫ t, phaseActionDensity (bootstrapStart c) (bootstrapFinish c) t ∂slabTime := by
  obtain ⟨ha, hb, hab⟩ := bootstrap_wet_at_endpoint (R := ℝ) c
  have hq : PhaseLift.cellQuadratic (physicalSquare true c) (physicalFaces bootstrapSides c) =
      localForm (bootstrapSides : SideValues ℝ) c := by
    rw [PhaseLift.cellQuadratic, physicalSquare_side]
    unfold localForm physicalFaces Faces.meanSq
    ring
  simpa only [bootstrapCellEnergy, bootstrapSlabMeasure, bootstrapDensity, bootstrapVelocity,
    hq, div_one] using
    PhaseLift.physical_action (physicalSquare true c) (physicalFaces bootstrapSides c) ha hb
      (.inl hab) (show (0 : ℝ) < 1 from zero_lt_one)

/-- Sum the actual space-time kinetic actions of the five cells. -/
theorem bootstrap_physical_action_upper :
    (∑ c : Cell, ∫ tz, bootstrapCellEnergy c tz ∂bootstrapSlabMeasure c) ≤ 2735 / 8 := by
  calc
    _ = ∑ c, localForm (bootstrapSides : SideValues ℝ) c *
        ∫ t, phaseActionDensity (bootstrapStart c) (bootstrapFinish c) t ∂slabTime :=
      Finset.sum_congr rfl fun c _ => (bootstrap_cell_physical_action c).2
    _ ≤ _ := bootstrap_action_upper

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls
