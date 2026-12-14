import Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory
import Navier.FreeSurface.PiecewiseCharge.DeclaredSplit

/-! The wind route of a reference shifted by its time defect.

The stored quadratic `C` of a cell declares the summed words `Λ`, a drift part `Λ - Λe` and a time
defect `Λe`, and is shifted by the primitive of its defect: `U = C + D P θ • ψ`,
`ψ = shiftDirection β h` (`DeclaredShift`). With wind the shifted reference pays a traction and a
mismatch word, assembled here from the rows of two allowance kernel calls: one on the cell's
packet, one on the shift packet.

* The shift packet (`shiftPacket`: `ψ` at all three nodes) carries the drift on `ψ` exactly: its
  traction root is that of the constant reference `ψ` (`shiftPacket_cellTraction`) and its mismatch
  against no declared load is `∫ ‖driftChannel ψ‖` (`shiftPacket_cellMismatch`).
* Traction (`shiftedTraction_le_of_rows`): `shiftedTraction_le` with the traction rows of the cell's
  packet, `|α| r_T s r_η ≤ T_C`, and of the shift packet, `|α| r_T' s r_η' ≤ T_ψ`, gives
  `T ≥ T_C + (4/81) D T_ψ`.
* Mismatch (`shiftedMismatch_le_of_rows_split`): `shiftedMismatch_le` and `shiftedMismatch_rank_le`
  bound it by the mismatch of `λ(Λ + (β/3, 0, 0))` on `C`, plus `(4/81) D ∫ ‖driftChannel ψ‖` and
  `(D ^ 2 / 36) ‖μ‖`. The first is `cellMismatch_le_of_rows_split` at the summed words
  `Λ + (β/3, 0, 0)` and the defect words `Λe + (β/3, 0, 0)`: the drift part stays `Λ - Λe`, the
  allowance rows are at the layer words of `c - c̃`, the price row is on `Λe + (β/3, 0, 0)`. The
  second has no declared load against it, so the shift packet's allowance rows are at the layer
  words of the TRUE coefficients, with no remainder (`shiftPacket_channel_le_of_rows`). Then
  `Z ≥ a + ρd + ρe + (4/81) D a_ψ + (D ^ 2 / 36) N`.
* Crosswind: no traction (`tractionRoot_crosswind`), and the mismatch is at most the price of the
  shifted load (`shiftedMismatch_crosswind_le`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind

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
open Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftDeclared (poloidalH_norm_le)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftAllowanceRows DriftDeclared DriftDeclaredHistory DeclaredCharge
open DeclaredDefect DeclaredSplit DeclaredShift

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The shift packet -/

section Packet

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (β : Fin 3 → Fin 2 → Primal)
  (hw : Fin 3 → Fin 2 → ℚ) (dual : Fin 3 → DualValues)

/-- **The traction of the shift packet.** Its traction root is that of the constant reference
`ψ = shiftDirection (β m) (hw m)`. -/
theorem shiftPacket_cellTraction (cf : ℝ → DriftCoefficients) :
    cellTraction (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start cf =
      tractionRoot (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf
        (fun _ => shiftDirection c hc m (β m) (hw m)) := by
  have constant : form (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start =
      fun _ => shiftDirection c hc m (β m) (hw m) :=
    funext fun t => shiftPacket_form c hc m β hw dual start t
  unfold cellTraction
  rw [constant]
  rfl

/-- **The mismatch of the shift packet.** Against no declared load it is `∫ ‖driftChannel ψ‖`. -/
theorem shiftPacket_cellMismatch (cf : ℝ → DriftCoefficients) :
    cellMismatch (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start cf
        (fun _ => 0) =
      ∫ t in start..start + (c.duration : ℝ),
        ‖driftChannel (point c hc) (frequency m) (cf t) (shiftDirection c hc m (β m) (hw m))‖ := by
  have constant : form (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start =
      fun _ => shiftDirection c hc m (β m) (hw m) :=
    funext fun t => shiftPacket_form c hc m β hw dual start t
  unfold cellMismatch declaredMismatch
  rw [constant]
  simp only [map_zero, sub_zero]
  rfl

/-- **The drift on the shift direction from rows.** For true coefficients bounded on the cell and
below the layer words `w` almost everywhere, the readers of the shift packet below the moments `M`
and the allowance rows of the shift packet at `w`: `∫ ‖driftChannel ψ‖ ≤ a`. No surrogate and no
remainder enter: the shift packet declares no load. -/
theorem shiftPacket_channel_le_of_rows {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (w : LayerWords) (M : ReaderMoments) (r : AllowanceRoots) {allowance : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance) :
    ∫ t in start..start + (c.duration : ℝ),
      ‖driftChannel (point c hc) (frequency m) (cf t) (shiftDirection c hc m (β m) (hw m))‖ ≤
        allowance := by
  have split := cellMismatch_le_without_surrogate (shiftPacket c β hw dual)
    (shiftPacket_valid hc β hw dual) m start cf measurable bounded (fun _ => 0) continuous_const
  have allowed := driftAllowance_le_of_rows (shiftPacket c β hw dual)
    (shiftPacket_valid hc β hw dual) m start cf w M r layer below rows
  rw [shiftPacket_cellMismatch c hc] at split
  simp only [norm_zero, intervalIntegral.integral_zero, add_zero] at split
  exact split.trans allowed

end Packet

/-! ### The traction and the mismatch of the shifted reference -/

section Shifted

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (β : Fin 3 → Fin 2 → Primal)
  (hw : Fin 3 → Fin 2 → ℚ) (dual : Fin 3 → DualValues)

/-- **The traction of the shifted reference from rows.** For coefficients bounded on the cell with
the surface speed below `s ≥ 0` almost everywhere: the height moments `Mη` of the cell's packet and
`Mψ` of the shift packet, the traction and height rows of each (`r_T`, `r_η`; `r_T'`, `r_η'`), the
traction words `|α| r_T s r_η ≤ T_C`, `|α| r_T' s r_η' ≤ T_ψ` and the row `T_C + (4/81) D T_ψ ≤ T`.
Then the traction root of `C + D P θ • ψ` is at most `T`. -/
theorem shiftedTraction_le_of_rows {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    {s Mη Mψ rt rη rt' rη' TC Tψ T : ℝ} (word : 0 ≤ s)
    (surfaceWord : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), |surface (cf t)| ≤ s)
    (height : ∫ x in start..start + (c.duration : ℝ),
      ‖formPhysicalHeight _ _ (form c hc m start x)‖ ^ 2 ≤ Mη)
    (shiftHeight : ∫ x in start..start + (c.duration : ℝ),
      ‖formPhysicalHeight (point c hc) (frequency m)
        (form (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start x)‖ ^ 2 ≤ Mψ)
    (tractionRow : 0 ≤ rt ∧ (point c hc).1.viscosity ^ 2 * waveSquare (frequency m) ≤ 4 * rt ^ 4)
    (heightRow : 0 ≤ rη ∧ Mη ≤ rη ^ 2)
    (shiftTractionRow : 0 ≤ rt' ∧
      (point c hc).1.viscosity ^ 2 * waveSquare (frequency m) ≤ 4 * rt' ^ 4)
    (shiftHeightRow : 0 ≤ rη' ∧ Mψ ≤ rη' ^ 2)
    (cellRow : |windWave (frequency m)| * rt * s * rη ≤ TC)
    (shiftRow : |windWave (frequency m)| * rt' * s * rη' ≤ Tψ)
    (sum : TC + 4 / 81 * (c.duration : ℝ) * Tψ ≤ T) :
    tractionRoot (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf
      (shifted c hc m start (shiftDirection c hc m (β m) (hw m))) ≤ T := by
  have hD : (0 : ℝ) ≤ c.duration := by exact_mod_cast hc.2.le
  have own := cellTraction_le_of_rows c hc m start cf word surfaceWord height tractionRow heightRow
    cellRow
  have packet := cellTraction_le_of_rows (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual)
    m start cf word surfaceWord shiftHeight shiftTractionRow shiftHeightRow shiftRow
  rw [shiftPacket_cellTraction c hc] at packet
  have bound := shiftedTraction_le c hc m start (shiftDirection c hc m (β m) (hw m)) cf measurable
    bounded
  have scaled := mul_le_mul_of_nonneg_left packet (by positivity : (0 : ℝ) ≤ 4 / 81 * c.duration)
  linarith

/-- **The mismatch of the shifted reference from rows, split.** Summed words `Λ`, defect words `Λe`,
the shift along `ψ = shiftDirection (β m) (hw m)` and the rank-one load of the constant words `μw`;
true and surrogate coefficients bounded on the cell. Rows on the cell's packet: the allowance rows
at the layer words `w` of `c - c̃` with the moments `M`, the price row of `Λe + (β/3, 0, 0)`
(`D · declaredKinetic ≤ ρe ^ 2`, `ρe ≥ 0`); on the shift packet: the allowance rows at the layer
words `wψ` of the TRUE coefficients with its moments `Mψ`, the allowance word `aψ`; the size row of
`μw` (`declaredKinetic ≤ D N ^ 2`, `N ≥ 0`); the premise that the projection remainder of the drift
part `Λ - Λe` is at most `ρd`; and the row `a + ρd + ρe + (4/81) D aψ + (D ^ 2 / 36) N ≤ Z`. Then
the mismatch of the shifted declared load on `C + D P θ • ψ` is at most `Z`. -/
theorem shiftedMismatch_le_of_rows_split {Cc Cs : ℝ} (cf cs : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure start (start + (c.duration : ℝ))))
    (boundedS : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cs t‖ ≤ Cs)
    (words defect : Fin 2 → Fin 3 → Primal) (μw : Fin 2 → Primal)
    (w : LayerWords) (M : ReaderMoments) (r : AllowanceRoots)
    (wψ : LayerWords) (Mψ : ReaderMoments) (rψ : AllowanceRoots) {a ρd ρe aψ N Z : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t - cs t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r a)
    (shiftLayer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t) wψ)
    (shiftBelow : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) wψ.level
      (form (shiftPacket c β hw dual) (shiftPacket_valid hc β hw dual) m start) Mψ)
    (shiftRows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) wψ Mψ rψ aψ)
    (projection : ∫ x in start..start + (c.duration : ℝ),
      ‖driftChannel _ _ (cs x) (form c hc m start x) -
        declaredLoad c hc m start (words - defect) x‖ ≤ ρd)
    (priceWord : 0 ≤ ρe)
    (price : (c.duration : ℝ) * declaredKinetic c m (defect + shiftWords (β m)) ≤ ρe ^ 2)
    (sizeWord : 0 ≤ N)
    (size : (declaredKinetic c m (fun p _ => μw p) : ℝ) ≤ (c.duration : ℝ) * N ^ 2)
    (sum : a + ρd + ρe + 4 / 81 * (c.duration : ℝ) * aψ + (c.duration : ℝ) ^ 2 / 36 * N ≤ Z) :
    declaredMismatch (point c hc) (frequency m) start (start + (c.duration : ℝ)) cf
      (shifted c hc m start (shiftDirection c hc m (β m) (hw m)))
      (shiftedLoad c hc m start (shiftDirection c hc m (β m) (hw m))
        (declaredLoad c hc m start words)
        (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m μw))) ≤
      Z := by
  have hD : (0 : ℝ) ≤ c.duration := by exact_mod_cast hc.2.le
  set ψ := shiftDirection c hc m (β m) (hw m) with hψ
  set mu := Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (declaredVelocity c hc m μw)
  have first := shiftedMismatch_le c hc m start ψ cf measurable bounded
    (declaredLoad c hc m start words)
    (continuous_time_memLp (declaredLoad_continuous c hc m start words)) mu
  have load : (fun t => declaredLoad c hc m start words t +
      defectProfile ((t - start) / (c.duration : ℝ)) •
        Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ ψ)) =
      declaredLoad c hc m start (words + shiftWords (β m)) := by
    funext t
    rw [hψ, shiftDirection_velocity]
    exact DeclaredShift.declaredLoad_shift c hc m start words (β m) t
  rw [load] at first
  have drift : ∫ x in start..start + (c.duration : ℝ),
      ‖driftChannel _ _ (cs x) (form c hc m start x) - declaredLoad c hc m start
        ((words + shiftWords (β m)) - (defect + shiftWords (β m))) x‖ ≤ ρd := by
    rwa [add_sub_add_right_eq_sub]
  have split := cellMismatch_le_of_rows_split c hc m start cf cs measurable bounded measurableS
    boundedS (words + shiftWords (β m)) (defect + shiftWords (β m)) w M r layer below rows drift
    priceWord price
  have rank := shiftedMismatch_rank_le c hc m start ψ cf measurable bounded mu
  have channel := shiftPacket_channel_le_of_rows c hc m start β hw dual cf measurable bounded wψ Mψ
    rψ shiftLayer shiftBelow shiftRows
  have norm := declaredVelocity_norm_le c hc m μw sizeWord size
  have scaledChannel := mul_le_mul_of_nonneg_left channel
    (by positivity : (0 : ℝ) ≤ 4 / 81 * c.duration)
  have scaledNorm := mul_le_mul_of_nonneg_left norm
    (by positivity : (0 : ℝ) ≤ (c.duration : ℝ) ^ 2 / 36)
  linarith

end Shifted

/-! ### The crosswind mode -/

/-- Crosswind: the traction root of any reference vanishes. -/
theorem tractionRoot_crosswind (p : Point) (a b : ℝ) (cf : ℝ → DriftCoefficients)
    (C : ℝ → W p (frequency 1)) : tractionRoot p (frequency 1) a b cf C = 0 := by
  unfold tractionRoot
  simp [crosswind_traction _ _ frequency_one_crosswind]

/-- **The crosswind mismatch of the shifted reference.** The crosswind mode has no kinetic channel:
with the price row of `Λ + (β/3, 0, 0)`, `D · declaredKinetic ≤ ρ ^ 2`, `ρ ≥ 0`, and `N ≥ ‖μ‖`, the
mismatch of the shifted declared load is at most `ρ + (D ^ 2 / 36) N`. -/
theorem shiftedMismatch_crosswind_le (c : CellData) (hc : c.Valid) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (words : Fin 2 → Fin 3 → Primal) (β : Fin 2 → Primal)
    (hw : Fin 2 → ℚ) (mu : H (point c hc) (frequency 1)) {ρ N : ℝ} (word : 0 ≤ ρ)
    (price : (c.duration : ℝ) * declaredKinetic c 1 (words + shiftWords β) ≤ ρ ^ 2)
    (size : ‖mu‖ ≤ N) :
    declaredMismatch (point c hc) (frequency 1) start (start + (c.duration : ℝ)) cf
      (shifted c hc 1 start (shiftDirection c hc 1 β hw))
      (shiftedLoad c hc 1 start (shiftDirection c hc 1 β hw) (declaredLoad c hc 1 start words) mu) ≤
      ρ + (c.duration : ℝ) ^ 2 / 36 * N := by
  have order : start ≤ start + (c.duration : ℝ) :=
    le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have continuous : Continuous (shiftedLoad c hc 1 start (shiftDirection c hc 1 β hw)
      (declaredLoad c hc 1 start words) mu) :=
    ((declaredLoad_continuous c hc 1 start words).add
      ((defectProfile_continuous _ _).smul continuous_const)).add
      ((shiftWeight_continuous _ _).smul continuous_const)
  refine le_trans ?_ (shiftedLoad_words_integral_le c hc 1 start words β hw mu word price size)
  unfold declaredMismatch
  simp only [crosswind_channel _ _ frequency_one_crosswind, zero_sub, norm_neg]
  exact intervalIntegral.integral_mono_on order
    (((poloidalH _ _).continuous.comp continuous).norm.intervalIntegrable _ _)
    (continuous.norm.intervalIntegrable _ _) fun x _ => poloidalH_norm_le _ _ _

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_cellTraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_cellTraction

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_cellMismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_cellMismatch

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_channel_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftPacket_channel_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedTraction_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedTraction_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedMismatch_le_of_rows_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedMismatch_le_of_rows_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.tractionRoot_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.tractionRoot_crosswind

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedMismatch_crosswind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind.shiftedMismatch_crosswind_le
