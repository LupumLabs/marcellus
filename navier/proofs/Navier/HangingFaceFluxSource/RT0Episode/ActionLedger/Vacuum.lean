import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy

/-! A nonzero integrated trace requires a wet state in the same time window.
The argument allows nonuniform density and accounts for the entire local field. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger

open MeasureTheory Set
open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)

/-- Local mass and momentum on one physical time slice. -/
structure RealizesCell (cell : Square) (faces : Faces) (mass : ℝ)
    (density : ℂ → ℝ) (velocity : ℂ → ℂ) : Prop where
  integrable : Integrable density (volume.restrict cell.cell)
  nonneg : ∀ᵐ z ∂volume.restrict cell.cell, 0 ≤ density z
  total : (∫ z in cell.cell, density z) = mass
  momentum : ∀ᵐ z ∂volume.restrict cell.cell, density z • velocity z = faces.onSquare cell z

private theorem zeroFaces_of_ae_zero (cell : Square) {faces : Faces}
    (zero : faces.onSquare cell =ᵐ[volume.restrict cell.cell] 0) : faces = ⟨0, 0, 0, 0⟩ := by
  have integral_zero : (∫ z in cell.cell, ‖faces.onSquare cell z‖ ^ 2) = 0 := by
    calc
      _ = ∫ _ : ℂ in cell.cell, (0 : ℝ) := integral_congr_ae (zero.mono fun z hz => by simp [hz])
      _ = 0 := by simp
  rw [Faces.integral_sq] at integral_zero
  have mean_zero := (mul_eq_zero.mp integral_zero).resolve_left (pow_ne_zero _ cell.side_pos.ne')
  have squares : faces.west ^ 2 + faces.east ^ 2 + faces.south ^ 2 + faces.north ^ 2 ≤ 0 := by
    dsimp [Faces.meanSq] at mean_zero
    nlinarith only [mean_zero, sq_nonneg (faces.west + faces.east),
      sq_nonneg (faces.south + faces.north)]
  apply Faces.ext <;> apply sq_eq_zero_iff.mp <;>
    nlinarith only [squares, sq_nonneg faces.west, sq_nonneg faces.east, sq_nonneg faces.south,
      sq_nonneg faces.north]

/-- A vacuum density and any velocity have zero momentum. For a rectangular RT₀
field this forces every normal, including a throughflow normal, to vanish. -/
theorem rt0_faces_eq_zero_of_mass_zero (cell : Square) {faces : Faces}
    {density : ℂ → ℝ} {velocity : ℂ → ℂ} (integrable : Integrable density (volume.restrict cell.cell))
    (nonneg : ∀ᵐ z ∂volume.restrict cell.cell, 0 ≤ density z)
    (mass_zero : (∫ z in cell.cell, density z) = 0)
    (momentum : ∀ᵐ z ∂volume.restrict cell.cell,
      density z • velocity z = faces.onSquare cell z) : faces = ⟨0, 0, 0, 0⟩ := by
  have density_zero := (integral_eq_zero_iff_of_nonneg_ae nonneg integrable).mp mass_zero
  apply zeroFaces_of_ae_zero cell
  filter_upwards [density_zero, momentum] with z hd hj
  simp only [← hj, show density z = 0 from hd, zero_smul, Pi.zero_apply]

/-- Any nonzero integrated subface transfer supplies a wet time before the end
of that same open window. A time slice supplies its actual mass and momentum. -/
theorem exists_wet_time_of_nonzero_transfer (cell : Square) (side : Side) (length : ℝ)
    {lo hi : ℝ} {faces : ℝ → Faces} {mass : ℝ → ℝ}
    {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (realizes : ∀ᵐ t ∂volume.restrict (Ioo lo hi),
      RealizesCell cell (faces t) (mass t) (density t) (velocity t))
    (transfer : (∫ t in Ioo lo hi, length * side.normal (faces t)) ≠ 0) :
    ∃ t ∈ Ioo lo hi, 0 < mass t := by
  by_contra! dry
  have zero_trace : (fun t => length * side.normal (faces t)) =ᵐ[volume.restrict (Ioo lo hi)] 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo, realizes]
      with t ht data
    have mass_zero : (∫ z in cell.cell, density t z) = 0 :=
      le_antisymm (data.total.trans_le (dry t ht)) (integral_nonneg_of_ae data.nonneg)
    have zero := rt0_faces_eq_zero_of_mass_zero cell data.integrable data.nonneg mass_zero data.momentum
    cases side <;> simp [zero, Side.normal]
  apply transfer
  rw [integral_congr_ae zero_trace]
  simp

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger
