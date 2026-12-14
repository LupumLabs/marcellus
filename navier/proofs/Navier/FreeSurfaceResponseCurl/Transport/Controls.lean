import Navier.FreeSurfaceResponseCurl.Transport.Balance
import Navier.FreeSurfaceResponseCurl.Transport.ControlsFields

/-! Exact single-instant controls on the unit reference slab and unit
fundamental wavenumber. The controls are fields in the response basis. -/

namespace Navier.FreeSurfaceResponseCurl.Transport.Controls

open Navier.FreeSurfaceResponse Stretching

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def columnStretching (p : Parameters) (a b : ℝ) : ℝ :=
  columnMean p (stretchingDensity (velocity p a b))

def topFlux (p : Parameters) (a b : ℝ) : ℝ := areaFlux p (velocity p a b) 0

def columnTendency (p : Parameters) (a b : ℝ) : ℝ := columnMean p (transportDensity (velocity p a b))

/-- The two free amplitudes separate the full-column stretching from the
outward flux and from their signed difference. -/
theorem family_measurements (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b : ℝ) :
    columnStretching p a b = (-5 * a + b) * Real.sqrt 2 ∧
    topFlux p a b = -2 * a * Real.sqrt 2 ∧
    columnTendency p a b = (-3 * a + b) * Real.sqrt 2 := by
  have stretch : columnStretching p a b = (-5 * a + b) * Real.sqrt 2 :=
    fixed_column_stretching p depth fundamental a b
  have flux : topFlux p a b = -2 * a * Real.sqrt 2 := fixed_top_flux p depth fundamental a b
  refine ⟨stretch, flux, ?_⟩
  have balance := physical_column_transport_balance p (poloidalModes a b) transverseModes
  change columnTendency p a b = columnStretching p a b -
    (topFlux p a b - areaFlux p (velocity p a b) (-p.physical.1.depth)) / p.physical.1.depth at balance
  have bed : areaFlux p (velocity p a b) (-p.physical.1.depth) = 0 :=
    areaFlux_bed_zero p (poloidalModes a b) transverseModes (poloidal_bed a b)
  rw [balance, stretch, flux, bed, depth]
  ring

/-- With `W=r²` and `W=20r³−15r²`, both columns stretch by `-5√2`.
Their top fluxes are different and the nonlinear tendencies have opposite signs. -/
theorem equal_stretching_opposite_tendency (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    columnStretching p 1 0 = -5 * Real.sqrt 2 ∧ columnStretching p 5 20 = -5 * Real.sqrt 2 ∧
    topFlux p 1 0 = -2 * Real.sqrt 2 ∧ topFlux p 5 20 = -10 * Real.sqrt 2 ∧
    columnTendency p 1 0 = -3 * Real.sqrt 2 ∧ columnTendency p 5 20 = 5 * Real.sqrt 2 ∧
    columnTendency p 1 0 < 0 ∧ 0 < columnTendency p 5 20 := by
  obtain ⟨leftStretch, leftFlux, leftTendency⟩ := family_measurements p depth fundamental 1 0
  obtain ⟨rightStretch, rightFlux, rightTendency⟩ := family_measurements p depth fundamental 5 20
  rw [leftStretch, rightStretch, leftFlux, rightFlux, leftTendency, rightTendency]
  norm_num

/-- With `W=r²` and `W=4r³−3r²`, the outward flux is fixed while the
full-column tendencies have opposite signs. -/
theorem equal_flux_opposite_tendency (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    topFlux p 1 0 = -2 * Real.sqrt 2 ∧ topFlux p 1 4 = -2 * Real.sqrt 2 ∧
    columnTendency p 1 0 = -3 * Real.sqrt 2 ∧ columnTendency p 1 4 = Real.sqrt 2 ∧
    columnTendency p 1 0 < 0 ∧ 0 < columnTendency p 1 4 := by
  obtain ⟨_, leftFlux, leftTendency⟩ := family_measurements p depth fundamental 1 0
  obtain ⟨_, rightFlux, rightTendency⟩ := family_measurements p depth fundamental 1 4
  rw [leftFlux, rightFlux, leftTendency, rightTendency]
  norm_num

end
end Navier.FreeSurfaceResponseCurl.Transport.Controls
