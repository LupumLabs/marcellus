import Navier.Semantics.FreeSurfaceModeTraction

/-! Exact physical parameters and the integer-frequency coefficient adapter.
These identities do not assert a moving-domain or PDE coordinate conjugacy. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceModeFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure Parameters where
  physical : FreeSurfacePhysical.PositivePoint
  fundamental : ℝ
  fundamental_pos : 0 < fundamental

def Parameters.waveNumber (p : Parameters) (k : Frequency) : ℝ :=
  p.fundamental * FreeSurfaceModeFamily.waveNumber k

def Parameters.waveSquare (p : Parameters) (k : Frequency) : ℝ :=
  p.fundamental ^ 2 * FreeSurfaceModeFamily.waveSquare k

theorem Parameters.waveNumber_pos (p : Parameters) (k : Frequency) : 0 < p.waveNumber k :=
  mul_pos p.fundamental_pos (FreeSurfaceModeFamily.waveNumber_pos k)

theorem Parameters.waveNumber_sq (p : Parameters) (k : Frequency) :
    p.waveNumber k ^ 2 = p.waveSquare k := by
  simp [Parameters.waveNumber, Parameters.waveSquare, mul_pow, FreeSurfaceModeFamily.waveNumber_sq]

def Parameters.semanticPoint (p : Parameters) : Point :=
  ⟨{depth := p.fundamental * p.physical.1.depth,
    density := p.physical.1.density / p.fundamental,
    viscosity := p.fundamental * p.physical.1.viscosity,
    gravity := p.fundamental * p.physical.1.gravity,
    surfaceTension := p.fundamental ^ 2 * p.physical.1.surfaceTension},
    {depth := mul_pos p.fundamental_pos p.physical.2.depth,
     density := div_pos p.physical.2.density p.fundamental_pos,
     viscosity := mul_pos p.fundamental_pos p.physical.2.viscosity,
     gravity := mul_pos p.fundamental_pos p.physical.2.gravity,
     surfaceTension := mul_pos (sq_pos_of_pos p.fundamental_pos) p.physical.2.surfaceTension}⟩

def Parameters.restoring (p : Parameters) (k : Frequency) : ℝ :=
  p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension * p.waveSquare k

theorem Parameters.restoring_pos (p : Parameters) (k : Frequency) : 0 < p.restoring k := by
  have hr := p.physical.2.density
  have hg := p.physical.2.gravity
  have ht := p.physical.2.surfaceTension
  have hs := p.fundamental_pos
  have hk := FreeSurfaceModeFamily.waveSquare_pos k
  dsimp [Parameters.restoring, Parameters.waveSquare]
  positivity

theorem Parameters.coefficient_adapter (p : Parameters) (k : Frequency) :
    p.semanticPoint.1.density * p.semanticPoint.1.depth = p.physical.1.density * p.physical.1.depth ∧
    p.semanticPoint.1.density / (FreeSurfaceModeFamily.waveNumber k ^ 2 * p.semanticPoint.1.depth) =
      p.physical.1.density / (p.waveSquare k * p.physical.1.depth) ∧
    p.semanticPoint.1.viscosity / p.semanticPoint.1.depth = p.physical.1.viscosity / p.physical.1.depth ∧
    p.semanticPoint.1.viscosity / (FreeSurfaceModeFamily.waveNumber k ^ 2 * p.semanticPoint.1.depth ^ 3) =
      p.physical.1.viscosity / (p.waveSquare k * p.physical.1.depth ^ 3) ∧
    p.semanticPoint.1.viscosity * FreeSurfaceModeFamily.waveNumber k ^ 2 * p.semanticPoint.1.depth =
      p.physical.1.viscosity * p.waveSquare k * p.physical.1.depth ∧
    restoringWeight p.semanticPoint k = p.restoring k := by
  have hs := p.fundamental_pos.ne'
  have hh := p.physical.2.depth.ne'
  have hk := (FreeSurfaceModeFamily.waveSquare_pos k).ne'
  simp only [Parameters.semanticPoint, Parameters.waveSquare, restoringWeight,
    Parameters.restoring, FreeSurfaceModeFamily.waveNumber_sq]
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · field_simp
  constructor
  · ring
  · field_simp

theorem Parameters.transverse_adapter (p : Parameters) (k : Frequency) (B : ℝ) :
    FreeSurfaceModeFamily.waveNumber k * (p.fundamental * B) = p.waveNumber k * B := by
  simp only [Parameters.waveNumber]
  ring

def Parameters.period (p : Parameters) : ℝ := 2 * Real.pi / p.fundamental

theorem Parameters.turn_coordinate (p : Parameters) (turn : ℝ) :
    p.fundamental * (p.period * turn) = (2 * Real.pi) * turn := by
  dsimp [Parameters.period]
  field_simp [p.fundamental_pos.ne']

end
end Navier.FreeSurfaceResponse
