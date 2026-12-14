import Mhd.Hall.HallLayers

/-! One periodic line of transverse face densities represents the full stack. -/

namespace Mhd.HallLayer

open NativeHallGuide

abbrev Site (n ny nz : ℕ) := Fin n × Fin ny × Fin nz

noncomputable section

def field (ny nz : ℕ) {n : ℕ} (y z : Fin n → ℝ) : Density (Site n ny nz) :=
  fun p ↦ (0, y p.1, z p.1)

def material (ny nz : ℕ) {n : ℕ} (k : Fin n → ℝ) : Site n ny nz → ℝ :=
  fun p ↦ k p.1

/-- The factor 1/(2 dx) is applied after differencing. -/
def flux {n : ℕ} (k u : Fin n → ℝ) (i : Fin n) : ℝ :=
  k i * (u (finRotate n i) - u ((finRotate n).symm i))

def bend {n : ℕ} (k u : Fin n → ℝ) (i : Fin n) : ℝ :=
  flux k u (finRotate n i) - flux k u ((finRotate n).symm i)

def jump {n : ℕ} (k u : Fin n → ℝ) (i : Fin n) : ℝ :=
  flux k u (finRotate n i) - flux k u i

end

end Mhd.HallLayer
