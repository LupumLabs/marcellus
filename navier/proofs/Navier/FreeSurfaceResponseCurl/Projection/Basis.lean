import Navier.FreeSurfaceResponseCurl.Stretching.Source
import Navier.FreeSurfaceResponseCurl.Transport.BalanceCalculus

/-! Shapes, coefficient layout and reconstruction for the active velocity space. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Sector)
open Stretching (shapeQ shapeQ_map)
open Transport

set_option autoImplicit false
set_option warningAsError true

abbrev RatModes := Fin 3 → Fin 2 → Polynomial ℚ
abbrev Rate := Sector → Fin 3 → Fin 2 → Fin 8 → ℚ
abbrev RealRate := Sector → Fin 3 → Fin 2 → Fin 8 → ℝ
abbrev Order := Sector → ℕ

noncomputable section

/-- The active native coefficient prefixes, extended by zero in each sector. -/
def activeProfile (order : Order) (rate : Rate) (sector : Sector) : RatModes :=
  fun mode phase => ∑ i, C (if i.val < order sector then rate sector mode phase i else 0) *
    shapeQ sector i

def realProfiles (f : RatModes) : DepthPolynomials :=
  fun m ph => (f m ph).map (algebraMap ℚ ℝ)

def realActiveProfile (order : Order) (rate : RealRate) (sector : Sector) : DepthPolynomials :=
  fun mode phase => ∑ i, C (if i.val < order sector then rate sector mode phase i else 0) *
    FreeSurfaceResponseDetail.shape sector i

def activeVelocity (p : Parameters) (order : Order) (rate : RealRate) : SlabVelocity :=
  physicalVelocity p (realActiveProfile order rate .poloidal)
    (realActiveProfile order rate .transverse)

/-- One original shape in the indicated mode, real phase and sector. -/
def basisProfile (sector testSector : Sector) (mode : Fin 3) (phase : Fin 2)
    (i : Fin 8) : RatModes := fun m ph =>
  if testSector = sector ∧ m = mode ∧ ph = phase then shapeQ sector i else 0

def basisVelocity (p : Parameters) (sector : Sector) (mode : Fin 3) (phase : Fin 2)
    (i : Fin 8) : SlabVelocity :=
  physicalVelocity p (realProfiles (basisProfile sector .poloidal mode phase i))
    (realProfiles (basisProfile sector .transverse mode phase i))

theorem realProfiles_activeProfile (order : Order) (rate : Rate) (sector : Sector) :
    realProfiles (activeProfile order rate sector) =
      realActiveProfile order (fun s m ph i => (rate s m ph i : ℝ)) sector := by
  funext m ph
  simp only [realProfiles, activeProfile, realActiveProfile, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C]
  simp_rw [show ∀ i, (shapeQ sector i).map (algebraMap ℚ ℝ) =
    FreeSurfaceResponseDetail.shape sector i from shapeQ_map sector]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

end
end Navier.FreeSurfaceResponseCurl.Projection
