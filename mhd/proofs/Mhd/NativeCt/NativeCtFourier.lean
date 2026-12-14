import Mhd.NativeCt.NativeCt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact signed native CT response at an oblique mode

On the `4 × 8 × 4` grid with spacings `(2, 3, 6)`, the mode
`θ = (π/2, −π/2, π/2)` advances by quarter turns. The centered difference
vector is `√2 (3, −2, 1) / 6`. Face velocities and fluxes have native
offset phases `(1, i, 1)`. The following equalities apply the native
operators to those staggered samples at every site, including the seams.
-/

namespace Mhd.NativeCtFourier

open Mhd.NativeCt
open Mhd.HallAdjoint.Periodic (cartesian)

abbrev Site := Fin 4 × Fin 8 × Fin 4

def wraps := cartesian 4 8 4

/-- The exponent of `i` at a lower-vertex anchor. -/
def phase (s : Site) : Fin 4 := ⟨(s.1.val + 3 * s.2.1.val + s.2.2.val) % 4,
  Nat.mod_lt _ (by decide)⟩

private theorem phase_x (s : Site) : phase (wraps.x s) = phase s + 1 := by
  rcases s with ⟨x, y, z⟩
  apply Fin.ext
  change ((finRotate 4 x).val + 3 * y.val + z.val) % 4 =
    ((x.val + 3 * y.val + z.val) % 4 + 1) % 4
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split <;> omega

private theorem phase_y (s : Site) : phase (wraps.y s) = phase s + 3 := by
  rcases s with ⟨x, y, z⟩
  apply Fin.ext
  change (x.val + 3 * (finRotate 8 y).val + z.val) % 4 =
    ((x.val + 3 * y.val + z.val) % 4 + 3) % 4
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split <;> omega

private theorem phase_z (s : Site) : phase (wraps.z s) = phase s + 1 := by
  rcases s with ⟨x, y, z⟩
  apply Fin.ext
  change (x.val + 3 * y.val + (finRotate 4 z).val) % 4 =
    ((x.val + 3 * y.val + z.val) % 4 + 1) % 4
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split <;> omega

private theorem phase_x_symm (s : Site) : phase (wraps.x.symm s) = phase s + 3 := by
  simpa only [Equiv.apply_symm_apply, add_assoc, show (1 + 3 : Fin 4) = 0 by decide, add_zero]
    using congrArg (fun r : Fin 4 ↦ r + 3) (phase_x (wraps.x.symm s)).symm

private theorem phase_y_symm (s : Site) : phase (wraps.y.symm s) = phase s + 1 := by
  simpa only [Equiv.apply_symm_apply, add_assoc, show (3 + 1 : Fin 4) = 0 by decide, add_zero]
    using congrArg (fun r : Fin 4 ↦ r + 1) (phase_y (wraps.y.symm s)).symm

private theorem phase_z_symm (s : Site) : phase (wraps.z.symm s) = phase s + 3 := by
  simpa only [Equiv.apply_symm_apply, add_assoc, show (1 + 3 : Fin 4) = 0 by decide, add_zero]
    using congrArg (fun r : Fin 4 ↦ r + 3) (phase_z (wraps.z.symm s)).symm

private def cosine (r : Fin 4) : ℤ := if r.val = 0 then 1 else if r.val = 2 then -1 else 0

/-- A real dephased face amplitude with an extra quarter turn for quadrature. -/
def faceMode (a : Triple) (turn : Fin 4) : NativeCt.Field Site := fun s ↦
  (a.1 * cosine (phase s + turn),
    a.2.1 * cosine (phase s + 1 + turn),
    a.2.2 * cosine (phase s + turn))

/-- Sampling Gaussian integer coefficients expressed relative to the anchor phase. -/
def anchorMode (re im : Triple) : NativeCt.Field Site := fun s ↦
  (re.1 * cosine (phase s) + im.1 * cosine (phase s + 1),
    re.2.1 * cosine (phase s) + im.2.1 * cosine (phase s + 1),
    re.2.2 * cosine (phase s) + im.2.2 * cosine (phase s + 1))

def normalDot (p : Triple) : ℤ := 3 * p.1 - 2 * p.2.1 + p.2.2

def dot (p q : Triple) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

private def normalCross (p : Triple) : Triple :=
  (-2 * p.2.2 - p.2.1, p.1 - 3 * p.2.2, 3 * p.2.1 + 2 * p.1)

private def axisProduct (a b : Triple) : Triple := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)

private theorem neg_triple (x y z : ℤ) : (-(x, y, z) : Triple) = (-x, -y, -z) := rfl

/-- Flux at areas `(18, 12, 6)` for a magnetic perturbation with physical amplitude `2 b`. -/
def flux (b : Triple) : NativeCt.Field Site := faceMode (axisProduct (36, 24, 12) b) 0

/-- `2 A` times the physical signed exchange `normalDot guide / 6`. -/
def inductionAmplitude (guide u : Triple) : Triple :=
  axisProduct (6, 4, 2) (u.1 * normalDot guide, u.2.1 * normalDot guide, u.2.2 * normalDot guide)

/-- The Gaussian current coefficients have real factors `(-1, 1, -1)` and
imaginary factors `(1, 1, 1)` from the three native edge offsets. -/
def edgeCurrentMode (b : Triple) : NativeCt.Field Site :=
  anchorMode (axisProduct (-216, 144, -72) (normalCross b))
    (axisProduct (216, 144, 72) (normalCross b))

/-- The longitudinal term in the unprojected Lorentz numerator has direction `(3, −2, 1)`. -/
def lorentzAmplitude (guide b : Triple) : Triple :=
  let ω := normalDot guide
  let longitudinal := dot guide b
  (864 * (ω * b.1 - 3 * longitudinal),
    864 * (ω * b.2.1 + 2 * longitudinal),
    864 * (ω * b.2.2 - longitudinal))

/-- The negative squared discrete wavenumber `−7/9` times `V²` and the flux areas `2 A`. -/
def resistiveAmplitude (b : Triple) : Triple := axisProduct (-36288, -24192, -12096) b

theorem current_mode (b : Triple) : current wraps (2, 3, 6) (flux b) = edgeCurrentMode b := by
  rcases b with ⟨px, py, pz⟩
  funext s
  simp only [current, curlT, hodge, axisScale, dT, d, scale, Field.x_ofComponents,
    Field.y_ofComponents, Field.z_ofComponents, Field.ofComponents, Field.x, Field.y, Field.z,
    Pi.sub_apply, phase_x_symm, phase_y_symm, phase_z_symm, flux, faceMode, edgeCurrentMode,
    anchorMode, axisProduct, normalCross, Prod.mk.injEq]
  generalize phase s = r
  fin_cases r <;> norm_num [cosine, Fin.add_def] <;> (repeat' constructor) <;> ring

theorem induction_mode (guide u : Triple) (hu : normalDot u = 0) :
    motionalRate wraps (2, 3, 6) guide (faceMode u 0) = faceMode (inductionAmplitude guide u) 1 := by
  rcases guide with ⟨gx, gy, gz⟩
  rcases u with ⟨px, py, pz⟩
  have hz : pz = 2 * py - 3 * px := by
    unfold normalDot at hu
    linarith only [hu]
  subst pz
  funext s
  simp only [motionalRate, curl, motion, motionComponent, d, sumBackward, scale,
    Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents, Field.ofComponents,
    Field.x, Field.y, Field.z, Pi.sub_apply, faceMode, inductionAmplitude, normalDot, axisProduct,
    phase_x, phase_y, phase_z, phase_x_symm, phase_y_symm, phase_z_symm, Prod.mk.injEq]
  generalize phase s = r
  fin_cases r <;> norm_num [cosine, Fin.add_def] <;> (repeat' constructor) <;> ring

theorem lorentz_mode (guide b : Triple) :
    lorentz wraps (2, 3, 6) guide (current wraps (2, 3, 6) (flux b)) =
      faceMode (lorentzAmplitude guide b) 1 := by
  rw [current_mode]
  rcases guide with ⟨gx, gy, gz⟩
  rcases b with ⟨px, py, pz⟩
  funext s
  simp only [lorentz, lorentzComponent, sumForward, scale, Field.ofComponents, Field.x, Field.y,
    Field.z, Pi.sub_apply, edgeCurrentMode, anchorMode, faceMode, axisProduct, lorentzAmplitude,
    normalDot, normalCross, dot, phase_x, phase_y, phase_z, Prod.mk.injEq]
  generalize phase s = r
  fin_cases r <;> norm_num [cosine, Fin.add_def] <;> (repeat' constructor) <;> ring

theorem resistive_mode (b : Triple) (hb : normalDot b = 0) :
    resistiveRate wraps (2, 3, 6) (current wraps (2, 3, 6) (flux b)) =
      faceMode (resistiveAmplitude b) 0 := by
  rw [current_mode]
  rcases b with ⟨px, py, pz⟩
  have hz : pz = 2 * py - 3 * px := by
    unfold normalDot at hb
    linarith only [hb]
  subst pz
  funext s
  simp only [resistiveRate, curl, hodge, d, scale, axisScale, Field.x_ofComponents,
    Field.y_ofComponents, Field.z_ofComponents, Field.ofComponents, Field.x, Field.y, Field.z,
    Pi.sub_apply, Pi.neg_apply, neg_triple, edgeCurrentMode, anchorMode, normalCross,
    faceMode, resistiveAmplitude, axisProduct, phase_x, phase_y, phase_z, Prod.mk.injEq]
  generalize phase s = r
  fin_cases r <;> norm_num [cosine, Fin.add_def] <;> (repeat' constructor) <;> ring

/-- Transverse compression of the Lorentz response keeps the same signed exchange. -/
theorem transverse_lorentz_amplitude (guide b probe : Triple) (hp : normalDot probe = 0) :
    dot probe (lorentzAmplitude guide b) = 864 * normalDot guide * dot probe b := by
  rcases guide with ⟨gx, gy, gz⟩
  rcases b with ⟨bx, byVal, bz⟩
  rcases probe with ⟨px, py, pz⟩
  have hz : pz = 2 * py - 3 * px := by
    unfold normalDot at hp
    linarith only [hp]
  subst pz
  simp only [dot, lorentzAmplitude, normalDot]
  ring

theorem fixture_directions :
    normalDot (2, 3, 0) = 0 ∧ normalDot (-3, 2, 13) = 0 ∧
    dot (2, 3, 0) (-3, 2, 13) = 0 ∧
    normalDot (5, -1, 1) = 18 ∧ normalDot (-5, 1, -1) = -18 := by decide

end Mhd.NativeCtFourier
