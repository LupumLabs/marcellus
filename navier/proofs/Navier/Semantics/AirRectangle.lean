import Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope

/-! Air response corner from an enclosure rectangle.

An external certificate encloses the complex air pressure coefficient `Z` of one record (mode,
direction `s`, frequency `w`) by a rectangle `[aL, aU] × [bL, bU]`. On the `s`-wave the frozen
three-term law with added mass `μ` and gyroscopic coefficient `Γ` acts as `Re Z - Im Z J` exactly
when `Hc = μ w ^ 2 - s Γ w - Re Z` and `G = Im Z` (`frozen_response`), whatever the split
`(μ, Γ)`; in this convention `Im Z ≥ 0` is energy input on the following wave `s = 1`
(`frozen_work`). A kernel encloses the stiffness `K = μ w ^ 2 - s Γ w` by rows on the inertia
`μ w ^ 2 = ρa w ^ 2 / q` with `q ^ 2 = Q` (`le_inertia`, `inertia_le`) and on the gyroscopic term
at the frequency ends (`stiffness_mem`), and bounds the distance of the rectangle of `(Hc, G)`
from a centre by its worst corner (`spread_of_rectangle`). The centre `(Hs, 0)` is the response
corner (`corner_of_rectangle`, `response_of_rectangle`), which discharges `response` of
`mass_wind_outward_cell_bound` and of `stored_wind_outward_cell_bound`
(`response_of_rectangles`, `mass_wind_rectangle_outward_cell_bound`); the centre of a reference
law is its spread (`reference_spread_of_rectangle`). That the rectangle encloses `Z` is a premise
throughout. -/

namespace Navier.Semantics.AirRectangle

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeKineticTrace
open Navier.Semantics.FreeSurfaceModePortStability
open Navier.Semantics.FreeSurfaceModalPortStability
open Navier.Semantics.FreeSurfaceModePortCandidate
open Navier.Semantics.FreeSurfaceModeAirMass
open Navier.Semantics.FreeSurfaceModeAirPairing
open Navier.Semantics.FreeSurfaceModalMassStability
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open WindEnvelope StoredWindEnvelope MassWindEnvelope

set_option autoImplicit false

noncomputable section

/-! The frozen law on the `s`-wave. -/

/-- Reactive coefficient of the frozen law that reproduces `Re Z` on the `s`-wave. -/
def frozenReactive (μ s Γ w ReZ : ℝ) : ℝ := μ * w ^ 2 - s * Γ * w - ReZ

/-- The `s`-wave at frequency `w` from the phase pair `η₀`: with `η₀ = (1, 0)` it is
`(cos (w t), sin (w t))` for `s = 1`, the wave travelling along the catalogue wave vector. -/
def travelling (s w : ℝ) (η₀ : PhaseVector) (t : ℝ) : PhaseVector :=
  Real.cos (s * w * t) • η₀ - Real.sin (s * w * t) • phaseTurn η₀

/-- The velocity of the `s`-wave is `-(s w) J η`. -/
theorem travelling_hasDerivAt (s w : ℝ) (η₀ : PhaseVector) (t : ℝ) :
    HasDerivAt (travelling s w η₀) (-(s * w) • phaseTurn (travelling s w η₀ t)) t := by
  have phase : HasDerivAt (fun t : ℝ => s * w * t) (s * w) t := by
    simpa using (hasDerivAt_id' t).const_mul (s * w)
  have cosine := ((Real.hasDerivAt_cos (s * w * t)).comp t phase).smul_const η₀
  have sine := ((Real.hasDerivAt_sin (s * w * t)).comp t phase).smul_const (phaseTurn η₀)
  have value : -(s * w) • phaseTurn (travelling s w η₀ t) =
      (-Real.sin (s * w * t) * (s * w)) • η₀ - (Real.cos (s * w * t) * (s * w)) • phaseTurn η₀ := by
    rw [travelling, map_sub, map_smul, map_smul, phaseTurn_turn, smul_sub, smul_smul, smul_smul,
      smul_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring
  rw [value]
  exact cosine.sub sine

/-- The frozen law on the `s`-wave: velocity `v = -(s w) J η` and acceleration `a = -w ^ 2 η`
turn `-μ a - Γ J v - (Hc η + G J η)` into `Re Z η - Im Z J η` under `law` and `slope`. -/
theorem frozen_response {μ s Γ w Hc G ReZ ImZ : ℝ} (η : PhaseVector)
    (law : Hc = frozenReactive μ s Γ w ReZ) (slope : G = ImZ) :
    -(μ • (-(w ^ 2) • η)) - Γ • phaseTurn (-(s * w) • phaseTurn η) - (Hc • η + G • phaseTurn η) =
      ReZ • η - ImZ • phaseTurn η := by
  rw [law, slope, frozenReactive, map_smul, phaseTurn_turn]
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- The convention of `Z`: its work on the velocity of the `s`-wave is `s w Im Z ‖η‖ ^ 2`, so
`Im Z ≥ 0` is energy input on the following wave `s = 1`. -/
theorem frozen_work (s w ReZ ImZ : ℝ) (η : PhaseVector) :
    inner ℝ (ReZ • η - ImZ • phaseTurn η) (-(s * w) • phaseTurn η) = s * w * ImZ * ‖η‖ ^ 2 := by
  have turn := phaseTurn_orthogonal η
  have self : inner ℝ (phaseTurn η) (phaseTurn η) = ‖η‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, phaseTurn_norm]
  simp only [inner_sub_left, inner_smul_left, inner_smul_right, turn, self, conj_trivial]
  ring

/-! Rows on exact words. -/

/-- Upper inertia row: `0 ≤ iU` and `ρa ^ 2 wU ^ 4 ≤ iU ^ 2 Q` bound `ρa / q w ^ 2` on
`0 ≤ w ≤ wU`. -/
theorem inertia_le {ρa q Q w wU iU : ℝ} (wave : 0 < q) (square : q ^ 2 = Q) (density : 0 ≤ ρa)
    (frequency : 0 ≤ w) (upper : w ≤ wU) (sign : 0 ≤ iU) (row : ρa ^ 2 * wU ^ 4 ≤ iU ^ 2 * Q) :
    ρa / q * w ^ 2 ≤ iU := by
  have top : 0 ≤ ρa * wU ^ 2 := by positivity
  have reach : ρa * wU ^ 2 ≤ iU * q := by
    have squared : (ρa * wU ^ 2) ^ 2 ≤ (iU * q) ^ 2 := by
      rw [mul_pow iU q, square]
      linarith [show (ρa * wU ^ 2) ^ 2 = ρa ^ 2 * wU ^ 4 by ring]
    exact (pow_le_pow_iff_left₀ top (by positivity) two_ne_zero).mp squared
  have grow : ρa * w ^ 2 ≤ ρa * wU ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ frequency upper 2) density
  rw [div_mul_eq_mul_div, div_le_iff₀ wave]
  linarith

/-- Lower inertia row: `iL ≤ 0` or `iL ^ 2 Q ≤ ρa ^ 2 wL ^ 4` bound `ρa / q w ^ 2` from below on
`0 ≤ wL ≤ w`. -/
theorem le_inertia {ρa q Q w wL iL : ℝ} (wave : 0 < q) (square : q ^ 2 = Q) (density : 0 ≤ ρa)
    (frequency : 0 ≤ wL) (lower : wL ≤ w) (row : iL ≤ 0 ∨ iL ^ 2 * Q ≤ ρa ^ 2 * wL ^ 4) :
    iL ≤ ρa / q * w ^ 2 := by
  have grow : ρa * wL ^ 2 ≤ ρa * w ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ frequency lower 2) density
  have floor : iL * q ≤ ρa * wL ^ 2 := by
    rcases row with negative | squared
    · nlinarith [sq_nonneg wL]
    · rcases le_or_gt iL 0 with negative | positive
      · nlinarith [sq_nonneg wL]
      · have both : (iL * q) ^ 2 ≤ (ρa * wL ^ 2) ^ 2 := by
          rw [mul_pow iL q, square]
          linarith [show (ρa * wL ^ 2) ^ 2 = ρa ^ 2 * wL ^ 4 by ring]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp both
  rw [div_mul_eq_mul_div, le_div_iff₀ wave]
  linarith

/-- The gyroscopic term at the frequency ends encloses it on the frequency interval. -/
theorem gyro_mem {g w wL wU : ℝ} (lower : wL ≤ w) (upper : w ≤ wU) :
    min (g * wL) (g * wU) ≤ g * w ∧ g * w ≤ max (g * wL) (g * wU) := by
  rcases le_total 0 g with positive | negative
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lower positive),
      (mul_le_mul_of_nonneg_left upper positive).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left upper negative),
      (mul_le_mul_of_nonpos_left lower negative).trans (le_max_left _ _)⟩

/-- The stiffness rows: the inertia rows and the gyroscopic ends enclose
`K = ρa / q w ^ 2 - s Γ w` by `[iL - max, iU - min]`. -/
theorem stiffness_mem {ρa q Q s Γ w wL wU iL iU : ℝ} (wave : 0 < q) (square : q ^ 2 = Q)
    (density : 0 ≤ ρa) (frequency : 0 ≤ wL ∧ wL ≤ w ∧ w ≤ wU)
    (upper : 0 ≤ iU ∧ ρa ^ 2 * wU ^ 4 ≤ iU ^ 2 * Q)
    (lower : iL ≤ 0 ∨ iL ^ 2 * Q ≤ ρa ^ 2 * wL ^ 4) :
    iL - max (s * Γ * wL) (s * Γ * wU) ≤ ρa / q * w ^ 2 - s * Γ * w ∧
      ρa / q * w ^ 2 - s * Γ * w ≤ iU - min (s * Γ * wL) (s * Γ * wU) := by
  obtain ⟨start, lowerW, upperW⟩ := frequency
  have high := inertia_le wave square density (start.trans lowerW) upperW upper.1 upper.2
  have low := le_inertia wave square density start lowerW lower
  have turn := gyro_mem (g := s * Γ) lowerW upperW
  constructor <;> linarith [turn.1, turn.2]

/-- A value in `[p, r]` has square at most `max (p ^ 2) (r ^ 2)`. -/
theorem sq_le_max_sq {p x r : ℝ} (lower : p ≤ x) (upper : x ≤ r) :
    x ^ 2 ≤ max (p ^ 2) (r ^ 2) := by
  rcases le_total 0 x with positive | negative
  · exact (pow_le_pow_left₀ positive upper 2).trans (le_max_right _ _)
  · have flipped : (-x) ^ 2 ≤ (-p) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [neg_sq, neg_sq] at flipped
    exact flipped.trans (le_max_left _ _)

/-- Distance of the rectangle of `(Hc, G)` from the centre `(H₀, G₀)`: its worst corner bounds
it. `Hc = K - Re Z` ranges over `[kL - aU, kU - aL]`, `G = Im Z` over `[bL, bU]`. -/
theorem spread_of_rectangle {aL aU bL bU kL kU K ReZ ImZ Hc G H₀ G₀ r : ℝ}
    (re : aL ≤ ReZ ∧ ReZ ≤ aU) (im : bL ≤ ImZ ∧ ImZ ≤ bU) (stiffness : kL ≤ K ∧ K ≤ kU)
    (law : Hc = K - ReZ) (slope : G = ImZ)
    (row : max ((kL - aU - H₀) ^ 2) ((kU - aL - H₀) ^ 2) +
      max ((bL - G₀) ^ 2) ((bU - G₀) ^ 2) ≤ r ^ 2) :
    (Hc - H₀) ^ 2 + (G - G₀) ^ 2 ≤ r ^ 2 := by
  have reactive := sq_le_max_sq (x := Hc - H₀) (p := kL - aU - H₀) (r := kU - aL - H₀)
    (by rw [law]; linarith [re.2, stiffness.1]) (by rw [law]; linarith [re.1, stiffness.2])
  have quadrature := sq_le_max_sq (x := G - G₀) (p := bL - G₀) (r := bU - G₀)
    (by rw [slope]; linarith [im.1]) (by rw [slope]; linarith [im.2])
  linarith

/-- The response corner: the centre `(Hs, 0)` of `spread_of_rectangle`. -/
theorem corner_of_rectangle {aL aU bL bU kL kU K ReZ ImZ Hs Hc G Zr : ℝ}
    (re : aL ≤ ReZ ∧ ReZ ≤ aU) (im : bL ≤ ImZ ∧ ImZ ≤ bU) (stiffness : kL ≤ K ∧ K ≤ kU)
    (law : Hc = K - ReZ) (slope : G = ImZ)
    (row : max ((kL - aU - Hs) ^ 2) ((kU - aL - Hs) ^ 2) + max (bL ^ 2) (bU ^ 2) ≤ Zr ^ 2) :
    (Hc - Hs) ^ 2 + G ^ 2 ≤ Zr ^ 2 := by
  have h := spread_of_rectangle (G₀ := 0) re im stiffness law slope (by simpa using row)
  simpa using h

/-- Rows AR1 (inertia) and AR2 (corner) on exact words, with the rectangle premise, bound the
remainder response of the frozen law with added mass `μ = ρa / q`. -/
theorem response_of_rectangle {ρa q Q μ s Γ w wL wU iL iU aL aU bL bU ReZ ImZ Hs Zr : ℝ}
    (wave : 0 < q) (square : q ^ 2 = Q) (density : 0 ≤ ρa) (mass : μ = ρa / q)
    (frequency : 0 ≤ wL ∧ wL ≤ w ∧ w ≤ wU)
    (re : aL ≤ ReZ ∧ ReZ ≤ aU) (im : bL ≤ ImZ ∧ ImZ ≤ bU)
    (upper : 0 ≤ iU ∧ ρa ^ 2 * wU ^ 4 ≤ iU ^ 2 * Q)
    (lower : iL ≤ 0 ∨ iL ^ 2 * Q ≤ ρa ^ 2 * wL ^ 4)
    (corner : max ((iL - max (s * Γ * wL) (s * Γ * wU) - aU - Hs) ^ 2)
        ((iU - min (s * Γ * wL) (s * Γ * wU) - aL - Hs) ^ 2) + max (bL ^ 2) (bU ^ 2) ≤ Zr ^ 2) :
    (frozenReactive μ s Γ w ReZ - Hs) ^ 2 + ImZ ^ 2 ≤ Zr ^ 2 := by
  subst mass
  exact corner_of_rectangle re im (stiffness_mem wave square density frequency upper lower)
    rfl rfl corner

/-- Rows AR1 (inertia) and AR3 (spread) give the spread of a reference law `(Hr, Gr)`: the
`spread_moment` bound of the allowance with the admitted `Γ` exactly the reference's. -/
theorem reference_spread_of_rectangle
    {ρa q Q μ s Γ w wL wU iL iU aL aU bL bU ReZ ImZ Hr Gr S : ℝ}
    (wave : 0 < q) (square : q ^ 2 = Q) (density : 0 ≤ ρa) (mass : μ = ρa / q)
    (frequency : 0 ≤ wL ∧ wL ≤ w ∧ w ≤ wU)
    (re : aL ≤ ReZ ∧ ReZ ≤ aU) (im : bL ≤ ImZ ∧ ImZ ≤ bU)
    (upper : 0 ≤ iU ∧ ρa ^ 2 * wU ^ 4 ≤ iU ^ 2 * Q)
    (lower : iL ≤ 0 ∨ iL ^ 2 * Q ≤ ρa ^ 2 * wL ^ 4)
    (spread : max ((iL - max (s * Γ * wL) (s * Γ * wU) - aU - Hr) ^ 2)
        ((iU - min (s * Γ * wL) (s * Γ * wU) - aL - Hr) ^ 2) +
          max ((bL - Gr) ^ 2) ((bU - Gr) ^ 2) ≤ S ^ 2) :
    (frozenReactive μ s Γ w ReZ - Hr) ^ 2 + (ImZ - Gr) ^ 2 ≤ S ^ 2 := by
  subst mass
  exact spread_of_rectangle re im (stiffness_mem wave square density frequency upper lower)
    rfl rfl spread

/-- The `response` hypothesis of `mass_wind_outward_cell_bound` and of
`stored_wind_outward_cell_bound`, per mode, from the rows and the rectangle premises. -/
theorem response_of_rectangles (ρa : ℝ) (q Q μ s Γ w wL wU iL iU aL aU bL bU ReZ ImZ Hs Hc G Zr :
      Fin 3 → ℝ)
    (wave : ∀ m, 0 < q m) (square : ∀ m, q m ^ 2 = Q m) (density : 0 ≤ ρa)
    (mass : ∀ m, μ m = ρa / q m) (frequency : ∀ m, 0 ≤ wL m ∧ wL m ≤ w m ∧ w m ≤ wU m)
    (re : ∀ m, aL m ≤ ReZ m ∧ ReZ m ≤ aU m) (im : ∀ m, bL m ≤ ImZ m ∧ ImZ m ≤ bU m)
    (law : ∀ m, Hc m = frozenReactive (μ m) (s m) (Γ m) (w m) (ReZ m)) (slope : ∀ m, G m = ImZ m)
    (upper : ∀ m, 0 ≤ iU m ∧ ρa ^ 2 * wU m ^ 4 ≤ iU m ^ 2 * Q m)
    (lower : ∀ m, iL m ≤ 0 ∨ iL m ^ 2 * Q m ≤ ρa ^ 2 * wL m ^ 4)
    (corner : ∀ m, max ((iL m - max (s m * Γ m * wL m) (s m * Γ m * wU m) - aU m - Hs m) ^ 2)
        ((iU m - min (s m * Γ m * wL m) (s m * Γ m * wU m) - aL m - Hs m) ^ 2) +
          max (bL m ^ 2) (bU m ^ 2) ≤ Zr m ^ 2) :
    ∀ m, (Hc m - Hs m) ^ 2 + G m ^ 2 ≤ Zr m ^ 2 := by
  intro m
  rw [law m, slope m]
  exact response_of_rectangle (wave m) (square m) density (mass m) (frequency m) (re m) (im m)
    (upper m) (lower m) (corner m)

/-- `mass_wind_outward_cell_bound` with the response corner derived from enclosure rectangles:
the law's `Hc` and `G` are those of the frozen law on the record of each mode, with the same
added mass `μ = ρa / q` and gyroscopic coefficient `Γ` as in the air load. -/
theorem mass_wind_rectangle_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ μ Hs Hc G β Γ : Fin 3 → ℝ) (positive : ∀ m, 0 < C₀ m)
    (trace : ∀ m, ∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖ ^ 2 ≤ C₀ m * ‖v‖ ^ 2)
    (floor : ∀ m, 0 < modeWeight c m + Hs m)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m, MemLp (n m) 2 (timeMeasure start (start + (c.duration : ℝ))))
    (defect : ∀ m, ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), L m t +
        airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (form c hc m start t) +
          addedMassLoad (point c hc) (frequency m) (μ m) (acceleration c hc m start) t =
      load c hc m start t + normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start + (c.duration : ℝ))))
    (weak : ∀ m, HasMassTimeDerivative _ _ (μ m) start (start + (c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t + airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (u m t))
          (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start + (c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start + (c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (ρa : ℝ) (q Q s w wL wU iL iU aL aU bL bU ReZ ImZ : Fin 3 → ℝ)
    (wave : ∀ m, 0 < q m) (square : ∀ m, q m ^ 2 = Q m) (density : 0 ≤ ρa)
    (mass : ∀ m, μ m = ρa / q m) (frequencyW : ∀ m, 0 ≤ wL m ∧ wL m ≤ w m ∧ w m ≤ wU m)
    (re : ∀ m, aL m ≤ ReZ m ∧ ReZ m ≤ aU m) (im : ∀ m, bL m ≤ ImZ m ∧ ImZ m ≤ bU m)
    (law : ∀ m, Hc m = frozenReactive (μ m) (s m) (Γ m) (w m) (ReZ m)) (slope : ∀ m, G m = ImZ m)
    (upper : ∀ m, 0 ≤ iU m ∧ ρa ^ 2 * wU m ^ 4 ≤ iU m ^ 2 * Q m)
    (lower : ∀ m, iL m ≤ 0 ∨ iL m ^ 2 * Q m ≤ ρa ^ 2 * wL m ^ 4)
    (κ : ℝ) (Zr : Fin 3 → ℝ)
    (corner : ∀ m, max ((iL m - max (s m * Γ m * wL m) (s m * Γ m * wU m) - aU m - Hs m) ^ 2)
        ((iU m - min (s m * Γ m * wL m) (s m * Γ m * wU m) - aL m - Hs m) ^ 2) +
          max (bL m ^ 2) (bU m ^ 2) ≤ Zr m ^ 2)
    (shifted : ∀ m, 0 ≤ 2 * κ * (1 + μ m * C₀ m) + β m * C₀ m)
    (check : ∀ m, Zr m ^ 2 * C₀ m ≤ 4 * κ * (κ * (1 + μ m * C₀ m) + β m * C₀ m) *
      (modeWeight c m + Hs m))
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m, Real.sqrt (C₀ m) * ∫ x in start..start + (c.duration : ℝ), ‖n m x‖ ≤
      allowance m)
    (X A B Ba g Z : ℝ) (hX : massErrorRoot c hc start μ Hs U start ≤ X)
    (hA : Real.sqrt (X ^ 2 + (c.I : ℝ) / 4) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * storedK c Hs / 2) ≤ B)
    (hBa : Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ Ba)
    (range : κ * (c.duration : ℝ) ≤ 1)
    (growth : 1 + κ * (c.duration : ℝ) + (κ * (c.duration : ℝ)) ^ 2 ≤ g)
    (step : g * (A + B + Ba) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start + (c.duration : ℝ))) :
    massErrorRoot c hc start μ Hs U t ≤ Z :=
  mass_wind_outward_cell_bound c hc start C₀ μ Hs Hc G β Γ positive trace
    (fun m => by rw [mass m]; exact div_nonneg density (wave m).le) floor L n hn defect u U hu
    weak hU aeU κ Zr
    (response_of_rectangles ρa q Q μ s Γ w wL wU iL iU aL aU bL bU ReZ ImZ Hs Hc G Zr wave square
      density mass frequencyW re im law slope upper lower corner)
    shifted check allowance allowed X A B Ba g Z hX hA hB hBa range growth step t ht

end

end Navier.Semantics.AirRectangle

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.AirRectangle.travelling_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.travelling_hasDerivAt

/-- info: 'Navier.Semantics.AirRectangle.frozen_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.frozen_response

/-- info: 'Navier.Semantics.AirRectangle.frozen_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.frozen_work

/-- info: 'Navier.Semantics.AirRectangle.inertia_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.inertia_le

/-- info: 'Navier.Semantics.AirRectangle.le_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.le_inertia

/-- info: 'Navier.Semantics.AirRectangle.gyro_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.gyro_mem

/-- info: 'Navier.Semantics.AirRectangle.stiffness_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.stiffness_mem

/-- info: 'Navier.Semantics.AirRectangle.sq_le_max_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.sq_le_max_sq

/-- info: 'Navier.Semantics.AirRectangle.spread_of_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.spread_of_rectangle

/-- info: 'Navier.Semantics.AirRectangle.corner_of_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.corner_of_rectangle

/-- info: 'Navier.Semantics.AirRectangle.response_of_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.response_of_rectangle

/-- info: 'Navier.Semantics.AirRectangle.reference_spread_of_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.reference_spread_of_rectangle

/-- info: 'Navier.Semantics.AirRectangle.response_of_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.response_of_rectangles

/-- info: 'Navier.Semantics.AirRectangle.mass_wind_rectangle_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.AirRectangle.mass_wind_rectangle_outward_cell_bound
