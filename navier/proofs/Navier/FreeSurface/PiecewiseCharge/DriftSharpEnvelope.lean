import Navier.FreeSurface.PiecewiseCharge.DriftEnvelope
import Navier.Semantics.DriftSharpPort

/-! A drift cell at the scaled model point on the sharp route.

The rows of `SharpRows` are read at the model point `point c hc` and the integer mode
`frequency m`. With the model layer scale `k0 δ` and the shear unchanged they are the physical
rows at `(k0 α, k0 q)`: `sharp_layer_rows_scaled` gives `inside`, `amplitude`, `penalty`,
`remote` and `curvature`, and the pencil, norm, element, tail and rate words carry no unit of
length. The slice premise is unit free as well: `δ / h` and `g` do not move.

The along-wind mode `(1, 0)` and the oblique mode `(1, 2)` carry sharp cells, the crosswind mode
`(0, 2)` the port at share and rate zero (`sharp_cells`). Then the certificate checks and the rows
on real words, with the named premises of `drift_outward_cell_bound`, bound the joint poloidal
error root over the cell (`sharp_outward_cell_bound`), and through `drift_entry` and
`drift_readout` the joint height error root from the joint error root at the start of the cell
(`sharp_height_cell_bound`). Words are indexed by mode; those of mode `1` are not read. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharpPort
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The rows in model units -/

/-- At the model point, with the model layer scale `k0 δ`, the layer rows and the curvature row
of `SharpRows` are the physical rows at `(k0 α, k0 q)`. -/
theorem sharp_layer_rows_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (L a b d r T θ δ S kCurve : ℝ) :
    (k0 * δ * L ≤ (scaledPoint p k0 hk0).1.depth ↔ δ * L ≤ p.1.depth) ∧
    (|windWave k * S| * (k0 * δ) ≤ a ↔ |k0 * windWave k * S| * δ ≤ a) ∧
    ((scaledPoint p k0 hk0).1.density * b * (k0 * δ) ^ 2 ≤
        d * (scaledPoint p k0 hk0).1.viscosity ↔
      p.1.density * b * δ ^ 2 ≤ d * p.1.viscosity) ∧
    (windWave k ^ 2 * S ^ 2 * (k0 * δ) ^ 2 * T ≤ r ^ 2 ↔
      (k0 * windWave k) ^ 2 * S ^ 2 * δ ^ 2 * T ≤ r ^ 2) ∧
    (d * (θ + 1) * (scaledPoint p k0 hk0).1.viscosity * waveSquare k ^ 2 *
        (scaledPoint p k0 hk0).1.depth ^ 2 ≤ 2 * θ * (scaledPoint p k0 hk0).1.density * kCurve ↔
      d * (θ + 1) * p.1.viscosity * (k0 ^ 2 * waveSquare k) ^ 2 * p.1.depth ^ 2 ≤
        2 * θ * p.1.density * kCurve) := by
  have ne := hk0.ne'
  simp only [scaledPoint]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_le_mul_iff_right₀ hk0]
  · rw [show |k0 * windWave k * S| * δ = |windWave k * S| * (k0 * δ) by
      rw [mul_assoc, abs_mul, abs_of_pos hk0]
      ring]
  · rw [show p.1.density / k0 * b * (k0 * δ) ^ 2 = k0 * (p.1.density * b * δ ^ 2) by
        field_simp,
      show d * (k0 * p.1.viscosity) = k0 * (d * p.1.viscosity) by ring,
      mul_le_mul_iff_right₀ hk0]
  · rw [show windWave k ^ 2 * S ^ 2 * (k0 * δ) ^ 2 * T =
      (k0 * windWave k) ^ 2 * S ^ 2 * δ ^ 2 * T by ring]
  · rw [← mul_le_mul_iff_right₀ hk0,
      show k0 * (d * (θ + 1) * (k0 * p.1.viscosity) * waveSquare k ^ 2 * (k0 * p.1.depth) ^ 2) =
        d * (θ + 1) * p.1.viscosity * (k0 ^ 2 * waveSquare k) ^ 2 * p.1.depth ^ 2 by ring,
      show k0 * (2 * θ * (p.1.density / k0) * kCurve) = 2 * θ * p.1.density * kCurve by
        field_simp]

/-! ### The benchmark cells on the sharp route -/

/-- The benchmark cells on the sharp route: the modes `(1, 0)` and `(1, 2)` by
`sharp_cellPort_of_checks` at their own words, the crosswind mode `(0, 2)` at share and rate
zero, all under the growth word `g`. -/
theorem sharp_cells (c : CellData) (hc : c.Valid) (start : ℝ) {g : ℝ} {N : Fin 3 → ℕ}
    {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : Fin 3 → ℝ} {γ : Fin 3 → ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (cert : Fin 3 → Certificate)
    (rows : ∀ m, m ≠ 1 → SharpRows (point c hc) (frequency m) (N m) (L m) (C m) (T m) (a m)
      (b m) (lam m) (kRelax m) (astar m) (c2 m) (r m) (d m) (θ m) (δ₁ m) (S₁ m) (kCurve m) (e2 m)
      (K m) (c.duration : ℝ) (Tw m) (J m) (Cw m) (s m) (kJet m) (kLift m) (kSurface m)
      (kSmall m) (κ m) g)
    (profile : ∀ m, m ≠ 1 → SharpProfile (γ m) (L m) (C m) (T m))
    (box : ∀ m, m ≠ 1 → (cert m).Encloses ((lam m : ℂ) • massMatrix (N m) (L m) -
      ((a m : ℂ) • shearMatrix (γ m) (N m) (L m) - (b m : ℂ) • stiffnessMatrix (N m) (L m))))
    (check : ∀ m, m ≠ 1 → (cert m).Checks (N m + 1))
    (slices : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      SharpSlice (point c hc) (shear (cf m t)) (γ m) (δ₁ m) (S₁ m))
    (jetWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      ‖jetKernel (point c hc) (frequency m) (jet (cf m t))‖ ≤ J m)
    (liftWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      liftNorm (point c hc) (frequency m) (lift (cf m t)) ≤ Cw m)
    (surfaceWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      |surface (cf m t)| ≤ s m) :
    ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start + (c.duration : ℝ))
      (![d 0 * (1 + θ 0) + e2 0, 0, d 2 * (1 + θ 2) + e2 2] m) (![κ 0, 0, κ 2] m) g := by
  have mode (m : Fin 3) (along : m ≠ 1) :=
    sharp_cellPort_of_checks (point c hc) (frequency m) (t0 := start)
      (t1 := start + (c.duration : ℝ)) (by ring) (rows m along) (profile m along) (cert m)
      (box m along) (check m along) (slices m along) (jetWord m along) (liftWord m along)
      (surfaceWord m along)
  exact benchmark_cells c hc start (fun m => d m * (1 + θ m) + e2 m) κ cf (mode 0 (by decide))
    (mode 2 (by decide))

/-- **A drift cell from matrix certificates and rows.** The certificate checks and the rows on
real words of the two along-wind modes, the profile, slice and kernel premises of
`sharp_cells`, and the premises of `drift_outward_cell_bound` bound the joint poloidal error
root over the cell by `Z`. -/
theorem sharp_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ) {g Cc : ℝ}
    {N : Fin 3 → ℕ}
    {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : Fin 3 → ℝ} {γ : Fin 3 → ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (cert : Fin 3 → Certificate)
    (rows : ∀ m, m ≠ 1 → SharpRows (point c hc) (frequency m) (N m) (L m) (C m) (T m) (a m)
      (b m) (lam m) (kRelax m) (astar m) (c2 m) (r m) (d m) (θ m) (δ₁ m) (S₁ m) (kCurve m) (e2 m)
      (K m) (c.duration : ℝ) (Tw m) (J m) (Cw m) (s m) (kJet m) (kLift m) (kSurface m)
      (kSmall m) (κ m) g)
    (profile : ∀ m, m ≠ 1 → SharpProfile (γ m) (L m) (C m) (T m))
    (box : ∀ m, m ≠ 1 → (cert m).Encloses ((lam m : ℂ) • massMatrix (N m) (L m) -
      ((a m : ℂ) • shearMatrix (γ m) (N m) (L m) - (b m : ℂ) • stiffnessMatrix (N m) (L m))))
    (check : ∀ m, m ≠ 1 → (cert m).Checks (N m + 1))
    (slices : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      SharpSlice (point c hc) (shear (cf m t)) (γ m) (δ₁ m) (S₁ m))
    (jetWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      ‖jetKernel (point c hc) (frequency m) (jet (cf m t))‖ ≤ J m)
    (liftWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      liftNorm (point c hc) (frequency m) (lift (cf m t)) ≤ Cw m)
    (surfaceWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      |surface (cf m t)| ≤ s m)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (allowance : Fin 3 → ℝ) (allowed : ∀ m, driftAllowance c hc m start (cf m) ≤ allowance m)
    (X A B Ba Z : ℝ) (hX : poloidalErrorRoot c hc start U start ≤ X)
    (hA : Real.sqrt (X ^ 2 + (c.I : ℝ) / 2) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) ≤ B)
    (hBa : Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ Ba)
    (step : g * (A + B + Ba) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    poloidalErrorRoot c hc start U t ≤ Z :=
  drift_outward_cell_bound c hc start _ _ cf
    (sharp_cells c hc start cf cert rows profile box check slices jetWord liftWord surfaceWord)
    measurable bounded τ hτ transverse u U hu weak hU aeU allowance allowed X A B Ba Z hX hA hB
    hBa step t ht

/-- **The height error of a drift cell from matrix certificates and rows.** As
`sharp_outward_cell_bound`, entered from the joint error root at the start of the cell and read
out as the joint height error root: `heightErrorRoot t ≤ Z` on the cell. -/
theorem sharp_height_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ) {g Cc : ℝ}
    {N : Fin 3 → ℕ}
    {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : Fin 3 → ℝ} {γ : Fin 3 → ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (cert : Fin 3 → Certificate)
    (rows : ∀ m, m ≠ 1 → SharpRows (point c hc) (frequency m) (N m) (L m) (C m) (T m) (a m)
      (b m) (lam m) (kRelax m) (astar m) (c2 m) (r m) (d m) (θ m) (δ₁ m) (S₁ m) (kCurve m) (e2 m)
      (K m) (c.duration : ℝ) (Tw m) (J m) (Cw m) (s m) (kJet m) (kLift m) (kSurface m)
      (kSmall m) (κ m) g)
    (profile : ∀ m, m ≠ 1 → SharpProfile (γ m) (L m) (C m) (T m))
    (box : ∀ m, m ≠ 1 → (cert m).Encloses ((lam m : ℂ) • massMatrix (N m) (L m) -
      ((a m : ℂ) • shearMatrix (γ m) (N m) (L m) - (b m : ℂ) • stiffnessMatrix (N m) (L m))))
    (check : ∀ m, m ≠ 1 → (cert m).Checks (N m + 1))
    (slices : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      SharpSlice (point c hc) (shear (cf m t)) (γ m) (δ₁ m) (S₁ m))
    (jetWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      ‖jetKernel (point c hc) (frequency m) (jet (cf m t))‖ ≤ J m)
    (liftWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      liftNorm (point c hc) (frequency m) (lift (cf m t)) ≤ Cw m)
    (surfaceWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      |surface (cf m t)| ≤ s m)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start+(c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (allowance : Fin 3 → ℝ) (allowed : ∀ m, driftAllowance c hc m start (cf m) ≤ allowance m)
    (X A B Ba Z : ℝ) (hX : jointErrorRoot c hc start U start ≤ X)
    (hA : Real.sqrt (X ^ 2 + (c.I : ℝ) / 2) ≤ A)
    (hB : Real.sqrt ((c.duration : ℝ) * (c.K : ℝ) / 2) ≤ B)
    (hBa : Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ Ba)
    (step : g * (A + B + Ba) ≤ Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    heightErrorRoot c hc start U t ≤ Z :=
  (drift_readout c hc start U t).trans
    (sharp_outward_cell_bound c hc start cf cert rows profile box check slices jetWord liftWord
      surfaceWord measurable bounded τ hτ transverse u U hu weak hU aeU allowance allowed X A B
      Ba Z ((drift_entry c hc start U start).trans hX) hA hB hBa step t ht)

end

end Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_layer_rows_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_layer_rows_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_cells

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_height_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope.sharp_height_cell_bound
