import Navier.Stokes3Analytic.ClassicalSolution
import Navier.Stokes3Analytic.FixtureCertified

/-! The fixture's certified solution is a classical solution.

On its frame `hF` and its twelve record verdicts (six of them `evidence` in the trust ledger of
the README), `fixture_certified` gives a solution `u` from `fixtureU` with the constant forcing
`ν A fixtureU` on every `[0, T]`, unique among continuous solenoidal mild solutions in `X_0`.
The forcing is a path in `X_(1/50)` on every `[0, T]`, since `fixtureU` vanishes off the six
modes `± k_j` (`inX_fixtureForcing`, `EnergyIdentity.pathIn_const`). At `t > 0`,
`Solves.classical` and `Solves.pressure_is_physical` on `[0, t + 1]` read `u` as a classical
solution at `t` (`fixture_classical`). -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact SchurSparse BRecord FixtureGlobal SpaceShift
open Physical (field pressureField)
open Momentum (laplacian convection pressureGradient gradCoeff)
open Pressure (pressure Scalar)

/-- The forcing `ν A fixtureU` lies in every `X_ρ`: `fixtureU` vanishes off the six modes
`± k_j`. -/
theorem inX_fixtureForcing (ρ : ℝ) :
    InX ρ fixtureLengths (viscous (1 / 20) fixtureLengths fixtureU) := by
  refine FiniteSupport.inX (s := {![1, 1, 1], -![1, 1, 1], ![1, -1, 2], -![1, -1, 2],
    ![2, 1, -1], -![2, 1, -1]}) fun m hm => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  simp only [viscous, fixtureU, sineMode, EnergyBasis.single, Pi.add_apply, h1, h2, h3, h4, h5,
    h6, if_false, add_zero, smul_zero]

/-- The fixture's certified solution is classical. On the record verdicts of
`fixture_certified`, the solution `u` from `fixtureU` with the forcing `ν A fixtureU`, `ν = 1/20`,
on every `[0, T]`, unique among continuous solenoidal mild solutions in `X_0`, satisfies at every
`t > 0` and every `x`, with `p` the reconstructed `pressure (u t) (u t)`:
`∂_t u(t, x) = ν Δu - (u · ∇) u - ∇p + g`, `g` the reconstruction of `ν A fixtureU`; the
termwise `Δu(x)` is `∑_j D(Du(·) e_j)(x) e_j`, the termwise `(u · ∇) u (x)` is
`∑_i u_i(x) Du(x) e_i` and the components of the termwise `∇p(x)` are the partial derivatives of
`p` at `x`; `u t` is divergence free at `x`, differentiable, with differentiable partial
derivatives; `u(t, x)` and `p(x)` are real; and a mean-zero `q` with summable gradient
coefficients closes the balance at `t` for every `x` if and only if `q = pressure (u t) (u t)`. -/
theorem fixture_classical {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_conv100 : checkConversion 100 227972 249 = true)
    (h_entry : entryOk (propagate R 82) R.cells (1 / 2500) (3 / 4000) = true)
    (h_rows : rowsOk R = true)
    (h_resid : CentreFacts.residOk Centre.centreData.rows Decay.anchor0Data.rows = true)
    (h_cos : Centre.centreData.sectorOkFast .cosine = true)
    (h_sin : Centre.centreData.sectorOkFast .sine = true) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths 2 fixtureU
        (fun _ => viscous (1 / 20) fixtureLengths fixtureU) T u) ∧
      (∀ T, 0 ≤ T → ∀ v, PathIn 0 fixtureLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal fixtureLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (1 / 20) fixtureLengths fixtureU
          (fun _ => viscous (1 / 20) fixtureLengths fixtureU) v t) →
          ∀ t ∈ Icc 0 T, v t = u t) ∧
      ∀ t, 0 < t → ∀ x : Fin 3 → ℝ,
        (HasDerivAt (fun s => field fixtureLengths (u s) x)
          (((1 / 20 : ℝ) : ℂ) • laplacian fixtureLengths (u t) x -
            convection fixtureLengths (u t) (u t) x -
            pressureGradient fixtureLengths (pressure fixtureLengths (u t) (u t)) x +
            field fixtureLengths (viscous (1 / 20) fixtureLengths fixtureU) x) t ∧
        laplacian fixtureLengths (u t) x =
          ∑ j, fderiv ℝ (fun y => fderiv ℝ (field fixtureLengths (u t)) y (Pi.single j 1)) x
            (Pi.single j 1) ∧
        convection fixtureLengths (u t) (u t) x =
          ∑ i, field fixtureLengths (u t) x i •
            fderiv ℝ (field fixtureLengths (u t)) x (Pi.single i 1) ∧
        (∀ j, HasDerivAt (fun s : ℝ => pressureField fixtureLengths
            (pressure fixtureLengths (u t) (u t)) (x + s • Pi.single j 1))
          (pressureGradient fixtureLengths (pressure fixtureLengths (u t) (u t)) x j) 0) ∧
        ∑ i, fderiv ℝ (field fixtureLengths (u t)) x (Pi.single i 1) i = 0 ∧
        Differentiable ℝ (field fixtureLengths (u t)) ∧
        (∀ j, Differentiable ℝ fun y => fderiv ℝ (field fixtureLengths (u t)) y (Pi.single j 1)) ∧
        (∀ i, (field fixtureLengths (u t) x i).im = 0) ∧
        (pressureField fixtureLengths (pressure fixtureLengths (u t) (u t)) x).im = 0) ∧
        ∀ q : Scalar, q 0 = 0 → InX 0 fixtureLengths (gradCoeff fixtureLengths q) →
          ((∀ y, HasDerivAt (fun s => field fixtureLengths (u s) y)
            (((1 / 20 : ℝ) : ℂ) • laplacian fixtureLengths (u t) y -
              convection fixtureLengths (u t) (u t) y - pressureGradient fixtureLengths q y +
              field fixtureLengths (viscous (1 / 20) fixtureLengths fixtureU) y) t) ↔
            q = pressure fixtureLengths (u t) (u t)) := by
  obtain ⟨u, sol, -, -, unique⟩ := fixture_certified hF h_defect h_bounds h_anchors h_decay
    h_conv h_tube h_conv100 h_entry h_rows h_resid h_cos h_sin
  have forcing : ∀ T, PathIn (1 / 50) fixtureLengths T
      fun _ => viscous (1 / 20) fixtureLengths fixtureU := fun _ =>
    pathIn_const (inX_fixtureForcing _)
  refine ⟨u, sol, unique, fun t ht x => ⟨?_, fun q mean finite_q => ?_⟩⟩
  · exact ClassicalSolution.Solves.classical (by norm_num) (by norm_num)
      (sol (t + 1) (by linarith)) (forcing _) ⟨ht, by linarith⟩ x
  · exact ClassicalSolution.Solves.pressure_is_physical (by norm_num) (by norm_num)
      (sol (t + 1) (by linarith)) (forcing _) ⟨ht, by linarith⟩ mean finite_q

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.inX_fixtureForcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.inX_fixtureForcing

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixture_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixture_classical
