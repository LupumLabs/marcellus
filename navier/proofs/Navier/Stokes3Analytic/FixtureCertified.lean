import Navier.Stokes3Analytic.FixturePhysical
import Navier.Stokes3Analytic.CentreResidSound

/-! The global solution of the fixture on record verdicts alone.

`fixtureCentre` is the recorded centre, the 499 sine rows of `centreData` in the
record frame. `fixture_certified` is `fixture_physical` at `z = fixtureCentre`: every hypothesis is a
Boolean verdict on a record, or the frame `buildFrame R = some F` the defect runs build. The centre
facts come from three places: the gates `centre_gates` (kernel) give `Scaled` and the divergence
and nonzero rows, hence the finite support, reality, zero mean and solenoidality of the sine field
(`sineRows_finiteSupport`, `sineRows_isReal`, `sineRows_meanZero`, `sineRows_solenoidal`); the two
sector verdicts give coercivity at `7/20` (`centre_coercive_of_fast`); `centre_facts` gives the
lattice support, the residual against `ν A (control 0 0)`, the mass `11/10`, the endpoint
mismatch, `residualTail = 0` and `Q_100 (v(b) - z) = 0`, under `hNv` from `h_rows`
(`rowsOk_spec`). `datum_of_decay` turns `control 0 0` into `sineDatum`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact SchurSparse BRecord FixtureGlobal SpaceShift
open EnergyBasis (sineRows sineRows_finiteSupport sineRows_isReal sineRows_meanZero
  sineRows_solenoidal)

/-- The recorded centre in the record frame: the sine rows of `centreData`. -/
noncomputable def fixtureCentre : Coeff :=
  sineRows Centre.centreData.toSchur.l Centre.centreData.toSchur.v

/-- The global solution of the fixture from the physical datum `fixtureU` with the forcing
`ν A fixtureU`, on the native record verdicts alone: on every `[0, T]` in the ball `2`, in the tube
around the shifted curve on every cell of `[0, b]`, `b = C h`, in Theorem G's bounds around the
shifted recorded centre at every `t ≥ b`, and unique among continuous solenoidal mild solutions
in `X_0`. -/
theorem fixture_certified {R : BRecord} {F : Frame}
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
      (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
        normRho (1 / 50) fixtureLengths
            (u t - shift fixtureLengths fixtureShift (R.curve t)) < 7 / 500 ∧
          normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68
            (u t - shift fixtureLengths fixtureShift (R.curve t))) ≤ (propagate R 82).tubeW R c t) ∧
      (∀ t, R.span ≤ t →
        Real.sqrt (energy (u t - shift fixtureLengths fixtureShift fixtureCentre)) ≤
          3 / 4000 / Real.sqrt 30 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100
          (u t - shift fixtureLengths fixtureShift fixtureCentre)) < 9 / 10 - 249 * (3 / 4000) ∧
        normRho (1 / 50) fixtureLengths (u t) ≤ 2) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn 0 fixtureLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal fixtureLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (1 / 20) fixtureLengths fixtureU
          (fun _ => viscous (1 / 20) fixtureLengths fixtureU) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨zsupport, resid, centre, mismatch, rtail, vztail⟩ :=
    CentreFacts.centre_facts hF h_defect h_anchors h_decay (rowsOk_spec h_rows).2 h_resid
  rw [datum_of_decay h_decay] at resid rtail
  have hg := Centre.centre_gates
  simp only [SparseData.gatesOk, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨hsc, -⟩, hrows⟩, -⟩, -⟩, -⟩, -⟩ := hg
  unfold fixtureCentre
  exact fixture_physical hF h_defect h_bounds h_anchors h_decay h_conv h_tube h_conv100 h_entry
    h_rows zsupport (sineRows_finiteSupport _ _)
    (sineRows_solenoidal (SchurReplay.scaled_of hsc) (SchurReplay.divergence_of hrows))
    (sineRows_isReal _ _) (sineRows_meanZero _ (SchurReplay.rows_nonzero hrows))
    (Centre.centre_coercive_of_fast h_cos h_sin) resid centre mismatch vztail rtail.le

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixture_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixture_certified
