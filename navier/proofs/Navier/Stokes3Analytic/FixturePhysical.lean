import Navier.Stokes3Analytic.FixtureDatum
import Navier.Stokes3Analytic.SpaceShift

/-! The global solution from the physical datum of the fixture.

`sineMode k v φ` is one mode of `problem.rs` (`TerminalMode3`): with `ξ = x/L` and `φ` in turns it
contributes `v sin(2π(k · ξ + φ))` to `U`, and `kappa_k · x = 2π k · ξ`, so its coefficients are
`-(i/2) e^(2πiφ) v` at `k` and `(i/2) e^(-2πiφ) v` at `-k` (`field_sineMode`). `fixtureU` is `U`
of `tests/stokes3/fixtures/exact_problem_and_surfaces.json` (`K`, `V`, `phi`; `L = (2, 3, 5)`)
written mode by mode with its phases. The problem's forcing `f = -ν ΔU + ∇P` enters the mild form
through its Leray projection `ν A U = viscous ν L U` (`U` is solenoidal and the projection removes
`∇P`).

The record and its decay anchors live in the frame translated by `a = L ⊙ η`,
`η = (776/4851, -52/1617, 73/4851)`, the solution of `k_j · η = φ_j` for the three columns of `K`:
`kappa_(k_j) · a = 2π φ_j` (`pairing_fixtureShift`), so `fixtureU = shift L a sineDatum`
(`fixtureU_eq_shift`, `shift_sineMode`): `U(x) = sineDatum(x + a)`. `fixture_physical` carries
`fixture_global_datum` through `solves_shift`, the invariance of the norms and `mild_shift`:
the shifted solution solves from `fixtureU` with the forcing `ν A fixtureU`, stays in the tube
around the shifted curve and in Theorem G's bounds around the shifted centre `shift L a z`, and a
competitor in `X_0` shifted back by `-a` is a competitor of `fixture_global_datum`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact SchurSparse BRecord FixtureGlobal SpaceShift
open EnergyBasis (single vecC rowAmp sineRows)
open Physical (field pairing)
open Trace (phase norm_phase)

/-! ### The physical datum -/

/-- One mode `v sin(2π(k · ξ + φ))`, `ξ = x/L`, `φ` in turns: `-(i/2) e^(2πiφ) v` at `k` and
`(i/2) e^(-2πiφ) v` at `-k`. -/
noncomputable def sineMode (k : Mode) (v : Fin 3 → ℚ) (φ : ℝ) : Coeff :=
  single k ((-(Complex.I / 2) * phase (2 * Real.pi * φ)) • vecC v) +
    single (-k) ((Complex.I / 2 * phase (-(2 * Real.pi * φ))) • vecC v)

/-- The N4 fixture JSON specifies the modes `k`, velocities `v` and phases `φ` of datum `U`. -/
noncomputable def fixtureU : Coeff :=
  sineMode ![1, 1, 1] ![1 / 10, -3 / 10, 1 / 4] (1 / 7) +
    sineMode ![1, -1, 2] ![1 / 20, 9 / 40, 1 / 8] (2 / 9) +
      sineMode ![2, 1, -1] ![1 / 25, -3 / 50, 1 / 10] (3 / 11)

/-- The translation of the record frame: `a = L ⊙ η`, `η = (776/4851, -52/1617, 73/4851)`. -/
noncomputable def fixtureShift : Fin 3 → ℝ := ![1552 / 4851, -52 / 539, 365 / 4851]

theorem sin_phase (θ ψ : ℝ) :
    phase θ * (-(Complex.I / 2) * phase ψ) + phase (-θ) * (Complex.I / 2 * phase (-ψ)) =
      ((Real.sin (θ + ψ) : ℝ) : ℂ) := by
  simp only [phase]
  rw [Complex.ofReal_sin, Complex.sin]
  push_cast
  have e1 : Complex.exp (θ * Complex.I) * Complex.exp (ψ * Complex.I) =
      Complex.exp ((θ + ψ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have e2 : Complex.exp (-θ * Complex.I) * Complex.exp (-ψ * Complex.I) =
      Complex.exp (-(θ + ψ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  linear_combination (-(Complex.I / 2)) * e1 + Complex.I / 2 * e2

/-- `sineMode k v φ` reconstructs `x ↦ sin(kappa_k · x + 2π φ) v`. -/
theorem field_sineMode (L : Lengths) {k : Mode} (hk : k ≠ 0) (v : Fin 3 → ℚ) (φ : ℝ)
    (x : Fin 3 → ℝ) :
    field L (sineMode k v φ) x =
      ((Real.sin (pairing L k x + 2 * Real.pi * φ) : ℝ) : ℂ) • vecC v := by
  have hne : k ≠ -k := fun h => hk (by
    funext i
    have := congrFun h i
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    omega)
  have supp : ∀ l ∉ ({k, -k} : Finset Mode), Physical.wave L l x • sineMode k v φ l = 0 := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [sineMode, single, hl.1, hl.2]
  rw [field, tsum_eq_sum supp, Finset.sum_pair hne]
  simp only [sineMode, single, Pi.add_apply, if_pos, if_neg hne, if_neg (Ne.symm hne), add_zero,
    zero_add, smul_smul, ← add_smul]
  congr 1
  rw [Physical.wave, Physical.wave, SpaceShift.pairing_neg_left]
  exact sin_phase _ _

/-! ### The frame -/

theorem shift_single (L : Lengths) (a : Fin 3 → ℝ) (m : Mode) (y : EuclideanSpace ℂ (Fin 3)) :
    shift L a (single m y) = single m (phase (pairing L m a) • y) := by
  funext l
  simp only [shift_apply, single]
  split_ifs with h
  · rw [h]
  · rw [smul_zero]

/-- Shifting a mode by `a` adds `kappa_k · a / 2π` to its phase. -/
theorem shift_sineMode (L : Lengths) (a : Fin 3 → ℝ) (k : Mode) (v : Fin 3 → ℚ) (φ : ℝ) :
    shift L a (sineMode k v φ) = sineMode k v (φ + pairing L k a / (2 * Real.pi)) := by
  have hψ : 2 * Real.pi * (φ + pairing L k a / (2 * Real.pi)) = 2 * Real.pi * φ + pairing L k a := by
    field_simp
  rw [sineMode, shift_add_field, shift_single, shift_single, sineMode, hψ,
    SpaceShift.pairing_neg_left, smul_smul, smul_smul, neg_add, Physical.phase_add,
    Physical.phase_add]
  congr 3 <;> ring

theorem rowField_eq (l : SchurReplay.Z3) (v : SchurReplay.Q3) :
    rowField (l, v) = sineMode (SchurReplay.Z3.mode l) (SchurReplay.Q3.vec v) 0 := by
  simp only [rowField, rowAmp, sineMode, mul_zero, neg_zero, SpaceShift.phase_zero, mul_one]
  congr 3 <;> push_cast <;> ring

/-- The record's datum is the three fixture modes at phase `0`. -/
theorem sineDatum_eq : sineDatum =
    sineMode ![1, -1, 2] ![1 / 20, 9 / 40, 1 / 8] 0 +
      (sineMode ![1, 1, 1] ![1 / 10, -3 / 10, 1 / 4] 0 +
        sineMode ![2, 1, -1] ![1 / 25, -3 / 50, 1 / 10] 0) := by
  rw [sineDatum, sineRows_rows]
  show (Decay.anchor0Rows0.map rowField).sum = _
  simp only [Decay.anchor0Rows0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    rowField_eq]
  rfl

theorem pairing_fixtureShift :
    pairing fixtureLengths ![1, 1, 1] fixtureShift = 2 * Real.pi * (1 / 7) ∧
      pairing fixtureLengths ![1, -1, 2] fixtureShift = 2 * Real.pi * (2 / 9) ∧
      pairing fixtureLengths ![2, 1, -1] fixtureShift = 2 * Real.pi * (3 / 11) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [pairing, kappa_apply, Fin.sum_univ_three, fixtureLengths, fixtureShift]
    ring

/-- The physical datum is the record's datum translated by `fixtureShift`. -/
theorem fixtureU_eq_shift : fixtureU = shift fixtureLengths fixtureShift sineDatum := by
  obtain ⟨p1, p2, p3⟩ := pairing_fixtureShift
  have h : ∀ q : ℝ, 0 + 2 * Real.pi * q / (2 * Real.pi) = q := fun q => by
    rw [zero_add]
    field_simp
  rw [sineDatum_eq, shift_add_field, shift_add_field, shift_sineMode, shift_sineMode,
    shift_sineMode, p1, p2, p3, h, h, h, fixtureU]
  abel

/-! ### The global solution -/

/-- The global solution of the fixture from the physical datum `fixtureU` with the forcing
`ν A fixtureU`: on every `[0, T]` in the ball `2`, in the tube around the shifted curve on every
cell of `[0, b]`, `b = C h`, in Theorem G's bounds around the shifted centre at every `t ≥ b`, and
unique among continuous solenoidal mild solutions in `X_0`. The hypotheses are those of
`fixture_global_datum`, in the record frame. -/
theorem fixture_physical {z : Coeff} {s0 : Finset Mode} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_conv100 : checkConversion 100 227972 249 = true)
    (h_entry : entryOk (propagate R 82) R.cells (1 / 2500) (3 / 4000) = true)
    (h_rows : rowsOk R = true)
    (zsupport : Supported fixtureLattice z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal fixtureLengths z) (rz : IsReal z) (mz : MeanZero z)
    (coercive : Coercive (1 / 20) fixtureLengths fixtureLattice z (7 / 20))
    (resid : Real.sqrt (energy (residual (1 / 20) fixtureLengths
      (viscous (1 / 20) fixtureLengths sineDatum) z)) ≤ 1 / 4000 / Real.sqrt 30)
    (centre : normRho (1 / 50) fixtureLengths z ≤ 11 / 10)
    (mismatch : Real.sqrt (energy (R.curve R.span - z)) ≤ 1 / 2500 / Real.sqrt 30)
    (vztail : highPart fixtureLengths 100 (R.curve R.span - z) = 0)
    (rtail : residualTail (1 / 20) (1 / 50) fixtureLengths 100
      (residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths sineDatum) z) ≤ 0) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths 2 fixtureU
        (fun _ => viscous (1 / 20) fixtureLengths fixtureU) T u) ∧
      (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
        normRho (1 / 50) fixtureLengths
            (u t - shift fixtureLengths fixtureShift (R.curve t)) < 7 / 500 ∧
          normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68
            (u t - shift fixtureLengths fixtureShift (R.curve t))) ≤ (propagate R 82).tubeW R c t) ∧
      (∀ t, R.span ≤ t →
        Real.sqrt (energy (u t - shift fixtureLengths fixtureShift z)) ≤ 3 / 4000 / Real.sqrt 30 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100
          (u t - shift fixtureLengths fixtureShift z)) < 9 / 10 - 249 * (3 / 4000) ∧
        normRho (1 / 50) fixtureLengths (u t) ≤ 2) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn 0 fixtureLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal fixtureLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (1 / 20) fixtureLengths fixtureU
          (fun _ => viscous (1 / 20) fixtureLengths fixtureU) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨u, sol, tube, trap, uniq⟩ := fixture_global_datum hF h_defect h_bounds h_anchors h_decay
    h_conv h_tube h_conv100 h_entry h_rows zsupport hz szl rz mz coercive resid centre mismatch
    vztail rtail
  have hU := fixtureU_eq_shift
  have hg : viscous (1 / 20) fixtureLengths fixtureU =
      shift fixtureLengths fixtureShift (viscous (1 / 20) fixtureLengths sineDatum) := by
    rw [hU, viscous_shift]
  refine ⟨fun t => shift fixtureLengths fixtureShift (u t), fun T hT => ?_, fun c hc t ht => ?_,
    fun t ht => ?_, fun T hT v pv sv ev t ht => ?_⟩
  · rw [hg, hU]
    exact solves_shift fixtureShift (sol T hT)
  · dsimp only
    rw [← shift_sub, normRho_shift, highPart_shift, normRho_shift]
    exact tube c hc t ht
  · dsimp only
    obtain ⟨e1, e2, e3⟩ := trap t ht
    rw [← shift_sub, energy_shift, highPart_shift, normRho_shift, normRho_shift]
    exact ⟨e1, e2, e3⟩
  · have h0 : shift fixtureLengths (-fixtureShift) fixtureU = sineDatum := by
      rw [hU, shift_neg_shift]
    have h1 : shift fixtureLengths (-fixtureShift) (viscous (1 / 20) fixtureLengths fixtureU) =
        viscous (1 / 20) fixtureLengths sineDatum := by
      rw [hg, shift_neg_shift]
    have back : ∀ t ∈ Icc 0 T, shift fixtureLengths (-fixtureShift) (v t) =
        mild (1 / 20) fixtureLengths sineDatum (fun _ => viscous (1 / 20) fixtureLengths sineDatum)
          (fun s => shift fixtureLengths (-fixtureShift) (v s)) t := fun t ht => by
      have e := mild_shift (L := fixtureLengths) (1 / 20) (-fixtureShift) fixtureU
        (fun _ => viscous (1 / 20) fixtureLengths fixtureU) v t
      simp only [h0, h1] at e
      rw [e, ← ev t ht]
    have e := uniq T hT _ (pathIn_shift (-fixtureShift) pv)
      (fun s hs => solenoidal_shift _ (sv s hs)) back t ht
    show v t = shift fixtureLengths fixtureShift (u t)
    rw [← e, shift_shift_neg]

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.field_sineMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.field_sineMode

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.shift_sineMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.shift_sineMode

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sineDatum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sineDatum_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixtureU_eq_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixtureU_eq_shift

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixture_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixture_physical
