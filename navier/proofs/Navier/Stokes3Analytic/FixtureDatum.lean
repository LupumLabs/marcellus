import Navier.Stokes3Analytic.FixtureGlobal
import Navier.Stokes3Analytic.RecordRows

/-! The datum and the rows of the record, admitted in Lean.

`inK_sound`: `7 ∣ adj K l` gives `l = K m` with `m = adj K l / 7` (`K adj K = det K = 7`), the
converse of `inK_of_mem`. `rowsOk_spec`: under `rowsOk R` every signed mode `± row` of `s0` is in
`Λ_K` (`neg_mem`), so the curve, zero or a sine field finitely supported on `s0`, is supported
on `Λ_K` at every time; and every row has `|kappa| ≤ 32` from `|kappa|^2 = (pi/15)^2 |n|^2`,
`pi < piHi`.

`sineDatum` is the sine rows of the first decay anchor's record: the three fixture modes with
their amplitudes and with the phases dropped. `datum_of_decay`: the verdict of that anchor in
`decayVerdicts` includes `centreOk R 0`, so `control 0 0 = sineDatum` (`sineRows_eq_control`).
With `curve_zero` this is `u0 = curve 0` and `h_datum` of `fixture_global` for `u0 = sineDatum`,
`g0 = ν A sineDatum`; `fixture_global_datum` states it with `h_rows : rowsOk R = true` in place
of `vsupport` and `hNv`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact EnergyBasis SchurSparse BRecord FixtureGlobal

/-! ### The rows -/

/-- `7 ∣ adj K l` puts `l` in `Λ_K`. -/
theorem inK_sound {l : Z3} (h : inK l = true) : toMode l ∈ fixtureLattice := by
  obtain ⟨a, b, c⟩ := l
  simp only [inK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine mem_latticeOf.mpr ⟨![(-a + 5 * b + 3 * c) / 7, (2 * a - 3 * b + c) / 7,
    (3 * a - b - 2 * c) / 7], ?_⟩
  ext i
  fin_cases i <;> simp [fixtureK, Matrix.mulVec, dotProduct, Fin.sum_univ_three, toMode] <;> omega

/-- A row passing `rowOk` is in `Λ_K` with `|kappa| ≤ 32`. -/
theorem rowOk_spec {l : Z3} (h : rowOk l = true) :
    toMode l ∈ fixtureLattice ∧ ‖kappa fixtureLengths (toMode l)‖ ≤ 32 := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨inK_sound h.1, ?_⟩
  have hq : ((SchurReplay.piHi ^ 2 * (nn l : ℚ) : ℚ) : ℝ) ≤ ((230400 : ℚ) : ℝ) := by
    exact_mod_cast h.2
  push_cast at hq
  have hn : (0 : ℝ) ≤ nn l := by exact_mod_cast nn_nonneg l
  have p2 : Real.pi ^ 2 ≤ (SchurReplay.piHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le SchurReplay.lt_piHi.le 2
  have hsq := kappa_sq l
  rw [show (problem.D : ℝ) = 15 by norm_num [problem]] at hsq
  have : ‖kappa fixtureLengths (toMode l)‖ ^ 2 ≤ 32 ^ 2 := by
    rw [hsq]
    calc (Real.pi / 15) ^ 2 * (nn l : ℝ) = Real.pi ^ 2 * nn l / 225 := by ring
      _ ≤ (SchurReplay.piHi : ℝ) ^ 2 * nn l / 225 := by gcongr
      _ ≤ 230400 / 225 := by gcongr
      _ = 32 ^ 2 := by norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp this

/-- `rowsOk R` gives the support of the curve on `Λ_K` at every time and `|kappa| ≤ 32` on every
row. -/
theorem rowsOk_spec {R : BRecord} (h : rowsOk R = true) :
    (∀ t, Supported fixtureLattice (R.curve t)) ∧
      ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32 := by
  have hr : ∀ r < R.R, rowOk (R.row r) = true := by
    simpa [rowsOk, List.all_eq_true, List.mem_range] using h
  refine ⟨fun t l hl => ?_, fun r hr' => (rowOk_spec (hr r hr')).2⟩
  have out : l ∉ R.s0 := fun hm => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    have hb := (rowOk_spec (hr _ (R.base_lt (Finset.mem_range.1 hi)))).1
    rcases R.sig_eq (i := i) with e | e <;> rw [e] at hl
    · exact hl hb
    · rw [toMode_neg3] at hl
      exact hl (neg_mem hb)
  have cases : R.curve t = 0 ∨ ∃ c s, R.curve t = R.poly c s := by
    by_cases h0 : R.cells = 0
    · left
      simp [BRecord.curve, h0]
    · exact Or.inr ⟨_, _, by rw [BRecord.curve, if_neg h0]⟩
  rcases cases with e | ⟨c, s, e⟩ <;> rw [e]
  · rfl
  · exact R.sfield_finite _ l out

/-! ### The datum -/

/-- The datum of the record frame: the sine rows of the first decay anchor, the three fixture
modes `v_j sin(kappa_(k_j) . x)` without their phases. -/
noncomputable def sineDatum : Coeff :=
  sineRows Decay.anchor0Data.toSchur.l Decay.anchor0Data.toSchur.v

/-- The decay verdicts fix the record's first control: `control 0 0 = sineDatum`. -/
theorem datum_of_decay {R : BRecord} (h_decay : decayVerdicts R = true) :
    R.control 0 0 = sineDatum := by
  have h := List.all_eq_true.1 h_decay (_, Decay.anchor0Data) List.mem_cons_self
  simp only [anchorVerdict, Bool.and_eq_true] at h
  exact (sineRows_eq_control (S := Decay.anchor0Data) (b := 0) h.2).symm

/-- `fixture_global` from `u0 = sineDatum` with the forcing `ν A sineDatum`: the datum facts
from `h_decay`, the support and frequency facts from `h_rows`. -/
theorem fixture_global_datum {z : Coeff} {s0 : Finset Mode} {R : BRecord} {F : Frame}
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
      (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths 2 sineDatum
        (fun _ => viscous (1 / 20) fixtureLengths sineDatum) T u) ∧
      (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
        normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
          normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
            (propagate R 82).tubeW R c t) ∧
      (∀ t, R.span ≤ t → Real.sqrt (energy (u t - z)) ≤ 3 / 4000 / Real.sqrt 30 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (u t - z)) <
          9 / 10 - 249 * (3 / 4000) ∧
        normRho (1 / 50) fixtureLengths (u t) ≤ 2) ∧
      ∀ T, 0 ≤ T → ∀ v, PathIn 0 fixtureLengths T v →
        (∀ s ∈ Icc 0 T, Solenoidal fixtureLengths (v s)) →
        (∀ t ∈ Icc 0 T, v t = mild (1 / 20) fixtureLengths sineDatum
          (fun _ => viscous (1 / 20) fixtureLengths sineDatum) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨hh, -, -, -⟩ := frame_record hF h_defect
  have e0 : R.control 0 0 = sineDatum := datum_of_decay h_decay
  have start : sineDatum = R.curve 0 := by
    rw [R.curve_zero hh (cells_pos hF h_anchors), e0]
  obtain ⟨vsupport, hNv⟩ := rowsOk_spec h_rows
  exact fixture_global hF h_defect h_bounds h_anchors h_decay h_conv h_tube h_conv100 h_entry
    (by rw [e0]) start (fun r _ => vsupport r) hNv zsupport hz szl rz mz coercive resid centre
    mismatch vztail rtail

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.inK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.inK_sound

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.rowOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.rowOk_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.rowsOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.rowsOk_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.datum_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.datum_of_decay

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixture_global_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixture_global_datum
