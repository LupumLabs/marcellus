import Navier.Stokes3Analytic.TubeReplay
import Navier.Stokes3Analytic.TubeVerdictSound
import Navier.Stokes3Analytic.TubeEnvelope
import Navier.Stokes3Analytic.DecayAnchors

/-! `checkTube` discharges the envelope premises of `tube_of_decay`.

`tube_spec`: `checkTube R T = true`, `0 < h` and `lowConst (1/50) L Λ 68 ≤ Cq √30` give, for the
node values `D c = T.d c/√30` and the envelopes `W c t = wEnv λ a p q ε_c (T.d c) (T.w c) (t - c h)`
(`tubeW`), the premises `step`, `cW`, `upper`, `init` (with `d₀ = T.w 0`), `jump` and `guard` of
`tube_of_records_production` at `α = 1/4`: `step` by `dEnv_at_le`, `upper` by `wEnv_upper` and
`lowConst · envelope = (lowConst/√30) dEnv ≤ Cq dEnv` (`envelope_eq`, `dEnv_nonneg`), `jump` by
`wEnv_at_le`, `guard` by `cell_guard`, with the enclosures of `expLoA_spec`, `expUpA_spec`.

`tube_production`: the conclusion of `tube_barrier_energy` on the production design from the
native verdicts `checkAll`, `checkBounds`, `checkAnchors`, `decayVerdicts`, `checkConversion 68
105414 Cq` and `checkTube`, `h_datum`, the admission facts, the solution and the two initial gaps.
It also gives the end values `D(b) ≤ T.d C/√30` and `W(b) ≤ T.w C` the handoff reads. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy TubeEnvelope
  TubeRecords TubeBarrier BRecord

theorem enclUp_cast (c lo up : ℚ) :
    ((enclUp c lo up : ℚ) : ℝ) = if 0 ≤ (c : ℝ) then (c : ℝ) * up else (c : ℝ) * lo := by
  unfold enclUp
  by_cases h : 0 ≤ c
  · have h' : (0 : ℝ) ≤ c := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬(0 : ℝ) ≤ c := by exact_mod_cast h
    simp [h, h']

namespace TubeData

variable (T : TubeData)

/-- The envelope `W c` of the record on cell `c` of `R`. -/
noncomputable def tubeW (R : BRecord) (c : ℕ) (t : ℝ) : ℝ :=
  wEnv (tubeLam : ℝ) (T.a : ℝ) (T.p : ℝ) (tubeQ : ℝ) (R.epsC c : ℝ) (T.d c) (T.w c) (t - R.τ c)

/-- The cell facts of `checkTube` read in the reals. -/
theorem cell_facts {R : BRecord} (hT : checkTube R T = true) (hh : (0 : ℝ) < R.h) {c : ℕ}
    (hc : c < R.cells) :
    (T.a : ℝ) = 1 / 4 ∧ (T.h : ℝ) = R.h ∧ (0 : ℝ) ≤ T.Cq ∧ (0 : ℝ) ≤ R.epsC c ∧ (0 : ℝ) ≤ T.d c ∧
      dEnv (R.epsC c) (1 / 4) (T.d c) R.h ≤ T.d (c + 1) ∧
      tubeW T R c (R.τ (c + 1)) ≤ T.w (c + 1) ∧
      (T.Cq : ℝ) * max (T.d c : ℝ) (T.d (c + 1)) + max (T.w c : ℝ)
        (((T.p : ℝ) * max (T.d c : ℝ) (T.d (c + 1)) + tubeQ) / tubeLam) < 7 / 500 := by
  simp only [checkTube, tubeShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hhT⟩, ha⟩, hC⟩, -⟩, -⟩, -⟩, hcell⟩ := hT
  have hcell := hcell c hc
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at hcell
  obtain ⟨⟨⟨⟨he, hd⟩, hstep⟩, hjump⟩, hguard⟩ := hcell
  have ha' : (T.a : ℝ) = 1 / 4 := by rw [ha]; norm_num
  have hh' : (T.h : ℝ) = R.h := by rw [hhT]
  have y0 : (0 : ℚ) ≤ T.a * T.h := by
    rw [ha, hhT]; have : (0 : ℚ) < R.h := by exact_mod_cast hh
    positivity
  have y1 : (0 : ℚ) ≤ tubeLam * T.h := by
    rw [hhT]; have : (0 : ℚ) < R.h := by exact_mod_cast hh
    unfold tubeLam; positivity
  have ey : ((T.a * T.h : ℚ) : ℝ) = 1 / 4 * R.h := by push_cast; rw [ha', hh']
  have ey' : ((tubeLam * T.h : ℚ) : ℝ) = tubeLam * R.h := by push_cast; rw [hh']
  have lo := (expLoA_spec y0).2
  have up := expUpA_spec y0
  have lo' := (expLoA_spec y1).2
  have up' := expUpA_spec y1
  rw [ey] at lo up
  rw [ey'] at lo' up'
  have dτ : R.τ (c + 1) - R.τ c = R.h := by simp only [BRecord.τ]; push_cast; ring
  refine ⟨ha', hh', by exact_mod_cast hC, by exact_mod_cast he, by exact_mod_cast hd, ?_, ?_, ?_⟩
  · have hs : ((T.dEnd (R.epsC c) c : ℚ) : ℝ) ≤ T.d (c + 1) := by exact_mod_cast hstep
    refine (dEnv_at_le lo up).trans (le_trans (le_of_eq ?_) hs)
    simp only [dEnd, Rat.cast_add, Rat.cast_div, enclUp_cast, Rat.cast_sub, ha']
  · have hs : ((T.wEnd (R.epsC c) c : ℚ) : ℝ) ≤ T.w (c + 1) := by exact_mod_cast hjump
    unfold tubeW
    rw [dτ, ha']
    refine (wEnv_at_le (p := (T.p : ℝ)) (q := (tubeQ : ℝ)) (ε := (R.epsC c : ℝ)) (D₀ := T.d c)
      (W₀ := T.w c) lo up lo' up').trans (le_trans (le_of_eq ?_) hs)
    simp only [wEnd, wA, wB, Rat.cast_add, Rat.cast_div, Rat.cast_mul, enclUp_cast, Rat.cast_sub,
      ha']
  · have hg := (Rat.cast_lt (K := ℝ)).mpr hguard
    rw [show ((7 / 500 : ℚ) : ℝ) = 7 / 500 by norm_num] at hg
    simpa only [load, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_div] using hg

end TubeData

open TubeData

/-- The premises `step`, `cW`, `upper`, `init`, `jump`, `guard` of `tube_of_records_production` at
`α = 1/4`, `D c = T.d c/√30`, `W = tubeW`, `d₀ = T.w 0`, from `checkTube`. -/
theorem tube_spec {R : BRecord} {T : TubeData} {Λ : AddSubgroup Mode} (hT : checkTube R T = true)
    (hh : (0 : ℝ) < R.h)
    (hconv : lowConst (1 / 50) fixtureLengths Λ 68 ≤ T.Cq * Real.sqrt 30) :
    let D : ℕ → ℝ := fun c => T.d c / Real.sqrt 30
    (∀ c < R.cells, envelope R (fun _ => 1 / 4) D c (R.τ (c + 1)) ≤ D (c + 1)) ∧
    (∀ c < R.cells, ContinuousOn (T.tubeW R c) (Icc (R.τ c) (R.τ (c + 1)))) ∧
    (∀ c < R.cells, UpperSlope (T.tubeW R c) (fun x =>
      -(1 / 20 * 68 ^ 2 - 11 / 10 * 68 - 176 / 5) * T.tubeW R c x +
        ((11 / 10 * 68 + 176 / 5) * (lowConst (1 / 50) fixtureLengths Λ 68 *
          envelope R (fun _ => 1 / 4) D c x) + 68 * (7 / 500) ^ 2)) (R.τ c) (R.τ (c + 1))) ∧
    ((T.w 0 : ℝ) ≤ T.tubeW R 0 (R.τ 0)) ∧
    (∀ c, c + 1 < R.cells → T.tubeW R c (R.τ (c + 1)) ≤ T.tubeW R (c + 1) (R.τ (c + 1))) ∧
    (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      lowConst (1 / 50) fixtureLengths Λ 68 * envelope R (fun _ => 1 / 4) D c t +
        T.tubeW R c t < 7 / 500) ∧
    (∀ c < R.cells, T.tubeW R c (R.τ (c + 1)) ≤ T.w (c + 1)) := by
  intro D
  have s30 : (0 : ℝ) < Real.sqrt 30 := by positivity
  have hl : (tubeLam : ℝ) ≠ 0 := by unfold tubeLam; norm_num
  have hla : ∀ a : ℝ, a = 1 / 4 → (tubeLam : ℝ) - a ≠ 0 := by
    intro a ha; rw [ha]; unfold tubeLam; norm_num
  have hlam : (tubeLam : ℝ) = 1 / 20 * 68 ^ 2 - 11 / 10 * 68 - 176 / 5 := by
    unfold tubeLam; norm_num
  have hq : (tubeQ : ℝ) = 68 * (7 / 500) ^ 2 := by unfold tubeQ; norm_num
  have hp : (T.p : ℝ) = (11 / 10 * 68 + 176 / 5) * T.Cq := by unfold TubeData.p; push_cast; ring
  have hC' : lowConst (1 / 50) fixtureLengths Λ 68 / Real.sqrt 30 ≤ T.Cq := by
    rw [div_le_iff₀ s30]; exact hconv
  have hC0 : 0 ≤ lowConst (1 / 50) fixtureLengths Λ 68 / Real.sqrt 30 :=
    div_nonneg (Real.sqrt_nonneg _) s30.le
  have env : ∀ c t, lowConst (1 / 50) fixtureLengths Λ 68 * envelope R (fun _ => 1 / 4) D c t =
      lowConst (1 / 50) fixtureLengths Λ 68 / Real.sqrt 30 *
        dEnv (R.epsC c) (1 / 4) (T.d c) (t - R.τ c) := by
    intro c t
    rw [show D = fun c => (T.d c : ℝ) / Real.sqrt 30 from rfl, envelope_eq]
    ring
  have dτ : ∀ c, R.τ (c + 1) - R.τ c = R.h := fun c => by simp only [BRecord.τ]; push_cast; ring
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, fun c hc => ?_, fun c hc t ht => ?_,
    fun c hc => (cell_facts T hT hh hc).2.2.2.2.2.2.1⟩
  · obtain ⟨-, -, -, -, -, hs, -⟩ := cell_facts T hT hh hc
    simp only [D]
    rw [envelope_eq, dτ]
    exact div_le_div_of_nonneg_right hs s30.le
  · obtain ⟨ha, -⟩ := cell_facts T hT hh hc
    exact ((continuous_wEnv hl (hla _ ha)).comp (continuous_sub_right _)).continuousOn
  · obtain ⟨ha, -, hC, he, hd, -⟩ := cell_facts T hT hh hc
    refine wEnv_upper hl (hla _ ha) fun x hx => ?_
    have hs : 0 ≤ x - R.τ c := by linarith [hx.1]
    have hn := dEnv_nonneg (ε := (R.epsC c : ℝ)) (a := 1 / 4) (D₀ := T.d c) (s := x - R.τ c)
      (by positivity) hd (by positivity)
    unfold tubeW
    rw [env, ← hlam, hq, hp, ha]
    have := mul_le_mul_of_nonneg_right hC' hn
    nlinarith
  · simp [tubeW, wEnv_zero]
  · have hc' : c < R.cells := by omega
    have := (cell_facts T hT hh hc').2.2.2.2.2.2.1
    simpa [tubeW, wEnv_zero] using this
  · obtain ⟨ha, -, hC, he, hd, hs, -, hg⟩ := cell_facts T hT hh hc
    rw [env]
    have hR : (T.Cq : ℝ) * max (T.d c : ℝ) (T.d (c + 1)) + max (T.w c : ℝ)
        (((T.p : ℝ) * max (T.d c : ℝ) (T.d (c + 1)) + tubeQ) / tubeLam) < 7 / 500 := hg
    have key := cell_guard (lam := (tubeLam : ℝ)) (a := 1 / 4) (p := T.p) (q := tubeQ)
      (ε := R.epsC c) (D₀ := T.d c) (D₁ := T.d (c + 1)) (W₀ := T.w c) (h := R.h)
      (C := T.Cq) (C' := lowConst (1 / 50) fixtureLengths Λ 68 / Real.sqrt 30) (R := 7 / 500)
      (by unfold tubeLam; norm_num) (hla _ rfl) (by norm_num)
      (by rw [hp]; positivity) (by positivity) hd hC0 hC' hs hR (t - R.τ c)
      ⟨by linarith [ht.1], by linarith [ht.2, dτ c]⟩
    unfold tubeW
    rw [ha]
    exact key

/-- The tube on the production design from native verdicts: `A_σ(u - v) < 7/500` and `A_σ(Q_68 (u -
v)) ≤ W c` on every cell, `W = tubeW`, with the end values `√E(u - v) ≤ T.d C/√30` and `A_σ(Q_68 (u
- v)) ≤ T.w C` at `b = C h`. -/
theorem tube_production {ρ M : ℝ} {u0 g0 : Coeff} {u : ℝ → Coeff} {R : BRecord} {F : Frame}
    {T : TubeData}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 T.Cq = true) (h_tube : checkTube R T = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0)) (lt : 1 / 50 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (energyStart : Real.sqrt (energy (u (R.τ 0) - R.curve (R.τ 0))) ≤ T.d 0 / Real.sqrt 30)
    (start : normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ 0) - R.curve (R.τ 0))) ≤ T.w 0) :
    (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
          T.tubeW R c t) ∧
    Real.sqrt (energy (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤ T.d R.cells / Real.sqrt 30 ∧
    (0 < R.cells → normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤ T.w R.cells) := by
  have hh : (0 : ℝ) < R.h := by exact_mod_cast tube_width_pos h_tube
  have hconv := conversion_spec h_conv
  rw [show ((68 : ℕ) : ℝ) = 68 by norm_num] at hconv
  obtain ⟨step, cW, upper, init, jump, guard, last⟩ := tube_spec h_tube hh hconv
  have tube := tube_of_decay (D := fun c => T.d c / Real.sqrt 30) (W := T.tubeW R) hF h_defect
    h_bounds h_anchors h_decay h_datum lt sol support gsupport vsupport hNv energyStart step cW
    upper start init jump guard
  have nodes := (envelope_of_checkAll hF h_defect h_datum (lt_trans (by norm_num) lt) sol support
    gsupport vsupport (coercive_curve hF h_defect h_anchors h_decay) (fun _ _ => by norm_num)
    energyStart step).1
  refine ⟨tube, nodes _ le_rfl, fun hC => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, R.cells = c + 1 := ⟨R.cells - 1, by omega⟩
  have t := (tube c (by omega) (R.τ (c + 1)) ⟨by simp only [BRecord.τ]; push_cast; nlinarith,
    le_rfl⟩).2
  rw [hc]
  exact t.trans (last c (by omega))

theorem propagate_start (R : BRecord) (Cq : ℚ) :
    (propagate R Cq).d 0 = 0 ∧ (propagate R Cq).w 0 = 0 ∧ (propagate R Cq).Cq = Cq := by
  have key : ∀ (l : List ℕ) (T : TubeData), 0 < T.D.size → 0 < T.W.size →
      (l.foldl (propStep R) T).d 0 = T.d 0 ∧ (l.foldl (propStep R) T).w 0 = T.w 0 ∧
        (l.foldl (propStep R) T).Cq = T.Cq := by
    intro l
    induction l with
    | nil => intro T _ _; exact ⟨rfl, rfl, rfl⟩
    | cons c l ih =>
      intro T hD hW
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := ih (propStep R T c) (by simp [propStep]) (by simp [propStep])
      refine ⟨h1.trans ?_, h2.trans ?_, h3⟩
      · simp only [TubeData.d, propStep, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hD,
          Array.getElem?_eq_getElem hD]
      · simp only [TubeData.w, propStep, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hW,
          Array.getElem?_eq_getElem hW]
  exact key (List.range R.cells) ⟨R.cells, R.h, 1 / 4, Cq, #[0], #[0]⟩ (by simp) (by simp)

/-- `tube_production` at the Lean-propagated record and the datum `u0 = curve 0`: the initial
gaps vanish, so the premises are the native verdicts, `h_datum`, the admission facts, `h_start`
and the solution. -/
theorem tube_production_datum {ρ M : ℝ} {u0 g0 : Coeff} {u : ℝ → Coeff} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0) (lt : 1 / 50 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32) :
    (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
          (propagate R 82).tubeW R c t) ∧
    Real.sqrt (energy (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
      (propagate R 82).d R.cells / Real.sqrt 30 ∧
    (0 < R.cells → normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
        (propagate R 82).w R.cells) := by
  have hh := (frame_record hF h_defect).1
  have span0 : 0 ≤ R.span := by simp only [BRecord.span]; positivity
  have u0e : u (R.τ 0) - R.curve (R.τ 0) = 0 := by
    have : R.τ 0 = 0 := by simp [BRecord.τ]
    rw [this, (sol.2 0 ⟨le_rfl, span0⟩).2.2.2.2, mild_zero, h_start, sub_self]
  obtain ⟨hd, hw, Cq⟩ := propagate_start R 82
  exact tube_production hF h_defect h_bounds h_anchors h_decay (by rw [Cq]; exact h_conv) h_tube h_datum lt sol
    support gsupport vsupport hNv (by rw [u0e, hd]; simp [energy])
    (by
      rw [u0e, hw, show highPart fixtureLengths 68 0 = 0 from funext fun l => by simp [highPart],
        normRho_zero]; simp)

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tube_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tube_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tube_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tube_production

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tube_production_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tube_production_datum
