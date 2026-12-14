import Navier.Stokes3Analytic.TubeHandoff

/-! Existence on the tube via local continuation.

Inside the tube `A_σ(u) ≤ A_σ(v) + A_σ(u - v) ≤ 11/10 + 7/500 = K` at every time of every partial
solution at the radius `1/50` on `[0, T']`, `T' ≤ b` (`tube_production_upto`, `bounds_spec` and
`Gluing.restart_triangle`; every time of `[0, b]` lies in a cell, `BRecord.exists_cell`). This is
the restart schema of `Gluing.exists_through` with `K0 = K`, ball `2 K` and the step of
`Global.step_constants`; the steps are shortened to `δ = b/n`, `n = ⌈b/δ₀⌉`, which keeps the
kernel bound (`J_mono`) and the self-map. The bound then puts the solution in the ball `K`
(`tube_exists`), with the tube bounds and the end values. `chain_production_exists` composes it
with `chain_production` at `ρ = 1/50`: no solution and no radius premise; the support of `u(b)` is
`Lattice.solves_supported`, and the initial tail gate on the unknown `u(b)` becomes the antecedent
of the trap. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact BRecord

/-- Every time of `[0, C h]` lies in a closed cell, for `C > 0`. -/
theorem BRecord.exists_cell {R : BRecord} (hh : 0 < (R.h : ℝ)) (hC : 0 < R.cells) {t : ℝ}
    (ht : t ∈ Icc 0 R.span) : ∃ c < R.cells, t ∈ Icc (R.τ c) (R.τ (c + 1)) := by
  have q0 : 0 ≤ t / R.h := div_nonneg ht.1 hh.le
  refine ⟨R.cellOf t, R.cellOf_lt (by omega) t, ?_, ?_⟩
  · have le : (R.cellOf t : ℝ) ≤ t / R.h :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le q0)
    simp only [BRecord.τ]
    rwa [le_div_iff₀ hh] at le
  · simp only [BRecord.τ]
    rcases le_total ⌊t / R.h⌋₊ (R.cells - 1) with h | h
    · rw [show R.cellOf t = ⌊t / R.h⌋₊ from min_eq_left h]
      have lt := Nat.lt_floor_add_one (t / R.h)
      rw [div_lt_iff₀ hh] at lt
      push_cast
      linarith
    · rw [show R.cellOf t = R.cells - 1 from min_eq_right h, Nat.sub_add_cancel hC]
      simpa only [BRecord.span] using ht.2

/-- The solution on the tube: the native verdicts, `h_datum`, `h_start`, the supports, `hNv` and
the class facts of the forcing give a solution on `[0, C h]` at the radius `1/50` in the ball
`11/10 + 7/500`, with the tube bounds on every cell, the end values `D(b)`, `W(b)`, and unique
among continuous solenoidal mild solutions in `X_(1/50)`. -/
theorem tube_exists {u0 g0 : Coeff} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (greal : IsReal g0) (gmean : MeanZero g0) (gsolenoidal : Solenoidal fixtureLengths g0) :
    ∃ u : ℝ → Coeff,
      Solves (1 / 20) (1 / 50) fixtureLengths (11 / 10 + 7 / 500) u0 (fun _ => g0) R.span u ∧
      (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
        normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
          normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
            (propagate R 82).tubeW R c t) ∧
      Real.sqrt (energy (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
        (propagate R 82).d R.cells / Real.sqrt 30 ∧
      (0 < R.cells → normRho (1 / 50) fixtureLengths
        (highPart fixtureLengths 68 (u (R.τ R.cells) - R.curve (R.τ R.cells))) ≤
          (propagate R 82).w R.cells) ∧
      ∀ v, PathIn (1 / 50) fixtureLengths R.span v →
        (∀ s ∈ Icc 0 R.span, Solenoidal fixtureLengths (v s)) →
        (∀ t ∈ Icc 0 R.span, v t = mild (1 / 20) fixtureLengths u0 (fun _ => g0) v t) →
          ∀ t ∈ Icc 0 R.span, v t = u t := by
  obtain ⟨hh, -, hsol, -⟩ := frame_record hF h_defect
  have ref := R.curve_reference hh hsol
  have span0 : 0 ≤ R.span := by simp only [BRecord.span]; positivity
  have start0 : (0 : ℝ) ∈ Icc 0 R.span := ⟨le_rfl, span0⟩
  have gfinite : InX (1 / 50) fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  have bounds : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (R.curve t) ≤ 11 / 10 := fun c hc t ht => by
    have := (bounds_spec hF h_bounds c hc t ht).1
    push_cast at this
    exact this
  have tube := fun {M T' : ℝ} {u : ℝ → Coeff}
      (sol : Solves (1 / 20) (1 / 50) fixtureLengths M u0 (fun _ => g0) T' u) (hT : T' ≤ R.span) =>
    tube_production_upto hF h_defect h_bounds h_anchors h_decay h_conv h_tube h_datum h_start sol
      hT support gsupport vsupport hNv
  have initial : normRho (1 / 50) fixtureLengths u0 ≤ 11 / 10 + 7 / 500 := by
    rw [h_start]
    rcases Nat.eq_zero_or_pos R.cells with h0 | hC
    · rw [show R.curve 0 = 0 by simp [BRecord.curve, h0], normRho_zero]
      norm_num
    · have := bounds 0 hC 0 ⟨by simp [BRecord.τ], by simp only [BRecord.τ]; positivity⟩
      linarith
  have apriori : ∀ M T' (u : ℝ → Coeff),
      Solves (1 / 20) (1 / 50) fixtureLengths M u0 (fun _ => g0) T' u → T' ≤ R.span →
        ∀ t ∈ Icc 0 T', normRho (1 / 50) fixtureLengths (u t) ≤ 11 / 10 + 7 / 500 := by
    intro M T' u sol hT t ht
    rcases Nat.eq_zero_or_pos R.cells with h0 | hC
    · have t0 : t = 0 := le_antisymm (ht.2.trans (hT.trans (by simp [BRecord.span, h0]))) ht.1
      subst t0
      rw [(sol.2 0 ht).2.2.2.2, mild_zero]
      exact initial
    obtain ⟨c, hc, htc⟩ := R.exists_cell hh hC ⟨ht.1, ht.2.trans hT⟩
    exact restart_triangle (sol.1.inX ht) (FiniteSupport.inX (ref.finite t)) (bounds c hc t htc)
      ((tube sol hT).1 c hc t htc ht.2).1.le le_rfl
  obtain ⟨δ₀, pos₀, kernel₀, selfMap₀, contraction⟩ := Global.step_constants (nu := 1 / 20)
    (G := normRho (1 / 50) fixtureLengths g0) (Kinf := 11 / 10 + 7 / 500) (by norm_num)
    (normRho_nonneg _ _ _) (by norm_num)
  obtain ⟨n, δ, length, short, horizon⟩ : ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ R.span = n * δ := by
    rcases span0.eq_or_lt with zero | pos
    · exact ⟨0, δ₀, pos₀, le_rfl, by rw [← zero]; simp⟩
    have npos : 0 < ⌈R.span / δ₀⌉₊ := Nat.ceil_pos.mpr (div_pos pos pos₀)
    have n0 : (0 : ℝ) < ⌈R.span / δ₀⌉₊ := by exact_mod_cast npos
    refine ⟨⌈R.span / δ₀⌉₊, R.span / ⌈R.span / δ₀⌉₊, div_pos pos n0, ?_, by field_simp⟩
    rw [div_le_iff₀ n0, ← div_le_iff₀' pos₀]
    exact Nat.le_ceil _
  have G0 := normRho_nonneg (1 / 50) fixtureLengths g0
  obtain ⟨u, sol, unique⟩ := exists_through (n := n) (M := 2 * (11 / 10 + 7 / 500))
    (Jd := 1 / (8 * (11 / 10 + 7 / 500))) (by norm_num) (by norm_num) length horizon
    (by rw [h_start]; exact FiniteSupport.inX (ref.finite 0))
    (by rw [h_start]; exact ref.real 0 start0) (by rw [h_start]; exact ref.mean 0 start0)
    (by rw [h_start]; exact ref.solenoidal 0 start0) initial
    (ForcingPath.const gfinite greal gmean gsolenoidal le_rfl)
    ((J_mono (by norm_num) short).trans kernel₀)
    (by nlinarith [mul_le_mul_of_nonneg_right short G0]) contraction
    fun k _ hk w sol => apriori _ _ w sol (by
      rw [horizon]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) length.le) _
      ⟨mul_nonneg (Nat.cast_nonneg k) length.le, le_rfl⟩
  have ball := Global.Solves.ball sol (apriori _ _ u sol le_rfl)
  obtain ⟨inside, endE, endW⟩ := tube ball le_rfl
  exact ⟨u, ball, fun c hc t ht => inside c hc t ht (ht.2.trans (R.curve_cell hh hc).stop),
    endE rfl, endW rfl, unique⟩

/-- The production chain from the datum alone: `chain_production` with the solution on the tube
from `tube_exists`, at `ρ = 1/50`, and the support of `u(b)` from `Lattice.solves_supported`.
The initial tail gate `A_σ(Q_100 (u(b) - z)) + E < 63/4000` is on the solution so produced, so it
is the antecedent of the trap. -/
theorem chain_production_exists {E : ℝ} {u0 g0 z : Coeff} {s0 : Finset Mode} {R : BRecord}
    {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_conv100 : checkConversion 100 227972 249 = true)
    (h_entry : entryOk (propagate R 82) R.cells (1 / 2500) (3 / 4000) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (greal : IsReal g0) (gmean : MeanZero g0) (gsolenoidal : Solenoidal fixtureLengths g0)
    (zsupport : Supported fixtureLattice z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal fixtureLengths z) (rz : IsReal z) (mz : MeanZero z)
    (coercive : Coercive (1 / 20) fixtureLengths fixtureLattice z (7 / 20))
    (resid : Real.sqrt (energy (residual (1 / 20) fixtureLengths g0 z)) ≤ 1 / 4000 / Real.sqrt 30)
    (centre : normRho (1 / 50) fixtureLengths z ≤ 11 / 10)
    (mismatch : Real.sqrt (energy (R.curve R.span - z)) ≤ 1 / 2500 / Real.sqrt 30)
    (tail : residualTail (1 / 20) (1 / 50) fixtureLengths 100
      (residual (1 / 20) fixtureLengths g0 z) ≤ E) :
    ∃ u : ℝ → Coeff,
      Solves (1 / 20) (1 / 50) fixtureLengths (11 / 10 + 7 / 500) u0 (fun _ => g0) R.span u ∧
      (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
        normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
          normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
            (propagate R 82).tubeW R c t) ∧
      (normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (u R.span - z)) + E <
          63 / 4000 →
        ∃ w : ℝ → Coeff,
          (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths (11 / 10 + 9 / 10) (u R.span)
            (fun _ => g0) T w) ∧
          ∀ t, 0 ≤ t → Real.sqrt (energy (w t - z)) ≤ 3 / 4000 / Real.sqrt 30 ∧
            normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (w t - z)) <
              9 / 10 - 249 * (3 / 4000) ∧
            normRho (1 / 50) fixtureLengths (w t) ≤ 11 / 10 + 9 / 10) := by
  obtain ⟨u, sol, inside, -, -, -⟩ := tube_exists hF h_defect h_bounds h_anchors h_decay h_conv
    h_tube h_datum h_start support gsupport vsupport hNv greal gmean gsolenoidal
  have span0 : 0 ≤ R.span := by
    obtain ⟨hh, -⟩ := frame_record hF h_defect
    simp only [BRecord.span]; positivity
  have bsupport := solves_supported (by norm_num) (by norm_num) sol support (fun _ _ => gsupport)
    R.span ⟨span0, le_rfl⟩
  refine ⟨u, sol, inside, fun gate => ?_⟩
  exact (chain_production hF h_defect h_bounds h_anchors h_decay h_conv h_tube h_conv100 h_entry
    h_datum h_start le_rfl sol support gsupport vsupport hNv greal gmean gsolenoidal bsupport
    zsupport hz szl rz mz coercive resid centre mismatch le_rfl tail gate).2

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.exists_cell

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tube_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tube_exists

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.chain_production_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.chain_production_exists
