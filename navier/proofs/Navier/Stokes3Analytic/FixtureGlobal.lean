import Navier.Stokes3Analytic.TubeExists

/-! The global solution of the fixture: the tube on `[0, b]`, `b = C h`, then Theorem G from
`u(b)`, glued into one path from `u0`.

The class facts of the datum and the forcing come from the record: on a record with a cell
(`cells_pos`, from the shape of the first decay anchor) the curve starts at the first control
(`BRecord.curve_zero`), so `u0 = v(0)` and `g0 = ν A v(0)` inherit reality, zero mean,
solenoidality and the support on `Λ_K` from the reference (`viscous` keeps each).

The child tail gate at `b` splits at the reference: `Q_100 (u(b) - z) = Q_100 (u(b) - v(b))` when
`Q_100 (v(b) - z) = 0` (`vztail`), and `A_σ(Q_100 (u(b) - v(b))) ≤ A_σ(u(b) - v(b)) < 7/500` by the
tube on the last cell. With the residual tail `E = 0` (`rtail`) the gate `d + E < 63/4000` holds.

Gluing (`solves_concat`): a solution on `[0, b]` and a solution from `u(b)` on every `[0, T]`, read
in the clock shifted by `b`, splice to a solution from `u0` on every `[0, T]`; the restart identity
is `Gluing.mild_translate`. Both pieces sit in the ball `2 = 11/10 + 9/10 ≥ 11/10 + 7/500`.
`fixture_global` states the result: the solution on every `[0, T]`, the tube bounds on every cell
of `[0, b]`, the three bounds of `global_trap` at every `t ≥ b` in the original clock, and
uniqueness among continuous solenoidal mild solutions in `X_0`. -/

namespace Navier.Stokes3Analytic.FixtureGlobal

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice

/-! ### The forcing of a field -/

theorem meanZero_viscous {nu : ℝ} {L : Lengths} {z : Coeff} (hz : MeanZero z) :
    MeanZero (viscous nu L z) := by
  show viscous nu L z 0 = 0
  rw [viscous, show z 0 = 0 from hz, smul_zero]

theorem solenoidal_viscous {nu : ℝ} {L : Lengths} {z : Coeff} (hz : Solenoidal L z) :
    Solenoidal L (viscous nu L z) := fun l => by
  have e : ∑ i, ((kappa L l i : ℝ) : ℂ) * viscous nu L z l i =
      ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) * ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [viscous, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [e, hz l, mul_zero]

theorem supported_viscous {nu : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {z : Coeff}
    (hz : Supported Λ z) : Supported Λ (viscous nu L z) := fun l hl => by
  rw [viscous, hz l hl, smul_zero]

/-! ### Gluing a half-line solution after a solution on `[0, b]` -/

/-- A solution on `[0, b]` with constant forcing, followed by a solution from `u b` on every
`[0, T]` read in the clock shifted by `b`, is a solution from `u0` on every `[0, T]`. -/
theorem solves_concat {nu ρ M G b : ℝ} {L : Lengths} {u0 g0 : Coeff} {u w : ℝ → Coeff}
    (radius : 0 ≤ ρ) (hb : 0 ≤ b) (source : ∀ T, 0 ≤ T → ForcingPath ρ L T G fun _ => g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) b u)
    (after : ∀ T, 0 ≤ T → Solves nu ρ L M (u b) (fun _ => g0) T w) :
    ∀ T, 0 ≤ T → Solves nu ρ L M u0 (fun _ => g0) T (splice b u fun t => w (t - b)) := by
  intro T hT
  set δ' := max T b - b with δ'_def
  have hδ' : 0 ≤ δ' := sub_nonneg.mpr (le_max_right _ _)
  have top : T ≤ b + δ' := by rw [δ'_def]; linarith [le_max_left T b]
  have sw := after δ' hδ'
  have inside : MapsTo (fun t => t - b) (Icc b (b + δ')) (Icc 0 δ') := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have back : translate b (fun t => w (t - b)) = w := funext fun s => by
    simp only [translate, add_sub_cancel_right]
  obtain ⟨hw, path, eq⟩ := glue (w := fun t => w (t - b)) hb hδ' radius (source _ (by linarith))
    sol.1 (fun s hs => (sol.2 s hs).2.2.1) (fun s hs => (sol.2 s hs).2.2.2.1)
    (fun t ht => (sol.2 t ht).2.2.2.2)
    ⟨fun t ht => sw.1.inX (inside ht),
      (PathIn.continuousOn_lift sw.1).comp (continuous_sub_right b).continuousOn inside⟩
    (fun s hs => (sw.2 _ (inside hs)).2.2.1) (fun s hs => (sw.2 _ (inside hs)).2.2.2.1)
    fun t ht => by
      rw [← mild_translate, back]
      exact (sw.2 _ (inside ht)).2.2.2.2
  refine Global.Solves.mono ⟨path, fun t ht => ?_⟩ top
  refine ⟨?_, ?_, ?_, ?_, eq t ht⟩ <;> rcases le_total t b with h | h <;>
    first
    | rw [splice_left h]
    | rw [splice_right hw h]
  · exact (sol.2 t ⟨ht.1, h⟩).1
  · exact (sw.2 _ (inside ⟨h, ht.2⟩)).1
  · exact (sol.2 t ⟨ht.1, h⟩).2.1
  · exact (sw.2 _ (inside ⟨h, ht.2⟩)).2.1
  · exact (sol.2 t ⟨ht.1, h⟩).2.2.1
  · exact (sw.2 _ (inside ⟨h, ht.2⟩)).2.2.1
  · exact (sol.2 t ⟨ht.1, h⟩).2.2.2.1
  · exact (sw.2 _ (inside ⟨h, ht.2⟩)).2.2.2.1

end Navier.Stokes3Analytic.FixtureGlobal

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier TubeExact BRecord FixtureGlobal

/-- The decay anchors tile at least one cell. -/
theorem cells_pos {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true) : 0 < R.cells := by
  obtain ⟨lk, H⟩ := frame_facts hF
  obtain ⟨p, hp⟩ : ∃ p, p ∈ decayAnchors := ⟨_, List.mem_cons_self⟩
  have shape := (((checkAnchors_iff F _).1 h_anchors).2 p.1 (List.mem_map_of_mem hp)).1
  simp only [anchorShape, Bool.and_eq_true, decide_eq_true_eq] at shape
  rw [← H.record]
  omega

/-- On a record with a cell the curve starts at the first control. -/
theorem BRecord.curve_zero {R : BRecord} (hh : 0 < (R.h : ℝ)) (hC : 0 < R.cells) :
    R.curve 0 = R.control 0 0 := by
  rw [R.curve_eq hh hC ⟨by simp [BRecord.τ], by simp only [BRecord.τ]; positivity⟩,
    show R.coord 0 0 = 0 by simp [BRecord.coord, BRecord.τ], R.poly_zero]

/-- The global solution of the fixture from the native verdicts, the admission facts of the
record and the named facts of the centre `z`: a path from `u0` solving on every `[0, T]` in the
ball `2`, within the tube on every cell of `[0, b]`, `b = C h`, and in the three bounds of
`global_trap` around `z` at every `t ≥ b`; unique among continuous solenoidal mild solutions in
`X_0`. `vztail` and `rtail` are the two tail facts of the centre at the cutoff `100`. -/
theorem fixture_global {u0 g0 z : Coeff} {s0 : Finset Mode} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_conv100 : checkConversion 100 227972 249 = true)
    (h_entry : entryOk (propagate R 82) R.cells (1 / 2500) (3 / 4000) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (zsupport : Supported fixtureLattice z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal fixtureLengths z) (rz : IsReal z) (mz : MeanZero z)
    (coercive : Coercive (1 / 20) fixtureLengths fixtureLattice z (7 / 20))
    (resid : Real.sqrt (energy (residual (1 / 20) fixtureLengths g0 z)) ≤ 1 / 4000 / Real.sqrt 30)
    (centre : normRho (1 / 50) fixtureLengths z ≤ 11 / 10)
    (mismatch : Real.sqrt (energy (R.curve R.span - z)) ≤ 1 / 2500 / Real.sqrt 30)
    (vztail : highPart fixtureLengths 100 (R.curve R.span - z) = 0)
    (rtail : residualTail (1 / 20) (1 / 50) fixtureLengths 100
      (residual (1 / 20) fixtureLengths g0 z) ≤ 0) :
    ∃ u : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths 2 u0 (fun _ => g0) T u) ∧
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
        (∀ t ∈ Icc 0 T, v t = mild (1 / 20) fixtureLengths u0 (fun _ => g0) v t) →
          ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨hh, -, hsol, -⟩ := frame_record hF h_defect
  have hC := cells_pos hF h_anchors
  have ref := R.curve_reference hh hsol
  have span0 : 0 ≤ R.span := by simp only [BRecord.span]; positivity
  have start0 : (0 : ℝ) ∈ Icc 0 R.span := ⟨le_rfl, span0⟩
  have hg : g0 = viscous (1 / 20) fixtureLengths (R.curve 0) := by
    rw [h_datum, R.curve_zero hh hC]
  have support : Supported fixtureLattice u0 := h_start ▸ vsupport 0 start0
  have gsupport : Supported fixtureLattice g0 := hg ▸ supported_viscous (vsupport 0 start0)
  have greal : IsReal g0 := hg ▸ isReal_viscous (ref.real 0 start0)
  have gmean : MeanZero g0 := hg ▸ meanZero_viscous (ref.mean 0 start0)
  have gsolenoidal : Solenoidal fixtureLengths g0 := hg ▸ solenoidal_viscous (ref.solenoidal 0 start0)
  obtain ⟨u, sol, inside, trap⟩ := chain_production_exists hF h_defect h_bounds h_anchors h_decay
    h_conv h_tube h_conv100 h_entry h_datum h_start support gsupport vsupport hNv greal gmean
    gsolenoidal zsupport hz szl rz mz coercive resid centre mismatch rtail
  have hb : R.τ R.cells = R.span := by simp [BRecord.τ, BRecord.span]
  have last : normRho (1 / 50) fixtureLengths (u R.span - R.curve R.span) < 7 / 500 := by
    obtain ⟨c, hc⟩ : ∃ c, R.cells = c + 1 := ⟨R.cells - 1, by omega⟩
    have := (inside c (by omega) (R.τ (c + 1)) ⟨R.tau_mono hh c, le_rfl⟩).1
    rwa [← hc, hb] at this
  have split : highPart fixtureLengths 100 (u R.span - z) =
      highPart fixtureLengths 100 (u R.span - R.curve R.span) := by
    have h := vztail
    rw [highPart_sub, sub_eq_zero] at h
    rw [highPart_sub, highPart_sub, h]
  have gate : normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (u R.span - z)) + 0 <
      63 / 4000 := by
    rw [split]
    have := normRho_highPart_le (N := 100)
      ((sol.1.inX ⟨span0, le_rfl⟩).sub (FiniteSupport.inX (ref.finite R.span)))
    linarith
  obtain ⟨w, wsol, wbounds⟩ := trap gate
  have ball : ∀ {M T : ℝ} {u0' : Coeff} {v : ℝ → Coeff},
      Solves (1 / 20) (1 / 50) fixtureLengths M u0' (fun _ => g0) T v → M ≤ 2 →
        Solves (1 / 20) (1 / 50) fixtureLengths 2 u0' (fun _ => g0) T v :=
    fun s hM => Global.Solves.ball s fun t ht => (s.2 t ht).2.2.2.1.trans hM
  have gfinite : InX (1 / 50) fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  have whole := solves_concat (by norm_num) span0
    (fun _ _ => ForcingPath.const gfinite greal gmean gsolenoidal le_rfl) (ball sol (by norm_num))
    fun T hT => ball (wsol T hT) (by norm_num)
  refine ⟨_, whole, fun c hc t ht => ?_, fun t ht => ?_, fun T hT v pv sv ev => ?_⟩
  · have tb : t ≤ R.span := ht.2.trans (R.curve_cell hh hc).stop
    rw [splice_left tb]
    exact inside c hc t ht
  · have hw : w (R.span - R.span) = u R.span := by
      rw [sub_self, ((wsol 0 le_rfl).2 0 ⟨le_rfl, le_rfl⟩).2.2.2.2, mild_zero]
    rw [splice_right (w := fun t => w (t - R.span)) hw ht]
    obtain ⟨e1, e2, e3⟩ := wbounds (t - R.span) (sub_nonneg.mpr ht)
    exact ⟨e1, e2, e3.trans (by norm_num)⟩
  · exact Uniqueness.unique_wiener (by norm_num) (by norm_num) (whole T hT) pv sv ev

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.FixtureGlobal.meanZero_viscous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FixtureGlobal.meanZero_viscous

/-- info: 'Navier.Stokes3Analytic.FixtureGlobal.solenoidal_viscous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FixtureGlobal.solenoidal_viscous

/-- info: 'Navier.Stokes3Analytic.FixtureGlobal.supported_viscous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FixtureGlobal.supported_viscous

/-- info: 'Navier.Stokes3Analytic.FixtureGlobal.solves_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FixtureGlobal.solves_concat

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.cells_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.cells_pos

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.curve_zero

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.fixture_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.fixture_global
