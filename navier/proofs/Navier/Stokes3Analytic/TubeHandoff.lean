import Navier.Stokes3Analytic.TubeExact
import Navier.Stokes3Analytic.CentreTrap
import Navier.Stokes3Analytic.Uniqueness

/-! The handoff of the tube to Theorem G at `b = C h`.

`sqrt_energy_add_le` is the triangle inequality of `√E`. `chain_production`: on the production design
of `tube_production_upto`, a solution at a radius `ρ ≥ 1/50` (moved to `1/50` by
`Uniqueness.solves_of_le`), a centre `z` with `Q_z ≥ (7/20) E`, `√E(r_z) ≤ ε_z/√30`, `A_σ(z) ≤ S_z`
and the endpoint mismatch `√E(v(b) - z) ≤ j/√30`, the conversion `checkConversion 100 227972 249`,
the native entry `D(b) + j ≤ δ_z` (`entryOk`), the tail facts `A_σ(Q_N (u(b) - z)) ≤ d`,
`residualTail ≤ E` with `d + E < 63/4000`, and the class facts of `u(b)` and `g0` give the tube
bounds on `[0, b]` and a half-line solution from `u(b)` with the three bounds of `global_trap`.
The numbers are those of the Rust `adopted` handoff: `δ_z = 3/4000`, `ε_z = 1/4000`, `α = 7/20`,
`S_z = 11/10`, `R_z = 9/10`, `j = 1/2500`, `N = 100`, `x_z = C(N) δ_z = 747/4000`, `J = 1/4`; `ε_z`,
`δ_z`, `j` are `L^2` norms, so `ε_z/√30`, `δ_z/√30`, `j/√30` in the coefficient energy. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeRecords TubeBarrier BRecord

/-- `√E(a + b) ≤ √E(a) + √E(b)`. -/
theorem sqrt_energy_add_le {a b : Coeff} (ha : InE a) (hb : InE b) :
    Real.sqrt (energy (a + b)) ≤ Real.sqrt (energy a) + Real.sqrt (energy b) := by
  have sab : Summable fun l => ‖a l‖ * ‖b l‖ := by
    simpa using summable_norm_mul ha hb (Equiv.refl _) (Equiv.refl _)
  have spair : Summable fun l => (inner ℂ (a l) (b l)).re :=
    sab.of_norm_bounded fun l => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have e : energy (a + b) = energy a + 2 * energyPair a b + energy b := by
    have pt : ∀ l, ‖(a + b) l‖ ^ 2 = ‖a l‖ ^ 2 + 2 * (inner ℂ (a l) (b l)).re + ‖b l‖ ^ 2 :=
      fun l => by rw [Pi.add_apply, @norm_add_sq ℂ, RCLike.re_to_complex]
    show ∑' l, ‖(a + b) l‖ ^ 2 = ∑' l, ‖a l‖ ^ 2 + 2 * ∑' l, (inner ℂ (a l) (b l)).re +
      ∑' l, ‖b l‖ ^ 2
    have sa : Summable fun l => ‖a l‖ ^ 2 := ha
    have sb : Summable fun l => ‖b l‖ ^ 2 := hb
    rw [tsum_congr pt, Summable.tsum_add (sa.add (spair.mul_left 2)) sb,
      Summable.tsum_add sa (spair.mul_left 2), tsum_mul_left]
  have cs := abs_energyPair_le ha hb
  have h0 := Real.sqrt_nonneg (energy a)
  have h1 := Real.sqrt_nonneg (energy b)
  rw [← Real.sqrt_sq (add_nonneg h0 h1)]
  refine Real.sqrt_le_sqrt ?_
  rw [e, add_sq, Real.sq_sqrt (energy_nonneg a), Real.sq_sqrt (energy_nonneg b)]
  nlinarith [abs_le.mp cs]

/-- The production chain: the tube on `[0, b]` and Theorem G from `u(b)`. -/
theorem chain_production {ρ M d E : ℝ} {u0 g0 z : Coeff} {s0 : Finset Mode} {u : ℝ → Coeff}
    {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (h_conv : checkConversion 68 105414 82 = true) (h_tube : checkTube R (propagate R 82) = true)
    (h_conv100 : checkConversion 100 227972 249 = true)
    (h_entry : entryOk (propagate R 82) R.cells (1 / 2500) (3 / 4000) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0))
    (h_start : u0 = R.curve 0) (le : 1 / 50 ≤ ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported fixtureLattice u0) (gsupport : Supported fixtureLattice g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported fixtureLattice (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (greal : IsReal g0) (gmean : MeanZero g0) (gsolenoidal : Solenoidal fixtureLengths g0)
    (bsupport : Supported fixtureLattice (u R.span))
    (zsupport : Supported fixtureLattice z) (hz : FiniteSupport s0 z)
    (szl : Solenoidal fixtureLengths z) (rz : IsReal z) (mz : MeanZero z)
    (coercive : Coercive (1 / 20) fixtureLengths fixtureLattice z (7 / 20))
    (resid : Real.sqrt (energy (residual (1 / 20) fixtureLengths g0 z)) ≤ 1 / 4000 / Real.sqrt 30)
    (centre : normRho (1 / 50) fixtureLengths z ≤ 11 / 10)
    (mismatch : Real.sqrt (energy (R.curve R.span - z)) ≤ 1 / 2500 / Real.sqrt 30)
    (initialTail : normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (u R.span - z)) ≤ d)
    (tail : residualTail (1 / 20) (1 / 50) fixtureLengths 100
      (residual (1 / 20) fixtureLengths g0 z) ≤ E)
    (gateDE : d + E < 63 / 4000) :
    (∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤
          (propagate R 82).tubeW R c t) ∧
    ∃ w : ℝ → Coeff,
      (∀ T, 0 ≤ T → Solves (1 / 20) (1 / 50) fixtureLengths (11 / 10 + 9 / 10) (u R.span)
        (fun _ => g0) T w) ∧
      ∀ t, 0 ≤ t → Real.sqrt (energy (w t - z)) ≤ 3 / 4000 / Real.sqrt 30 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 100 (w t - z)) <
          9 / 10 - 249 * (3 / 4000) ∧
        normRho (1 / 50) fixtureLengths (w t) ≤ 11 / 10 + 9 / 10 := by
  obtain ⟨hh, -, hsol, -⟩ := frame_record hF h_defect
  obtain ⟨tube, endE, -⟩ := tube_production_upto hF h_defect h_bounds h_anchors h_decay h_conv
    h_tube h_datum h_start (Uniqueness.solves_of_le le sol) le_rfl support gsupport vsupport hNv
  refine ⟨fun c hc t ht => tube c hc t ht (ht.2.trans (R.curve_cell hh hc).stop), ?_⟩
  have endE := endE rfl
  have s30 : (0 : ℝ) < Real.sqrt 30 := by positivity
  have span0 : 0 ≤ R.span := by simp only [BRecord.span]; positivity
  have hb : R.τ R.cells = R.span := by simp [BRecord.τ, BRecord.span]
  rw [hb] at endE
  have atb := sol.2 R.span ⟨span0, le_rfl⟩
  have radius : (0 : ℝ) ≤ ρ := (by norm_num : (0 : ℝ) ≤ 1 / 50).trans le
  have uX : InX ρ fixtureLengths (u R.span) := sol.1.inX ⟨span0, le_rfl⟩
  have vX : InX ρ fixtureLengths (R.curve R.span) :=
    FiniteSupport.inX ((R.curve_reference hh hsol).finite R.span)
  have zX : InX ρ fixtureLengths z := FiniteSupport.inX hz
  have hentry : ((propagate R 82).d R.cells : ℝ) + 1 / 2500 ≤ 3 / 4000 := by
    have := (Rat.cast_le (K := ℝ)).mpr (by simpa [entryOk] using h_entry)
    push_cast at this
    linarith
  have entrance : Real.sqrt (energy (u R.span - z)) ≤ 3 / 4000 / Real.sqrt 30 := by
    have split : u R.span - z = (u R.span - R.curve R.span) + (R.curve R.span - z) := by abel
    rw [split]
    refine (sqrt_energy_add_le (inE_of_inX radius (uX.sub vX)) (inE_of_inX radius (vX.sub zX))).trans
      ?_
    have : ((propagate R 82).d R.cells : ℝ) / Real.sqrt 30 + 1 / 2500 / Real.sqrt 30 ≤
        3 / 4000 / Real.sqrt 30 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hentry s30.le
    linarith
  have hconv := conversion_spec h_conv100
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num] at hconv
  have conversion : lowConst (1 / 50) fixtureLengths fixtureLattice 100 * (3 / 4000 / Real.sqrt 30) ≤
      249 * (3 / 4000) := by
    have e : lowConst (1 / 50) fixtureLengths fixtureLattice 100 * (3 / 4000 / Real.sqrt 30) =
        lowConst (1 / 50) fixtureLengths fixtureLattice 100 / Real.sqrt 30 * (3 / 4000) := by ring
    rw [e]
    have : lowConst (1 / 50) fixtureLengths fixtureLattice 100 / Real.sqrt 30 ≤ 249 := by
      rw [div_le_iff₀ s30]; push_cast at hconv; exact hconv
    linarith
  have gfinite : InX (1 / 50) fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  have J : tailJ (1 / 20) 100 = 1 / 4 := by unfold tailJ; norm_num
  obtain ⟨w, solves, bounds, -⟩ := CentreTrap.global_trap (nu := 1 / 20) (σ := 1 / 50) (N := 100)
    (α := 7 / 20) (ε := 1 / 4000 / Real.sqrt 30) (δ := 3 / 4000 / Real.sqrt 30) (S := 11 / 10)
    (R := 9 / 10) (x := 249 * (3 / 4000)) (d := d) (E := E) (by norm_num) (by norm_num)
    (by norm_num) (Spectrum.inX_of_le le uX).1 atb.1 atb.2.1 atb.2.2.1 bsupport gfinite greal gmean
    gsolenoidal gsupport zsupport hz szl rz mz coercive (by norm_num) resid centre (by positivity)
    conversion initialTail tail (by norm_num) (by rw [J]; linarith) entrance
    (by rw [show 7 / 20 * (3 / 4000 / Real.sqrt 30) = 21 / 80000 / Real.sqrt 30 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) s30.le)
  exact ⟨w, solves, bounds⟩

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.sqrt_energy_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.sqrt_energy_add_le

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.chain_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.chain_production
