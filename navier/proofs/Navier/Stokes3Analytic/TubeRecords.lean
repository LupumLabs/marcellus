import Navier.Stokes3Analytic.DefectBoundsSound
import Navier.Stokes3Analytic.TubeBarrier

/-! The first-contact barrier of the tube of Theorem M′ over the Bernstein and tube records.

`tube_of_records` is `tube_barrier_energy` around the recorded curve of `R`, with `ν = 1/20`,
`σ = 1/50`, `L = fixtureLengths`, the cells `[c h, (c + 1) h]` and the horizon `C h`. The record
facts come from the native checks: `Reference` and `Cell` from `frame_record`, the energy envelope
`√E(e) ≤ envelope R α D c` from `envelope_of_checkAll` (`ε c = eps_c/√30`, node values `D` under
the step inequality), `S`, `Hb` on every cell from `bounds_spec` and `η = 0` from
`defect_highPart_zero` for `2 N_v ≤ L_c`. Per-cell coercivity, the envelopes `W c` and their
facts (`UpperSlope`, continuity, start, jumps, guard) and the cutoff stay named hypotheses.
`tube_of_records_production` fixes `N_v = 32`, `L_c = 68`, `S = 11/10`, `Hb = 176/5` and the guard
`R_c = 7/500`, where the cutoff and `2 N_v ≤ L_c` are inequalities on these numbers. -/

namespace Navier.Stokes3Analytic.TubeRecords

open Set Bilinear Energy EnergyIdentity Mild Local Gluing Lattice TailBarrier TubeEnergy
  TubeBarrier BernsteinDefect BRecord

/-- The energy envelope on cell `c` from node values `D` and rates `α`:
`ε/α + (D c - ε/α) e^(-α (t - c h))`, `ε = eps_c/√30`. -/
noncomputable def envelope (R : BRecord) (α D : ℕ → ℝ) (c : ℕ) (t : ℝ) : ℝ :=
  (R.epsC c : ℝ) / Real.sqrt 30 / α c +
    (D c - (R.epsC c : ℝ) / Real.sqrt 30 / α c) * Real.exp (-(α c * (t - R.τ c)))

/-- The tube barrier over the records: `A_σ(u - v) < R_c` and `A_σ(Q_(L_c) (u - v)) ≤ W c` on every
cell of the recorded curve `v`. -/
theorem tube_of_records {ρ M Lc Nv d₀ : ℝ} {S Hb : ℚ} {Λ : AddSubgroup Mode} {u0 g0 : Coeff}
    {u : ℝ → Coeff} {α D Rg : ℕ → ℝ} {W : ℕ → ℝ → ℝ} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F S Hb = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0)) (lt : 1 / 50 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported Λ u0) (gsupport : Supported Λ g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported Λ (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ Nv) (hL : 2 * Nv ≤ Lc)
    (coercive : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      Coercive (1 / 20) fixtureLengths Λ (R.curve t) (α c))
    (rate : ∀ c < R.cells, 0 < α c)
    (energyStart : Real.sqrt (energy (u (R.τ 0) - R.curve (R.τ 0))) ≤ D 0)
    (step : ∀ c < R.cells, envelope R α D c (R.τ (c + 1)) ≤ D (c + 1))
    (cut : ∀ c < R.cells, ((S : ℝ) + Rg c) / (2 * (1 / 20)) ≤ Lc)
    (cW : ∀ c < R.cells, ContinuousOn (W c) (Icc (R.τ c) (R.τ (c + 1))))
    (upper : ∀ c < R.cells, UpperSlope (W c) (fun x =>
      -(1 / 20 * Lc ^ 2 - (S : ℝ) * Lc - Hb) * W c x +
        (((S : ℝ) * Lc + Hb) * (lowConst (1 / 50) fixtureLengths Λ Lc * envelope R α D c x) +
          Lc * Rg c ^ 2)) (R.τ c) (R.τ (c + 1)))
    (start : normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths Lc (u (R.τ 0) - R.curve (R.τ 0))) ≤ d₀)
    (init : d₀ ≤ W 0 (R.τ 0))
    (jump : ∀ c, c + 1 < R.cells → W c (R.τ (c + 1)) ≤ W (c + 1) (R.τ (c + 1)))
    (guard : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      lowConst (1 / 50) fixtureLengths Λ Lc * envelope R α D c t + W c t < Rg c) :
    ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < Rg c ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths Lc (u t - R.curve t)) ≤ W c t := by
  obtain ⟨hh, hrow, hsol, hpos⟩ := frame_record hF h_defect
  have radius : (0 : ℝ) < ρ := lt_trans (by norm_num) lt
  have env := (envelope_of_checkAll hF h_defect h_datum radius sol support gsupport vsupport
    coercive rate energyStart step).2
  have gfinite : InX ρ fixtureLengths g0 := by
    rw [h_datum]
    refine FiniteSupport.inX (s := R.s0) fun m hm => ?_
    rw [viscous, show R.control 0 0 m = 0 from R.sfield_finite _ m hm, smul_zero]
  have bounds := bounds_spec hF h_bounds
  exact tube_barrier_energy (S := fun _ => (S : ℝ)) (Hb := fun _ => (Hb : ℝ))
    (η := fun _ _ => 0) (D := envelope R α D) (R := Rg) (by norm_num) (by norm_num) lt gfinite
    sol support gsupport (R.curve_reference hh hsol) (fun c hc => R.curve_cell hh hc)
    (fun c hc x hx => vsupport x ((R.curve_cell hh hc).sub hx)) env
    (fun c hc x hx => (bounds c hc x (Ico_subset_Icc_self hx)).1)
    (fun c hc x hx => (bounds c hc x (Ico_subset_Icc_self hx)).2)
    (fun c hc x hx => by
      rw [R.defect_highPart_zero hh (hsol c hc) hrow hpos hc h_datum hNv hL
        (Ico_subset_Icc_self hx), normRho_zero])
    cut cW (fun c hc => by simpa only [add_zero] using upper c hc) start init jump guard

/-- `tube_of_records` at the production design: `N_v = 32`, `L_c = 68`, `S = 11/10`,
`Hb = 176/5`, `R_c = 7/500`; the cutoff `(S + R_c)/(2 ν) = 557/50 ≤ 68` and `2 N_v = 64 ≤ 68` are
checked on the numbers. -/
theorem tube_of_records_production {ρ M d₀ : ℝ} {Λ : AddSubgroup Mode} {u0 g0 : Coeff}
    {u : ℝ → Coeff} {α D : ℕ → ℝ} {W : ℕ → ℝ → ℝ} {R : BRecord} {F : Frame}
    (hF : buildFrame R = some F) (h_defect : checkAll F = true)
    (h_bounds : checkBounds F (11 / 10) (176 / 5) = true)
    (h_datum : g0 = viscous (1 / 20) fixtureLengths (R.control 0 0)) (lt : 1 / 50 < ρ)
    (sol : Solves (1 / 20) ρ fixtureLengths M u0 (fun _ => g0) R.span u)
    (support : Supported Λ u0) (gsupport : Supported Λ g0)
    (vsupport : ∀ r ∈ Icc 0 R.span, Supported Λ (R.curve r))
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (coercive : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      Coercive (1 / 20) fixtureLengths Λ (R.curve t) (α c))
    (rate : ∀ c < R.cells, 0 < α c)
    (energyStart : Real.sqrt (energy (u (R.τ 0) - R.curve (R.τ 0))) ≤ D 0)
    (step : ∀ c < R.cells, envelope R α D c (R.τ (c + 1)) ≤ D (c + 1))
    (cW : ∀ c < R.cells, ContinuousOn (W c) (Icc (R.τ c) (R.τ (c + 1))))
    (upper : ∀ c < R.cells, UpperSlope (W c) (fun x =>
      -(1 / 20 * 68 ^ 2 - 11 / 10 * 68 - 176 / 5) * W c x +
        ((11 / 10 * 68 + 176 / 5) * (lowConst (1 / 50) fixtureLengths Λ 68 * envelope R α D c x) +
          68 * (7 / 500) ^ 2)) (R.τ c) (R.τ (c + 1)))
    (start : normRho (1 / 50) fixtureLengths
      (highPart fixtureLengths 68 (u (R.τ 0) - R.curve (R.τ 0))) ≤ d₀)
    (init : d₀ ≤ W 0 (R.τ 0))
    (jump : ∀ c, c + 1 < R.cells → W c (R.τ (c + 1)) ≤ W (c + 1) (R.τ (c + 1)))
    (guard : ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      lowConst (1 / 50) fixtureLengths Λ 68 * envelope R α D c t + W c t < 7 / 500) :
    ∀ c < R.cells, ∀ t ∈ Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (u t - R.curve t) < 7 / 500 ∧
        normRho (1 / 50) fixtureLengths (highPart fixtureLengths 68 (u t - R.curve t)) ≤ W c t :=
  tube_of_records (Rg := fun _ => 7 / 500) (Nv := 32) (Lc := 68) hF h_defect h_bounds h_datum lt
    sol support gsupport vsupport hNv (by norm_num) coercive rate energyStart step
    (fun _ _ => by norm_num) cW (fun c hc => by simpa using upper c hc) start init jump guard

end Navier.Stokes3Analytic.TubeRecords

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TubeRecords.tube_of_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeRecords.tube_of_records

/-- info: 'Navier.Stokes3Analytic.TubeRecords.tube_of_records_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeRecords.tube_of_records_production
