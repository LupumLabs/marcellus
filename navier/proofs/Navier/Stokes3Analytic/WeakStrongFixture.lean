import Navier.Stokes3Analytic.WeakStrong
import Navier.Stokes3Analytic.FixtureCertified

/-! The certified solution as the unique weak solution in the coefficient energy class.

`coeffEnergySolution_of_solves`: a `Solves` path at a positive radius `ρ` with a constant forcing
`g0` in `X_ρ` belongs to `CoeffEnergySolution` with its datum and `g0`, so the class is not
vacuous. Its Wiener norm is at most its ball radius (`wiener_of_solves`), so `unique_weak` applies
with that path as `u` (`solves_unique_weak`). `fixture_certified_unique_weak` reads the solution of
`fixture_certified` (datum `fixtureU`, forcing `ν A fixtureU`, ball `2` at radius `1/50`) as a
member of the class on every `[0, T]` and the only one with that datum and forcing, under the
hypotheses of `fixture_certified` (`hF` and its twelve record verdicts), unchanged. With `M = 2` and
`ν = 1/20` the coefficient `M² / (2 ν)` of `relative_energy_le` is `40` per second
(`fixture_gronwall_rate`).

The class is the energy-from-zero coefficient class and contains complex coefficient paths. The
correspondence of its real paths, for a mean-zero datum and forcing, with real distributional
Leray-Hopf solutions on the torus that satisfy the energy inequality from zero is the Fourier
equivalence of the RQ207 report, cited and not formalised here. -/

namespace Navier.Stokes3Analytic.WeakStrong

open Set Filter Topology MeasureTheory Bilinear Energy EnergyIdentity Mild Local Gluing
open scoped ENNReal

/-! ### The strong side -/

/-- The energy of a class field is at most the square of its weighted norm. -/
theorem energy_le_normRho_sq {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L z) : energy z ≤ normRho ρ L z ^ 2 := by
  have each : ∀ l, ‖z l‖ ^ 2 ≤ normRho ρ L z * (weight ρ L l * ‖z l‖) := fun l => by
    rw [sq]
    exact mul_le_mul (norm_le_normRho radius finite l)
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)) (norm_nonneg _)
      (normRho_nonneg ρ L z)
  calc energy z ≤ ∑' l, normRho ρ L z * (weight ρ L l * ‖z l‖) :=
        (inE_of_inX radius finite).tsum_le_tsum each (finite.mul_left _)
    _ = normRho ρ L z ^ 2 := by rw [tsum_mul_left, sq]; rfl

/-- The Wiener norm of a class field is at most its weighted norm. -/
theorem wiener_le_normRho {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L z) :
    (Summable fun l => ‖z l‖) ∧ ∑' l, ‖z l‖ ≤ normRho ρ L z := by
  have s := summable_norm_of_inX radius finite
  exact ⟨s, s.tsum_le_tsum (fun l => le_mul_of_one_le_left (norm_nonneg _)
    (one_le_weight radius L l)) finite⟩

/-- A `Solves` path has Wiener norm at most its ball radius at every time of `[0, T]`. -/
theorem wiener_of_solves {nu ρ M T : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (radius : 0 ≤ ρ) (sol : Solves nu ρ L M u0 g T u) :
    ∀ t ∈ Icc 0 T, (Summable fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M := fun t ht =>
  let b := wiener_le_normRho radius (sol.1.inX ht)
  ⟨b.1, b.2.trans (sol.2 t ht).2.2.2.1⟩

/-- A `Solves` path at a positive radius with constant forcing `g0` in `X_ρ` is a weak solution
in the coefficient energy class with the same datum and forcing: the mode equation is the
fundamental theorem of calculus for `Momentum.coeff_momentum`, the energy inequality is
`EnergyIdentity.energy_identity_forced` (an equality), and the dissipation is finite because
`|kappa l|² ‖u r l‖²` has a summable bound uniform on `[0, T]`. -/
theorem coeffEnergySolution_of_solves {nu ρ M T : ℝ} {L : Lengths} {u0 g0 : Coeff}
    {u : ℝ → Coeff} (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) : CoeffEnergySolution nu L T u0 g0 u := by
  obtain ⟨Mu, adm⟩ := Error.exists_admissible radius.le sol.1 fun r hr => (sol.2 r hr).2.2.1
  obtain ⟨C, D, hD, hDb⟩ := shift_majorant (z := 0) radius gfinite
    (summable_of_ne_finset_zero (s := ∅) fun l _ => by simp) (by simp) sol
  have cu := PathIn.continuousOn_coeff sol.1
  have enst : ∀ r ∈ Icc 0 T, ∀ l, ‖kappa L l‖ ^ 2 * ‖u r l‖ ^ 2 ≤ D l * C := fun r hr l => by
    obtain ⟨h1, -, h3, -⟩ := hDb r hr l
    simp only [Pi.zero_apply, sub_zero] at h1 h3
    have D0 : 0 ≤ D l := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h3
    rw [sq (‖u r l‖), ← mul_assoc]
    exact mul_le_mul h3 h1 (norm_nonneg _) D0
  have inD : ∀ r ∈ Icc 0 T, InD L (u r) := fun r hr =>
    (hD.mul_right C).of_nonneg_of_le (fun _ => by positivity) (enst r hr)
  have enst_le : ∀ r ∈ Icc 0 T, enstrophy L (u r) ≤ ∑' l, D l * C := fun r hr =>
    (inD r hr).tsum_le_tsum (enst r hr) (hD.mul_right C)
  have cont : ContinuousOn (fun r => enstrophy L (u r)) (Icc 0 T) :=
    continuousOn_tsum_of_bound (fun l => continuousOn_const.mul ((cu l).norm.pow 2))
      (hD.mul_right C) fun l r hr => by
        rw [abs_of_nonneg (by positivity)]
        exact enst r hr l
  have modeDiss_eq' : ∀ r ∈ Icc 0 T, modeDiss L (u r) = ENNReal.ofReal (enstrophy L (u r)) :=
    fun r hr => modeDiss_eq (inD r hr)
  have diss_eq : ∀ t ∈ Icc 0 T, diss L u t = ENNReal.ofReal (∫ r in Ioc 0 t, enstrophy L (u r)) :=
    fun t ht => by
      rw [diss, setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
        modeDiss_eq' r ⟨hr.1.le, hr.2.trans ht.2⟩]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((cont.mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ =>
          tsum_nonneg fun _ => by positivity)).symm
  have hT : ∀ t ∈ Icc 0 T, 0 ≤ T := fun t ht => ht.1.trans ht.2
  have start : ∀ t ∈ Icc 0 T, u 0 = u0 := fun t ht => by
    rw [(sol.2 0 ⟨le_rfl, hT t ht⟩).2.2.2.2, mild_zero]
  refine ⟨cu, fun t ht => inE_of_inX radius.le (sol.1.inX ht), ⟨M ^ 2, fun t ht => ?_⟩,
    fun t ht => (sol.2 t ht).2.2.1, ?_, fun l t ht => ?_, fun t ht => ?_⟩
  · have b := (sol.2 t ht).2.2.2.1
    exact (energy_le_normRho_sq radius.le (sol.1.inX ht)).trans
      (pow_le_pow_left₀ (normRho_nonneg _ _ _) b 2)
  · rcases lt_or_ge T 0 with neg | nonneg
    · rw [diss, Ioc_eq_empty (not_lt.mpr neg.le), Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
    · rw [diss_eq T ⟨nonneg, le_rfl⟩]
      exact ENNReal.ofReal_ne_top
  · have eu : ∀ s ∈ Icc 0 T, u s = mild nu L u0 (fun _ => g0) u s := fun s hs =>
      (sol.2 s hs).2.2.2.2
    have deriv : ∀ x ∈ Ioo 0 t, HasDerivAt (fun s => u s l)
        (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u x l - B L (u x) (u x) l + g0 l) x :=
      fun x hx => (Momentum.coeff_momentum (g := fun _ => g0) (fun _ => continuousOn_const)
        adm.continuousOn_B eu ⟨hx.1, hx.2.trans_le ht.2⟩ l).congr_deriv (by abel)
    have integrand : ContinuousOn (fun x => ((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u x l -
        B L (u x) (u x) l + g0 l) (Icc 0 t) :=
      ((((cu l).const_smul _).sub (adm.continuousOn_B l)).add continuousOn_const).mono
        (Icc_subset_Icc le_rfl ht.2)
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((cu l).mono (Icc_subset_Icc le_rfl ht.2)) deriv
      (integrand.intervalIntegrable_of_Icc ht.1)
    rw [ftc, start t ht]
    abel
  · have identity := energy_identity_forced radius gfinite sol le_rfl ht.1 ht.2
    rw [start t ht] at identity
    have nonneg : 0 ≤ ∫ r in Ioc 0 t, enstrophy L (u r) :=
      integral_nonneg fun r => tsum_nonneg fun _ => by positivity
    rw [diss_eq t ht, ENNReal.toReal_ofReal nonneg, ← intervalIntegral.integral_of_le ht.1]
    exact identity.le

/-- Weak-strong uniqueness against a `Solves` path: for `0 < ν`, `0 < ρ` and a constant forcing
`g0` in `X_ρ`, every weak solution in the coefficient energy class on `[0, T]` with datum `u0` and
forcing `g0` equals the `Solves` path at every `t ∈ [0, T]`. -/
theorem solves_unique_weak {nu ρ M T : ℝ} {L : Lengths} {u0 g0 : Coeff} {u w : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 < ρ) (gfinite : InX ρ L g0)
    (sol : Solves nu ρ L M u0 (fun _ => g0) T u) (hw : CoeffEnergySolution nu L T u0 g0 w) :
    ∀ t ∈ Icc 0 T, w t = u t :=
  unique_weak viscous (inE_of_inX radius.le gfinite) (coeffEnergySolution_of_solves radius
    gfinite sol) hw (fun t ht => (sol.2 t ht).1) (wiener_of_solves radius.le sol)

/-! ### The fixture -/

open BernsteinDefect Lattice TailBarrier TubeEnergy TubeRecords TubeBarrier TubeExact SchurSparse
  BRecord FixtureGlobal SpaceShift

theorem finiteSupport_add {s t : Finset Mode} {z z' : Coeff} (hz : FiniteSupport s z)
    (hz' : FiniteSupport t z') : FiniteSupport (s ∪ t) (z + z') := fun m hm => by
  rw [Finset.mem_union, not_or] at hm
  simp [hz m hm.1, hz' m hm.2]

theorem finiteSupport_single (m0 : Mode) (y : EuclideanSpace ℂ (Fin 3)) :
    FiniteSupport {m0} (EnergyBasis.single m0 y) := fun m hm => by
  rw [Finset.mem_singleton] at hm
  simp [EnergyBasis.single, hm]

theorem finiteSupport_sineMode (k : Mode) (v : Fin 3 → ℚ) (φ : ℝ) :
    FiniteSupport ({k} ∪ {-k}) (sineMode k v φ) :=
  finiteSupport_add (finiteSupport_single _ _) (finiteSupport_single _ _)

/-- The projected forcing `ν A fixtureU` of the fixture is finitely supported, hence in every
`X_ρ`. -/
theorem fixture_forcing_inX (ρ : ℝ) :
    InX ρ fixtureLengths (viscous (1 / 20) fixtureLengths fixtureU) := by
  have hU := finiteSupport_add (finiteSupport_add (finiteSupport_sineMode ![1, 1, 1]
    ![1 / 10, -3 / 10, 1 / 4] (1 / 7)) (finiteSupport_sineMode ![1, -1, 2]
    ![1 / 20, 9 / 40, 1 / 8] (2 / 9))) (finiteSupport_sineMode ![2, 1, -1]
    ![1 / 25, -3 / 50, 1 / 10] (3 / 11))
  obtain ⟨S, hS⟩ : ∃ S, FiniteSupport S fixtureU := ⟨_, hU⟩
  refine EnergyIdentity.FiniteSupport.inX (s := S) fun m hm => ?_
  rw [viscous, show fixtureU m = 0 from hS m hm, smul_zero]

/-- The Gronwall coefficient `M² / (2 ν)` of `relative_energy_le` at the fixture, `M = 2` and
`ν = 1/20`, in inverse seconds. -/
theorem fixture_gronwall_rate : (2 : ℝ) ^ 2 / (2 * (1 / 20)) = 40 := by norm_num

/-- The certified solution of the fixture is the unique weak solution in the coefficient energy
class: under the hypotheses of `fixture_certified` (`hF` and its twelve record verdicts) there is
`u` that solves from the physical datum `fixtureU` with the forcing `ν A fixtureU` on every
`[0, T]` in the ball `2` at radius `1/50`, belongs to the coefficient energy class on every
`[0, T]`, and equals at every `t ∈ [0, T]` every weak solution `w` in that class on `[0, T]` with
the same datum and forcing. -/
theorem fixture_certified_unique_weak {R : BRecord} {F : Frame}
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
      (∀ T, 0 ≤ T → CoeffEnergySolution (1 / 20) fixtureLengths T fixtureU
        (viscous (1 / 20) fixtureLengths fixtureU) u) ∧
      ∀ T, 0 ≤ T → ∀ w, CoeffEnergySolution (1 / 20) fixtureLengths T fixtureU
        (viscous (1 / 20) fixtureLengths fixtureU) w → ∀ t ∈ Icc 0 T, w t = u t := by
  obtain ⟨u, sol, -, -, -⟩ := fixture_certified hF h_defect h_bounds h_anchors h_decay h_conv
    h_tube h_conv100 h_entry h_rows h_resid h_cos h_sin
  refine ⟨u, sol, fun T hT => coeffEnergySolution_of_solves (by norm_num)
    (fixture_forcing_inX _) (sol T hT), fun T hT w hw => ?_⟩
  exact solves_unique_weak (by norm_num) (by norm_num) (fixture_forcing_inX _) (sol T hT) hw

end Navier.Stokes3Analytic.WeakStrong

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.WeakStrong.energy_le_normRho_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.energy_le_normRho_sq

/-- info: 'Navier.Stokes3Analytic.WeakStrong.wiener_le_normRho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.wiener_le_normRho

/-- info: 'Navier.Stokes3Analytic.WeakStrong.wiener_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.wiener_of_solves

/-- info: 'Navier.Stokes3Analytic.WeakStrong.coeffEnergySolution_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.coeffEnergySolution_of_solves

/-- info: 'Navier.Stokes3Analytic.WeakStrong.solves_unique_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.solves_unique_weak

/-- info: 'Navier.Stokes3Analytic.WeakStrong.finiteSupport_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.finiteSupport_add

/-- info: 'Navier.Stokes3Analytic.WeakStrong.finiteSupport_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.finiteSupport_single

/-- info: 'Navier.Stokes3Analytic.WeakStrong.finiteSupport_sineMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.finiteSupport_sineMode

/-- info: 'Navier.Stokes3Analytic.WeakStrong.fixture_forcing_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.fixture_forcing_inX

/-- info: 'Navier.Stokes3Analytic.WeakStrong.fixture_gronwall_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.fixture_gronwall_rate

/-- info: 'Navier.Stokes3Analytic.WeakStrong.fixture_certified_unique_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.fixture_certified_unique_weak
