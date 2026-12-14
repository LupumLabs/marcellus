import Navier.Stokes3Analytic.Physical
import Navier.Stokes3Analytic.Local

/-! Reality of the pressure, the reconstructed fields and the traction.

Conjugate symmetry `c (-l) = conj (c l)` of the coefficients of a mode sum makes the sum real:
conjugation commutes with `tsum` and the reindexing `l ↦ -l` is a bijection, so no summability
is needed for scalar sums (`tsum_conj_symm`). The mode `e^{i kappa l · x}` and the patch
integral are conjugate symmetric since `kappa (-l) = -kappa l`, so the reconstructed velocity,
its termwise gradient, the reconstructed pressure and the traction coefficients are real for
real coefficients. The pressure of a real pair is real: the pair sum reindexes under `m ↦ -m`
and the two sign flips of `kappa (-l) · conj v = -conj (kappa l · v)` cancel. A real traction
has the Euclidean norm of its real part. -/

namespace Navier.Stokes3Analytic.Reality

open MeasureTheory Trace Pressure Bilinear Physical

/-- Coefficients of a real scalar field: `p (-l) = conj (p l)`. -/
def IsRealScalar (p : Scalar) : Prop := ∀ l, p (-l) = starRingEnd ℂ (p l)

/-- A conjugate symmetric scalar mode sum is fixed by conjugation. -/
theorem tsum_conj_symm {f : Mode → ℂ} (symmetric : ∀ l, f (-l) = starRingEnd ℂ (f l)) :
    starRingEnd ℂ (∑' l, f l) = ∑' l, f l := by
  rw [Complex.conj_tsum, ← (Equiv.neg Mode).tsum_eq f]
  exact tsum_congr fun l => (symmetric l).symm

theorem tsum_im_eq_zero {f : Mode → ℂ} (symmetric : ∀ l, f (-l) = starRingEnd ℂ (f l)) :
    (∑' l, f l).im = 0 :=
  Complex.conj_eq_iff_im.mp (tsum_conj_symm symmetric)

/-! ### The pressure -/

theorem pair_neg_conj {L : Lengths} {a b : Coeff} (real_a : IsReal a) (real_b : IsReal b)
    (l m : Mode) : pair L a b (-l) (-m) = starRingEnd ℂ (pair L a b l m) := by
  have index : -l - -m = -(l - m) := by abel
  have conjugate : ∀ j, a (-l - -m) j = starRingEnd ℂ (a (l - m) j) := fun j => by
    rw [index]
    exact real_a (l - m) j
  rw [pair, pair, dot_neg_conj conjugate, dot_neg_conj (real_b m), map_mul]
  ring

/-- The pressure of a real pair is real. -/
theorem pressure_isReal {L : Lengths} {a b : Coeff} (real_a : IsReal a) (real_b : IsReal b) :
    IsRealScalar (pressure L a b) := fun l => by
  have sum : ∑' m, pair L a b (-l) m = starRingEnd ℂ (∑' m, pair L a b l m) := by
    rw [Complex.conj_tsum, ← (Equiv.neg Mode).tsum_eq (pair L a b (-l))]
    exact tsum_congr fun m => pair_neg_conj real_a real_b l m
  rw [pressure, pressure, sum, kappa_neg, norm_neg, map_div₀, map_neg, Complex.conj_ofReal]

theorem IsRealScalar.add {p q : Scalar} (hp : IsRealScalar p) (hq : IsRealScalar q) :
    IsRealScalar (p + q) := fun l => by simp only [Pi.add_apply, hp l, hq l, map_add]

/-- The momentum pressure coefficients `pressure u u + f` are real for real `u` and `f`. -/
theorem momentum_isReal {L : Lengths} {u : Coeff} {f : Scalar} (real_u : IsReal u)
    (real_f : IsRealScalar f) : IsRealScalar (pressure L u u + f) :=
  (pressure_isReal real_u real_u).add real_f

/-! ### Reconstructed fields -/

theorem wave_neg (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) :
    wave L (-l) x = starRingEnd ℂ (wave L l x) := by
  simp only [wave, phase, pairing, kappa_neg, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    mul_neg]

/-- The reconstructed velocity of real coefficients with finite `A0` is real. -/
theorem field_real {L : Lengths} {z : Coeff} (real : IsReal z) (finite : InX 0 L z)
    (x : Fin 3 → ℝ) (i : Fin 3) : (field L z x i).im = 0 := by
  rw [field, tsum_coordinate (field_hasSum le_rfl finite x).summable]
  exact tsum_im_eq_zero fun l => by
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, wave_neg, real l i, map_mul]

/-- The reconstructed scalar of real coefficients is real. -/
theorem pressureField_real {L : Lengths} {p : Scalar} (real : IsRealScalar p) (x : Fin 3 → ℝ) :
    (pressureField L p x).im = 0 :=
  tsum_im_eq_zero fun l => by rw [wave_neg, real l, map_mul]

/-- The momentum pressure of real `u` and real `f` is real. -/
theorem momentumPressure_real {L : Lengths} {u : Coeff} {f : Scalar} (real_u : IsReal u)
    (real_f : IsRealScalar f) (x : Fin 3 → ℝ) : (momentumPressure L u f x).im = 0 :=
  pressureField_real (momentum_isReal real_u real_f) x

/-- The termwise gradient of a real field with finite first moment is real. -/
theorem gradient_real {L : Lengths} {z : Coeff} (real : IsReal z) (moment : InH 0 L z)
    (j : Fin 3) (x : Fin 3 → ℝ) (i : Fin 3) : (gradient L z j x i).im = 0 := by
  rw [gradient, tsum_coordinate (gradient_hasSum moment j x).summable]
  exact tsum_im_eq_zero fun l => by
    simp only [PiLp.smul_apply, smul_eq_mul, wave_neg, real l i, kappa_neg, PiLp.neg_apply,
      Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring

/-- The true derivatives of a real field with `A0` and the first moment finite are real. -/
theorem fderiv_field_real {L : Lengths} {z : Coeff} (real : IsReal z) (finite : InX 0 L z)
    (moment : InH 0 L z) (j : Fin 3) (x : Fin 3 → ℝ) (i : Fin 3) :
    (fderiv ℝ (field L z) x (Pi.single j 1) i).im = 0 := by
  rw [gradient_eq_fderiv finite moment]
  exact gradient_real real moment j x i

/-! ### The traction -/

theorem sign_conj (P : Patch) : starRingEnd ℂ P.sign = P.sign := by
  unfold Patch.sign
  split_ifs <;> simp

theorem single_conj (a i : Fin 3) :
    starRingEnd ℂ (EuclideanSpace.single a (1 : ℂ) i) = EuclideanSpace.single a (1 : ℂ) i := by
  rw [EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> simp

theorem patchIntegral_neg (L : Lengths) (P : Patch) (l : Mode) :
    patchIntegral L P (-l) = starRingEnd ℂ (patchIntegral L P l) := by
  rw [← patchIntegral_eq, ← patchIntegral_eq, ← integral_conj]
  simp only [wave_neg]

theorem coefficient_neg {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (real_z : IsReal z) (real_p : IsRealScalar p) (l : Mode) (i : Fin 3) :
    coefficient nu L P z p (-l) i = starRingEnd ℂ (coefficient nu L P z p l i) := by
  simp only [coefficient, Trace.shear, kappaC, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
    smul_eq_mul, map_mul, map_sub, map_add, real_z l, real_p l, kappa_neg, PiLp.neg_apply,
    Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, sign_conj, single_conj]
  ring

/-- The Fourier traction of real coefficients with `InH 0` velocity and `InS 0` pressure is
real in every coordinate. -/
theorem traction_real {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (real_z : IsReal z) (real_p : IsRealScalar p) (moment : InH 0 L z) (finite : InS 0 L p)
    (i : Fin 3) : (traction nu L P z p i).im = 0 := by
  rw [← (traction_hasSum P moment finite).tsum_eq,
    tsum_coordinate (traction_hasSum P moment finite).summable]
  exact tsum_im_eq_zero fun l => by
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, patchIntegral_neg,
      coefficient_neg P real_z real_p, map_mul]

/-- The real part of a complex vector. -/
noncomputable def re (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (v i).re

/-- A vector with real coordinates has the Euclidean norm of its real part. -/
theorem norm_eq_norm_re {v : EuclideanSpace ℂ (Fin 3)} (real : ∀ i, (v i).im = 0) :
    ‖v‖ = ‖re v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    real i, mul_zero, add_zero, sq]

/-- The traction norm is the physical Euclidean norm of the real traction. -/
theorem norm_traction_eq {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (real_z : IsReal z) (real_p : IsRealScalar p) (moment : InH 0 L z) (finite : InS 0 L p) :
    ‖traction nu L P z p‖ = ‖re (traction nu L P z p)‖ :=
  norm_eq_norm_re (traction_real P real_z real_p moment finite)

/-- The patch integral of the stress of real fields is real. -/
theorem physical_real {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (real_z : IsReal z) (real_p : IsRealScalar p) (moment : InH 0 L z) (finite : InS 0 L p)
    (i : Fin 3) : (physical nu L P z p i).im = 0 := by
  rw [traction_eq_physical P moment finite]
  exact traction_real P real_z real_p moment finite i

/-- `physical_real` for the stress built from `fderiv`. -/
theorem physicalTrue_real {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (real_z : IsReal z) (real_p : IsRealScalar p) (finite_z : InX 0 L z) (moment : InH 0 L z)
    (finite : InS 0 L p) (i : Fin 3) : (physicalTrue nu L P z p i).im = 0 := by
  rw [traction_eq_physicalTrue P finite_z moment finite]
  exact traction_real P real_z real_p moment finite i

/-- `norm_traction_eq` for `physicalTrue` with the momentum pressure `pressure u u + f`. -/
theorem norm_physicalTrue_momentum {nu : ℝ} {L : Lengths} (P : Patch) {u : Coeff} {f : Scalar}
    (real_u : IsReal u) (real_f : IsRealScalar f) (finite_u : InX 0 L u) (moment : InH 0 L u)
    (forcing : InS 0 L f) :
    ‖physicalTrue nu L P u (pressure L u u + f)‖ =
      ‖re (physicalTrue nu L P u (pressure L u u + f))‖ :=
  norm_eq_norm_re (physicalTrue_real P real_u (momentum_isReal real_u real_f) finite_u moment
    ((pressure_estimate le_rfl finite_u finite_u).2.1.add forcing))

/-! ### The mild map -/

/-- The mild image of an admissible real path is real on `[0, δ]` (`Problem.mild_facts`). -/
theorem mild_isReal (p : Local.Problem) {u : ℝ → Coeff}
    (adm : Mild.Admissible p.ρ p.L p.δ p.M p.M u u) (real : ∀ s ∈ Set.Icc 0 p.δ, IsReal (u s))
    {t : ℝ} (ht : t ∈ Set.Icc 0 p.δ) : IsReal (Local.mild p.nu p.L p.u0 p.g u t) :=
  ((p.mild_facts adm real).2 t ht).2.1

end Navier.Stokes3Analytic.Reality

/-- info: 'Navier.Stokes3Analytic.Reality.tsum_conj_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.tsum_conj_symm

/-- info: 'Navier.Stokes3Analytic.Reality.tsum_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.tsum_im_eq_zero

/-- info: 'Navier.Stokes3Analytic.Reality.pair_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.pair_neg_conj

/-- info: 'Navier.Stokes3Analytic.Reality.pressure_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.pressure_isReal

/-- info: 'Navier.Stokes3Analytic.Reality.IsRealScalar.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.IsRealScalar.add

/-- info: 'Navier.Stokes3Analytic.Reality.momentum_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.momentum_isReal

/-- info: 'Navier.Stokes3Analytic.Reality.wave_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.wave_neg

/-- info: 'Navier.Stokes3Analytic.Reality.field_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.field_real

/-- info: 'Navier.Stokes3Analytic.Reality.pressureField_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.pressureField_real

/-- info: 'Navier.Stokes3Analytic.Reality.momentumPressure_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.momentumPressure_real

/-- info: 'Navier.Stokes3Analytic.Reality.gradient_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.gradient_real

/-- info: 'Navier.Stokes3Analytic.Reality.fderiv_field_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.fderiv_field_real

/-- info: 'Navier.Stokes3Analytic.Reality.sign_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.sign_conj

/-- info: 'Navier.Stokes3Analytic.Reality.single_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.single_conj

/-- info: 'Navier.Stokes3Analytic.Reality.patchIntegral_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.patchIntegral_neg

/-- info: 'Navier.Stokes3Analytic.Reality.coefficient_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.coefficient_neg

/-- info: 'Navier.Stokes3Analytic.Reality.traction_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.traction_real

/-- info: 'Navier.Stokes3Analytic.Reality.norm_eq_norm_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.norm_eq_norm_re

/-- info: 'Navier.Stokes3Analytic.Reality.norm_traction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.norm_traction_eq

/-- info: 'Navier.Stokes3Analytic.Reality.physical_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.physical_real

/-- info: 'Navier.Stokes3Analytic.Reality.physicalTrue_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.physicalTrue_real

/-- info: 'Navier.Stokes3Analytic.Reality.norm_physicalTrue_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.norm_physicalTrue_momentum

/-- info: 'Navier.Stokes3Analytic.Reality.mild_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reality.mild_isReal
