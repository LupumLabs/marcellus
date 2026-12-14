import Navier.Stokes3Analytic.Field
import Navier.Stokes3Analytic.Reference.Residual

/-! Prescribed gradient forcing and the constant pressure gauge. -/

namespace Navier.Stokes3Analytic.PrescribedPressure

open Set Bilinear Pressure Physical Mild Local Momentum Trace

set_option autoImplicit false

private theorem gradCoeff_add (L : Lengths) (p f : Scalar) :
    gradCoeff L (p + f) = gradCoeff L p + gradCoeff L f := by
  funext l
  simp only [gradCoeff, Pi.add_apply, mul_add, add_smul]

private theorem field_add {L : Lengths} {z w : Coeff}
    (finite_z : InX 0 L z) (finite_w : InX 0 L w) (x : Fin 3 → ℝ) :
    field L (z + w) x = field L z x + field L w x := by
  simpa only [← smul_add, ← Pi.add_apply, field] using
    ((field_hasSum le_rfl finite_z x).add (field_hasSum le_rfl finite_w x)).tsum_eq

/-- Summable gradient coefficients give exact addition of reconstructed gradients. -/
theorem pressureGradient_add {L : Lengths} {p f : Scalar} (finite_p : InX 0 L (gradCoeff L p))
    (finite_f : InX 0 L (gradCoeff L f)) (x : Fin 3 → ℝ) :
    pressureGradient L (p + f) x = pressureGradient L p x + pressureGradient L f x := by
  simp only [pressureGradient, gradCoeff_add, field_add finite_p finite_f]

/-- The reconstructed forcing used by the stationary reference is exactly `-ν Δ U`. -/
theorem stationary_forcing_field {nu : ℝ} {L : Lengths} {U : Coeff}
    (second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖U l‖) (t : ℝ) (x : Fin 3 → ℝ) :
    field L (Reference.Residual.forcing nu L U t) x = (-(nu : ℂ)) • laplacian L U x := by
  have lap_finite : InX 0 L (lapCoeff L U) :=
    inX_zero_of_le second fun l => (norm_lapCoeff L U l).le
  have sum := (field_hasSum le_rfl lap_finite x).const_smul (-(nu : ℂ))
  rw [laplacian, ← sum.tsum_eq, field]
  refine tsum_congr fun l => ?_
  simp only [Reference.Residual.forcing, Reference.Residual.diagonal, lapCoeff, smul_smul]
  push_cast
  congr 1
  ring

private theorem convective_gradient_finite {nu δ : ℝ} {L : Lengths}
    {g u : ℝ → Coeff} {D : Mode → ℝ} (viscous : 0 < nu) (summable : Summable D)
    (bound : ∀ s ∈ Ioo 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (finite : InX 0 L (u t)) (solenoidal : Solenoidal L (u t)) :
    InX 0 L (gradCoeff L (pressure L (u t) (u t))) := by
  have second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖u t l‖ :=
    (summable.div_const nu).of_nonneg_of_le (fun l => by positivity) fun l => by
      rw [le_div_iff₀ viscous]
      linarith [bound t ht l, norm_nonneg (g t l), norm_nonneg (B L (u t) (u t) l)]
  exact (convection_eq_B_sub_grad finite (inH_of_second finite second) solenoidal 0).1

/-- Add the prescribed gradient to the forcing and the prescribed potential to the
pressure at an interior time. The total pressure and its derivative series are summable. -/
theorem momentum_balance_prescribed {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {D : Mode → ℝ} (summable : Summable D)
    (bound : ∀ s ∈ Ioo 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (finite : InX 0 L (u t)) (solenoidal : Solenoidal L (u t))
    {f : Scalar} (pressure_f : InS 0 L f) (gradient_f : InX 0 L (gradCoeff L f)) :
    let p := pressure L (u t) (u t) + f
    InS 0 L p ∧ InX 0 L (gradCoeff L p) ∧
      (∀ x j, HasDerivAt (fun s : ℝ => momentumPressure L (u t) f (x + s • Pi.single j 1))
        (pressureGradient L p x j) 0) ∧
      (∀ x, HasDerivAt (fun s => field L (u s) x)
        ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
          pressureGradient L p x + (field L (g t) x + pressureGradient L f x)) t) := by
  have grad := convective_gradient_finite viscous summable bound ht finite solenoidal
  have pres := ((pressure_estimate le_rfl finite finite).2.1).add pressure_f
  have grad_total : InX 0 L (gradCoeff L (pressure L (u t) (u t) + f)) := by
    rw [gradCoeff_add]
    exact grad.add gradient_f
  exact ⟨pres, grad_total, fun x j => hasDerivAt_pressureField pres grad_total x j, fun x => by
    rw [pressureGradient_add grad gradient_f]
    exact (momentum_balance viscous cg cB eu summable bound ht finite solenoidal x).congr_deriv
      (by abel)⟩

/-- At a fixed spatial mean, equality of reconstructed gradients identifies
the full pressure coefficients. -/
theorem pressure_unique_of_same_gauge {L : Lengths} {p q : Scalar} (gauge : p 0 = q 0)
    (finite_p : InX 0 L (gradCoeff L p)) (finite_q : InX 0 L (gradCoeff L q))
    (equal : ∀ x, pressureGradient L p x = pressureGradient L q x) : p = q := by
  have coeff := Field.field_injective finite_p finite_q equal
  funext l
  by_cases zero : l = 0
  · simpa only [zero] using gauge
  have cancel := smul_left_injective ℂ (kappaC_ne_zero L zero) (congrFun coeff l)
  exact mul_left_cancel₀ Complex.I_ne_zero cancel

/-- The full momentum balance fixes the total pressure at the prescribed
zero mode. A zero-mean potential therefore gives the zero-mean representative. -/
theorem pressure_is_physical_prescribed {nu δ : ℝ} {L : Lengths} {u0 : Coeff}
    {g u : ℝ → Coeff} (viscous : 0 < nu)
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {D : Mode → ℝ} (summable : Summable D)
    (bound : ∀ s ∈ Ioo 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (finite : InX 0 L (u t)) (solenoidal : Solenoidal L (u t))
    {f q : Scalar} (pressure_f : InS 0 L f) (gradient_f : InX 0 L (gradCoeff L f))
    (gauge : q 0 = f 0) (gradient_q : InX 0 L (gradCoeff L q)) :
    (∀ x, HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L q x + (field L (g t) x + pressureGradient L f x)) t) ↔
      q = pressure L (u t) (u t) + f := by
  obtain ⟨-, total_finite, -, balance⟩ :=
    momentum_balance_prescribed viscous cg cB eu summable bound ht finite solenoidal
      pressure_f gradient_f
  constructor
  · intro closes
    refine pressure_unique_of_same_gauge (by simpa [pressure_zero] using gauge)
      gradient_q total_finite fun x => ?_
    exact sub_right_inj.mp (add_right_cancel ((closes x).unique (balance x)))
  · rintro rfl
    exact balance

/-- A real constant occupies only the zero Fourier mode. -/
noncomputable def constantPressure (C : ℝ) : Scalar :=
  fun l => if l = 0 then (C : ℂ) else 0

theorem constantPressure_finite (L : Lengths) (C : ℝ) : InS 0 L (constantPressure C) := by
  apply summable_of_hasFiniteSupport
  apply (Set.finite_singleton (0 : Mode)).subset
  intro l nonzero
  by_contra! other
  have ne : l ≠ 0 := fun same => other (Set.mem_singleton_iff.mpr same)
  exact nonzero (by simp [constantPressure, ne])

private theorem wave_zero (L : Lengths) (x : Fin 3 → ℝ) : wave L 0 x = 1 := by
  simp [wave, pairing, kappa_zero, phase]

/-- The shifted pressure field adds exactly the real constant. -/
theorem pressureField_add_constant {L : Lengths} {p : Scalar} (finite : InS 0 L p)
    (C : ℝ) (x : Fin 3 → ℝ) :
    pressureField L (p + constantPressure C) x = pressureField L p x + (C : ℂ) := by
  have one : pressureField L (constantPressure C) x = (C : ℂ) := by
    rw [pressureField, tsum_eq_single 0, wave_zero]
    · simp [constantPressure]
    · intro l other
      simp [constantPressure, other]
  have sum := (pressureField_hasSum finite x).add (pressureField_hasSum (constantPressure_finite L C) x)
  simp only [one, ← mul_add, ← Pi.add_apply] at sum
  exact sum.tsum_eq

/-- The zero-mode shift leaves the full pressure gradient unchanged. -/
theorem pressureGradient_add_constant (L : Lengths) (p : Scalar) (C : ℝ) (x : Fin 3 → ℝ) :
    pressureGradient L (p + constantPressure C) x = pressureGradient L p x := by
  have zero : gradCoeff L (constantPressure C) = 0 := by
    funext l
    by_cases same : l = 0
    · have k0 : kappaC L 0 = 0 := by ext i; simp [kappaC, kappa_zero]
      simp [same, gradCoeff, k0]
    · simp [gradCoeff, constantPressure, same]
  simp only [pressureGradient, gradCoeff_add, zero, add_zero]

private theorem patchIntegral_zero (L : Lengths) (P : Patch) :
    patchIntegral L P 0 = (P.area : ℂ) := by
  simp [patchIntegral, kappa_zero, Trace.segment, phase, Patch.area]

/-- Signed integrated traction changes by `-C * area * n` under a constant pressure shift. -/
theorem traction_gauge_shift {nu : ℝ} {L : Lengths} (P : Patch) (z : Coeff) {p : Scalar}
    (finite : InS 0 L p) (C : ℝ) :
    traction nu L P z (p + constantPressure C) - traction nu L P z p =
      (-((C * P.area : ℝ) : ℂ)) • (P.sign • EuclideanSpace.single P.axis 1) := by
  have split := pressureTraction_sub P (finite.add (constantPressure_finite L C)) finite
  rw [add_sub_cancel_left] at split
  calc
    _ = pressureTraction L P (p + constantPressure C) - pressureTraction L P p := by
      simp only [traction]
      abel
    _ = pressureTraction L P (constantPressure C) := split
    _ = _ := by
      rw [pressureTraction, tsum_eq_single 0]
      · rw [patchIntegral_zero]
        simp only [constantPressure, ↓reduceIte, smul_smul, Complex.ofReal_mul]
        congr 1
        ring
      · intro l other
        simp [constantPressure, other]

/-- The same gauge shift for the integrated Cauchy traction using true derivatives. -/
theorem physical_traction_gauge_shift {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (finite_z : InX 0 L z) (moment : InH 0 L z) (finite_p : InS 0 L p) (C : ℝ) :
    physicalTrue nu L P z (p + constantPressure C) - physicalTrue nu L P z p =
      (-((C * P.area : ℝ) : ℂ)) • (P.sign • EuclideanSpace.single P.axis 1) := by
  rw [traction_eq_physicalTrue P finite_z moment (finite_p.add (constantPressure_finite L C)),
    traction_eq_physicalTrue P finite_z moment finite_p]
  exact traction_gauge_shift P z finite_p C

end Navier.Stokes3Analytic.PrescribedPressure

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.pressureGradient_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.pressureGradient_add

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.stationary_forcing_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.stationary_forcing_field

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.momentum_balance_prescribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.momentum_balance_prescribed

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.pressure_unique_of_same_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.pressure_unique_of_same_gauge

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.pressureField_add_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.pressureField_add_constant

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.pressureGradient_add_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.pressureGradient_add_constant

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.traction_gauge_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.traction_gauge_shift

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.physical_traction_gauge_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.physical_traction_gauge_shift

/-- info: 'Navier.Stokes3Analytic.PrescribedPressure.pressure_is_physical_prescribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.PrescribedPressure.pressure_is_physical_prescribed
