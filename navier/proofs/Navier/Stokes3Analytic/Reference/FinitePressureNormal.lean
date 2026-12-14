import Navier.Stokes3Analytic.EnergyBasis
import Navier.Stokes3Analytic.Physical
import Navier.Stokes3Analytic.Observation.HeatRowPhase
import Navier.Stokes3Analytic.Reality
import Navier.Stokes3Analytic.Reference.Residual

/-! Exact pressure convolution and oriented normal traction on finite carriers. -/

namespace Navier.Stokes3Analytic.Reference.FinitePressureNormal

open Bilinear Pressure Trace FinitePath

/-- The pressure sum is finite when the second operand vanishes outside `R`. -/
theorem pressure_eq_sum {R : Finset Mode} {a b : Coeff} (right : OnCarrier R b)
    (L : Lengths) (l : Mode) :
    pressure L a b l = -(∑ m ∈ R, pair L a b l m) / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) := by
  unfold pressure
  rw [tsum_eq_sum]
  intro m outside
  simp [pair, right m outside, dot]

/-- Every nonzero pressure coefficient is in the full signed convolution output. -/
theorem pressure_supported {S R : Finset Mode} {a b : Coeff}
    (left : OnCarrier S a) (right : OnCarrier R b) (L : Lengths) {l : Mode}
    (outside : l ∉ Residual.sumCarrier S R) : pressure L a b l = 0 := by
  have off (m : Mode) (hm : m ∈ R) : l - m ∉ S := by
    intro inside
    exact outside (Finset.mem_image.mpr ⟨(l - m, m), Finset.mem_product.mpr ⟨inside, hm⟩, by simp⟩)
  rw [pressure_eq_sum right]
  have zero : (∑ m ∈ R, pair L a b l m) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    simp [pair, left _ (off m hm), dot]
  rw [zero, neg_zero, zero_div]

/-- For sine amplitudes, the two imaginary factors cancel the minus in the
pressure formula. The mean uses the same zero convention as `pressure`. -/
theorem pressure_eq_sine_sum {R : Finset Mode} {z : Coeff}
    (finite : OnCarrier R z) (b : Mode → Fin 3 → ℝ)
    (sine : ∀ l i, z l i = Complex.I * (b l i : ℂ)) (L : Lengths) (l : Mode) :
    pressure L z z l = ((∑ m ∈ R,
      (∑ i, kappa L l i * b (l - m) i) * (∑ i, kappa L l i * b m i)) /
        ‖kappa L l‖ ^ 2 : ℝ) := by
  have dot_eq (m : Mode) : dot L l (z m) =
      Complex.I * ((∑ i, kappa L l i * b m i : ℝ) : ℂ) := by
    simp only [dot, sine, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [pressure_eq_sum finite]
  have sum_eq : ∑ m ∈ R, pair L z z l m = -((∑ m ∈ R,
      (∑ i, kappa L l i * b (l - m) i) * (∑ i, kappa L l i * b m i) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [pair, dot_eq, dot_eq]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    linear_combination
      ((∑ i, ↑(kappa L l i) * ↑(b (l - m) i)) * (∑ i, ↑(kappa L l i) * ↑(b m i))) *
        Complex.I_sq
  rw [sum_eq, neg_neg, Complex.ofReal_div]

/-- The common frequency scale cancels before the real pressure fold. -/
theorem pressure_eq_integer_wave_sum {L : Lengths} {D : ℕ} {c : Fin 3 → ℤ}
    (scaled : EnergyBasis.Scaled L D c) {R : Finset Mode} {z : Coeff}
    (finite : OnCarrier R z) (b : Mode → Fin 3 → ℝ)
    (sine : ∀ l i, z l i = Complex.I * (b l i : ℂ)) (l : Mode) :
    pressure L z z l = ((∑ m ∈ R,
      (∑ i, (EnergyBasis.wave c l i : ℝ) * b (l - m) i) *
        (∑ i, (EnergyBasis.wave c l i : ℝ) * b m i)) /
          (EnergyBasis.normSq (EnergyBasis.wave c l) : ℝ) : ℝ) := by
  have dot_scale (m : Mode) : (∑ i, kappa L l i * b m i) = (Real.pi / D) *
      ∑ i, (EnergyBasis.wave c l i : ℝ) * b m i := by
    simp only [EnergyBasis.kappa_eq scaled, Finset.mul_sum, mul_assoc]
  have factor (x y : ℝ) : (Real.pi / D * x) * (Real.pi / D * y) = (Real.pi / D) ^ 2 * (x * y) := by ring
  have nonzero : (Real.pi / D) ^ 2 ≠ (0 : ℝ) := by have := scaled.1; positivity
  rw [pressure_eq_sine_sum finite b sine, EnergyBasis.norm_kappa_sq scaled]
  simp_rw [dot_scale, factor, ← Finset.mul_sum, mul_div_mul_left _ _ nonzero]

/-- Use the same spans and orientation as true Cauchy traction. All three signed
contributions share one carrier that includes the prescribed potential. -/
theorem physical_normal_eq_sum {S F : Finset Mode} {z : Coeff} {f : Scalar}
    (velocity : OnCarrier S z) (forcing : ∀ l ∉ F, f l = 0)
    (nu : ℝ) (L : Lengths) (P : Patch) :
    (Physical.physicalTrue nu L P z (pressure L z z + f)) P.axis =
      ∑ l ∈ S ∪ Residual.sumCarrier S S ∪ F,
        (patchIntegral L P l • Physical.coefficient nu L P z (pressure L z z + f) l) P.axis := by
  have finite_f : InS 0 L f :=
    (hasSum_sum_of_ne_finset_zero (s := F) fun l outside => by simp [forcing l outside]).summable
  have finite_z := FinitePath.inX velocity 0 L
  have first := FinitePath.inH velocity 0 L
  have finite_p : InS 0 L (pressure L z z + f) :=
    (pressure_estimate le_rfl finite_z finite_z).2.1.add finite_f
  rw [Physical.traction_eq_physicalTrue P finite_z first finite_p]
  have sum_traction : HasSum
      (fun l => (patchIntegral L P l • Physical.coefficient nu L P z (pressure L z z + f) l) P.axis)
      (traction nu L P z (pressure L z z + f) P.axis) :=
    (EuclideanSpace.proj P.axis).hasSum (Physical.traction_hasSum P first finite_p)
  rw [← sum_traction.tsum_eq]
  refine tsum_eq_sum fun l outside => ?_
  simp only [Finset.mem_union, not_or] at outside
  simp [Physical.coefficient, velocity l outside.1.1,
    pressure_supported velocity velocity L outside.1.2, forcing l outside.2, Trace.shear]

/-- The signed scalar series uses the normal derivative and includes recovered and
prescribed pressure with the same sign and gauge. -/
theorem physical_normal_eq_signed_sum {S F : Finset Mode} {z : Coeff} {f : Scalar}
    (velocity : OnCarrier S z) (forcing : ∀ l ∉ F, f l = 0)
    (nu : ℝ) (L : Lengths) (P : Patch) :
    ((Physical.physicalTrue nu L P z (pressure L z z + f)) P.axis).re =
      ∑ l ∈ S ∪ Residual.sumCarrier S S ∪ F,
        (patchIntegral L P l * P.sign *
          (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) * z l P.axis -
            pressure L z z l - f l)).re := by
  rw [physical_normal_eq_sum velocity forcing]
  change Complex.reCLM (∑ l ∈ S ∪ Residual.sumCarrier S S ∪ F, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply congrArg Complex.re
  simp only [Physical.coefficient, Trace.shear, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    PiLp.add_apply, Pi.add_apply, kappaC, PiLp.single_apply, if_true, mul_one]
  ring

/-- A real stress amplitude with one common phase uses a signed cosine and the
two real sinc factors of the patch. -/
theorem phased_real_term (L : Lengths) (P : Patch) (l : Mode) (theta x : ℝ) :
    (patchIntegral L P l * P.sign * (phase theta * (x : ℂ))).re =
      P.sign.re * P.area * Observation.HeatRowPhase.symbol L P l * x *
        Real.cos (Observation.HeatRowPhase.angle L P l + theta) := by
  rw [Observation.HeatRowPhase.patchIntegral_factor]
  have product : ((P.area : ℂ) * phase (Observation.HeatRowPhase.angle L P l) *
        (Observation.HeatRowPhase.symbol L P l : ℂ)) * P.sign * (phase theta * (x : ℂ)) =
      P.sign * (P.area : ℂ) * (Observation.HeatRowPhase.symbol L P l : ℂ) * (x : ℂ) *
        phase (Observation.HeatRowPhase.angle L P l + theta) := by
    rw [Physical.phase_add]
    ring
  rw [product]
  have real_sign : P.sign.im = 0 := by simp [Patch.sign]; split_ifs <;> simp
  have cosine (a : ℝ) : (phase a).re = Real.cos a := Complex.exp_ofReal_mul_I_re a
  simp [Complex.mul_re, Complex.mul_im, real_sign, cosine]

/-- The sine velocity and recovered pressure share one phase. The prescribed
potential retains its own phase and enters with the pressure sign. -/
theorem phased_stress_term (L : Lengths) (P : Patch) (l : Mode) (nu theta b q : ℝ) (f : ℂ) :
    (patchIntegral L P l * P.sign *
      (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) * (phase theta * (Complex.I * b)) -
        phase theta * q - f)).re =
      P.sign.re * P.area * Observation.HeatRowPhase.symbol L P l *
        (-2 * nu * kappa L l P.axis * b - q) *
        Real.cos (Observation.HeatRowPhase.angle L P l + theta) -
      (patchIntegral L P l * P.sign * f).re := by
  rw [mul_sub, Complex.sub_re, ← phased_real_term L P l theta]
  have stress : 2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) *
      (phase theta * (Complex.I * b)) - phase theta * q =
        phase theta * ((-2 * nu * kappa L l P.axis * b - q : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (nu : ℂ) * (kappa L l P.axis : ℂ) * phase theta * b) * Complex.I_sq
  rw [stress]

/-- One representative of each nonzero signed pair suffices. Keep the exact
prescribed mean term, which vanishes in the zero-mean gauge. -/
theorem physical_normal_eq_twice {S F R : Finset Mode} {z : Coeff} {f : Scalar}
    (velocity : OnCarrier S z) (forcing : ∀ l ∉ F, f l = 0)
    (real_z : IsReal z) (real_f : Reality.IsRealScalar f)
    (opposites : Disjoint R (R.image fun l => -l))
    (cover : S ∪ Residual.sumCarrier S S ∪ F ⊆ insert 0 (R ∪ R.image fun l => -l))
    (nu : ℝ) (L : Lengths) (P : Patch) :
    ((Physical.physicalTrue nu L P z (pressure L z z + f)) P.axis).re =
      -(patchIntegral L P 0 * P.sign * f 0).re + 2 * ∑ l ∈ R,
        (patchIntegral L P l * P.sign *
          (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) * z l P.axis -
            pressure L z z l - f l)).re := by
  classical
  let term (l : Mode) : ℝ := (patchIntegral L P l * P.sign *
    (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) * z l P.axis -
      pressure L z z l - f l)).re
  have real_p := Reality.pressure_isReal (L := L) real_z real_z
  have even (l : Mode) : term (-l) = term l := by
    unfold term
    rw [Reality.patchIntegral_neg, ← Complex.conj_re (patchIntegral L P l * P.sign * _)]
    congr 1
    simp only [map_mul, map_sub, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Reality.sign_conj, kappa_neg, PiLp.neg_apply, Complex.ofReal_neg, real_z l P.axis,
      real_p l, real_f l]
    ring
  have off (l : Mode) (outside : l ∉ S ∪ Residual.sumCarrier S S ∪ F) : term l = 0 := by
    simp only [Finset.mem_union, not_or] at outside
    simp [term, velocity l outside.1.1, pressure_supported velocity velocity L outside.1.2,
      forcing l outside.2]
  have mean : (0 : Mode) ∉ R ∪ R.image fun l => -l := by
    have no_zero : (0 : Mode) ∉ R := fun inside =>
      Finset.disjoint_left.mp opposites inside (Finset.mem_image.mpr ⟨0, inside, neg_zero⟩)
    simp [no_zero]
  rw [physical_normal_eq_signed_sum velocity forcing]
  change ∑ l ∈ S ∪ Residual.sumCarrier S S ∪ F, term l = _ + 2 * ∑ l ∈ R, term l
  rw [Finset.sum_subset cover (fun l _ outside => off l outside), Finset.sum_insert mean,
    Finset.sum_union opposites, Finset.sum_image (fun _ _ _ _ eq => neg_injective eq)]
  simp_rw [even]
  have zero : term 0 = -(patchIntegral L P 0 * P.sign * f 0).re := by
    simp only [term, kappa_zero, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
      pressure_zero, sub_zero, zero_sub, mul_neg, Complex.neg_re]
  rw [zero, ← two_mul]

end Navier.Stokes3Analytic.Reference.FinitePressureNormal

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_sum

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_supported

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_sine_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_sine_sum

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_integer_wave_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.pressure_eq_integer_wave_sum

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_sum

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_signed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_signed_sum

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.phased_real_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.phased_real_term

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.phased_stress_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.phased_stress_term

/-- info: 'Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.FinitePressureNormal.physical_normal_eq_twice
