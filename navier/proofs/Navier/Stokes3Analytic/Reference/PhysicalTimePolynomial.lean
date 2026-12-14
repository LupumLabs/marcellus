import Navier.Stokes3Analytic.Reference.Residual
import Navier.Stokes3Analytic.Error
import Navier.Stokes3Analytic.Observation.PolynomialBarrier

/-! Finite reference polynomials in physical time, with a separate residual bound for each
power. The cubic representation includes a quadratic by setting the last coefficient to zero.
The choice `a = -1, h = 2` makes the polynomial coordinate the identity for every real time. -/

namespace Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial

open Set MeasureTheory Bilinear Mild Regularity Dissipation FinitePath
open scoped ENNReal

/-- A single cubic with identity physical time coordinate. -/
noncomputable abbrev value (c : Fin 4 → Coeff) : ℝ → Coeff := Residual.cubicPath (-1) 2 c

noncomputable abbrev rate (c : Fin 4 → Coeff) : ℝ → Coeff := Residual.cubicRate (-1) 2 c

noncomputable abbrev defect (nu : ℝ) (L : Lengths) (U : Coeff) (c : Fin 4 → Coeff) : ℝ → Coeff :=
  Residual.actual nu L U (value c) (rate c)

private theorem coordinate (t : ℝ) : Residual.cellCoordinate (-1) 2 t = t := by
  norm_num [Residual.cellCoordinate]

/-- The coordinate changes neither the polynomial nor its coefficients. -/
theorem value_eq (c : Fin 4 → Coeff) (t : ℝ) : value c t = Residual.polynomial c t := by
  rw [value, Residual.cubicPath, coordinate]

theorem value_zero (c : Fin 4 → Coeff) : value c 0 = c 0 := by
  rw [value_eq, Residual.polynomial_four]
  simp

/-- The derivative is `c₁ + 2t c₂ + 3t² c₃`, in the original physical time. -/
theorem rate_eq (c : Fin 4 → Coeff) (t : ℝ) :
    rate c t = c 1 + (2 * t) • c 2 + (3 * t ^ 2) • c 3 := by
  rw [rate, Residual.cubicRate, coordinate]
  norm_num [Residual.physicalDerivative]

theorem hasDerivAt_value (c : Fin 4 → Coeff) (t : ℝ) (l : Mode) :
    HasDerivAt (fun s => value c s l) (rate c t l) t :=
  Residual.cubic_hasDerivAt (-1) 2 c t l

/-- Every ordered signed contribution is included in the exact residual polynomial. -/
theorem defect_eq {S : Finset Mode} {c : Fin 4 → Coeff} (finite : ∀ j, OnCarrier S (c j))
    (nu : ℝ) (L : Lengths) (U : Coeff) (t : ℝ) :
    defect nu L U c t = Residual.polynomial (Residual.residualCoefficients nu L 2 U c) t :=
  (Residual.cell_residual_expansion finite nu L (-1) 2 U t).trans
    (congrArg (Residual.polynomial (Residual.residualCoefficients nu L 2 U c)) (coordinate t))

/-- The residual carrier also includes the full convolution output, even outside `S`. -/
theorem defect_onCarrier {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : c 0 = U) (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths) (t : ℝ) :
    OnCarrier (S ∪ Residual.sumCarrier S S) (defect nu L U c t) := by
  rw [defect_eq finite]
  exact Residual.polynomial_onCarrier
    (Residual.residual_coefficients_onCarrier (initial ▸ finite 0) finite nu L 2) t

/-- A coefficient norm is the unweighted sum over the complete residual carrier. -/
theorem defect_coefficient_norm_eq_sum {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : c 0 = U) (finite : ∀ i, OnCarrier S (c i)) (nu : ℝ) (L : Lengths) (j : Fin 7) :
    normRho 0 L (Residual.residualCoefficients nu L 2 U c j) =
      ∑ l ∈ S ∪ Residual.sumCarrier S S, ‖Residual.residualCoefficients nu L 2 U c j l‖ := by
  rw [normRho_eq_sum (Residual.residual_coefficients_onCarrier (initial ▸ finite 0) finite nu L 2 j)]
  simp only [Trace.weight_zero, one_mul]

private theorem value_solenoidal {L : Lengths} {c : Fin 4 → Coeff}
    (solenoidal : ∀ j, Solenoidal L (c j)) (t : ℝ) : Solenoidal L (value c t) := by
  have scaled (r : ℝ) (z : Coeff) (hz : Solenoidal L z) : Solenoidal L (r • z) := by
    intro l
    simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, mul_left_comm _ (r : ℂ),
      ← Finset.mul_sum, hz l, mul_zero]
  rw [value_eq, Residual.polynomial_four]
  exact Local.Solenoidal.add (Local.Solenoidal.add
    (Local.Solenoidal.add (solenoidal 0) (scaled t (c 1) (solenoidal 1)))
    (scaled (t ^ 2) (c 2) (solenoidal 2))) (scaled (t ^ 3) (c 3) (solenoidal 3))

/-- A finite reference polynomial supplies the path, initial matching, actual Duhamel
identity and finite moments required for comparison with a mild solution. -/
structure ReferenceFacts (nu : ℝ) (L : Lengths) (T : ℝ) (U : Coeff) (c : Fin 4 → Coeff) : Prop where
  atZero : value c 0 = U
  path : PathIn 0 L T (value c)
  solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (value c t)
  continuousDefect : ∀ l, ContinuousOn (fun t => defect nu L U c t l) (Icc 0 T)
  finiteDefect : ∀ t ∈ Icc 0 T, InX 0 L (defect nu L U c t)
  duhamel : Error.Duhamel nu L 0 T (value c)
    (fun t => Residual.forcing nu L U t - B L (value c t) (value c t) + defect nu L U c t)
  firstMoment : ∀ t ∈ Icc 0 T, InH 0 L (value c t)
  finiteDissipation : (∫⁻ t in Ioc 0 T, dissipation 0 L (value c t)) ≠ ∞

theorem supplies_reference {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : c 0 = U) (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths) (T : ℝ)
    (solenoidal : ∀ j, Solenoidal L (c j)) : ReferenceFacts nu L T U c := by
  have cv (l : Mode) : Continuous (fun t => value c t l) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_value c t l).continuousAt
  have supported (t : ℝ) : OnCarrier S (value c t) := by
    rw [value_eq]
    exact Residual.polynomial_onCarrier finite t
  refine ⟨(value_zero c).trans initial, pathIn (fun t _ => supported t) (fun l _ => (cv l).continuousOn),
    fun t _ => value_solenoidal solenoidal t, ?_, fun t _ => inX (defect_onCarrier initial finite nu L t) 0 L,
    ?_, fun t _ => inH (supported t) 0 L, ?_⟩
  · intro l
    exact (Residual.cell_residual_continuous finite nu L (-1) 2 U l).continuousOn
  · intro l s hs t ht hst
    simpa only [Pi.add_apply, Pi.sub_apply] using
      Residual.duhamel_of_derivative nu L U (value c) (rate c) (hasDerivAt_value c)
        (Residual.cubicRate_continuous (-1) 2 c) s t l
  · have eq (t : ℝ) : Q 0 L (value c t) = ∑ l ∈ S, ‖kappa L l‖ ^ 2 * ‖value c t l‖ := by
      simp only [Q_eq_sum (supported t), Trace.weight_zero, one_mul]
    have continuous : Continuous fun t => Q 0 L (value c t) := by
      simp_rw [eq]
      exact continuous_finsetSum S fun l _ => continuous_const.mul (cv l).norm
    obtain ⟨M, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
      (s := Icc (0 : ℝ) T)
    have total : (∫⁻ t in Ioc (0 : ℝ) T, dissipation 0 L (value c t)) ≤
        ENNReal.ofReal M * volume (Ioc 0 T) := by
      calc
        _ ≤ ∫⁻ _ in Ioc (0 : ℝ) T, ENNReal.ofReal M := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          rw [dissipation_eq (inQ (supported t) 0 L)]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
            (by simpa only [Real.norm_eq_abs] using bound t (Ioc_subset_Icc_self ht)))
        _ = _ := setLIntegral_const _ _
    exact ne_top_of_le_ne_top (by
      rw [Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) total

/-- The same pointwise finite sum controls mass and the physical first moment. -/
private theorem weighted_polynomial_le {S : Finset Mode} {n : ℕ} (d : Fin n → Coeff)
    (w : Mode → ℝ) (nonnegative : ∀ l ∈ S, 0 ≤ w l) {t : ℝ} (time : 0 ≤ t) :
    (∑ l ∈ S, w l * ‖Residual.polynomial d t l‖) ≤
      ∑ j : Fin n, (∑ l ∈ S, w l * ‖d j l‖) * t ^ (j : ℕ) := by
  calc
    _ ≤ ∑ l ∈ S, w l * ∑ j : Fin n, ‖d j l‖ * t ^ (j : ℕ) := by
      refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (nonnegative l hl)
      simp only [Residual.polynomial, Finset.sum_apply, Pi.smul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg time _), mul_comm]
    _ = _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

private theorem polynomial_norm_le {S : Finset Mode} {n : ℕ} {d : Fin n → Coeff}
    (finite : ∀ j, OnCarrier S (d j)) (L : Lengths) {t : ℝ} (time : 0 ≤ t) :
    normRho 0 L (Residual.polynomial d t) ≤ ∑ j : Fin n, normRho 0 L (d j) * t ^ (j : ℕ) := by
  simp only [normRho_eq_sum (Residual.polynomial_onCarrier finite t) 0 L,
    normRho_eq_sum (finite _) 0 L, Trace.weight_zero, one_mul]
  simpa only [one_mul] using weighted_polynomial_le (S := S) d (fun _ => 1) (fun _ _ => zero_le_one) time

/-- Per-power mass and first-moment caps give uniform bounds up to the actual horizon. -/
theorem value_caps {S : Finset Mode} {c : Fin 4 → Coeff} (finite : ∀ j, OnCarrier S (c j))
    (L : Lengths) {A D : Fin 4 → ℝ} (mass : ∀ j, normRho 0 L (c j) ≤ A j)
    (moment : ∀ j, H 0 L (c j) ≤ D j) {t T : ℝ} (time : t ∈ Icc 0 T) :
    normRho 0 L (value c t) ≤ ∑ j, A j * T ^ (j : ℕ) ∧
      H 0 L (value c t) ≤ ∑ j, D j * T ^ (j : ℕ) := by
  have monomial (v cap : ℝ) (v0 : 0 ≤ v) (bound : v ≤ cap) (q : ℕ) :
      v * t ^ q ≤ cap * T ^ q :=
    (mul_le_mul_of_nonneg_right bound (pow_nonneg time.1 q)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ time.1 time.2 _) (v0.trans bound))
  rw [value_eq]
  refine ⟨(polynomial_norm_le finite L time.1).trans
    (Finset.sum_le_sum fun j _ => monomial _ _ (normRho_nonneg _ _ _) (mass j) j), ?_⟩
  have gradient : H 0 L (Residual.polynomial c t) ≤ ∑ j : Fin 4, H 0 L (c j) * t ^ (j : ℕ) := by
    simp only [H_eq_sum (Residual.polynomial_onCarrier finite t) 0 L, H_eq_sum (finite _) 0 L,
      Trace.weight_zero, one_mul]
    exact weighted_polynomial_le c (fun l => ‖kappa L l‖) (fun l _ => norm_nonneg _) time.1
  exact gradient.trans (Finset.sum_le_sum fun j _ =>
    monomial _ _ (tsum_nonneg (moment_term_nonneg _ _ _)) (moment j) j)

/-- Each supplied coefficient cap is an actual full unweighted norm bound. A nonnegative
physical time then gives the pointwise polynomial envelope used by `PolynomialNormal`. -/
theorem defect_norm_le {S : Finset Mode} {U : Coeff} {c : Fin 4 → Coeff}
    (initial : c 0 = U) (finite : ∀ j, OnCarrier S (c j)) (nu : ℝ) (L : Lengths) (δ : ℕ → ℝ)
    (coefficients : ∀ j : Fin 7, normRho 0 L (Residual.residualCoefficients nu L 2 U c j) ≤ δ j)
    {t : ℝ} (time : 0 ≤ t) :
    normRho 0 L (defect nu L U c t) ≤ Observation.PolynomialBarrier.residual (Finset.range 7) δ t := by
  rw [defect_eq finite, Observation.PolynomialBarrier.residual, ← Fin.sum_univ_eq_sum_range]
  exact (polynomial_norm_le
    (Residual.residual_coefficients_onCarrier (initial ▸ finite 0) finite nu L 2) L time).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coefficients j) (pow_nonneg time _))

end Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.hasDerivAt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.hasDerivAt_value

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_eq

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_onCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_onCarrier

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_coefficient_norm_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_coefficient_norm_eq_sum

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.supplies_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.supplies_reference

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.defect_norm_le

/-- info: 'Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.value_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial.value_caps
