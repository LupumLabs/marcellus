import Navier.Stokes3Analytic.Observation.HeatHighBand
import Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry

/-! Complete complex-column bounds with every shifted physical output retained. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatRow HeatMixedColumn HeatMixedProjected HeatHighBand HeatSignedCollar
open Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

private theorem leray_idem (L : Lengths) (l : Mode) (x : HeatMixedColumn.Vector) :
    leray L l (leray L l x) = leray L l x := by
  by_cases zero : l = 0
  · simp [zero, leray]
  ext i
  rw [leray_apply L zero, dot_leray]
  simp

private theorem leray_dampedRow (L : Lengths) (h : Coeff) (nu lag : ℝ) (l : Mode) :
    leray L l (dampedRow L h nu lag l) = dampedRow L h nu lag l := by
  rw [dampedRow, leray_smul, leray_idem]

private theorem norm_le_of_contract {x : HeatMixedColumn.Vector} {A : ℝ} (nonneg : 0 ≤ A)
    (bound : ∀ z, ‖contract x z‖ ≤ A * ‖z‖) : ‖x‖ ≤ A := by
  by_cases zero : x = 0
  · simpa only [zero, norm_zero] using nonneg
  have positive : 0 < ‖x‖ := norm_pos_iff.mpr zero
  have conjugated : conjugate (conjugate x) = x := by
    ext i
    simp [conjugate]
  have self : contract x (conjugate x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    change (∑ i, x i * conjugate x i) = _
    rw [contract_eq_inner, conjugated, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  have result := bound (conjugate x)
  rw [self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_conjugate, pow_two] at result
  exact (mul_le_mul_iff_right₀ positive).mp (by simpa only [mul_comm A ‖x‖] using result)

/-- Hermitian duality applies the accepted common-output pair estimate before taking a norm. -/
theorem norm_shift_le_output {L : Lengths} {h w : Coeff} {nu lag : ℝ} (j m : Mode) :
    ‖shift L h w nu lag j m‖ ≤
      ‖dampedRow L h nu lag (j + m)‖ * ‖kappa L (j + m)‖ * ‖w m‖ := by
  apply norm_le_of_contract (by positivity)
  intro z
  have dual : contract (shift L h w nu lag j m) z = Complex.I *
      contract (dampedRow L h nu lag (j + m))
        (leray L (j + m) (dot L (j + m) (w m) • z + dot L (j + m) z • w m)) := by
    rw [contract_leray_swap, leray_dampedRow]
    simp only [shift, contract_smul_left, contract_add_left, contract_add_right,
      contract_smul_right, contract_kappaC]
    ring
  rw [dual, norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖dampedRow L h nu lag (j + m)‖ *
        ‖leray L (j + m) (dot L (j + m) (w m) • z + dot L (j + m) z • w m)‖ :=
      norm_contract _ _
    _ ≤ ‖dampedRow L h nu lag (j + m)‖ * (‖kappa L (j + m)‖ * ‖w m‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (norm_leray_dot_pair_le L (j + m) (w m) z) (norm_nonneg _)
    _ = _ := by ring

/-- Finite column algebra needs no global output multiplier or support condition on the error. -/
theorem column_le_projectedCoeff {L : Lengths} {h w : Coeff} {nu lag : ℝ}
    {amp : Mode → ℝ} {J : Finset Mode} (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m) (j : Mode) :
    ‖column L h w nu lag J j‖ ≤ projectedCoeff ⊤ L h 0 nu lag amp J j := by
  unfold column projectedCoeff
  refine (norm_leray_le _ _ _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
  calc
    _ ≤ ‖dampedRow L h nu lag (j + m)‖ * ‖kappa L (j + m)‖ * ‖w m‖ :=
      norm_shift_le_output j m
    _ ≤ ‖dampedRow L h nu lag (j + m)‖ * ‖kappa L (j + m)‖ * amp m :=
      mul_le_mul_of_nonneg_left (amplitude m hm) (by positivity)
    _ = _ := by
      simp only [projectedTerm, weight_zero, inv_one, mul_one, rowWeight,
        Set.indicator_of_mem (show j + m ∈ (⊤ : AddSubgroup Mode) from trivial),
        dampedRow, norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _ _ _).le]
      ring

/-- Interior and strict-exterior suppliers have distinct coverage obligations. -/
theorem column_bound_of_interior_exterior {Λ : AddSubgroup Mode} {L : Lengths} {h w : Coeff}
    {nu lag F A E : ℝ} {J : Finset Mode}
    (interior : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F → ‖column L h w nu lag J j‖ ≤ A)
    (exterior : ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ → ‖column L h w nu lag J j‖ ≤ E) :
    ∀ j ∈ Λ, j ≠ 0 → ‖column L h w nu lag J j‖ ≤ max A E := by
  intro j member nonzero
  by_cases near : ‖kappa L j‖ ≤ F
  · exact (interior j member nonzero near).trans (le_max_left _ _)
  · exact (exterior j member nonzero (lt_of_not_ge near)).trans (le_max_right _ _)

/-- The finite table covers cutoff equality, where a strict exterior proof cannot be used. -/
theorem column_bound_of_finite_exterior {Λ : AddSubgroup Mode} {L : Lengths} {h w : Coeff}
    {nu lag F A E : ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F → j ∈ inputs)
    (table : ∀ j ∈ inputs, ‖column L h w nu lag J j‖ ≤ A)
    (exterior : ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ → ‖column L h w nu lag J j‖ ≤ E) :
    ∀ j ∈ Λ, j ≠ 0 → ‖column L h w nu lag J j‖ ≤ max A E :=
  column_bound_of_interior_exterior (fun j hj hz near => table j (covers j hj hz near)) exterior

theorem column_bound_of_projected_table {Λ : AddSubgroup Mode} {L : Lengths} {h w : Coeff}
    {nu lag F A E : ℝ} {amp : Mode → ℝ} {J : Finset Mode} (inputs : Finset Mode)
    (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m)
    (covers : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F → j ∈ inputs)
    (table : ∀ j ∈ inputs, projectedCoeff ⊤ L h 0 nu lag amp J j ≤ A)
    (exterior : ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ → ‖column L h w nu lag J j‖ ≤ E) :
    ∀ j ∈ Λ, j ≠ 0 → ‖column L h w nu lag J j‖ ≤ max A E :=
  column_bound_of_finite_exterior inputs covers
    (fun j hj => (column_le_projectedCoeff amplitude j).trans (table j hj)) exterior

/-- Full-operator legality stays independent from this projected column price. -/
theorem mixed_pairing_le_projected {Λ : AddSubgroup Mode} {L : Lengths} {h w e : Coeff}
    {nu lag K A : ℝ} {amp : Mode → ℝ} {J : Finset Mode}
    (sw : Solenoidal L w) (se : Solenoidal L e) (mean : MeanZero e)
    (supported : Lattice.Supported Λ e) (support : OnCarrier J w) (finite : InX 0 L e)
    (legality : DerivativeBound L h nu lag K) (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m)
    (price : ∀ j ∈ Λ, j ≠ 0 → projectedCoeff ⊤ L h 0 nu lag amp J j ≤ A) :
    ‖pairing h (S nu lag L (B L w e + B L e w))‖ ≤ A * normRho 0 L e :=
  norm_mixed_pairing_le sw se mean supported support finite legality
    (fun j hj hz => (column_le_projectedCoeff amplitude j).trans (price j hj hz))

/-- A high input may shift below its input cutoff. -/
theorem shifted_frequency_lt {L : Lengths} {F : ℝ} {j m : Mode} (outside : F < ‖kappa L j‖) :
    F - ‖kappa L m‖ < ‖kappa L (j + m)‖ := by
  have triangle := norm_kappa_add_le L (j + m) (-m)
  simp only [add_neg_cancel_right, kappa_neg, norm_neg] at triangle
  linarith

theorem shifted_heat_le {L : Lengths} {nu lag F : ℝ} {j m : Mode}
    (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (gap : 0 ≤ F - ‖kappa L m‖)
    (outside : F < ‖kappa L j‖) :
    heat nu lag L (j + m) ≤ Real.exp (-(nu * lag * (F - ‖kappa L m‖) ^ 2)) := by
  have square := pow_le_pow_left₀ gap (shifted_frequency_lt outside).le 2
  have order := mul_le_mul_of_nonneg_left square (mul_nonneg viscosity time)
  rw [heat, Real.exp_le_exp]
  nlinarith only [order]

/-- The output derivative cancels the projected pressure denominator before the exterior bound. -/
theorem normal_row_heat_derivative_le {L : Lengths} {U : Coeff} {nu lag Dv : ℝ} (P : Patch)
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (moment : InH 0 L U)
    (viscous : ∀ l, ‖leray L l (rowVisc nu L P P.axis l)‖ ≤ Dv) (l : Mode) :
    rowWeight ⊤ L (row nu L P U P.axis) l * heat nu lag L l * ‖kappa L l‖ ≤
      Dv * (‖kappa L l‖ * heat nu lag L l) +
        (2 * P.area * H 0 L U) * heat nu lag L l := by
  have pressure := HeatMixedPressureGeometry.projected_rowPress_derivative_le
    L P solenoidal finite moment P.axis l
  have projected : ‖leray L l (row nu L P U P.axis l)‖ ≤
      Dv + ‖leray L l (rowPress L P U P.axis l)‖ := by
    rw [row, leray_add]
    exact (norm_add_le _ _).trans (add_le_add (viscous l) le_rfl)
  simp only [rowWeight, Set.indicator_of_mem (show l ∈ (⊤ : AddSubgroup Mode) from trivial)]
  calc
    _ = (‖kappa L l‖ * ‖leray L l (row nu L P U P.axis l)‖) * heat nu lag L l := by ring
    _ ≤ (‖kappa L l‖ * (Dv + ‖leray L l (rowPress L P U P.axis l)‖)) * heat nu lag L l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left projected (norm_nonneg _)) (heat_pos _ _ _ _).le
    _ ≤ (‖kappa L l‖ * Dv + 2 * P.area * H 0 L U) * heat nu lag L l :=
      mul_le_mul_of_nonneg_right (by nlinarith only [pressure]) (heat_pos _ _ _ _).le
    _ = _ := by ring

def exteriorPrice (L : Lengths) (P : Patch) (U : Coeff) (nu F Dv lag : ℝ)
    (amp : Mode → ℝ) (k : Mode → ℝ → ℝ) (J : Finset Mode) : ℝ :=
  ∑ m ∈ J, amp m * (Dv * k m lag +
    2 * P.area * H 0 L U * Real.exp (-(nu * lag * (F - ‖kappa L m‖) ^ 2)))

/-- Every source shift uses its own physical output cutoff F minus its reference frequency. -/
theorem normal_column_exterior {L : Lengths} {U w : Coeff} {nu lag F Dv : ℝ}
    {amp : Mode → ℝ} {k : Mode → ℝ → ℝ} {J : Finset Mode} (P : Patch)
    (viscosity : 0 ≤ nu) (time : 0 < lag)
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (moment : InH 0 L U)
    (viscous : ∀ l, ‖leray L l (rowVisc nu L P P.axis l)‖ ≤ Dv)
    (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m) (cutoff : ∀ m ∈ J, ‖kappa L m‖ < F)
    (kernels : ∀ m ∈ J, TailKernel nu (F - ‖kappa L m‖) (k m))
    {j : Mode} (outside : F < ‖kappa L j‖) :
    ‖column L (row nu L P U P.axis) w nu lag J j‖ ≤ exteriorPrice L P U nu F Dv lag amp k J := by
  have dv_nonneg : 0 ≤ Dv := (norm_nonneg _).trans (viscous 0)
  have pressure_nonneg : 0 ≤ 2 * P.area * H 0 L U := by
    positivity [P.area_nonneg, H_nonneg 0 L U]
  refine (column_le_projectedCoeff amplitude j).trans (Finset.sum_le_sum fun m hm => ?_)
  have gap : 0 ≤ F - ‖kappa L m‖ := sub_nonneg.mpr (cutoff m hm).le
  have output := shifted_frequency_lt (m := m) outside
  have tail := (kernels m hm).bound lag time ‖kappa L (j + m)‖ output
  have damping := shifted_heat_le viscosity time.le gap outside
  have row_bound := normal_row_heat_derivative_le (lag := lag) P solenoidal finite moment viscous (j + m)
  have combined : rowWeight ⊤ L (row nu L P U P.axis) (j + m) *
      heat nu lag L (j + m) * ‖kappa L (j + m)‖ ≤
      Dv * k m lag + 2 * P.area * H 0 L U * Real.exp (-(nu * lag * (F - ‖kappa L m‖) ^ 2)) := by
    apply row_bound.trans
    exact add_le_add (mul_le_mul_of_nonneg_left tail dv_nonneg)
      (mul_le_mul_of_nonneg_left damping pressure_nonneg)
  have result := mul_le_mul_of_nonneg_left combined ((norm_nonneg _).trans (amplitude m hm))
  simpa only [projectedTerm, weight_zero, inv_one, mul_one, mul_assoc] using result

theorem normal_column_exterior_generic {L : Lengths} {U w : Coeff} {nu lag F : ℝ}
    {amp : Mode → ℝ} {k : Mode → ℝ → ℝ} {J : Finset Mode} (P : Patch)
    (viscosity : 0 ≤ nu) (time : 0 < lag)
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (moment : InH 0 L U)
    (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m) (cutoff : ∀ m ∈ J, ‖kappa L m‖ < F)
    (kernels : ∀ m ∈ J, TailKernel nu (F - ‖kappa L m‖) (k m))
    {j : Mode} (outside : F < ‖kappa L j‖) :
    ‖column L (row nu L P U P.axis) w nu lag J j‖ ≤
      exteriorPrice L P U nu F (4 * nu * Real.sqrt (P.span 0 ^ 2 + P.span 1 ^ 2)) lag amp k J :=
  normal_column_exterior P viscosity time solenoidal finite moment
    (fun l => norm_leray_rowVisc_normal_le L P l viscosity) amplitude cutoff kernels outside

/-- This is the high-price premise of BandCell. Zero lag is excluded only almost everywhere. -/
theorem normal_exterior_high_ae {Λ : AddSubgroup Mode} {L : Lengths} {U : Coeff}
    {nu F Dv T b c : ℝ} {amp : ℝ → Mode → ℝ} {k : Mode → ℝ → ℝ}
    (P : Patch) (v : FinitePiece L) (viscosity : 0 ≤ nu) (finish : c ≤ T)
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (moment : InH 0 L U)
    (viscous : ∀ l, ‖leray L l (rowVisc nu L P P.axis l)‖ ≤ Dv)
    (amplitude : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ m ∈ v.carrier, ‖v.value t m‖ ≤ amp t m)
    (cutoff : ∀ m ∈ v.carrier, ‖kappa L m‖ < F)
    (kernels : ∀ m ∈ v.carrier, TailKernel nu (F - ‖kappa L m‖) (k m)) :
    ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ →
      ‖column L (row nu L P U P.axis) (v.value t) nu (T - t) v.carrier j‖ ≤
        exteriorPrice L P U nu F Dv (T - t) (amp t) k v.carrier := by
  filter_upwards [amplitude, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne T)] with t ha ht unequal
  have time : 0 < T - t := sub_pos.mpr (lt_of_le_of_ne (ht.2.trans finish) unequal)
  intro j _ _ outside
  exact normal_column_exterior P viscosity time solenoidal finite moment viscous ha cutoff kernels outside

end
end Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.norm_shift_le_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.norm_shift_le_output

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_le_projectedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_le_projectedCoeff

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_bound_of_finite_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_bound_of_finite_exterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_bound_of_projected_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.column_bound_of_projected_table

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.mixed_pairing_le_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.mixed_pairing_le_projected

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.shifted_frequency_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.shifted_frequency_lt

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.shifted_heat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.shifted_heat_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_row_heat_derivative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_row_heat_derivative_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_column_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_column_exterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_column_exterior_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_column_exterior_generic

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_exterior_high_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior.normal_exterior_high_ae
