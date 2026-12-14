import Navier.Stokes3Analytic.Observation.HeatRowPhase
import Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior
import Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse

/-! The physical normal viscous row and its discrete transverse ceiling. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling

open Bilinear Pressure Trace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

theorem projected_single_mul (L : Lengths) {l : Mode} (nonzero : l ≠ 0) (a : Fin 3) :
    ‖leray L l (EuclideanSpace.single a (1 : ℂ))‖ * ‖kappa L l‖ =
      Real.sqrt (kappa L l (tangent a 0) ^ 2 + kappa L l (tangent a 1) ^ 2) := by
  have pos : 0 < ‖kappa L l‖ :=
    norm_pos_iff.mpr fun h => nonzero ((Pressure.kappa_eq_zero_iff L l).mp h)
  have split := Submodule.norm_sq_eq_add_norm_sq_starProjection
    (EuclideanSpace.single a (1 : ℂ)) (ℂ ∙ kappaC L l)
  rw [Submodule.starProjection_singleton, ← leray_eq_starProjection L nonzero,
    ← dot_eq_inner, norm_smul, norm_div] at split
  have dot_single : dot L l (EuclideanSpace.single a (1 : ℂ)) = (kappa L l a : ℂ) := by
    simp [dot, PiLp.single_apply]
  rw [dot_single] at split
  simp only [PiLp.norm_single, norm_one, RCLike.ofReal_pow, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_kappaC,
    Complex.norm_real, Real.norm_eq_abs, one_pow] at split
  have cancel : |kappa L l a| / ‖kappa L l‖ ^ 2 * ‖kappa L l‖ =
      |kappa L l a| / ‖kappa L l‖ := by field_simp
  rw [cancel, div_pow, sq_abs] at split
  have norm_sq : ‖kappa L l‖ ^ 2 = kappa L l a ^ 2 +
      kappa L l (tangent a 0) ^ 2 + kappa L l (tangent a 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_axis a]
    simp only [Real.norm_eq_abs, sq_abs]
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have identity := congrArg (fun x : ℝ => x * ‖kappa L l‖ ^ 2) split
  field_simp at identity
  nlinarith only [identity, norm_sq]

/-- The longitudinal ratio is retained for the limiting lower bound. -/
theorem normal_norm_eq {nu : ℝ} (L : Lengths) (P : Patch) (l : Mode)
    (viscosity : 0 ≤ nu) :
    ‖leray L l (rowVisc nu L P P.axis l)‖ =
      2 * nu * ‖patchIntegral L P l‖ * (|kappa L l P.axis| / ‖kappa L l‖) *
        Real.sqrt (kappa L l (tangent P.axis 0) ^ 2 + kappa L l (tangent P.axis 1) ^ 2) := by
  by_cases zero : l = 0
  · simp [zero, leray, kappa_zero]
  have pos : 0 < ‖kappa L l‖ :=
    norm_pos_iff.mpr fun h => zero ((Pressure.kappa_eq_zero_iff L l).mp h)
  have projected := projected_single_mul L zero P.axis
  have form : rowVisc nu L P P.axis l =
      (P.sign * (patchIntegral L P l * (Complex.I * nu)) * (2 * (kappa L l P.axis : ℂ))) •
        EuclideanSpace.single P.axis (1 : ℂ) := by
    rw [rowVisc, ← add_smul, smul_smul]
    congr 1
    ring
  rw [form, leray_smul, norm_smul, norm_mul, norm_rowVisc_scalar L P l viscosity,
    norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_right_inj' pos.ne').mp
  calc
    _ = 2 * nu * ‖patchIntegral L P l‖ * |kappa L l P.axis| *
        (‖leray L l (EuclideanSpace.single P.axis (1 : ℂ))‖ * ‖kappa L l‖) := by ring
    _ = _ := by rw [projected]; field_simp

theorem patchIntegral_norm (L : Lengths) (P : Patch) (l : Mode) :
    ‖patchIntegral L P l‖ = P.area * |HeatRowPhase.symbol L P l| := by
  rw [HeatRowPhase.patchIntegral_factor, norm_mul, norm_mul, norm_phase,
    Complex.norm_real, Real.norm_of_nonneg P.area_nonneg, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem normal_norm_eq_area {nu : ℝ} (L : Lengths) (P : Patch) (l : Mode)
    (viscosity : 0 ≤ nu) :
    ‖leray L l (rowVisc nu L P P.axis l)‖ =
      2 * nu * P.area * (|kappa L l P.axis| / ‖kappa L l‖) *
        (Real.sqrt (kappa L l (tangent P.axis 0) ^ 2 + kappa L l (tangent P.axis 1) ^ 2) *
          |HeatRowPhase.symbol L P l|) := by
  rw [normal_norm_eq L P l viscosity, patchIntegral_norm]
  ring

theorem longitudinal_ratio_le (L : Lengths) (a : Fin 3) (l : Mode) :
    |kappa L l a| / ‖kappa L l‖ ≤ 1 := by
  have axis_le : |kappa L l a| ≤ ‖kappa L l‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, EuclideanSpace.norm_sq_eq, sum_axis a]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith only [sq_nonneg (kappa L l (tangent a 0)), sq_nonneg (kappa L l (tangent a 1))]
  by_cases zero : ‖kappa L l‖ = 0
  · simp [zero]
  · exact (div_le_one₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))).mpr axis_le

theorem normal_norm_transverse_le {nu : ℝ} (L : Lengths) (P : Patch) (l : Mode)
    (viscosity : 0 ≤ nu) :
    ‖leray L l (rowVisc nu L P P.axis l)‖ ≤
      2 * nu * P.area *
        (Real.sqrt (kappa L l (tangent P.axis 0) ^ 2 + kappa L l (tangent P.axis 1) ^ 2) *
          |HeatRowPhase.symbol L P l|) := by
  rw [normal_norm_eq_area L P l viscosity]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity [P.area_nonneg]) (longitudinal_ratio_le L P.axis l)) (by positivity)

def periods : Lengths where
  L := ![2, 3, 5]
  positive := by intro i; fin_cases i <;> norm_num

def patch (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) : Patch :=
  Patch.ofTurns periods 0 positive plane start ![4 / 15, 6 / 25]
    (by intro i; fin_cases i <;> norm_num)

theorem physical_spans (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    (patch positive plane start).span = ![4 / 5, 6 / 5] ∧
      (patch positive plane start).area = 24 / 25 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [patch, Patch.ofTurns, periods, tangent, Matrix.cons_val_two]
  · norm_num [patch, Patch.area, Patch.ofTurns, periods, tangent, Matrix.cons_val_two]

theorem physical_symbol (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) (l : Mode) :
    HeatRowPhase.symbol periods (patch positive plane start) l =
      Real.sinc (4 * Real.pi * (l 1 : ℝ) / 15) *
        Real.sinc (6 * Real.pi * (l 2 : ℝ) / 25) := by
  rw [patch, HeatRowPhase.symbol_ofTurns]
  congr 2 <;> simp only [tangent, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceAdd]
  all_goals ring

def Dstar : ℝ := (6 / 25) * Real.cos (Real.pi / 30)

theorem Dstar_pos : 0 < Dstar := by
  unfold Dstar
  apply mul_pos (by norm_num)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem generic_ceiling :
    4 * (1 / 20 : ℝ) * Real.sqrt ((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) =
      2 * Real.sqrt 13 / 25 := by
  have root : Real.sqrt ((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) = 2 * Real.sqrt 13 / 5 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  rw [root]
  ring

theorem strict_improvement : Dstar < 2 * Real.sqrt 13 / 25 := by
  have root : (3 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg (13 : ℝ)]
  have cosine := Real.cos_le_one (Real.pi / 30)
  unfold Dstar
  nlinarith

def transverse (l : Mode) : ℝ :=
  Real.sqrt ((2 * Real.pi * (l 1 : ℝ) / 3) ^ 2 + (2 * Real.pi * (l 2 : ℝ) / 5) ^ 2) *
    |Real.sinc (4 * Real.pi * (l 1 : ℝ) / 15) * Real.sinc (6 * Real.pi * (l 2 : ℝ) / 25)|

theorem physical_normal_norm (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) (l : Mode) :
    ‖leray periods l (rowVisc (1 / 20) periods (patch positive plane start) 0 l)‖ =
      (12 / 125 : ℝ) * (|kappa periods l 0| / ‖kappa periods l‖) * transverse l := by
  have axis : (patch positive plane start).axis = 0 := rfl
  rw [← axis, normal_norm_eq_area _ _ _ (by norm_num), physical_symbol,
    (physical_spans positive plane start).2, axis]
  have first : kappa periods l (tangent 0 0) = 2 * Real.pi * (l 1 : ℝ) / 3 := by
    norm_num [tangent, periods, kappa_apply]
  have second : kappa periods l (tangent 0 1) = 2 * Real.pi * (l 2 : ℝ) / 5 := by
    norm_num [tangent, periods, kappa_apply, Matrix.cons_val_two]
  rw [first, second]
  unfold transverse
  ring

/-- A universal physical row ceiling, independent of plane, starts, and normal orientation. -/
theorem normal_viscous_ceiling (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) (l : Mode) :
    ‖leray periods l (rowVisc (1 / 20) periods (patch positive plane start) 0 l)‖ ≤ Dstar := by
  rw [physical_normal_norm]
  have transverse_nonneg : 0 ≤ transverse l := by unfold transverse; positivity
  calc
    _ ≤ (12 / 125 : ℝ) * transverse l :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 12 / 125)
          (longitudinal_ratio_le periods 0 l)) transverse_nonneg
    _ ≤ (12 / 125 : ℝ) * ((5 / 2 : ℝ) * Real.cos (Real.pi / 30)) :=
      mul_le_mul_of_nonneg_left (HeatMixedViscousTransverse.transverse_le (l 1) (l 2)) (by norm_num)
    _ = Dstar := by unfold Dstar; ring

def sharpMode (k : ℕ) : Mode := ![3 + 7 * (k : ℤ), 2, 0]

theorem sharpMode_nonzero (k : ℕ) : sharpMode k ≠ 0 := by
  intro zero
  have coord := congrArg (fun l : Mode => l 1) zero
  norm_num [sharpMode] at coord

theorem sharpMode_lattice (k : ℕ) :
    ∃ n : ℤ, sharpMode k 0 - 5 * sharpMode k 1 - 3 * sharpMode k 2 = 7 * n := by
  refine ⟨(k : ℤ) - 1, ?_⟩
  norm_num [sharpMode, Matrix.cons_val_two]
  ring

private theorem sharpMode_ratio (k : ℕ) :
    |kappa periods (sharpMode k) 0| / ‖kappa periods (sharpMode k)‖ =
      1 / Real.sqrt (1 + (16 / 9 : ℝ) * ((3 + 7 * (k : ℝ))⁻¹) ^ 2) := by
  let N : ℝ := 3 + 7 * (k : ℝ)
  have npos : 0 < N := by dsimp only [N]; positivity
  have wave : ‖kappa periods (sharpMode k)‖ =
      Real.pi * N * Real.sqrt (1 + (16 / 9 : ℝ) * (N⁻¹) ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    norm_num [kappa_apply, periods, sharpMode, Matrix.cons_val_two, N]
    field_simp
    simp only [sq_abs]
    ring
  rw [wave]
  have normal : kappa periods (sharpMode k) 0 = Real.pi * N := by
    norm_num [kappa_apply, periods, sharpMode, N]
    ring
  rw [normal, abs_of_pos (mul_pos Real.pi_pos npos)]
  dsimp only [N]
  field_simp

theorem sharpMode_ratio_tendsto :
    Filter.Tendsto (fun k : ℕ => |kappa periods (sharpMode k) 0| / ‖kappa periods (sharpMode k)‖)
      Filter.atTop (nhds 1) := by
  have growth : Filter.Tendsto (fun k : ℕ => 3 + 7 * (k : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.add_atTop tendsto_const_nhds
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 7) tendsto_natCast_atTop_atTop)
  have inverse := tendsto_inv_atTop_zero.comp growth
  have inside : Filter.Tendsto (fun k : ℕ => 1 + (16 / 9 : ℝ) * ((3 + 7 * (k : ℝ))⁻¹) ^ 2)
      Filter.atTop (nhds (1 + (16 / 9 : ℝ) * 0 ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (inverse.pow 2))
  have root := inside.sqrt
  have result : Filter.Tendsto
      (fun k : ℕ => 1 / Real.sqrt (1 + (16 / 9 : ℝ) * ((3 + 7 * (k : ℝ))⁻¹) ^ 2))
      Filter.atTop (nhds (1 / Real.sqrt (1 + (16 / 9 : ℝ) * 0 ^ 2))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div root
      (by norm_num : Real.sqrt (1 + (16 / 9 : ℝ) * 0 ^ 2) ≠ 0)
  simpa [sharpMode_ratio] using result

theorem sharpMode_norm (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) (k : ℕ) :
    ‖leray periods (sharpMode k)
      (rowVisc (1 / 20) periods (patch positive plane start) 0 (sharpMode k))‖ =
        Dstar * (|kappa periods (sharpMode k) 0| / ‖kappa periods (sharpMode k)‖) := by
  have value : transverse (sharpMode k) = (5 / 2 : ℝ) * Real.cos (Real.pi / 30) := by
    simpa [transverse, sharpMode, Matrix.cons_val_two] using
      HeatMixedViscousTransverse.transverse_two_zero
  rw [physical_normal_norm, value]
  unfold Dstar
  ring

theorem sharpMode_norm_tendsto (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    Filter.Tendsto (fun k : ℕ => ‖leray periods (sharpMode k)
      (rowVisc (1 / 20) periods (patch positive plane start) 0 (sharpMode k))‖)
        Filter.atTop (nhds Dstar) := by
  simpa only [sharpMode_norm, mul_one] using
    (tendsto_const_nhds (x := Dstar)).mul sharpMode_ratio_tendsto

/-- Exact supremum over all integer modes. The supremum need not be attained. -/
theorem normal_viscous_isLUB (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    IsLUB (Set.range (fun l : Mode =>
      ‖leray periods l (rowVisc (1 / 20) periods (patch positive plane start) 0 l)‖)) Dstar := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨l, rfl⟩
    exact normal_viscous_ceiling positive plane start l
  · intro b bound
    exact le_of_tendsto (sharpMode_norm_tendsto positive plane start)
      (Filter.Eventually.of_forall fun k => bound (Set.mem_range_self (sharpMode k)))

/-- The same sharp sequence lies in the detector's congruence lattice. -/
theorem normal_viscous_lattice_isLUB (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    IsLUB {x : ℝ | ∃ l : Mode, (∃ n : ℤ, l 0 - 5 * l 1 - 3 * l 2 = 7 * n) ∧
      x = ‖leray periods l (rowVisc (1 / 20) periods (patch positive plane start) 0 l)‖} Dstar := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨l, _, rfl⟩
    exact normal_viscous_ceiling positive plane start l
  · intro b bound
    exact le_of_tendsto (sharpMode_norm_tendsto positive plane start)
      (Filter.Eventually.of_forall fun k => bound ⟨sharpMode k, sharpMode_lattice k, rfl⟩)

open HeatMixedColumn HeatMixedColumnExterior HeatHighBand HeatSignedCollar Set MeasureTheory

theorem normal_column_exterior {U w : Coeff} {lag F : ℝ} {amp : Mode → ℝ}
    {k : Mode → ℝ → ℝ} {J : Finset Mode} (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ)
    (time : 0 < lag) (solenoidal : Solenoidal periods U)
    (finite : InX 0 periods U) (moment : InH 0 periods U)
    (amplitude : ∀ m ∈ J, ‖w m‖ ≤ amp m) (cutoff : ∀ m ∈ J, ‖kappa periods m‖ < F)
    (kernels : ∀ m ∈ J, TailKernel (1 / 20) (F - ‖kappa periods m‖) (k m))
    {j : Mode} (outside : F < ‖kappa periods j‖) :
    ‖column periods (row (1 / 20) periods (patch positive plane start) U 0) w (1 / 20) lag J j‖ ≤
      exteriorPrice periods (patch positive plane start) U (1 / 20) F Dstar lag amp k J :=
  HeatMixedColumnExterior.normal_column_exterior (patch positive plane start) (by norm_num) time
    solenoidal finite moment (normal_viscous_ceiling positive plane start) amplitude cutoff kernels outside

/-- The actual high-price premise preserves the original lag T minus t. -/
theorem normal_exterior_high_ae {Λ : AddSubgroup Mode} {U : Coeff} {F T b c : ℝ}
    {amp : ℝ → Mode → ℝ} {k : Mode → ℝ → ℝ}
    (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) (v : FinitePiece periods) (finish : c ≤ T)
    (solenoidal : Solenoidal periods U) (finite : InX 0 periods U) (moment : InH 0 periods U)
    (amplitude : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ m ∈ v.carrier, ‖v.value t m‖ ≤ amp t m)
    (cutoff : ∀ m ∈ v.carrier, ‖kappa periods m‖ < F)
    (kernels : ∀ m ∈ v.carrier, TailKernel (1 / 20) (F - ‖kappa periods m‖) (k m)) :
    ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa periods j‖ →
      ‖column periods (row (1 / 20) periods (patch positive plane start) U 0)
        (v.value t) (1 / 20) (T - t) v.carrier j‖ ≤
          exteriorPrice periods (patch positive plane start) U (1 / 20) F Dstar (T - t) (amp t) k v.carrier :=
  HeatMixedColumnExterior.normal_exterior_high_ae (patch positive plane start) v (by norm_num) finish
    solenoidal finite moment (normal_viscous_ceiling positive plane start) amplitude cutoff kernels

end
end Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.projected_single_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.projected_single_mul

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_eq_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_eq_area

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_transverse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_norm_transverse_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.physical_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.physical_spans

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.physical_normal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.physical_normal_norm

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_ceiling

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.strict_improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.strict_improvement

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.sharpMode_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.sharpMode_ratio_tendsto

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.sharpMode_norm_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.sharpMode_norm_tendsto

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_isLUB

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_lattice_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_viscous_lattice_isLUB

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_column_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_column_exterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_exterior_high_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling.normal_exterior_high_ae
