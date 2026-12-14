import Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients

/-! General physical tensor correspondence and complete finite moments.
The raw mean and every ordered component precede the physical norm factors. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak
open FreeSurfacePoloidalTriadStress FreeSurfacePoloidalTriadUpper
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def horizontalFactor (i j : Fin 3) : Mode → (ℝ×ℝ) → ℝ
  | none => fun _ => 1
  | some m => fun p => if cosineEntry i j then Real.cos (phase m p.1 p.2)
      else Real.sin (phase m p.1 p.2)
def physicalMode (a b : Coeff) (i j : Fin 3) (r : ℝ) : Mode → ℝ
  | none => profile a b i j none r
  | some m => viscousProfile a m i j r+profile a b i j (some m) r

theorem strain_channels (a : Coeff) (m : Fin 7) (i j : Fin 3) (r : ℝ) :
    (2*strainCos a r i j m=if cosineEntry i j then viscousProfile a m i j r else 0) ∧
    (2*strainSin a r i j m=if cosineEntry i j then 0 else viscousProfile a m i j r) := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [viscousProfile,cosineEntry,strainCos,strainSin,gradientCos,gradientSin,
      depthCos,depthSin,velocityCos,velocitySin,wave]

theorem viscous_synthesis (a : Coeff) (p : Point) (i j : Fin 3) :
    viscous a p i j=∑ m : Fin 7,horizontalFactor i j (some m) p.1*viscousProfile a m i j p.2 := by
  rw [FreeSurfacePoloidalTriadDiscriminator.viscous_series]
  unfold series
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [(strain_channels a m i j p.2).1,(strain_channels a m i j p.2).2]
  by_cases h : cosineEntry i j <;> simp [horizontalFactor,h,mul_comm]

theorem stress_synthesis (a b : Coeff) (p : Point) (i j : Fin 3) :
    stress a b p i j=∑ m : Mode,horizontalFactor i j m p.1*profile a b i j m p.2 := by
  fin_cases i <;> fin_cases j <;>
    simp [stress,horizontal,horizontalFactor,cosineEntry,profile,Fintype.sum_option]

theorem completeTensor_modes (a b : Coeff) (p : Point) (i j : Fin 3) :
    completeTensor a b p i j=∑ m : Mode,horizontalFactor i j m p.1*physicalMode a b i j p.2 m := by
  rw [completeTensor,viscous_synthesis,stress_synthesis]
  simp [physicalMode,Fintype.sum_option,horizontalFactor,mul_add,Finset.sum_add_distrib]
  ring

theorem coefficient_mode_meaning (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (m : Mode) (i j : Fin 3) (t r : ℝ) :
    evaluate (FreeSurfacePoloidalTriadTensorCoefficients.coefficients R Q U V m i j) t r=tensorDenominator R Q*
      physicalMode (amplitude U Q t) (temporal V R) i j r m := by
  cases m with
  | some m => exact tensorComponent_meaning R Q hR hQ U V m i j t r
  | none =>
    fin_cases i <;> fin_cases j <;>
      simp [FreeSurfacePoloidalTriadTensorCoefficients.coefficients,physicalMode,profile,meanComponent_meaning R Q hQ,meanPotential]
    ring

def finiteTensor (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (t : ℝ) (p : Point) (i j : Fin 3) : ℝ :=
  ∑ m : Mode,horizontalFactor i j m p.1*
    (evaluate (FreeSurfacePoloidalTriadTensorCoefficients.coefficients R Q U V m i j) t p.2/tensorDenominator R Q)

theorem tensorDenominator_ne_zero (R Q : ℝ) (hR : R≠0) (hQ : Q≠0) :
    tensorDenominator R Q≠0 := by
  unfold tensorDenominator
  exact mul_ne_zero (mul_ne_zero (by norm_num) hR) (pow_ne_zero 2 hQ)

/-- Full field equality, with all seven waves, raw mean and all nine entries. -/
theorem actual_tensor_coefficients (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (t : ℝ) (p : Point) (i j : Fin 3) :
    completeTensor (amplitude U Q t) (temporal V R) p i j=finiteTensor R Q U V t p i j := by
  rw [completeTensor_modes]
  unfold finiteTensor
  simp_rw [coefficient_mode_meaning R Q hR hQ]
  simp [tensorDenominator_ne_zero R Q hR hQ]

def historyNumerators (a b : Coeff) (duration Q : ℝ) : AffineNumerators :=
  fun i => ![Q*a i,Q*duration*b i]
def rateNumerators (b : Coeff) (R : ℝ) : Coeff := R • b

theorem amplitude_history (a b : Coeff) (duration Q : ℝ) (hQ : Q≠0) (t : ℝ) :
    amplitude (historyNumerators a b duration Q) Q t=a+(duration*t) • b := by
  funext i
  simp [amplitude,historyNumerators,affineEvaluate]
  field_simp
theorem temporal_rate (b : Coeff) (R : ℝ) (hR : R≠0) : temporal (rateNumerators b R) R=b := by
  funext i
  simp [temporal,rateNumerators,hR]

theorem actual_normalized_history (a b : Coeff) (duration R Q : ℝ)
    (hR : R≠0) (hQ : Q≠0) (t : ℝ) (p : Point) (i j : Fin 3) :
    completeTensor (a+(duration*t) • b) b p i j=
      finiteTensor R Q (historyNumerators a b duration Q) (rateNumerators b R) t p i j := by
  simpa only [amplitude_history a b duration Q hQ,temporal_rate b R hR] using
    actual_tensor_coefficients R Q hR hQ (historyNumerators a b duration Q) (rateNumerators b R) t p i j

theorem actual_absolute_history (a b : Coeff) (start duration R Q t : ℝ)
    (hD : duration≠0) (hR : R≠0) (hQ : Q≠0) (p : Point) (i j : Fin 3) :
    completeTensor (a+(t-start) • b) b p i j=
      finiteTensor R Q (historyNumerators a b duration Q) (rateNumerators b R) ((t-start)/duration) p i j := by
  have normalized := actual_normalized_history a b duration R Q hR hQ ((t-start)/duration) p i j
  simpa only [mul_div_cancel₀ _ hD] using normalized

theorem finiteTensor_series (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (t : ℝ) (p : Point) (i j : Fin 3) :
    finiteTensor R Q U V t p i j=
      (if i=2 ∧ j=2 then evaluate (meanComponent R U) t p.2/tensorDenominator R Q else 0)+
      series
        (fun m => if cosineEntry i j then evaluate (tensorComponent R Q U V m i j) t p.2/tensorDenominator R Q else 0)
        (fun m => if cosineEntry i j then 0 else evaluate (tensorComponent R Q U V m i j) t p.2/tensorDenominator R Q) p.1 := by
  simp only [finiteTensor,Fintype.sum_option,FreeSurfacePoloidalTriadTensorCoefficients.coefficients,
    horizontalFactor,one_mul,series]
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro m _
    by_cases h : cosineEntry i j <;> simp [h,mul_comm]

theorem finiteTensor_continuous (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (t : ℝ) (i j : Fin 3) :
    Continuous (fun p => finiteTensor R Q U V t p i j) := by
  have same : (fun p => finiteTensor R Q U V t p i j)=
      fun p => completeTensor (amplitude U Q t) (temporal V R) p i j := by
    funext p
    exact (actual_tensor_coefficients R Q hR hQ U V t p i j).symm
  rw [same]
  exact FreeSurfacePoloidalTriadUpper.completeTensor_continuous _ _ i j

theorem entry_horizontal_square (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (t r : ℝ) (i j : Fin 3) :
    horizontalIntegral (fun p => finiteTensor R Q U V t (p,r) i j^2)=
      (if i=2 ∧ j=2 then (evaluate (meanComponent R U) t r/tensorDenominator R Q)^2 else 0)+
      (∑ m : Fin 7,(evaluate (tensorComponent R Q U V m i j) t r/tensorDenominator R Q)^2)/2 := by
  simp_rw [finiteTensor_series]
  rw [FreeSurfacePoloidalTriadUpperFixture.horizontal_mean_square]
  have mean (n : ℝ) : (if i=2 ∧ j=2 then n else 0)^2=
      if i=2 ∧ j=2 then n^2 else 0 := by split_ifs <;> simp
  rw [mean]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : cosineEntry i j <;> simp [h]

theorem tensor_horizontal_square (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (t r : ℝ) :
    horizontalIntegral (fun p => ∑ i,∑ j,finiteTensor R Q U V t (p,r) i j^2)=
      (evaluate (meanComponent R U) t r)^2/(tensorDenominator R Q)^2+
      (∑ i,∑ j,∑ m : Fin 7,(evaluate (tensorComponent R Q U V m i j) t r)^2)/(2*(tensorDenominator R Q)^2) := by
  have smooth (i j : Fin 3) : Continuous (fun p : ℝ×ℝ => finiteTensor R Q U V t (p,r) i j) :=
    (finiteTensor_continuous R Q hR hQ U V t i j).comp (continuous_id.prodMk continuous_const)
  rw [horizontal_sum _ (fun i => continuous_finsetSum _ (fun j _ => (smooth i j).pow 2))]
  have row (i : Fin 3) : horizontalIntegral (fun p => ∑ j,finiteTensor R Q U V t (p,r) i j^2)=
      ∑ j,horizontalIntegral (fun p => finiteTensor R Q U V t (p,r) i j^2) :=
    horizontal_sum _ (fun j => (smooth i j).pow 2)
  simp_rw [row,entry_horizontal_square,Finset.sum_add_distrib,div_pow,Finset.sum_div]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const_zero,div_eq_mul_inv,mul_inv_rev]
  ring

def depthSquare (p : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial) (t : ℝ) : ℝ :=
  ∫ r in Icc (0:ℝ) 1,evaluate p t r^2

@[fun_prop] theorem depthSquare_continuous (p : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial) :
    Continuous (depthSquare p) := by
  have same : depthSquare p=fun t => ∑ u : Index,∑ v : Index,
      p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)/(u.2.val+v.2.val+1:ℝ) := by
    funext t
    exact depth_square_integral p t
  rw [same]
  fun_prop

theorem depthSquare_integral (p : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial) :
    (∫ t in Icc (0:ℝ) 1,depthSquare p t)=squareMoment p := spacetime_square_integral p

def completeMoment (R Q : ℝ) (U : AffineNumerators) (V : Coeff) : ℝ :=
  (∑ m : Fin 7,∑ i,∑ j,scaledSquareMoment (tensorComponent R Q U V m i j))+
    2*scaledSquareMoment (meanComponent R U)

theorem triple_sum_rotate (g : Fin 7 → Fin 3 → Fin 3 → ℝ) :
    (∑ i,∑ j,∑ m,g m i j)=∑ m,∑ i,∑ j,g m i j := by
  calc
    _ = ∑ i,∑ m,∑ j,g m i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem completeMoment_eq (R Q : ℝ) (U : AffineNumerators) (V : Coeff) :
    completeMoment R Q U V=(momentLCM:ℝ)*
      ((∑ i,∑ j,∑ m : Fin 7,squareMoment (tensorComponent R Q U V m i j))+
        2*squareMoment (meanComponent R U)) := by
  rw [completeMoment,triple_sum_rotate]
  simp only [scaledSquareMoment_eq,mul_add,Finset.mul_sum]
  ring

theorem majorant_depth_integrals (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (t : ℝ) :
    squaredWorkMajorant (amplitude U Q t) (temporal V R)=
      depthSquare (meanComponent R U) t/(2*(tensorDenominator R Q)^2)+
      (∑ i,∑ j,∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t)/(4*(tensorDenominator R Q)^2) := by
  have smooth : Continuous (fun p : Point => ∑ i,∑ j,
      completeTensor (amplitude U Q t) (temporal V R) p i j^2) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (FreeSurfacePoloidalTriadUpper.completeTensor_continuous _ _ i j).pow 2))
  rw [squaredWorkMajorant_physical,FreeSurfaceTriadMoments.slabIntegral_fiber _ smooth]
  simp_rw [actual_tensor_coefficients R Q hR hQ,tensor_horizontal_square R Q hR hQ]
  have integrable (i j : Fin 3) (m : Fin 7) : IntegrableOn
      (fun r => evaluate (tensorComponent R Q U V m i j) t r^2) (Icc (0:ℝ) 1) :=
    (((evaluate_continuous _).comp (continuous_const.prodMk continuous_id)).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have mean : IntegrableOn (fun r => evaluate (meanComponent R U) t r^2) (Icc (0:ℝ) 1) :=
    (((evaluate_continuous _).comp (continuous_const.prodMk continuous_id)).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have sumIntegrable : IntegrableOn (fun r => ∑ i,∑ j,∑ m : Fin 7,
      evaluate (tensorComponent R Q U V m i j) t r^2) (Icc (0:ℝ) 1) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact integrable_finsetSum _ (fun m _ => integrable i j m)
  rw [integral_add (mean.div_const _) (sumIntegrable.div_const _),integral_div,integral_div]
  have sums : (∫ r in Icc (0:ℝ) 1,∑ i,∑ j,∑ m : Fin 7,
      evaluate (tensorComponent R Q U V m i j) t r^2)=
      ∑ i,∑ j,∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t := by
    rw [integral_finsetSum _ (by intro i _; exact integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun m _ => integrable i j m)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun m _ => integrable i j m))]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finsetSum _ (fun m _ => integrable i j m)
  rw [sums]
  change (depthSquare (meanComponent R U) t/(tensorDenominator R Q)^2+
    (∑ i,∑ j,∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t)/(2*(tensorDenominator R Q)^2))/2=_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem general_unit_moment (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) :
    (∫ t in Icc (0:ℝ) 1,squaredWorkMajorant (amplitude U Q t) (temporal V R))=
      completeMoment R Q U V/(4*(momentLCM:ℝ)*(tensorDenominator R Q)^2) := by
  simp_rw [majorant_depth_integrals R Q hR hQ]
  have mean : IntegrableOn (fun t : ℝ => depthSquare (meanComponent R U) t/(2*(tensorDenominator R Q)^2)) (Icc (0:ℝ) 1) :=
    ((depthSquare_continuous (meanComponent R U)).continuousOn.integrableOn_compact isCompact_Icc).div_const _
  have sum : IntegrableOn (fun t => (∑ i,∑ j,∑ m : Fin 7,
      depthSquare (tensorComponent R Q U V m i j) t)/(4*(tensorDenominator R Q)^2)) (Icc (0:ℝ) 1) :=
    (show Continuous (fun t => (∑ i,∑ j,∑ m : Fin 7,
      depthSquare (tensorComponent R Q U V m i j) t)/(4*(tensorDenominator R Q)^2)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add mean sum,integral_div,integral_div,depthSquare_integral]
  have sums : (∫ t in Icc (0:ℝ) 1,∑ i,∑ j,∑ m : Fin 7,
      depthSquare (tensorComponent R Q U V m i j) t)=
      ∑ i,∑ j,∑ m : Fin 7,squareMoment (tensorComponent R Q U V m i j) := by
    rw [integral_finsetSum _ (by intro i _; exact (show Continuous (fun t =>
      ∑ j,∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (by intro j _; exact (show Continuous (fun t =>
      ∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (by intro m _; exact
      (depthSquare_continuous _).continuousOn.integrableOn_compact isCompact_Icc)]
    exact Finset.sum_congr rfl (fun m _ => depthSquare_integral _)
  rw [sums,completeMoment_eq]
  norm_num [momentLCM]
  ring

/-- Exact absolute-time integral; the original temporal velocity remains fixed. -/
theorem general_affine_integral (a b : Coeff) (start duration R Q : ℝ)
    (hd : 0≤duration) (hR : R≠0) (hQ : Q≠0) :
    (∫ t in Icc start (start+duration),squaredWorkMajorant (a+(t-start) • b) b)=
      duration*completeMoment R Q (historyNumerators a b duration Q) (rateNumerators b R)/
        (4*(momentLCM:ℝ)*(tensorDenominator R Q)^2) := by
  rw [←FreeSurfaceTriadCellWork.physical_time_integral _ start duration hd]
  have same : (fun t => squaredWorkMajorant (a+(start+duration*t-start) • b) b)=
      fun t => squaredWorkMajorant (amplitude (historyNumerators a b duration Q) Q t)
        (temporal (rateNumerators b R) R) := by
    funext t
    rw [amplitude_history a b duration Q hQ,temporal_rate b R hR]
    congr 2
    ring
  rw [same,general_unit_moment R Q hR hQ]
  ring

theorem actual_projected_history_integral (a : Coeff) (start duration R Q : ℝ)
    (hd : 0≤duration) (hR : R≠0) (hQ : Q≠0) :
    (∫ t in Icc start (start+duration),squaredWorkMajorant
      (FreeSurfacePoloidalTriadAlgebra.coefficients a start t) (rate a))=
      duration*completeMoment R Q (historyNumerators a (rate a) duration Q) (rateNumerators (rate a) R)/
        (4*(momentLCM:ℝ)*(tensorDenominator R Q)^2) :=
  general_affine_integral a (rate a) start duration R Q hd hR hQ

/-- Producer raw ratio normalization: horizontal half and work-norm half
are both present. A later Young charge would introduce another half. -/
theorem raw_ratio_budget (a b : Coeff) (start R Q : ℝ) (numerator denominator : ℕ)
    (hd : denominator≠0) (hR : R≠0) (hQ : Q≠0) :
    (∫ t in Icc start (start+(numerator:ℝ)/denominator),squaredWorkMajorant (a+(t-start) • b) b)=
      (numerator:ℝ)*completeMoment R Q
        (historyNumerators a b ((numerator:ℝ)/denominator) Q) (rateNumerators b R)/
        (4*(momentLCM:ℝ)*(tensorDenominator R Q)^2*(denominator:ℝ)) := by
  have positive : (0:ℝ)<denominator := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [general_affine_integral a b start ((numerator:ℝ)/denominator) R Q
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt positive)) hR hQ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem all_compatible_work_bound (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (t : ℝ) (w : FreeSurfaceWeakPeriodic.WeakField)
    (hw : w∈FreeSurfaceWeakIntrinsicTrace.CompatibleWeakFields) :
    (action (amplitude U Q t) (temporal V R) w)^2≤
      (depthSquare (meanComponent R U) t/(2*(tensorDenominator R Q)^2)+
        (∑ i,∑ j,∑ m : Fin 7,depthSquare (tensorComponent R Q U V m i j) t)/(4*(tensorDenominator R Q)^2))*
      FreeSurfacePairedWork.dissipation w := by
  rw [←majorant_depth_integrals R Q hR hQ]
  exact all_test_work_bound _ _ w hw

theorem squareMoment_nonnegative (p : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial) :
    0≤squareMoment p := by
  rw [←spacetime_square_integral]
  exact integral_nonneg (fun t => integral_nonneg (fun r => sq_nonneg _))

theorem completeMoment_nonnegative (R Q : ℝ) (U : AffineNumerators) (V : Coeff) :
    0≤completeMoment R Q U V := by
  rw [completeMoment_eq]
  exact mul_nonneg (by norm_num [momentLCM])
    (add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun m _ => squareMoment_nonnegative _) (mul_nonneg (by norm_num) (squareMoment_nonnegative _)))

theorem pure_fixture_match (R Q : ℝ) (hR : R≠0) (hQ : Q≠0) :
    (1/60:ℝ)*completeMoment R Q
      (historyNumerators (FreeSurfacePoloidalTriadDiscriminator.pure 1)
        (rate (FreeSurfacePoloidalTriadDiscriminator.pure 1)) (1/60) Q)
      (rateNumerators (rate (FreeSurfacePoloidalTriadDiscriminator.pure 1)) R)/
      (4*(momentLCM:ℝ)*(tensorDenominator R Q)^2)=
        56723325509461579853/638366929200000000000 := by
  rw [←actual_projected_history_integral _ 0 (1/60) R Q (by norm_num) hR hQ]
  exact FreeSurfacePoloidalTriadUpperFixture.fixture_upper_integral 0

theorem retained_mean_highest (R : ℝ) (U : AffineNumerators) :
    meanComponent R U 2 6= -60*R*(U 3 1)^2 := by
  change (0:ℝ)+0+(-60*R)*(U 3 1*U 3 1)= -60*R*(U 3 1)^2
  ring

theorem highest_ordered_moment_weight : momentWeight (2,6) (2,6)=332640 := by decide

theorem accepted_depth_twelve_control (e : ℝ) :
    FreeSurfacePoloidalTriadUpperFixture.densityCoefficients 1 e 12=51/400 :=
  FreeSurfacePoloidalTriadUpperFixture.highest_depth_retained e

end
end Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments
