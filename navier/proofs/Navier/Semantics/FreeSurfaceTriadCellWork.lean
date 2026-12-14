import Navier.Semantics.FreeSurfaceTriadPolynomial

/-! The integrated complete-work inequality on one affine physical time cell.
The spatial insertion class is named verbatim and is not silently identified
with a separately defined conventional distributional H1 space. -/
namespace Navier.Semantics.FreeSurfaceTriadCellWork
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section

def timeMeasure : Measure ℝ := volume.restrict (Icc 0 1)

theorem squaredWorkMajorant_nonneg (a b : Coeff) : 0≤squaredWorkMajorant a b := by
  unfold squaredWorkMajorant
  exact mul_nonneg (div_nonneg (zpow_nonneg period_pos.le _) (by norm_num)) (sq_nonneg _)

theorem squaredWorkMajorant_affine_continuous (a b : Coeff) (duration : ℝ) :
    Continuous (fun s => squaredWorkMajorant (affine a b duration s) b) := by
  have same : (fun s => squaredWorkMajorant (affine a b duration s) b)=
      fun s => (1/4:ℝ)*∑ i,∑ j,∫ r in Icc (0:ℝ) 1,
        ∑ m,polynomialSquares a b duration i j m (s,r) := by
    funext s
    rw [squaredWorkMajorant_eq_horizontal_modes]
    simp only [polynomialSquares,cosinePolynomial_evaluate,sinePolynomial_evaluate]
  rw [same]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact inner_integral_continuous (continuous_finsetSum _ (fun m _ =>
    polynomialSquares_continuous a b duration i j m))

theorem continuous_time_memLp {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 timeMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

def timeL2 (f : ℝ → ℝ) (hf : MemLp f 2 timeMeasure) : Lp ℝ 2 timeMeasure := hf.toLp f

theorem timeL2_norm_sq (f : ℝ → ℝ) (hf : MemLp f 2 timeMeasure) :
    ‖timeL2 f hf‖^2=∫ s,f s^2 ∂timeMeasure := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with s hs
  change inner ℝ (hf.toLp f s) (hf.toLp f s)=_
  rw [hs]
  simp [pow_two]

theorem timeL2_inner (f g : ℝ → ℝ) (hf : MemLp f 2 timeMeasure) (hg : MemLp g 2 timeMeasure) :
    inner ℝ (timeL2 f hf) (timeL2 g hg)=∫ s,f s*g s ∂timeMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with s hs ht
  change inner ℝ (hf.toLp f s) (hg.toLp g s)=_
  rw [hs,ht]
  simp [mul_comm]

theorem absolute_time_identity (a : Coeff) (start duration s : ℝ) :
    coefficients a start (start+duration*s)=affine a (rate a) duration s := by
  funext i
  simp only [coefficients,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem physical_time_integral (f : ℝ → ℝ) (start duration : ℝ) (hd : 0≤duration) :
    duration*(∫ s in Icc (0:ℝ) 1,f (start+duration*s))=
      ∫ t in Icc start (start+duration),f t := by
  have normalized : (∫ s in Icc (0:ℝ) 1,f (start+duration*s))=
      ∫ s in (0:ℝ)..1,f (start+duration*s) := by
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have physical : (∫ t in start..start+duration,f t)=
      ∫ t in Icc start (start+duration),f t := by
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith : start≤start+duration)]
  rw [normalized]
  simpa only [smul_eq_mul,mul_zero,mul_one,add_zero,physical] using
    intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) f duration start

/-- `duration` is physical seconds. The independent work action is integrated
on the original cell, with the exact change-of-time factor retained. Temporal
measurability is explicit; no residual-norm or density certificate is assumed. -/
theorem integrated_work_bound (a b : Coeff) (duration : ℝ) (_hd : 0≤duration)
    (w : ℝ → Jet) (hw : Continuous w)
    (compatible : ∀ s∈Icc (0:ℝ) 1,w s∈CompatibleTestSpace)
    (work_measurable : AEStronglyMeasurable
      (fun s => physicalWork (affine a b duration s) b (w s)) timeMeasure) :
    (duration*(∫ s,physicalWork (affine a b duration s) b (w s) ∂timeMeasure))^2 ≤
      cellBudget a b duration*(duration*(∫ s,
        2*period^(-2:ℤ)*‖strainL2 (w s).derivative‖^2 ∂timeMeasure)) := by
  let A : ℝ → ℝ := fun s => Real.sqrt (squaredWorkMajorant (affine a b duration s) b)
  let B : ℝ → ℝ := fun s => Real.sqrt (2*period^(-2:ℤ))*‖strainL2 (w s).derivative‖
  let L : ℝ → ℝ := fun s => physicalWork (affine a b duration s) b (w s)
  have ha : Continuous A := (squaredWorkMajorant_affine_continuous a b duration).sqrt
  have hb : Continuous B := continuous_const.mul
    ((strainL2_continuous.comp (continuous_snd.fst.comp hw)).norm)
  have hA := continuous_time_memLp ha
  have hB := continuous_time_memLp hb
  have nonnegA (s : ℝ) : 0≤A s := Real.sqrt_nonneg _
  have nonnegB (s : ℝ) : 0≤B s := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have scale_nonneg : 0≤2*period^(-2:ℤ) := mul_nonneg (by norm_num) (zpow_nonneg period_pos.le _)
  have pointwise : ∀ᵐ s∂timeMeasure, |L s|≤A s*B s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have bound := compatible_work_bound (compatible s hs) (affine a b duration s) b
    have hAsq : A s^2=squaredWorkMajorant (affine a b duration s) b :=
      Real.sq_sqrt (squaredWorkMajorant_nonneg _ _)
    have hBsq : B s^2=2*period^(-2:ℤ)*‖strainL2 (w s).derivative‖^2 := by
      dsimp only [B]
      rw [mul_pow,Real.sq_sqrt scale_nonneg]
    have squares : (L s)^2≤(A s*B s)^2 := by
      simpa only [mul_pow,hAsq,hBsq,squaredWorkMajorant] using bound
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (nonnegA s) (nonnegB s))).mp
      (by simpa only [sq_abs] using squares)
  have product_integrable : Integrable (fun s => A s*B s) timeMeasure := hA.integrable_mul hB
  have hL : Integrable L timeMeasure := product_integrable.mono' work_measurable (by
    simpa only [Real.norm_eq_abs] using pointwise)
  have cauchy : |∫ s,L s ∂timeMeasure|≤‖timeL2 A hA‖*‖timeL2 B hB‖ := by
    calc
      |∫ s,L s ∂timeMeasure| ≤ ∫ s,|L s| ∂timeMeasure := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm L
      _ ≤ ∫ s,A s*B s ∂timeMeasure := integral_mono_ae hL.norm product_integrable pointwise
      _ = inner ℝ (timeL2 A hA) (timeL2 B hB) := (timeL2_inner A B hA hB).symm
      _ ≤ ‖timeL2 A hA‖*‖timeL2 B hB‖ := real_inner_le_norm _ _
  have squared : (∫ s,L s ∂timeMeasure)^2≤‖timeL2 A hA‖^2*‖timeL2 B hB‖^2 := by
    simpa only [sq_abs,mul_pow] using
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 cauchy
  have Asq : ‖timeL2 A hA‖^2=∫ s,squaredWorkMajorant (affine a b duration s) b ∂timeMeasure := by
    rw [timeL2_norm_sq]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => Real.sq_sqrt (squaredWorkMajorant_nonneg _ _))
  have Bsq : ‖timeL2 B hB‖^2=∫ s,2*period^(-2:ℤ)*‖strainL2 (w s).derivative‖^2 ∂timeMeasure := by
    rw [timeL2_norm_sq]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by dsimp [B]; rw [mul_pow,Real.sq_sqrt scale_nonneg])
  have final := mul_le_mul_of_nonneg_left squared (sq_nonneg duration)
  rw [Asq,Bsq] at final
  rw [←cellBudget_eq_integrated_majorant]
  change (duration*(∫ s,L s ∂timeMeasure))^2≤
    (duration*(∫ s,squaredWorkMajorant (affine a b duration s) b ∂timeMeasure))*
      (duration*(∫ s,2*period^(-2:ℤ)*‖strainL2 (w s).derivative‖^2 ∂timeMeasure))
  convert final using 1 <;> first | rfl | ring

/-- Actual absolute physical time, with the nonlinear Euler rate fixed by the
same initial coefficients. This is an all-test bound on the named compatible
C1 derivative/trace closure, with its temporal realization kept explicit. -/
theorem nonlinear_euler_work_bound (a : Coeff) (start duration : ℝ) (hd : 0≤duration)
    (w : ℝ → Jet) (hw : Continuous w)
    (compatible : ∀ t∈Icc start (start+duration),w t∈CompatibleTestSpace)
    (work_measurable : AEStronglyMeasurable (fun s =>
      physicalWork (coefficients a start (start+duration*s)) (rate a)
        (w (start+duration*s))) timeMeasure) :
    (∫ t in Icc start (start+duration),physicalWork (coefficients a start t) (rate a) (w t))^2 ≤
      cellBudget a (rate a) duration*(∫ t in Icc start (start+duration),
        2*period^(-2:ℤ)*‖strainL2 (w t).derivative‖^2) := by
  have normalized_compatible (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      w (start+duration*s)∈CompatibleTestSpace := by
    apply compatible
    constructor <;> nlinarith [hs.1,hs.2]
  have normalized_measurable : AEStronglyMeasurable (fun s =>
      physicalWork (affine a (rate a) duration s) (rate a) (w (start+duration*s))) timeMeasure := by
    simpa only [absolute_time_identity] using work_measurable
  have bound := integrated_work_bound a (rate a) duration hd
    (fun s => w (start+duration*s)) (hw.comp (by fun_prop))
    normalized_compatible normalized_measurable
  have action_eq : (fun s =>
      physicalWork (affine a (rate a) duration s) (rate a) (w (start+duration*s)))=
      fun s => physicalWork (coefficients a start (start+duration*s)) (rate a) (w (start+duration*s)) := by
    funext s
    rw [absolute_time_identity]
  rw [action_eq] at bound
  change (duration*(∫ s in Icc (0:ℝ) 1,
    physicalWork (coefficients a start (start+duration*s)) (rate a) (w (start+duration*s))))^2≤
      cellBudget a (rate a) duration*(duration*(∫ s in Icc (0:ℝ) 1,
        2*period^(-2:ℤ)*‖strainL2 (w (start+duration*s)).derivative‖^2)) at bound
  rw [physical_time_integral (fun t => physicalWork (coefficients a start t) (rate a) (w t)) start duration hd,
    physical_time_integral (fun t => 2*period^(-2:ℤ)*‖strainL2 (w t).derivative‖^2) start duration hd] at bound
  exact bound

end
end Navier.Semantics.FreeSurfaceTriadCellWork
