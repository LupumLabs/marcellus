import Navier.Semantics.FreeSurfaceTensorWorkDual

/-! Continuity of the original triad's actual L2 tensor history. The already
proved three-by-five time/depth coefficients give a finite L2 polynomial;
this is then inserted into the full compatible-test dual theorem. -/
namespace Navier.Semantics.FreeSurfaceTensorWorkDualHistory
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial FreeSurfacePairedWork
open FreeSurfaceWeakTimeWork FreeSurfaceTensorWorkDual
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

private theorem separated_evaluate (p : Polynomial) (s r c : ℝ) :
    evaluate p s r*c=∑ k,s^k.val*((∑ d,p k d*r^d.val)*c) := by
  unfold evaluate
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Fixed spatial coefficients of the actual complete tensor on a unit-slope
parameterization; the physical time is restored by s=t-start. -/
def timeCoefficient (a b : Coeff) (k : Fin 3) (i j : Fin 3) (p : Point) : ℝ :=
  ∑ m, ((∑ d,cosinePolynomial a b 1 i j m k d*p.2^d.val)*
    Real.cos (phase m p.1.1 p.1.2)+
    (∑ d,sinePolynomial a b 1 i j m k d*p.2^d.val)*
    Real.sin (phase m p.1.1 p.1.2))

theorem timeCoefficient_continuous (a b : Coeff) (k : Fin 3) (i j : Fin 3) :
    Continuous (timeCoefficient a b k i j) := by
  unfold timeCoefficient phase
  fun_prop

def timeCoefficientL2 (a b : Coeff) (k : Fin 3) : TensorL2 :=
  tensorL2 (timeCoefficient a b k) (timeCoefficient_continuous a b k)

theorem completeTensor_time_expansion (a b : Coeff) (s : ℝ) (p : Point) (i j : Fin 3) :
    completeTensor (affine a b 1 s) b p.1.1 p.1.2 p.2 i j=
      ∑ k,s^k.val*timeCoefficient a b k i j p := by
  rw [tensor_synthesis]
  simp_rw [←cosinePolynomial_evaluate,←sinePolynomial_evaluate,separated_evaluate]
  simp only [←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold timeCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem slabL2_of_equal (f g : Point → ℝ) (hf : Continuous f) (hg : Continuous g)
    (same : f=g) : slabL2 f hf=slabL2 g hg := by
  cases same
  rfl

private theorem slabL2_sum_three (f : Fin 3 → Point → ℝ) (continuous : ∀ k,Continuous (f k)) :
    slabL2 (fun p => ∑ k,f k p) (continuous_finsetSum _ (fun k _ => continuous k))=
      ∑ k,slabL2 (f k) (continuous k) := by
  calc
    slabL2 (fun p => ∑ k,f k p) _=
        slabL2 (fun p => f 0 p+(f 1 p+f 2 p))
          ((continuous 0).add ((continuous 1).add (continuous 2))) := by
      apply slabL2_of_equal
      funext p
      simp [Fin.sum_univ_succ]
    _ = slabL2 (f 0) (continuous 0)+
        (slabL2 (f 1) (continuous 1)+slabL2 (f 2) (continuous 2)) := by
      exact (slabL2_add _ _ (continuous 0) ((continuous 1).add (continuous 2))).trans
        (congrArg (fun q => slabL2 (f 0) (continuous 0)+q)
          (slabL2_add _ _ (continuous 1) (continuous 2)))
    _ = ∑ k,slabL2 (f k) (continuous k) := by simp [Fin.sum_univ_succ]

private theorem slabL2_time_expansion (a b : Coeff) (s : ℝ) (i j : Fin 3) :
    slabL2 (fun p => completeTensor (affine a b 1 s) b p.1.1 p.1.2 p.2 i j)
      (completeTensor_continuous _ _ i j)=
      ∑ k,s^k.val • slabL2 (timeCoefficient a b k i j) (timeCoefficient_continuous a b k i j) := by
  have same : (fun p : Point => completeTensor (affine a b 1 s) b p.1.1 p.1.2 p.2 i j)=
      (fun p => ∑ k,s^k.val*timeCoefficient a b k i j p) :=
    funext (fun p => completeTensor_time_expansion a b s p i j)
  have expanded : slabL2 (fun p => ∑ k,s^k.val*timeCoefficient a b k i j p)
      (continuous_finsetSum _ (fun k _ => continuous_const.mul (timeCoefficient_continuous a b k i j)))=
      ∑ k,s^k.val • slabL2 (timeCoefficient a b k i j) (timeCoefficient_continuous a b k i j) := by
    rw [slabL2_sum_three]
    apply Finset.sum_congr rfl
    intro k _
    exact slabL2_smul _ _ _
  have equalL2 : slabL2 (fun p => completeTensor (affine a b 1 s) b p.1.1 p.1.2 p.2 i j)
      (completeTensor_continuous _ _ i j)=
      slabL2 (fun p => ∑ k,s^k.val*timeCoefficient a b k i j p)
        (continuous_finsetSum _ (fun k _ => continuous_const.mul (timeCoefficient_continuous a b k i j))) := by
    congr 1
  exact equalL2.trans expanded

theorem completeTensorL2_time_expansion (a b : Coeff) (s : ℝ) :
    completeTensorL2 (affine a b 1 s) b=∑ k,s^k.val • timeCoefficientL2 a b k := by
  apply PiLp.ext
  intro ij
  simpa only [completeTensorL2,timeCoefficientL2,tensorL2,PiLp.toLp_apply,
    Fin.sum_univ_succ,Fin.sum_univ_zero,PiLp.add_apply,PiLp.zero_apply,PiLp.smul_apply,add_zero]
    using slabL2_time_expansion a b s ij.1 ij.2

theorem completeTensorL2_affine_continuous (a b : Coeff) :
    Continuous (fun s => completeTensorL2 (affine a b 1 s) b) := by
  have same : (fun s => completeTensorL2 (affine a b 1 s) b)=
      (fun s => ∑ k,s^k.val • timeCoefficientL2 a b k) :=
    funext (completeTensorL2_time_expansion a b)
  rw [same]
  exact continuous_finsetSum _ (fun k _ => (continuous_id.pow k.val).smul continuous_const)

theorem completeTensorL2_history_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => completeTensorL2 (coefficients a start t) (rate a)) := by
  have same (t : ℝ) : coefficients a start t=affine a (rate a) 1 (t-start) := by
    funext i
    simp [coefficients,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [same]
  exact (completeTensorL2_affine_continuous a (rate a)).comp
    (continuous_id.sub continuous_const)

theorem signedTensor_history_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => signedTensor (coefficients a start t) (rate a)) :=
  (completeTensorL2_history_continuous a start).neg

/-- The old full quotient supremum now has continuity from the actual tensor
history, without a separate dual-history measurability premise. -/
theorem original_dualIntegrand_continuous (a : Coeff) (start : ℝ) :
    Continuous (FreeSurfacePairedWorkTime.dualIntegrand a start) := by
  change Continuous (fun t => FreeSurfacePairedWorkDual.dualSquared (coefficients a start t) (rate a))
  have result := dualSquared_history_continuous _ (signedTensor_history_continuous a start)
  simpa only [signedTensor_dualSquared] using result

theorem original_dualIntegrand_measurable (a : Coeff) (start : ℝ) :
    Measurable (FreeSurfacePairedWorkTime.dualIntegrand a start) :=
  (original_dualIntegrand_continuous a start).measurable

theorem original_dualIntegrand_aestronglyMeasurable (a : Coeff) (start duration : ℝ) :
    AEStronglyMeasurable (FreeSurfacePairedWorkTime.dualIntegrand a start)
      (cellMeasure start duration) :=
  (original_dualIntegrand_continuous a start).aestronglyMeasurable

theorem original_dualIntegrand_integrable (a : Coeff) (start duration : ℝ) :
    Integrable (FreeSurfacePairedWorkTime.dualIntegrand a start) (cellMeasure start duration) :=
  (original_dualIntegrand_continuous a start).continuousOn.integrableOn_compact isCompact_Icc

end
end Navier.Semantics.FreeSurfaceTensorWorkDualHistory
