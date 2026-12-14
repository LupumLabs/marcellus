import Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial

/-! Exact normalized complete-tensor moments. Every ordered Cartesian entry
and every retained mean/wave profile is consumed; all cross terms are already
inside the 441-product square of that physical complete profile. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveBudget
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveWork
open FreeSurfaceSurfaceActiveStress FreeSurfaceSurfaceActiveUpper FreeSurfaceSurfaceActiveTensorLayout
open FreeSurfaceSurfaceActiveTensorPolynomial (coefficients coefficients_meaning)
open FreeSurfacePoloidalTriadTensorPolynomial (Polynomial Index squareMoment)
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Entry := Fin 3×Fin 3
abbrev TensorCoefficients := Entry → Mode → Polynomial
def weight : Mode → ℝ | none => 1/2 | some _ => 1/4
def depthMoment (p : Polynomial) (t : ℝ) : ℝ :=
  ∑ u : Index,∑ v : Index,p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)/(u.2.val+v.2.val+1:ℝ)
def density (Q : TensorCoefficients) (t r : ℝ) : ℝ :=
  ∑ e,∑ m,weight m*FreeSurfacePoloidalTriadTensorPolynomial.evaluate (Q e m) t r^2
def coefficientMajorant (Q : TensorCoefficients) (t : ℝ) : ℝ := ∫ r in Icc (0:ℝ) 1,density Q t r
def coefficientBudget (Q : TensorCoefficients) : ℝ := ∑ e,∑ m,weight m*squareMoment (Q e m)
def actualCoefficients (a b c : Coeff) (z v w n : Height) (s : Shear) : TensorCoefficients :=
  fun e => coefficients a b c z v w n s e.1 e.2
def unitBudget (a b c : Coeff) (z v w n : Height) (s : Shear) : ℝ :=
  coefficientBudget (actualCoefficients a b c z v w n s)

theorem unitIntegral_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i,Continuous (f i)) :
    (∫ r in Icc (0:ℝ) 1,∑ i,f i r)=∑ i,∫ r in Icc (0:ℝ) 1,f i r := by
  classical
  exact integral_finsetSum _ (fun i _ => (hf i).continuousOn.integrableOn_compact isCompact_Icc)

theorem depthMoment_continuous (p : Polynomial) : Continuous (depthMoment p) := by
  unfold depthMoment
  fun_prop
theorem depthMoment_meaning (p : Polynomial) (t : ℝ) :
    (∫ r in Icc (0:ℝ) 1,FreeSurfacePoloidalTriadTensorPolynomial.evaluate p t r^2)=depthMoment p t :=
  FreeSurfacePoloidalTriadTensorPolynomial.depth_square_integral p t
theorem depthMoment_integral (p : Polynomial) :
    (∫ t in Icc (0:ℝ) 1,depthMoment p t)=squareMoment p := by
  simp_rw [←depthMoment_meaning]
  exact FreeSurfacePoloidalTriadTensorPolynomial.spacetime_square_integral p

theorem polynomial_depth_continuous (p : Polynomial) (t : ℝ) :
    Continuous (fun r => FreeSurfacePoloidalTriadTensorPolynomial.evaluate p t r) :=
  (FreeSurfacePoloidalTriadTensorPolynomial.evaluate_continuous p).comp
    (continuous_const.prodMk continuous_id)

theorem coefficientMajorant_formula (Q : TensorCoefficients) (t : ℝ) :
    coefficientMajorant Q t=∑ e,∑ m,weight m*depthMoment (Q e m) t := by
  unfold coefficientMajorant density
  rw [unitIntegral_sum _ (fun e => continuous_finsetSum _ (fun m _ =>
    ((polynomial_depth_continuous (Q e m) t).pow 2).const_mul (weight m)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [unitIntegral_sum _ (fun m => ((polynomial_depth_continuous (Q e m) t).pow 2).const_mul (weight m))]
  simp_rw [integral_const_mul,depthMoment_meaning]

theorem coefficientMajorant_continuous (Q : TensorCoefficients) : Continuous (coefficientMajorant Q) := by
  change Continuous (fun t : ℝ => coefficientMajorant Q t)
  simp_rw [coefficientMajorant_formula]
  exact continuous_finsetSum _ (fun e _ => continuous_finsetSum _ (fun m _ =>
    (depthMoment_continuous (Q e m)).const_mul (weight m)))

theorem coefficientBudget_meaning (Q : TensorCoefficients) :
    (∫ t in Icc (0:ℝ) 1,coefficientMajorant Q t)=coefficientBudget Q := by
  simp_rw [coefficientMajorant_formula]
  rw [unitIntegral_sum _ (fun e => continuous_finsetSum _ (fun m _ =>
    (depthMoment_continuous (Q e m)).const_mul (weight m)))]
  unfold coefficientBudget
  apply Finset.sum_congr rfl
  intro e _
  rw [unitIntegral_sum _ (fun m => (depthMoment_continuous (Q e m)).const_mul (weight m))]
  simp_rw [integral_const_mul,depthMoment_integral]

theorem half_weighted_modes (f : Mode → ℝ) :
    (f none+∑ m : Fin 8,f (some m)/2)/2=∑ m : Mode,weight m*f m := by
  rw [Fintype.sum_option]
  simp [weight,Fin.sum_univ_succ]
  ring

theorem actual_majorant_meaning (a b c : Coeff) (z v w n : Height) (s : Shear) (t : ℝ) :
    squaredWorkMajorant (a+t • c) b (z+t • v+t^2 • w) n s=
      coefficientMajorant (actualCoefficients a b c z v w n s) t := by
  rw [squaredWorkMajorant_physical,FreeSurfaceTriadMoments.slabIntegral_fiber _
    (continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (completeTensor_continuous (a+t • c) b (z+t • v+t^2 • w) n s i j).pow 2)))]
  rw [←integral_div]
  unfold coefficientMajorant
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun r => by
    change (horizontalIntegral (fun x => ∑ i,∑ j,
      completeTensor (a+t • c) b (z+t • v+t^2 • w) n s (x,r) i j^2))/2=
        density (actualCoefficients a b c z v w n s) t r
    have smooth (i j : Fin 3) : Continuous (fun x : ℝ×ℝ =>
        completeTensor (a+t • c) b (z+t • v+t^2 • w) n s (x,r) i j) :=
      (completeTensor_continuous (a+t • c) b (z+t • v+t^2 • w) n s i j).comp
        (continuous_id.prodMk continuous_const)
    rw [FreeSurfacePoloidalTriadMoments.horizontal_sum
      (fun i x => ∑ j,completeTensor (a+t • c) b (z+t • v+t^2 • w) n s (x,r) i j^2)
      (fun i => continuous_finsetSum _ (fun j _ => (smooth i j).pow 2))]
    have row (i : Fin 3) :
        horizontalIntegral (fun x => ∑ j,completeTensor (a+t • c) b (z+t • v+t^2 • w) n s (x,r) i j^2)=
          ∑ j,horizontalIntegral (fun x => completeTensor (a+t • c) b (z+t • v+t^2 • w) n s (x,r) i j^2) :=
      FreeSurfacePoloidalTriadMoments.horizontal_sum _ (fun j => (smooth i j).pow 2)
    simp_rw [row,tensor_horizontal_square,Finset.sum_div]
    unfold density
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [←half_weighted_modes]
    simp only [actualCoefficients,coefficients_meaning])

theorem unitBudget_meaning (a b c : Coeff) (z v w n : Height) (s : Shear) :
    (∫ t in Icc (0:ℝ) 1,squaredWorkMajorant (a+t • c) b (z+t • v+t^2 • w) n s)=
      unitBudget a b c z v w n s := by
  simp_rw [actual_majorant_meaning]
  exact coefficientBudget_meaning _
theorem actual_majorant_continuous (a b c : Coeff) (z v w n : Height) (s : Shear) :
    Continuous (fun t : ℝ => squaredWorkMajorant (a+t • c) b (z+t • v+t^2 • w) n s) := by
  simp_rw [actual_majorant_meaning]
  exact coefficientMajorant_continuous _

end
end Navier.Semantics.FreeSurfaceSurfaceActiveBudget
