import Navier.Semantics.FreeSurfaceWeakStressGreen

/-! The original physical acceleration-plus-viscous work bound on independent
periodic distributional weak fields with explicit zero bottom moment trace.
The frozen horizontal area normalization and factor-two strain convention are
retained. Ordinary periodic trace separation is a separate obligation.
-/
namespace Navier.Semantics.FreeSurfaceWeakPhysicalWork
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakSlabLift FreeSurfaceWeakSlabMoments FreeSurfaceWeakPeriodic
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def coordinateJet (v : Fin 3 → SlabL2) (D : Fin 3 → Fin 3 → SlabL2) : Jet :=
  (WithLp.toLp 2 v, WithLp.toLp 2 (fun ij => D ij.1 ij.2),
    WithLp.toLp 2 (fun i => topTrace (v i) (D i 2)))

def weakJet (w : WeakField) : Jet := coordinateJet w.value w.derivative

def HasZeroBottom (w : WeakField) : Prop :=
  ∀ i, bottomTrace (w.value i) (w.derivative i 2)=0

def auxiliaryTensorL2 (a b : Coeff) : TensorL2 :=
  tensorL2 (fun i j p => stress a b p.1.1 p.1.2 p.2 i j) (stress_continuous a b)

theorem coefficient_inner (f : Point → ℝ) (hf : Continuous f) (u : SlabL2) :
    inner ℝ (slabL2 f hf) u = ∫ p, f p*u p ∂slabMeasure := by
  rw [real_l2_inner]
  apply integral_congr_ae
  filter_upwards [(continuous_memLp hf).coeFn_toLp] with p hp
  change slabL2 f hf p = f p at hp
  rw [hp]

theorem acceleration_action (a b : Coeff) (w : WeakField) :
    inner ℝ (accelerationL2 a b) (weakJet w).velocity =
      ∑ i, ∫ p, acceleration a b p.1.1 p.1.2 p.2 i*w.value i p ∂slabMeasure := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact coefficient_inner _ (acceleration_continuous a b i) (w.value i)

theorem auxiliary_action (a b : Coeff) (w : WeakField) :
    inner ℝ (auxiliaryTensorL2 a b) (weakJet w).derivative =
      ∑ i, ∑ j, ∫ p, stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p ∂slabMeasure := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact coefficient_inner _ (stress_continuous a b i j) (w.derivative i j)

theorem acceleration_green_component (a b : Coeff) (w : WeakField)
    (bottom : HasZeroBottom w) (i : Fin 3) :
    (∫ p, acceleration a b p.1.1 p.1.2 p.2 i*w.value i p ∂slabMeasure) =
      ∑ j, ∫ p, stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p ∂slabMeasure := by
  have total := Finset.sum_eq_zero (s := Finset.univ) (fun j _ =>
    FreeSurfaceWeakStressGreen.green_component a b w bottom i j)
  rw [Finset.sum_add_distrib] at total
  have divergence :
      (∑ j, ∫ p, stressDerivative a b p.1.1 p.1.2 p.2 i j j*w.value i p ∂slabMeasure) =
        -(∫ p, acceleration a b p.1.1 p.1.2 p.2 i*w.value i p ∂slabMeasure) := by
    rw [← integral_finsetSum (f := fun j p =>
      stressDerivative a b p.1.1 p.1.2 p.2 i j j*w.value i p) _
      (fun j _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
        (stressDerivative_continuous a b i j j) (w.value i))]
    simp_rw [← Finset.sum_mul, stress_divergence, neg_mul, integral_neg]
  rw [divergence] at total
  linarith

theorem acceleration_green (a b : Coeff) (w : WeakField) (bottom : HasZeroBottom w) :
    inner ℝ (accelerationL2 a b) (weakJet w).velocity =
      inner ℝ (auxiliaryTensorL2 a b) (weakJet w).derivative := by
  rw [acceleration_action, auxiliary_action]
  apply Finset.sum_congr rfl
  intro i _
  exact acceleration_green_component a b w bottom i

theorem tensor_inner_strain (T D : TensorL2) (symmetric : ∀ i j, T (i,j)=T (j,i)) :
    inner ℝ T (strainL2 D) = inner ℝ T D := by
  have swapped : (∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (T (i,j)) (D (j,i))) =
      ∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (T (i,j)) (D (i,j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symmetric j i]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    inner ℝ (T (i,j)) ((1/2:ℝ) • (D (i,j)+D (j,i)))) = _
  simp_rw [inner_smul_right, inner_add_right, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [swapped]
  ring

theorem auxiliary_symmetric (a b : Coeff) (i j : Fin 3) :
    auxiliaryTensorL2 a b (i,j) = auxiliaryTensorL2 a b (j,i) := by
  apply Lp.ext
  filter_upwards [(continuous_memLp (stress_continuous a b i j)).coeFn_toLp,
    (continuous_memLp (stress_continuous a b j i)).coeFn_toLp] with p hij hji
  change slabL2 (fun z : Point => stress a b z.1.1 z.1.2 z.2 i j) (stress_continuous a b i j) p =
    slabL2 (fun z : Point => stress a b z.1.1 z.1.2 z.2 j i) (stress_continuous a b j i) p
  change slabL2 (fun z : Point => stress a b z.1.1 z.1.2 z.2 i j) (stress_continuous a b i j) p =
    stress a b p.1.1 p.1.2 p.2 i j at hij
  change slabL2 (fun z : Point => stress a b z.1.1 z.1.2 z.2 j i) (stress_continuous a b j i) p =
    stress a b p.1.1 p.1.2 p.2 j i at hji
  rw [hij, hji, stress_symmetric]

theorem completeTensor_split (a b : Coeff) :
    completeTensorL2 a b = viscousL2 a+auxiliaryTensorL2 a b := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  rfl

theorem physical_green (a b : Coeff) (w : WeakField) (bottom : HasZeroBottom w) :
    physicalWork a b (weakJet w)=stressWork a b (weakJet w) := by
  have symmetry := tensor_inner_strain (auxiliaryTensorL2 a b) (weakJet w).derivative
    (auxiliary_symmetric a b)
  unfold physicalWork stressWork
  rw [acceleration_green a b w bottom, ← symmetry, completeTensor_split, inner_add_left]
  ring

theorem complete_work_bound (a b : Coeff) (w : WeakField) (bottom : HasZeroBottom w) :
    (physicalWork a b (weakJet w))^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 (weakJet w).derivative‖^2) := by
  rw [physical_green a b w bottom, stressWork]
  have h := norm_inner_le_norm (𝕜 := ℝ) (completeTensorL2 a b) (strainL2 (weakJet w).derivative)
  have hn := sq_le_sq₀ (norm_nonneg (inner ℝ (completeTensorL2 a b)
    (strainL2 (weakJet w).derivative)))
    (mul_nonneg (norm_nonneg (completeTensorL2 a b))
      (norm_nonneg (strainL2 (weakJet w).derivative))) |>.2 h
  have hs : (inner ℝ (completeTensorL2 a b) (strainL2 (weakJet w).derivative))^2 ≤
      ‖completeTensorL2 a b‖^2*‖strainL2 (weakJet w).derivative‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hn
  have scale := mul_le_mul_of_nonneg_left hs (sq_nonneg (period^(-2:ℤ)))
  nlinarith only [scale]

end
end Navier.Semantics.FreeSurfaceWeakPhysicalWork
