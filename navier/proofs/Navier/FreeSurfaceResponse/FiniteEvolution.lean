import Navier.FreeSurfaceResponse.FiniteErrorTransport
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual finite matrix-exponential evolution in the explicit energy geometry.

Only the matrix algebra and exact finite ODE are identified here. The affine
augmentation constructs constant-forcing solutions; its norm is never assumed
contractive. No weak-matrix assembly, physical clock, numerical method, pressure
row or continuum observation is identified with these mathematical inputs.
-/

namespace Navier.FreeSurfaceResponse.FiniteEvolution

open Matrix FiniteErrorTransport
open scoped BigOperators Matrix.Norms.Operator

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def applyMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  ((Matrix.mulVecBilin ℝ ℝ).flip x).mkContinuous ‖x‖ (by
    intro A
    change ‖A *ᵥ x‖ ≤ ‖x‖ * ‖A‖
    simpa only [mul_comm] using Matrix.linfty_opNorm_mulVec A x)

private theorem applyMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (A : Matrix ι ι ℝ) : applyMatrix x A = A *ᵥ x := rfl

private def matrixFlow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x

private theorem matrixFlow_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) : matrixFlow A 0 x = x := by
  simp [matrixFlow, NormedSpace.exp_zero]

private theorem matrixFlow_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => matrixFlow A s x) (A *ᵥ matrixFlow A t x) t := by
  have derivative := (applyMatrix x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s => NormedSpace.exp (s • A) *ᵥ x)
    ((A * NormedSpace.exp (t • A)) *ᵥ x) t at derivative
  simpa only [matrixFlow, ← Matrix.mulVec_mulVec] using derivative

def homogeneousStep {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa t : ℝ) : State n →ₗ[ℝ] State n :=
  (NormedSpace.exp (t • generator M D e kappa)).mulVecLin

def homogeneous {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa t : ℝ) (x : State n) : State n :=
  homogeneousStep M D e kappa t x

theorem homogeneous_zero {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (x : State n) :
    homogeneous M D e kappa 0 x = x := by
  exact matrixFlow_zero (generator M D e kappa) x

theorem homogeneous_derivative {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa t : ℝ) (x : State n) :
    HasDerivAt (fun s => homogeneous M D e kappa s x)
      (generator M D e kappa *ᵥ homogeneous M D e kappa t x) t :=
  matrixFlow_derivative (generator M D e kappa) t x

theorem homogeneous_add {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa s t : ℝ) (x : State n) :
    homogeneous M D e kappa (s + t) x =
      homogeneous M D e kappa s (homogeneous M D e kappa t x) := by
  have commute : Commute (s • generator M D e kappa) (t • generator M D e kappa) :=
    ((Commute.refl _).smul_left s).smul_right t
  simp only [homogeneous, homogeneousStep, Matrix.mulVecLin_apply, add_smul,
    Matrix.exp_add_of_commute _ _ commute, Matrix.mulVec_mulVec]

private theorem energyPair_symmetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (x y : State n) :
    energyPair M kappa x y = energyPair M kappa y x := by
  have symmetric := energyMatrix_symmetric M kappa
    (Matrix.isHermitian_iff_isSymm.mp mass.isHermitian)
  unfold energyPair
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmetric, dotProduct_comm]

private theorem energyPair_derivative {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (x : ℝ → State n) (rate : State n) (t : ℝ)
    (derivative : HasDerivAt x rate t) :
    HasDerivAt (fun s => energyPair M kappa (x s) (x s))
      (energyPair M kappa rate (x t) + energyPair M kappa (x t) rate) t := by
  have coordinate := hasDerivAt_pi.mp derivative
  have expanded := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (coordinate i).mul (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (coordinate j).const_mul (energyMatrix M kappa i j))))
  simpa [energyPair, Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using expanded

private theorem homogeneous_pair_derivative {n : ℕ}
    (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n) (kappa : ℝ)
    (mass : M.PosDef) (positive : 0 < kappa) (x : ℝ → State n) (t : ℝ)
    (derivative : HasDerivAt x (generator M D e kappa *ᵥ x t) t) :
    HasDerivAt (fun s => energyPair M kappa (x s) (x s))
      (-2 * ((x t ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x t ∘ Sum.inl)))) t := by
  have result := energyPair_derivative M kappa x _ t derivative
  rw [energyPair_symmetric M kappa mass (generator M D e kappa *ᵥ x t) (x t),
    generator_pairing M D e kappa mass positive.ne'] at result
  convert result using 1
  ring

theorem homogeneous_energy_derivative {n : ℕ}
    (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n) (kappa : ℝ)
    (mass : M.PosDef) (positive : 0 < kappa) (t : ℝ) (x : State n) :
    HasDerivAt (fun s => energyNorm M kappa (homogeneous M D e kappa s x) ^ 2)
      (-2 * ((homogeneous M D e kappa t x ∘ Sum.inl) ⬝ᵥ
        (D *ᵥ (homogeneous M D e kappa t x ∘ Sum.inl)))) t := by
  have shape : (fun s => energyNorm M kappa (homogeneous M D e kappa s x) ^ 2) =
      fun s => energyPair M kappa (homogeneous M D e kappa s x)
        (homogeneous M D e kappa s x) := by
    funext s
    exact energyNorm_square M kappa mass positive _
  rw [shape]
  exact homogeneous_pair_derivative M D e kappa mass positive _ t
    (homogeneous_derivative M D e kappa t x)

theorem homogeneous_contraction {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (t : ℝ) (forward : 0 ≤ t) (x : State n) :
    energyNorm M kappa (homogeneous M D e kappa t x) ≤ energyNorm M kappa x := by
  have decreasing : Antitone (fun s => energyNorm M kappa
      (homogeneous M D e kappa s x) ^ 2) :=
    antitone_of_hasDerivAt_nonpos
      (fun s => homogeneous_energy_derivative M D e kappa mass positive s x) (by
        intro s
        change -2 * ((homogeneous M D e kappa s x ∘ Sum.inl) ⬝ᵥ
          (D *ᵥ (homogeneous M D e kappa s x ∘ Sum.inl))) ≤ 0
        have nonnegative : 0 ≤ (homogeneous M D e kappa s x ∘ Sum.inl) ⬝ᵥ
            (D *ᵥ (homogeneous M D e kappa s x ∘ Sum.inl)) := by
          simpa using viscous.dotProduct_mulVec_nonneg
            (homogeneous M D e kappa s x ∘ Sum.inl)
        nlinarith)
  have bound : energyNorm M kappa (homogeneous M D e kappa t x) ^ 2 ≤
      energyNorm M kappa (homogeneous M D e kappa 0 x) ^ 2 := decreasing forward
  rw [homogeneous_zero] at bound
  nlinarith [energyNorm_nonnegative M kappa (homogeneous M D e kappa t x),
    energyNorm_nonnegative M kappa x]

private theorem energy_antitone_on {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (T : ℝ) (x : ℝ → State n)
    (continuous : ContinuousOn x (Set.Icc 0 T))
    (derivative : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (generator M D e kappa *ᵥ x t) t) :
    AntitoneOn (fun t => energyPair M kappa (x t) (x t)) (Set.Icc 0 T) := by
  have continuousPair : Continuous (fun z : State n => energyPair M kappa z z) := by
    unfold energyPair Matrix.mulVec dotProduct
    fun_prop
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (continuousPair.comp_continuousOn continuous)
  · intro t inside
    have inside' : t ∈ Set.Ioo 0 T := by simpa only [interior_Icc] using inside
    exact (homogeneous_pair_derivative M D e kappa mass positive x t
      (derivative t inside')).hasDerivWithinAt
  · intro t _
    have nonnegative : 0 ≤ (x t ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x t ∘ Sum.inl)) := by
      simpa using viscous.dotProduct_mulVec_nonneg (x t ∘ Sum.inl)
    nlinarith

private theorem same_source_rate {n : ℕ}
    (G : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (b x y : State n) :
    (G *ᵥ x + b) - (G *ᵥ y + b) = G *ᵥ (x - y) := by
  rw [Matrix.mulVec_sub]
  abel

/-- Uniqueness on a declared forward interval for the actual constant-source ODE. -/
theorem forced_unique_on {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (b : State n) (T : ℝ) (forward : 0 ≤ T)
    (x y : ℝ → State n)
    (continuousX : ContinuousOn x (Set.Icc 0 T))
    (continuousY : ContinuousOn y (Set.Icc 0 T))
    (derivativeX : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (generator M D e kappa *ᵥ x t + b) t)
    (derivativeY : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt y (generator M D e kappa *ᵥ y t + b) t)
    (initial : x 0 = y 0) : Set.EqOn x y (Set.Icc 0 T) := by
  have difference : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => x s - y s)
      (generator M D e kappa *ᵥ (x t - y t)) t := by
    intro t inside
    apply hasDerivAt_pi.mpr
    intro i
    have coordinate := (hasDerivAt_pi.mp (derivativeX t inside) i).sub
      (hasDerivAt_pi.mp (derivativeY t inside) i)
    have rateAt : (generator M D e kappa *ᵥ x t + b) i -
        (generator M D e kappa *ᵥ y t + b) i =
        (generator M D e kappa *ᵥ (x t - y t)) i :=
      congrFun (same_source_rate (generator M D e kappa) b (x t) (y t)) i
    rw [rateAt] at coordinate
    exact coordinate
  have decreasing := energy_antitone_on M D e kappa mass viscous positive T
    (fun s => x s - y s) (continuousX.sub continuousY) difference
  intro t inside
  have bound : energyPair M kappa (x t - y t) (x t - y t) ≤ 0 := by
    simpa [initial, energyPair] using
      decreasing (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, forward⟩) inside inside.1
  have normZero : energyNorm M kappa (x t - y t) = 0 := by
    apply le_antisymm
    · simpa [energyNorm] using Real.sqrt_le_sqrt bound
    · exact energyNorm_nonnegative M kappa _
  exact sub_eq_zero.mp ((energyNorm_zero_iff M kappa mass positive _).mp normZero)

private abbrev Index (n : ℕ) := Fin n ⊕ Unit
private abbrev Augmented (n : ℕ) := Index n ⊕ Unit → ℝ

private def augmentedGenerator {n : ℕ} (G : Matrix (Index n) (Index n) ℝ)
    (b : State n) : Matrix (Index n ⊕ Unit) (Index n ⊕ Unit) ℝ :=
  Matrix.fromBlocks G (fun i _ => b i) 0 0

private def lift {n : ℕ} (x : State n) : Augmented n := Sum.elim x (fun _ => 1)

private def augmentedFlow {n : ℕ} (G : Matrix (Index n) (Index n) ℝ)
    (b : State n) (t : ℝ) (x : State n) : Augmented n :=
  matrixFlow (augmentedGenerator G b) t (lift x)

private theorem augmented_coordinates {n : ℕ} (G : Matrix (Index n) (Index n) ℝ)
    (b : State n) (z : Augmented n) :
    (augmentedGenerator G b *ᵥ z) ∘ Sum.inl =
      G *ᵥ (z ∘ Sum.inl) + z (Sum.inr ()) • b := by
  funext i
  simp [augmentedGenerator, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Function.comp_def, mul_comm]

private theorem augmented_last {n : ℕ} (G : Matrix (Index n) (Index n) ℝ)
    (b : State n) (t : ℝ) (x : State n) :
    augmentedFlow G b t x (Sum.inr ()) = 1 := by
  have derivative : ∀ s, HasDerivAt
      (fun r => augmentedFlow G b r x (Sum.inr ())) 0 s := by
    intro s
    have coordinate := hasDerivAt_pi.mp
      (matrixFlow_derivative (augmentedGenerator G b) s (lift x)) (Sum.inr ())
    simpa [augmentedFlow, augmentedGenerator, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using coordinate
  have increasing := monotone_of_hasDerivAt_nonneg derivative (by intro s; exact le_rfl)
  have decreasing := antitone_of_hasDerivAt_nonpos derivative (by intro s; exact le_rfl)
  have constant : augmentedFlow G b t x (Sum.inr ()) =
      augmentedFlow G b 0 x (Sum.inr ()) := by
    by_cases forward : 0 ≤ t
    · exact le_antisymm (decreasing forward) (increasing forward)
    · have backward : t ≤ 0 := le_of_not_ge forward
      exact le_antisymm (increasing backward) (decreasing backward)
  simpa [augmentedFlow, matrixFlow_zero, lift] using constant

/-- Exact constant-source solution, constructed by an augmented exponential. -/
def forced {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n)
    (kappa : ℝ) (b : State n) (t : ℝ) (x : State n) : State n :=
  augmentedFlow (generator M D e kappa) b t x ∘ Sum.inl

theorem forced_zero {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n)
    (kappa : ℝ) (b x : State n) : forced M D e kappa b 0 x = x := by
  funext i
  simp [forced, augmentedFlow, matrixFlow_zero, lift]

theorem forced_derivative {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (b : State n) (t : ℝ) (x : State n) :
    HasDerivAt (fun s => forced M D e kappa b s x)
      (generator M D e kappa *ᵥ forced M D e kappa b t x + b) t := by
  have rate : (augmentedGenerator (generator M D e kappa) b *ᵥ
      augmentedFlow (generator M D e kappa) b t x) ∘ Sum.inl =
      generator M D e kappa *ᵥ forced M D e kappa b t x + b := by
    rw [augmented_coordinates, augmented_last]
    simp only [one_smul, forced]
  apply hasDerivAt_pi.mpr
  intro i
  have coordinate := hasDerivAt_pi.mp
    (matrixFlow_derivative (augmentedGenerator (generator M D e kappa) b) t (lift x))
      (Sum.inl i)
  change HasDerivAt (fun s => augmentedFlow (generator M D e kappa) b s x (Sum.inl i))
    ((augmentedGenerator (generator M D e kappa) b *ᵥ
      augmentedFlow (generator M D e kappa) b t x) (Sum.inl i)) t at coordinate
  have rateAt := congrFun rate i
  change (augmentedGenerator (generator M D e kappa) b *ᵥ
      augmentedFlow (generator M D e kappa) b t x) (Sum.inl i) = _ at rateAt
  rw [rateAt] at coordinate
  exact coordinate

theorem forced_unique {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (b : State n) (T : ℝ) (forward : 0 ≤ T)
    (x : State n) (y : ℝ → State n) (continuous : ContinuousOn y (Set.Icc 0 T))
    (derivative : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt y (generator M D e kappa *ᵥ y t + b) t)
    (initial : y 0 = x) : Set.EqOn y (fun t => forced M D e kappa b t x) (Set.Icc 0 T) := by
  apply forced_unique_on M D e kappa mass viscous positive b T forward y _ continuous
    (HasDerivAt.continuousOn fun t _ => forced_derivative M D e kappa b t x) derivative
    (fun t _ => forced_derivative M D e kappa b t x)
  simpa [forced_zero] using initial

theorem forced_sub {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (b : State n) (t : ℝ) (forward : 0 ≤ t) (x y : State n) :
    forced M D e kappa b t x - forced M D e kappa b t y =
      homogeneous M D e kappa t (x - y) := by
  have difference : ∀ s, HasDerivAt
      (fun r => forced M D e kappa b r x - forced M D e kappa b r y)
      (generator M D e kappa *ᵥ
        (forced M D e kappa b s x - forced M D e kappa b s y)) s := by
    intro s
    apply hasDerivAt_pi.mpr
    intro i
    have coordinate := (hasDerivAt_pi.mp (forced_derivative M D e kappa b s x) i).sub
      (hasDerivAt_pi.mp (forced_derivative M D e kappa b s y) i)
    have rateAt :
        (generator M D e kappa *ᵥ forced M D e kappa b s x + b) i -
          (generator M D e kappa *ᵥ forced M D e kappa b s y + b) i =
        (generator M D e kappa *ᵥ
          (forced M D e kappa b s x - forced M D e kappa b s y)) i :=
      congrFun (same_source_rate (generator M D e kappa) b
        (forced M D e kappa b s x) (forced M D e kappa b s y)) i
    rw [rateAt] at coordinate
    exact coordinate
  have comparison := forced_unique_on M D e kappa mass viscous positive 0 t forward
    (fun r => forced M D e kappa b r x - forced M D e kappa b r y)
    (fun r => homogeneous M D e kappa r (x - y))
    (HasDerivAt.continuousOn fun s _ => difference s)
    (HasDerivAt.continuousOn fun s _ => homogeneous_derivative M D e kappa s (x - y))
    (fun s _ => by simpa using difference s)
    (fun s _ => by simpa using homogeneous_derivative M D e kappa s (x - y))
    (by simp [forced_zero, homogeneous_zero])
  exact comparison ⟨forward, le_rfl⟩

theorem forced_affine {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (b : State n) (t : ℝ) (forward : 0 ≤ t) (x : State n) :
    forced M D e kappa b t x = homogeneousStep M D e kappa t x +
      forced M D e kappa b t 0 := by
  have difference := forced_sub M D e kappa mass viscous positive b t forward x 0
  simpa only [sub_zero, homogeneous] using eq_add_of_sub_eq difference

theorem forced_same_load_contraction {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (b : State n) (t : ℝ) (forward : 0 ≤ t) (x y : State n) :
    energyNorm M kappa (forced M D e kappa b t x - forced M D e kappa b t y) ≤
      energyNorm M kappa (x - y) := by
  rw [forced_sub M D e kappa mass viscous positive b t forward]
  exact homogeneous_contraction M D e kappa mass viscous positive t forward (x - y)

def forcing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (F : Velocity n) : State n :=
  Sum.elim (M⁻¹ *ᵥ F) (fun _ => 0)

private theorem forcing_mass {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (mass : M.PosDef) (F : Velocity n) : M *ᵥ (forcing M F ∘ Sum.inl) = F := by
  letI : Invertible M := mass.isUnit.invertible
  have inverse : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
  simp only [forcing, Function.comp_def, Sum.elim_inl, Matrix.mulVec_mulVec,
    inverse, Matrix.one_mulVec]

def constant {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n)
    (kappa : ℝ) (F : Velocity n) (t : ℝ) (x : State n) : State n :=
  forced M D e kappa (forcing M F) t x

theorem constant_zero {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n)
    (kappa : ℝ) (F : Velocity n) (x : State n) : constant M D e kappa F 0 x = x :=
  forced_zero M D e kappa (forcing M F) x

theorem constant_derivative {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (F : Velocity n) (t : ℝ) (x : State n) :
    HasDerivAt (fun s => constant M D e kappa F s x)
      (generator M D e kappa *ᵥ constant M D e kappa F t x + forcing M F) t :=
  forced_derivative M D e kappa (forcing M F) t x

private theorem couplingColumn_mulVec {n : ℕ} (e : Velocity n) (z : Unit → ℝ) :
    FiniteErrorTransport.column e *ᵥ z = z () • e := by
  ext i
  simp [FiniteErrorTransport.column, Matrix.mulVec, dotProduct, mul_comm]

private theorem couplingColumn_transpose {n : ℕ} (e v : Velocity n) :
    (FiniteErrorTransport.column e)ᵀ *ᵥ v = fun _ => e ⬝ᵥ v := by
  ext z
  simp [FiniteErrorTransport.column, Matrix.mulVec, dotProduct]

private theorem generator_coordinates {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (x : State n) :
    (generator M D e kappa *ᵥ x) ∘ Sum.inl =
      -(M⁻¹ *ᵥ (D *ᵥ (x ∘ Sum.inl))) - x (Sum.inr ()) • (M⁻¹ *ᵥ e) ∧
    (generator M D e kappa *ᵥ x) (Sum.inr ()) = kappa * (e ⬝ᵥ (x ∘ Sum.inl)) := by
  have split : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr x).symm
  have action : generator M D e kappa *ᵥ x = Sum.elim
      (-(M⁻¹ *ᵥ (D *ᵥ (x ∘ Sum.inl))) - x (Sum.inr ()) • (M⁻¹ *ᵥ e))
      (fun _ => kappa * (e ⬝ᵥ (x ∘ Sum.inl))) := by
    conv_lhs => rw [split]
    rw [generator, Matrix.fromBlocks_mulVec]
    simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, couplingColumn_mulVec,
      Matrix.mulVec_smul, Matrix.smul_mulVec, couplingColumn_transpose,
      Matrix.zero_mulVec, add_zero, sub_eq_add_neg]
    funext i
    cases i with
    | inl i => rfl
    | inr i => rfl
  constructor
  · simpa only [Function.comp_def, Sum.elim_inl] using
      congrArg (fun v : State n => v ∘ Sum.inl) action
  · simpa only [Sum.elim_inr] using congrFun action (Sum.inr ())

private theorem original_rate {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (F : Velocity n) (x : State n) :
    M *ᵥ ((generator M D e kappa *ᵥ x + forcing M F) ∘ Sum.inl) =
      -(D *ᵥ (x ∘ Sum.inl)) - x (Sum.inr ()) • e + F ∧
    (generator M D e kappa *ᵥ x + forcing M F) (Sum.inr ()) =
      kappa * (e ⬝ᵥ (x ∘ Sum.inl)) := by
  have coordinates := generator_coordinates M D e kappa x
  letI : Invertible M := mass.isUnit.invertible
  have inverse : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
  constructor
  · have velocity : (generator M D e kappa *ᵥ x +
        forcing M F) ∘ Sum.inl =
        -(M⁻¹ *ᵥ (D *ᵥ (x ∘ Sum.inl))) -
          x (Sum.inr ()) • (M⁻¹ *ᵥ e) + M⁻¹ *ᵥ F := by
      funext i
      change (generator M D e kappa *ᵥ x) (Sum.inl i) + (M⁻¹ *ᵥ F) i = _
      exact congrArg (fun a : ℝ => a + (M⁻¹ *ᵥ F) i) (congrFun coordinates.1 i)
    rw [velocity]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      inverse, Matrix.one_mul, Matrix.one_mulVec]
  · simpa [forcing] using coordinates.2

theorem original_rate_iff {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (F : Velocity n) (x rate : State n) :
    rate = generator M D e kappa *ᵥ x + forcing M F ↔
      M *ᵥ (rate ∘ Sum.inl) = -(D *ᵥ (x ∘ Sum.inl)) - x (Sum.inr ()) • e + F ∧
      rate (Sum.inr ()) = kappa * (e ⬝ᵥ (x ∘ Sum.inl)) := by
  have expected := original_rate M D e kappa mass F x
  constructor
  · intro equality
    simpa only [equality] using expected
  · intro equation
    letI : Invertible M := mass.isUnit.invertible
    have inverse : M⁻¹ * M = 1 := Matrix.inv_mul_of_invertible M
    have massEqual : M *ᵥ (rate ∘ Sum.inl) =
        M *ᵥ ((generator M D e kappa *ᵥ x + forcing M F) ∘ Sum.inl) :=
      equation.1.trans expected.1.symm
    have velocity := congrArg (fun v => M⁻¹ *ᵥ v) massEqual
    simp only [Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec] at velocity
    funext i
    cases i with
    | inl i => exact congrFun velocity i
    | inr i => simpa using equation.2.trans expected.2.symm

/-- Original mass and kinematic equations, with the derivative of the constructed flow. -/
theorem constant_original_equations {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (F : Velocity n)
    (t : ℝ) (x : State n) :
    M *ᵥ (deriv (fun s => constant M D e kappa F s x) t ∘ Sum.inl) =
      -(D *ᵥ (constant M D e kappa F t x ∘ Sum.inl)) -
        constant M D e kappa F t x (Sum.inr ()) • e + F ∧
    deriv (fun s => constant M D e kappa F s x) t (Sum.inr ()) =
      kappa * (e ⬝ᵥ (constant M D e kappa F t x ∘ Sum.inl)) := by
  rw [(constant_derivative M D e kappa F t x).deriv]
  exact original_rate M D e kappa mass F _

theorem constant_unique_on {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (F : Velocity n) (T : ℝ) (forward : 0 ≤ T)
    (x : State n) (y : ℝ → State n) (rate : ℝ → State n)
    (continuous : ContinuousOn y (Set.Icc 0 T))
    (derivative : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (rate t) t)
    (equation : ∀ t ∈ Set.Ioo 0 T,
      M *ᵥ (rate t ∘ Sum.inl) = -(D *ᵥ (y t ∘ Sum.inl)) - y t (Sum.inr ()) • e + F ∧
      rate t (Sum.inr ()) = kappa * (e ⬝ᵥ (y t ∘ Sum.inl)))
    (initial : y 0 = x) :
    Set.EqOn y (fun t => constant M D e kappa F t x) (Set.Icc 0 T) := by
  apply forced_unique M D e kappa mass viscous positive (forcing M F) T forward
    x y continuous _ initial
  intro t inside
  rw [← (original_rate_iff M D e kappa mass F (y t) (rate t)).mpr (equation t inside)]
  exact derivative t inside

def history {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) (e : Velocity n) (kappa : ℝ)
    (duration : ℕ → ℝ) (load : ℕ → Velocity n) (initial : State n) : ℕ → State n
  | 0 => initial
  | j + 1 => constant M D e kappa (load j) (duration j)
      (history M D e kappa duration load initial j)

/-- The contractivity premise is discharged for the actual exact constant-load steps. -/
theorem history_error {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (duration : ℕ → ℝ) (load : ℕ → Velocity n)
    (initial : State n) (y : ℕ → State n) (C : ℝ) (epsilon : ℕ → ℝ) (N : ℕ)
    (forward : ∀ j < N, 0 ≤ duration j)
    (localBound : ∀ j < N, energyNorm M kappa (localDefect
      (homogeneousStep M D e kappa (duration j))
      (constant M D e kappa (load j) (duration j) 0) (y j) (y (j + 1))) ≤ C * epsilon j) :
    energyNorm M kappa (history M D e kappa duration load initial N - y N) ≤
      energyNorm M kappa (initial - y 0) + C * ∑ j ∈ Finset.range N, epsilon j := by
  apply accumulated_error M kappa mass positive
    (fun j => homogeneousStep M D e kappa (duration j))
    (fun j => constant M D e kappa (load j) (duration j) 0)
    (history M D e kappa duration load initial) y C epsilon N
  · intro j inside
    simpa only [history, constant, affineStep] using
      forced_affine M D e kappa mass viscous positive (forcing M (load j))
        (duration j) (forward j inside) (history M D e kappa duration load initial j)
  · intro j inside v
    exact homogeneous_contraction M D e kappa mass viscous positive
      (duration j) (forward j inside) v
  · exact localBound

namespace Examples

open FiniteErrorTransport.Examples

def load (a : ℝ) : Velocity 1 := fun _ => a

theorem zero_duration (a : ℝ) (x : State 1) :
    constant mass viscous coupling 7 (load a) 0 x = x :=
  constant_zero mass viscous coupling 7 (load a) x

theorem nonzero_forcing_and_initial_error :
    load 2 ≠ 0 ∧ forcing mass (load 2) ≠ 0 ∧ state 2 - state 1 ≠ 0 := by
  have loadNonzero : load 2 ≠ 0 := by
    intro zero
    have coordinate := congrFun zero 0
    norm_num [load] at coordinate
  refine ⟨loadNonzero, ?_, shared_forcing_nonzero_initial_error.2.1⟩
  intro zero
  have meaning := forcing_mass mass mass_positive (load 2)
  rw [zero] at meaning
  change mass *ᵥ (0 : Velocity 1) = load 2 at meaning
  rw [Matrix.mulVec_zero] at meaning
  exact loadNonzero meaning.symm

theorem nonzero_load_contraction (t : ℝ) (forward : 0 ≤ t) :
    energyNorm mass 7
      (constant mass viscous coupling 7 (load 2) t (state 2) -
        constant mass viscous coupling 7 (load 2) t (state 1)) ≤
      energyNorm mass 7 (state 2 - state 1) :=
  forced_same_load_contraction mass viscous coupling 7 mass_positive viscous_nonnegative
    (by norm_num) (forcing mass (load 2)) t forward (state 2) (state 1)

theorem two_unequal_successive_loads : load 2 ≠ load (-3) ∧
    energyNorm mass 7
      (constant mass viscous coupling 7 (load (-3)) (1/3)
          (constant mass viscous coupling 7 (load 2) (1/2) (state 2)) -
        constant mass viscous coupling 7 (load (-3)) (1/3)
          (constant mass viscous coupling 7 (load 2) (1/2) (state 1))) ≤
      energyNorm mass 7 (state 2 - state 1) := by
  constructor
  · intro same
    have coordinate := congrFun same 0
    norm_num [load] at coordinate
  · exact (forced_same_load_contraction mass viscous coupling 7 mass_positive
      viscous_nonnegative (by norm_num) (forcing mass (load (-3))) (1/3) (by norm_num)
      (constant mass viscous coupling 7 (load 2) (1/2) (state 2))
      (constant mass viscous coupling 7 (load 2) (1/2) (state 1))).trans
        (nonzero_load_contraction (1/2) (by norm_num))

end Examples

end
end Navier.FreeSurfaceResponse.FiniteEvolution
