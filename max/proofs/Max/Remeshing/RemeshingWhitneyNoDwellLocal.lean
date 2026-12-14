import Max.BackwardEuler.PassiveFeedback
import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Max.BackwardEuler.VariableStepStability

/-! # Weighted Whitney fields on one triangle

The edge and face forms use the assembled Whitney masses. Scaling the two masses by
`18` and `λ / 2` makes the circulation and flux coordinates carry electric weight one
and magnetic weight `λ`. The real synchronized step induces the scalar oscillator in
these coordinates on either mesh.
-/

namespace Max.RemeshingWhitneyNoDwellLocal

set_option autoImplicit false

open LinearMap (BilinForm)
open Matrix
open PassiveFeedback (IsMetric)
open RemeshingWhitneyControls (Mat realMat realMat_mul realMat_mulVec realVec
  coarseElectricMass fineElectricMass coarseMagneticMass fineMagneticMass
  coarseCurl fineCurl coarseAdjoint fineAdjoint coarse_physical_positive
  fine_physical_positive mass_adjoint_identities)
open RemeshingWhitneyNoDwellGeometry (coarseMesh fineMesh coarse_assembly fine_assembly
  coarseReadE fineReadE coarseReadB fineReadB coarseLiftE fineLiftE coarseLiftB fineLiftB
  coarseReadE_eq fineReadE_eq coarseReadB_eq fineReadB_eq
  coarseLiftE_eq fineLiftE_eq coarseLiftB_eq fineLiftB_eq)
open VariableStepLeapfrog (Step magneticHalf physicalEnergy)

abbrev electricDimension : Bool → ℕ
  | false => 3
  | true => 5

abbrev magneticDimension : Bool → ℕ
  | false => 1
  | true => 2

abbrev Electric (f : Bool) := Fin (electricDimension f) → ℝ
abbrev Magnetic (f : Bool) := Fin (magneticDimension f) → ℝ
abbrev Fields (f : Bool) := Electric f × Magnetic f

private def electricMatrix : (f : Bool) → Mat (electricDimension f) (electricDimension f)
  | false => RemeshingWhitneyNoDwellGeometry.electricMass coarseMesh
  | true => RemeshingWhitneyNoDwellGeometry.electricMass fineMesh

private def magneticMatrix : (f : Bool) → Mat (magneticDimension f) (magneticDimension f)
  | false => RemeshingWhitneyNoDwellGeometry.magneticMass coarseMesh
  | true => RemeshingWhitneyNoDwellGeometry.magneticMass fineMesh

private def curlMatrix : (f : Bool) → Mat (magneticDimension f) (electricDimension f)
  | false => RemeshingWhitneyNoDwellGeometry.curlMatrix coarseMesh
  | true => RemeshingWhitneyNoDwellGeometry.curlMatrix fineMesh

private def adjointMatrix : (f : Bool) → Mat (electricDimension f) (magneticDimension f)
  | false => coarseAdjoint
  | true => fineAdjoint

private def readEVector : (f : Bool) → Fin (electricDimension f) → ℚ
  | false => coarseReadE
  | true => fineReadE

private def readBVector : (f : Bool) → Fin (magneticDimension f) → ℚ
  | false => coarseReadB
  | true => fineReadB

private def liftEVector : (f : Bool) → Fin (electricDimension f) → ℚ
  | false => coarseLiftE
  | true => fineLiftE

private def liftBVector : (f : Bool) → Fin (magneticDimension f) → ℚ
  | false => coarseLiftB
  | true => fineLiftB

noncomputable section

def mass (f : Bool) : BilinForm ℝ (Electric f) :=
  (18 : ℝ) • (realMat (electricMatrix f)).toBilin'

def magnetic (f : Bool) (μ : ℝ) : BilinForm ℝ (Magnetic f) :=
  (μ / 2) • (realMat (magneticMatrix f)).toBilin'

def curl (f : Bool) : Electric f →ₗ[ℝ] Magnetic f := (realMat (curlMatrix f)).toLin'

def adjoint (f : Bool) (μ : ℝ) : Magnetic f →ₗ[ℝ] Electric f :=
  (μ / 36) • (realMat (adjointMatrix f)).toLin'

def readE (f : Bool) : Electric f →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (realVec (readEVector f))
def readB (f : Bool) : Magnetic f →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (realVec (readBVector f))

def liftE (f : Bool) : ℝ →ₗ[ℝ] Electric f :=
  LinearMap.toSpanSingleton ℝ (Electric f) (realVec (liftEVector f))

def liftB (f : Bool) : ℝ →ₗ[ℝ] Magnetic f :=
  LinearMap.toSpanSingleton ℝ (Magnetic f) (realVec (liftBVector f))

private theorem block_metrics {e b : ℕ} (M : Mat e e) (N : Mat b b)
    (h : (realMat (RemeshingWhitneyControls.blockDiagonal M N)).PosDef) :
    (realMat M).PosDef ∧ (realMat N).PosDef := by
  have left : (realMat (RemeshingWhitneyControls.blockDiagonal M N)).submatrix
      (Fin.castAdd b) (Fin.castAdd b) = realMat M := by
    ext i j
    simp [realMat, RemeshingWhitneyControls.blockDiagonal, RemeshingWhitneyControls.blocks,
      Matrix.reindex_apply]
  have right : (realMat (RemeshingWhitneyControls.blockDiagonal M N)).submatrix
      (Fin.natAdd e) (Fin.natAdd e) = realMat N := by
    ext i j
    simp [realMat, RemeshingWhitneyControls.blockDiagonal, RemeshingWhitneyControls.blocks,
      Matrix.reindex_apply]
  rw [← left, ← right]
  exact ⟨h.submatrix (Fin.castAdd_injective e b), h.submatrix (Fin.natAdd_injective b e)⟩

private theorem native_matrices_pos (f : Bool) :
    (realMat (electricMatrix f)).PosDef ∧ (realMat (magneticMatrix f)).PosDef := by
  cases f
  · simpa only [electricMatrix, magneticMatrix, coarse_assembly.1, coarse_assembly.2.1] using
      block_metrics coarseElectricMass coarseMagneticMass coarse_physical_positive.2
  · simpa only [electricMatrix, magneticMatrix, fine_assembly.1, fine_assembly.2.1] using
      block_metrics fineElectricMass fineMagneticMass fine_physical_positive.2

private theorem scaled_form_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian)
    (c : ℝ) : (c • M.toBilin').IsSymm := by
  have hs : Mᵀ = M := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
  constructor
  intro x y
  change c * M.toBilin' x y = c * M.toBilin' y x
  simp only [toBilin'_apply']
  rw [← dotProduct_transpose_mulVec M x y, hs]

theorem mass_symm (f : Bool) : (mass f).IsSymm :=
  scaled_form_symm (native_matrices_pos f).1.isHermitian 18

theorem magnetic_symm (f : Bool) (μ : ℝ) : (magnetic f μ).IsSymm :=
  scaled_form_symm (native_matrices_pos f).2.isHermitian (μ / 2)

theorem mass_metric (f : Bool) : IsMetric (mass f) := by
  refine ⟨mass_symm f, fun x hx => ?_⟩
  change 0 < 18 * (realMat (electricMatrix f)).toBilin' x x
  refine mul_pos (by norm_num) ?_
  simpa only [toBilin'_apply', star_trivial] using (native_matrices_pos f).1.dotProduct_mulVec_pos hx

theorem magnetic_metric (f : Bool) {μ : ℝ} (hμ : 0 < μ) : IsMetric (magnetic f μ) := by
  refine ⟨magnetic_symm f μ, fun x hx => ?_⟩
  change 0 < (μ / 2) * (realMat (magneticMatrix f)).toBilin' x x
  refine mul_pos (div_pos hμ (by norm_num)) ?_
  simpa only [toBilin'_apply', star_trivial] using (native_matrices_pos f).2.dotProduct_mulVec_pos hx

private theorem metric_psd {V : Type*} [AddCommGroup V] [Module ℝ V] {P : BilinForm ℝ V}
    (h : IsMetric P) : P.IsPosSemidef :=
  ⟨h.symm, ⟨fun x => by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    · exact (h.pos x hx).le⟩⟩

theorem mass_psd (f : Bool) : (mass f).IsPosSemidef := metric_psd (mass_metric f)

theorem magnetic_psd (f : Bool) {μ : ℝ} (hμ : 0 < μ) : (magnetic f μ).IsPosSemidef :=
  metric_psd (magnetic_metric f hμ)

theorem mass_adjoint (f : Bool) (μ : ℝ) :
    LinearMap.IsAdjointPair (magnetic f μ) (mass f) (adjoint f μ) (curl f) := by
  have rational : electricMatrix f * adjointMatrix f = (curlMatrix f)ᵀ * magneticMatrix f := by
    cases f
    · simpa only [electricMatrix, adjointMatrix, curlMatrix, magneticMatrix,
        coarse_assembly.1, coarse_assembly.2.1, coarse_assembly.2.2] using mass_adjoint_identities.1
    · simpa only [electricMatrix, adjointMatrix, curlMatrix, magneticMatrix,
        fine_assembly.1, fine_assembly.2.1, fine_assembly.2.2] using mass_adjoint_identities.2
  have real : realMat (electricMatrix f) * realMat (adjointMatrix f) =
      (realMat (curlMatrix f))ᵀ * realMat (magneticMatrix f) := by
    change realMat (electricMatrix f) * realMat (adjointMatrix f) =
      realMat ((curlMatrix f)ᵀ) * realMat (magneticMatrix f)
    simpa only [realMat_mul] using congrArg realMat rational
  intro y x
  rw [(mass_symm f).eq _ x, (magnetic_symm f μ).eq y _]
  change (18 : ℝ) * (realMat (electricMatrix f)).toBilin' x
       ((μ / 36) • (realMat (adjointMatrix f)).toLin' y) =
    (μ / 2) * (realMat (magneticMatrix f)).toBilin' ((realMat (curlMatrix f)).toLin' x) y
  simp only [BilinForm.smul_right, toBilin'_apply', toLin'_apply]
  rw [mulVec_mulVec, real, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm x,
    ← dotProduct_mulVec, dotProduct_comm]
  ring

private def kick (f : Bool) : Fields f →ₗ[ℝ] Fields f :=
  let E := LinearMap.fst ℝ (Electric f) (Magnetic f)
  let B := LinearMap.snd ℝ (Electric f) (Magnetic f)
  E.prod (B - (1 / 2 : ℝ) • (curl f ∘ₗ E))

private def drift (f : Bool) (μ : ℝ) : Fields f →ₗ[ℝ] Fields f :=
  let E := LinearMap.fst ℝ (Electric f) (Magnetic f)
  let B := LinearMap.snd ℝ (Electric f) (Magnetic f)
  (E + adjoint f μ ∘ₗ B).prod B

/-- Two magnetic half kicks enclosing a unit electric drift. -/
def advance (f : Bool) (μ : ℝ) : Fields f →ₗ[ℝ] Fields f := kick f ∘ₗ drift f μ ∘ₗ kick f

theorem advance_apply (f : Bool) (μ : ℝ) (x : Fields f) :
    let half := magneticHalf (curl f) 1 x
    let electric := x.1 + adjoint f μ half
    advance f μ x = (electric, half - (1 / 2 : ℝ) • curl f electric) := rfl

theorem advance_is_synchronized (f : Bool) (μ : ℝ) (x : Fields f) :
    Step (mass f) (magnetic f μ) (curl f) 1 x (advance f μ x) 0 := by
  rw [advance_apply]
  constructor
  · intro w
    change mass f (x.1 + adjoint f μ (magneticHalf (curl f) 1 x) - x.1) w = _
    rw [add_sub_cancel_left, mass_adjoint]
    simp
  · rfl

private theorem realVec_smul {n : ℕ} (c : ℚ) (v : Fin n → ℚ) :
    realVec (c • v) = (c : ℝ) • realVec v :=
  funext fun i => map_mul (Rat.castHom ℝ) c (v i)

private theorem read_pairing {m n : ℕ} (M : Mat m n) (v : Fin m → ℚ) (x : Fin n → ℝ) :
    realVec v ⬝ᵥ (realMat M *ᵥ x) = realVec (Mᵀ *ᵥ v) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
  change (realMat Mᵀ *ᵥ realVec v) ⬝ᵥ x = _
  rw [realMat_mulVec]

private theorem read_lift_of_dotProduct {n : ℕ} (r v : Fin n → ℚ) (h : r ⬝ᵥ v = 1) (a : ℝ) :
    realVec r ⬝ᵥ (a • realVec v) = a := by
  have cast : realVec r ⬝ᵥ realVec v = ((r ⬝ᵥ v : ℚ) : ℝ) :=
    ((Rat.castHom ℝ).map_dotProduct r v).symm
  rw [dotProduct_smul, cast, h]
  simp

@[simp] theorem readE_liftE (f : Bool) (a : ℝ) : readE f (liftE f a) = a := by
  apply read_lift_of_dotProduct
  cases f <;> simp only [readEVector, liftEVector, coarseReadE_eq, fineReadE_eq,
    coarseLiftE_eq, fineLiftE_eq] <;> decide +kernel

@[simp] theorem readB_liftB (f : Bool) (a : ℝ) : readB f (liftB f a) = a := by
  apply read_lift_of_dotProduct
  cases f <;> simp only [readBVector, liftBVector, coarseReadB_eq, fineReadB_eq,
    coarseLiftB_eq, fineLiftB_eq] <;> decide +kernel

theorem readB_curl (f : Bool) (x : Electric f) : readB f (curl f x) = readE f x := by
  have h : (curlMatrix f)ᵀ *ᵥ readBVector f = readEVector f := by
    cases f <;> simp only [curlMatrix, coarse_assembly.2.2, fine_assembly.2.2,
      readBVector, readEVector, coarseReadB_eq, fineReadB_eq, coarseReadE_eq, fineReadE_eq] <;>
      decide +kernel
  change realVec (readBVector f) ⬝ᵥ (realMat (curlMatrix f) *ᵥ x) = realVec (readEVector f) ⬝ᵥ x
  rw [read_pairing, h]

theorem curl_liftE (f : Bool) (a : ℝ) : curl f (liftE f a) = liftB f a := by
  have h : curlMatrix f *ᵥ liftEVector f = liftBVector f := by
    cases f <;> simp only [curlMatrix, coarse_assembly.2.2, fine_assembly.2.2,
      liftEVector, liftBVector, coarseLiftE_eq, fineLiftE_eq, coarseLiftB_eq, fineLiftB_eq] <;>
      decide +kernel
  change curl f (a • realVec (liftEVector f)) = a • realVec (liftBVector f)
  rw [map_smul]
  change a • (realMat (curlMatrix f) *ᵥ realVec (liftEVector f)) = _
  rw [realMat_mulVec, h]

theorem mass_liftE_one (f : Bool) (x : Electric f) : mass f (liftE f 1) x = readE f x := by
  have h : (electricMatrix f)ᵀ *ᵥ liftEVector f = (1 / 18 : ℚ) • readEVector f := by
    cases f <;> simp only [electricMatrix, coarse_assembly.1, fine_assembly.1, liftEVector,
      coarseLiftE_eq, fineLiftE_eq, readEVector, coarseReadE_eq, fineReadE_eq] <;> decide +kernel
  change 18 * (realMat (electricMatrix f)).toBilin' ((1 : ℝ) • realVec (liftEVector f)) x =
    realVec (readEVector f) ⬝ᵥ x
  rw [one_smul, toBilin'_apply', read_pairing, h, realVec_smul, smul_dotProduct]
  norm_num
  ring

theorem magnetic_liftB_one (f : Bool) (μ : ℝ) (x : Magnetic f) :
    magnetic f μ (liftB f 1) x = μ * readB f x := by
  have h : (magneticMatrix f)ᵀ *ᵥ liftBVector f = (2 : ℚ) • readBVector f := by
    cases f <;> simp only [magneticMatrix, coarse_assembly.2.1, fine_assembly.2.1, liftBVector,
      coarseLiftB_eq, fineLiftB_eq, readBVector, coarseReadB_eq, fineReadB_eq] <;> decide +kernel
  change (μ / 2) * (realMat (magneticMatrix f)).toBilin' ((1 : ℝ) • realVec (liftBVector f)) x =
    μ * (realVec (readBVector f) ⬝ᵥ x)
  rw [one_smul, toBilin'_apply', read_pairing, h, realVec_smul, smul_dotProduct]
  simp only [smul_eq_mul, Rat.cast_ofNat]
  ring

private theorem lift_smul_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lift : ℝ →ₗ[ℝ] V) (a : ℝ) : lift a = a • lift 1 := by
  simpa only [smul_eq_mul, mul_one] using lift.map_smul a 1

private theorem mass_liftE_left (f : Bool) (a : ℝ) (x : Electric f) :
    mass f (liftE f a) x = a * readE f x := by
  rw [lift_smul_one (liftE f) a, BilinForm.smul_left, mass_liftE_one]

private theorem magnetic_liftB_left (f : Bool) (μ a : ℝ) (x : Magnetic f) :
    magnetic f μ (liftB f a) x = a * (μ * readB f x) := by
  rw [lift_smul_one (liftB f) a, BilinForm.smul_left, magnetic_liftB_one]

theorem mass_liftE (f : Bool) (a : ℝ) : mass f (liftE f a) (liftE f a) = a ^ 2 := by
  rw [mass_liftE_left, readE_liftE, pow_two]

theorem magnetic_liftB (f : Bool) (μ a : ℝ) :
    magnetic f μ (liftB f a) (liftB f a) = μ * a ^ 2 := by
  rw [magnetic_liftB_left, readB_liftB]
  ring

theorem readE_contraction (f : Bool) (x : Electric f) : (readE f x) ^ 2 ≤ mass f x x := by
  have h := (mass_psd f).isNonneg.nonneg (x - liftE f (readE f x))
  simp only [BilinForm.sub_left, BilinForm.sub_right,
    (mass_symm f).eq x (liftE f (readE f x)), mass_liftE_left, readE_liftE] at h
  nlinarith only [h]

theorem readB_contraction (f : Bool) {μ : ℝ} (hμ : 0 < μ) (x : Magnetic f) :
    μ * (readB f x) ^ 2 ≤ magnetic f μ x x := by
  have h := (magnetic_psd f hμ).isNonneg.nonneg (x - liftB f (readB f x))
  simp only [BilinForm.sub_left, BilinForm.sub_right,
    (magnetic_symm f μ).eq x (liftB f (readB f x)), magnetic_liftB_left, readB_liftB] at h
  nlinarith only [h]

theorem physical_lift (f : Bool) (μ a b : ℝ) :
    physicalEnergy (mass f) (magnetic f μ) (liftE f a, liftB f b) = a ^ 2 + μ * b ^ 2 := by
  simp only [physicalEnergy, mass_liftE, magnetic_liftB]

theorem physical_read_contraction (f : Bool) {μ : ℝ} (hμ : 0 < μ) (x : Fields f) :
    (readE f x.1) ^ 2 + μ * (readB f x.2) ^ 2 ≤ physicalEnergy (mass f) (magnetic f μ) x :=
  add_le_add (readE_contraction f x.1) (readB_contraction f hμ x.2)

theorem readE_adjoint (f : Bool) (μ : ℝ) (x : Magnetic f) :
    readE f (adjoint f μ x) = μ * readB f x := by
  rw [← mass_liftE_one f (adjoint f μ x), (mass_symm f).eq, mass_adjoint, curl_liftE,
    (magnetic_symm f μ).eq, magnetic_liftB_one]

theorem readE_advance (f : Bool) (μ : ℝ) (x : Fields f) :
    readE f (advance f μ x).1 = readE f x.1 + μ * (readB f x.2 - readE f x.1 / 2) := by
  rw [advance_apply]
  simp only [map_add, readE_adjoint, magneticHalf, map_sub, map_smul, readB_curl, smul_eq_mul]
  ring

theorem readB_advance (f : Bool) (μ : ℝ) (x : Fields f) :
    readB f (advance f μ x).2 = readB f x.2 - (readE f x.1 + readE f (advance f μ x).1) / 2 := by
  rw [advance_apply]
  simp only [magneticHalf, map_sub, map_smul, readB_curl, smul_eq_mul]
  ring

private theorem coarse_readB_apply (x : Magnetic false) : readB false x = x 0 := by
  change realVec (readBVector false) ⬝ᵥ x = x 0
  norm_num [readBVector, coarseReadB_eq, realVec, dotProduct, Fin.sum_univ_one]

private theorem fine_readB_apply (x : Magnetic true) : readB true x = x 0 + x 1 := by
  change realVec (readBVector true) ⬝ᵥ x = x 0 + x 1
  norm_num [readBVector, fineReadB_eq, realVec, dotProduct, Fin.sum_univ_two]

private theorem coarse_magnetic_apply (μ : ℝ) (x y : Magnetic false) :
    magnetic false μ x y = μ * (x 0 * y 0) := by
  change (μ / 2) * (realMat (magneticMatrix false)).toBilin' x y = _
  rw [magneticMatrix, coarse_assembly.2.1]
  norm_num [toBilin'_apply', realMat, coarseMagneticMass, dotProduct, mulVec, Fin.sum_univ_one]
  ring

private theorem fine_magnetic_apply (μ : ℝ) (x y : Magnetic true) :
    magnetic true μ x y = (2 * μ) * (x 0 * y 0 + x 1 * y 1) := by
  change (μ / 2) * (realMat (magneticMatrix true)).toBilin' x y = _
  rw [magneticMatrix, fine_assembly.2.1]
  norm_num [toBilin'_apply', realMat, fineMagneticMass, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- The coarse curl has only the circulation and flux oscillator. -/
theorem coarse_stiffness (μ : ℝ) (x : Electric false) :
    StaggeredLeapfrog.stiffness (magnetic false μ) (curl false) x x =
      μ * (readE false x) ^ 2 := by
  rw [StaggeredLeapfrog.stiffness_apply, coarse_magnetic_apply,
    ← coarse_readB_apply (curl false x), readB_curl, pow_two]

theorem cfl_coarse {μ : ℝ} (hμ : 0 < μ) (hCap : μ ≤ 7 / 2) :
    VariableStepStability.CFL (mass false) (magnetic false μ) (curl false) 1 (1 / 8) := by
  apply VariableStepStability.cfl_of_stiffness_bound (mass_psd false) (κ := μ)
  · intro x
    rw [coarse_stiffness]
    exact mul_le_mul_of_nonneg_left (readE_contraction false x) hμ.le
  · norm_num
    linarith only [hCap]

private def fineHighElectricQ : Fin 5 → ℚ := ![1 / 6, 1 / 6, -(1 / 6), 1 / 6, 1 / 6]
private def fineHighMagneticQ : Fin 2 → ℚ := ![1 / 2, -(1 / 2)]

/-- Edge mode with unit difference of child-face circulations. -/
def fineHighElectric : Electric true := realVec fineHighElectricQ

/-- Opposite fluxes on the two child faces. -/
def fineHighMagnetic : Magnetic true := realVec fineHighMagneticQ

theorem fine_high_curl : curl true fineHighElectric = fineHighMagnetic := by
  have h : fineCurl *ᵥ fineHighElectricQ = fineHighMagneticQ := by decide +kernel
  change realMat (curlMatrix true) *ᵥ realVec fineHighElectricQ = realVec fineHighMagneticQ
  rw [curlMatrix, fine_assembly.2.2, realMat_mulVec, h]

theorem fine_high_adjoint (μ : ℝ) :
    adjoint true μ fineHighMagnetic = (2 * μ) • fineHighElectric := by
  have h : fineAdjoint *ᵥ fineHighMagneticQ = (72 : ℚ) • fineHighElectricQ := by decide +kernel
  change (μ / 36) • (realMat fineAdjoint *ᵥ realVec fineHighMagneticQ) =
    (2 * μ) • realVec fineHighElectricQ
  have scale : (μ / 36) * (72 : ℝ) = 2 * μ := by ring
  rw [realMat_mulVec, h, realVec_smul, smul_smul, Rat.cast_ofNat, scale]

private theorem fine_high_flux : fineHighMagnetic 0 - fineHighMagnetic 1 = 1 := by
  norm_num [fineHighMagnetic, fineHighMagneticQ, realVec]

theorem fine_high_readB : readB true fineHighMagnetic = 0 := by
  rw [fine_readB_apply]
  norm_num [fineHighMagnetic, fineHighMagneticQ, realVec]

theorem fine_high_readE : readE true fineHighElectric = 0 := by
  rw [← readB_curl, fine_high_curl, fine_high_readB]

private theorem fine_high_pairing (x : Electric true) :
    mass true fineHighElectric x = ((curl true x) 0 - (curl true x) 1) / 2 := by
  have adj := mass_adjoint true 1 fineHighMagnetic x
  rw [fine_high_adjoint, BilinForm.smul_left, fine_magnetic_apply] at adj
  norm_num [fineHighMagnetic, fineHighMagneticQ, realVec] at adj
  linarith only [adj]

theorem fine_high_mass : mass true fineHighElectric fineHighElectric = 1 / 2 := by
  rw [fine_high_pairing, fine_high_curl, fine_high_flux]

private theorem fine_electric_modes_le (x : Electric true) :
    (readE true x) ^ 2 + ((curl true x) 0 - (curl true x) 1) ^ 2 / 2 ≤ mass true x x := by
  let a := readE true x
  let d := (curl true x) 0 - (curl true x) 1
  have h := (mass_psd true).isNonneg.nonneg (x - liftE true a - d • fineHighElectric)
  have hx : mass true fineHighElectric x = d / 2 := fine_high_pairing x
  simp only [BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left, BilinForm.smul_right,
    (mass_symm true).eq x (liftE true a), (mass_symm true).eq x fineHighElectric,
    (mass_symm true).eq fineHighElectric (liftE true a)] at h
  rw [mass_liftE_left true a x, mass_liftE true a, mass_liftE_left true a fineHighElectric,
    fine_high_readE, hx, fine_high_mass] at h
  change a ^ 2 + d ^ 2 / 2 ≤ mass true x x
  nlinarith only [h]

theorem fine_stiffness_bound {μ : ℝ} (hμ : 0 ≤ μ) (x : Electric true) :
    StaggeredLeapfrog.stiffness (magnetic true μ) (curl true) x x ≤ 2 * μ * mass true x x := by
  let a := readE true x
  let d := (curl true x) 0 - (curl true x) 1
  calc
    _ = μ * (a ^ 2 + d ^ 2) := by
      dsimp only [a, d]
      rw [StaggeredLeapfrog.stiffness_apply, fine_magnetic_apply, ← readB_curl true x,
        fine_readB_apply]
      ring
    _ ≤ (2 * μ) * (a ^ 2 + d ^ 2 / 2) := by
      nlinarith only [mul_nonneg hμ (sq_nonneg a)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (fine_electric_modes_le x) (mul_nonneg (by norm_num) hμ)

theorem fine_high_stiffness (μ : ℝ) :
    StaggeredLeapfrog.stiffness (magnetic true μ) (curl true) fineHighElectric fineHighElectric =
      2 * μ * mass true fineHighElectric fineHighElectric := by
  rw [StaggeredLeapfrog.stiffness_apply, fine_high_curl, fine_magnetic_apply, fine_high_mass]
  norm_num [fineHighMagnetic, fineHighMagneticQ, realVec]

theorem cfl_fine : VariableStepStability.CFL (mass true) (magnetic true 1) (curl true) 1 (1 / 8) := by
  apply VariableStepStability.cfl_of_stiffness_bound (mass_psd true) (κ := 2)
  · intro x
    simpa only [mul_one] using fine_stiffness_bound zero_le_one x
  · norm_num

end

end Max.RemeshingWhitneyNoDwellLocal

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.advance_is_synchronized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.advance_is_synchronized

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.cfl_coarse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.cfl_coarse

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.cfl_fine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.cfl_fine

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.physical_read_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.physical_read_contraction

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.readE_advance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.readE_advance

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.readB_advance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.readB_advance

/-- info: 'Max.RemeshingWhitneyNoDwellLocal.fine_high_stiffness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellLocal.fine_high_stiffness
