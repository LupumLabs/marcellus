import Max.Remeshing.RemeshingRecurrentObservationsTriangle

/-! # Native future kernels on the bisected Whitney triangle

Invertible bases transport every actual label of the alternating modal menu
to the corresponding native source step followed by native remapping.
-/

namespace Max.RemeshingRecurrentObservations.Controls.Triangle

set_option autoImplicit false

open Matrix
open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (PhysicalMenu futureKernels)
open RemeshingPhaseCertificate (propagate)
open RemeshingWhitneyControls (realMat realMat_mul realMat_one)
open RemeshingWhitneyNoDwellGeometry (ElectricSize MagneticSize localMesh)
open VariableStepLeapfrog (magneticHalf physicalEnergy)

noncomputable section

abbrev NativeElectric (v : Bool) := Fin (ElectricSize v) → ℝ
abbrev NativeMagnetic (v : Bool) := Fin (MagneticSize v) → ℝ
abbrev NativeState (v : Bool) := NativeElectric v × NativeMagnetic v

private def matLin {m n : ℕ} (A : Mat m n) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  (realMat A).toLin'

private theorem matLin_eval {m n : ℕ} (A : Mat m n) (x : Fin n → ℝ) (i : Fin m) :
    matLin A x i = ∑ j, (A i j : ℝ) * x j := rfl

private theorem matLin_mul_apply {m n k : ℕ} (A : Mat m n) (B : Mat n k) (x : Fin k → ℝ) :
    matLin (A * B) x = matLin A (matLin B x) := by
  simp only [matLin, realMat_mul, toLin'_mul_apply]

private theorem matLin_one_apply {n : ℕ} (x : Fin n → ℝ) : matLin (1 : Mat n n) x = x := by
  simp [matLin, realMat_one]

private def coarseElectricCoordinates : Alternating.CoarseElectric ≃ₗ[ℝ] NativeElectric false where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private def fineElectricCoordinates : Alternating.FineElectric ≃ₗ[ℝ] NativeElectric true where
  toFun x := ![x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2]
  invFun x := ((x 0, x 1, x 2), (x 3, x 4))
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private def electricCoordinates : (v : Bool) → Alternating.Electric v ≃ₗ[ℝ] NativeElectric v
  | false => coarseElectricCoordinates
  | true => fineElectricCoordinates

private def magneticCoordinates : (v : Bool) → Alternating.Magnetic v ≃ₗ[ℝ] NativeMagnetic v
  | false => (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  | true => (LinearEquiv.finTwoArrow ℝ ℝ).symm

private def matrixEquiv {n : ℕ} (A B : Mat n n) (ab : A * B = 1) (ba : B * A = 1) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin'OfInv (M := realMat B) (M' := realMat A)
    (by rw [← realMat_mul, ba, realMat_one]) (by rw [← realMat_mul, ab, realMat_one])

private def electricBasisMatrix : (v : Bool) → Mat (ElectricSize v) (ElectricSize v)
  | false => coarseElectricBasis
  | true => fineElectricBasis

private def magneticBasisMatrix : (v : Bool) → Mat (MagneticSize v) (MagneticSize v)
  | false => 1
  | true => fineMagneticBasis

/-- Change from the actual modal electric tuple to native oriented edge coordinates. -/
def electricBasis : (v : Bool) → Alternating.Electric v ≃ₗ[ℝ] NativeElectric v
  | false => (electricCoordinates false).trans
    (matrixEquiv coarseElectricBasis coarseElectricInverse basis_inverses.1 basis_inverses.2.1)
  | true => (electricCoordinates true).trans
    (matrixEquiv fineElectricBasis fineElectricInverse basis_inverses.2.2.1 basis_inverses.2.2.2.1)

/-- Change from the actual modal magnetic tuple to native oriented face coordinates. -/
def magneticBasis : (v : Bool) → Alternating.Magnetic v ≃ₗ[ℝ] NativeMagnetic v
  | false => magneticCoordinates false
  | true => (magneticCoordinates true).trans
    (matrixEquiv fineMagneticBasis fineMagneticInverse basis_inverses.2.2.2.2.1 basis_inverses.2.2.2.2.2)

def stateBasis (v : Bool) : (Alternating.Electric v × Alternating.Magnetic v) ≃ₗ[ℝ] NativeState v :=
  (electricBasis v).prodCongr (magneticBasis v)

@[simp] theorem stateBasis_apply (v : Bool) (x : Alternating.Electric v × Alternating.Magnetic v) :
    stateBasis v x = (electricBasis v x.1, magneticBasis v x.2) := rfl

private theorem electricBasis_apply (v : Bool) (x : Alternating.Electric v) :
    electricBasis v x = matLin (electricBasisMatrix v) (electricCoordinates v x) := by
  cases v <;> rfl

private theorem magneticBasis_apply (v : Bool) (x : Alternating.Magnetic v) :
    magneticBasis v x = matLin (magneticBasisMatrix v) (magneticCoordinates v x) := by
  cases v
  · exact (matLin_one_apply _).symm
  · rfl

private def electricTransferMatrix : {v w : Bool} → Alternating.Edge v w → Mat (ElectricSize w) (ElectricSize v)
  | _, _, .refine false => electricInclusion
  | _, _, .refine true => electricInclusion * coarseGradientProjection
  | _, _, .coarsen false => electricProjection
  | _, _, .coarsen true => electricExchange

private def modalElectricTransferMatrix :
    {v w : Bool} → Alternating.Edge v w → Mat (ElectricSize w) (ElectricSize v)
  | _, _, .refine false => modalRefineA
  | _, _, .refine true => modalRefineB
  | _, _, .coarsen false => modalCoarsenA
  | _, _, .coarsen true => modalCoarsenB

def nativeElectricTransfer {v w : Bool} (e : Alternating.Edge v w) : NativeElectric v →ₗ[ℝ] NativeElectric w :=
  matLin (electricTransferMatrix e)

def nativeMagneticTransfer : {v w : Bool} → Alternating.Edge v w → NativeMagnetic v →ₗ[ℝ] NativeMagnetic w
  | _, _, .refine _ => matLin magneticInclusion
  | _, _, .coarsen _ => matLin fineFlux

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

private theorem modal_electric_transfer_in_coordinates {v w : Bool} (e : Alternating.Edge v w)
    (x : Alternating.Electric v) :
    electricCoordinates w (Alternating.electricTransfer e x) =
      matLin (modalElectricTransferMatrix e) (electricCoordinates v x) := by
  cases e <;> rename_i label <;> cases label
  all_goals
    first
    | change ![x.1, x.2.1, x.2.2, 0, 0] = matLin modalRefineA ![x.1, x.2.1, x.2.2]
    | change ![x.1, x.2.1, 0, 0, 0] = matLin modalRefineB ![x.1, x.2.1, x.2.2]
    | change ![x.1.1, x.1.2.1, x.1.2.2] = matLin modalCoarsenA ![x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2]
    | change ![x.1.1, x.1.2.1, x.2.1] = matLin modalCoarsenB ![x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2]
    funext i
    fin_cases i <;>
      norm_num [matLin_eval, modalRefineA, modalRefineB, modalCoarsenA, modalCoarsenB, Fin.sum_univ_succ]

private theorem electric_transfer_matrix_in_basis {v w : Bool} (e : Alternating.Edge v w) :
    electricTransferMatrix e * electricBasisMatrix v = electricBasisMatrix w * modalElectricTransferMatrix e := by
  obtain ⟨ra, rb, ca, cb⟩ := electric_transfers_in_basis
  cases e with
  | refine label => cases label; exact ra; exact rb
  | coarsen label => cases label; exact ca; exact cb

/-- All four actual modal electric transfers agree with the native matrix applications. -/
theorem electric_transfer_in_basis {v w : Bool} (e : Alternating.Edge v w) (x : Alternating.Electric v) :
    nativeElectricTransfer e (electricBasis v x) = electricBasis w (Alternating.electricTransfer e x) := by
  simp only [nativeElectricTransfer, electricBasis_apply, modal_electric_transfer_in_coordinates,
    ← matLin_mul_apply, electric_transfer_matrix_in_basis e]

private theorem modal_magnetic_refinement (label : Bool) (b : ℝ) :
    magneticCoordinates true (Alternating.magneticTransfer (.refine label) b) =
      matLin modalMagneticRefine (magneticCoordinates false b) := by
  change ![b, 0] = matLin modalMagneticRefine (fun _ => b)
  funext i
  fin_cases i <;> norm_num [matLin_eval, modalMagneticRefine, Fin.sum_univ_one]

private theorem modal_magnetic_coarsening (b : Alternating.FineMagnetic) :
    magneticCoordinates false b.1 = matLin modalFineFlux (magneticCoordinates true b) := by
  change (fun _ => b.1) = matLin modalFineFlux ![b.1, b.2]
  funext i
  fin_cases i
  norm_num [matLin_eval, modalFineFlux, Fin.sum_univ_two]

/-- Each actual modal magnetic transfer agrees with its native geometric inclusion or flux sum. -/
theorem magnetic_transfer_in_basis {v w : Bool} (e : Alternating.Edge v w) (b : Alternating.Magnetic v) :
    nativeMagneticTransfer e (magneticBasis v b) = magneticBasis w (Alternating.magneticTransfer e b) := by
  cases e with
  | refine label =>
    change matLin magneticInclusion (magneticCoordinates false b) = _
    rw [magnetic_refinement_in_basis, matLin_mul_apply, magneticBasis_apply,
      modal_magnetic_refinement]
    rfl
  | coarsen label =>
    change matLin fineFlux (matLin fineMagneticBasis (magneticCoordinates true b)) = magneticCoordinates false b.1
    rw [← matLin_mul_apply, mass_curl_flux_in_basis.2.2.2.2.2.2, modal_magnetic_coarsening]

open RemeshingWhitneyNoDwellGeometry (coarseMesh fineMesh)

def nativeMass (v : Bool) : BilinForm ℝ (NativeElectric v) :=
  (realMat ((18 : ℚ) • RemeshingWhitneyNoDwellGeometry.electricMass (localMesh v))).toBilin'

def nativeMagnetic (v : Bool) : BilinForm ℝ (NativeMagnetic v) :=
  (realMat ((1/2 : ℚ) • RemeshingWhitneyNoDwellGeometry.magneticMass (localMesh v))).toBilin'

def nativeCurl (v : Bool) : NativeElectric v →ₗ[ℝ] NativeMagnetic v :=
  matLin (RemeshingWhitneyNoDwellGeometry.curlMatrix (localMesh v))

private theorem matrix_mass_in_basis {n : ℕ} (H P : Mat n n) (x y : Fin n → ℝ) :
    (realMat H).toBilin' (matLin P x) (matLin P y) = (realMat (Pᵀ * H * P)).toBilin' x y := by
  rw [realMat_mul, realMat_mul]
  change ((realMat H).toBilin'.comp (matLin P) (matLin P)) x y = _
  rw [matLin, Matrix.toBilin'_comp]
  rfl

private theorem diagonal_mass_eval {n : ℕ} (d : Fin n → ℚ) (x y : Fin n → ℝ) :
    (realMat (diagonal d)).toBilin' x y = ∑ i, x i * ((d i : ℝ) * y i) := by
  have h : realMat (diagonal d) = diagonal (fun i => (d i : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [realMat, hij]
  rw [h]
  simp [Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]

/-- The electric mass assembled on every native edge agrees with the actual modal mass. -/
theorem electric_mass_in_basis (v : Bool) (x y : Alternating.Electric v) :
    nativeMass v (electricBasis v x) (electricBasis v y) = Alternating.menu.mass v x y := by
  obtain ⟨hc, hf, _⟩ := mass_curl_flux_in_basis
  rw [electricBasis_apply, electricBasis_apply]
  cases v with
  | false =>
    change (realMat ((18 : ℚ) • RemeshingWhitneyNoDwellGeometry.electricMass coarseMesh)).toBilin'
      (matLin coarseElectricBasis ![x.1, x.2.1, x.2.2])
      (matLin coarseElectricBasis ![y.1, y.2.1, y.2.2]) = _
    rw [weighted_coarse_assembly.1, matrix_mass_in_basis, hc, diagonal_mass_eval, Alternating.coarse_mass_apply]
    norm_num [Fin.sum_univ_succ]
    ring
  | true =>
    change (realMat ((18 : ℚ) • RemeshingWhitneyNoDwellGeometry.electricMass fineMesh)).toBilin'
      (matLin fineElectricBasis ![x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2])
      (matLin fineElectricBasis ![y.1.1, y.1.2.1, y.1.2.2, y.2.1, y.2.2]) = _
    rw [weighted_fine_assembly.1, matrix_mass_in_basis, hf, diagonal_mass_eval,
      Alternating.fine_mass_apply, Alternating.coarse_mass_apply]
    norm_num [Fin.sum_univ_succ]
    ring

/-- The magnetic mass assembled on unit-flux faces agrees with the actual modal mass. -/
theorem magnetic_mass_in_basis (v : Bool) (a b : Alternating.Magnetic v) :
    nativeMagnetic v (magneticBasis v a) (magneticBasis v b) = Alternating.menu.magnetic v a b := by
  obtain ⟨_, _, hc, hf, _⟩ := mass_curl_flux_in_basis
  cases v with
  | false =>
    change (realMat ((1/2 : ℚ) • RemeshingWhitneyNoDwellGeometry.magneticMass coarseMesh)).toBilin'
      (fun _ => a) (fun _ => b) = _
    rw [weighted_coarse_assembly.2.1, hc, diagonal_mass_eval, Alternating.coarse_magnetic_apply]
    norm_num [Fin.sum_univ_one]
  | true =>
    change (realMat ((1/2 : ℚ) • RemeshingWhitneyNoDwellGeometry.magneticMass fineMesh)).toBilin'
      (matLin fineMagneticBasis ![a.1, a.2]) (matLin fineMagneticBasis ![b.1, b.2]) = _
    rw [weighted_fine_assembly.2.1, matrix_mass_in_basis, hf, diagonal_mass_eval, Alternating.fine_magnetic_apply]
    norm_num [Fin.sum_univ_two]
    ring

private theorem modal_coarse_curl (x : Alternating.CoarseElectric) :
    magneticCoordinates false (Alternating.menu.curl false x) = matLin modalCoarseCurl (electricCoordinates false x) := by
  change (fun _ => x.1) = matLin modalCoarseCurl ![x.1, x.2.1, x.2.2]
  funext i
  fin_cases i
  norm_num [matLin_eval, modalCoarseCurl, Fin.sum_univ_three]

private theorem modal_fine_curl (x : Alternating.FineElectric) :
    magneticCoordinates true (Alternating.menu.curl true x) = matLin modalFineCurl (electricCoordinates true x) := by
  change ![x.1.1, x.2.1] = matLin modalFineCurl ![x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2]
  funext i
  fin_cases i <;> norm_num [matLin_eval, modalFineCurl, Fin.sum_univ_succ]

/-- The signed incidence curl from assembly intertwines the actual modal curl. -/
theorem curl_in_basis (v : Bool) (x : Alternating.Electric v) :
    nativeCurl v (electricBasis v x) = magneticBasis v (Alternating.menu.curl v x) := by
  obtain ⟨_, _, _, _, hc, hf, _⟩ := mass_curl_flux_in_basis
  cases v with
  | false =>
    change matLin (RemeshingWhitneyNoDwellGeometry.curlMatrix coarseMesh)
      (matLin coarseElectricBasis (electricCoordinates false x)) = magneticCoordinates false (Alternating.menu.curl false x)
    rw [weighted_coarse_assembly.2.2, ← matLin_mul_apply, hc, modal_coarse_curl]
  | true =>
    change matLin (RemeshingWhitneyNoDwellGeometry.curlMatrix fineMesh)
      (matLin fineElectricBasis (electricCoordinates true x)) =
        matLin fineMagneticBasis (magneticCoordinates true (Alternating.menu.curl true x))
    rw [weighted_fine_assembly.2.2, ← matLin_mul_apply, hf, matLin_mul_apply, modal_fine_curl]

/-- The native mass-adjoint curl matrices checked by `adjoint_matrix_equations`. -/
def nativeAdjoint : (v : Bool) → NativeMagnetic v →ₗ[ℝ] NativeElectric v
  | false => matLin coarseAdjointMatrix
  | true => matLin fineAdjointMatrix

private theorem modal_coarse_adjoint (b : ℝ) :
    electricCoordinates false (Alternating.witness.curlAdjoint false b) =
      matLin modalCoarseAdjoint (magneticCoordinates false b) := by
  rw [Alternating.coarse_adjoint_apply]
  change ![b, 0, 0] = matLin modalCoarseAdjoint (fun _ => b)
  funext i
  fin_cases i <;> norm_num [matLin_eval, modalCoarseAdjoint, Fin.sum_univ_one]

private theorem modal_fine_adjoint (b : Alternating.FineMagnetic) :
    electricCoordinates true (Alternating.witness.curlAdjoint true b) =
      matLin modalFineAdjoint (magneticCoordinates true b) := by
  rw [Alternating.fine_adjoint_apply]
  change ![b.1, 0, 0, 2 * b.2, 0] = matLin modalFineAdjoint ![b.1, b.2]
  funext i
  fin_cases i <;> norm_num [matLin_eval, modalFineAdjoint, Fin.sum_univ_two]

theorem adjoint_in_basis (v : Bool) (b : Alternating.Magnetic v) :
    nativeAdjoint v (magneticBasis v b) = electricBasis v (Alternating.witness.curlAdjoint v b) := by
  obtain ⟨_, _, hc, hf⟩ := adjoint_matrix_equations
  cases v with
  | false =>
    change matLin coarseAdjointMatrix (magneticCoordinates false b) =
      matLin coarseElectricBasis (electricCoordinates false (Alternating.witness.curlAdjoint false b))
    rw [hc, matLin_mul_apply, modal_coarse_adjoint]
  | true =>
    change matLin fineAdjointMatrix (matLin fineMagneticBasis (magneticCoordinates true b)) =
      matLin fineElectricBasis (electricCoordinates true (Alternating.witness.curlAdjoint true b))
    rw [← matLin_mul_apply, hf, matLin_mul_apply, modal_fine_adjoint]

/-- The native matrices satisfy the exact adjoint equation for the assembled curl and masses. -/
theorem native_adjoint_pair (v : Bool) : IsAdjointPair (nativeMagnetic v) (nativeMass v) (nativeAdjoint v) (nativeCurl v) := by
  intro b x
  obtain ⟨b', rfl⟩ := (magneticBasis v).surjective b
  obtain ⟨x', rfl⟩ := (electricBasis v).surjective x
  rw [adjoint_in_basis, curl_in_basis, electric_mass_in_basis, magnetic_mass_in_basis]
  exact Alternating.witness.curl_adjoint v _ _

private theorem metric_in_basis {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (basis : X ≃ₗ[ℝ] Y) {G : BilinForm ℝ X} {H : BilinForm ℝ Y} (metric : IsMetric G)
    (pairs : ∀ x y, H (basis x) (basis y) = G x y) : IsMetric H where
  symm := ⟨by
    intro x y
    obtain ⟨u, rfl⟩ := basis.surjective x
    obtain ⟨v, rfl⟩ := basis.surjective y
    rw [pairs, pairs, metric.symm.eq]⟩
  pos := by
    intro x hx
    obtain ⟨y, rfl⟩ := basis.surjective x
    rw [pairs]
    exact metric.pos y (fun hy => hx (by rw [hy, map_zero]))

private def nativeAdvance (v : Bool) : NativeState v →ₗ[ℝ] NativeState v :=
  (synchronizedShear (nativeCurl v) (nativeAdjoint v) 1).toLinearMap

private def nativeTransfer {v w : Bool} (e : Alternating.Edge v w) : NativeState v →ₗ[ℝ] NativeState w :=
  (nativeElectricTransfer e).prodMap (nativeMagneticTransfer e)

private theorem native_transfer_in_basis {v w : Bool} (e : Alternating.Edge v w)
    (x : Alternating.Electric v × Alternating.Magnetic v) :
    nativeTransfer e (stateBasis v x) = stateBasis w (Alternating.menu.transfer v w e x) :=
  Prod.ext (electric_transfer_in_basis e x.1) (magnetic_transfer_in_basis e x.2)

private theorem native_advance_in_basis {v w : Bool} (e : Alternating.Edge v w)
    (x : Alternating.Electric v × Alternating.Magnetic v) :
    nativeAdvance v (stateBasis v x) = stateBasis v (Alternating.menu.advance v w e x) := by
  have h := step_eq_synchronizedShear (Alternating.menu.massMetric v) (Alternating.witness.curl_adjoint v)
    (Alternating.menu.homogeneous v w e x)
  change Alternating.menu.advance v w e x =
    synchronizedShear (Alternating.menu.curl v) (Alternating.witness.curlAdjoint v) 1 x at h
  change synchronizedShear (nativeCurl v) (nativeAdjoint v) 1 (stateBasis v x) = _
  rw [h, synchronizedShear_apply, synchronizedShear_apply]
  simp only [stateBasis_apply, magneticHalf, ← curl_in_basis, ← adjoint_in_basis, map_add, map_sub, map_smul]

private theorem physical_energy_in_basis (v : Bool) (x : Alternating.Electric v × Alternating.Magnetic v) :
    physicalEnergy (nativeMass v) (nativeMagnetic v) (stateBasis v x) =
      physicalEnergy (Alternating.menu.mass v) (Alternating.menu.magnetic v) x := by
  simp only [physicalEnergy, stateBasis_apply, electric_mass_in_basis, magnetic_mass_in_basis]

/-- The assembled triangle with its own native masses, incidence curl, source interval,
and four native block remaps. -/
def nativeMenu : PhysicalMenu NativeElectric NativeMagnetic Alternating.Edge where
  mass := nativeMass
  magnetic := nativeMagnetic
  massMetric v := metric_in_basis (electricBasis v) (Alternating.menu.massMetric v) (electric_mass_in_basis v)
  magneticMetric v := metric_in_basis (magneticBasis v) (Alternating.menu.magneticMetric v) (magnetic_mass_in_basis v)
  curl := nativeCurl
  tau _ _ _ := 1
  advance v _ _ := nativeAdvance v
  homogeneous v _ _ x := synchronizedShear_step (native_adjoint_pair v) 1 x
  transfer _ _ := nativeTransfer
  contractive := by
    intro v w e x
    obtain ⟨u, rfl⟩ := (stateBasis v).surjective x
    rw [native_transfer_in_basis, physical_energy_in_basis, physical_energy_in_basis]
    exact Alternating.menu.contractive v w e u

/-- The native chronological action is intertwined with the actual modal menu on every label. -/
theorem native_action_in_basis (v w : Bool) (e : Alternating.Edge v w)
    (x : Alternating.Electric v × Alternating.Magnetic v) :
    nativeMenu.action v w e (stateBasis v x) = stateBasis w (Alternating.menu.action v w e x) := by
  change nativeTransfer e (nativeAdvance v (stateBasis v x)) = _
  rw [native_advance_in_basis e, native_transfer_in_basis]
  rfl

/-- The equivalence applies to whole chronological products of native actions. -/
theorem native_propagate_in_basis {v w : Bool} (p : Path Alternating.Edge v w)
    (x : Alternating.Electric v × Alternating.Magnetic v) :
    propagate nativeMenu.action p (stateBasis v x) = stateBasis w (propagate Alternating.menu.action p x) :=
  (observe_propagate (observe := fun v => (stateBasis v).toLinearMap)
    (fun v w e x => (native_action_in_basis v w e x).symm) p x).symm

private theorem modal_action_in_native_basis (v w : Bool) (e : Alternating.Edge v w) (x : NativeState v) :
    (stateBasis w).symm (nativeMenu.action v w e x) = Alternating.menu.action v w e ((stateBasis v).symm x) := by
  apply (stateBasis w).injective
  rw [LinearEquiv.apply_symm_apply, ← native_action_in_basis, LinearEquiv.apply_symm_apply]

def nativeSection (v : Bool) : NativeState v := stateBasis v (Alternating.sectionState v)

theorem native_section_coefficients :
    nativeSection false = (![1, -1, -2], 0) ∧ nativeSection true = (![1, -1, 0, -1, 1], 0) := by
  constructor
  · apply Prod.ext
    · change matLin coarseElectricBasis ![0, 1, 0] = ![1, -1, -2]
      funext i
      fin_cases i <;> norm_num [matLin_eval, coarseElectricBasis, Fin.sum_univ_three]
    · exact map_zero (magneticBasis false)
  · apply Prod.ext
    · change matLin fineElectricBasis ![0, 1, 0, 0, 0] = ![1, -1, 0, -1, 1]
      funext i
      fin_cases i <;> norm_num [matLin_eval, fineElectricBasis, Fin.sum_univ_succ]
    · exact map_zero (magneticBasis true)

/-- The native section is fixed under each synchronized step followed by its registered remap. -/
theorem native_section_fixed : nativeMenu.FixedSection nativeSection := by
  intro v w e
  rw [nativeSection, native_action_in_basis, Alternating.section_fixed]
  rfl

theorem native_section_energy (v : Bool) : nativeMenu.massPair v (nativeSection v) (nativeSection v) = 18 :=
  (physical_energy_in_basis v (Alternating.sectionState v)).trans (Alternating.section_energy v)

/-- The fixed section is separated from the span of all native future-product kernels. -/
theorem native_section_excluded (v : Bool) : nativeSection v ∉ Submodule.span ℝ (futureKernels nativeMenu.action v) := by
  intro h
  have inverse := futureKernel_span_le_comap
    (observe := fun v => (stateBasis v).symm.toLinearMap) modal_action_in_native_basis v h
  change (stateBasis v).symm (nativeSection v) ∈ Submodule.span ℝ (futureKernels Alternating.menu.action v) at inverse
  exact Alternating.section_excluded v (by simpa only [nativeSection, LinearEquiv.symm_apply_apply] using inverse)

def nativeGradient : NativeState false := stateBasis false Alternating.coarseGradient

theorem native_gradient_coefficients : nativeGradient = (![1, 1, 0], 0) := by
  apply Prod.ext
  · change matLin coarseElectricBasis ![0, 0, 1] = ![1, 1, 0]
    funext i
    fin_cases i <;> norm_num [matLin_eval, coarseElectricBasis, Fin.sum_univ_three]
  · exact map_zero (magneticBasis false)

/-- The actual native two-edge product erases a nonzero coarse stationary gradient. -/
theorem native_gradient_erased : nativeGradient ≠ 0 ∧
    propagate nativeMenu.action Alternating.gradientErasingPath nativeGradient = 0 := by
  constructor
  · intro hz
    apply Alternating.nonzero_future_kernel.1
    exact (stateBasis false).injective (hz.trans ((stateBasis false).map_zero).symm)
  · rw [nativeGradient, native_propagate_in_basis, Alternating.coarseGradient_erased, map_zero]

end

end Max.RemeshingRecurrentObservations.Controls.Triangle

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.native_action_in_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.native_action_in_basis

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.native_section_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.native_section_excluded

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Triangle.native_gradient_erased' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Triangle.native_gradient_erased
