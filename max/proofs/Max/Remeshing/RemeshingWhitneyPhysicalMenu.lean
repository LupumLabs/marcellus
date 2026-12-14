import Max.BackwardEuler.PassiveFeedback
import Max.Remeshing.RemeshingNeutralPhase
import Max.Remeshing.RemeshingWhitneyCertificate
import Max.BackwardEuler.VariableStepLeapfrog

/-! # Physical interpretation of the exact Whitney remeshing menus -/

namespace Max.RemeshingWhitneyPhysicalMenu

set_option autoImplicit false

open LinearMap (BilinForm)
open Matrix
open PassiveFeedback (IsMetric)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (PhysicalMenu futureKernels outgoingKernels_subset_futureKernels)
open RemeshingPhaseCertificate (propagate propagate_snoc)
open NeutralPhaseObstruction (outgoingKernels)
open RemeshingWhitneyCertificate (Mesh Edge State action unstableAction)
open RemeshingWhitneyControls
open VariableStepLeapfrog (Step magneticHalf physicalEnergy)

private def packed (e b : ℕ) :
    ((Fin e → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (e + b) → ℝ) where
  toFun x := Fin.append x.1 x.2
  invFun x := (x ∘ Fin.castAdd b, x ∘ Fin.natAdd e)
  left_inv x := Prod.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun i => Fin.append_right _ _ i)
  right_inv x := funext fun i =>
    Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
  map_add' x y := funext fun i => Fin.addCases
    (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i
  map_smul' c x := funext fun i => Fin.addCases
    (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i

private theorem real_blocks_mulVec {m p n q : ℕ}
    (A : Mat m n) (B : Mat m q) (C : Mat p n) (D : Mat p q)
    (x : Fin n → ℝ) (y : Fin q → ℝ) :
    realMat (blocks A B C D) *ᵥ Fin.append x y =
      Fin.append (realMat A *ᵥ x + realMat B *ᵥ y) (realMat C *ᵥ x + realMat D *ᵥ y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [realMat, blocks, Matrix.reindex_apply, mulVec, dotProduct, Fin.sum_univ_add]

private theorem real_blockDiagonal_mulVec {m p n q : ℕ} (A : Mat m n) (D : Mat p q)
    (x : Fin n → ℝ) (y : Fin q → ℝ) :
    realMat (blockDiagonal A D) *ᵥ Fin.append x y =
      Fin.append (realMat A *ᵥ x) (realMat D *ᵥ y) := by
  unfold RemeshingWhitneyControls.blockDiagonal
  rw [real_blocks_mulVec]
  have zero (m n : ℕ) : realMat (0 : Mat m n) = 0 :=
    Matrix.map_zero (Rat.castHom ℝ) (map_zero _)
  simp [zero]

private theorem physicalEnergy_packed {e b : ℕ} (M : Mat e e) (N : Mat b b)
    (x : (Fin e → ℝ) × (Fin b → ℝ)) :
    physicalEnergy (realMat M).toBilin' (realMat N).toBilin' x =
      squaredEnergy (realMat (blockDiagonal M N)) (packed e b x) := by
  change _ = squaredEnergy _ (Fin.append x.1 x.2)
  simp [physicalEnergy, toBilin'_apply', squaredEnergy, real_blockDiagonal_mulVec,
    dotProduct, Fin.sum_univ_add]

private theorem form_symmetric {n : ℕ} {M : Mat n n} (h : Mᵀ = M) :
    (realMat M).toBilin'.IsSymm := by
  constructor
  intro x y
  have hReal : (realMat M)ᵀ = realMat M := congrArg realMat h
  rw [toBilin'_apply', toBilin'_apply', ← hReal, dotProduct_transpose_mulVec, hReal]

private theorem matrix_adjoint {e b : ℕ} {M : Mat e e} {N : Mat b b} {C : Mat b e} {A : Mat e b}
    (hM : Mᵀ = M) (hN : Nᵀ = N) (h : M * A = Cᵀ * N) :
    LinearMap.IsAdjointPair (realMat N).toBilin' (realMat M).toBilin'
      (realMat A).toLin' (realMat C).toLin' := by
  intro y x
  have hReal : realMat M * realMat A = (realMat C)ᵀ * realMat N := by
    change realMat M * realMat A = realMat Cᵀ * realMat N
    simpa only [realMat_mul] using congrArg realMat h
  rw [(form_symmetric hM).eq ((realMat A).toLin' y) x,
    (form_symmetric hN).eq y ((realMat C).toLin' x)]
  simp only [toBilin'_apply', toLin'_apply]
  rw [mulVec_mulVec, hReal, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm x,
    ← dotProduct_mulVec, dotProduct_comm]

private theorem real_smul {m n : ℕ} (c : ℚ) (A : Mat m n) :
    realMat (c • A) = (c : ℝ) • realMat A := by
  ext i j
  simp [realMat, smul_eq_mul]

private theorem real_neg {m n : ℕ} (A : Mat m n) :
    realMat (-A) = -realMat A := by
  ext i j
  simp [realMat]

private theorem synchronized_mulVec {e b : ℕ} (τ : ℚ) (C : Mat b e) (A : Mat e b)
    (x : (Fin e → ℝ) × (Fin b → ℝ)) :
    let half := magneticHalf (realMat C).toLin' (τ : ℝ) x
    let nextE := x.1 + (τ : ℝ) • (realMat A).toLin' half
    realMat (synchronizedStep τ C A) *ᵥ packed e b x =
      packed e b (nextE, half - ((τ : ℝ) / 2) • (realMat C).toLin' nextE) := by
  have zero (m n : ℕ) : realMat (0 : Mat m n) = 0 :=
    Matrix.map_zero (Rat.castHom ℝ) (map_zero _)
  simp [synchronizedStep, realMat_mul, ← mulVec_mulVec, real_blocks_mulVec, packed,
    magneticHalf, toLin'_apply, realMat_one, zero, real_smul, real_neg, smul_mulVec, neg_mulVec,
    sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

private theorem synchronized_actual_step {e b : ℕ} {M : Mat e e} {N : Mat b b}
    {C : Mat b e} {A : Mat e b} (hM : Mᵀ = M) (hN : Nᵀ = N) (h : M * A = Cᵀ * N)
    (τ : ℚ) (x : (Fin e → ℝ) × (Fin b → ℝ)) :
    Step (realMat M).toBilin' (realMat N).toBilin' (realMat C).toLin' (τ : ℝ) x
      ((packed e b).symm (realMat (synchronizedStep τ C A) *ᵥ packed e b x)) 0 := by
  rw [synchronized_mulVec, LinearEquiv.symm_apply_apply]
  constructor
  · intro w
    simp only [add_sub_cancel_left, BilinForm.smul_left, LinearMap.zero_apply, add_zero]
    rw [matrix_adjoint hM hN h _ w]
  · rfl

private theorem metrics {e b : ℕ} {M : Mat e e} {N : Mat b b}
    (hM : Mᵀ = M) (hN : Nᵀ = N) (positive : (realMat (blockDiagonal M N)).PosDef) :
    IsMetric (realMat M).toBilin' ∧ IsMetric (realMat N).toBilin' := by
  have pos (x : (Fin e → ℝ) × (Fin b → ℝ)) (hx : x ≠ 0) :
      0 < physicalEnergy (realMat M).toBilin' (realMat N).toBilin' x := by
    rw [physicalEnergy_packed]
    have hp : packed e b x ≠ 0 := fun h => hx ((packed e b).injective (h.trans (map_zero _).symm))
    simpa only [squaredEnergy, star_trivial] using positive.dotProduct_mulVec_pos hp
  refine ⟨⟨form_symmetric hM, fun x hx => ?_⟩, ⟨form_symmetric hN, fun x hx => ?_⟩⟩
  · simpa [physicalEnergy] using pos (x, 0) (fun h => hx (congrArg Prod.fst h))
  · simpa [physicalEnergy] using pos (0, x) (fun h => hx (congrArg Prod.snd h))

abbrev electricDimension : Mesh → ℕ
  | .coarse => 3
  | .fine => 5

abbrev magneticDimension : Mesh → ℕ
  | .coarse => 1
  | .fine => 2

abbrev Electric (v : Mesh) := Fin (electricDimension v) → ℝ
abbrev Magnetic (v : Mesh) := Fin (magneticDimension v) → ℝ
abbrev Fields (v : Mesh) := Electric v × Magnetic v

/-- The packed state has precisely the coefficient order of the checked Whitney matrices. -/
def coordinates : (v : Mesh) → Fields v ≃ₗ[ℝ] State v
  | .coarse => packed 3 1
  | .fine => packed 5 2

private def electricMass : (v : Mesh) → Mat (electricDimension v) (electricDimension v)
  | .coarse => coarseElectricMass
  | .fine => fineElectricMass

private def magneticMass : (v : Mesh) → Mat (magneticDimension v) (magneticDimension v)
  | .coarse => coarseMagneticMass
  | .fine => fineMagneticMass

private def curlMatrix : (v : Mesh) → Mat (magneticDimension v) (electricDimension v)
  | .coarse => coarseCurl
  | .fine => fineCurl

private noncomputable def sourceMass (v : Mesh) : BilinForm ℝ (Electric v) :=
  (realMat (electricMass v)).toBilin'

private noncomputable def sourceMagnetic (v : Mesh) : BilinForm ℝ (Magnetic v) :=
  (realMat (magneticMass v)).toBilin'

private theorem source_metric (v : Mesh) : IsMetric (sourceMass v) ∧ IsMetric (sourceMagnetic v) := by
  cases v with
  | coarse => exact metrics (by decide +kernel) (by decide +kernel) coarse_physical_positive.2
  | fine => exact metrics (by decide +kernel) (by decide +kernel) fine_physical_positive.2

private theorem source_energy (v : Mesh) (x : Fields v) :
    physicalEnergy (sourceMass v) (sourceMagnetic v) x =
      RemeshingWhitneyCertificate.physical v (coordinates v x) := by
  cases v
  · exact physicalEnergy_packed coarseElectricMass coarseMagneticMass x
  · exact physicalEnergy_packed fineElectricMass fineMagneticMass x

private def stepMatrix : (v : Mesh) → Mat (RemeshingWhitneyCertificate.dimension v)
    (RemeshingWhitneyCertificate.dimension v)
  | .coarse => coarseStep (1 / 5)
  | .fine => fineStep (1 / 5)

inductive Transfers
  | principal
  | adverse

private def jumpMatrix (choice : Transfers) : ∀ {v w : Mesh}, Edge v w →
    Mat (RemeshingWhitneyCertificate.dimension w) (RemeshingWhitneyCertificate.dimension v)
  | _, _, .coarseDwell => 1
  | _, _, .fineDwell => 1
  | _, _, .refine => match choice with
    | .principal => refineTransfer
    | .adverse => unstableRefine
  | _, _, .coarsen => match choice with
    | .principal => coarsenTransfer
    | .adverse => unstableCoarsen

private noncomputable def fromMatrix {v w : Mesh}
    (A : Mat (RemeshingWhitneyCertificate.dimension w) (RemeshingWhitneyCertificate.dimension v)) :
    Fields v →ₗ[ℝ] Fields w :=
  (coordinates w).symm.toLinearMap.comp ((realMat A).toLin'.comp (coordinates v).toLinearMap)

private theorem coordinates_fromMatrix {v w : Mesh}
    (A : Mat (RemeshingWhitneyCertificate.dimension w) (RemeshingWhitneyCertificate.dimension v))
    (x : Fields v) : coordinates w (fromMatrix A x) = realMat A *ᵥ coordinates v x := by
  simp [fromMatrix, toLin'_apply]

private theorem actual_step (v : Mesh) (x : Fields v) :
    Step (sourceMass v) (sourceMagnetic v) (realMat (curlMatrix v)).toLin' (1 / 5)
      x (fromMatrix (stepMatrix v) x) 0 := by
  have time : ((1 / 5 : ℚ) : ℝ) = 1 / 5 := by norm_num
  rw [← time]
  cases v
  · exact synchronized_actual_step (by decide +kernel) (by decide +kernel)
      mass_adjoint_identities.1 (1 / 5) x
  · exact synchronized_actual_step (by decide +kernel) (by decide +kernel)
      mass_adjoint_identities.2 (1 / 5) x

private theorem jump_contractive (choice : Transfers) {v w : Mesh} (e : Edge v w) (x : Fields v) :
    physicalEnergy (sourceMass w) (sourceMagnetic w) (fromMatrix (jumpMatrix choice e) x) ≤
      physicalEnergy (sourceMass v) (sourceMagnetic v) x := by
  rw [source_energy, source_energy, coordinates_fromMatrix]
  cases e with
  | coarseDwell => simp [jumpMatrix, realMat_one]
  | fineDwell => simp [jumpMatrix, realMat_one]
  | refine =>
    cases choice
    · exact (safe_refine_physical _).le
    · exact unstable_refine_physical _
  | coarsen =>
    cases choice
    · exact safe_coarsen_physical _
    · exact unstable_coarsen_physical _

/-- Both transfer choices meet the physical mass budget on the registered Whitney spaces. -/
noncomputable def menu (choice : Transfers) : PhysicalMenu Electric Magnetic Edge where
  mass := sourceMass
  magnetic := sourceMagnetic
  massMetric v := (source_metric v).1
  magneticMetric v := (source_metric v).2
  curl v := (realMat (curlMatrix v)).toLin'
  tau _ _ _ := 1 / 5
  advance v _ _ := fromMatrix (stepMatrix v)
  homogeneous v _ _ x := actual_step v x
  transfer _ _ e := fromMatrix (jumpMatrix choice e)
  contractive _ _ e x := jump_contractive choice e x

private theorem fromMatrix_one (v : Mesh) :
    fromMatrix (1 : Mat (RemeshingWhitneyCertificate.dimension v) _) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (coordinates v).injective
  simp [coordinates_fromMatrix, realMat_one]

theorem menu_has_dwell (choice : Transfers) : (menu choice).HasDwell := by
  intro v
  cases v
  · exact ⟨.coarseDwell, by norm_num [menu], fromMatrix_one .coarse⟩
  · exact ⟨.fineDwell, by norm_num [menu], fromMatrix_one .fine⟩

private def path_between : (v w : Mesh) → Path Edge v w
  | .coarse, .coarse => .nil
  | .fine, .fine => .nil
  | .coarse, .fine => Path.nil.snoc .refine
  | .fine, .coarse => Path.nil.snoc .coarsen

noncomputable def registeredAction (choice : Transfers) :
    ∀ v w, Edge v w → State v →ₗ[ℝ] State w :=
  match choice with
  | .principal => action (1 / 5)
  | .adverse => unstableAction

/-- Physical admission factors the same chronological operators as the registered controls. -/
theorem coordinates_action (choice : Transfers) {v w : Mesh} (e : Edge v w) (x : Fields v) :
    coordinates w ((menu choice).action v w e x) =
      registeredAction choice v w e (coordinates v x) := by
  change coordinates w (fromMatrix (jumpMatrix choice e) (fromMatrix (stepMatrix v) x)) = _
  simp only [coordinates_fromMatrix, mulVec_mulVec, ← realMat_mul]
  cases e <;> cases choice <;>
    simp [registeredAction, action, unstableAction, jumpMatrix, stepMatrix,
      unstableForwardEdge, unstableBackwardEdge, toLin'_apply]

theorem coordinates_propagate (choice : Transfers) {v w : Mesh} (p : Path Edge v w) (x : Fields v) :
    coordinates w (propagate (menu choice).action p x) =
      propagate (registeredAction choice) p (coordinates v x) := by
  induction p with
  | nil => rfl
  | snoc p e ih => rw [propagate_snoc, propagate_snoc, coordinates_action, ih]

/-- In either registered menu, a nonzero common fixed field lies outside the span of
directions lost on legal future paths, in the original coefficient coordinates. -/
theorem registered_dwell_excludes_future_kernel_span (choice : Transfers) (q : (v : Mesh) → State v)
    (fixed : ∀ v w (e : Edge v w), registeredAction choice v w e (q v) = q w)
    (v : Mesh) (nonzero : q v ≠ 0) :
    q v ∉ Submodule.span ℝ (futureKernels (registeredAction choice) v) := by
  let fields (v : Mesh) := (coordinates v).symm (q v)
  have bound : (menu choice).FixedSection fields := by
    intro v w e
    apply (coordinates w).injective
    simpa only [coordinates_action, fields, LinearEquiv.apply_symm_apply] using fixed v w e
  have fields_ne : fields v ≠ 0 := by
    intro h
    have hPacked := congrArg (coordinates v) h
    simp only [fields, LinearEquiv.apply_symm_apply, map_zero] at hPacked
    exact nonzero hPacked
  have excluded := (menu choice).not_mem_future_kernel_span_of_returns bound
    ((menu choice).stationary_of_dwell bound (menu_has_dwell choice)) v fields_ne
    (fun w _ => ⟨path_between w v⟩)
  let span := Submodule.span ℝ (futureKernels (menu choice).action v)
  have maps : Submodule.span ℝ (futureKernels (registeredAction choice) v) ≤
      span.comap (coordinates v).symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, p, hx⟩
    change (coordinates v).symm x ∈ span
    apply Submodule.subset_span
    refine ⟨w, p, (coordinates w).injective ?_⟩
    simpa only [coordinates_propagate, LinearEquiv.apply_symm_apply, map_zero] using hx
  exact fun h => excluded (maps h)

theorem registered_dwell_excludes (choice : Transfers) (q : (v : Mesh) → State v)
    (fixed : ∀ v w (e : Edge v w), registeredAction choice v w e (q v) = q w)
    (v : Mesh) (nonzero : q v ≠ 0) :
    q v ∉ Submodule.span ℝ (outgoingKernels (registeredAction choice) v) :=
  fun h => registered_dwell_excludes_future_kernel_span choice q fixed v nonzero
    (Submodule.span_mono (outgoingKernels_subset_futureKernels (registeredAction choice) v) h)

end Max.RemeshingWhitneyPhysicalMenu

/-- info: 'Max.RemeshingWhitneyPhysicalMenu.coordinates_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyPhysicalMenu.coordinates_action

/-- info: 'Max.RemeshingWhitneyPhysicalMenu.registered_dwell_excludes_future_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyPhysicalMenu.registered_dwell_excludes_future_kernel_span
