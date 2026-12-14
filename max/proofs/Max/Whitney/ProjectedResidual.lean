import Mathlib.Analysis.Real.Sqrt
import Max.Frontiers.MixedPairing

/-! A field projection controls a final signed residual when the certificate
bounds the mask and the other signed terms on the physical complement. -/

namespace Max.ProjectedResidual

open Matrix Max.MixedPairing

set_option autoImplicit false

/-- Factorization and reproduction identify the projector's range with the
supplied gradients, including when the gradient columns are dependent. -/
theorem gradient_range_checks {K X S : Type*} [Semiring K] [Fintype X] [Fintype S]
    (projector : Matrix X X K) (gradient : Matrix X S K) (factor : Matrix S X K)
    (factored : projector = gradient * factor) (fixes : projector * gradient = gradient) :
    projector * projector = projector ∧
      ∀ {I : Type*} (action : Matrix I X K), action * projector = 0 ↔ action * gradient = 0 := by
  constructor
  · calc
      projector * projector = projector * (gradient * factor) :=
        congrArg (fun p => projector * p) factored
      _ = gradient * factor := by rw [← Matrix.mul_assoc, fixes]
      _ = projector := factored.symm
  · intro I action
    constructor
    · intro killsProjector
      calc
        action * gradient = action * (projector * gradient) :=
          congrArg (fun g => action * g) fixes.symm
        _ = 0 := by rw [← Matrix.mul_assoc, killsProjector, Matrix.zero_mul]
    · intro killsGradient
      calc
        action * projector = action * (gradient * factor) :=
          congrArg (fun p => action * p) factored
        _ = 0 := by rw [← Matrix.mul_assoc, killsGradient, Matrix.zero_mul]

variable {I X : Type*} [Fintype I] [Fintype X]

private theorem mixed_project (matrix : Matrix I X ℝ) (projector : Matrix X X ℝ)
    (i : I → ℝ) (e : X → ℝ) :
    mixed (matrix * projector) i e = mixed matrix i (projector *ᵥ e) := by
  simp only [mixed, mulVec_mulVec]

private theorem energy_pullback (field projector : Matrix X X ℝ) (e : X → ℝ) :
    energy (projectorᵀ * field * projector) e = energy field (projector *ᵥ e) := by
  simp only [energy, mixed]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The denominator is the energy of the component after projection. This
permits a singular pulled-back Gram even when the physical metric is positive. -/
abbrev ComponentBound (matrix : Matrix I X ℝ) (currentMetric : Matrix I I ℝ)
    (fieldMetric component : Matrix X X ℝ) (boundSq : ℝ) : Prop :=
  UniformBound (matrix * component) currentMetric
    (componentᵀ * fieldMetric * component) boundSq

/-- A component certificate can be proved directly on the projected vectors. -/
theorem component_bound_iff (matrix : Matrix I X ℝ) (currentMetric : Matrix I I ℝ)
    (fieldMetric component : Matrix X X ℝ) (boundSq : ℝ) :
    ComponentBound matrix currentMetric fieldMetric component boundSq ↔
      ∀ i e, (mixed matrix i (component *ᵥ e)) ^ 2 ≤
        boundSq * energy currentMetric i * energy fieldMetric (component *ᵥ e) := by
  simp only [ComponentBound, UniformBound, energy_pullback]
  simp only [mixed_project]

/-- A global bound in the physical metrics also bounds any selected component. -/
theorem component_of_uniform_bound (matrix : Matrix I X ℝ) (currentMetric : Matrix I I ℝ)
    (fieldMetric component : Matrix X X ℝ) (boundSq : ℝ)
    (global : UniformBound matrix currentMetric fieldMetric boundSq) :
    ComponentBound matrix currentMetric fieldMetric component boundSq :=
  (component_bound_iff matrix currentMetric fieldMetric component boundSq).mpr
    (fun i e => global i (component *ᵥ e))

/-- A volume-orthogonal projection remains orthogonal in the graph Gram when
the physical curl vanishes on the projected gradients. -/
theorem graph_self_adjoint_of_curl_zero {C : Type*} [Fintype C]
    (volume projector : Matrix X X ℝ) (curl : Matrix C X ℝ) (curlMetric : Matrix C C ℝ)
    (ell : ℝ) (volumeAdjoint : projectorᵀ * volume = volume * projector)
    (curlZero : curl * projector = 0) :
    projectorᵀ * (volume + ell ^ 2 • (curlᵀ * curlMetric * curl)) =
      (volume + ell ^ 2 • (curlᵀ * curlMetric * curl)) * projector := by
  have transposedCurlZero : projectorᵀ * curlᵀ = 0 := by
    rw [← Matrix.transpose_mul, curlZero, Matrix.transpose_zero]
  have left : projectorᵀ * (curlᵀ * curlMetric * curl) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transposedCurlZero, Matrix.zero_mul, Matrix.zero_mul]
  have right : curlᵀ * curlMetric * curl * projector = 0 := by
    rw [Matrix.mul_assoc, curlZero, Matrix.mul_zero]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, left, right,
    smul_zero, add_zero, volumeAdjoint]

/-- Idempotence and self-adjointness in the physical Gram certify the split. -/
theorem physical_energy_split [DecidableEq X] (fieldMetric projector : Matrix X X ℝ)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * fieldMetric = fieldMetric * projector) (e : X → ℝ) :
    energy fieldMetric e = energy fieldMetric (projector *ᵥ e) +
      energy fieldMetric ((1 - projector) *ᵥ e) := by
  have projected : projectorᵀ * fieldMetric * projector = fieldMetric * projector := by
    rw [selfAdjoint, Matrix.mul_assoc, idempotent]
  have orthogonal : projectorᵀ * fieldMetric * (1 - projector) = 0 := by
    rw [selfAdjoint, mul_sub, mul_one, Matrix.mul_assoc, idempotent, sub_self]
  have complementary : (1 - projector)ᵀ * fieldMetric * (1 - projector) =
      fieldMetric - fieldMetric * projector := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, sub_mul,
      orthogonal, sub_zero, mul_sub, mul_one]
  rw [← energy_pullback, ← energy_pullback, projected, complementary]
  simp only [energy, mixed_sub]
  ring

private theorem physical_component_action (matrix : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (fieldMetric component : Matrix X X ℝ) (cap : ℝ)
    (bound : ComponentBound matrix currentMetric fieldMetric component (cap ^ 2))
    (i : I → ℝ) (e : X → ℝ) (cap_nonnegative : 0 ≤ cap)
    (current_nonnegative : 0 ≤ energy currentMetric i)
    (field_nonnegative : 0 ≤ energy fieldMetric (component *ᵥ e)) :
    |mixed matrix i (component *ᵥ e)| ≤
      cap * √(energy currentMetric i) * √(energy fieldMetric (component *ᵥ e)) := by
  have squared := (component_bound_iff matrix currentMetric fieldMetric component (cap ^ 2)).mp
    bound i e
  have rhs_nonnegative :
      0 ≤ cap * √(energy currentMetric i) * √(energy fieldMetric (component *ᵥ e)) :=
    mul_nonneg (mul_nonneg cap_nonnegative (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) rhs_nonnegative).mp
  simpa only [sq_abs, mul_pow, Real.sq_sqrt current_nonnegative,
    Real.sq_sqrt field_nonnegative] using squared

variable [DecidableEq X]

private theorem complement_idempotent (projector : Matrix X X ℝ)
    (idempotent : projector * projector = projector) :
    (1 - projector) * (1 - projector) = 1 - projector := by
  rw [sub_mul, one_mul, mul_sub, mul_one, idempotent, sub_self, sub_zero]

omit [Fintype I] in
/-- The projected raw rule preserves the compatible reference term and agrees
with the raw rule on the complement. Its repair acts only on gradients. -/
theorem projected_raw_identities (reference mask : Matrix I X ℝ)
    (projector : Matrix X X ℝ) (idempotent : projector * projector = projector)
    (reference_compatible : reference * projector = 0) :
    let q := 1 - projector
    (reference + mask) * q - reference = mask * q ∧
      (reference + mask) * q * projector = 0 ∧
      ((reference + mask) * q - (reference + mask)) * q = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_sub reference, Matrix.mul_one, reference_compatible, sub_zero]
    abel
  · rw [Matrix.mul_assoc, sub_mul, one_mul, idempotent, sub_self, Matrix.mul_zero]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, complement_idempotent projector idempotent, sub_self]

/-- The sharp squared bound for the ideal projected rule is exactly the mask
bound on the physical complement. -/
theorem projected_raw_bound_iff (reference mask : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (fieldMetric projector : Matrix X X ℝ) (boundSq : ℝ)
    (bound_nonnegative : 0 ≤ boundSq)
    (current_nonnegative : QuadraticNonnegative currentMetric)
    (field_nonnegative : QuadraticNonnegative fieldMetric)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * fieldMetric = fieldMetric * projector)
    (reference_compatible : reference * projector = 0) :
    UniformBound ((reference + mask) * (1 - projector) - reference) currentMetric fieldMetric boundSq ↔
      ComponentBound mask currentMetric fieldMetric (1 - projector) boundSq := by
  rw [(projected_raw_identities reference mask projector idempotent reference_compatible).1,
    component_bound_iff]
  constructor
  · intro bound i e
    have tested := bound i ((1 - projector) *ᵥ e)
    simpa only [mixed_project, mulVec_mulVec, complement_idempotent projector idempotent] using tested
  · intro bound i e
    have contracted : energy fieldMetric ((1 - projector) *ᵥ e) ≤ energy fieldMetric e := by
      rw [physical_energy_split fieldMetric projector idempotent selfAdjoint e]
      exact le_add_of_nonneg_left (field_nonnegative _)
    rw [mixed_project]
    exact (bound i e).trans (mul_le_mul_of_nonneg_left contracted
      (mul_nonneg bound_nonnegative (current_nonnegative i)))

omit [Fintype I] in
/-- The difference from the ideal projected rule accounts for all additional
gradient leakage and complementary repair in the stored rule. -/
theorem stored_projected_raw_residual (stored reference mask : Matrix I X ℝ)
    (projector : Matrix X X ℝ) (idempotent : projector * projector = projector)
    (reference_compatible : reference * projector = 0) :
    let q := 1 - projector
    let extra := stored - (reference + mask) * q
    stored - reference = mask * q + extra ∧
      (stored - reference) * projector = extra * projector ∧
      (stored - (reference + mask)) * projector = extra * projector - mask * projector ∧
      (stored - (reference + mask)) * q = extra * q := by
  dsimp only
  obtain ⟨idealResidual, idealCompatible, idealRepairComplement⟩ :=
    projected_raw_identities reference mask projector idempotent reference_compatible
  have leakage : (stored - reference) * projector =
      (stored - (reference + mask) * (1 - projector)) * projector := by
    rw [Matrix.sub_mul, Matrix.sub_mul, reference_compatible, idealCompatible]
  refine ⟨?_, leakage, ?_, ?_⟩
  · rw [← idealResidual]
    abel
  · calc
      _ = ((stored - reference) - mask) * projector := by
        congr 1
        abel
      _ = _ := by rw [Matrix.sub_mul, leakage]
  · calc
      _ = ((stored - (reference + mask) * (1 - projector)) +
            ((reference + mask) * (1 - projector) - (reference + mask))) * (1 - projector) := by
        congr 1
        abel
      _ = _ := by rw [Matrix.add_mul, idealRepairComplement, add_zero]

omit [Fintype I] in
/-- For an assembled raw rule and the complement actually applied, the signed
storage deviation splits into coefficient, assembly, and projection errors. -/
theorem projected_storage_error_decomposition (stored raw reference mask : Matrix I X ℝ)
    (projector appliedComplement : Matrix X X ℝ) :
    stored - (reference + mask) * (1 - projector) =
      (stored - raw * appliedComplement) + (raw - (reference + mask)) * appliedComplement +
        (reference + mask) * (appliedComplement - (1 - projector)) := by
  rw [Matrix.sub_mul, Matrix.mul_sub (reference + mask) appliedComplement (1 - projector)]
  abel

/-- The final residual is split between the physical gradient and complement.
The mask and all other signed terms share the complementary field budget.
The leakage bound uses the gradient component of the actual residual. -/
theorem projected_residual_bound (stored reference mask other : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (fieldMetric projector : Matrix X X ℝ)
    (maskCap otherCap leakageCap : ℝ)
    (current_nonnegative : QuadraticNonnegative currentMetric)
    (field_nonnegative : QuadraticNonnegative fieldMetric)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * fieldMetric = fieldMetric * projector)
    (complete : stored - reference = mask + other)
    (mask_nonnegative : 0 ≤ maskCap) (other_nonnegative : 0 ≤ otherCap)
    (leakage_nonnegative : 0 ≤ leakageCap)
    (masked : ComponentBound mask currentMetric fieldMetric (1 - projector) (maskCap ^ 2))
    (repair : ComponentBound other currentMetric fieldMetric (1 - projector) (otherCap ^ 2))
    (leakage : ComponentBound (stored - reference) currentMetric fieldMetric projector
      (leakageCap ^ 2)) :
    UniformBound (stored - reference) currentMetric fieldMetric
      ((maskCap + otherCap) ^ 2 + leakageCap ^ 2) := by
  intro i e
  let p := projector *ᵥ e
  let q := (1 - projector) *ᵥ e
  let ci := √(energy currentMetric i)
  let gp := √(energy fieldMetric p)
  let cq := √(energy fieldMetric q)
  have hci : 0 ≤ ci := Real.sqrt_nonneg _
  have hgp : 0 ≤ gp := Real.sqrt_nonneg _
  have hcq : 0 ≤ cq := Real.sqrt_nonneg _
  have splitField : e = q + p := by
    simp [p, q, sub_mulVec]
  have splitAction : mixed (stored - reference) i e =
      mixed mask i q + mixed other i q + mixed (stored - reference) i p := by
    conv_lhs => rw [splitField]
    simp only [mixed, mulVec_add, dotProduct_add]
    congr 1
    rw [complete, add_mulVec, dotProduct_add]
  have maskAction : |mixed mask i q| ≤ maskCap * ci * cq :=
    physical_component_action _ _ _ _ _ masked i e mask_nonnegative
      (current_nonnegative i) (field_nonnegative q)
  have otherAction : |mixed other i q| ≤ otherCap * ci * cq :=
    physical_component_action _ _ _ _ _ repair i e other_nonnegative
      (current_nonnegative i) (field_nonnegative q)
  have gradientAction : |mixed (stored - reference) i p| ≤ leakageCap * ci * gp :=
    physical_component_action _ _ _ _ _ leakage i e leakage_nonnegative
      (current_nonnegative i) (field_nonnegative p)
  have action : |mixed (stored - reference) i e| ≤
      ci * ((maskCap + otherCap) * cq + leakageCap * gp) := by
    rw [splitAction]
    calc
      _ ≤ (|mixed mask i q| + |mixed other i q|) + |mixed (stored - reference) i p| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ (maskCap * ci * cq + otherCap * ci * cq) + leakageCap * ci * gp :=
        add_le_add (add_le_add maskAction otherAction) gradientAction
      _ = _ := by ring
  have rhs_nonnegative : 0 ≤ ci * ((maskCap + otherCap) * cq + leakageCap * gp) :=
    mul_nonneg hci (add_nonneg (mul_nonneg (add_nonneg mask_nonnegative other_nonnegative) hcq)
      (mul_nonneg leakage_nonnegative hgp))
  have squared := (sq_le_sq₀ (abs_nonneg _) rhs_nonnegative).mpr action
  rw [sq_abs, mul_pow] at squared
  have energySplit : cq ^ 2 + gp ^ 2 = energy fieldMetric e := by
    dsimp only [cq, gp]
    rw [Real.sq_sqrt (field_nonnegative q), Real.sq_sqrt (field_nonnegative p), add_comm]
    exact (physical_energy_split fieldMetric projector idempotent selfAdjoint e).symm
  have cauchy : ((maskCap + otherCap) * cq + leakageCap * gp) ^ 2 ≤
      ((maskCap + otherCap) ^ 2 + leakageCap ^ 2) * (cq ^ 2 + gp ^ 2) := by
    nlinarith only [sq_nonneg ((maskCap + otherCap) * gp - leakageCap * cq)]
  calc
    _ ≤ ci ^ 2 * (((maskCap + otherCap) * cq + leakageCap * gp) ^ 2) := squared
    _ ≤ ci ^ 2 * (((maskCap + otherCap) ^ 2 + leakageCap ^ 2) * (cq ^ 2 + gp ^ 2)) :=
      mul_le_mul_of_nonneg_left cauchy (sq_nonneg _)
    _ = _ := by
      rw [energySplit]
      dsimp only [ci]
      rw [Real.sq_sqrt (current_nonnegative i)]
      ring

/-- Bound the final stored rule using the physical mask and the two blocks of
the deviation from exact projection of the raw rule. -/
theorem stored_projected_raw_bound (stored reference mask : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (fieldMetric projector : Matrix X X ℝ)
    (maskCap storageCap leakageCap : ℝ)
    (current_nonnegative : QuadraticNonnegative currentMetric)
    (field_nonnegative : QuadraticNonnegative fieldMetric)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * fieldMetric = fieldMetric * projector)
    (reference_compatible : reference * projector = 0)
    (mask_nonnegative : 0 ≤ maskCap) (storage_nonnegative : 0 ≤ storageCap)
    (leakage_nonnegative : 0 ≤ leakageCap)
    (masked : ComponentBound mask currentMetric fieldMetric (1 - projector) (maskCap ^ 2))
    (storage : ComponentBound (stored - (reference + mask) * (1 - projector))
      currentMetric fieldMetric (1 - projector) (storageCap ^ 2))
    (leakage : ComponentBound (stored - (reference + mask) * (1 - projector))
      currentMetric fieldMetric projector (leakageCap ^ 2)) :
    UniformBound (stored - reference) currentMetric fieldMetric
      ((maskCap + storageCap) ^ 2 + leakageCap ^ 2) := by
  obtain ⟨_, residualGradient, _, repairComplement⟩ :=
    stored_projected_raw_residual stored reference mask projector idempotent reference_compatible
  refine projected_residual_bound stored reference mask (stored - (reference + mask))
    currentMetric fieldMetric projector maskCap storageCap leakageCap current_nonnegative
    field_nonnegative idempotent selfAdjoint (by abel) mask_nonnegative storage_nonnegative
    leakage_nonnegative masked ?_ ?_
  · simpa only [ComponentBound, repairComplement] using storage
  · simpa only [ComponentBound, residualGradient] using leakage

/-- Separate compatibility checks for the exact and stored forms remove the
gradient leakage. The complementary repair still needs its own bound. -/
theorem exact_gradient_residual_bound (stored reference mask other : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (fieldMetric projector : Matrix X X ℝ)
    (maskCap otherCap : ℝ)
    (current_nonnegative : QuadraticNonnegative currentMetric)
    (field_nonnegative : QuadraticNonnegative fieldMetric)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * fieldMetric = fieldMetric * projector)
    (complete : stored - reference = mask + other)
    (stored_compatible : stored * projector = 0) (reference_compatible : reference * projector = 0)
    (mask_nonnegative : 0 ≤ maskCap) (other_nonnegative : 0 ≤ otherCap)
    (masked : ComponentBound mask currentMetric fieldMetric (1 - projector) (maskCap ^ 2))
    (repair : ComponentBound other currentMetric fieldMetric (1 - projector) (otherCap ^ 2)) :
    UniformBound (stored - reference) currentMetric fieldMetric ((maskCap + otherCap) ^ 2) := by
  have gradientZero : (stored - reference) * projector = 0 := by
    rw [Matrix.sub_mul, stored_compatible, reference_compatible, sub_self]
  have leakage : ComponentBound (stored - reference) currentMetric fieldMetric projector (0 ^ 2) := by
    intro i e
    simp [gradientZero, mixed]
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
    projected_residual_bound stored reference mask other currentMetric fieldMetric projector
      maskCap otherCap 0 current_nonnegative field_nonnegative idempotent selfAdjoint complete
      mask_nonnegative other_nonnegative le_rfl masked repair leakage

end Max.ProjectedResidual

/-- info: 'Max.ProjectedResidual.projected_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidual.projected_residual_bound

/-- info: 'Max.ProjectedResidual.exact_gradient_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidual.exact_gradient_residual_bound

/-- info: 'Max.ProjectedResidual.projected_raw_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidual.projected_raw_bound_iff

/-- info: 'Max.ProjectedResidual.stored_projected_raw_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidual.stored_projected_raw_bound

/-- info: 'Max.ProjectedResidual.projected_storage_error_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidual.projected_storage_error_decomposition
