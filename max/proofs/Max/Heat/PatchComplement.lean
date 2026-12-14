import Max.Frontiers.MaskedPairing
import Max.Whitney.ProjectedResidual

/-! Restricted physical energy checks for a finite patch. The restriction
includes all admitted traces on its artificial interface. -/

namespace Max.PatchComplement

open Matrix MeasureTheory Max.MixedPairing Max.MaskedPairing

set_option autoImplicit false

variable {U T X : Type*} [Fintype U] [Fintype T] [Fintype X]

/-- A cut-energy bound on every vector admitted by the supported rows. -/
def KernelEnergyBound (graph cut : Matrix U U ℝ) (rows : Matrix T U ℝ)
    (fraction : ℝ) : Prop :=
  ∀ q, rows *ᵥ q = 0 → energy cut q ≤ fraction * energy graph q

/-- The multiplier terms vanish on the supported test kernel.
The checked quadratic form may be singular. -/
theorem energy_le_on_kernel_of_multiplier
    (graph cut : Matrix U U ℝ) (rows multiplier : Matrix T U ℝ) (fraction : ℝ)
    (checked : QuadraticNonnegative
      (fraction • graph - cut + rowsᵀ * multiplier + multiplierᵀ * rows))
    {q : U → ℝ} (kernel : rows *ᵥ q = 0) :
    energy cut q ≤ fraction * energy graph q := by
  have left : q ⬝ᵥ ((rowsᵀ * multiplier) *ᵥ q) = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, kernel, zero_dotProduct]
  have right : q ⬝ᵥ ((multiplierᵀ * rows) *ᵥ q) = 0 := by
    rw [← mulVec_mulVec, kernel, mulVec_zero, dotProduct_zero]
  have bound := checked q
  change 0 ≤ q ⬝ᵥ
    ((fraction • graph - cut + rowsᵀ * multiplier + multiplierᵀ * rows) *ᵥ q) at bound
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, left, right, add_zero, sub_nonneg] at bound
  exact bound

/-- An exact weighted factor verifies a lower enclosure of the multiplier
form. Zero weights and exact null directions are allowed. -/
theorem energy_le_on_kernel_of_factor {R : Type*} [Fintype R] [DecidableEq R]
    (graph cut : Matrix U U ℝ) (rows multiplier : Matrix T U ℝ) (fraction : ℝ)
    (lower : Matrix U U ℝ) (factor : Matrix R U ℝ) (weights : R → ℝ)
    (weights_nonnegative : ∀ r, 0 ≤ weights r)
    (factorization : lower = factorᵀ * diagonal weights * factor)
    (enclosure : EnergyLe lower
      (fraction • graph - cut + rowsᵀ * multiplier + multiplierᵀ * rows))
    {q : U → ℝ} (kernel : rows *ᵥ q = 0) :
    energy cut q ≤ fraction * energy graph q :=
  energy_le_on_kernel_of_multiplier graph cut rows multiplier fraction
    (fun v => (weightedGram_nonnegative lower factor weights weights_nonnegative
      factorization v).trans (enclosure v)) kernel

omit [Fintype T] in
/-- The local rows pull back to physical global rows of the supported tests.
Their annihilation places every restricted complement in the tested kernel. -/
theorem complement_energy_le_of_kernel
    (restriction : Matrix U X ℝ) (complement globalGraph : Matrix X X ℝ)
    (patchGraph cut : Matrix U U ℝ) (rows : Matrix T U ℝ)
    (supportedRows : Matrix T X ℝ) {fraction : ℝ} (nonnegative : 0 ≤ fraction)
    (rowBinding : rows * restriction = supportedRows)
    (orthogonality : supportedRows * complement = 0)
    (graphControl : EnergyLe (restrictionᵀ * patchGraph * restriction) globalGraph)
    (checked : KernelEnergyBound patchGraph cut rows fraction)
    (e : X → ℝ) :
    energy cut (restriction *ᵥ (complement *ᵥ e)) ≤
      fraction * energy globalGraph (complement *ᵥ e) := by
  have kernel : rows *ᵥ (restriction *ᵥ (complement *ᵥ e)) = 0 := by
    rw [mulVec_mulVec, rowBinding, mulVec_mulVec, orthogonality, zero_mulVec]
  have graphBound := graphControl (complement *ᵥ e)
  rw [energy_pullback] at graphBound
  exact (checked _ kernel).trans (mul_le_mul_of_nonneg_left graphBound nonnegative)

/-- A checked multiplier gives a bound on the restricted complement. -/
theorem complement_energy_le_of_patch
    (restriction : Matrix U X ℝ) (complement globalGraph : Matrix X X ℝ)
    (patchGraph cut : Matrix U U ℝ) (rows multiplier : Matrix T U ℝ)
    (supportedRows : Matrix T X ℝ) {fraction : ℝ} (nonnegative : 0 ≤ fraction)
    (rowBinding : rows * restriction = supportedRows)
    (orthogonality : supportedRows * complement = 0)
    (graphControl : EnergyLe (restrictionᵀ * patchGraph * restriction) globalGraph)
    (checked : QuadraticNonnegative
      (fraction • patchGraph - cut + rowsᵀ * multiplier + multiplierᵀ * rows))
    (e : X → ℝ) :
    energy cut (restriction *ᵥ (complement *ᵥ e)) ≤
      fraction * energy globalGraph (complement *ᵥ e) :=
  complement_energy_le_of_kernel restriction complement globalGraph patchGraph cut rows
    supportedRows nonnegative rowBinding orthogonality graphControl
    (fun _ kernel => energy_le_on_kernel_of_multiplier patchGraph cut rows multiplier fraction
      checked kernel) e

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]

private theorem volumeEnergy_congr {μ : Measure Ω} {v w : Ω → V}
    (agreement : v =ᵐ[μ] w) : volumeEnergy μ v = volumeEnergy μ w :=
  integral_congr_ae (agreement.fun_comp (fun x => ‖x‖ ^ 2))

/-- Physical field and curl restriction give the graph comparison, including
when the checker uses a lower patch Gram. -/
theorem graph_energy_le_of_restriction
    {μ : Measure Ω} {patch : Set Ω} {ell : ℝ}
    (field curl : (X → ℝ) → Ω → V) (patchField patchCurl : (U → ℝ) → Ω → V)
    (restriction : Matrix U X ℝ) (patchGraph : Matrix U U ℝ) (globalGraph : Matrix X X ℝ)
    (fieldAgreement : ∀ v, patchField (restriction *ᵥ v) =ᵐ[μ.restrict patch] field v)
    (curlAgreement : ∀ v, patchCurl (restriction *ᵥ v) =ᵐ[μ.restrict patch] curl v)
    (fieldLp : ∀ v, MemLp (field v) 2 μ) (curlLp : ∀ v, MemLp (curl v) 2 μ)
    (patchPhysical : ∀ q, energy patchGraph q ≤ graphEnergy (μ.restrict patch) ell
      (patchField q) (patchCurl q))
    (globalPhysical : ∀ v, energy globalGraph v = graphEnergy μ ell (field v) (curl v)) :
    EnergyLe (restrictionᵀ * patchGraph * restriction) globalGraph := by
  intro v
  rw [energy_pullback, globalPhysical]
  refine (patchPhysical (restriction *ᵥ v)).trans ?_
  unfold graphEnergy
  rw [volumeEnergy_congr (fieldAgreement v), volumeEnergy_congr (curlAgreement v)]
  exact add_le_add (volumeEnergy_mono_measure Measure.restrict_le_self (fieldLp v))
    (mul_le_mul_of_nonneg_left
      (volumeEnergy_mono_measure Measure.restrict_le_self (curlLp v)) (sq_nonneg ell))

omit [Fintype T] in
/-- Bind the cut Gram to the actual volume restriction of the projected field.
The upper cut form and graph comparison are checked in the same patch
coordinates. The conclusion supplies the field restriction for the masked pairing. -/
theorem restrictedEnergy_le_of_kernel
    {μ : Measure Ω} {cover patch : Set Ω} {fraction : ℝ}
    (field : (X → ℝ) → Ω → V) (patchField : (U → ℝ) → Ω → V)
    (restriction : Matrix U X ℝ) (complement globalGraph : Matrix X X ℝ)
    (patchGraph cut : Matrix U U ℝ) (rows : Matrix T U ℝ)
    (supportedRows : Matrix T X ℝ) (nonnegative : 0 ≤ fraction)
    (subset : cover ⊆ patch)
    (fieldAgreement : ∀ v, patchField (restriction *ᵥ v) =ᵐ[μ.restrict patch] field v)
    (cutUpper : ∀ q, volumeEnergy (μ.restrict cover) (patchField q) ≤ energy cut q)
    (rowBinding : rows * restriction = supportedRows)
    (orthogonality : supportedRows * complement = 0)
    (graphControl : EnergyLe (restrictionᵀ * patchGraph * restriction) globalGraph)
    (checked : KernelEnergyBound patchGraph cut rows fraction)
    (e : X → ℝ) :
    volumeEnergy (μ.restrict cover) (field (complement *ᵥ e)) ≤
      fraction * energy globalGraph (complement *ᵥ e) := by
  have agrees := (fieldAgreement (complement *ᵥ e)).filter_mono
    (ae_mono (Measure.restrict_mono_set μ subset))
  rw [← volumeEnergy_congr agrees]
  exact (cutUpper _).trans (complement_energy_le_of_kernel restriction complement globalGraph
    patchGraph cut rows supportedRows nonnegative rowBinding orthogonality graphControl checked e)

/-- A multiplier slack supplies the physical restricted-energy comparison. -/
theorem restrictedEnergy_le_of_patch
    {μ : Measure Ω} {cover patch : Set Ω} {fraction : ℝ}
    (field : (X → ℝ) → Ω → V) (patchField : (U → ℝ) → Ω → V)
    (restriction : Matrix U X ℝ) (complement globalGraph : Matrix X X ℝ)
    (patchGraph cut : Matrix U U ℝ) (rows multiplier : Matrix T U ℝ)
    (supportedRows : Matrix T X ℝ) (nonnegative : 0 ≤ fraction)
    (subset : cover ⊆ patch)
    (fieldAgreement : ∀ v, patchField (restriction *ᵥ v) =ᵐ[μ.restrict patch] field v)
    (cutUpper : ∀ q, volumeEnergy (μ.restrict cover) (patchField q) ≤ energy cut q)
    (rowBinding : rows * restriction = supportedRows)
    (orthogonality : supportedRows * complement = 0)
    (graphControl : EnergyLe (restrictionᵀ * patchGraph * restriction) globalGraph)
    (checked : QuadraticNonnegative
      (fraction • patchGraph - cut + rowsᵀ * multiplier + multiplierᵀ * rows))
    (e : X → ℝ) :
    volumeEnergy (μ.restrict cover) (field (complement *ᵥ e)) ≤
      fraction * energy globalGraph (complement *ᵥ e) :=
  restrictedEnergy_le_of_kernel field patchField restriction complement globalGraph patchGraph cut
    rows supportedRows nonnegative subset fieldAgreement cutUpper rowBinding orthogonality
    graphControl (fun _ kernel =>
      energy_le_on_kernel_of_multiplier patchGraph cut rows multiplier fraction checked kernel) e

omit [Fintype U] [Fintype T] in
/-- Use the initial graph energy when the checked projector is graph orthogonal. -/
theorem complement_energy_le_input [DecidableEq X]
    (graph projector : Matrix X X ℝ) (nonnegative : QuadraticNonnegative graph)
    (idempotent : projector * projector = projector)
    (selfAdjoint : projectorᵀ * graph = graph * projector) (e : X → ℝ) :
    energy graph ((1 - projector) *ᵥ e) ≤ energy graph e := by
  rw [Max.ProjectedResidual.physical_energy_split graph projector idempotent selfAdjoint e]
  exact le_add_of_nonneg_left (nonnegative (projector *ᵥ e))

end Max.PatchComplement

/-- info: 'Max.PatchComplement.energy_le_on_kernel_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplement.energy_le_on_kernel_of_factor

/-- info: 'Max.PatchComplement.graph_energy_le_of_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplement.graph_energy_le_of_restriction

/-- info: 'Max.PatchComplement.restrictedEnergy_le_of_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplement.restrictedEnergy_le_of_patch

/-- info: 'Max.PatchComplement.restrictedEnergy_le_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplement.restrictedEnergy_le_of_kernel

/-- info: 'Max.PatchComplement.complement_energy_le_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchComplement.complement_energy_le_input
