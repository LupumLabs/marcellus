import Max.Remeshing.RemeshingNeutralPhase

/-! # Retained observations along typed remeshing paths

An injective update on the observed coordinates controls complete path kernels.
If a physical contraction preserves observation rows, its Riesz lifts satisfy
a dual Gram inequality. A return path saturates that inequality.
-/

namespace Max.RemeshingRecurrentObservations

set_option autoImplicit false

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (futureKernels)
open RemeshingPhaseCertificate (propagate)

variable {V : Type*} {Edge : V → V → Type*} {X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
variable {v w : V}

section PathObservations

variable {Y : V → Type*} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℝ (Y v)]
variable {F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w}
variable {T : ∀ v w, Edge v w → Y v →ₗ[ℝ] Y w}
variable {observe : ∀ v, X v →ₗ[ℝ] Y v}

/-- The observed state follows the chronological product of the observation updates. -/
theorem observe_propagate
    (intertwines : ∀ v w (e : Edge v w) x, observe w (F v w e x) = T v w e (observe v x))
    (p : Path Edge v w) (x : X v) :
    observe w (propagate F p x) = propagate T p (observe v x) := by
  induction p with
  | nil => rfl
  | snoc p e ih => rw [RemeshingPhaseCertificate.propagate_snoc, intertwines, ih,
      RemeshingPhaseCertificate.propagate_snoc]

/-- A linear intertwiner sends the span of future-product kernels into the corresponding span. -/
theorem futureKernel_span_le_comap
    (intertwines : ∀ v w (e : Edge v w) x, observe w (F v w e x) = T v w e (observe v x))
    (v : V) : Submodule.span ℝ (futureKernels F v) ≤
      (Submodule.span ℝ (futureKernels T v)).comap (observe v) := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, p, erased⟩
  apply Submodule.subset_span
  exact ⟨w, p, by rw [← observe_propagate intertwines, erased, map_zero]⟩

private theorem propagate_injective
    (injective : ∀ v w (e : Edge v w), Function.Injective (T v w e))
    (p : Path Edge v w) : Function.Injective (propagate T p) := by
  induction p with
  | nil => exact fun _ _ h => h
  | snoc p e ih => exact fun _ _ h => ih (injective _ _ e h)

/-- Every vector erased by a legal future product is invisible at the starting vertex.
Linearity keeps its span invisible as well. -/
theorem futureKernel_span_le_observation_kernel
    (intertwines : ∀ v w (e : Edge v w) x, observe w (F v w e x) = T v w e (observe v x))
    (injective : ∀ v w (e : Edge v w), Function.Injective (T v w e)) (v : V) :
    Submodule.span ℝ (futureKernels F v) ≤ LinearMap.ker (observe v) := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, p, erased⟩
  apply LinearMap.mem_ker.mpr
  apply propagate_injective injective p
  rw [← observe_propagate intertwines, erased, map_zero, map_zero]

/-- A visible vector is separated from the span of all legal future-product kernels. -/
theorem not_mem_future_kernel_span_of_observation
    (intertwines : ∀ v w (e : Edge v w) x, observe w (F v w e x) = T v w e (observe v x))
    (injective : ∀ v w (e : Edge v w), Function.Injective (T v w e))
    (x : X v) (visible : observe v x ≠ 0) : x ∉ Submodule.span ℝ (futureKernels F v) :=
  fun h => visible (LinearMap.mem_ker.mp (futureKernel_span_le_observation_kernel intertwines injective v h))

end PathObservations

section Riesz

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- The dual Gram pairing of row combinations represented by the supplied Riesz lift. -/
def dualGram {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (H : BilinForm ℝ Z) (L : A →ₗ[ℝ] Z) : BilinForm ℝ A := H.compl₁₂ L L

/-- Exact equations for a common family of retained observations and its physical Riesz lifts.
`P` pairs row combinations with common observation coordinates. -/
structure RetainedRows (H : ∀ v, BilinForm ℝ (X v))
    (J : ∀ v w, Edge v w → X v →ₗ[ℝ] X w) (P : BilinForm ℝ A)
    (O : ∀ v, X v →ₗ[ℝ] A) (L : ∀ v, A →ₗ[ℝ] X v) : Prop where
  metric : ∀ v, IsMetric (H v)
  riesz : ∀ v, IsAdjointPair P (H v) (L v) (O v)
  preserves : ∀ v w (e : Edge v w) x, O w (J v w e x) = O v x
  contractive : ∀ v w (e : Edge v w) x, H w (J v w e x) (J v w e x) ≤ H v x x

namespace RetainedRows

variable {H : ∀ v, BilinForm ℝ (X v)} {J : ∀ v w, Edge v w → X v →ₗ[ℝ] X w}
variable {P : BilinForm ℝ A} {O : ∀ v, X v →ₗ[ℝ] A} {L : ∀ v, A →ₗ[ℝ] X v}
variable (rows : RetainedRows H J P O L)
include rows

private theorem mixed_pairing (e : Edge v w) (a : A) (x : X v) :
    H w (L w a) (J v w e x) = H v (L v a) x := by
  rw [rows.riesz w, rows.preserves v w e, rows.riesz v]

/-- The dual Gram gain bounds the physical error in transporting a lift. -/
theorem lift_defect_le_gram_gap (e : Edge v w) (a : A) :
    H w (J v w e (L v a) - L w a) (J v w e (L v a) - L w a) ≤
      dualGram (H w) (L w) a a - dualGram (H v) (L v) a a := by
  have contractive := rows.contractive v w e (L v a)
  simp only [dualGram, LinearMap.compl₁₂_apply, BilinForm.sub_left, BilinForm.sub_right,
    (rows.metric w).symm.eq (J v w e (L v a)) (L w a), rows.mixed_pairing e]
  linarith

private theorem gram_mono_edge (e : Edge v w) (a : A) :
    dualGram (H v) (L v) a a ≤ dualGram (H w) (L w) a a := by
  apply sub_nonneg.mp
  refine le_trans ?_ (rows.lift_defect_le_gram_gap e a)
  by_cases h : J v w e (L v a) - L w a = 0
  · simp [h]
  · exact ((rows.metric w).pos _ h).le

/-- Each possible linear combination of the retained rows has nondecreasing dual Gram
diagonal along a legal path. -/
theorem gram_mono_path (p : Path Edge v w) (a : A) :
    dualGram (H v) (L v) a a ≤ dualGram (H w) (L w) a a := by
  induction p with
  | nil => exact le_rfl
  | snoc p e ih => exact ih.trans (rows.gram_mono_edge e a)

/-- The existence of a return path forces exact transport of every Riesz lift. -/
theorem returning_lift_transport (e : Edge v w) (back : Path Edge w v) (a : A) :
    J v w e (L v a) = L w a := by
  by_contra h
  have pos := (rows.metric w).pos _ (sub_ne_zero.mpr h)
  have gap := rows.lift_defect_le_gram_gap e a
  have back_le := rows.gram_mono_path back a
  linarith

/-- Saturation gives equality of the full dual Gram forms on a returning edge. -/
theorem returning_dualGram_eq (e : Edge v w) (back : Path Edge w v) :
    dualGram (H w) (L w) = dualGram (H v) (L v) := by
  ext a b
  simp only [dualGram, LinearMap.compl₁₂_apply]
  rw [← rows.returning_lift_transport e back b, rows.mixed_pairing e]

end RetainedRows

end Riesz

end Max.RemeshingRecurrentObservations

/-- info: 'Max.RemeshingRecurrentObservations.futureKernel_span_le_observation_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.futureKernel_span_le_observation_kernel

/-- info: 'Max.RemeshingRecurrentObservations.RetainedRows.returning_lift_transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.RetainedRows.returning_lift_transport

/-- info: 'Max.RemeshingRecurrentObservations.RetainedRows.returning_dualGram_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.RetainedRows.returning_dualGram_eq
