import Max.Contact.BandResidualTarget
import Max.Contact.LocalResidualTarget

/-! Polynomial factors supported on a fixed set of original residual coordinates throughout a band. -/

namespace Max.SupportedBandTarget

set_option autoImplicit false

open BandResidualTarget Matrix Polynomial
open scoped Matrix

noncomputable section

/-- Every polynomial column is indexed by a retained original residual coordinate. -/
structure Factor (r z : Type*) where
  retained : Finset r
  entries : Matrix z {j : r // j ∈ retained} ℚ[X]

variable {n r z : Type*} [DecidableEq r]

/-- Zero-extend the polynomial columns to the full original residual space. -/
def Factor.matrix (f : Factor r z) : Matrix z r ℚ[X] :=
  fun i j => if h : j ∈ f.retained then f.entries i ⟨j, h⟩ else 0

/-- Retain the same physical coordinates at every frequency. -/
def Factor.retainAt (f : Factor r z) (K : Type*) [Field K] : (r → K) →ₗ[K] r → K where
  toFun v j := if j ∈ f.retained then v j else 0
  map_add' v w := by
    funext j
    by_cases h : j ∈ f.retained <;> simp [h]
  map_smul' a v := by
    funext j
    by_cases h : j ∈ f.retained <;> simp [h]

@[simp] theorem Factor.retainAt_apply (f : Factor r z) {K : Type*} [Field K] (v : r → K) (j : r) :
    f.retainAt K v j = if j ∈ f.retained then v j else 0 := rfl

variable {K : Type*} [Field K] [CharZero K] [Fintype r]

/-- Evaluate the zero-extended polynomial factor on the original residual. -/
def Factor.factorAt (f : Factor r z) (t : K) : (r → K) →ₗ[K] z → K :=
  (f.matrix.map (evalAt t)).mulVecLin

theorem Factor.support (f : Factor r z) (t : K) :
    (f.factorAt t).comp (f.retainAt K) = f.factorAt t := by
  apply LinearMap.ext
  intro v
  funext i
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ f.retained <;> simp [Matrix.map_apply, matrix, h]

/-- Only the target is replaced by the coefficient remainder; the physical equation,
metrics and closed band are inherited from the original model. -/
def Factor.tailModel (f : Factor r z) (m : Model n r z) : Model n r z :=
  { m with target := m.target - f.matrix * m.residual }

variable [Fintype n] {m : Model n r z} {f : Factor r z} {g : ℚ}

theorem Factor.tailModel_targetAt (f : Factor r z) (m : Model n r z) (t : K) :
    (f.tailModel m).targetAt t =
      LocalResidualTarget.remainder (m.residualAt t) (m.targetAt t) (f.factorAt t) := by
  apply LinearMap.ext
  intro x
  simp only [tailModel, Model.targetAt, Model.residualAt, factorAt, LocalResidualTarget.remainder_apply,
    Matrix.mulVecLin_apply, Matrix.map_sub _ (map_sub _), Matrix.map_mul, sub_mulVec, mulVec_mulVec]

variable [Fintype z]

/-- The interval-square identity is checked for the coefficient remainder. -/
abbrev TailCertificate (m : Model n r z) (f : Factor r z) (g : ℚ) :=
  GainCertificate (f.tailModel m) g

/-- A whole-band squared tail gain measured with both original metrics. -/
abbrev HasTail (m : Model n r z) (f : Factor r z) (K : Type*) [Field K] [CharZero K]
    [LinearOrder K] (g : ℚ) :=
  (f.tailModel m).HasGain K g

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem TailCertificate.sound (cert : TailCertificate m f g) (metrics : m.HasMetrics K) :
    HasTail m f K g :=
  GainCertificate.sound cert ⟨metrics.residual, metrics.target⟩

/-- On the closed band the evaluated coefficient certificate gives a supported pointwise tail. -/
theorem HasTail.at (tail : HasTail m f K g) {t : K} (ht : t ∈ m.band K) :
    LocalResidualTarget.HasTail (metricForm K m.residualMetric) (metricForm K m.targetMetric)
      (m.residualAt t) (m.targetAt t) (f.retainAt K) (f.factorAt t) (g : K) := by
  refine ⟨tail.metrics.residual, tail.metrics.target, f.support t,
    Rat.cast_nonneg.mpr tail.quadraticBound.gainNonneg, fun x => ?_⟩
  rw [← f.tailModel_targetAt m t]
  exact tail.quadraticBound.bound t ht x

/-- The same submitted load must be solvable in the original equation throughout the band. -/
structure HasCorrection (m : Model n r z) (f : Factor r z) (K : Type*) [Field K] [CharZero K]
    [LinearOrder K] (g : ℚ) (b : r → ℚ[X]) : Prop where
  tail : HasTail m f K g
  compatible : m.Compatible K b

variable {b : r → ℚ[X]}

/-- Check the original load at every listed event, including endpoint roots. -/
theorem HasCorrection.of_events {count : ℕ}
    (cert : TailCertificate m f g) (metrics : m.HasMetrics K) (lift : GenericLift m b)
    (events : Fin count → K)
    (coverage : ∀ t ∈ m.band K, evalAt t lift.denominator = 0 → t ∈ Set.range events)
    (solves : ∀ i, evalAt (events i) ∘ b ∈ LinearMap.range (m.residualAt (events i))) :
    HasCorrection m f K g b :=
  ⟨TailCertificate.sound cert metrics, lift.compatible_of_events events coverage solves⟩

/-- A checked covering power and polynomial solve discharge the original load's events together. -/
theorem HasCorrection.of_compressed_events
    (cert : TailCertificate m f g) (metrics : m.HasMetrics K) (lift : GenericLift m b)
    {h cofactor : ℚ[X]} {k : ℕ} (positive : 0 < k)
    (coverage : h ^ k = lift.denominator * cofactor) {e : n → ℚ[X]} {H : r → ℚ[X]}
    (solves : m.residual *ᵥ e - b = h • H) : HasCorrection m f K g b :=
  ⟨TailCertificate.sound cert metrics, lift.compatible_of_compressed_events positive coverage solves⟩

/-- Compatible original fields have exactly one target at each point of the closed band. -/
theorem HasCorrection.unique_target (correction : HasCorrection m f K g b)
    {t : K} (ht : t ∈ m.band K) :
    ∃! value, ∃ y, m.residualAt t y = evalAt t ∘ b ∧ m.targetAt t y = value :=
  ((HasTail.at correction.tail ht).unique_target_iff_compatible (evalAt t ∘ b)).mpr
    (correction.compatible t ht)

/-- Correct the estimate with the retained factor and charge the full original residual error. -/
theorem HasCorrection.corrected_error_le (correction : HasCorrection m f K g b)
    {t : K} (ht : t ∈ m.band K) {y : n → K} (solution : m.residualAt t y = evalAt t ∘ b)
    (estimate : n → K) (direct : z → K) :
    let corrected := LocalResidualTarget.corrected (m.residualAt t) (m.targetAt t) (f.factorAt t)
      (evalAt t ∘ b) estimate direct
    let error := corrected - (direct + m.targetAt t y)
    let residual := m.residualAt t estimate - evalAt t ∘ b
    metricForm K m.targetMetric error error ≤ (g : K) * metricForm K m.residualMetric residual residual :=
  (HasTail.at correction.tail ht).corrected_error_le solution estimate direct

/-- At singular points as well as regular ones, the corrected estimate is bounded
against the unique exact target without requiring a particular field as input. -/
theorem HasCorrection.unique_target_with_error (correction : HasCorrection m f K g b)
    {t : K} (ht : t ∈ m.band K) :
    ∃! value, (∃ y, m.residualAt t y = evalAt t ∘ b ∧ m.targetAt t y = value) ∧
      ∀ (estimate : n → K) (direct : z → K),
        let corrected := LocalResidualTarget.corrected (m.residualAt t) (m.targetAt t) (f.factorAt t)
          (evalAt t ∘ b) estimate direct
        let error := corrected - (direct + value)
        let residual := m.residualAt t estimate - evalAt t ∘ b
        metricForm K m.targetMetric error error ≤
          (g : K) * metricForm K m.residualMetric residual residual := by
  obtain ⟨value, ⟨y, solution, rfl⟩, unique⟩ := correction.unique_target ht
  exact ⟨_, ⟨⟨y, solution, rfl⟩, correction.corrected_error_le ht solution⟩, fun _ h => unique _ h.1⟩

end

end Max.SupportedBandTarget

/-- info: 'Max.SupportedBandTarget.Factor.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Factor.support

/-- info: 'Max.SupportedBandTarget.Factor.tailModel_targetAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Factor.tailModel_targetAt

/-- info: 'Max.SupportedBandTarget.TailCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.TailCertificate.sound

/-- info: 'Max.SupportedBandTarget.HasTail.at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasTail.at

/-- info: 'Max.SupportedBandTarget.HasCorrection.of_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasCorrection.of_events

/-- info: 'Max.SupportedBandTarget.HasCorrection.of_compressed_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasCorrection.of_compressed_events

/-- info: 'Max.SupportedBandTarget.HasCorrection.unique_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasCorrection.unique_target

/-- info: 'Max.SupportedBandTarget.HasCorrection.corrected_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasCorrection.corrected_error_le

/-- info: 'Max.SupportedBandTarget.HasCorrection.unique_target_with_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.HasCorrection.unique_target_with_error
