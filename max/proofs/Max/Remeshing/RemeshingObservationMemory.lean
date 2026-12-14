import Max.Arithmetic.ExclusionCompleteness
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact memory for a declared remeshing future

All encoders act on one reference field space. The reachable encoder range is the state
space, and the charge is computed in the original bilinear form. The finite-dimensional
rank counts independent additional field values.
-/

namespace Max.RemeshingObservationMemory

set_option autoImplicit false

open LinearMap (BilinForm)
open WorkCurlCondensation (StationarySection)

variable {K V S T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

/-- Kernel inclusion gives the unique transition on reachable encoded states. -/
theorem existsUnique_range_factor_iff (source : V →ₗ[K] S) (target : V →ₗ[K] T) :
    (∃! F : source.range →ₗ[K] target.range, F.comp source.rangeRestrict = target.rangeRestrict) ↔
      source.ker ≤ target.ker := by
  constructor
  · rintro ⟨F, factor, _⟩
    rw [← LinearMap.ker_rangeRestrict source, ← LinearMap.ker_rangeRestrict target, ← factor]
    exact source.rangeRestrict.ker_le_ker_comp F
  · intro inclusion
    have rangeInclusion : source.ker ≤ target.rangeRestrict.ker := by
      simpa only [LinearMap.ker_rangeRestrict] using inclusion
    obtain ⟨F, agrees⟩ := ExclusionCompleteness.exists_factor_of_ker_le
      source target.rangeRestrict rangeInclusion
    refine ⟨F.comp source.range.subtype, agrees, ?_⟩
    intro G hG
    apply LinearMap.ext
    intro s
    obtain ⟨x, rfl⟩ := source.surjective_rangeRestrict s
    exact (LinearMap.congr_fun hG x).trans (LinearMap.congr_fun agrees x).symm

/-- A hidden source direction with a nonzero target value refutes even a nonlinear update. -/
theorem no_update_of_hidden {source : V →ₗ[K] S} {target : V →ₗ[K] T} {x : V}
    (hidden : source x = 0) (visible : target x ≠ 0) :
    ¬ ∃ update : S → T, ∀ y, update (source y) = target y := by
  rintro ⟨update, h⟩
  have same := h x
  rw [hidden] at same
  exact visible (same.symm.trans (by simpa only [map_zero] using h 0))

section DeclaredTargets

variable {I : Type*} {Y : I → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

/-- Stacking complete encoders admits every declared target with a single inclusion. -/
theorem stack_kernel_iff (source : V →ₗ[K] S) (targets : ∀ i, V →ₗ[K] Y i) :
    source.ker ≤ (LinearMap.pi targets).ker ↔ ∀ i, source.ker ≤ (targets i).ker := by
  rw [LinearMap.ker_pi, le_iInf_iff]

end DeclaredTargets

/-- The values of future rows on fields hidden by the current encoder. -/
def kernelMemory (source : V →ₗ[K] S) (future : V →ₗ[K] T) : source.ker →ₗ[K] T :=
  future.comp source.ker.subtype

/-- Number of independently missing field values, including dependencies across targets. -/
noncomputable def futureExposure [FiniteDimensional K V]
    (source : V →ₗ[K] S) (future : V →ₗ[K] T) : ℕ :=
  Module.finrank K (kernelMemory source future).range

section Finite

variable [FiniteDimensional K V]

/-- The missing rank is the increment from appending the future rows to the current rows. -/
theorem future_exposure_add_current_rank (source : V →ₗ[K] S) (future : V →ₗ[K] T) :
    futureExposure source future + Module.finrank K source.range =
      Module.finrank K (source.prod future).range := by
  have kernelEq : (kernelMemory source future).ker =
      (source.ker ⊓ future.ker).comap source.ker.subtype := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  let equiv := (LinearEquiv.ofEq _ _ kernelEq).trans
    (Submodule.comapSubtypeEquivOfLe (show source.ker ⊓ future.ker ≤ source.ker from inf_le_left))
  have hiddenNullity := equiv.finrank_eq
  have hiddenRank := (kernelMemory source future).finrank_range_add_finrank_ker
  have sourceRank := source.finrank_range_add_finrank_ker
  have totalRank := (source.prod future).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at totalRank
  unfold futureExposure
  omega

/-- Any linear memory sufficient for the future must have at least the missing rank. -/
theorem future_exposure_le_memory_rank {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (source : V →ₗ[K] S) (future : V →ₗ[K] T) (memory : V →ₗ[K] A)
    (sufficient : (source.prod memory).ker ≤ future.ker) :
    futureExposure source future ≤ Module.finrank K A := by
  have inclusion : (kernelMemory source memory).ker ≤ (kernelMemory source future).ker := by
    intro x hx
    apply sufficient
    rw [LinearMap.ker_prod]
    exact ⟨x.property, hx⟩
  have nullity := Submodule.finrank_mono inclusion
  have futureRank := (kernelMemory source future).finrank_range_add_finrank_ker
  have memoryRank := (kernelMemory source memory).finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (kernelMemory source memory).range
  unfold futureExposure
  omega

/-- Exactly the missing rank suffices. The new coordinates are linear combinations of future rows. -/
theorem exists_rank_minimal_memory (source : V →ₗ[K] S) (future : V →ₗ[K] T) :
    ∃ select : T →ₗ[K] (Fin (futureExposure source future) → K),
      (source.prod (select.comp future)).ker ≤ future.ker := by
  let coordinates := (Module.finBasis K (kernelMemory source future).range).equivFun
  obtain ⟨select, agrees⟩ := coordinates.toLinearMap.exists_extend
  refine ⟨select, fun x hx => ?_⟩
  rw [LinearMap.ker_prod] at hx
  let hidden : source.ker := ⟨x, hx.1⟩
  let value := (kernelMemory source future).rangeRestrict hidden
  have zero : coordinates value = 0 :=
    (LinearMap.congr_fun agrees value).symm.trans (LinearMap.mem_ker.mp hx.2)
  have zeroValue : value = 0 := coordinates.injective (zero.trans (map_zero coordinates).symm)
  exact LinearMap.mem_ker.mpr (congrArg Subtype.val zeroValue)

end Finite

section Charge

variable {B : BilinForm K V} {source : V →ₗ[K] S} {target : V →ₗ[K] T}
variable {F : source.range →ₗ[K] target.range}

/-- The charge is the least original energy among all fields giving the valid state. -/
theorem charge_isLeast [LinearOrder K] [IsStrictOrderedRing K]
    (old : StationarySection B source.rangeRestrict) (psd : B.IsPosSemidef) (s : source.range) :
    IsLeast {e : K | ∃ x, source.rangeRestrict x = s ∧ B x x = e} (old.reducedForm s s) := by
  refine ⟨⟨old.lift s, old.project s, rfl⟩, ?_⟩
  rintro e ⟨x, agrees, rfl⟩
  simpa only [agrees] using old.minimal psd x

/-- In a positive original metric, every nonzero valid state has strictly positive charge. -/
theorem charge_positive [LT K] (old : StationarySection B source.rangeRestrict)
    (positive : ∀ x, x ≠ 0 → 0 < B x x) {s : source.range} (nonzero : s ≠ 0) :
    0 < old.reducedForm s s := by
  apply positive
  intro zero
  exact nonzero (by simpa only [zero, map_zero] using (old.project s).symm)

/-- The exact transition loss is the original energy of the discarded lift difference. -/
theorem transition_charge_split (old : StationarySection B source.rangeRestrict)
    (new : StationarySection B target.rangeRestrict) (symm : B.IsSymm)
    (factor : F.comp source.rangeRestrict = target.rangeRestrict) (s : source.range) :
    old.reducedForm s s = new.reducedForm (F s) (F s) +
      B (old.lift s - new.lift (F s)) (old.lift s - new.lift (F s)) := by
  have state : target.rangeRestrict (old.lift s) = F s := by
    rw [← factor, LinearMap.comp_apply, old.project]
  simpa only [StationarySection.reducedForm_apply, state] using new.energy_split symm (old.lift s)

/-- The original quotient charge contracts on every valid source state. -/
theorem transition_charge_le [LinearOrder K] [IsStrictOrderedRing K]
    (old : StationarySection B source.rangeRestrict) (new : StationarySection B target.rangeRestrict)
    (psd : B.IsPosSemidef) (factor : F.comp source.rangeRestrict = target.rangeRestrict)
    (s : source.range) : new.reducedForm (F s) (F s) ≤ old.reducedForm s s := by
  rw [transition_charge_split old new psd.isSymm factor s]
  exact le_add_of_nonneg_right (psd.isNonneg.nonneg _)

end Charge

section ResidualizedMemory

variable {B : BilinForm K V} {source : V →ₗ[K] S}

private theorem rangeRestrict_apply_kernel (k : source.ker) : source.rangeRestrict (k : V) = 0 :=
  LinearMap.mem_ker.mp (by simpa only [LinearMap.ker_rangeRestrict] using k.property)

/-- Subtract the minimum representative of the current state before recording future rows. -/
def residualKernel (old : StationarySection B source.rangeRestrict) : V →ₗ[K] source.ker :=
  LinearMap.codRestrict source.ker (LinearMap.id - old.lift.comp source.rangeRestrict) fun x => by
    apply LinearMap.mem_ker.mpr
    have agrees := congrArg Subtype.val (old.project (source.rangeRestrict x))
    change source (old.lift (source.rangeRestrict x)) = source x at agrees
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, agrees, sub_self]

@[simp] theorem residualKernel_val (old : StationarySection B source.rangeRestrict) (x : V) :
    (residualKernel old x : V) = x - old.lift (source.rangeRestrict x) := rfl

private theorem residualKernel_lift_add (old : StationarySection B source.rangeRestrict)
    (s : source.range) (k : source.ker) : residualKernel old (old.lift s + (k : V)) = k := by
  apply Subtype.ext
  rw [residualKernel_val, map_add, old.project, rangeRestrict_apply_kernel k, add_zero]
  abel

/-- Valid residualized memory coordinates are exactly the reachable values on the current kernel. -/
def residualizedEncoder (old : StationarySection B source.rangeRestrict) (future : V →ₗ[K] T) :
    V →ₗ[K] (source.range × (kernelMemory source future).range) :=
  source.rangeRestrict.prod ((kernelMemory source future).rangeRestrict.comp (residualKernel old))

/-- Recover the raw future rows by adding back their values on the current minimum lift. -/
def residualizedRead (old : StationarySection B source.rangeRestrict) (future : V →ₗ[K] T) :
    (source.range × (kernelMemory source future).range) →ₗ[K] T :=
  (future.comp old.lift).coprod (kernelMemory source future).range.subtype

theorem residualizedRead_factors (old : StationarySection B source.rangeRestrict)
    (future : V →ₗ[K] T) : (residualizedRead old future).comp (residualizedEncoder old future) = future := by
  apply LinearMap.ext
  intro x
  change future (old.lift (source.rangeRestrict x)) + future (residualKernel old x : V) = future x
  rw [residualKernel_val, map_sub]
  abel

/-- The original metric restricted to the current invisible field directions. -/
def kernelForm (B : BilinForm K V) (source : V →ₗ[K] S) : BilinForm K source.ker :=
  B.compl₁₂ source.ker.subtype source.ker.subtype

/-- Independent current and residual coordinates have a joint stationary lift.
The section property certifies that every pair of such valid coordinates is reachable. -/
def residualizedSection (old : StationarySection B source.rangeRestrict) (future : V →ₗ[K] T)
    (memory : StationarySection (kernelForm B source) (kernelMemory source future).rangeRestrict) :
    StationarySection B (residualizedEncoder old future) where
  lift := old.lift.coprod (source.ker.subtype.comp memory.lift)
  project s := by
    apply Prod.ext
    · change source.rangeRestrict (old.lift s.1 + (memory.lift s.2 : V)) = s.1
      rw [map_add, old.project, rangeRestrict_apply_kernel (memory.lift s.2), add_zero]
    · change (kernelMemory source future).rangeRestrict
        (residualKernel old (old.lift s.1 + (memory.lift s.2 : V))) = s.2
      rw [residualKernel_lift_add, memory.project]
  stationary s k hidden := by
    have hiddenCurrent : source.rangeRestrict k = 0 := congrArg Prod.fst hidden
    have hiddenMemory : (kernelMemory source future).rangeRestrict (residualKernel old k) = 0 :=
      congrArg Prod.snd hidden
    have residual : (residualKernel old k : V) = k := by
      simp only [residualKernel_val, hiddenCurrent, map_zero, sub_zero]
    change B (old.lift s.1 + (memory.lift s.2 : V)) k = 0
    rw [BilinForm.add_left, old.stationary s.1 k hiddenCurrent, zero_add]
    simpa only [kernelForm, LinearMap.compl₁₂_apply, Submodule.subtype_apply, residual] using
      memory.stationary s.2 (residualKernel old k) hiddenMemory

/-- One joint charge splits into the old charge and the charge on retained kernel directions. -/
theorem residualized_charge_add (old : StationarySection B source.rangeRestrict) (future : V →ₗ[K] T)
    (memory : StationarySection (kernelForm B source) (kernelMemory source future).rangeRestrict)
    (symm : B.IsSymm) (s : source.range × (kernelMemory source future).range) :
    (residualizedSection old future memory).reducedForm s s =
      old.reducedForm s.1 s.1 + memory.reducedForm s.2 s.2 := by
  let x := old.lift s.1
  let k : source.ker := memory.lift s.2
  have forward : B x k = 0 := old.stationary s.1 k (rangeRestrict_apply_kernel k)
  have backward : B k x = 0 := (symm.eq _ _).trans forward
  change B (x + k) (x + k) = B x x + B k k
  simp only [BilinForm.add_left, BilinForm.add_right, forward, backward, add_zero, zero_add]

end ResidualizedMemory

namespace Controls

abbrev Field3 := ℚ × (ℚ × ℚ)

private def observation : Field3 →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)

private def coarse : Field3 →ₗ[ℚ] ℚ × ℚ := LinearMap.snd ℚ ℚ (ℚ × ℚ)

def currentEncoder : Field3 →ₗ[ℚ] ℚ × ℚ :=
  ((LinearMap.fst ℚ ℚ ℚ).comp coarse).prod observation

def changedEncoder : Field3 →ₗ[ℚ] ℚ × ℚ :=
  ((LinearMap.snd ℚ ℚ ℚ).comp coarse).prod observation

/-- Both encoders are onto and agree on the observation. The changed coarse coefficient is lost. -/
theorem same_observation_changed_target :
    Function.Surjective currentEncoder ∧ Function.Surjective changedEncoder ∧
      (∀ x, (currentEncoder x).2 = (changedEncoder x).2) ∧
      ¬ ∃ update : (ℚ × ℚ) → ℚ × ℚ, ∀ x, update (currentEncoder x) = changedEncoder x := by
  refine ⟨fun s => ⟨(s.2, s.1, 0), rfl⟩, fun s => ⟨(s.2, 0, s.1), rfl⟩, fun _ => rfl, ?_⟩
  apply no_update_of_hidden (x := (0, 0, 1)) (show currentEncoder (0, 0, 1) = 0 from rfl)
  intro h
  exact one_ne_zero (congrArg Prod.fst h : (1 : ℚ) = 0)

def energy (x : ℚ × ℚ) : ℚ := x.1 ^ 2 + x.2 ^ 2

def rawEncoding (x : ℚ × ℚ) : ℚ × ℚ := (x.1, x.1 + x.2)

theorem raw_encoding_injective : Function.Injective rawEncoding := by
  intro x y same
  simp only [rawEncoding, Prod.mk.injEq] at same
  have second := same.2
  rw [same.1] at second
  exact Prod.ext same.1 (add_left_cancel second)

def chargeWithoutCross (x : ℚ × ℚ) : ℚ := 2 * x.1 ^ 2 + x.2 ^ 2

/-- The raw pair fixes the original field, so its true charge has the indicated cross term. -/
theorem raw_charge (x : ℚ × ℚ) :
    energy x = chargeWithoutCross (rawEncoding x) - 2 * (rawEncoding x).1 * (rawEncoding x).2 := by
  simp only [energy, chargeWithoutCross, rawEncoding]
  ring

/-- Dropping the cross term can undercharge or overcharge the same positive definite energy. -/
theorem raw_charge_without_cross_fails :
    chargeWithoutCross (rawEncoding (1, -2)) < energy (1, -2) ∧
      energy (1, 1) < chargeWithoutCross (rawEncoding (1, 1)) := by
  norm_num [chargeWithoutCross, rawEncoding, energy]

def axisProjection (x : ℚ × ℚ) : ℚ × ℚ := (x.1, 0)

def diagonalProjection (x : ℚ × ℚ) : ℚ × ℚ := ((x.1 + x.2) / 2, (x.1 + x.2) / 2)

theorem axis_energy_split (x : ℚ × ℚ) :
    energy x = energy (axisProjection x) + energy (x - axisProjection x) := by
  simp [energy, axisProjection]

theorem diagonal_energy_split (x : ℚ × ℚ) :
    energy x = energy (diagonalProjection x) + energy (x - diagonalProjection x) := by
  simp only [energy, diagonalProjection, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Both local energies split exactly, yet their telescoped loss understates original-field error. -/
theorem telescoped_loss_understates_original_error :
    let x : ℚ × ℚ := (1, -1)
    let y := axisProjection x
    let z := diagonalProjection y
    energy (x - y) + energy (y - z) = 3 / 2 ∧ energy (x - z) = 5 / 2 := by
  norm_num [energy, axisProjection, diagonalProjection]

end Controls

end Max.RemeshingObservationMemory

/-- info: 'Max.RemeshingObservationMemory.existsUnique_range_factor_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.existsUnique_range_factor_iff

/-- info: 'Max.RemeshingObservationMemory.exists_rank_minimal_memory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.exists_rank_minimal_memory

/-- info: 'Max.RemeshingObservationMemory.future_exposure_le_memory_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.future_exposure_le_memory_rank

/-- info: 'Max.RemeshingObservationMemory.transition_charge_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.transition_charge_split

/-- info: 'Max.RemeshingObservationMemory.residualized_charge_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.residualized_charge_add

/-- info: 'Max.RemeshingObservationMemory.Controls.same_observation_changed_target' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.Controls.same_observation_changed_target

/-- info: 'Max.RemeshingObservationMemory.Controls.raw_charge_without_cross_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.Controls.raw_charge_without_cross_fails

/-- info: 'Max.RemeshingObservationMemory.Controls.telescoped_loss_understates_original_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingObservationMemory.Controls.telescoped_loss_understates_original_error
