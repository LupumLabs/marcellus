import Max.Remeshing.RemeshingProjectionCycle
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! # Signed return on the admitted directions in one physical frame -/

namespace Max.RemeshingSignedReturn

open LinearMap (BilinForm)

set_option autoImplicit false

section Endpoints

variable {K Z H : Type*} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]

/-- Both endpoints are maps from the same admitted directions into physical coordinates. -/
def defect (start finish : Z →ₗ[K] H) (read : H →ₗ[K] K) : Z →ₗ[K] K :=
  read.comp (finish - start)

def lossForm (mass : BilinForm K H) (start finish : Z →ₗ[K] H) : BilinForm K Z :=
  mass.comp start start - mass.comp finish finish

@[simp] theorem defect_apply (start finish : Z →ₗ[K] H) (read : H →ₗ[K] K) (z : Z) :
    defect start finish read z = read (finish z) - read (start z) := by
  simp [defect]

@[simp] theorem lossForm_apply (mass : BilinForm K H) (start finish : Z →ₗ[K] H) (x y : Z) :
    lossForm mass start finish x y = mass (start x) (start y) - mass (finish x) (finish y) :=
  rfl

theorem exact_iff (start finish : Z →ₗ[K] H) (read : H →ₗ[K] K) :
    defect start finish read = 0 ↔ ∀ z, read (finish z) = read (start z) := by
  constructor
  · intro h z
    exact sub_eq_zero.mp (by simpa using LinearMap.congr_fun h z)
  · intro h
    ext z
    simp [h z]

/-- Check the range equation with one state replay and one backwards row. -/
theorem witness_iff_pullback (mass : BilinForm K H) (start finish : Z →ₗ[K] H)
    (read : H →ₗ[K] K) (y : Z) :
    lossForm mass start finish y = defect start finish read ↔
      (mass (start y) + read).comp start = (mass (finish y) + read).comp finish := by
  constructor
  · intro solved
    ext z
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    have hz := LinearMap.congr_fun solved z
    simp only [lossForm_apply, defect_apply] at hz
    linear_combination hz
  · intro pulled
    ext z
    simp only [lossForm_apply, defect_apply]
    have hz := LinearMap.congr_fun pulled z
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hz
    linear_combination hz

end Endpoints

section Loss

variable {K Z : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup Z] [Module K Z]

def slack (D : BilinForm K Z) (d : Z →ₗ[K] K) (coefficient : K) : BilinForm K Z :=
  coefficient • D - d.smulRight d

/-- The coefficient is squared, and `D z z` is twice the energy loss. -/
theorem dominance_iff {D : BilinForm K Z} (symm : D.IsSymm) (d : Z →ₗ[K] K) (c : K) :
    (slack D d c).IsPosSemidef ↔ ∀ z, (d z) ^ 2 ≤ c * D z z := by
  rw [LinearMap.BilinForm.isPosSemidef_def]
  have symmetric : (slack D d c).IsSymm := by
    apply (symm.smul c).sub
    refine ⟨fun x y => ?_⟩
    change d x * d y = d y * d x
    exact mul_comm _ _
  simp only [symmetric, true_and]
  constructor
  · intro h z
    have hz : 0 ≤ c * D z z - d z * d z := h.nonneg z
    exact (sq (d z)).symm ▸ sub_nonneg.mp hz
  · intro h
    refine ⟨fun z => ?_⟩
    change 0 ≤ c * D z z - d z * d z
    exact sub_nonneg.mpr (by simpa only [sq] using h z)

variable {D : BilinForm K Z} {d : Z →ₗ[K] K}

theorem zero_loss_iff_radical (psd : D.IsPosSemidef) (z : Z) : D z z = 0 ↔ D z = 0 := by
  constructor
  · intro hz
    ext x
    have h := BilinForm.apply_sq_le_of_symm D psd.nonneg
      (BilinForm.isSymm_iff.mp psd.isSymm) z x
    rw [hz, zero_mul] at h
    change D z x = 0
    exact (sq_nonpos_iff _).mp h
  · intro hz
    simpa using LinearMap.congr_fun hz z

/-- An exact range solve gives a least nonnegative coefficient, even with singular loss. -/
theorem witness_isLeast (psd : D.IsPosSemidef) {y : Z} (solved : D y = d) :
    IsLeast {c : K | 0 ≤ c ∧ ∀ z, (d z) ^ 2 ≤ c * D z z} (d y) := by
  have at_y : D y y = d y := LinearMap.congr_fun solved y
  refine ⟨⟨at_y ▸ psd.nonneg y, ?_⟩, ?_⟩
  · intro z
    simpa only [solved] using
      BilinForm.apply_sq_le_of_symm D psd.nonneg (BilinForm.isSymm_iff.mp psd.isSymm) y z
  · intro c hc
    by_cases hzero : d y = 0
    · rw [hzero]
      exact hc.1
    · have positive : 0 < d y := lt_of_le_of_ne (at_y ▸ psd.nonneg y) (Ne.symm hzero)
      apply le_of_mul_le_mul_right _ positive
      simpa only [at_y, sq] using hc.2 y

theorem witness_coefficient_unique (psd : D.IsPosSemidef) {x y : Z}
    (hx : D x = d) (hy : D y = d) : d x = d y :=
  (witness_isLeast psd hx).unique (witness_isLeast psd hy)

theorem exists_witness_iff [FiniteDimensional K Z] (psd : D.IsPosSemidef) :
    (∃ y, D y = d) ↔ ∀ z, D z z = 0 → d z = 0 := by
  constructor
  · rintro ⟨y, hy⟩ z hz
    rw [← hy, psd.isSymm.eq, (zero_loss_iff_radical psd z).mp hz]
    rfl
  · intro annihilate
    have member : d ∈ LinearMap.range D.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro z hz
      exact annihilate z ((zero_loss_iff_radical psd z).mpr (LinearMap.mem_ker.mp hz))
    obtain ⟨u, hu⟩ := member
    obtain ⟨y, rfl⟩ := (Module.bijective_dual_eval K Z).2 u
    refine ⟨y, LinearMap.ext fun z => ?_⟩
    rw [psd.isSymm.eq]
    exact LinearMap.congr_fun hu z

/-- The failure case has a zero-loss input with a nonzero signed defect. -/
theorem finite_bound_iff [FiniteDimensional K Z] (psd : D.IsPosSemidef) :
    (∃ c, 0 ≤ c ∧ ∀ z, (d z) ^ 2 ≤ c * D z z) ↔ ∃ y, D y = d := by
  constructor
  · rintro ⟨c, _, bound⟩
    apply (exists_witness_iff psd).mpr
    intro z hz
    have hz' := bound z
    rw [hz, mul_zero] at hz'
    exact (sq_nonpos_iff _).mp hz'
  · rintro ⟨y, hy⟩
    exact ⟨d y, (witness_isLeast psd hy).1⟩

end Loss

section ProjectionWord

open RemeshingProjectionCycle (Projection loss word_loss wordMap)
open scoped InnerProductSpace

variable {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem projection_lossForm (start : Z →ₗ[ℝ] H) (w : List (Projection H)) (z : Z) :
    lossForm (innerₗ H) start ((wordMap w).comp start) z z = 2 * loss w (start z) := by
  simp only [lossForm_apply, LinearMap.comp_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  exact (word_loss w (start z)).symm

/-- Every fixed projection word has a finite loss coefficient on a finite direction space. -/
theorem projection_word_witness [FiniteDimensional ℝ Z] (start : Z →ₗ[ℝ] H)
    (w : List (Projection H)) (read : H →ₗ[ℝ] ℝ) :
    let finish := (wordMap w).comp start
    ∃ y, lossForm (innerₗ H) start finish y = defect start finish read := by
  dsimp only
  let finish := (wordMap w).comp start
  have psd : (lossForm (innerₗ H) start finish).IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun z => ?_⟩⟩
    · simp only [lossForm_apply, innerₗ_apply_apply]
      exact congrArg₂ Sub.sub (real_inner_comm (start y) (start x))
        (real_inner_comm (finish y) (finish x))
    · rw [projection_lossForm]
      exact mul_nonneg (by norm_num) (RemeshingProjectionCycle.loss_nonnegative w (start z))
  apply (exists_witness_iff psd).mpr
  intro z hz
  rw [projection_lossForm] at hz
  have hz' : loss w (start z) = 0 := by linarith
  have fixed := (RemeshingProjectionCycle.zero_loss_iff w (start z)).mp hz'
  simp only [defect_apply, LinearMap.comp_apply,
    RemeshingProjectionCycle.wordMap_fixes w (start z) fixed, sub_self]

end ProjectionWord

section IsometryControl

/-- An exact sign reversal has zero energy loss and no finite loss-normalized bound. -/
theorem sign_reversal_refused :
    let start := (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
    let finish := -start
    let mass := start.smulRight start
    ¬ ∃ c, ∀ z, (defect start finish start z) ^ 2 ≤ c * lossForm mass start finish z z := by
  dsimp only
  rintro ⟨c, h⟩
  specialize h 1
  change ((-1 : ℚ) - 1) ^ 2 ≤ c * (1 * 1 - (-1) * (-1)) at h
  norm_num at h

end IsometryControl

end Max.RemeshingSignedReturn

/-- info: 'Max.RemeshingSignedReturn.witness_iff_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingSignedReturn.witness_iff_pullback

/-- info: 'Max.RemeshingSignedReturn.witness_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingSignedReturn.witness_isLeast

/-- info: 'Max.RemeshingSignedReturn.projection_word_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingSignedReturn.projection_word_witness
