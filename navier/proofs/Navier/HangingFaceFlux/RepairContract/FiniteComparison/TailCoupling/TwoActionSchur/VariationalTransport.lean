import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability

/-! Variational identities for a declared transport between two scalar spaces.
The loads can already include the mass normalization and retained alignment. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

section First

variable {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  (Gp : P ≃ₗ[ℝ] P) (Gq : Q ≃ₗ[ℝ] Q) (J : P →ₗ[ℝ] Q)

/-- The load-pairing change against an old scalar test. -/
def loadDefect (hp : P) (hq : Q) (z : P) : ℝ := ⟪hq, J z⟫_ℝ - ⟪hp, z⟫_ℝ

/-- The later Gram pulled back to old tests, minus the old Gram. -/
def gramDefect (z w : P) : ℝ := ⟪J z, Gq (J w)⟫_ℝ - ⟪z, Gp w⟫_ℝ

/-- The actual later load minus the later Gram applied to the transported old solution. -/
def firstResidual (hp : P) (hq : Q) : Q := hq - Gq (J (Gp.symm hp))

/-- Polarized square completion on two retained directions, with both signed load
pairings, the signed Gram change, and the full inverse-Gram residual pairing. -/
theorem first_energy_change (symmetric : Gq.toLinearMap.IsSymmetric)
    (hp kp : P) (hq kq : Q) :
    ⟪hq, Gq.symm kq⟫_ℝ - ⟪hp, Gp.symm kp⟫_ℝ =
      loadDefect J hp hq (Gp.symm kp) + loadDefect J kp kq (Gp.symm hp) -
        gramDefect Gp Gq J (Gp.symm hp) (Gp.symm kp) +
        ⟪firstResidual Gp Gq J hp hq, Gq.symm (firstResidual Gp Gq J kp kq)⟫_ℝ := by
  have sym (v w : Q) : ⟪Gq v, w⟫_ℝ = ⟪v, Gq w⟫_ℝ := symmetric v w
  simp only [loadDefect, gramDefect, firstResidual, map_sub, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, inner_sub_left, inner_sub_right, sym]
  rw [real_inner_comm kq (J (Gp.symm hp)), real_inner_comm kp (Gp.symm hp)]
  ring

/-- Positivity of the later Gram bounds the inverse energy on every residual. -/
theorem inverse_energy_nonnegative (positive : Gq.toLinearMap.IsPositive) (r : Q) :
    0 ≤ ⟪r, Gq.symm r⟫_ℝ := by
  simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    positive.inner_nonneg_left (Gq.symm r)

/-- The variational estimate spends the Gram change once and the load-pairing change
twice. The part discarded on the diagonal is nonnegative in the later inverse Gram. -/
theorem first_energy_lower (positive : Gq.toLinearMap.IsPositive) (hp : P) (hq : Q) :
    2 * loadDefect J hp hq (Gp.symm hp) - gramDefect Gp Gq J (Gp.symm hp) (Gp.symm hp) ≤
      ⟪hq, Gq.symm hq⟫_ℝ - ⟪hp, Gp.symm hp⟫_ℝ := by
  rw [first_energy_change Gp Gq J positive.isSymmetric hp hp hq hq]
  linarith only [inverse_energy_nonnegative Gq positive (firstResidual Gp Gq J hp hq)]

/-- On a normalized direction of old first energy at most one, a relative Gram
bound and a dual-energy load bound cost `γ + 2 ε`. -/
theorem first_energy_lower_of_defect_bounds (positive : Gq.toLinearMap.IsPositive)
    {hp : P} {hq : Q} {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (unit : ⟪hp, Gp.symm hp⟫_ℝ ≤ 1)
    (load : ∀ z, (loadDefect J hp hq z) ^ 2 ≤ ε ^ 2 * ⟪z, Gp z⟫_ℝ)
    (gram : ∀ z, gramDefect Gp Gq J z z ≤ γ * ⟪z, Gp z⟫_ℝ) :
    -(γ + 2 * ε) ≤ ⟪hq, Gq.symm hq⟫_ℝ - ⟪hp, Gp.symm hp⟫_ℝ := by
  have hz : ⟪Gp.symm hp, Gp (Gp.symm hp)⟫_ℝ ≤ 1 := by
    rw [LinearEquiv.apply_symm_apply, real_inner_comm]
    exact unit
  have hload := (load (Gp.symm hp)).trans (mul_le_of_le_one_right (sq_nonneg ε) hz)
  have hgram := (gram (Gp.symm hp)).trans (mul_le_of_le_one_right hγ hz)
  linarith only [(abs_le_of_sq_le_sq' hload hε).1, hgram, first_energy_lower Gp Gq J positive hp hq]

/-- An upper allowance above the signed variational estimate must cover the full
inverse residual energy. -/
theorem upper_iff_residual_le (symmetric : Gq.toLinearMap.IsSymmetric)
    (hp : P) (hq : Q) (allowance : ℝ) :
    ⟪hq, Gq.symm hq⟫_ℝ - ⟪hp, Gp.symm hp⟫_ℝ ≤
      2 * loadDefect J hp hq (Gp.symm hp) - gramDefect Gp Gq J (Gp.symm hp) (Gp.symm hp) +
        allowance ↔
      ⟪firstResidual Gp Gq J hp hq, Gq.symm (firstResidual Gp Gq J hp hq)⟫_ℝ ≤ allowance := by
  rw [first_energy_change Gp Gq J symmetric hp hp hq hq, two_mul, add_le_add_iff_left]

end First

section Second

variable {P Q U V : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- In mass-normalized coordinates the first output is the adjoint coupling
applied to the actual scalar solution. -/
def firstOutput (G : P ≃ₗ[ℝ] P) (A : U →L[ℝ] P) (h : P) : U := A.adjoint (G.symm h)

/-- The component of the actual later first output orthogonal to the transported image. -/
def escaped (Ju : U →ₗᵢ[ℝ] V) (bq : V) : V :=
  bq - Ju (Ju.toContinuousLinearMap.adjoint bq)

theorem escaped_orthogonal (Ju : U →ₗᵢ[ℝ] V) (bq : V) (u : U) :
    ⟪escaped Ju bq, Ju u⟫_ℝ = 0 := by
  rw [escaped, inner_sub_left, Ju.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

/-- The later scalar residual uses the actual later first output. Splitting off the
orthogonal component leaves the error on the old image and the transported old solve. -/
theorem second_load_discrepancy (Gp : P ≃ₗ[ℝ] P) (Gq : Q ≃ₗ[ℝ] Q) (Js : P →ₗ[ℝ] Q)
    (Ap : U →L[ℝ] P) (Aq : V →L[ℝ] Q) (Ju : U →ₗᵢ[ℝ] V) (hp : P) (hq : Q) :
    let bp := firstOutput Gp Ap hp
    let bq := firstOutput Gq Aq hq
    let zp := Gp.symm (Ap bp)
    Aq bq - Gq (Js zp) =
      Aq (escaped Ju bq) + Aq (Ju (Ju.toContinuousLinearMap.adjoint bq - bp)) +
        (Aq (Ju bp) - Gq (Js zp)) := by
  dsimp only
  simp only [escaped, map_sub]
  abel

end Second

namespace EscapedMode

/-! An abstract compression with identity scalar Grams and physical masses.
The old eliminated space is the first axis of the later plane. Both degrees
use the same scalar space, first load and retained direction. -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def load : Plane := point (1/20) (3/4)

def embed : ℝ →ₗᵢ[ℝ] Plane := LinearIsometry.toSpanSingleton ℝ Plane
  (v := EuclideanSpace.single 0 (1 : ℝ)) (by simp)

def later : Plane →L[ℝ] Plane := (3/5 : ℝ) • ContinuousLinearMap.id ℝ Plane

def earlier : ℝ →L[ℝ] Plane := later.comp embed.toContinuousLinearMap

private theorem embed_adjoint (z : Plane) : embed.toContinuousLinearMap.adjoint z = z 0 := by
  change (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) 1)).adjoint z = _
  rw [ContinuousLinearMap.adjoint_toSpanSingleton, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
  simp

private theorem later_adjoint : later.adjoint = later := by
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  intro x y
  change ⟪(3/5 : ℝ) • x, y⟫_ℝ = ⟪x, (3/5 : ℝ) • y⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]

private theorem earlier_adjoint (z : Plane) : earlier.adjoint z = (3/5) * z 0 := by
  rw [earlier, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, later_adjoint,
    embed_adjoint]
  rfl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The normalized eliminated action with the fixed shift. -/
def shifted (A : U →L[ℝ] Plane) (u : U) : U := A.adjoint (A u) - (27/100 : ℝ) • u

/-- The full unshifted compression on eliminated and retained coordinates. -/
def physical (A : U →L[ℝ] Plane) (u : U) (t : ℝ) : ℝ := ‖A u + t • load‖ ^ 2

/-- The existing moment trial at its fixed coefficient, using the supplied first
output and the actual shifted second action on that output. -/
def fixedLower (A : U →L[ℝ] Plane) (u : U) : ℝ :=
  let v := shifted A u
  Identifiability.Direction.trial (⟪load, load⟫_ℝ - 27/100)
    ⟨⟪u, u⟫_ℝ, ⟪u, v⟫_ℝ, ⟪v, v⟫_ℝ⟩ (7/4)

private lemma shifted_later (u : Plane) : shifted later u = (9/100 : ℝ) • u := by
  rw [shifted, later_adjoint]
  change (3/5 : ℝ) • ((3/5 : ℝ) • u) - (27/100 : ℝ) • u = _
  rw [smul_smul, ← sub_smul]
  norm_num

private lemma shifted_earlier (u : ℝ) : shifted earlier u = (9/100) * u := by
  rw [shifted, earlier_adjoint]
  simp [earlier, later, embed, smul_eq_mul]
  ring

/-- The complete earlier unshifted form is the restriction to the old image, and
the shifted eliminated operator intertwines exactly there. -/
theorem exact_old_image (u t : ℝ) :
    physical later (embed u) t = physical earlier u t ∧
      shifted later (embed u) = embed (shifted earlier u) := by
  refine ⟨rfl, ?_⟩
  rw [shifted_later, shifted_earlier, ← smul_eq_mul, map_smul]

/-- Scalar transport is the identity in this example. Both old-image defects and
the first scalar residual vanish. -/
theorem exact_first_transport :
    let G := LinearEquiv.refl ℝ Plane
    let J := LinearMap.id (R := ℝ) (M := Plane)
    (∀ z, loadDefect J load load z = 0) ∧ (∀ z w, gramDefect G G J z w = 0) ∧
      firstResidual G G J load load = 0 := by
  simp [loadDefect, gramDefect, firstResidual]

/-- The later shifted eliminated block meets the required floor. Its full unshifted
Gram and the complementary form are positive on every real vector. -/
theorem later_admissible (u : Plane) (t : ℝ) :
    (1/200) * ‖u‖ ^ 2 ≤ ⟪u, shifted later u⟫_ℝ ∧
    ⟪u, shifted later u⟫_ℝ ≤ (73/100) * ‖u‖ ^ 2 ∧
    0 ≤ physical later u t ∧ physical later u t ≤ ‖u‖ ^ 2 + t ^ 2 := by
  rw [shifted_later, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine ⟨mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _), sq_nonneg _, ?_⟩
  simp only [physical, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (3/5 * u 0 + t * (1/20)) ^ 2 + (3/5 * u 1 + t * (3/4)) ^ 2 ≤ _
  nlinarith only [sq_nonneg (64 * u 0 - 3 * t), sq_nonneg (64 * u 1 - 45 * t), sq_nonneg t]

/-- The earlier eliminated floor and full positive-contraction bounds follow
by restriction along the mass isometry. -/
theorem earlier_admissible (u t : ℝ) :
    (1/200) * u ^ 2 ≤ ⟪u, shifted earlier u⟫_ℝ ∧
    ⟪u, shifted earlier u⟫_ℝ ≤ (73/100) * u ^ 2 ∧
    0 ≤ physical earlier u t ∧ physical earlier u t ≤ u ^ 2 + t ^ 2 := by
  have h := later_admissible (embed u) t
  rw [(exact_old_image u t).1, (exact_old_image u t).2, embed.inner_map_map, embed.norm_map] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

abbrev oldOutput : ℝ := firstOutput (LinearEquiv.refl ℝ Plane) earlier load

abbrev actualOutput : Plane := firstOutput (LinearEquiv.refl ℝ Plane) later load

private lemma output_values : oldOutput = 3/100 ∧ actualOutput = point (3/100) (9/20) := by
  constructor
  · norm_num [oldOutput, firstOutput, earlier_adjoint, load, point]
  · rw [actualOutput, firstOutput, later_adjoint]
    ext i
    fin_cases i <;> norm_num [later, load, point]

/-- The old-image first output is exact, as is the second scalar solve on that
transported output. The actual later solve sees a second-coordinate load of 27/100. -/
theorem actual_load_escapes :
    embed.toContinuousLinearMap.adjoint actualOutput = oldOutput ∧
    later (embed oldOutput) - earlier oldOutput = 0 ∧
    escaped embed actualOutput = point 0 (9/20) ∧
    later actualOutput - earlier oldOutput = point 0 (27/100) := by
  rw [output_values.1, output_values.2, embed_adjoint]
  refine ⟨rfl, sub_self _, ?_, ?_⟩
  · rw [escaped, embed_adjoint]
    ext i
    fin_cases i <;> norm_num [embed, point, PiLp.single_apply]
  · ext i
    fin_cases i <;> norm_num [earlier, later, embed, point, PiLp.single_apply]

/-- Exact fixed lower values on the shared retained unit direction. -/
theorem fixed_lower_values :
    fixedLower earlier oldOutput = 2629327/16000000 ∧
    fixedLower later (embed oldOutput) = fixedLower earlier oldOutput ∧
    fixedLower later actualOutput = -233886049/8000000 := by
  rw [output_values.1, output_values.2]
  norm_num [fixedLower, shifted_earlier, shifted_later, Identifiability.Direction.trial,
    Identifiability.Direction.Moments.p, Identifiability.Direction.Moments.h,
    PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    embed, PiLp.single_apply, load, point]

/-- The old fixed trial clears 9/100 and its transported evaluation is exact. The
actual fixed lower form at the later degree is strictly below −1/100. -/
theorem fixed_lower_false_transfer :
    9/100 < fixedLower earlier oldOutput ∧
    fixedLower later (embed oldOutput) = fixedLower earlier oldOutput ∧
    fixedLower later actualOutput < -1/100 := by
  obtain ⟨old, transported, actual⟩ := fixed_lower_values
  rw [transported, old, actual]
  norm_num

/-- Using the axis embedding for scalar transport gives a separate upper-bound
control. All old load pairings and Gram entries agree while the first energy gains
the square of the unseen load coordinate. -/
theorem first_energy_can_increase (t : ℝ) :
    let Gp := LinearEquiv.refl ℝ ℝ
    let Gq := LinearEquiv.refl ℝ Plane
    let hq := point (1/2) t
    (∀ z, loadDefect embed.toLinearMap (1/2) hq z = 0) ∧
    (∀ z w, gramDefect Gp Gq embed.toLinearMap z w = 0) ∧
    firstResidual Gp Gq embed.toLinearMap (1/2) hq = point 0 t ∧
    ⟪hq, Gq.symm hq⟫_ℝ - ⟪(1/2 : ℝ), Gp.symm (1/2)⟫_ℝ = t ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    change ⟪point (1/2) t, embed.toContinuousLinearMap z⟫_ℝ - ⟪(1/2 : ℝ), z⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, embed_adjoint]
    exact sub_self _
  · intro z w
    change ⟪embed z, embed w⟫_ℝ - ⟪z, w⟫_ℝ = 0
    rw [embed.inner_map_map, sub_self]
  · ext i
    fin_cases i <;> norm_num [firstResidual, embed, point, PiLp.single_apply]
  · norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, point]

end EscapedMode

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.first_energy_change' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_energy_change

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.first_energy_lower_of_defect_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_energy_lower_of_defect_bounds

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.upper_iff_residual_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_iff_residual_le

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.second_load_discrepancy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_load_discrepancy

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.EscapedMode.later_admissible' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EscapedMode.later_admissible

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.EscapedMode.actual_load_escapes' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EscapedMode.actual_load_escapes

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.EscapedMode.fixed_lower_false_transfer' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EscapedMode.fixed_lower_false_transfer

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport.EscapedMode.first_energy_can_increase' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EscapedMode.first_energy_can_increase

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.VariationalTransport
