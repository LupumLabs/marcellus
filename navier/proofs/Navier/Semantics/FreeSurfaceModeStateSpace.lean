import Navier.Semantics.FreeSurfaceModeFamily
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Concrete modal state and form spaces. The height coordinate is weighted by
sqrt(restoringWeight). The phases are joint finite real coordinates; no spatial
Fourier realization or modal evolution theorem is asserted here. -/

namespace Navier.Semantics.FreeSurfaceModeStateSpace

open FreeSurfacePhysical FreeSurfaceModeFamily FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev StateComponent (p : Point) (k : Frequency) : Bool → Type
  | false => H p k
  | true => PhaseVector

abbrev FormComponent (p : Point) (k : Frequency) : Bool → Type
  | false => V p k
  | true => PhaseVector

instance stateComponentNormedAddCommGroup (p : Point) (k : Frequency) (b : Bool) :
    NormedAddCommGroup (StateComponent p k b) := by
  cases b <;> infer_instance
instance stateComponentInnerProductSpace (p : Point) (k : Frequency) (b : Bool) :
    InnerProductSpace ℝ (StateComponent p k b) := by
  cases b <;> infer_instance
instance stateComponentCompleteSpace (p : Point) (k : Frequency) (b : Bool) :
    CompleteSpace (StateComponent p k b) := by
  cases b <;> infer_instance
instance formComponentNormedAddCommGroup (p : Point) (k : Frequency) (b : Bool) :
    NormedAddCommGroup (FormComponent p k b) := by
  cases b <;> infer_instance
instance formComponentInnerProductSpace (p : Point) (k : Frequency) (b : Bool) :
    InnerProductSpace ℝ (FormComponent p k b) := by
  cases b <;> infer_instance
instance formComponentCompleteSpace (p : Point) (k : Frequency) (b : Bool) :
    CompleteSpace (FormComponent p k b) := by
  cases b <;> infer_instance

abbrev X (p : Point) (k : Frequency) := PiLp 2 (StateComponent p k)
abbrev W (p : Point) (k : Frequency) := PiLp 2 (FormComponent p k)

theorem X_complete (p : Point) (k : Frequency) : CompleteSpace (X p k) := inferInstance
theorem W_complete (p : Point) (k : Frequency) : CompleteSpace (W p k) := inferInstance

def velocity (p : Point) (k : Frequency) : X p k →L[ℝ] H p k := PiLp.proj 2 (StateComponent p k) false
def heightEnergy (p : Point) (k : Frequency) : X p k →L[ℝ] PhaseVector := PiLp.proj 2 (StateComponent p k) true
def formVelocity (p : Point) (k : Frequency) : W p k →L[ℝ] V p k := PiLp.proj 2 (FormComponent p k) false
def formHeightEnergy (p : Point) (k : Frequency) : W p k →L[ℝ] PhaseVector := PiLp.proj 2 (FormComponent p k) true

def heightScale (p : Point) (k : Frequency) : ℝ := Real.sqrt (restoringWeight p k)

theorem heightScale_pos (p : Point) (k : Frequency) : 0 < heightScale p k := Real.sqrt_pos.2 (restoringWeight_pos p k)

theorem heightScale_sq (p : Point) (k : Frequency) : heightScale p k ^ 2 = restoringWeight p k :=
  Real.sq_sqrt (restoringWeight_pos p k).le

def physicalHeight (p : Point) (k : Frequency) : X p k →L[ℝ] PhaseVector := (heightScale p k)⁻¹ • heightEnergy p k

def energyState (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector) : X p k :=
  WithLp.toLp 2 (fun | false => u | true => z)

def encodeState (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) : X p k :=
  energyState p k u (heightScale p k • eta)

def energyForm (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector) : W p k :=
  WithLp.toLp 2 (fun | false => v | true => z)

def encodeForm (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) : W p k :=
  energyForm p k v (heightScale p k • eta)

theorem state_ext (p : Point) (k : Frequency) {x y : X p k}
    (u : velocity p k x = velocity p k y) (z : heightEnergy p k x = heightEnergy p k y) : x = y := by
  apply PiLp.ext
  intro b
  cases b
  · exact u
  · exact z

theorem form_ext (p : Point) (k : Frequency) {x y : W p k}
    (v : formVelocity p k x = formVelocity p k y)
    (z : formHeightEnergy p k x = formHeightEnergy p k y) : x = y := by
  apply PiLp.ext
  intro b
  cases b
  · exact v
  · exact z

theorem velocity_energyState (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector) :
    velocity p k (energyState p k u z) = u := rfl
theorem heightEnergy_energyState (p : Point) (k : Frequency) (u : H p k) (z : PhaseVector) :
    heightEnergy p k (energyState p k u z) = z := rfl
theorem formVelocity_energyForm (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector) :
    formVelocity p k (energyForm p k v z) = v := rfl
theorem formHeightEnergy_energyForm (p : Point) (k : Frequency) (v : V p k) (z : PhaseVector) :
    formHeightEnergy p k (energyForm p k v z) = z := rfl

theorem encodeState_velocity (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    velocity p k (encodeState p k u eta) = u := rfl
theorem encodeState_heightEnergy (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    heightEnergy p k (encodeState p k u eta) = heightScale p k • eta := rfl
theorem encodeState_physicalHeight (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    physicalHeight p k (encodeState p k u eta) = eta := by
  change (heightScale p k)⁻¹ • (heightScale p k • eta) = eta
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p k).ne', one_smul]

theorem heightEnergy_physicalHeight (p : Point) (k : Frequency) (x : X p k) :
    heightScale p k • physicalHeight p k x = heightEnergy p k x := by
  change heightScale p k • ((heightScale p k)⁻¹ • heightEnergy p k x) = heightEnergy p k x
  rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p k).ne', one_smul]

theorem encodeState_decode (p : Point) (k : Frequency) (x : X p k) :
    encodeState p k (velocity p k x) (physicalHeight p k x) = x := by
  apply state_ext p k
  · rfl
  · exact heightEnergy_physicalHeight p k x

theorem state_inner (p : Point) (k : Frequency) (x y : X p k) :
    inner ℝ x y = inner ℝ (velocity p k x) (velocity p k y) +
      inner ℝ (heightEnergy p k x) (heightEnergy p k y) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  exact add_comm _ _

theorem state_norm_sq (p : Point) (k : Frequency) (x : X p k) :
    ‖x‖ ^ 2 = ‖velocity p k x‖ ^ 2 + ‖heightEnergy p k x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using state_inner p k x x

theorem form_inner (p : Point) (k : Frequency) (x y : W p k) :
    inner ℝ x y = inner ℝ (formVelocity p k x) (formVelocity p k y) +
      inner ℝ (formHeightEnergy p k x) (formHeightEnergy p k y) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  exact add_comm _ _

theorem form_norm_sq (p : Point) (k : Frequency) (x : W p k) :
    ‖x‖ ^ 2 = ‖formVelocity p k x‖ ^ 2 + ‖formHeightEnergy p k x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using form_inner p k x x

theorem encodeState_inner (p : Point) (k : Frequency) (u v : H p k) (eta xi : PhaseVector) :
    inner ℝ (encodeState p k u eta) (encodeState p k v xi) =
      inner ℝ u v + restoringWeight p k * inner ℝ eta xi := by
  rw [state_inner]
  change inner ℝ u v + inner ℝ (heightScale p k • eta) (heightScale p k • xi) = _
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = inner ℝ u v + heightScale p k ^ 2 * inner ℝ eta xi := by ring
    _ = _ := by rw [heightScale_sq]

theorem encodeState_norm_sq (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    ‖encodeState p k u eta‖ ^ 2 = ‖u‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using encodeState_inner p k u u eta eta

theorem physical_state_norm_sq (p : Point) (k : Frequency) (x : X p k) :
    ‖x‖ ^ 2 = ‖velocity p k x‖ ^ 2 + restoringWeight p k * ‖physicalHeight p k x‖ ^ 2 := by
  conv_lhs => rw [← encodeState_decode p k x]
  exact encodeState_norm_sq p k _ _

private def bundleState (p : Point) (k : Frequency) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E →L[ℝ] H p k) (z : E →L[ℝ] PhaseVector) : E →L[ℝ] X p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (StateComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => u | true => z))

private def bundleForm (p : Point) (k : Frequency) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E →L[ℝ] V p k) (z : E →L[ℝ] PhaseVector) : E →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => v | true => z))

def stateInclusion (p : Point) (k : Frequency) : W p k →L[ℝ] X p k :=
  bundleState p k ((inclusion p k).comp (formVelocity p k)) (formHeightEnergy p k)

theorem stateInclusion_velocity (p : Point) (k : Frequency) (w : W p k) :
    velocity p k (stateInclusion p k w) = inclusion p k (formVelocity p k w) := rfl
theorem stateInclusion_heightEnergy (p : Point) (k : Frequency) (w : W p k) :
    heightEnergy p k (stateInclusion p k w) = formHeightEnergy p k w := rfl

theorem stateInclusion_injective (p : Point) (k : Frequency) : Function.Injective (stateInclusion p k) := by
  intro x y same
  apply form_ext p k
  · exact inclusion_injective p k (congrArg (velocity p k) same)
  · exact congrArg (heightEnergy p k) same

theorem stateInclusion_dense (p : Point) (k : Frequency) : DenseRange (stateInclusion p k) := by
  let f : (b : Bool) → FormComponent p k b →L[ℝ] StateComponent p k b :=
    fun | false => inclusion p k | true => ContinuousLinearMap.id ℝ PhaseVector
  let domain := PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)
  let codomain := PiLp.continuousLinearEquiv 2 ℝ (StateComponent p k)
  have each : ∀ b, DenseRange (f b) := by
    intro b
    cases b
    · exact inclusion_dense p k
    · exact Function.surjective_id.denseRange
  have pointwise := DenseRange.piMap each
  have before := pointwise.comp domain.surjective.denseRange
    (Continuous.piMap fun b => (f b).continuous)
  have after := codomain.symm.surjective.denseRange.comp before codomain.symm.continuous
  convert after using 1
  funext w
  apply PiLp.ext
  intro b
  cases b <;> rfl

theorem stateInclusion_not_surjective (p : Point) (k : Frequency) :
    ¬Function.Surjective (stateInclusion p k) := by
  intro onto
  apply inclusion_not_surjective p k
  intro u
  obtain ⟨w, same⟩ := onto (energyState p k u 0)
  exact ⟨formVelocity p k w, congrArg (velocity p k) same⟩

/-- The modal inclusion is bounded at its actual frequency. Contractivity is not assumed. -/
theorem stateInclusion_norm (p : Point) (k : Frequency) (w : W p k) :
    ‖stateInclusion p k w‖ ≤ max ‖inclusion p k‖ 1 * ‖w‖ := by
  let M : ℝ := max ‖inclusion p k‖ 1
  have one : 1 ≤ M := le_max_right _ _
  have positive : 0 ≤ M := le_trans (by norm_num) one
  have left : ‖inclusion p k (formVelocity p k w)‖ ≤ M * ‖formVelocity p k w‖ :=
    ((inclusion p k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have right : ‖formHeightEnergy p k w‖ ≤ M * ‖formHeightEnergy p k w‖ := by
    nlinarith [norm_nonneg (formHeightEnergy p k w)]
  have leftSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positive (norm_nonneg _))).2 left
  have rightSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positive (norm_nonneg _))).2 right
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positive (norm_nonneg _))).1
  rw [state_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy, mul_pow, form_norm_sq]
  nlinarith

theorem stateInclusion_opNorm (p : Point) (k : Frequency) :
    ‖stateInclusion p k‖ ≤ max ‖inclusion p k‖ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans (by norm_num) (le_max_right _ _))
    (stateInclusion_norm p k)

def pivot (p : Point) (k : Frequency) : X p k →L[ℝ] StrongDual ℝ (W p k) :=
  (InnerProductSpace.toDual ℝ (W p k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (stateInclusion p k).adjoint

theorem pivot_apply (p : Point) (k : Frequency) (x : X p k) (w : W p k) :
    pivot p k x w = inner ℝ x (stateInclusion p k w) := by
  change inner ℝ ((stateInclusion p k).adjoint x) w = _
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem pivot_norm_le (p : Point) (k : Frequency) (x : X p k) :
    ‖pivot p k x‖ ≤ ‖stateInclusion p k‖ * ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [pivot_apply]
  calc
    ‖inner ℝ x (stateInclusion p k w)‖ ≤ ‖x‖ * ‖stateInclusion p k w‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖stateInclusion p k‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((stateInclusion p k).le_opNorm w) (norm_nonneg _)
    _ = (‖stateInclusion p k‖ * ‖x‖) * ‖w‖ := by ring

theorem pivot_opNorm (p : Point) (k : Frequency) : ‖pivot p k‖ = ‖stateInclusion p k‖ := by
  calc
    ‖pivot p k‖ = ‖(stateInclusion p k).adjoint‖ :=
      (pivot p k).opNorm_ext _ (fun x => (InnerProductSpace.toDual ℝ (W p k)).norm_map _)
    _ = _ := LinearIsometryEquiv.norm_map _ _

theorem pivot_injective (p : Point) (k : Frequency) : Function.Injective (pivot p k) := by
  intro x y same
  have evaluations : (fun z : X p k => inner ℝ x z) = (fun z => inner ℝ y z) :=
    (stateInclusion_dense p k).equalizer (by fun_prop) (by fun_prop) (by
      funext w
      change inner ℝ x (stateInclusion p k w) = inner ℝ y (stateInclusion p k w)
      simpa only [pivot_apply] using congrArg (fun f : StrongDual ℝ (W p k) => f w) same)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, congrFun evaluations (x - y), sub_self]

theorem velocity_norm (p : Point) (k : Frequency) (x : X p k) : ‖velocity p k x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x false
theorem heightEnergy_norm (p : Point) (k : Frequency) (x : X p k) : ‖heightEnergy p k x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x true
theorem formVelocity_norm (p : Point) (k : Frequency) (w : W p k) : ‖formVelocity p k w‖ ≤ ‖w‖ :=
  PiLp.norm_apply_le w false
theorem formHeightEnergy_norm (p : Point) (k : Frequency) (w : W p k) : ‖formHeightEnergy p k w‖ ≤ ‖w‖ :=
  PiLp.norm_apply_le w true

def formPhysicalHeight (p : Point) (k : Frequency) : W p k →L[ℝ] PhaseVector :=
  (heightScale p k)⁻¹ • formHeightEnergy p k

theorem encodeForm_physicalHeight (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    formPhysicalHeight p k (encodeForm p k v eta) = eta := by
  change (heightScale p k)⁻¹ • (heightScale p k • eta) = eta
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p k).ne', one_smul]

theorem encodeForm_velocity (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    formVelocity p k (encodeForm p k v eta) = v := rfl

theorem encodeForm_heightEnergy (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    formHeightEnergy p k (encodeForm p k v eta) = heightScale p k • eta := rfl

theorem encodeForm_decode (p : Point) (k : Frequency) (w : W p k) :
    encodeForm p k (formVelocity p k w) (formPhysicalHeight p k w) = w := by
  apply form_ext p k
  · rfl
  · change heightScale p k • ((heightScale p k)⁻¹ • formHeightEnergy p k w) = formHeightEnergy p k w
    rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p k).ne', one_smul]

theorem encodeForm_inner (p : Point) (k : Frequency) (v w : V p k) (eta xi : PhaseVector) :
    inner ℝ (encodeForm p k v eta) (encodeForm p k w xi) =
      inner ℝ v w + restoringWeight p k * inner ℝ eta xi := by
  rw [form_inner]
  change inner ℝ v w + inner ℝ (heightScale p k • eta) (heightScale p k • xi) = _
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = inner ℝ v w + heightScale p k ^ 2 * inner ℝ eta xi := by ring
    _ = _ := by rw [heightScale_sq]

theorem encodeForm_norm_sq (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    ‖encodeForm p k v eta‖ ^ 2 = ‖v‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using encodeForm_inner p k v v eta eta

theorem stateInclusion_encodeForm (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    stateInclusion p k (encodeForm p k v eta) = encodeState p k (inclusion p k v) eta := by
  apply state_ext p k <;> rfl

def energyHeightInsert (p : Point) (k : Frequency) : PhaseVector →L[ℝ] X p k :=
  bundleState p k 0 (ContinuousLinearMap.id ℝ PhaseVector)

theorem energyHeightInsert_apply (p : Point) (k : Frequency) (z : PhaseVector) :
    energyHeightInsert p k z = energyState p k 0 z := by
  apply state_ext p k <;> rfl

theorem energyHeightInsert_norm (p : Point) (k : Frequency) (z : PhaseVector) :
    ‖energyHeightInsert p k z‖ = ‖z‖ := by
  have square : ‖energyHeightInsert p k z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [energyHeightInsert_apply, state_norm_sq]
    change ‖(0 : H p k)‖ ^ 2 + ‖z‖ ^ 2 = ‖z‖ ^ 2
    simp
  nlinarith [norm_nonneg (energyHeightInsert p k z), norm_nonneg z]

def physicalKinematicInsert (p : Point) (k : Frequency) : PhaseVector →L[ℝ] X p k :=
  heightScale p k • energyHeightInsert p k

theorem physicalKinematicInsert_apply (p : Point) (k : Frequency) (zeta : PhaseVector) :
    physicalKinematicInsert p k zeta = encodeState p k 0 zeta := by
  apply state_ext p k
  · change heightScale p k • (0 : H p k) = 0
    exact smul_zero _
  · rfl

theorem physicalKinematicInsert_norm (p : Point) (k : Frequency) (zeta : PhaseVector) :
    ‖physicalKinematicInsert p k zeta‖ = Real.sqrt (restoringWeight p k) * ‖zeta‖ := by
  change ‖heightScale p k • energyHeightInsert p k zeta‖ = heightScale p k * ‖zeta‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heightScale_pos p k), energyHeightInsert_norm]

def energyNormalTrace (p : Point) (k : Frequency) : H p k →L[ℝ] PhaseVector :=
  heightScale p k • normalTrace p k

theorem energyNormalTrace_apply (p : Point) (k : Frequency) (u : H p k) :
    energyNormalTrace p k u = heightScale p k • normalTrace p k u := rfl

theorem energyNormalTrace_opNorm (p : Point) (k : Frequency) :
    ‖energyNormalTrace p k‖ = heightScale p k * ‖normalTrace p k‖ := by
  rw [energyNormalTrace, norm_smul, Real.norm_eq_abs, abs_of_pos (heightScale_pos p k)]

theorem energyNormalTrace_bound (p : Point) (k : Frequency) (u : H p k) :
    ‖energyNormalTrace p k u‖ ≤ heightScale p k * ‖normalTrace p k‖ * ‖u‖ := by
  simpa only [energyNormalTrace_opNorm] using (energyNormalTrace p k).le_opNorm u

def coupling (p : Point) (k : Frequency) : X p k →L[ℝ] X p k :=
  bundleState p k (-((energyNormalTrace p k).adjoint.comp (heightEnergy p k)))
    ((energyNormalTrace p k).comp (velocity p k))

theorem coupling_velocity (p : Point) (k : Frequency) (x : X p k) :
    velocity p k (coupling p k x) = -(energyNormalTrace p k).adjoint (heightEnergy p k x) := rfl
theorem coupling_heightEnergy (p : Point) (k : Frequency) (x : X p k) :
    heightEnergy p k (coupling p k x) = energyNormalTrace p k (velocity p k x) := rfl

theorem coupling_physical_height (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    physicalHeight p k (coupling p k (encodeState p k u eta)) = normalTrace p k u := by
  change (heightScale p k)⁻¹ • (heightScale p k • normalTrace p k u) = normalTrace p k u
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p k).ne', one_smul]

theorem coupling_physical_restoring (p : Point) (k : Frequency) (u test : H p k) (eta : PhaseVector) :
    inner ℝ (velocity p k (coupling p k (encodeState p k u eta))) test =
      -(restoringWeight p k * inner ℝ eta (normalTrace p k test)) := by
  rw [coupling_velocity, encodeState_heightEnergy, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, energyNormalTrace_apply,
    real_inner_smul_left, inner_smul_right]
  calc
    _ = -(heightScale p k ^ 2 * inner ℝ eta (normalTrace p k test)) := by ring
    _ = _ := by rw [heightScale_sq]

theorem coupling_skew (p : Point) (k : Frequency) (x y : X p k) :
    inner ℝ (coupling p k x) y = -inner ℝ x (coupling p k y) := by
  rw [state_inner, state_inner, coupling_velocity, coupling_velocity,
    coupling_heightEnergy, coupling_heightEnergy, inner_neg_left, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

theorem coupling_inner_self (p : Point) (k : Frequency) (x : X p k) : inner ℝ (coupling p k x) x = 0 := by
  have skew := coupling_skew p k x x
  have comm := real_inner_comm x (coupling p k x)
  linarith

private def viscousPart (p : Point) (k : Frequency) : W p k →L[ℝ] W p k := bundleForm p k (formVelocity p k) 0

private def formRiesz (p : Point) (k : Frequency) : W p k →L[ℝ] StrongDual ℝ (W p k) :=
  (InnerProductSpace.toDual ℝ (W p k)).toContinuousLinearEquiv.toContinuousLinearMap

def coupledForm (p : Point) (k : Frequency) : W p k →L[ℝ] StrongDual ℝ (W p k) :=
  (formRiesz p k).comp (viscousPart p k) -
    (pivot p k).comp ((coupling p k).comp (stateInclusion p k))

theorem coupledForm_apply (p : Point) (k : Frequency) (z q : W p k) :
    coupledForm p k z q = inner ℝ (formVelocity p k z) (formVelocity p k q) +
      inner ℝ (formHeightEnergy p k z) (energyNormalTrace p k (inclusion p k (formVelocity p k q))) -
      inner ℝ (energyNormalTrace p k (inclusion p k (formVelocity p k z))) (formHeightEnergy p k q) := by
  change inner ℝ (viscousPart p k z) q - pivot p k (coupling p k (stateInclusion p k z)) q = _
  rw [pivot_apply, form_inner, state_inner, coupling_velocity, coupling_heightEnergy,
    stateInclusion_velocity, stateInclusion_velocity, stateInclusion_heightEnergy,
    stateInclusion_heightEnergy, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ (formVelocity p k z) (formVelocity p k q) + inner ℝ (0 : PhaseVector) (formHeightEnergy p k q) - _ = _
  rw [inner_zero_left]
  ring

theorem coupledForm_self (p : Point) (k : Frequency) (z : W p k) :
    coupledForm p k z z = ‖formVelocity p k z‖ ^ 2 := by
  rw [coupledForm_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (formHeightEnergy p k z) (energyNormalTrace p k (inclusion p k (formVelocity p k z)))]
  ring

theorem coupledForm_bound (p : Point) (k : Frequency) (z q : W p k) :
    |coupledForm p k z q| ≤ ‖coupledForm p k‖ * ‖z‖ * ‖q‖ := by
  calc
    _ ≤ ‖coupledForm p k z‖ * ‖q‖ := by
      simpa only [Real.norm_eq_abs] using (coupledForm p k z).le_opNorm q
    _ ≤ _ := mul_le_mul_of_nonneg_right ((coupledForm p k).le_opNorm z) (norm_nonneg q)

def shiftedForm (p : Point) (k : Frequency) : W p k →L[ℝ] StrongDual ℝ (W p k) :=
  coupledForm p k + (pivot p k).comp (stateInclusion p k)

theorem shiftedForm_self (p : Point) (k : Frequency) (z : W p k) :
    shiftedForm p k z z = ‖formVelocity p k z‖ ^ 2 + ‖stateInclusion p k z‖ ^ 2 := by
  change coupledForm p k z z + pivot p k (stateInclusion p k z) z = _
  rw [coupledForm_self, pivot_apply, real_inner_self_eq_norm_sq]

theorem shiftedForm_coercive (p : Point) (k : Frequency) (z : W p k) : ‖z‖ ^ 2 ≤ shiftedForm p k z z := by
  rw [shiftedForm_self, state_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy, form_norm_sq]
  nlinarith [sq_nonneg ‖inclusion p k (formVelocity p k z)‖]

theorem surface_only_form_self (p : Point) (k : Frequency) (z : PhaseVector) :
    coupledForm p k (energyForm p k 0 z) (energyForm p k 0 z) = 0 := by
  rw [coupledForm_self, formVelocity_energyForm, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

theorem coupledForm_not_coercive (p : Point) (k : Frequency) :
    ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p k, alpha * ‖w‖ ^ 2 ≤ coupledForm p k w w := by
  rintro ⟨alpha, positive, lowerBound⟩
  let z : PhaseVector := WithLp.toLp 2 ![1, 0]
  have size : ‖energyForm p k 0 z‖ ^ 2 = 1 := by
    rw [form_norm_sq, formVelocity_energyForm, formHeightEnergy_energyForm]
    rw [norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [z]
  have lower := lowerBound (energyForm p k 0 z)
  rw [surface_only_form_self, size, mul_one] at lower
  exact (not_le_of_gt positive) lower

def momentumInsert (p : Point) (k : Frequency) : StrongDual ℝ (V p k) →L[ℝ] StrongDual ℝ (W p k) :=
  (ContinuousLinearMap.compL ℝ (W p k) (V p k) ℝ).flip (formVelocity p k)

theorem momentumInsert_apply (p : Point) (k : Frequency) (r : StrongDual ℝ (V p k)) (w : W p k) :
    momentumInsert p k r w = r (formVelocity p k w) := rfl

theorem momentumInsert_norm_le (p : Point) (k : Frequency) (r : StrongDual ℝ (V p k)) :
    ‖momentumInsert p k r‖ ≤ ‖r‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r)
  intro w
  exact (r.le_opNorm (formVelocity p k w)).trans
    (mul_le_mul_of_nonneg_left (formVelocity_norm p k w) (norm_nonneg r))

/-- The unit-frequency state identification preserves both joint phase coordinates. -/
private def stateUnitLinear (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    X (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗ[ℝ] FreeSurfaceStateSpace.X p where
  toFun := fun x => FreeSurfaceStateSpace.energyState p
    (energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x)) (heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x)
  invFun := fun x => energyState (FreeSurfaceHilbert.toPositivePoint p) k
    ((energyUnit p k unit).symm (FreeSurfaceStateSpace.velocity p x)) (FreeSurfaceStateSpace.heightEnergy p x)
  left_inv := by
    intro x
    apply state_ext (FreeSurfaceHilbert.toPositivePoint p) k
    · exact (energyUnit p k unit).symm_apply_apply _
    · rfl
  right_inv := by
    intro x
    apply FreeSurfaceStateSpace.state_ext p
    · exact (energyUnit p k unit).apply_symm_apply _
    · rfl
  map_add' := by
    intro x y
    apply FreeSurfaceStateSpace.state_ext p
    · change energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k (x + y)) =
        energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x) + energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k y)
      rw [map_add, map_add]
    · exact (heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k).map_add x y
  map_smul' := by
    intro c x
    apply FreeSurfaceStateSpace.state_ext p
    · change energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k (c • x)) = c • energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x)
      rw [map_smul, map_smul]
    · exact (heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k).map_smul c x

private theorem stateUnitLinear_norm (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    ‖stateUnitLinear p k unit x‖ = ‖x‖ := by
  change ‖FreeSurfaceStateSpace.energyState p
    (energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x)) (heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x)‖ = ‖x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have square := FreeSurfaceStateSpace.state_norm_sq p
    (FreeSurfaceStateSpace.energyState p (energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x)) (heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x))
  rw [FreeSurfaceStateSpace.velocity_energyState, FreeSurfaceStateSpace.heightEnergy_energyState] at square
  calc
    _ = ‖energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x)‖ ^ 2 + ‖heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x‖ ^ 2 := square
    _ = ‖velocity (FreeSurfaceHilbert.toPositivePoint p) k x‖ ^ 2 + ‖heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x‖ ^ 2 :=
      congrArg (fun n : ℝ => n ^ 2 + ‖heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x‖ ^ 2) ((energyUnit p k unit).norm_map _)
    _ = _ := (state_norm_sq (FreeSurfaceHilbert.toPositivePoint p) k x).symm

def stateUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    X (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceStateSpace.X p where
  toLinearEquiv := stateUnitLinear p k unit
  norm_map' := stateUnitLinear_norm p k unit

private def formStateUnitLinear (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    W (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗ[ℝ] FreeSurfaceStateSpace.W p where
  toFun := fun w => FreeSurfaceStateSpace.energyForm p
    (formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)) (formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w)
  invFun := fun w => energyForm (FreeSurfaceHilbert.toPositivePoint p) k
    ((formUnit p k unit).symm (FreeSurfaceStateSpace.formVelocity p w)) (FreeSurfaceStateSpace.formHeightEnergy p w)
  left_inv := by
    intro w
    apply form_ext (FreeSurfaceHilbert.toPositivePoint p) k
    · exact (formUnit p k unit).symm_apply_apply _
    · rfl
  right_inv := by
    intro w
    apply FreeSurfaceStateSpace.form_ext p
    · exact (formUnit p k unit).apply_symm_apply _
    · rfl
  map_add' := by
    intro v w
    apply FreeSurfaceStateSpace.form_ext p
    · change formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k (v + w)) =
        formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k v) + formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)
      rw [map_add, map_add]
    · exact (formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k).map_add v w
  map_smul' := by
    intro c w
    apply FreeSurfaceStateSpace.form_ext p
    · change formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k (c • w)) = c • formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)
      rw [map_smul, map_smul]
    · exact (formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k).map_smul c w

private theorem formStateUnitLinear_norm (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    ‖formStateUnitLinear p k unit w‖ = ‖w‖ := by
  change ‖FreeSurfaceStateSpace.energyForm p
    (formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)) (formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w)‖ = ‖w‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have square := FreeSurfaceStateSpace.form_norm_sq p
    (FreeSurfaceStateSpace.energyForm p (formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)) (formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w))
  rw [FreeSurfaceStateSpace.formVelocity_energyForm, FreeSurfaceStateSpace.formHeightEnergy_energyForm] at square
  calc
    _ = ‖formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w)‖ ^ 2 + ‖formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w‖ ^ 2 := square
    _ = ‖formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w‖ ^ 2 + ‖formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w‖ ^ 2 :=
      congrArg (fun n : ℝ => n ^ 2 + ‖formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w‖ ^ 2) ((formUnit p k unit).norm_map _)
    _ = _ := (form_norm_sq (FreeSurfaceHilbert.toPositivePoint p) k w).symm

def formStateUnit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    W (FreeSurfaceHilbert.toPositivePoint p) k ≃ₗᵢ[ℝ] FreeSurfaceStateSpace.W p where
  toLinearEquiv := formStateUnitLinear p k unit
  norm_map' := formStateUnitLinear_norm p k unit

theorem stateUnit_velocity (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.velocity p (stateUnit p k unit x) = energyUnit p k unit (velocity (FreeSurfaceHilbert.toPositivePoint p) k x) :=
  FreeSurfaceStateSpace.velocity_energyState p _ _

theorem stateUnit_heightEnergy (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.heightEnergy p (stateUnit p k unit x) = heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x :=
  FreeSurfaceStateSpace.heightEnergy_energyState p _ _

theorem formStateUnit_velocity (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.formVelocity p (formStateUnit p k unit w) = formUnit p k unit (formVelocity (FreeSurfaceHilbert.toPositivePoint p) k w) :=
  FreeSurfaceStateSpace.formVelocity_energyForm p _ _

theorem formStateUnit_heightEnergy (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.formHeightEnergy p (formStateUnit p k unit w) = formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w :=
  FreeSurfaceStateSpace.formHeightEnergy_energyForm p _ _

theorem heightScale_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    heightScale (FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceStateSpace.heightScale p := by
  rw [heightScale, FreeSurfaceStateSpace.heightScale, restoringWeight_unit (FreeSurfaceHilbert.toPositivePoint p) k unit]
  rfl

theorem physicalHeight_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.physicalHeight p (stateUnit p k unit x) = physicalHeight (FreeSurfaceHilbert.toPositivePoint p) k x := by
  change (FreeSurfaceStateSpace.heightScale p)⁻¹ • FreeSurfaceStateSpace.heightEnergy p (stateUnit p k unit x) = _
  rw [stateUnit_heightEnergy p k unit x]
  exact congrArg (fun c : ℝ => c⁻¹ • heightEnergy (FreeSurfaceHilbert.toPositivePoint p) k x) (heightScale_unit p k unit).symm

theorem formPhysicalHeight_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.formPhysicalHeight p (formStateUnit p k unit w) = formPhysicalHeight (FreeSurfaceHilbert.toPositivePoint p) k w := by
  change (FreeSurfaceStateSpace.heightScale p)⁻¹ • FreeSurfaceStateSpace.formHeightEnergy p (formStateUnit p k unit w) = _
  rw [formStateUnit_heightEnergy p k unit w]
  exact congrArg (fun c : ℝ => c⁻¹ • formHeightEnergy (FreeSurfaceHilbert.toPositivePoint p) k w) (heightScale_unit p k unit).symm

theorem stateUnit_energyState (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (FreeSurfaceHilbert.toPositivePoint p) k) (z : PhaseVector) :
    stateUnit p k unit (energyState (FreeSurfaceHilbert.toPositivePoint p) k u z) = FreeSurfaceStateSpace.energyState p (energyUnit p k unit u) z := by
  apply FreeSurfaceStateSpace.state_ext p
  · simp only [stateUnit_velocity, velocity_energyState, FreeSurfaceStateSpace.velocity_energyState]
  · simp only [stateUnit_heightEnergy, heightEnergy_energyState, FreeSurfaceStateSpace.heightEnergy_energyState]

theorem formStateUnit_energyForm (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (v : V (FreeSurfaceHilbert.toPositivePoint p) k) (z : PhaseVector) :
    formStateUnit p k unit (energyForm (FreeSurfaceHilbert.toPositivePoint p) k v z) = FreeSurfaceStateSpace.energyForm p (formUnit p k unit v) z := by
  apply FreeSurfaceStateSpace.form_ext p
  · simp only [formStateUnit_velocity, formVelocity_energyForm, FreeSurfaceStateSpace.formVelocity_energyForm]
  · simp only [formStateUnit_heightEnergy, formHeightEnergy_energyForm, FreeSurfaceStateSpace.formHeightEnergy_energyForm]

theorem stateUnit_encodeState (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector) :
    stateUnit p k unit (encodeState (FreeSurfaceHilbert.toPositivePoint p) k u eta) = FreeSurfaceStateSpace.encodeState p (energyUnit p k unit u) eta := by
  rw [encodeState, stateUnit_energyState, heightScale_unit p k unit]
  rfl

theorem formStateUnit_encodeForm (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (v : V (FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector) :
    formStateUnit p k unit (encodeForm (FreeSurfaceHilbert.toPositivePoint p) k v eta) = FreeSurfaceStateSpace.encodeForm p (formUnit p k unit v) eta := by
  rw [encodeForm, formStateUnit_energyForm, heightScale_unit p k unit]
  rfl

theorem stateInclusion_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    stateUnit p k unit (stateInclusion (FreeSurfaceHilbert.toPositivePoint p) k w) = FreeSurfaceStateSpace.stateInclusion p (formStateUnit p k unit w) := by
  apply FreeSurfaceStateSpace.state_ext p
  · rw [stateUnit_velocity, stateInclusion_velocity, FreeSurfaceStateSpace.stateInclusion_velocity,
      formStateUnit_velocity, inclusion_unit]
  · rw [stateUnit_heightEnergy, stateInclusion_heightEnergy, FreeSurfaceStateSpace.stateInclusion_heightEnergy,
      formStateUnit_heightEnergy]

theorem energyNormalTrace_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : H (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.energyNormalTrace p (energyUnit p k unit u) = energyNormalTrace (FreeSurfaceHilbert.toPositivePoint p) k u := by
  rw [FreeSurfaceStateSpace.energyNormalTrace_apply, energyNormalTrace_apply,
    heightScale_unit p k unit, normalTrace_unit]

theorem energyNormalTrace_adjoint_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (z : PhaseVector) :
    energyUnit p k unit ((energyNormalTrace (FreeSurfaceHilbert.toPositivePoint p) k).adjoint z) =
      (FreeSurfaceStateSpace.energyNormalTrace p).adjoint z := by
  apply ext_inner_right ℝ
  intro test
  obtain ⟨u, rfl⟩ := (energyUnit p k unit).surjective test
  rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, energyNormalTrace_unit]

theorem coupling_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    stateUnit p k unit (coupling (FreeSurfaceHilbert.toPositivePoint p) k x) = FreeSurfaceStateSpace.coupling p (stateUnit p k unit x) := by
  apply FreeSurfaceStateSpace.state_ext p
  · rw [stateUnit_velocity, coupling_velocity, map_neg, energyNormalTrace_adjoint_unit,
      FreeSurfaceStateSpace.coupling_velocity, stateUnit_heightEnergy]
  · rw [stateUnit_heightEnergy, coupling_heightEnergy, FreeSurfaceStateSpace.coupling_heightEnergy,
      stateUnit_velocity, energyNormalTrace_unit]

theorem pivot_unit_eval (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.pivot p (stateUnit p k unit x) (formStateUnit p k unit w) = pivot (FreeSurfaceHilbert.toPositivePoint p) k x w := by
  rw [FreeSurfaceStateSpace.pivot_apply, ← stateInclusion_unit p k unit,
    LinearIsometryEquiv.inner_map_map, pivot_apply]

theorem coupledForm_unit_eval (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceStateSpace.coupledForm p (formStateUnit p k unit v) (formStateUnit p k unit w) =
      coupledForm (FreeSurfaceHilbert.toPositivePoint p) k v w := by
  rw [FreeSurfaceStateSpace.coupledForm_apply, coupledForm_apply, formStateUnit_velocity,
    formStateUnit_velocity, formStateUnit_heightEnergy, formStateUnit_heightEnergy,
    LinearIsometryEquiv.inner_map_map, ← inclusion_unit p k unit,
    ← inclusion_unit p k unit, energyNormalTrace_unit, energyNormalTrace_unit]

/-- Contravariant transport of an actual primary velocity-dual load. -/
def unitLoadPullback (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    StrongDual ℝ (FreeSurfaceHilbert.V p) →L[ℝ] StrongDual ℝ (V (FreeSurfaceHilbert.toPositivePoint p) k) :=
  (ContinuousLinearMap.compL ℝ (V (FreeSurfaceHilbert.toPositivePoint p) k) (FreeSurfaceHilbert.V p) ℝ).flip
    (formUnit p k unit).toContinuousLinearEquiv.toContinuousLinearMap

theorem unitLoadPullback_apply (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (v : V (FreeSurfaceHilbert.toPositivePoint p) k) :
    unitLoadPullback p k unit r v = r (formUnit p k unit v) := rfl

theorem unitLoadPullback_norm (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) : ‖unitLoadPullback p k unit r‖ = ‖r‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r)
    intro v
    change ‖r (formUnit p k unit v)‖ ≤ ‖r‖ * ‖v‖
    exact (r.le_opNorm _).trans_eq (congrArg (fun n : ℝ => ‖r‖ * n) ((formUnit p k unit).norm_map v))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    obtain ⟨w, rfl⟩ := (formUnit p k unit).surjective v
    simpa only [unitLoadPullback_apply, LinearIsometryEquiv.norm_map] using
      (unitLoadPullback p k unit r).le_opNorm w

/-- The form-dual transport is explicit; the two dual spaces are not identified. -/
def unitFormDualPullback (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) :
    StrongDual ℝ (FreeSurfaceStateSpace.W p) →L[ℝ] StrongDual ℝ (W (FreeSurfaceHilbert.toPositivePoint p) k) :=
  (ContinuousLinearMap.compL ℝ (W (FreeSurfaceHilbert.toPositivePoint p) k) (FreeSurfaceStateSpace.W p) ℝ).flip
    (formStateUnit p k unit).toContinuousLinearEquiv.toContinuousLinearMap

theorem unitFormDualPullback_apply (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceStateSpace.W p)) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    unitFormDualPullback p k unit r w = r (formStateUnit p k unit w) := rfl

theorem pivot_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) :
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.pivot p (stateUnit p k unit x)) = pivot (FreeSurfaceHilbert.toPositivePoint p) k x := by
  ext w
  exact pivot_unit_eval p k unit x w

theorem coupledForm_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.coupledForm p (formStateUnit p k unit w)) =
      coupledForm (FreeSurfaceHilbert.toPositivePoint p) k w := by
  ext v
  exact coupledForm_unit_eval p k unit w v

theorem momentumInsert_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    unitFormDualPullback p k unit (FreeSurfaceStateSpace.momentumInsert p r) =
      momentumInsert (FreeSurfaceHilbert.toPositivePoint p) k (unitLoadPullback p k unit r) := by
  ext w
  rw [unitFormDualPullback_apply, FreeSurfaceStateSpace.momentumInsert_apply,
    formStateUnit_velocity, momentumInsert_apply, unitLoadPullback_apply]

theorem physicalKinematicInsert_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (zeta : PhaseVector) :
    stateUnit p k unit (physicalKinematicInsert (FreeSurfaceHilbert.toPositivePoint p) k zeta) = FreeSurfaceStateSpace.physicalKinematicInsert p zeta := by
  rw [physicalKinematicInsert_apply, FreeSurfaceStateSpace.physicalKinematicInsert_apply,
    stateUnit_encodeState, map_zero]

end
end Navier.Semantics.FreeSurfaceModeStateSpace
