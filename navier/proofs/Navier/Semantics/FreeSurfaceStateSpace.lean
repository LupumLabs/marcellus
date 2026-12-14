import Navier.Semantics.FreeSurfaceHilbert
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Weighted primary state spaces and the algebra of the coupled weak form.

The surface coordinate stored in the Hilbert carrier is sqrt(kappa) times
physical height. No time chain rule or existence theorem is asserted here.
-/

namespace Navier.Semantics.FreeSurfaceStateSpace

open FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev StateComponent (p : Point) : Bool → Type
  | false => H p
  | true => PhaseVector

abbrev FormComponent (p : Point) : Bool → Type
  | false => V p
  | true => PhaseVector

instance stateComponentNormedAddCommGroup (p : Point) (b : Bool) :
    NormedAddCommGroup (StateComponent p b) := by
  cases b <;> infer_instance
instance stateComponentInnerProductSpace (p : Point) (b : Bool) :
    InnerProductSpace ℝ (StateComponent p b) := by
  cases b <;> infer_instance
instance stateComponentCompleteSpace (p : Point) (b : Bool) :
    CompleteSpace (StateComponent p b) := by
  cases b <;> infer_instance
instance formComponentNormedAddCommGroup (p : Point) (b : Bool) :
    NormedAddCommGroup (FormComponent p b) := by
  cases b <;> infer_instance
instance formComponentInnerProductSpace (p : Point) (b : Bool) :
    InnerProductSpace ℝ (FormComponent p b) := by
  cases b <;> infer_instance
instance formComponentCompleteSpace (p : Point) (b : Bool) :
    CompleteSpace (FormComponent p b) := by
  cases b <;> infer_instance

abbrev X (p : Point) := PiLp 2 (StateComponent p)
abbrev W (p : Point) := PiLp 2 (FormComponent p)

theorem X_complete (p : Point) : CompleteSpace (X p) := inferInstance
theorem W_complete (p : Point) : CompleteSpace (W p) := inferInstance

def velocity (p : Point) : X p →L[ℝ] H p := PiLp.proj 2 (StateComponent p) false
def heightEnergy (p : Point) : X p →L[ℝ] PhaseVector := PiLp.proj 2 (StateComponent p) true
def formVelocity (p : Point) : W p →L[ℝ] V p := PiLp.proj 2 (FormComponent p) false
def formHeightEnergy (p : Point) : W p →L[ℝ] PhaseVector := PiLp.proj 2 (FormComponent p) true

def heightScale (p : Point) : ℝ := Real.sqrt (kappa p.1)

theorem kappa_pos (p : Point) : 0 < kappa p.1 := by
  have bounds := (kappa_bounds p.2).1
  norm_num [lower] at bounds
  linarith

theorem heightScale_pos (p : Point) : 0 < heightScale p := Real.sqrt_pos.2 (kappa_pos p)

theorem heightScale_sq (p : Point) : heightScale p ^ 2 = kappa p.1 :=
  Real.sq_sqrt (kappa_pos p).le

def physicalHeight (p : Point) : X p →L[ℝ] PhaseVector := (heightScale p)⁻¹ • heightEnergy p

def energyState (p : Point) (u : H p) (z : PhaseVector) : X p :=
  WithLp.toLp 2 (fun | false => u | true => z)

def encodeState (p : Point) (u : H p) (eta : PhaseVector) : X p :=
  energyState p u (heightScale p • eta)

def energyForm (p : Point) (v : V p) (z : PhaseVector) : W p :=
  WithLp.toLp 2 (fun | false => v | true => z)

def encodeForm (p : Point) (v : V p) (eta : PhaseVector) : W p :=
  energyForm p v (heightScale p • eta)

theorem state_ext (p : Point) {x y : X p}
    (u : velocity p x = velocity p y) (z : heightEnergy p x = heightEnergy p y) : x = y := by
  apply PiLp.ext
  intro b
  cases b
  · exact u
  · exact z

theorem form_ext (p : Point) {x y : W p}
    (v : formVelocity p x = formVelocity p y)
    (z : formHeightEnergy p x = formHeightEnergy p y) : x = y := by
  apply PiLp.ext
  intro b
  cases b
  · exact v
  · exact z

theorem velocity_energyState (p : Point) (u : H p) (z : PhaseVector) :
    velocity p (energyState p u z) = u := rfl
theorem heightEnergy_energyState (p : Point) (u : H p) (z : PhaseVector) :
    heightEnergy p (energyState p u z) = z := rfl
theorem formVelocity_energyForm (p : Point) (v : V p) (z : PhaseVector) :
    formVelocity p (energyForm p v z) = v := rfl
theorem formHeightEnergy_energyForm (p : Point) (v : V p) (z : PhaseVector) :
    formHeightEnergy p (energyForm p v z) = z := rfl

theorem encodeState_velocity (p : Point) (u : H p) (eta : PhaseVector) :
    velocity p (encodeState p u eta) = u := rfl
theorem encodeState_heightEnergy (p : Point) (u : H p) (eta : PhaseVector) :
    heightEnergy p (encodeState p u eta) = heightScale p • eta := rfl
theorem encodeState_physicalHeight (p : Point) (u : H p) (eta : PhaseVector) :
    physicalHeight p (encodeState p u eta) = eta := by
  change (heightScale p)⁻¹ • (heightScale p • eta) = eta
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p).ne', one_smul]

theorem heightEnergy_physicalHeight (p : Point) (x : X p) :
    heightScale p • physicalHeight p x = heightEnergy p x := by
  change heightScale p • ((heightScale p)⁻¹ • heightEnergy p x) = heightEnergy p x
  rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p).ne', one_smul]

theorem encodeState_decode (p : Point) (x : X p) :
    encodeState p (velocity p x) (physicalHeight p x) = x := by
  apply state_ext p
  · rfl
  · exact heightEnergy_physicalHeight p x

theorem state_inner (p : Point) (x y : X p) :
    inner ℝ x y = inner ℝ (velocity p x) (velocity p y) +
      inner ℝ (heightEnergy p x) (heightEnergy p y) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  exact add_comm _ _

theorem state_norm_sq (p : Point) (x : X p) :
    ‖x‖ ^ 2 = ‖velocity p x‖ ^ 2 + ‖heightEnergy p x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using state_inner p x x

theorem form_inner (p : Point) (x y : W p) :
    inner ℝ x y = inner ℝ (formVelocity p x) (formVelocity p y) +
      inner ℝ (formHeightEnergy p x) (formHeightEnergy p y) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  exact add_comm _ _

theorem form_norm_sq (p : Point) (x : W p) :
    ‖x‖ ^ 2 = ‖formVelocity p x‖ ^ 2 + ‖formHeightEnergy p x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using form_inner p x x

theorem encodeState_inner (p : Point) (u v : H p) (eta xi : PhaseVector) :
    inner ℝ (encodeState p u eta) (encodeState p v xi) =
      inner ℝ u v + kappa p.1 * inner ℝ eta xi := by
  rw [state_inner]
  change inner ℝ u v + inner ℝ (heightScale p • eta) (heightScale p • xi) = _
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = inner ℝ u v + heightScale p ^ 2 * inner ℝ eta xi := by ring
    _ = _ := by rw [heightScale_sq]

theorem encodeState_norm_sq (p : Point) (u : H p) (eta : PhaseVector) :
    ‖encodeState p u eta‖ ^ 2 = ‖u‖ ^ 2 + kappa p.1 * ‖eta‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using encodeState_inner p u u eta eta

theorem physical_state_norm_sq (p : Point) (x : X p) :
    ‖x‖ ^ 2 = ‖velocity p x‖ ^ 2 + kappa p.1 * ‖physicalHeight p x‖ ^ 2 := by
  conv_lhs => rw [← encodeState_decode p x]
  exact encodeState_norm_sq p _ _

private def bundleState (p : Point) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E →L[ℝ] H p) (z : E →L[ℝ] PhaseVector) : E →L[ℝ] X p :=
  (PiLp.continuousLinearEquiv 2 ℝ (StateComponent p)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => u | true => z))

private def bundleForm (p : Point) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E →L[ℝ] V p) (z : E →L[ℝ] PhaseVector) : E →L[ℝ] W p :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => v | true => z))

def stateInclusion (p : Point) : W p →L[ℝ] X p :=
  bundleState p ((inclusion p).comp (formVelocity p)) (formHeightEnergy p)

theorem stateInclusion_velocity (p : Point) (w : W p) :
    velocity p (stateInclusion p w) = inclusion p (formVelocity p w) := rfl
theorem stateInclusion_heightEnergy (p : Point) (w : W p) :
    heightEnergy p (stateInclusion p w) = formHeightEnergy p w := rfl

theorem stateInclusion_injective (p : Point) : Function.Injective (stateInclusion p) := by
  intro x y same
  apply form_ext p
  · exact inclusion_injective p (congrArg (velocity p) same)
  · exact congrArg (heightEnergy p) same

theorem stateInclusion_dense (p : Point) : DenseRange (stateInclusion p) := by
  let f : (b : Bool) → FormComponent p b →L[ℝ] StateComponent p b :=
    fun | false => inclusion p | true => ContinuousLinearMap.id ℝ PhaseVector
  let domain := PiLp.continuousLinearEquiv 2 ℝ (FormComponent p)
  let codomain := PiLp.continuousLinearEquiv 2 ℝ (StateComponent p)
  have each : ∀ b, DenseRange (f b) := by
    intro b
    cases b
    · exact inclusion_dense p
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

theorem stateInclusion_not_surjective (p : Point) :
    ¬Function.Surjective (stateInclusion p) := by
  intro onto
  apply inclusion_not_surjective p
  intro u
  obtain ⟨w, same⟩ := onto (energyState p u 0)
  exact ⟨formVelocity p w, congrArg (velocity p) same⟩

theorem stateInclusion_norm (p : Point) (w : W p) : ‖stateInclusion p w‖ ≤ ‖w‖ := by
  have square := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (inclusion_norm p (formVelocity p w))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [state_norm_sq, form_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy]
  linarith

def pivot (p : Point) : X p →L[ℝ] StrongDual ℝ (W p) :=
  (InnerProductSpace.toDual ℝ (W p)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (stateInclusion p).adjoint

theorem pivot_apply (p : Point) (x : X p) (w : W p) :
    pivot p x w = inner ℝ x (stateInclusion p w) := by
  change inner ℝ ((stateInclusion p).adjoint x) w = _
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem pivot_norm_le (p : Point) (x : X p) : ‖pivot p x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro w
  rw [pivot_apply]
  exact (norm_inner_le_norm x (stateInclusion p w)).trans
    (mul_le_mul_of_nonneg_left (stateInclusion_norm p w) (norm_nonneg x))

theorem pivot_injective (p : Point) : Function.Injective (pivot p) := by
  intro x y same
  have evaluations : (fun z : X p => inner ℝ x z) = (fun z => inner ℝ y z) :=
    (stateInclusion_dense p).equalizer (by fun_prop) (by fun_prop) (by
      funext w
      change inner ℝ x (stateInclusion p w) = inner ℝ y (stateInclusion p w)
      simpa only [pivot_apply] using congrArg (fun f : StrongDual ℝ (W p) => f w) same)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, congrFun evaluations (x - y), sub_self]

theorem velocity_norm (p : Point) (x : X p) : ‖velocity p x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x false
theorem heightEnergy_norm (p : Point) (x : X p) : ‖heightEnergy p x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x true
theorem formVelocity_norm (p : Point) (w : W p) : ‖formVelocity p w‖ ≤ ‖w‖ :=
  PiLp.norm_apply_le w false
theorem formHeightEnergy_norm (p : Point) (w : W p) : ‖formHeightEnergy p w‖ ≤ ‖w‖ :=
  PiLp.norm_apply_le w true

def formPhysicalHeight (p : Point) : W p →L[ℝ] PhaseVector :=
  (heightScale p)⁻¹ • formHeightEnergy p

theorem encodeForm_physicalHeight (p : Point) (v : V p) (eta : PhaseVector) :
    formPhysicalHeight p (encodeForm p v eta) = eta := by
  change (heightScale p)⁻¹ • (heightScale p • eta) = eta
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p).ne', one_smul]

theorem encodeForm_velocity (p : Point) (v : V p) (eta : PhaseVector) :
    formVelocity p (encodeForm p v eta) = v := rfl

theorem encodeForm_heightEnergy (p : Point) (v : V p) (eta : PhaseVector) :
    formHeightEnergy p (encodeForm p v eta) = heightScale p • eta := rfl

theorem encodeForm_decode (p : Point) (w : W p) :
    encodeForm p (formVelocity p w) (formPhysicalHeight p w) = w := by
  apply form_ext p
  · rfl
  · change heightScale p • ((heightScale p)⁻¹ • formHeightEnergy p w) = formHeightEnergy p w
    rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p).ne', one_smul]

theorem encodeForm_inner (p : Point) (v w : V p) (eta xi : PhaseVector) :
    inner ℝ (encodeForm p v eta) (encodeForm p w xi) =
      inner ℝ v w + kappa p.1 * inner ℝ eta xi := by
  rw [form_inner]
  change inner ℝ v w + inner ℝ (heightScale p • eta) (heightScale p • xi) = _
  rw [real_inner_smul_left, inner_smul_right]
  calc
    _ = inner ℝ v w + heightScale p ^ 2 * inner ℝ eta xi := by ring
    _ = _ := by rw [heightScale_sq]

theorem encodeForm_norm_sq (p : Point) (v : V p) (eta : PhaseVector) :
    ‖encodeForm p v eta‖ ^ 2 = ‖v‖ ^ 2 + kappa p.1 * ‖eta‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using encodeForm_inner p v v eta eta

theorem stateInclusion_encodeForm (p : Point) (v : V p) (eta : PhaseVector) :
    stateInclusion p (encodeForm p v eta) = encodeState p (inclusion p v) eta := by
  apply state_ext p <;> rfl

def energyHeightInsert (p : Point) : PhaseVector →L[ℝ] X p :=
  bundleState p 0 (ContinuousLinearMap.id ℝ PhaseVector)

theorem energyHeightInsert_apply (p : Point) (z : PhaseVector) :
    energyHeightInsert p z = energyState p 0 z := by
  apply state_ext p <;> rfl

theorem energyHeightInsert_norm (p : Point) (z : PhaseVector) :
    ‖energyHeightInsert p z‖ = ‖z‖ := by
  have square : ‖energyHeightInsert p z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [energyHeightInsert_apply, state_norm_sq]
    change ‖(0 : H p)‖ ^ 2 + ‖z‖ ^ 2 = ‖z‖ ^ 2
    simp
  nlinarith [norm_nonneg (energyHeightInsert p z), norm_nonneg z]

def physicalKinematicInsert (p : Point) : PhaseVector →L[ℝ] X p :=
  heightScale p • energyHeightInsert p

theorem physicalKinematicInsert_apply (p : Point) (zeta : PhaseVector) :
    physicalKinematicInsert p zeta = encodeState p 0 zeta := by
  apply state_ext p
  · change heightScale p • (0 : H p) = 0
    exact smul_zero _
  · rfl

theorem physicalKinematicInsert_norm (p : Point) (zeta : PhaseVector) :
    ‖physicalKinematicInsert p zeta‖ = Real.sqrt (kappa p.1) * ‖zeta‖ := by
  change ‖heightScale p • energyHeightInsert p zeta‖ = heightScale p * ‖zeta‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heightScale_pos p), energyHeightInsert_norm]

def energyNormalTrace (p : Point) : H p →L[ℝ] PhaseVector :=
  heightScale p • normalTrace p

theorem energyNormalTrace_apply (p : Point) (u : H p) :
    energyNormalTrace p u = heightScale p • normalTrace p u := rfl

theorem energyNormalTrace_bound (p : Point) (u : H p) :
    ‖energyNormalTrace p u‖ ^ 2 ≤ (kappa p.1 * (p.1.depth / p.1.density)) * ‖u‖ ^ 2 := by
  rw [energyNormalTrace_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (heightScale_pos p), mul_pow, heightScale_sq]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (normalTrace_bound p u) (kappa_pos p).le

def coupling (p : Point) : X p →L[ℝ] X p :=
  bundleState p (-((energyNormalTrace p).adjoint.comp (heightEnergy p)))
    ((energyNormalTrace p).comp (velocity p))

theorem coupling_velocity (p : Point) (x : X p) :
    velocity p (coupling p x) = -(energyNormalTrace p).adjoint (heightEnergy p x) := rfl
theorem coupling_heightEnergy (p : Point) (x : X p) :
    heightEnergy p (coupling p x) = energyNormalTrace p (velocity p x) := rfl

theorem coupling_physical_height (p : Point) (u : H p) (eta : PhaseVector) :
    physicalHeight p (coupling p (encodeState p u eta)) = normalTrace p u := by
  change (heightScale p)⁻¹ • (heightScale p • normalTrace p u) = normalTrace p u
  rw [smul_smul, inv_mul_cancel₀ (heightScale_pos p).ne', one_smul]

theorem coupling_physical_restoring (p : Point) (u test : H p) (eta : PhaseVector) :
    inner ℝ (velocity p (coupling p (encodeState p u eta))) test =
      -(kappa p.1 * inner ℝ eta (normalTrace p test)) := by
  rw [coupling_velocity, encodeState_heightEnergy, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, energyNormalTrace_apply,
    real_inner_smul_left, inner_smul_right]
  calc
    _ = -(heightScale p ^ 2 * inner ℝ eta (normalTrace p test)) := by ring
    _ = _ := by rw [heightScale_sq]

theorem coupling_skew (p : Point) (x y : X p) :
    inner ℝ (coupling p x) y = -inner ℝ x (coupling p y) := by
  rw [state_inner, state_inner, coupling_velocity, coupling_velocity,
    coupling_heightEnergy, coupling_heightEnergy, inner_neg_left, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

theorem coupling_inner_self (p : Point) (x : X p) : inner ℝ (coupling p x) x = 0 := by
  have skew := coupling_skew p x x
  have comm := real_inner_comm x (coupling p x)
  linarith

private def viscousPart (p : Point) : W p →L[ℝ] W p := bundleForm p (formVelocity p) 0

private def formRiesz (p : Point) : W p →L[ℝ] StrongDual ℝ (W p) :=
  (InnerProductSpace.toDual ℝ (W p)).toContinuousLinearEquiv.toContinuousLinearMap

def coupledForm (p : Point) : W p →L[ℝ] StrongDual ℝ (W p) :=
  (formRiesz p).comp (viscousPart p) -
    (pivot p).comp ((coupling p).comp (stateInclusion p))

theorem coupledForm_apply (p : Point) (z q : W p) :
    coupledForm p z q = inner ℝ (formVelocity p z) (formVelocity p q) +
      inner ℝ (formHeightEnergy p z) (energyNormalTrace p (inclusion p (formVelocity p q))) -
      inner ℝ (energyNormalTrace p (inclusion p (formVelocity p z))) (formHeightEnergy p q) := by
  change inner ℝ (viscousPart p z) q - pivot p (coupling p (stateInclusion p z)) q = _
  rw [pivot_apply, form_inner, state_inner, coupling_velocity, coupling_heightEnergy,
    stateInclusion_velocity, stateInclusion_velocity, stateInclusion_heightEnergy,
    stateInclusion_heightEnergy, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ (formVelocity p z) (formVelocity p q) + inner ℝ (0 : PhaseVector) (formHeightEnergy p q) - _ = _
  rw [inner_zero_left]
  ring

theorem coupledForm_self (p : Point) (z : W p) :
    coupledForm p z z = ‖formVelocity p z‖ ^ 2 := by
  rw [coupledForm_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (formHeightEnergy p z) (energyNormalTrace p (inclusion p (formVelocity p z)))]
  ring

theorem coupledForm_bound (p : Point) (z q : W p) :
    |coupledForm p z q| ≤ ‖coupledForm p‖ * ‖z‖ * ‖q‖ := by
  calc
    _ ≤ ‖coupledForm p z‖ * ‖q‖ := by
      simpa only [Real.norm_eq_abs] using (coupledForm p z).le_opNorm q
    _ ≤ _ := mul_le_mul_of_nonneg_right ((coupledForm p).le_opNorm z) (norm_nonneg q)

def shiftedForm (p : Point) : W p →L[ℝ] StrongDual ℝ (W p) :=
  coupledForm p + (pivot p).comp (stateInclusion p)

theorem shiftedForm_self (p : Point) (z : W p) :
    shiftedForm p z z = ‖formVelocity p z‖ ^ 2 + ‖stateInclusion p z‖ ^ 2 := by
  change coupledForm p z z + pivot p (stateInclusion p z) z = _
  rw [coupledForm_self, pivot_apply, real_inner_self_eq_norm_sq]

theorem shiftedForm_coercive (p : Point) (z : W p) : ‖z‖ ^ 2 ≤ shiftedForm p z z := by
  rw [shiftedForm_self, state_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy, form_norm_sq]
  nlinarith [sq_nonneg ‖inclusion p (formVelocity p z)‖]

theorem surface_only_form_self (p : Point) (z : PhaseVector) :
    coupledForm p (energyForm p 0 z) (energyForm p 0 z) = 0 := by
  rw [coupledForm_self, formVelocity_energyForm, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

theorem coupledForm_not_coercive (p : Point) :
    ¬∃ alpha : ℝ, 0 < alpha ∧ ∀ w : W p, alpha * ‖w‖ ^ 2 ≤ coupledForm p w w := by
  rintro ⟨alpha, positive, lowerBound⟩
  let z : PhaseVector := WithLp.toLp 2 ![1, 0]
  have size : ‖energyForm p 0 z‖ ^ 2 = 1 := by
    rw [form_norm_sq, formVelocity_energyForm, formHeightEnergy_energyForm]
    rw [norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [z]
  have lower := lowerBound (energyForm p 0 z)
  rw [surface_only_form_self, size, mul_one] at lower
  exact (not_le_of_gt positive) lower

def momentumInsert (p : Point) : StrongDual ℝ (V p) →L[ℝ] StrongDual ℝ (W p) :=
  (ContinuousLinearMap.compL ℝ (W p) (V p) ℝ).flip (formVelocity p)

theorem momentumInsert_apply (p : Point) (r : StrongDual ℝ (V p)) (w : W p) :
    momentumInsert p r w = r (formVelocity p w) := rfl

theorem momentumInsert_norm_le (p : Point) (r : StrongDual ℝ (V p)) :
    ‖momentumInsert p r‖ ≤ ‖r‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r)
  intro w
  exact (r.le_opNorm (formVelocity p w)).trans
    (mul_le_mul_of_nonneg_left (formVelocity_norm p w) (norm_nonneg r))

theorem equation_pairing_identity (p : Point) (v : V p) (z zd : PhaseVector)
    (g r : StrongDual ℝ (V p))
    (momentum : ∀ phi, g phi + inner ℝ v phi +
      inner ℝ z (energyNormalTrace p (inclusion p phi)) = r phi)
    (kinematic : zd = energyNormalTrace p (inclusion p v)) :
    g v + inner ℝ zd z = -‖v‖ ^ 2 + r v := by
  have balance := momentum v
  rw [real_inner_self_eq_norm_sq] at balance
  rw [kinematic, real_inner_comm]
  linarith

theorem completed_square_pairing_bound (p : Point) (v : V p) (z zd : PhaseVector)
    (g r : StrongDual ℝ (V p))
    (momentum : ∀ phi, g phi + inner ℝ v phi +
      inner ℝ z (energyNormalTrace p (inclusion p phi)) = r phi)
    (kinematic : zd = energyNormalTrace p (inclusion p v)) :
    g v + inner ℝ zd z ≤ ‖r‖ ^ 2 / 4 := by
  rw [equation_pairing_identity p v z zd g r momentum kinematic]
  have size : r v ≤ ‖r‖ * ‖v‖ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using r.le_opNorm v)
  nlinarith [sq_nonneg (‖v‖ - ‖r‖ / 2)]

theorem same_reference_jump (p : Point) (reference before after : X p) :
    (reference - after) - (reference - before) = -(after - before) := by abel

theorem same_reference_encoded_jump (p : Point) (reference : X p)
    (before after : H p) (etaBefore etaAfter : PhaseVector) :
    (reference - encodeState p after etaAfter) -
      (reference - encodeState p before etaBefore) =
        -encodeState p (after - before) (etaAfter - etaBefore) := by
  rw [same_reference_jump]
  congr 1
  apply state_ext p
  · rw [map_sub, encodeState_velocity, encodeState_velocity, encodeState_velocity]
  · rw [map_sub, encodeState_heightEnergy, encodeState_heightEnergy, encodeState_heightEnergy,
      smul_sub]

end
end Navier.Semantics.FreeSurfaceStateSpace
