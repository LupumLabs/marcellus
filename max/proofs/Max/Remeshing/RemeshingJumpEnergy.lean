import Max.BackwardEuler.VariableStepDefect

/-! # Synchronized energy across a rectangular remeshing jump

On a product state space, the physical transfer deficits split into their electric and magnetic
forms. At a common step label, primal curl commutation subtracts the magnetic loss on source
curls from the electric part of the modified transfer slack.
-/

namespace Max.RemeshingJumpEnergy

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StaggeredLeapfrog (stiffness_apply)
open VariableStepLeapfrog (Step energy energy_step magneticHalf physicalEnergy)

variable {K V V' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The source form minus the pullback of the destination form. -/
def transferDeficit (source : BilinForm K V) (dest : BilinForm K V') (J : V →ₗ[K] V') :
    BilinForm K V :=
  source - dest.comp J J

theorem transferDeficit_apply (source : BilinForm K V) (dest : BilinForm K V') (J : V →ₗ[K] V')
    (v w : V) : transferDeficit source dest J v w = source v w - dest (J v) (J w) := by
  simp only [transferDeficit, LinearMap.sub_apply, BilinForm.comp_apply]

variable {E B E' B' : Type*}
  [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]
  [AddCommGroup E'] [Module K E'] [AddCommGroup B'] [Module K B']
  {mass : BilinForm K E} {magnetic : BilinForm K B} {curl : E →ₗ[K] B}
  {mass' : BilinForm K E'} {magnetic' : BilinForm K B'} {curl' : E' →ₗ[K] B'}
  {J_E : E →ₗ[K] E'} {J_B : B →ₗ[K] B'} {τ : K}

theorem physicalEnergy_sub_transfer (x : E × B) :
    physicalEnergy mass magnetic x - physicalEnergy mass' magnetic' ((J_E.prodMap J_B) x) =
      transferDeficit mass mass' J_E x.1 x.1 + transferDeficit magnetic magnetic' J_B x.2 x.2 := by
  simp only [physicalEnergy, LinearMap.prodMap_apply, transferDeficit_apply]
  ring

/-- The exact common-step slack uses primal curl commutation and the two physical deficits. -/
theorem energy_sub_transfer (commutes : curl' ∘ₗ J_E = J_B ∘ₗ curl) (x : E × B) :
    energy mass magnetic curl τ x - energy mass' magnetic' curl' τ ((J_E.prodMap J_B) x) =
      transferDeficit mass mass' J_E x.1 x.1 + transferDeficit magnetic magnetic' J_B x.2 x.2 -
        (τ / 2) ^ 2 * transferDeficit magnetic magnetic' J_B (curl x.1) (curl x.1) := by
  have curlCommutes : curl' (J_E x.1) = J_B (curl x.1) := LinearMap.congr_fun commutes x.1
  simp only [energy, physicalEnergy, stiffness_apply, LinearMap.prodMap_apply,
    transferDeficit_apply, curlCommutes]
  ring

/-- For an onto, energy-preserving update, testing the combined edge is equivalent to testing
the jump on all source states. -/
theorem combined_energy_le_iff_transfer [Preorder K] {S : E × B → E × B}
    (conserves : ∀ x, energy mass magnetic curl τ (S x) = energy mass magnetic curl τ x)
    (onto : Function.Surjective S) :
    (∀ x, energy mass' magnetic' curl' τ ((J_E.prodMap J_B) (S x)) ≤
      energy mass magnetic curl τ x) ↔
    (∀ x, energy mass' magnetic' curl' τ ((J_E.prodMap J_B) x) ≤
      energy mass magnetic curl τ x) := by
  constructor
  · intro combined y
    obtain ⟨x, rfl⟩ := onto y
    rw [conserves x]
    exact combined x
  · intro jump x
    rw [← conserves x]
    exact jump (S x)

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- On the full electric/magnetic product, the modified transfer comparison is equivalent to
nonnegative magnetic slack and electric slack covering the removed curl penalty. -/
theorem energy_transfer_le_iff (commutes : curl' ∘ₗ J_E = J_B ∘ₗ curl) :
    (∀ x, energy mass' magnetic' curl' τ ((J_E.prodMap J_B) x) ≤ energy mass magnetic curl τ x) ↔
      (∀ e, (τ / 2) ^ 2 * transferDeficit magnetic magnetic' J_B (curl e) (curl e) ≤
        transferDeficit mass mass' J_E e e) ∧
      (∀ b, 0 ≤ transferDeficit magnetic magnetic' J_B b b) := by
  constructor
  · intro jump
    constructor
    · intro e
      have slack := sub_nonneg.mpr (jump (e, 0))
      rw [energy_sub_transfer commutes] at slack
      apply sub_nonneg.mp
      simpa [transferDeficit_apply] using slack
    · intro b
      have slack := sub_nonneg.mpr (jump (0, b))
      rw [energy_sub_transfer commutes] at slack
      simpa [transferDeficit_apply] using slack
  · rintro ⟨electric, magneticLoss⟩ x
    apply sub_nonneg.mp
    rw [energy_sub_transfer commutes]
    linarith only [electric x.1, magneticLoss x.2]

/-- Physical nonincrease gives modified nonincrease if the magnetic transfer preserves mass on
the source curl images. A magnetic isometry satisfies this preservation condition. -/
theorem energy_transfer_le_of_physical_of_no_curl_loss (commutes : curl' ∘ₗ J_E = J_B ∘ₗ curl)
    (physical : ∀ x, physicalEnergy mass' magnetic' ((J_E.prodMap J_B) x) ≤
      physicalEnergy mass magnetic x)
    (noCurlLoss : ∀ e, transferDeficit magnetic magnetic' J_B (curl e) (curl e) = 0) (x : E × B) :
    energy mass' magnetic' curl' τ ((J_E.prodMap J_B) x) ≤ energy mass magnetic curl τ x := by
  apply sub_nonneg.mp
  rw [energy_sub_transfer commutes, noCurlLoss x.1, mul_zero, sub_zero,
    ← physicalEnergy_sub_transfer]
  exact sub_nonneg.mpr (physical x)

/-- Apply the exact transfer criterion after the actual homogeneous synchronized interval. -/
theorem combined_energy_le_iff {S : E × B → E × B}
    (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    (step : ∀ x, Step mass magnetic curl τ x (S x) 0) (onto : Function.Surjective S)
    (commutes : curl' ∘ₗ J_E = J_B ∘ₗ curl) :
    (∀ x, energy mass' magnetic' curl' τ ((J_E.prodMap J_B) (S x)) ≤
      energy mass magnetic curl τ x) ↔
      (∀ e, (τ / 2) ^ 2 * transferDeficit magnetic magnetic' J_B (curl e) (curl e) ≤
        transferDeficit mass mass' J_E e e) ∧
      (∀ b, 0 ≤ transferDeficit magnetic magnetic' J_B b b) := by
  have conserves (x : E × B) : energy mass magnetic curl τ (S x) = energy mass magnetic curl τ x :=
    sub_eq_zero.mp (by simpa only [LinearMap.zero_apply] using energy_step massSymm magneticSymm (step x))
  exact (combined_energy_le_iff_transfer conserves onto).trans (energy_transfer_le_iff commutes)

end Ordered

/-- The signed error at the destination is the submitted transfer residual plus the transported
coupled stage defect. The exact source step starts at the submitted starting state. -/
theorem arrival_defect_eq {state exactNext : E × B} {load : Dual K E}
    (step : Step mass magnetic curl τ state exactNext load) (solve : Dual K E → E)
    (solves : Function.LeftInverse solve mass) (submitted : E × B) (half : B) (arrival : E' × B') :
    let r := VariableStepDefect.residuals mass magnetic curl τ state submitted half load
    let electric := solve (r.coupledAmpere magnetic curl τ)
    let t := arrival - (J_E.prodMap J_B) submitted
    arrival - (J_E.prodMap J_B) exactNext =
      t + (J_E.prodMap J_B) (electric, r.netKick - (τ / 2) • curl electric) := by
  intro r electric t
  have defect : submitted - exactNext =
      (electric, r.netKick - (τ / 2) • curl electric) :=
    VariableStepDefect.state_defect_eq step solve solves submitted half
  change _ = (arrival - (J_E.prodMap J_B) submitted) + _
  rw [← defect, map_sub]
  abel

private theorem step_electric_eq {state next : E × B} {adjoint : B →ₗ[K] E}
    (adjointPair : LinearMap.IsAdjointPair magnetic mass adjoint curl)
    (massInjective : Function.Injective mass) (step : Step mass magnetic curl τ state next 0) :
    next.1 = state.1 + τ • adjoint (magneticHalf curl τ state) := by
  have electric : next.1 - state.1 = τ • adjoint (magneticHalf curl τ state) := by
    apply massInjective
    ext w
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, adjointPair (magneticHalf curl τ state) w]
    simpa only [LinearMap.zero_apply, add_zero] using step.ampere w
  rw [← electric]
  abel

/-- Primal and mass-adjoint curl commutation intertwine the actual homogeneous steps
at a common label. Electric mass injectivity at both meshes determines the drift. -/
theorem step_intertwines_transfer
    {adjoint : B →ₗ[K] E} {adjoint' : B' →ₗ[K] E'}
    (adjointPair : LinearMap.IsAdjointPair magnetic mass adjoint curl)
    (adjointPair' : LinearMap.IsAdjointPair magnetic' mass' adjoint' curl')
    (massInjective : Function.Injective mass) (massInjective' : Function.Injective mass')
    (commutes : curl' ∘ₗ J_E = J_B ∘ₗ curl)
    (adjointCommutes : adjoint' ∘ₗ J_B = J_E ∘ₗ adjoint)
    {S : E × B → E × B} {S' : E' × B' → E' × B'}
    (step : ∀ x, Step mass magnetic curl τ x (S x) 0)
    (step' : ∀ y, Step mass' magnetic' curl' τ y (S' y) 0) :
    S' ∘ (J_E.prodMap J_B) = (J_E.prodMap J_B) ∘ S := by
  funext x
  have curlCommutes (e : E) : curl' (J_E e) = J_B (curl e) := LinearMap.congr_fun commutes e
  have driftCommutes (b : B) : adjoint' (J_B b) = J_E (adjoint b) :=
    LinearMap.congr_fun adjointCommutes b
  have half : magneticHalf curl' τ ((J_E.prodMap J_B) x) = J_B (magneticHalf curl τ x) := by
    simp only [magneticHalf, LinearMap.prodMap_apply, curlCommutes, map_sub, map_smul]
  have sourceStep := step x
  have destStep := step' ((J_E.prodMap J_B) x)
  have electric : (S' ((J_E.prodMap J_B) x)).1 = J_E (S x).1 := by
    rw [step_electric_eq adjointPair' massInjective' destStep,
      step_electric_eq adjointPair massInjective sourceStep, half, driftCommutes]
    simp only [LinearMap.prodMap_apply, map_add, map_smul]
  refine Prod.ext electric ?_
  change (S' ((J_E.prodMap J_B) x)).2 = J_B (S x).2
  rw [destStep.faraday, sourceStep.faraday, half, electric, curlCommutes, map_sub, map_smul]

end Max.RemeshingJumpEnergy

/-- info: 'Max.RemeshingJumpEnergy.physicalEnergy_sub_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.physicalEnergy_sub_transfer

/-- info: 'Max.RemeshingJumpEnergy.energy_sub_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.energy_sub_transfer

/-- info: 'Max.RemeshingJumpEnergy.combined_energy_le_iff_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.combined_energy_le_iff_transfer

/-- info: 'Max.RemeshingJumpEnergy.energy_transfer_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.energy_transfer_le_iff

/-- info: 'Max.RemeshingJumpEnergy.energy_transfer_le_of_physical_of_no_curl_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.energy_transfer_le_of_physical_of_no_curl_loss

/-- info: 'Max.RemeshingJumpEnergy.combined_energy_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.combined_energy_le_iff

/-- info: 'Max.RemeshingJumpEnergy.arrival_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.arrival_defect_eq

/-- info: 'Max.RemeshingJumpEnergy.step_intertwines_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJumpEnergy.step_intertwines_transfer
