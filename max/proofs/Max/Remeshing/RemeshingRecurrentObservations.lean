import Max.Remeshing.RemeshingRecurrentObservationsSaturation

/-! # Future-kernel exclusion from a recurrent Maxwell observation anchor

Block transfers preserve magnetic rows and commute with primal curl. On a
return-connected menu, exact physical Riesz equations give closed dynamics
on flux and circulation. A complete anchor also identifies the invisible
fixed sections to which the stationary physical pairing applies.
-/

namespace Max.RemeshingRecurrentObservations

set_option autoImplicit false

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (PhysicalMenu Stationary futureKernels)
open RemeshingPhaseCertificate (propagate)
open VariableStepLeapfrog (Step magneticHalf physicalEnergy)

section SynchronizedStep

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private theorem eq_of_metric_pairing {H : BilinForm ℝ X} (metric : IsMetric H)
    {x y : X} (pairs : ∀ z, H x z = H y z) : x = y := by
  by_contra different
  have positive := metric.pos (x - y) (sub_ne_zero.mpr different)
  rw [BilinForm.sub_left, pairs, sub_self] at positive
  exact (lt_irrefl 0) positive

/-- A magnetic half kick, electric drift, and second magnetic half kick. The three shears
are invertible for every real step size and for arbitrary linear coupling maps. -/
noncomputable def synchronizedShear (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] X) (τ : ℝ) :
    (X × Y) ≃ₗ[ℝ] (X × Y) :=
  let kick := (LinearEquiv.refl ℝ X).skewProd (LinearEquiv.refl ℝ Y) (-(τ / 2) • C)
  let drift := (LinearEquiv.prodComm ℝ X Y).trans
    (((LinearEquiv.refl ℝ Y).skewProd (LinearEquiv.refl ℝ X) (τ • D)).trans
      (LinearEquiv.prodComm ℝ Y X))
  (kick.trans drift).trans kick

theorem synchronizedShear_apply (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] X) (τ : ℝ) (x : X × Y) :
    synchronizedShear C D τ x =
      let bHalf := magneticHalf C τ x
      let eNext := x.1 + τ • D bHalf
      (eNext, bHalf - (τ / 2) • C eNext) := by
  simp [synchronizedShear, magneticHalf, sub_eq_add_neg]

variable {M : BilinForm ℝ X} {N : BilinForm ℝ Y} {C : X →ₗ[ℝ] Y} {D : Y →ₗ[ℝ] X}
variable {τ : ℝ} {x y : X × Y}

/-- The registered unloaded equations determine the three shears when `D` satisfies
the physical curl-adjoint equation. -/
theorem step_eq_synchronizedShear (metric : IsMetric M) (adjoint : IsAdjointPair N M D C)
    (step : Step M N C τ x y 0) : y = synchronizedShear C D τ x := by
  have increment : y.1 - x.1 = τ • D (magneticHalf C τ x) := by
    apply eq_of_metric_pairing metric
    intro z
    rw [BilinForm.smul_left, adjoint _ _]
    simpa only [LinearMap.zero_apply, add_zero] using step.ampere z
  have electric : y.1 = x.1 + τ • D (magneticHalf C τ x) := sub_eq_iff_eq_add'.mp increment
  rw [synchronizedShear_apply]
  exact Prod.ext electric (by rw [step.faraday, electric])

/-- The three shears give a step of the unloaded physical equations. -/
theorem synchronizedShear_step (adjoint : IsAdjointPair N M D C) (τ : ℝ) (x : X × Y) :
    Step M N C τ x (synchronizedShear C D τ x) 0 := by
  rw [synchronizedShear_apply]
  constructor
  · intro z
    change M (x.1 + τ • D (magneticHalf C τ x) - x.1) z = _
    rw [add_sub_cancel_left, BilinForm.smul_left, adjoint _ _, LinearMap.zero_apply, add_zero]
  · rfl

end SynchronizedStep

section MaxwellMenu

variable {V : Type*} {Edge : V → V → Type*} {E B : V → Type*}
variable [∀ v, AddCommGroup (E v)] [∀ v, Module ℝ (E v)]
variable [∀ v, AddCommGroup (B v)] [∀ v, Module ℝ (B v)]
variable {menu : PhysicalMenu E B Edge} {anchor v w : V}

/-- Exact block, curl, and Riesz equations for observations in the anchor magnetic space.
The anchor rows resolve every admitted magnetic coordinate. -/
structure AnchorWitness (menu : PhysicalMenu E B Edge) (anchor : V) where
  electricTransfer : ∀ v w, Edge v w → E v →ₗ[ℝ] E w
  magneticTransfer : ∀ v w, Edge v w → B v →ₗ[ℝ] B w
  transfer_blocks : ∀ v w (e : Edge v w) x,
    menu.transfer v w e x = (electricTransfer v w e x.1, magneticTransfer v w e x.2)
  primal_curl : ∀ v w (e : Edge v w) x,
    menu.curl w (electricTransfer v w e x) = magneticTransfer v w e (menu.curl v x)
  observe : ∀ v, B v →ₗ[ℝ] B anchor
  observe_anchor : observe anchor = LinearMap.id
  observe_transfer : ∀ v w (e : Edge v w) b, observe w (magneticTransfer v w e b) = observe v b
  curlAdjoint : ∀ v, B v →ₗ[ℝ] E v
  curl_adjoint : ∀ v, IsAdjointPair (menu.magnetic v) (menu.mass v) (curlAdjoint v) (menu.curl v)
  magneticLift : ∀ v, B anchor →ₗ[ℝ] B v
  magnetic_riesz : ∀ v, IsAdjointPair (menu.magnetic anchor) (menu.magnetic v) (magneticLift v) (observe v)

private theorem fixed_propagate {q : ∀ v, E v × B v} (fixed : menu.FixedSection q)
    (p : Path Edge v w) : propagate menu.action p (q v) = q w := by
  induction p with
  | nil => rfl
  | snoc p e ih => rw [RemeshingPhaseCertificate.propagate_snoc, ih, fixed]

namespace AnchorWitness

variable (witness : AnchorWitness menu anchor)

/-- The mass-adjoint curl of a magnetic lift represents the induced electric row. -/
def electricLift (v : V) : B anchor →ₗ[ℝ] E v :=
  (witness.curlAdjoint v).comp (witness.magneticLift v)

theorem magneticRows : RetainedRows menu.magnetic witness.magneticTransfer
    (menu.magnetic anchor) witness.observe witness.magneticLift where
  metric := menu.magneticMetric
  riesz := witness.magnetic_riesz
  preserves := witness.observe_transfer
  contractive := by
    intro v w e b
    have h := menu.contractive v w e (0, b)
    rw [witness.transfer_blocks] at h
    simpa [physicalEnergy] using h

theorem electricRows : RetainedRows menu.mass witness.electricTransfer
    (menu.magnetic anchor) (fun v => (witness.observe v).comp (menu.curl v)) witness.electricLift where
  metric := menu.massMetric
  riesz := by
    intro v a x
    change menu.mass v (witness.curlAdjoint v (witness.magneticLift v a)) x =
      menu.magnetic anchor a (witness.observe v (menu.curl v x))
    rw [witness.curl_adjoint v, witness.magnetic_riesz v]
  preserves := by
    intro v w e x
    simp only [LinearMap.comp_apply, witness.primal_curl, witness.observe_transfer]
  contractive := by
    intro v w e x
    have h := menu.contractive v w e (x, 0)
    rw [witness.transfer_blocks] at h
    simpa [physicalEnergy] using h

/-- Curl composed with its physical adjoint on the anchor magnetic coordinates. -/
def anchorCurlCurl : B anchor →ₗ[ℝ] B anchor :=
  (menu.curl anchor).comp (witness.curlAdjoint anchor)

private theorem magneticLift_anchor (a : B anchor) : witness.magneticLift anchor a = a := by
  apply eq_of_metric_pairing (menu.magneticMetric anchor)
  intro b
  rw [witness.magnetic_riesz anchor, witness.observe_anchor, LinearMap.id_apply]

/-- Primal curl of a transported electric lift is the corresponding transported magnetic lift. -/
theorem curl_electricLift (connected : ∀ v w, Nonempty (Path Edge v w)) (v : V) (a : B anchor) :
    menu.curl v (witness.electricLift v a) = witness.magneticLift v (witness.anchorCurlCurl a) := by
  have along {t : V} (p : Path Edge anchor t) :
      menu.curl t (witness.electricLift t a) = witness.magneticLift t (witness.anchorCurlCurl a) := by
    induction p with
    | nil => simp only [electricLift, anchorCurlCurl, LinearMap.comp_apply, witness.magneticLift_anchor]
    | @snoc u t p e ih =>
      obtain ⟨back⟩ := connected t u
      rw [← witness.electricRows.returning_lift_transport e back a, witness.primal_curl, ih,
        witness.magneticRows.returning_lift_transport e back]
  obtain ⟨p⟩ := connected anchor v
  exact along p

private theorem curlCurl_selfAdjoint (v : V) (a b : B v) :
    menu.magnetic v (menu.curl v (witness.curlAdjoint v a)) b =
      menu.magnetic v a (menu.curl v (witness.curlAdjoint v b)) := by
  calc
    _ = menu.magnetic v b (menu.curl v (witness.curlAdjoint v a)) := (menu.magneticMetric v).symm.eq _ _
    _ = menu.mass v (witness.curlAdjoint v b) (witness.curlAdjoint v a) := (witness.curl_adjoint v _ _).symm
    _ = menu.mass v (witness.curlAdjoint v a) (witness.curlAdjoint v b) := (menu.massMetric v).symm.eq _ _
    _ = _ := witness.curl_adjoint v _ _

/-- Taking physical adjoints closes the observed curl-curl dynamics on the anchor. -/
theorem observe_curlCurl (connected : ∀ v w, Nonempty (Path Edge v w)) (v : V) (b : B v) :
    witness.observe v (menu.curl v (witness.curlAdjoint v b)) =
      witness.anchorCurlCurl (witness.observe v b) := by
  apply eq_of_metric_pairing (menu.magneticMetric anchor)
  intro a
  rw [(menu.magneticMetric anchor).symm.eq _ a, (menu.magneticMetric anchor).symm.eq _ a]
  calc
    _ = menu.magnetic v (witness.magneticLift v a) (menu.curl v (witness.curlAdjoint v b)) :=
      (witness.magnetic_riesz v _ _).symm
    _ = menu.magnetic v (menu.curl v (witness.electricLift v a)) b :=
      (witness.curlCurl_selfAdjoint v _ _).symm
    _ = menu.magnetic v (witness.magneticLift v (witness.anchorCurlCurl a)) b := by
      rw [witness.curl_electricLift connected]
    _ = menu.magnetic anchor (witness.anchorCurlCurl a) (witness.observe v b) := witness.magnetic_riesz v _ _
    _ = _ := witness.curlCurl_selfAdjoint anchor _ _

/-- Both the induced electric circulation and magnetic flux use the same anchor coordinates. -/
def observeState (v : V) : (E v × B v) →ₗ[ℝ] (B anchor × B anchor) :=
  ((witness.observe v).comp ((menu.curl v).comp (LinearMap.fst ℝ (E v) (B v)))).prod
    ((witness.observe v).comp (LinearMap.snd ℝ (E v) (B v)))

@[simp] theorem observeState_apply (v : V) (x : E v × B v) :
    witness.observeState v x = (witness.observe v (menu.curl v x.1), witness.observe v x.2) := rfl

private theorem observeState_transfer (e : Edge v w) (x : E v × B v) :
    witness.observeState w (menu.transfer v w e x) = witness.observeState v x := by
  simp only [witness.transfer_blocks, observeState_apply, witness.primal_curl, witness.observe_transfer]

/-- Each actual synced edge induces an invertible observation update using its own step size. -/
theorem observe_action (connected : ∀ v w, Nonempty (Path Edge v w)) (v w : V) (e : Edge v w)
    (x : E v × B v) :
    witness.observeState w (menu.action v w e x) =
      synchronizedShear LinearMap.id witness.anchorCurlCurl (menu.tau v w e) (witness.observeState v x) := by
  rw [PhysicalMenu.action, LinearMap.comp_apply, witness.observeState_transfer,
    step_eq_synchronizedShear (menu.massMetric v) (witness.curl_adjoint v) (menu.homogeneous v w e x),
    synchronizedShear_apply, synchronizedShear_apply]
  simp only [observeState_apply, magneticHalf, LinearMap.id_apply, map_add, map_sub, map_smul,
    witness.observe_curlCurl connected]

/-- The anchor flux and circulation vanish on the span of all future-product kernels. -/
theorem futureKernel_span_le_observeState_kernel (connected : ∀ v w, Nonempty (Path Edge v w)) (v : V) :
    Submodule.span ℝ (futureKernels menu.action v) ≤ LinearMap.ker (witness.observeState v) :=
  futureKernel_span_le_observation_kernel (witness.observe_action connected)
    (fun v w e => (synchronizedShear LinearMap.id witness.anchorCurlCurl (menu.tau v w e)).injective) v

private theorem pure_electric_of_invisible {q : ∀ v, E v × B v} (fixed : menu.FixedSection q)
    (connected : ∀ v w, Nonempty (Path Edge v w)) (invisible : witness.observeState v (q v) = 0)
    (t : V) : (q t).2 = 0 ∧ menu.curl t (q t).1 = 0 := by
  have atAnchor : witness.observeState anchor (q anchor) = 0 := by
    obtain ⟨p⟩ := connected v anchor
    rw [← fixed_propagate fixed p, observe_propagate (witness.observe_action connected), invisible, map_zero]
  obtain ⟨p⟩ := connected anchor t
  induction p with
  | nil =>
    have h : (menu.curl anchor (q anchor).1, (q anchor).2) = 0 := by
      simpa [witness.observe_anchor] using atAnchor
    exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  | @snoc u w p e ih =>
    have advance : menu.advance u w e (q u) = q u := by
      rw [step_eq_synchronizedShear (menu.massMetric u) (witness.curl_adjoint u) (menu.homogeneous u w e _),
        synchronizedShear_apply]
      simp [magneticHalf, ih.1, ih.2, Prod.ext_iff]
    have next : q w = (witness.electricTransfer u w e (q u).1, witness.magneticTransfer u w e (q u).2) := by
      rw [← fixed u w e, PhysicalMenu.action, LinearMap.comp_apply, advance, witness.transfer_blocks]
    exact ⟨by simp [next, ih.1], by simp [next, witness.primal_curl, ih.2]⟩

include witness in
/-- A complete magnetic anchor in a return-connected passive block menu separates any nonzero
fixed section from the span of every legal future kernel, for arbitrary registered step sizes. -/
theorem not_mem_future_kernel_span {q : ∀ v, E v × B v} (fixed : menu.FixedSection q)
    (connected : ∀ v w, Nonempty (Path Edge v w)) (v : V) (nonzero : q v ≠ 0) :
    q v ∉ Submodule.span ℝ (futureKernels menu.action v) := by
  by_cases invisible : witness.observeState v (q v) = 0
  · have quiet (t : V) : Stationary (menu.magnetic t) (menu.curl t) (q t) := by
      obtain ⟨magneticZero, curlZero⟩ := witness.pure_electric_of_invisible fixed connected invisible t
      exact ⟨curlZero, fun z => by rw [magneticZero, map_zero, LinearMap.zero_apply]⟩
    exact menu.not_mem_future_kernel_span_of_returns fixed quiet v nonzero (fun w _ => connected w v)
  · exact fun h => invisible (LinearMap.mem_ker.mp (witness.futureKernel_span_le_observeState_kernel connected v h))

end AnchorWitness

end MaxwellMenu

end Max.RemeshingRecurrentObservations

/-- info: 'Max.RemeshingRecurrentObservations.step_eq_synchronizedShear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.step_eq_synchronizedShear

/-- info: 'Max.RemeshingRecurrentObservations.AnchorWitness.observe_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.AnchorWitness.observe_action

/-- info: 'Max.RemeshingRecurrentObservations.AnchorWitness.not_mem_future_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.AnchorWitness.not_mem_future_kernel_span
