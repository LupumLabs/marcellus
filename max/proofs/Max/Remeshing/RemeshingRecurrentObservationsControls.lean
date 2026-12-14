import Max.Remeshing.RemeshingRecurrentObservations

/-! # Exact controls for recurrent observation exclusion

A transient passive menu shows the need for legal returns. The alternating
menu exercises the stationary section and chronological kernel conclusions.
-/

namespace Max.RemeshingRecurrentObservations.Controls

set_option autoImplicit false

open LinearMap (BilinForm IsAdjointPair)
open PassiveFeedback (IsMetric productForm productForm_apply)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (PhysicalMenu futureKernels)
open RemeshingPhaseCertificate (propagate)
open VariableStepLeapfrog (magneticHalf physicalEnergy)

private def weighted (weight : ℝ) : BilinForm ℝ ℝ := weight • LinearMap.mul ℝ ℝ

@[simp] private theorem weighted_apply (weight x y : ℝ) : weighted weight x y = weight * (x * y) := rfl

private theorem weighted_metric {weight : ℝ} (positive : 0 < weight) : IsMetric (weighted weight) where
  symm := ⟨fun x y => by rw [weighted_apply, weighted_apply, mul_comm x y]⟩
  pos := fun x hx => by rw [weighted_apply]; exact mul_pos positive (mul_self_pos.mpr hx)

private theorem product_metric {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {H₁ : BilinForm ℝ X} {H₂ : BilinForm ℝ Y} (h₁ : IsMetric H₁) (h₂ : IsMetric H₂) :
    IsMetric (productForm H₁ H₂) where
  symm := ⟨fun x y => by simp only [productForm_apply, h₁.symm.eq x.1 y.1, h₂.symm.eq x.2 y.2]⟩
  pos := by
    rintro ⟨x, y⟩ nonzero
    rw [productForm_apply]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
      simpa [hx] using h₂.pos _ hy
    · by_cases hy : y = 0
      · simpa [hy] using h₁.pos _ hx
      · exact add_pos (h₁.pos _ hx) (h₂.pos _ hy)

namespace Transient

/-- Both exits lead to a phase with an identity loop and no way back. -/
inductive Edge : Bool → Bool → Type where
  | first : Edge false true
  | second : Edge false true
  | loop : Edge true true

abbrev Electric := ℝ × ℝ

def electricTransfer {v w : Bool} (e : Edge v w) : Electric →ₗ[ℝ] Electric :=
  match e with
  | .first => (LinearMap.fst ℝ ℝ ℝ).prod 0
  | .second => (LinearMap.snd ℝ ℝ ℝ).prod 0
  | .loop => LinearMap.id

private noncomputable def electricMass : BilinForm ℝ Electric := productForm (weighted 1) (weighted 1)

private theorem electric_contraction {v w : Bool} (e : Edge v w) (x : Electric) :
    electricMass (electricTransfer e x) (electricTransfer e x) ≤ electricMass x x := by
  cases e
  · simp [electricMass, electricTransfer, Function.prod_apply]
    nlinarith [sq_nonneg x.2]
  · simp [electricMass, electricTransfer, Function.prod_apply]
    nlinarith [sq_nonneg x.1]
  · exact le_rfl

/-- An unloaded Maxwell step with zero curl, complete magnetic observations, and exact
passive electric projections on the transient exits. -/
noncomputable def menu : PhysicalMenu (fun _ => Electric) (fun _ => ℝ) Edge where
  mass _ := electricMass
  magnetic _ := weighted 1
  massMetric _ := product_metric (weighted_metric one_pos) (weighted_metric one_pos)
  magneticMetric _ := weighted_metric one_pos
  curl _ := 0
  tau _ _ _ := 1
  advance _ _ _ := LinearMap.id
  homogeneous := by
    intro v w e x
    constructor
    · intro z
      simp
    · simp [magneticHalf]
  transfer _ _ e := (electricTransfer e).prodMap LinearMap.id
  contractive := by
    intro v w e x
    exact add_le_add (electric_contraction e x.1) le_rfl

def witness : AnchorWitness menu false where
  electricTransfer _ _ e := electricTransfer e
  magneticTransfer _ _ _ := LinearMap.id
  transfer_blocks _ _ _ _ := rfl
  primal_curl _ _ _ _ := rfl
  observe _ := LinearMap.id
  observe_anchor := rfl
  observe_transfer _ _ _ _ := rfl
  curlAdjoint _ := 0
  curl_adjoint := by intro v b e; simp [menu]
  magneticLift _ := LinearMap.id
  magnetic_riesz _ _ _ := rfl

theorem all_reachable_from_anchor (v : Bool) : Nonempty (Path Edge false v) := by
  cases v
  · exact ⟨.nil⟩
  · exact ⟨Path.nil.snoc .first⟩

theorem no_return : ¬ Nonempty (Path Edge true false) := by
  rintro ⟨p⟩
  cases p with
  | snoc _ e => cases e

def sectionState (v : Bool) : Electric × ℝ := if v then ((1, 0), 0) else ((1, 1), 0)

theorem section_fixed : menu.FixedSection sectionState := by
  intro v w e
  cases e <;> rfl

theorem section_nonzero (v : Bool) : sectionState v ≠ 0 := by
  intro h
  have hx := congrArg (fun x : Electric × ℝ => x.1.1) h
  cases v <;> norm_num [sectionState] at hx

/-- The two transient exits erase different axes. Their sum is the nonzero common section,
even though the menu has a complete anchor and exact contractive block transfers. -/
theorem section_in_future_kernel_span :
    sectionState false ∈ Submodule.span ℝ (futureKernels menu.action false) := by
  let x : Electric × ℝ := ((1, 0), 0)
  let y : Electric × ℝ := ((0, 1), 0)
  have hx : x ∈ futureKernels menu.action false := ⟨true, Path.nil.snoc .second, rfl⟩
  have hy : y ∈ futureKernels menu.action false := ⟨true, Path.nil.snoc .first, rfl⟩
  have sum : x + y ∈ Submodule.span ℝ (futureKernels menu.action false) :=
    Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  simpa [x, y, sectionState] using sum

end Transient

namespace Alternating

abbrev CoarseElectric := ℝ × (ℝ × ℝ)
abbrev FineElectric := CoarseElectric × (ℝ × ℝ)
abbrev FineMagnetic := ℝ × ℝ

abbrev Electric : Bool → Type
  | false => CoarseElectric
  | true => FineElectric

abbrev Magnetic : Bool → Type
  | false => ℝ
  | true => FineMagnetic

instance (v : Bool) : AddCommGroup (Electric v) := by cases v <;> infer_instance
instance (v : Bool) : Module ℝ (Electric v) := by cases v <;> infer_instance
instance (v : Bool) : AddCommGroup (Magnetic v) := by cases v <;> infer_instance
instance (v : Bool) : Module ℝ (Magnetic v) := by cases v <;> infer_instance

/-- Each phase offers two labels. Every label changes phase. -/
inductive Edge : Bool → Bool → Type where
  | refine (label : Bool) : Edge false true
  | coarsen (label : Bool) : Edge true false

private noncomputable def coarseMass : BilinForm ℝ CoarseElectric :=
  productForm (weighted 1) (productForm (weighted 18) (weighted 18))

private noncomputable def fineMass : BilinForm ℝ FineElectric :=
  productForm coarseMass (productForm (weighted 18) (weighted 18))

private noncomputable def mass : (v : Bool) → BilinForm ℝ (Electric v)
  | false => coarseMass
  | true => fineMass

private noncomputable def magnetic : (v : Bool) → BilinForm ℝ (Magnetic v)
  | false => weighted 1
  | true => productForm (weighted 1) (weighted 36)

private theorem mass_metric (v : Bool) : IsMetric (mass v) := by
  have h := weighted_metric (weight := 18) (by norm_num)
  have coarse := product_metric (weighted_metric one_pos) (product_metric h h)
  cases v
  · exact coarse
  · exact product_metric coarse (product_metric h h)

private theorem magnetic_metric (v : Bool) : IsMetric (magnetic v) := by
  cases v
  · exact weighted_metric one_pos
  · exact product_metric (weighted_metric one_pos) (weighted_metric (by norm_num))

private def coarseCurl : CoarseElectric →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coarseAdjoint : ℝ →ₗ[ℝ] CoarseElectric := LinearMap.inl ℝ ℝ (ℝ × ℝ)

private def curl : (v : Bool) → Electric v →ₗ[ℝ] Magnetic v
  | false => coarseCurl
  | true => coarseCurl.prodMap (LinearMap.fst ℝ ℝ ℝ)

private noncomputable def adjoint : (v : Bool) → Magnetic v →ₗ[ℝ] Electric v
  | false => coarseAdjoint
  | true => coarseAdjoint.prodMap (2 • LinearMap.inl ℝ ℝ ℝ)

private theorem adjoint_pair (v : Bool) : IsAdjointPair (magnetic v) (mass v) (adjoint v) (curl v) := by
  intro b x
  cases v <;> simp [mass, coarseMass, fineMass, magnetic, adjoint, curl, coarseAdjoint, coarseCurl]
  ring

private def removeGradient : CoarseElectric →ₗ[ℝ] CoarseElectric where
  toFun x := (x.1, x.2.1, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def exchangeGradient : FineElectric →ₗ[ℝ] CoarseElectric where
  toFun x := (x.1.1, x.1.2.1, x.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def electricTransfer : {v w : Bool} → Edge v w → Electric v →ₗ[ℝ] Electric w
  | _, _, .refine false => LinearMap.inl ℝ CoarseElectric (ℝ × ℝ)
  | _, _, .refine true => (LinearMap.inl ℝ CoarseElectric (ℝ × ℝ)).comp removeGradient
  | _, _, .coarsen false => LinearMap.fst ℝ CoarseElectric (ℝ × ℝ)
  | _, _, .coarsen true => exchangeGradient

def magneticTransfer : {v w : Bool} → Edge v w → Magnetic v →ₗ[ℝ] Magnetic w
  | _, _, .refine _ => LinearMap.inl ℝ ℝ ℝ
  | _, _, .coarsen _ => LinearMap.fst ℝ ℝ ℝ

private theorem electric_contraction {v w : Bool} (e : Edge v w) (x : Electric v) :
    mass w (electricTransfer e x) (electricTransfer e x) ≤ mass v x x := by
  cases e with
  | refine label =>
    cases label
    · simp [electricTransfer, mass, fineMass]
    · simp [electricTransfer, mass, fineMass, coarseMass, removeGradient]
      nlinarith [sq_nonneg x.2.2]
  | coarsen label =>
    cases label
    · simp [electricTransfer, mass, fineMass]
      nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
    · simp [electricTransfer, mass, fineMass, coarseMass, exchangeGradient]
      nlinarith [sq_nonneg x.1.2.2, sq_nonneg x.2.2]

private theorem magnetic_contraction {v w : Bool} (e : Edge v w) (x : Magnetic v) :
    magnetic w (magneticTransfer e x) (magneticTransfer e x) ≤ magnetic v x x := by
  cases e with
  | refine _ => simp [magneticTransfer, magnetic]
  | coarsen _ =>
    simp [magneticTransfer, magnetic]
    nlinarith [sq_nonneg x.2]

/-- The full `(3, 1)` and `(5, 2)` modal coefficient spaces have the registered leapfrog
source step. Coarsening B maps the electric coordinate of the fine-only oscillator to a
stationary coarse gradient. -/
noncomputable def menu : PhysicalMenu Electric Magnetic Edge where
  mass := mass
  magnetic := magnetic
  massMetric := mass_metric
  magneticMetric := magnetic_metric
  curl := curl
  tau _ _ _ := 1
  advance v _ _ := (synchronizedShear (curl v) (adjoint v) 1).toLinearMap
  homogeneous v _ _ x := synchronizedShear_step (adjoint_pair v) 1 x
  transfer _ _ e := (electricTransfer e).prodMap (magneticTransfer e)
  contractive _ _ e x := add_le_add (electric_contraction e x.1) (magnetic_contraction e x.2)

theorem coarse_mass_apply (x y : CoarseElectric) : menu.mass false x y =
    x.1 * y.1 + 18 * (x.2.1 * y.2.1) + 18 * (x.2.2 * y.2.2) := by
  simp [menu, mass, coarseMass, add_assoc]

theorem fine_mass_apply (x y : FineElectric) : menu.mass true x y =
    menu.mass false x.1 y.1 + 18 * (x.2.1 * y.2.1) + 18 * (x.2.2 * y.2.2) := by
  simp [menu, mass, fineMass, add_assoc]

theorem coarse_magnetic_apply (x y : ℝ) : menu.magnetic false x y = x * y := by
  simp [menu, magnetic]

theorem fine_magnetic_apply (x y : FineMagnetic) : menu.magnetic true x y =
    x.1 * y.1 + 36 * (x.2 * y.2) := by
  simp [menu, magnetic]

def observe : (v : Bool) → Magnetic v →ₗ[ℝ] ℝ
  | false => LinearMap.id
  | true => LinearMap.fst ℝ ℝ ℝ

private def lift : (v : Bool) → ℝ →ₗ[ℝ] Magnetic v
  | false => LinearMap.id
  | true => LinearMap.inl ℝ ℝ ℝ

noncomputable def witness : AnchorWitness menu false where
  electricTransfer _ _ e := electricTransfer e
  magneticTransfer _ _ e := magneticTransfer e
  transfer_blocks _ _ _ _ := rfl
  primal_curl := by
    intro v w e x
    cases e with
    | refine label => cases label <;> rfl
    | coarsen label => cases label <;> rfl
  observe := observe
  observe_anchor := rfl
  observe_transfer := fun _ _ e _ => by cases e <;> rfl
  curlAdjoint := adjoint
  curl_adjoint := adjoint_pair
  magneticLift := lift
  magnetic_riesz := by
    intro v a b
    cases v <;> simp [menu, magnetic, observe, lift]

theorem coarse_adjoint_apply (b : ℝ) : witness.curlAdjoint false b = (b, 0, 0) := rfl

theorem fine_adjoint_apply (b : FineMagnetic) : witness.curlAdjoint true b = ((b.1, 0, 0), (2 * b.2, 0)) := by
  simp [witness, adjoint, coarseAdjoint, two_nsmul, two_mul]
  rfl

theorem connected (v w : Bool) : Nonempty (Path Edge v w) := by
  cases v <;> cases w
  · exact ⟨.nil⟩
  · exact ⟨Path.nil.snoc (.refine false)⟩
  · exact ⟨Path.nil.snoc (.coarsen false)⟩
  · exact ⟨.nil⟩

theorem no_dwell : ¬ menu.HasDwell := by
  intro dwell
  obtain ⟨e, _⟩ := dwell false
  cases e

private theorem action_on_stationary {v w : Bool} (e : Edge v w) (x : Electric v) (hc : curl v x = 0) :
    menu.action v w e (x, 0) = (electricTransfer e x, 0) := by
  have step : synchronizedShear (curl v) (adjoint v) 1 (x, 0) = (x, 0) := by
    simp [synchronizedShear_apply, magneticHalf, hc]
  simp [PhysicalMenu.action, menu, step]

def sectionState : (v : Bool) → Electric v × Magnetic v
  | false => ((0, 1, 0), 0)
  | true => (((0, 1, 0), (0, 0)), (0, 0))

theorem section_fixed : menu.FixedSection sectionState := by
  intro v w e
  cases e with
  | refine label => cases label <;> exact action_on_stationary _ _ rfl
  | coarsen label => cases label <;> exact action_on_stationary _ _ rfl

theorem section_invisible (v : Bool) : witness.observeState v (sectionState v) = 0 := by
  cases v <;> rfl

theorem section_energy (v : Bool) : menu.massPair v (sectionState v) (sectionState v) = 18 := by
  cases v <;> norm_num [menu, mass, magnetic, coarseMass, fineMass, sectionState]

/-- The observed rows vanish on the common stationary section, but its physical pairing
separates it from the future-kernel span at either phase. -/
theorem section_excluded (v : Bool) : sectionState v ∉ Submodule.span ℝ (futureKernels menu.action v) := by
  apply witness.not_mem_future_kernel_span section_fixed connected v
  intro h
  have energy := section_energy v
  rw [h, map_zero] at energy
  norm_num at energy

def coarseGradient : Electric false × Magnetic false := ((0, 0, 1), 0)

def gradientErasingPath : Path Edge false false := (Path.nil.snoc (.refine false)).snoc (.coarsen true)

/-- Refinement A followed by coarsening B erases the coarse stationary gradient. -/
theorem coarseGradient_erased : propagate menu.action gradientErasingPath coarseGradient = 0 := by
  rw [gradientErasingPath, RemeshingPhaseCertificate.propagate_snoc, RemeshingPhaseCertificate.propagate_snoc,
    RemeshingPhaseCertificate.propagate_nil]
  exact (congrArg (menu.action true false (.coarsen true)) (action_on_stationary (.refine false) _ rfl)).trans
    (action_on_stationary (.coarsen true) _ rfl)

/-- The first refinement is injective on the full timed source state. -/
theorem refineA_injective : Function.Injective (menu.action false true (.refine false)) := by
  intro x y equal
  apply (synchronizedShear (curl false) (adjoint false) 1).injective
  exact congrArg (fun z : FineElectric × FineMagnetic => (z.1.1, z.2.1)) equal

/-- Refinement A followed by coarsening B erases a nonzero coarse stationary gradient. -/
theorem nonzero_future_kernel : coarseGradient ≠ 0 ∧ coarseGradient ∈ futureKernels menu.action false := by
  constructor
  · intro equal
    have h := congrArg (fun z : CoarseElectric × ℝ => z.1.2.2) equal
    norm_num [coarseGradient] at h
  · exact ⟨false, gradientErasingPath, coarseGradient_erased⟩

end Alternating

end Max.RemeshingRecurrentObservations.Controls

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Transient.section_in_future_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Transient.section_in_future_kernel_span

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Alternating.section_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Alternating.section_excluded

/-- info: 'Max.RemeshingRecurrentObservations.Controls.Alternating.nonzero_future_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRecurrentObservations.Controls.Alternating.nonzero_future_kernel
