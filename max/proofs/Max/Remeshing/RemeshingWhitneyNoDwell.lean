import Max.Remeshing.RemeshingPrimalNeutralControl
import Max.Remeshing.RemeshingWhitneyNoDwellLocal

/-! # A no-dwell obstruction on changing Whitney meshes

Only the first of three translated triangle components is bisected. A registered
transfer reads the oriented total curl and flux of each component, applies the
selected rank-one matrix to these three measurements, and lifts them with the
retained Whitney forms on the destination mesh. Each letter of a legal history
changes the mesh, and both transfer choices are available in both directions.
-/

namespace Max.RemeshingWhitneyNoDwell

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open RecurrentStepCertificate (Path)
open RemeshingNeutralPhase (PhysicalMenu)
open RemeshingPhaseCertificate (propagate)
open VariableStepLeapfrog (Step magneticHalf physicalEnergy)
open RemeshingWhitneyNoDwellLocal renaming Electric → PatchElectric, Magnetic → PatchMagnetic,
  mass → patchMass, magnetic → patchMagnetic, curl → patchCurl, advance → patchAdvance
open RemeshingPrimalNeutralControl renaming Vector → Amplitudes, State → AmplitudeState

noncomputable section

/-- The Boolean selects the actual component mesh used by the geometric assembly. -/
abbrev localMesh := RemeshingWhitneyNoDwellGeometry.componentIsFine

abbrev Electric (p : Bool) := (i : Fin 3) → PatchElectric (localMesh p i)
abbrev Magnetic (p : Bool) := (i : Fin 3) → PatchMagnetic (localMesh p i)
abbrev State (p : Bool) := Electric p × Magnetic p

/-- Each component keeps its material parameter in both phases. -/
abbrev weight := RemeshingPrimalNeutralControl.weights

private theorem weight_bounds (i : Fin 3) : 0 < weight i ∧ weight i ≤ 7 / 2 := by
  fin_cases i <;> norm_num [weight, RemeshingPrimalNeutralControl.weights,
    RemeshingWhitneyControls.realVec, RemeshingPrimalNeutralControl.magneticDiagonal]

/-- The electric and magnetic dimensions count all native coefficients on both meshes. -/
theorem field_dimensions :
    Module.finrank ℝ (Electric false) = 9 ∧ Module.finrank ℝ (Magnetic false) = 3 ∧
    Module.finrank ℝ (Electric true) = 11 ∧ Module.finrank ℝ (Magnetic true) = 4 := by
  simp only [Electric, Magnetic, Module.finrank_pi_fintype, Fin.sum_univ_three, PatchElectric,
    PatchMagnetic, CommSemiring.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  decide

private def sumForm {X : Fin 3 → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) : BilinForm ℝ ((i : Fin 3) → X i) :=
  ∑ i, (G i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

private theorem sumForm_apply {X : Fin 3 → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) (x y : ∀ i, X i) :
    sumForm G x y = ∑ i, G i (x i) (y i) := by
  simp only [sumForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply]

private theorem sumForm_metric {X : Fin 3 → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (G : ∀ i, BilinForm ℝ (X i)) (pos : ∀ i, IsMetric (G i)) : IsMetric (sumForm G) where
  symm := ⟨fun x y => by
    simp only [sumForm_apply]
    exact Finset.sum_congr rfl fun i _ => (pos i).symm.eq _ _⟩
  pos x hx := by
    rw [sumForm_apply]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    apply Finset.sum_pos' _ ⟨j, Finset.mem_univ j, (pos j).pos _ hj⟩
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · exact ((pos i).pos _ hi).le

def mass (p : Bool) : BilinForm ℝ (Electric p) := sumForm fun i => patchMass (localMesh p i)

def magnetic (p : Bool) : BilinForm ℝ (Magnetic p) :=
  sumForm fun i => patchMagnetic (localMesh p i) (weight i)

theorem mass_metric (p : Bool) : IsMetric (mass p) :=
  sumForm_metric _ fun i => RemeshingWhitneyNoDwellLocal.mass_metric (localMesh p i)

theorem magnetic_metric (p : Bool) : IsMetric (magnetic p) :=
  sumForm_metric _ fun i => RemeshingWhitneyNoDwellLocal.magnetic_metric (localMesh p i) (weight_bounds i).1

def physical (p : Bool) (x : State p) : ℝ := physicalEnergy (mass p) (magnetic p) x

def curl (p : Bool) : Electric p →ₗ[ℝ] Magnetic p :=
  LinearMap.pi fun i => (patchCurl (localMesh p i)).comp (LinearMap.proj i)

private def onPatch (p : Bool) (i : Fin 3) :
    State p →ₗ[ℝ] (PatchElectric (localMesh p i) × PatchMagnetic (localMesh p i)) :=
  ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _)).prod ((LinearMap.proj i).comp (LinearMap.snd ℝ _ _))

/-- Every native coefficient participates in the unit-time synchronized Maxwell interval. -/
def advance (p : Bool) : State p →ₗ[ℝ] State p :=
  let localStep i := (patchAdvance (localMesh p i) (weight i)).comp (onPatch p i)
  (LinearMap.pi fun i => (LinearMap.fst ℝ _ _).comp (localStep i)).prod
    (LinearMap.pi fun i => (LinearMap.snd ℝ _ _).comp (localStep i))

theorem advance_is_synchronized (p : Bool) (x : State p) :
    Step (mass p) (magnetic p) (curl p) 1 x (advance p x) 0 := by
  constructor
  · intro y
    simp only [mass, magnetic, sumForm_apply, one_mul, LinearMap.zero_apply, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have h := (RemeshingWhitneyNoDwellLocal.advance_is_synchronized
      (localMesh p i) (weight i) (onPatch p i x)).ampere (y i)
    rw [one_mul, LinearMap.zero_apply, add_zero] at h
    exact h
  · funext i
    exact (RemeshingWhitneyNoDwellLocal.advance_is_synchronized (localMesh p i) (weight i) (onPatch p i x)).faraday

private theorem component_cfl (p : Bool) (i : Fin 3) :
    VariableStepStability.CFL (patchMass (localMesh p i)) (patchMagnetic (localMesh p i) (weight i))
      (patchCurl (localMesh p i)) 1 (1 / 8) := by
  cases h : localMesh p i with
  | false => exact RemeshingWhitneyNoDwellLocal.cfl_coarse (weight_bounds i).1 (weight_bounds i).2
  | true =>
    have hi : i = 0 := by
      simpa [localMesh, RemeshingWhitneyNoDwellGeometry.componentIsFine] using (Bool.and_eq_true_iff.mp h).2
    subst i
    have hzero : weight 0 = 1 := by
      norm_num [weight, RemeshingPrimalNeutralControl.weights, RemeshingWhitneyControls.realVec,
        RemeshingPrimalNeutralControl.magneticDiagonal]
    rw [hzero]
    exact RemeshingWhitneyNoDwellLocal.cfl_fine

/-- The strict CFL margin covers the new fine oscillator and all three material components. -/
theorem cfl (p : Bool) : VariableStepStability.CFL (mass p) (magnetic p) (curl p) 1 (1 / 8) := by
  intro x
  simp only [StaggeredLeapfrog.stiffness_apply, mass, magnetic, sumForm_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => component_cfl p i (x i)

/-- The electric measurement is oriented total curl, separately on each translated component. -/
def readE (p : Bool) : Electric p →ₗ[ℝ] Amplitudes :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.readE (localMesh p i)).comp (LinearMap.proj i)

/-- The magnetic measurement is oriented total face flux on each component. -/
def readB (p : Bool) : Magnetic p →ₗ[ℝ] Amplitudes :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.readB (localMesh p i)).comp (LinearMap.proj i)

def liftE (p : Bool) : Amplitudes →ₗ[ℝ] Electric p :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.liftE (localMesh p i)).comp (LinearMap.proj i)

def liftB (p : Bool) : Amplitudes →ₗ[ℝ] Magnetic p :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.liftB (localMesh p i)).comp (LinearMap.proj i)

def read (p : Bool) : State p →ₗ[ℝ] AmplitudeState := (readE p).prodMap (readB p)
def lift (p : Bool) : AmplitudeState →ₗ[ℝ] State p := (liftE p).prodMap (liftB p)

@[simp] theorem read_lift (p : Bool) (x : AmplitudeState) : read p (lift p x) = x := by
  apply Prod.ext <;> funext i
  · exact RemeshingWhitneyNoDwellLocal.readE_liftE (localMesh p i) (x.1 i)
  · exact RemeshingWhitneyNoDwellLocal.readB_liftB (localMesh p i) (x.2 i)

theorem readB_curl (p : Bool) (x : Electric p) : readB p (curl p x) = readE p x := by
  funext i
  exact RemeshingWhitneyNoDwellLocal.readB_curl (localMesh p i) (x i)

theorem curl_liftE (p : Bool) (x : Amplitudes) : curl p (liftE p x) = liftB p x := by
  funext i
  exact RemeshingWhitneyNoDwellLocal.curl_liftE (localMesh p i) (x i)

private theorem model_mass (x : Amplitudes) :
    RemeshingPrimalNeutralControl.mass x x = ∑ i, x i ^ 2 := by
  simp only [RemeshingPrimalNeutralControl.mass_apply, pow_two]

private theorem model_magnetic (x : Amplitudes) :
    RemeshingPrimalNeutralControl.magnetic x x = ∑ i, weight i * x i ^ 2 := by
  rw [RemeshingPrimalNeutralControl.magnetic_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mass_liftE (p : Bool) (x : Amplitudes) :
    mass p (liftE p x) (liftE p x) = RemeshingPrimalNeutralControl.mass x x := by
  rw [model_mass, mass, sumForm_apply]
  exact Finset.sum_congr rfl fun i _ => RemeshingWhitneyNoDwellLocal.mass_liftE (localMesh p i) (x i)

theorem magnetic_liftB (p : Bool) (x : Amplitudes) :
    magnetic p (liftB p x) (liftB p x) = RemeshingPrimalNeutralControl.magnetic x x := by
  rw [model_magnetic, magnetic, sumForm_apply]
  exact Finset.sum_congr rfl fun i _ =>
    RemeshingWhitneyNoDwellLocal.magnetic_liftB (localMesh p i) (weight i) (x i)

theorem readE_contraction (p : Bool) (x : Electric p) :
    RemeshingPrimalNeutralControl.mass (readE p x) (readE p x) ≤ mass p x x := by
  rw [model_mass, mass, sumForm_apply]
  exact Finset.sum_le_sum fun i _ => RemeshingWhitneyNoDwellLocal.readE_contraction (localMesh p i) (x i)

theorem readB_contraction (p : Bool) (x : Magnetic p) :
    RemeshingPrimalNeutralControl.magnetic (readB p x) (readB p x) ≤ magnetic p x x := by
  rw [model_magnetic, magnetic, sumForm_apply]
  exact Finset.sum_le_sum fun i _ =>
    RemeshingWhitneyNoDwellLocal.readB_contraction (localMesh p i) (weight_bounds i).1 (x i)

theorem physical_lift (p : Bool) (x : AmplitudeState) :
    physical p (lift p x) = RemeshingPrimalNeutralControl.physical x :=
  congrArg₂ (· + ·) (mass_liftE p x.1) (magnetic_liftB p x.2)

theorem physical_read_le (p : Bool) (x : State p) :
    RemeshingPrimalNeutralControl.physical (read p x) ≤ physical p x :=
  add_le_add (readE_contraction p x.1) (readB_contraction p x.2)

/-- The read maps commute with the full native interval on arbitrary input. -/
theorem read_advance (p : Bool) (x : State p) :
    read p (advance p x) = RemeshingPrimalNeutralControl.step (read p x) := by
  have electric (i : Fin 3) :
      (read p (advance p x)).1 i = (RemeshingPrimalNeutralControl.step (read p x)).1 i := by
    rw [RemeshingPrimalNeutralControl.electric_after_step]
    calc
      _ = (read p x).1 i + weight i * ((read p x).2 i - (read p x).1 i / 2) :=
        RemeshingWhitneyNoDwellLocal.readE_advance (localMesh p i) (weight i) (onPatch p i x)
      _ = _ := by ring
  refine Prod.ext (funext electric) (funext fun i => ?_)
  rw [RemeshingPrimalNeutralControl.magnetic_after_step, ← electric]
  calc
    _ = (read p x).2 i - ((read p x).1 i + (read p (advance p x)).1 i) / 2 :=
      RemeshingWhitneyNoDwellLocal.readB_advance (localMesh p i) (weight i) (onPatch p i x)
    _ = _ := by ring

/-- Read all three oriented component circulations, mix them by the selected transfer row,
and reconstruct the electric field from the destination Whitney rotational forms. -/
def transferE (src dst b : Bool) : Electric src →ₗ[ℝ] Electric dst :=
  liftE dst ∘ₗ RemeshingPrimalNeutralControl.fieldTransfer b ∘ₗ readE src

/-- Read the three oriented total fluxes and reconstruct the mixed magnetic field with
the destination constant top forms. -/
def transferB (src dst b : Bool) : Magnetic src →ₗ[ℝ] Magnetic dst :=
  liftB dst ∘ₗ RemeshingPrimalNeutralControl.fieldTransfer b ∘ₗ readB src

def transfer (src dst b : Bool) : State src →ₗ[ℝ] State dst :=
  (transferE src dst b).prodMap (transferB src dst b)

theorem transfer_apply (src dst b : Bool) (x : State src) :
    transfer src dst b x = lift dst (RemeshingPrimalNeutralControl.transfer b (read src x)) := rfl

theorem primal_commutes (src dst b : Bool) :
    curl dst ∘ₗ transferE src dst b = transferB src dst b ∘ₗ curl src := by
  apply LinearMap.ext
  intro x
  change curl dst (liftE dst _) = liftB dst (RemeshingPrimalNeutralControl.fieldTransfer b (readB src (curl src x)))
  rw [curl_liftE, readB_curl]
  rfl

theorem electric_contraction (src dst b : Bool) (x : Electric src) :
    mass dst (transferE src dst b x) (transferE src dst b x) ≤ (33 / 50 : ℝ) * mass src x x := by
  change mass dst (liftE dst _) (liftE dst _) ≤ _
  rw [mass_liftE]
  exact (RemeshingPrimalNeutralControl.electric_contraction b _).trans
    (mul_le_mul_of_nonneg_left (readE_contraction src x) (by norm_num))

theorem magnetic_contraction (src dst b : Bool) (x : Magnetic src) :
    magnetic dst (transferB src dst b x) (transferB src dst b x) ≤
      (531 / 560 : ℝ) * magnetic src x x := by
  change magnetic dst (liftB dst _) (liftB dst _) ≤ _
  rw [magnetic_liftB]
  exact (RemeshingPrimalNeutralControl.magnetic_contraction b _).trans
    (mul_le_mul_of_nonneg_left (readB_contraction src x) (by norm_num))

theorem physical_contraction (src dst b : Bool) (x : State src) :
    physical dst (transfer src dst b x) ≤ (531 / 560 : ℝ) * physical src x := by
  rw [transfer_apply, physical_lift]
  exact (RemeshingPrimalNeutralControl.physical_contraction b _).trans
    (mul_le_mul_of_nonneg_left (physical_read_le src x) (by norm_num))

private theorem form_nonneg {X : Type*} [AddCommGroup X] [Module ℝ X]
    {G : BilinForm ℝ X} (metric : IsMetric G) (x : X) : 0 ≤ G x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (metric.pos x hx).le

private theorem physical_nonneg (p : Bool) (x : State p) : 0 ≤ physical p x :=
  add_nonneg (form_nonneg (mass_metric p) x.1) (form_nonneg (magnetic_metric p) x.2)

/-- Run the native interval on the source and then reconstruct on the actual destination. -/
def edge (src dst b : Bool) : State src →ₗ[ℝ] State dst := transfer src dst b ∘ₗ advance src

theorem edge_eq_lift (src dst b : Bool) (x : State src) :
    edge src dst b x = lift dst (RemeshingPrimalNeutralControl.edge b (read src x)) := by
  change transfer src dst b (advance src x) = _
  rw [transfer_apply, read_advance]
  rfl

/-- The combined-neutral field lives in each full Whitney coefficient space. -/
def neutral (p : Bool) : State p := lift p RemeshingPrimalNeutralControl.q

theorem neutral_energy (p : Bool) : physical p (neutral p) = 25 / 8 :=
  (physical_lift p _).trans RemeshingPrimalNeutralControl.q_energy

theorem neutral_ne_zero (p : Bool) : neutral p ≠ 0 := by
  intro h
  apply RemeshingPrimalNeutralControl.q_ne_zero
  simpa only [neutral, read_lift, map_zero] using congrArg (read p) h

theorem edge_fixes (src dst b : Bool) : edge src dst b (neutral src) = neutral dst := by
  rw [edge_eq_lift]
  simp only [neutral, read_lift, RemeshingPrimalNeutralControl.edge_fixes_q]

theorem step_moves_neutral (p : Bool) : advance p (neutral p) ≠ neutral p := by
  intro h
  apply RemeshingPrimalNeutralControl.step_moves_q
  simpa only [read_advance, neutral, read_lift] using congrArg (read p) h

def kernelPart (p b : Bool) : State p := lift p (RemeshingPrimalNeutralControl.kernelPart b)

theorem kernel_energy (p b : Bool) : physical p (kernelPart p b) = 1225 / 32 := by
  rw [kernelPart, physical_lift]
  cases b <;> norm_num [RemeshingPrimalNeutralControl.physical, physicalEnergy, model_mass,
    model_magnetic, RemeshingPrimalNeutralControl.kernelPart, weight, RemeshingPrimalNeutralControl.weights,
    RemeshingWhitneyControls.realVec, RemeshingPrimalNeutralControl.magneticDiagonal, Fin.sum_univ_three, Matrix.cons_val_two]

theorem kernel_split (p : Bool) : neutral p = kernelPart p false + kernelPart p true := by
  simp only [neutral, kernelPart, ← map_add, ← RemeshingPrimalNeutralControl.kernel_split]

theorem edge_kills (src dst b : Bool) : edge src dst b (kernelPart src b) = 0 := by
  rw [edge_eq_lift]
  simp only [kernelPart, read_lift, RemeshingPrimalNeutralControl.edge_kills_kernelPart, map_zero]

theorem opposite_edge (src dst b : Bool) : edge src dst (!b) (kernelPart src b) = neutral dst := by
  rw [edge_eq_lift]
  simp only [kernelPart, neutral, read_lift, RemeshingPrimalNeutralControl.opposite_edge_of_kernelPart]

section Graph

variable {V : Type*} (phase : V → Bool) (next : V → Bool → V)

/-- A registered edge records the chosen row and changes the mesh at its destination. -/
structure Edge (v w : V) where
  label : Bool
  destination : next v label = w
  changes_mesh : phase w = !(phase v)

def Available : Prop := ∀ v b, phase (next v b) = !(phase v)

def choose (available : Available phase next) (v : V) (b : Bool) : Edge phase next v (next v b) :=
  ⟨b, rfl, available v b⟩

/-- The full native forms, source intervals, and rectangular transfers on the causal graph. -/
def menu : PhysicalMenu (fun v => Electric (phase v)) (fun v => Magnetic (phase v)) (Edge phase next) where
  mass v := mass (phase v)
  magnetic v := magnetic (phase v)
  massMetric v := mass_metric (phase v)
  magneticMetric v := magnetic_metric (phase v)
  curl v := curl (phase v)
  tau _ _ _ := 1
  advance v _ _ := advance (phase v)
  homogeneous v _ _ := advance_is_synchronized (phase v)
  transfer v w e := transfer (phase v) (phase w) e.label
  contractive v w e x := (physical_contraction (phase v) (phase w) e.label x).trans
    (by
      change (531 / 560 : ℝ) * physical (phase v) x ≤ physical (phase v) x
      linarith only [physical_nonneg (phase v) x])

theorem menu_no_dwell [Nonempty V] : ¬ (menu phase next).HasDwell := by
  intro dwell
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e, _, _⟩ := dwell v
  have h := e.changes_mesh
  cases hv : phase v <;> simp [hv] at h

def word {v w : V} (p : Path (Edge phase next) v w) : List Bool :=
  NeutralPhaseObstruction.Copy.word (fun _ _ e => e.label) p

/-- Every finite sequence of labels can be executed from every starting mesh and causal memory. -/
theorem covers_words (available : Available phase next) (v : V) (bs : List Bool) :
    ∃ (w : V) (p : Path (Edge phase next) v w), word phase next p = bs := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨v, .nil, rfl⟩
  | append_singleton xs b ih =>
    obtain ⟨w, p, h⟩ := ih
    exact ⟨next w b, p.snoc (choose phase next available w b), congrArg (fun l => l ++ [b]) h⟩

theorem read_propagate {v w : V} (p : Path (Edge phase next) v w) (x : State (phase v)) :
    read (phase w) (propagate (menu phase next).action p x) =
      RemeshingPrimalNeutralControl.applyWord (word phase next p) (read (phase v) x) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    rw [RemeshingPhaseCertificate.propagate_snoc]
    change read _ (edge _ _ e.label _) = _
    rw [edge_eq_lift, read_lift, ih]
    simp only [word, NeutralPhaseObstruction.Copy.word, RemeshingPrimalNeutralControl.applyWord, List.foldl_append]
    rfl

/-- After its first remap, the complete native state is the Whitney lift of the registered word. -/
theorem propagate_snoc_word {v u w : V} (p : Path (Edge phase next) v u) (e : Edge phase next u w)
    (x : State (phase v)) :
    propagate (menu phase next).action (p.snoc e) x =
      lift (phase w) (RemeshingPrimalNeutralControl.applyWord (word phase next (p.snoc e)) (read (phase v) x)) := by
  rw [RemeshingPhaseCertificate.propagate_snoc]
  change edge _ _ e.label _ = _
  rw [edge_eq_lift, read_propagate]
  simp only [word, NeutralPhaseObstruction.Copy.word, RemeshingPrimalNeutralControl.applyWord, List.foldl_append]
  rfl

/-- All legal products on all input fields have this squared physical gain, independently of length. -/
theorem path_gain {v w : V} (p : Path (Edge phase next) v w) (x : State (phase v)) :
    physical (phase w) (propagate (menu phase next).action p x) ≤ (7375 / 896 : ℝ) * physical (phase v) x := by
  cases p with
  | nil =>
    change physical (phase v) x ≤ _
    linarith only [physical_nonneg (phase v) x]
  | snoc p e =>
    rw [propagate_snoc_word, physical_lift]
    exact (RemeshingPrimalNeutralControl.all_word_gain _ _).trans
      (mul_le_mul_of_nonneg_left (physical_read_le _ x) (by norm_num))

theorem fixed_section : (menu phase next).FixedSection (fun v => neutral (phase v)) :=
  fun v w e => edge_fixes (phase v) (phase w) e.label

theorem neutral_mem_outgoing_kernel_span (available : Available phase next) (v : V) :
    neutral (phase v) ∈ Submodule.span ℝ (NeutralPhaseObstruction.outgoingKernels (menu phase next).action v) := by
  rw [kernel_split]
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨next v false, choose phase next available v false, edge_kills _ _ false⟩
  · exact Submodule.subset_span ⟨next v true, choose phase next available v true, edge_kills _ _ true⟩

/-- Any finite causal memory allowing both labels fails to admit quadratics descending
on these physical edges, even if positivity is required only on the displayed section. -/
theorem no_finite_causal_quadratic [Fintype V] [Nonempty V] (available : Available phase next)
    (P : (v : V) → BilinForm ℝ (State (phase v))) (symm : ∀ v, (P v).IsSymm)
    (positive : ∀ v, 0 < P v (neutral (phase v)) (neutral (phase v))) :
    ¬ ∀ v w (e : Edge phase next v w) (x : State (phase v)),
      P w ((menu phase next).action v w e x) ((menu phase next).action v w e x) ≤ P v x x :=
  NeutralPhaseObstruction.kernels_obstruct_quadratics (menu phase next).action
    (fun v => neutral (phase v)) P (fixed_section phase next) (neutral_mem_outgoing_kernel_span phase next available)
    symm positive

/-- With uniform physical comparisons, any causal memory has a reachable violating edge.
The horizon counts actual changing-mesh operations and includes the violating operation. -/
theorem bounded_violation (available : Available phase next)
    (P : (v : V) → BilinForm ℝ (State (phase v))) (symm : ∀ v, (P v).IsSymm)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lower : ∀ v x, a * physical (phase v) x ≤ P v x x)
    (upper : ∀ v x, P v x x ≤ b * physical (phase v) x)
    (start : V) (k : ℕ) (horizon : b - (k : ℝ) * (a ^ 2 / (49 * b)) < a) :
    ∃ (v w : V) (p : Path (Edge phase next) start v) (e : Edge phase next v w) (z : State (phase v)),
      p.length < k ∧ (menu phase next).action v w e z = neutral (phase w) ∧
      P v z z < P w (neutral (phase w)) (neutral (phase w)) := by
  let q (v : V) := neutral (phase v)
  have low (v : V) : (25 / 8) * a ≤ P v (q v) (q v) := by
    simpa only [q, neutral_energy, mul_comm a] using lower v (q v)
  have parts (v : V) :
      NeutralPhaseObstruction.BoundedKernelSplit (menu phase next).action q P (b * (1225 / 32)) v := by
    refine ⟨kernelPart (phase v) false, kernelPart (phase v) true, kernel_split _,
      ⟨next v false, choose phase next available v false, edge_kills _ _ false⟩,
      ⟨next v true, choose phase next available v true, edge_kills _ _ true⟩, ?_, ?_⟩ <;>
      simpa only [kernel_energy] using upper v (kernelPart (phase v) _)
  refine NeutralPhaseObstruction.bounded_violation (menu phase next).action q P
    (m := (25 / 8) * a) (B := b * (1225 / 32)) (by positivity) (by positivity)
    (fixed_section phase next) symm low parts start k ?_
  have hu : P start (q start) (q start) ≤ (25 / 8) * b := by
    simpa only [q, neutral_energy, mul_comm b] using upper start (q start)
  have drop : ((25 / 8) * a) ^ 2 / (4 * (b * (1225 / 32))) = (25 / 8) * (a ^ 2 / (49 * b)) := by
    field_simp
    ring
  rw [drop]
  nlinarith only [hu, horizon]

/-- Uniformly comparable descending quadratics fail even on infinite causal refinements. -/
theorem no_uniform_causal_quadratic [Nonempty V] (available : Available phase next)
    (P : (v : V) → BilinForm ℝ (State (phase v))) (symm : ∀ v, (P v).IsSymm)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lower : ∀ v x, a * physical (phase v) x ≤ P v x x)
    (upper : ∀ v x, P v x x ≤ b * physical (phase v) x) :
    ¬ ∀ v w (e : Edge phase next v w) (x : State (phase v)),
      P w ((menu phase next).action v w e x) ((menu phase next).action v w e x) ≤ P v x x := by
  intro descent
  obtain ⟨start⟩ := ‹Nonempty V›
  have hdrop : 0 < a ^ 2 / (49 * b) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (a ^ 2 / (49 * b)))
  have large := (div_lt_iff₀ hdrop).mp hk
  obtain ⟨v, w, _, e, z, _, hz, violation⟩ :=
    bounded_violation phase next available P symm ha hb lower upper start k (by linarith)
  exact violation.not_ge (hz ▸ descent v w e z)

end Graph

/-- On the native two-mesh menu the next phase changes for either transfer label. -/
def nextMesh (p _ : Bool) : Bool := !p
abbrev RegisteredEdge := Edge id nextMesh
def registeredMenu := menu id nextMesh

theorem both_labels_available : Available id nextMesh := fun _ _ => rfl

def refine (b : Bool) : RegisteredEdge false true := choose id nextMesh both_labels_available false b
def coarsen (b : Bool) : RegisteredEdge true false := choose id nextMesh both_labels_available true b

end

end Max.RemeshingWhitneyNoDwell

/-- info: 'Max.RemeshingWhitneyNoDwell.field_dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.field_dimensions

/-- info: 'Max.RemeshingWhitneyNoDwell.advance_is_synchronized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.advance_is_synchronized

/-- info: 'Max.RemeshingWhitneyNoDwell.cfl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.cfl

/-- info: 'Max.RemeshingWhitneyNoDwell.read_advance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.read_advance

/-- info: 'Max.RemeshingWhitneyNoDwell.primal_commutes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.primal_commutes

/-- info: 'Max.RemeshingWhitneyNoDwell.physical_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.physical_contraction

/-- info: 'Max.RemeshingWhitneyNoDwell.edge_eq_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.edge_eq_lift

/-- info: 'Max.RemeshingWhitneyNoDwell.step_moves_neutral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.step_moves_neutral

/-- info: 'Max.RemeshingWhitneyNoDwell.kernel_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.kernel_energy

/-- info: 'Max.RemeshingWhitneyNoDwell.menu_no_dwell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.menu_no_dwell

/-- info: 'Max.RemeshingWhitneyNoDwell.covers_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.covers_words

/-- info: 'Max.RemeshingWhitneyNoDwell.propagate_snoc_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.propagate_snoc_word

/-- info: 'Max.RemeshingWhitneyNoDwell.path_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.path_gain

/-- info: 'Max.RemeshingWhitneyNoDwell.no_finite_causal_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.no_finite_causal_quadratic

/-- info: 'Max.RemeshingWhitneyNoDwell.bounded_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.bounded_violation

/-- info: 'Max.RemeshingWhitneyNoDwell.no_uniform_causal_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwell.no_uniform_causal_quadratic
