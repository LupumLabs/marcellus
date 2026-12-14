import Max.Remeshing.RemeshingWhitneyRotationResetGeometry
import Max.Remeshing.RemeshingWhitneyRotationResetTransfer

/-! # Registered synchronized steps and rectangular Whitney transfers

The native data are ordered by electric and magnetic fields. Grouping the two
fields on each material pair gives the four coordinates of a channel. This
permutation exposes the tensor action on the retained amplitudes.
-/

namespace Max.RemeshingWhitneyRotationReset

set_option autoImplicit false

open Geometry (Component patchFine material)
open NeutralQuadraticEnvelope (Label)
open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)
open scoped Matrix

noncomputable section

/-- Original oriented circulation row on every component of the source mesh. -/
def readE (p : Bool) : Electric p →ₗ[ℝ] FieldAmplitude :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (RemeshingWhitneyNoDwellLocal.readE (patchFine p (i, j))).comp (LinearMap.proj (i, j))

/-- Original oriented flux row on every component of the source mesh. -/
def readB (p : Bool) : Magnetic p →ₗ[ℝ] FieldAmplitude :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (RemeshingWhitneyNoDwellLocal.readB (patchFine p (i, j))).comp (LinearMap.proj (i, j))

private def componentValue (i : Component) : FieldAmplitude →ₗ[ℝ] ℝ :=
  (LinearMap.proj i.2 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i.1 : FieldAmplitude →ₗ[ℝ] (Fin 2 → ℝ))

/-- Reconstruct the normalized affine rotation in the destination edge coordinates. -/
def liftE (p : Bool) : FieldAmplitude →ₗ[ℝ] Electric p :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.liftE (patchFine p i)).comp
    (componentValue i)

/-- Reconstruct constant flux in the destination face coordinates. -/
def liftB (p : Bool) : FieldAmplitude →ₗ[ℝ] Magnetic p :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.liftB (patchFine p i)).comp
    (componentValue i)

@[simp] theorem readE_liftE (p : Bool) (a : FieldAmplitude) : readE p (liftE p a) = a := by
  funext i j
  exact RemeshingWhitneyNoDwellLocal.readE_liftE (patchFine p (i, j)) (a i j)

@[simp] theorem readB_liftB (p : Bool) (a : FieldAmplitude) : readB p (liftB p a) = a := by
  funext i j
  exact RemeshingWhitneyNoDwellLocal.readB_liftB (patchFine p (i, j)) (a i j)

theorem readB_curl (p : Bool) (x : Electric p) : readB p (curl p x) = readE p x := by
  funext i j
  exact RemeshingWhitneyNoDwellLocal.readB_curl (patchFine p (i, j)) (x (i, j))

theorem curl_liftE (p : Bool) (a : FieldAmplitude) : curl p (liftE p a) = liftB p a := by
  funext i
  exact RemeshingWhitneyNoDwellLocal.curl_liftE (patchFine p i) (a i.1 i.2)

def adjoint (p : Bool) : Magnetic p →ₗ[ℝ] Electric p :=
  LinearMap.pi fun i => (RemeshingWhitneyNoDwellLocal.adjoint (patchFine p i) (material i.2)).comp
    (LinearMap.proj i)

theorem mass_adjoint (p : Bool) :
    LinearMap.IsAdjointPair (magnetic p) (mass p) (adjoint p) (curl p) := by
  intro b x
  simp only [mass, magnetic, assemble_apply]
  exact Finset.sum_congr rfl fun i _ => RemeshingWhitneyNoDwellLocal.mass_adjoint
    (patchFine p i) (material i.2) (b i) (x i)

theorem readE_adjoint (p : Bool) (b : Magnetic p) (i : Fin 3) (j : Fin 2) :
    readE p (adjoint p b) i j = material j * readB p b i j :=
  RemeshingWhitneyNoDwellLocal.readE_adjoint (patchFine p (i, j)) (material j) (b (i, j))

private theorem electric_components (a : FieldAmplitude) :
    electricAmpEnergy a = ∑ i : Component, (a i.1 i.2) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [electricAmpEnergy, Fin.sum_univ_two]

private theorem magnetic_components (a : FieldAmplitude) :
    magneticAmpEnergy a = ∑ i : Component, material i.2 * (a i.1 i.2) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp [magneticAmpEnergy, Fin.sum_univ_two, material]

theorem mass_liftE (p : Bool) (a : FieldAmplitude) : mass p (liftE p a) (liftE p a) = electricAmpEnergy a := by
  rw [mass, assemble_apply, electric_components]
  exact Finset.sum_congr rfl fun i _ => RemeshingWhitneyNoDwellLocal.mass_liftE (patchFine p i) (a i.1 i.2)

theorem magnetic_liftB (p : Bool) (a : FieldAmplitude) :
    magnetic p (liftB p a) (liftB p a) = magneticAmpEnergy a := by
  rw [magnetic, assemble_apply, magnetic_components]
  exact Finset.sum_congr rfl fun i _ => RemeshingWhitneyNoDwellLocal.magnetic_liftB (patchFine p i) (material i.2) (a i.1 i.2)

theorem readE_contraction (p : Bool) (x : Electric p) : electricAmpEnergy (readE p x) ≤ mass p x x := by
  rw [mass, assemble_apply, electric_components]
  exact Finset.sum_le_sum fun i _ => RemeshingWhitneyNoDwellLocal.readE_contraction _ (x i)

theorem readB_contraction (p : Bool) (x : Magnetic p) : magneticAmpEnergy (readB p x) ≤ magnetic p x x := by
  rw [magnetic, assemble_apply, magnetic_components]
  exact Finset.sum_le_sum fun i _ => RemeshingWhitneyNoDwellLocal.readB_contraction _
    (Geometry.material_bounds i.2).1 (x i)

/-- The permutation into channel order places both electric entries before both magnetic entries. -/
def pack : (FieldAmplitude × FieldAmplitude) ≃ₗ[ℝ] Amplitude where
  toFun x i := ![x.1 i 0, x.1 i 1, x.2 i 0, x.2 i 1]
  invFun x := (fun i => ![x i 0, x i 1], fun i => ![x i 2, x i 3])
  left_inv x := by apply Prod.ext <;> funext i j <;> fin_cases j <;> rfl
  right_inv x := by funext i j; fin_cases j <;> rfl
  map_add' x y := by funext i j; fin_cases j <;> rfl
  map_smul' c x := by funext i j; fin_cases j <;> rfl

theorem energy_pack (a b : FieldAmplitude) :
    energy (pack (a, b)) = electricAmpEnergy a + magneticAmpEnergy b := by
  simp only [energy, electricAmpEnergy, magneticAmpEnergy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [baseEnergy_coordinates]
  change (a i 0)^2 + (a i 1)^2 + (b i 0)^2 + (7 / 2)*(b i 1)^2 = _
  ring

def read (p : Bool) : State p →ₗ[ℝ] Amplitude := pack.toLinearMap.comp ((readE p).prodMap (readB p))

def lift (p : Bool) : Amplitude →ₗ[ℝ] State p := ((liftE p).prodMap (liftB p)).comp pack.symm.toLinearMap

theorem read_apply (p : Bool) (x : State p) : read p x = pack (readE p x.1, readB p x.2) := rfl

@[simp] theorem lift_pack (p : Bool) (a b : FieldAmplitude) :
    lift p (pack (a, b)) = (liftE p a, liftB p b) := by
  change (liftE p (pack.symm (pack (a, b))).1, liftB p (pack.symm (pack (a, b))).2) = _
  rw [pack.symm_apply_apply]

@[simp] theorem read_lift (p : Bool) (x : Amplitude) : read p (lift p x) = x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := pack.surjective x
  rw [lift_pack, read_apply, readE_liftE, readB_liftB]

theorem physical_lift (p : Bool) (x : Amplitude) : physical p (lift p x) = energy x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := pack.surjective x
  rw [lift_pack, energy_pack]
  exact congrArg₂ (· + ·) (mass_liftE p a) (magnetic_liftB p b)

theorem physical_read_le (p : Bool) (x : State p) : energy (read p x) ≤ physical p x := by
  rw [read_apply, energy_pack]
  exact add_le_add (readE_contraction p x.1) (readB_contraction p x.2)

/-- Both fields use the same channel mixing, evaluated between the native read and native lift. -/
def transferE (src dst : Bool) (l : Label) : Electric src →ₗ[ℝ] Electric dst :=
  liftE dst ∘ₗ fieldMix l ∘ₗ readE src

def transferB (src dst : Bool) (l : Label) : Magnetic src →ₗ[ℝ] Magnetic dst :=
  liftB dst ∘ₗ fieldMix l ∘ₗ readB src

def transfer (src dst : Bool) (l : Label) : State src →ₗ[ℝ] State dst :=
  (transferE src dst l).prodMap (transferB src dst l)

theorem primal_commutes (src dst : Bool) (l : Label) :
    (curl dst).comp (transferE src dst l) = (transferB src dst l).comp (curl src) := by
  apply LinearMap.ext
  intro x
  change curl dst (liftE dst (fieldMix l (readE src x))) = liftB dst (fieldMix l (readB src (curl src x)))
  rw [curl_liftE, readB_curl]

theorem electric_contraction (src dst : Bool) (l : Label) (x : Electric src) :
    mass dst (transferE src dst l x) (transferE src dst l x) ≤ (17 / 25) * mass src x x := by
  change mass dst (liftE dst _) (liftE dst _) ≤ _
  rw [mass_liftE]
  exact (electric_fieldMix_le l _).trans (mul_le_mul_of_nonneg_left (readE_contraction src x) (by norm_num))

theorem magnetic_contraction (src dst : Bool) (l : Label) (x : Magnetic src) :
    magnetic dst (transferB src dst l x) (transferB src dst l x) ≤ (1377 / 1400) * magnetic src x x := by
  change magnetic dst (liftB dst _) (liftB dst _) ≤ _
  rw [magnetic_liftB]
  exact (magnetic_fieldMix_le l _).trans (mul_le_mul_of_nonneg_left (readB_contraction src x) (by norm_num))

theorem passive (src dst : Bool) (l : Label) (x : State src) :
    physical dst (transfer src dst l x) ≤ physical src x := by
  have e := electric_contraction src dst l x.1
  have b := magnetic_contraction src dst l x.2
  change mass dst (transferE src dst l x.1) (transferE src dst l x.1) +
    magnetic dst (transferB src dst l x.2) (transferB src dst l x.2) ≤ mass src x.1 x.1 + magnetic src x.2 x.2
  linarith only [e, b, metric_nonneg (mass_metric src) x.1, metric_nonneg (magnetic_metric src) x.2]

def edge (src dst : Bool) (l : Label) : State src →ₗ[ℝ] State dst :=
  (transfer src dst l).comp (advance src)

private def electricStep (a b : FieldAmplitude) : FieldAmplitude :=
  fun i j => a i j + material j * (b i j - a i j / 2)

private def magneticStep (a b : FieldAmplitude) : FieldAmplitude :=
  fun i j => b i j - (a i j + electricStep a b i j) / 2

private theorem readE_advance (p : Bool) (x : State p) :
    readE p (advance p x).1 = electricStep (readE p x.1) (readB p x.2) := by
  funext i j
  exact RemeshingWhitneyNoDwellLocal.readE_advance (patchFine p (i, j)) (material j) (x.1 (i, j), x.2 (i, j))

private theorem readB_advance (p : Bool) (x : State p) :
    readB p (advance p x).2 = magneticStep (readE p x.1) (readB p x.2) := by
  funext i j
  change _ = readB p x.2 i j - (readE p x.1 i j + electricStep _ _ i j) / 2
  rw [← readE_advance]
  exact RemeshingWhitneyNoDwellLocal.readB_advance (patchFine p (i, j)) (material j) (x.1 (i, j), x.2 (i, j))

private theorem pack_step_transfer (l : Label) (e b : FieldAmplitude) :
    pack (fieldMix l (electricStep e b), fieldMix l (magneticStep e b)) = ampAction l (pack (e, b)) := by
  funext i j
  rw [ampAction_apply]
  fin_cases j
  all_goals first | change fieldMix l (electricStep e b) i 0 = _ | change fieldMix l (magneticStep e b) i 0 = _
  all_goals
    rw [fieldMix_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (fun v : ℝ => channelMatrix l i k * v)
    norm_num [electricStep, magneticStep, material, baseAction_apply, baseMatrix, pack,
      Fin.sum_univ_four, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three]
    ring

/-- The factorization holds on the entire source, including its native read kernel. -/
theorem edge_factor (src dst : Bool) (l : Label) (x : State src) :
    edge src dst l x = lift dst (ampAction l (read src x)) := by
  rw [read_apply, ← pack_step_transfer, lift_pack, ← readE_advance, ← readB_advance]
  rfl

/-- A legal edge records its transfer label and the required change of native mesh. -/
structure RegisteredEdge (p q : Bool) where
  label : Label
  changes_mesh : q = !p

def chooseEdge (p : Bool) (l : Label) : RegisteredEdge p (!p) := ⟨l, rfl⟩

/-- There are exactly the two registered choices at each phase, both directed to the other mesh. -/
def registeredChoices (p : Bool) : RegisteredEdge p (!p) ≃ Label where
  toFun e := e.label
  invFun := chooseEdge p
  left_inv _ := rfl
  right_inv _ := rfl

theorem no_same_mesh (p : Bool) : IsEmpty (RegisteredEdge p p) := by
  constructor
  intro e
  have h := e.changes_mesh
  cases p <;> contradiction

def registeredMenu : RemeshingNeutralPhase.PhysicalMenu Electric Magnetic RegisteredEdge where
  mass := mass
  magnetic := magnetic
  massMetric := mass_metric
  magneticMetric := magnetic_metric
  curl := curl
  tau _ _ _ := 1
  advance p _ _ := advance p
  homogeneous p _ _ := advance_is_synchronized p
  transfer p q e := transfer p q e.label
  contractive p q e := passive p q e.label

theorem registered_action (p q : Bool) (e : RegisteredEdge p q) :
    registeredMenu.action p q e = edge p q e.label := rfl

def word {s v : Bool} : Path RegisteredEdge s v → List Label
  | .nil => []
  | .snoc h e => word h ++ [e.label]

theorem covers_words (s : Bool) (labels : List Label) :
    ∃ v, ∃ h : Path RegisteredEdge s v, word h = labels := by
  induction labels using List.reverseRecOn with
  | nil => exact ⟨s, .nil, rfl⟩
  | append_singleton ls l ih =>
    obtain ⟨v, h, rfl⟩ := ih
    exact ⟨!v, h.snoc (chooseEdge v l), rfl⟩

theorem read_propagate {s v : Bool} (h : Path RegisteredEdge s v) (x : State s) :
    read v (propagate registeredMenu.action h x) = run (word h) (read s x) := by
  induction h with
  | nil => rfl
  | snoc h e ih =>
    rw [RemeshingPhaseCertificate.propagate_snoc, registered_action, edge_factor, read_lift, ih]
    exact (run_snoc _ _ _).symm

/-- Every nonempty native path is the actual Whitney lift of its amplitude word. -/
theorem propagate_snoc {s v w : Bool} (h : Path RegisteredEdge s v) (e : RegisteredEdge v w) (x : State s) :
    propagate registeredMenu.action (h.snoc e) x = lift w (run (word (h.snoc e)) (read s x)) := by
  rw [RemeshingPhaseCertificate.propagate_snoc, registered_action, edge_factor, read_propagate]
  exact congrArg (lift w) (run_snoc _ _ _).symm

/-- Fine-only edge mode carrying opposite child-face curls. -/
def fineProbe : State true :=
  (fun i => if h : i = (0, 0) then by
    subst i
    exact RemeshingWhitneyNoDwellLocal.fineHighElectric
  else 0, 0)

theorem fine_probe_curl : curl true fineProbe.1 ≠ 0 := by
  intro hz
  have h : RemeshingWhitneyNoDwellLocal.curl true RemeshingWhitneyNoDwellLocal.fineHighElectric = 0 :=
    congrFun hz (0, 0)
  have s := RemeshingWhitneyNoDwellLocal.fine_high_stiffness 1
  rw [StaggeredLeapfrog.stiffness_apply, h, map_zero,
    RemeshingWhitneyNoDwellLocal.fine_high_mass] at s
  norm_num at s

theorem fine_probe_read : read true fineProbe = 0 := by
  have he : readE true fineProbe.1 = 0 := by
    funext i j
    change RemeshingWhitneyNoDwellLocal.readE _ (fineProbe.1 (i, j)) = 0
    by_cases h : (i, j) = ((0, 0) : Component)
    · have hi := congrArg Prod.fst h
      have hj := congrArg Prod.snd h
      dsimp only at hi hj
      subst i
      subst j
      exact RemeshingWhitneyNoDwellLocal.fine_high_readE
    · simp only [fineProbe, dif_neg h, map_zero]
  rw [read_apply, he]
  change pack (0, readB true 0) = 0
  rw [map_zero]
  exact pack.map_zero

theorem fine_probe_timed_step :
    ((advance true fineProbe).1 (0, 0), (advance true fineProbe).2 (0, 0)) =
      (0, -(1 / 2 : ℝ) • RemeshingWhitneyNoDwellLocal.fineHighMagnetic) :=
  RemeshingWhitneyNoDwellControls.fine_probe_timed_step

theorem fine_probe_erased (l : Label) : edge true false l fineProbe = 0 := by
  rw [edge_factor, fine_probe_read, map_zero, map_zero]

end
end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.edge_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.edge_factor

/-- info: 'Max.RemeshingWhitneyRotationReset.passive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.passive

/-- info: 'Max.RemeshingWhitneyRotationReset.propagate_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.propagate_snoc

/-- info: 'Max.RemeshingWhitneyRotationReset.fine_probe_erased' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.fine_probe_erased

/-- info: 'Max.RemeshingWhitneyRotationReset.primal_commutes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.primal_commutes

/-- info: 'Max.RemeshingWhitneyRotationReset.electric_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.electric_contraction

/-- info: 'Max.RemeshingWhitneyRotationReset.magnetic_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.magnetic_contraction

/-- info: 'Max.RemeshingWhitneyRotationReset.fine_probe_timed_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.fine_probe_timed_step
