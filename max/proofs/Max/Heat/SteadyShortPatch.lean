import Max.Heat.IdealShortLimit

/-!
# Reduced steady equations for a sparse set of ideal shorts

Old steady replays and unit-drive responses are in the original face frame.
Setting the selected resistances to zero can make the reduced action singular.
The reduced solutions still give exactly the ideal steady currents.
-/

namespace Max.SteadyShortPatch

open CurrentCertificate (Circuit finiteSum)
open IdealShortLimit (IdealSteady ShortDirection idealResistance resistancePair)
open SteadyDriveResponse (Balanced driveWork)
open SteadyResistanceUpdate
  (resistance resistance_pos unitDrive unitResponse unitVoltage
    unitFaceResponse_of_steady resistance_mul_replay resistance_mul_unitResponse
    weightedInner_replay_of_balanced weightedInner_self_eq_heat weightedInner_smul_left
    weightedInner_sub_left heat_eq_zero_iff)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces k : ℕ}
variable {c : Circuit cells electrodes faces}

/-- The edits set the resistance of distinct original faces to zero. -/
structure ShortPatch (c : Circuit cells electrodes faces) (k : ℕ) where
  index : Fin k ↪ Fin faces

namespace ShortPatch

variable (patch : ShortPatch c k)

private abbrev Potentials (cells : ℕ) := Fin cells → ℚ
private abbrev Columns (cells k : ℕ) := Fin k → (Fin cells → ℚ)

def shorted : Finset (Fin faces) := Finset.univ.map patch.index

theorem mem_shorted {f : Fin faces} : f ∈ patch.shorted ↔ ∃ i, patch.index i = f := by
  simp [shorted]

@[simp] theorem index_mem_shorted (i : Fin k) : patch.index i ∈ patch.shorted :=
  patch.mem_shorted.mpr ⟨i, rfl⟩

def columnCircuit (i : Fin k) : Circuit cells electrodes faces := unitDrive c (patch.index i)

/-- Restrict an original current to the registered shorted faces, in patch order. -/
def restrict : (Fin faces → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
  LinearMap.pi fun i => LinearMap.proj (patch.index i)

@[simp] theorem restrict_apply (j : Fin faces → ℚ) (i : Fin k) :
    patch.restrict j i = j (patch.index i) := rfl

/-- The current increment from reinstating each removed voltage drop on the old circuit. -/
def responseMap (base : Potentials cells) (column : Columns cells k) :
    (Fin k → ℚ) →ₗ[ℚ] (Fin faces → ℚ) :=
  ∑ i, (resistance c (patch.index i) • LinearMap.proj i).smulRight
    (unitResponse c (patch.index i) base (column i))

theorem responseMap_apply (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) :
    patch.responseMap base column x =
      ∑ i, (resistance c (patch.index i) * x i) • unitResponse c (patch.index i) base (column i) := by
  simp only [responseMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- The consistency equation makes the reconstructed current agree with the patch vector. -/
def systemAction (base : Potentials cells) (column : Columns cells k) :
    (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
  LinearMap.id - patch.restrict.comp (patch.responseMap base column)

theorem systemAction_apply (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ)
    (j : Fin k) :
    patch.systemAction base column x j =
      x j - ∑ i, (resistance c (patch.index i) * x i) *
        unitResponse c (patch.index i) base (column i) (patch.index j) := by
  simp only [systemAction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    Pi.sub_apply, restrict_apply, responseMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def systemRhs (base : Potentials cells) : Fin k → ℚ := patch.restrict (c.replay base)

@[simp] theorem systemRhs_apply (base : Potentials cells) (i : Fin k) :
    patch.systemRhs base i = c.replay base (patch.index i) := rfl

def current (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) : Fin faces → ℚ :=
  c.replay base + patch.responseMap base column x

private def potentialCorrection (base : Potentials cells) (column : Columns cells k)
    (x : Fin k → ℚ) : Potentials cells :=
  ∑ i, (resistance c (patch.index i) * x i) • (column i - base)

def potential (base : Potentials cells) (column : Columns cells k) (x : Fin k → ℚ) :
    Potentials cells :=
  base + patch.potentialCorrection base column x

theorem system_iff_restrict_current {base : Potentials cells} {column : Columns cells k}
    {x : Fin k → ℚ} :
    patch.systemAction base column x = patch.systemRhs base ↔
      patch.restrict (patch.current base column x) = x := by
  simp only [systemAction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    systemRhs, current, map_add]
  rw [sub_eq_iff_eq_add, eq_comm]

theorem current_at_edit {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (system : patch.systemAction base column x = patch.systemRhs base) (i : Fin k) :
    patch.current base column x (patch.index i) = x i :=
  congrFun (patch.system_iff_restrict_current.mp system) i

private def outflowMap (c : Circuit cells electrodes faces) :
    (Fin faces → ℚ) →ₗ[ℚ] (Fin cells → ℚ) := (Matrix.of c.incidence).mulVecLin

private theorem outflowMap_apply (c : Circuit cells electrodes faces) (i : Fin faces → ℚ) :
    outflowMap c i = c.outflow i := by
  funext v
  simp [outflowMap, Circuit.outflow, finiteSum, List.sum_ofFn, Matrix.mulVec, dotProduct]

private def gradientMap (c : Circuit cells electrodes faces) :
    (Fin cells → ℚ) →ₗ[ℚ] (Fin faces → ℚ) :=
  (Matrix.of (fun f v => c.incidence v f)).mulVecLin

private theorem gradientMap_apply (c : Circuit cells electrodes faces) (p : Fin cells → ℚ) :
    gradientMap c p = c.gradient p := by
  funext f
  simp [gradientMap, Circuit.gradient_eq_incidence_sum, finiteSum, List.sum_ofFn,
    Matrix.mulVec, dotProduct, mul_comm]

private theorem response_balanced {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (x : Fin k → ℚ) : Balanced c (patch.responseMap base column x) := by
  have balanced (i : Fin k) :
      c.outflow (unitResponse c (patch.index i) base (column i)) = 0 :=
    funext (unitFaceResponse_of_steady c (patch.index i) hbase (hcolumn i)).balanced
  intro v
  rw [← outflowMap_apply, responseMap_apply, map_sum]
  simp [map_smul, outflowMap_apply, balanced]

private theorem current_feasible {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (x : Fin k → ℚ) : c.Feasible (patch.current base column x) := by
  intro v
  rw [← outflowMap_apply, current, map_add, Pi.add_apply, outflowMap_apply, outflowMap_apply,
    hbase v, patch.response_balanced hbase hcolumn x v, add_zero]

private def removedVoltage (x : Fin k → ℚ) (f : Fin faces) : ℚ :=
  ∑ i, (resistance c (patch.index i) * x i) * unitVoltage (patch.index i) f

private theorem removedVoltage_restrict (j : Fin faces → ℚ) (f : Fin faces) :
    patch.removedVoltage (patch.restrict j) f =
      (resistance c f - idealResistance c patch.shorted f) * j f := by
  by_cases hf : f ∈ patch.shorted
  · obtain ⟨a, rfl⟩ := patch.mem_shorted.mp hf
    rw [removedVoltage, Finset.sum_eq_single a]
    · simp [unitVoltage, idealResistance]
    · intro i _ hi
      have hne : patch.index a ≠ patch.index i := fun h => hi (patch.index.injective h).symm
      simp [unitVoltage, hne]
    · simp
  · have hne (i : Fin k) : f ≠ patch.index i := fun h => hf (patch.mem_shorted.mpr ⟨i, h.symm⟩)
    simp [removedVoltage, unitVoltage, hne, idealResistance, hf]

private theorem response_constitutive (base : Potentials cells) (column : Columns cells k)
    (x : Fin k → ℚ) (f : Fin faces) :
    resistance c f * patch.responseMap base column x f =
      c.gradient (patch.potentialCorrection base column x) f + patch.removedVoltage x f := by
  rw [responseMap_apply, ← gradientMap_apply]
  simp only [potentialCorrection, removedVoltage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, gradientMap_apply, Pi.smul_apply, smul_eq_mul, ← mul_add,
    mul_left_comm (resistance c f), resistance_mul_unitResponse]

private theorem current_constitutive (base : Potentials cells) (column : Columns cells k)
    (x : Fin k → ℚ) (f : Fin faces) :
    resistance c f * patch.current base column x f =
      c.gradient (patch.potential base column x) f + c.offset f + patch.removedVoltage x f := by
  simp only [current, potential, Pi.add_apply, mul_add, resistance_mul_replay, response_constitutive]
  have hGrad := congrFun (map_add (gradientMap c) base (patch.potentialCorrection base column x)) f
  simp only [gradientMap_apply, Pi.add_apply] at hGrad
  rw [hGrad]
  ring

/-- A reduced solution yields the original cell balances and the ideal law on every original face. -/
theorem replay_from_system {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (system : patch.systemAction base column x = patch.systemRhs base) :
    IdealSteady c patch.shorted (patch.current base column x) ∧
      ∀ f, idealResistance c patch.shorted f * patch.current base column x f =
        c.gradient (patch.potential base column x) f + c.offset f := by
  have law (f : Fin faces) :
      idealResistance c patch.shorted f * patch.current base column x f =
        c.gradient (patch.potential base column x) f + c.offset f := by
    have h := patch.current_constitutive base column x f
    have hRemoved := patch.removedVoltage_restrict (patch.current base column x) f
    rw [patch.system_iff_restrict_current.mp system] at hRemoved
    rw [hRemoved] at h
    linarith only [h]
  exact ⟨IdealShortLimit.idealSteady_iff_replay.mpr
    ⟨patch.current_feasible hbase hcolumn x, patch.potential base column x, law⟩, law⟩

theorem idealSteady_of_system {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (system : patch.systemAction base column x = patch.systemRhs base) :
    IdealSteady c patch.shorted (patch.current base column x) :=
  (patch.replay_from_system hbase hcolumn system).1

private def weightedPair (c : Circuit cells electrodes faces) (j : Fin faces → ℚ) :
    Module.Dual ℚ (Fin faces → ℚ) where
  toFun i := c.weightedInner i j
  map_add' i i' := by
    rw [c.weightedInner_comm (i + i') j, c.weightedInner_add_right,
      c.weightedInner_comm j i, c.weightedInner_comm j i']
  map_smul' a i := weightedInner_smul_left c a i j

private theorem weightedPair_apply (c : Circuit cells electrodes faces) (i j : Fin faces → ℚ) :
    weightedPair c j i = c.weightedInner i j := rfl

private theorem response_pair {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (x : Fin k → ℚ) {j : Fin faces → ℚ} (hj : Balanced c j) :
    c.weightedInner (patch.responseMap base column x) j =
      ∑ i, resistance c (patch.index i) * x i * j (patch.index i) := by
  rw [← weightedPair_apply, responseMap_apply, map_sum]
  simp only [map_smul, weightedPair_apply, smul_eq_mul,
    fun i => (unitFaceResponse_of_steady c (patch.index i) hbase (hcolumn i)).pair j hj]

private theorem current_pair {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (x : Fin k → ℚ) {j : Fin faces → ℚ} (hj : Balanced c j) :
    c.weightedInner (patch.current base column x) j =
      driveWork c.offset j + ∑ i, resistance c (patch.index i) * x i * j (patch.index i) := by
  rw [← weightedPair_apply, current, map_add, weightedPair_apply, weightedPair_apply,
    weightedInner_replay_of_balanced c base hj, patch.response_pair hbase hcolumn x hj]

private theorem oldPair_sub_idealPair (i j : Fin faces → ℚ) :
    c.weightedInner i j - resistancePair (idealResistance c patch.shorted) i j =
      ∑ a, resistance c (patch.index a) * i (patch.index a) * j (patch.index a) := by
  calc
    _ = ∑ f, patch.removedVoltage (patch.restrict i) f * j f := by
      simp only [Circuit.weightedInner, finiteSum, List.sum_ofFn, resistancePair,
        ← Finset.sum_sub_distrib, patch.removedVoltage_restrict, div_eq_mul_inv, resistance]
      exact Finset.sum_congr rfl fun f _ => by ring
    _ = _ := by
      simp only [removedVoltage, Finset.sum_mul, restrict_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [unitVoltage, mul_ite, ite_mul]

/-- The positive old metric is definite even when the ideal metric has a kernel. -/
private theorem eq_of_outflow_of_pair {i j : Fin faces → ℚ}
    (hOut : c.outflow i = c.outflow j)
    (hPair : ∀ d, Balanced c d → c.weightedInner i d = c.weightedInner j d) : i = j := by
  let d := i - j
  have hBalanced : Balanced c d := by
    intro v
    change c.outflow (i - j) v = 0
    rw [c.outflow_sub_current, hOut, sub_self, Pi.zero_apply]
  have hHeat : c.heat d = 0 := by
    rw [← weightedInner_self_eq_heat]
    change c.weightedInner (i - j) d = 0
    rw [weightedInner_sub_left, hPair d hBalanced, sub_self]
  exact sub_eq_zero.mp ((heat_eq_zero_iff c d).mp hHeat)

/-- Every ideal steady current reconstructs from its own shorted-face coordinates. -/
theorem system_of_idealSteady {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    {i : Fin faces → ℚ} (hi : IdealSteady c patch.shorted i) :
    patch.systemAction base column (patch.restrict i) = patch.systemRhs base ∧
      patch.current base column (patch.restrict i) = i := by
  have hCurrent : patch.current base column (patch.restrict i) = i := by
    apply eq_of_outflow_of_pair
    · funext v
      exact (patch.current_feasible hbase hcolumn (patch.restrict i) v).trans (hi.feasible v).symm
    · intro j hj
      rw [patch.current_pair hbase hcolumn _ hj]
      simpa [hi.work j hj, add_comm] using (sub_eq_iff_eq_add.mp (patch.oldPair_sub_idealPair i j)).symm
  exact ⟨patch.system_iff_restrict_current.mpr (congrArg patch.restrict hCurrent), hCurrent⟩

/-- Reconstruction and restriction give inverse maps on the two solution sets. -/
def solutionEquiv {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i)) :
    {x // patch.systemAction base column x = patch.systemRhs base} ≃
      {i // IdealSteady c patch.shorted i} where
  toFun x := ⟨patch.current base column x, patch.idealSteady_of_system hbase hcolumn x.property⟩
  invFun i := ⟨patch.restrict i, (patch.system_of_idealSteady hbase hcolumn i.property).1⟩
  left_inv x := Subtype.ext (patch.system_iff_restrict_current.mp x.property)
  right_inv i := Subtype.ext (patch.system_of_idealSteady hbase hcolumn i.property).2

/-- A dependency among the weighted response columns is fixed by the reduced action. -/
theorem systemAction_of_response_eq_zero {base : Potentials cells} {column : Columns cells k}
    {x : Fin k → ℚ} (hZero : patch.responseMap base column x = 0) :
    patch.systemAction base column x = x := by
  simp [systemAction, hZero]

theorem kernel_iff_restrict_response {base : Potentials cells} {column : Columns cells k}
    {x : Fin k → ℚ} :
    patch.systemAction base column x = 0 ↔ patch.restrict (patch.responseMap base column x) = x := by
  simp only [systemAction, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero]
  exact eq_comm

private theorem zeroOutside_of_zeroPair {j : Fin faces → ℚ}
    (hPair : resistancePair (idealResistance c patch.shorted) j j = 0) :
    ∀ f ∉ patch.shorted, j f = 0 := by
  have hNonneg (f : Fin faces) : 0 ≤ idealResistance c patch.shorted f * j f * j f := by
    rw [mul_assoc]
    by_cases hf : f ∈ patch.shorted
    · simp [idealResistance, hf]
    · exact mul_nonneg (by simpa [idealResistance, hf] using (resistance_pos c f).le)
        (mul_self_nonneg _)
  intro f hf
  have hTerms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e (_ : e ∈ Finset.univ) => hNonneg e)).mp hPair
  have hTerm : resistance c f * (j f)^2 = 0 := by
    simpa only [idealResistance, if_neg hf, mul_assoc, pow_two] using hTerms f (Finset.mem_univ f)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hTerm).resolve_left (resistance_pos c f).ne')

/-- The homogeneous reduced solutions lift to balanced currents supported on the short set. -/
theorem shortDirection_of_kernel {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    {x : Fin k → ℚ} (hKernel : patch.systemAction base column x = 0) :
    ShortDirection c patch.shorted (patch.responseMap base column x) := by
  let j := patch.responseMap base column x
  have hj : Balanced c j := patch.response_balanced hbase hcolumn x
  have hCoords (a : Fin k) : j (patch.index a) = x a :=
    congrFun (patch.kernel_iff_restrict_response.mp hKernel) a
  have hOld : c.weightedInner j j = ∑ a, resistance c (patch.index a) * j (patch.index a) * j (patch.index a) := by
    rw [patch.response_pair hbase hcolumn x hj]
    exact Finset.sum_congr rfl fun a _ => by rw [hCoords a]
  have hDifference := patch.oldPair_sub_idealPair j j
  rw [hOld] at hDifference
  exact ⟨hj, patch.zeroOutside_of_zeroPair (by linarith only [hDifference])⟩

/-- Restricting a physical short direction yields its homogeneous reduced solution. -/
theorem kernel_of_shortDirection {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    {j : Fin faces → ℚ} (hj : ShortDirection c patch.shorted j) :
    patch.systemAction base column (patch.restrict j) = 0 ∧
      patch.responseMap base column (patch.restrict j) = j := by
  have hCurrent : patch.responseMap base column (patch.restrict j) = j := by
    apply eq_of_outflow_of_pair
    · funext v
      exact (patch.response_balanced hbase hcolumn (patch.restrict j) v).trans (hj.balanced v).symm
    · intro d hd
      have hIdeal : resistancePair (idealResistance c patch.shorted) j d = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        by_cases hf : f ∈ patch.shorted
        · simp [idealResistance, hf]
        · simp [hj.zeroOutside f hf]
      have hPair := patch.oldPair_sub_idealPair j d
      rw [hIdeal, sub_zero] at hPair
      rw [patch.response_pair hbase hcolumn _ hd]
      exact hPair.symm
  exact ⟨patch.kernel_iff_restrict_response.mpr (congrArg patch.restrict hCurrent), hCurrent⟩

/-- Balanced currents supported on the short set form a subspace of original face currents. -/
def shortDirectionSpace : Submodule ℚ (Fin faces → ℚ) where
  carrier := {j | ShortDirection c patch.shorted j}
  zero_mem' := by
    constructor
    · intro v
      rw [← outflowMap_apply, map_zero, Pi.zero_apply]
    · simp
  add_mem' {i j} hi hj := by
    constructor
    · intro v
      rw [← outflowMap_apply, map_add, Pi.add_apply, outflowMap_apply, outflowMap_apply,
        hi.balanced v, hj.balanced v, add_zero]
    · intro f hf
      simp [hi.zeroOutside f hf, hj.zeroOutside f hf]
  smul_mem' a j hj := by
    constructor
    · intro v
      rw [← outflowMap_apply, map_smul, Pi.smul_apply, outflowMap_apply, hj.balanced v, smul_zero]
    · intro f hf
      simp [hj.zeroOutside f hf]

/-- Lifting and restriction identify the reduced kernel with the physical short directions. -/
def kernelEquiv {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i)) :
    (patch.systemAction base column).ker ≃ₗ[ℚ] patch.shortDirectionSpace where
  toFun x := ⟨patch.responseMap base column x.val,
    patch.shortDirection_of_kernel hbase hcolumn (LinearMap.mem_ker.mp x.property)⟩
  invFun j := ⟨patch.restrict j.val,
    LinearMap.mem_ker.mpr (patch.kernel_of_shortDirection hbase hcolumn j.property).1⟩
  left_inv x := Subtype.ext (patch.kernel_iff_restrict_response.mp (LinearMap.mem_ker.mp x.property))
  right_inv j := Subtype.ext (patch.kernel_of_shortDirection hbase hcolumn j.property).2
  map_add' x y := Subtype.ext ((patch.responseMap base column).map_add x.val y.val)
  map_smul' a x := Subtype.ext ((patch.responseMap base column).map_smul a x.val)

/-- A row annihilating the reduced action but separating the load proves infeasibility. -/
theorem no_idealSteady_of_leftNull {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (row : Module.Dual ℚ (Fin k → ℚ))
    (hrow : row.comp (patch.systemAction base column) = 0) (hRhs : row (patch.systemRhs base) ≠ 0) :
    ¬ ∃ i, IdealSteady c patch.shorted i := by
  rintro ⟨i, hi⟩
  have hSystem := (patch.system_of_idealSteady hbase hcolumn hi).1
  apply hRhs
  rw [← hSystem]
  exact LinearMap.congr_fun hrow (patch.restrict i)

/-- A rational left-null certificate exists whenever the ideal steady equations are incompatible. -/
theorem not_exists_idealSteady_iff_leftNull {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i)) :
    (¬ ∃ i, IdealSteady c patch.shorted i) ↔
      ∃ row : Module.Dual ℚ (Fin k → ℚ),
        row.comp (patch.systemAction base column) = 0 ∧ row (patch.systemRhs base) ≠ 0 := by
  constructor
  · intro noSteady
    let A := patch.systemAction base column
    have outside : patch.systemRhs base ∉ A.range := by
      rintro ⟨x, hx⟩
      exact noSteady ⟨_, patch.idealSteady_of_system hbase hcolumn hx⟩
    obtain ⟨row, hRhs, hrow⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    refine ⟨row, LinearMap.ext fun x => ?_, hRhs⟩
    have hz : row (A x) ∈ A.range.map row :=
      Submodule.mem_map.mpr ⟨A x, ⟨x, rfl⟩, rfl⟩
    rwa [hrow, Submodule.mem_bot] at hz
  · rintro ⟨row, hrow, hRhs⟩
    exact patch.no_idealSteady_of_leftNull hbase hcolumn row hrow hRhs

/-- A row factor through the reduced action computes the same target on every ideal current. -/
theorem target_eq_of_row {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (target : Module.Dual ℚ (Fin faces → ℚ)) (row : Module.Dual ℚ (Fin k → ℚ))
    (hrow : row.comp (patch.systemAction base column) = target.comp (patch.responseMap base column))
    {i : Fin faces → ℚ} (hi : IdealSteady c patch.shorted i) :
    target i = target (c.replay base) + row (patch.systemRhs base) := by
  obtain ⟨hSystem, hCurrent⟩ := patch.system_of_idealSteady hbase hcolumn hi
  rw [← hCurrent, current, map_add]
  congr 1
  exact (LinearMap.congr_fun hrow (patch.restrict i)).symm.trans (congrArg row hSystem)

/-- A row factor exists exactly when the target vanishes on every physical short direction. -/
theorem target_row_iff_annihilates_shortDirections {base : Potentials cells} {column : Columns cells k}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (target : Module.Dual ℚ (Fin faces → ℚ)) :
    (∃ row : Module.Dual ℚ (Fin k → ℚ),
      row.comp (patch.systemAction base column) = target.comp (patch.responseMap base column)) ↔
      ∀ j, ShortDirection c patch.shorted j → target j = 0 := by
  constructor
  · rintro ⟨row, hrow⟩ j hj
    obtain ⟨hKernel, hCurrent⟩ := patch.kernel_of_shortDirection hbase hcolumn hj
    have hFactor := (LinearMap.congr_fun hrow (patch.restrict j)).symm
    simpa only [LinearMap.comp_apply, hKernel, hCurrent, map_zero] using hFactor
  · intro h
    have inRange : target.comp (patch.responseMap base column) ∈
        (patch.systemAction base column).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro x hx
      exact h _ (patch.shortDirection_of_kernel hbase hcolumn (LinearMap.mem_ker.mp hx))
    obtain ⟨row, hrow⟩ := inRange
    exact ⟨row, hrow⟩

/-- With one feasible reduced solve, a unique target is equivalent to a row certificate. -/
theorem target_unique_iff_row {base : Potentials cells} {column : Columns cells k} {x : Fin k → ℚ}
    (hbase : c.Steady base) (hcolumn : ∀ i, (patch.columnCircuit i).Steady (column i))
    (hSystem : patch.systemAction base column x = patch.systemRhs base)
    (target : Module.Dual ℚ (Fin faces → ℚ)) :
    (∀ i, IdealSteady c patch.shorted i → target i = target (patch.current base column x)) ↔
      ∃ row : Module.Dual ℚ (Fin k → ℚ),
        row.comp (patch.systemAction base column) = target.comp (patch.responseMap base column) :=
  (IdealShortLimit.target_unique_iff (patch.idealSteady_of_system hbase hcolumn hSystem) target).trans
    (patch.target_row_iff_annihilates_shortDirections hbase hcolumn target).symm

/-- With no shorted faces, the sole ideal current is the original replay. -/
theorem idealSteady_iff_replay_of_empty (patch : ShortPatch c 0)
    {base : Potentials cells} (hbase : c.Steady base) {i : Fin faces → ℚ} :
    IdealSteady c patch.shorted i ↔ i = c.replay base := by
  let column : Columns cells 0 := Fin.elim0
  have hcolumn (a : Fin 0) : (patch.columnCircuit a).Steady (column a) := a.elim0
  have hCurrent (x : Fin 0 → ℚ) : patch.current base column x = c.replay base := by
    rw [Subsingleton.elim x (0 : Fin 0 → ℚ), current, map_zero, add_zero]
  constructor
  · intro hi
    exact (patch.system_of_idealSteady hbase hcolumn hi).2.symm.trans (hCurrent _)
  · rintro rfl
    rw [← hCurrent 0]
    exact patch.idealSteady_of_system hbase hcolumn (Subsingleton.elim _ _)

end ShortPatch

end Max.SteadyShortPatch

/-- info: 'Max.SteadyShortPatch.ShortPatch.replay_from_system' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.replay_from_system

/-- info: 'Max.SteadyShortPatch.ShortPatch.solutionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.solutionEquiv

/-- info: 'Max.SteadyShortPatch.ShortPatch.kernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.kernelEquiv

/-- info: 'Max.SteadyShortPatch.ShortPatch.not_exists_idealSteady_iff_leftNull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.not_exists_idealSteady_iff_leftNull

/-- info: 'Max.SteadyShortPatch.ShortPatch.target_eq_of_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.target_eq_of_row

/-- info: 'Max.SteadyShortPatch.ShortPatch.target_unique_iff_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatch.ShortPatch.target_unique_iff_row
