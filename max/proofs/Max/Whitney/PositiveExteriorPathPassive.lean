import Max.Whitney.PositiveExteriorPathModel

/-! The physical child blocks, signed seam registration, and unit-metric passivity of the positive exterior path. -/

namespace Max.PositiveExteriorPath

open PassiveExteriorFamily (energy euclidean euclidean_self energy_nonneg scalarMetric)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

private theorem sum_ports (f : Port → ℝ) : ∑ p, f p = f .a + f .b + f .c := by
  have h : (Finset.univ : Finset Port) = {.a, .b, .c} := by decide
  rw [h]
  simp [add_assoc]

private theorem vertex_energy (F : Path n) (j : Fin n) (x : Port → ℝ) :
    energy x = x (port F j .a)^2 + x (port F j .b)^2 + x (port F j .c)^2 := by
  have hp : Function.Involutive (port F j) := port_involutive F j
  let p : Equiv.Perm Port := hp.toPerm (port F j)
  exact (Equiv.sum_comp p (fun i => x i ^ 2)).symm.trans (sum_ports (fun i => x (p i) ^ 2))

/-- Edge signs belong to the seam. The child uses only the magnitude of its incoming edge. -/
def edgeSign (a : ℝ) : ℝ := if a < 0 then -1 else 1

theorem edgeSign_sq (a : ℝ) : edgeSign a ^ 2 = 1 := by
  unfold edgeSign
  split <;> norm_num

theorem edgeSign_mul_abs (a : ℝ) : edgeSign a * |a| = a := by
  unfold edgeSign
  split <;> rename_i h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (le_of_not_gt h)]

/-- The root has no incoming edge. Each other child uses the edge to its predecessor. -/
def incomingAttenuation (F : Path n) (j : Fin n) : ℝ :=
  if j = 0 then 0 else |coeff F (j.val - 1)|

theorem incoming_attenuation_range (F : Path n) (j : Fin n) :
    incomingAttenuation F j ∈ Set.Icc 0 (1 / 2 : ℝ) := by
  by_cases h : j = 0
  · norm_num [incomingAttenuation, h]
  · rw [incomingAttenuation, if_neg h]
    exact ⟨abs_nonneg _, coeff_bound F _⟩

theorem incoming_attenuation_pos (F : Path n) (j : Fin n) (h : j ≠ 0) :
    0 < incomingAttenuation F j := by
  have hj : 0 < j.val := Nat.pos_of_ne_zero fun hz => h (Fin.ext hz)
  have hlt := j.isLt
  rw [incomingAttenuation, if_neg h]
  exact abs_pos.mpr (coeff_ne F (by omega))

/-- This block acts on the actual physical port labels at one vertex. -/
def vertexInterior (F : Path n) (j : Fin n) : (Port → ℝ) →ₗ[ℝ] (Port → ℝ) :=
  LinearMap.pi fun p => match port F j p with
    | .a => 0
    | .b => incomingAttenuation F j • LinearMap.proj (port F j .a)
    | .c => (1 - F.weak j) • LinearMap.proj (port F j .c)

/-- Only the root produces an exterior output. -/
def vertexExterior (F : Path n) (j : Fin n) : (Port → ℝ) →ₗ[ℝ] ℝ :=
  if j = 0 then (1 / 2 : ℝ) • LinearMap.proj (port F j .a) else 0

def vertexScattering (F : Path n) (j : Fin n) :
    ℝ × (Port → ℝ) →ₗ[ℝ] ℝ × (Port → ℝ) :=
  ((vertexExterior F j).prod (vertexInterior F j)).comp (LinearMap.snd ℝ ℝ (Port → ℝ))

@[simp] theorem vertex_interior_active (F : Path n) (j : Fin n) (x : Port → ℝ) :
    vertexInterior F j x (port F j .a) = 0 := by
  simp [vertexInterior]

@[simp] theorem vertex_interior_dummy (F : Path n) (j : Fin n) (x : Port → ℝ) :
    vertexInterior F j x (port F j .b) = incomingAttenuation F j * x (port F j .a) := by
  simp [vertexInterior, smul_eq_mul]

@[simp] theorem vertex_interior_weak (F : Path n) (j : Fin n) (x : Port → ℝ) :
    vertexInterior F j x (port F j .c) = (1 - F.weak j) * x (port F j .c) := by
  simp [vertexInterior, smul_eq_mul]

theorem root_interior_zero (F : Path n) : vertexInterior F 0 = 0 := by
  apply LinearMap.ext
  intro x
  funext p
  change vertexInterior F 0 x p = 0
  cases p with
  | a => simpa only [port_root] using vertex_interior_active F 0 x
  | b => simpa [incomingAttenuation] using vertex_interior_dummy F 0 x
  | c => simpa [F.root_weak] using vertex_interior_weak F 0 x

@[simp] theorem vertex_exterior_apply (F : Path n) (j : Fin n) (x : Port → ℝ) :
    vertexExterior F j x = if j = 0 then x (port F j .a) / 2 else 0 := by
  by_cases h : j = 0 <;> simp [vertexExterior, h, smul_eq_mul, div_eq_inv_mul]

@[simp] theorem vertex_scattering_apply (F : Path n) (j : Fin n) (e : ℝ) (x : Port → ℝ) :
    vertexScattering F j (e, x) = (vertexExterior F j x, vertexInterior F j x) := rfl

private theorem vertex_joint_energy (F : Path n) (j : Fin n) (x : Port → ℝ) :
    vertexExterior F j x ^ 2 + energy (vertexInterior F j x) ≤ energy x := by
  rw [vertex_energy F j (vertexInterior F j x), vertex_energy F j x]
  simp only [vertex_interior_active, vertex_interior_dummy, vertex_interior_weak,
    vertex_exterior_apply, zero_pow (by decide : 2 ≠ 0), zero_add]
  by_cases h : j = 0
  · subst j
    simp [incomingAttenuation, F.root_weak]
    nlinarith [sq_nonneg (x (port F 0 .a)), sq_nonneg (x (port F 0 .b)),
      sq_nonneg (x (port F 0 .c))]
  · simp only [h, if_false, incomingAttenuation, zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow]
    have hq : |coeff F (j.val - 1)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (coeff F (j.val - 1)), coeff_bound F (j.val - 1),
        mul_nonneg (abs_nonneg (coeff F (j.val - 1)))
          (sub_nonneg.mpr (coeff_bound F (j.val - 1)))]
    have hw : (1 - F.weak j)^2 ≤ 1 := by
      nlinarith [F.weak_nonneg j, mul_nonneg (F.weak_nonneg j) (sub_nonneg.mpr (F.weak_le_one j))]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hq |>.trans (le_add_of_nonneg_right (sq_nonneg _)))
      (mul_le_of_le_one_left (sq_nonneg _) hw)

/-- The exterior scalar and the three interior outputs are tested in one unit metric. -/
theorem vertex_passive (F : Path n) (j : Fin n) :
    PassiveFeedback.Contractive scalarMetric euclidean (vertexScattering F j) := by
  rintro ⟨e, x⟩
  simp only [PassiveFeedback.productForm_apply, vertex_scattering_apply,
    PassiveExteriorFamily.scalarMetric_apply, euclidean_self, ← pow_two]
  exact (vertex_joint_energy F j x).trans (le_add_of_nonneg_left (sq_nonneg e))

private def vertexInput (j : Fin n) : State n →ₗ[ℝ] (Port → ℝ) :=
  LinearMap.pi fun p => LinearMap.proj (j, p)

/-- Direct sum of the actual vertex interiors. -/
def childInterior (F : Path n) : State n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => (LinearMap.proj i.2).comp ((vertexInterior F i.1).comp (vertexInput i.1))

/-- Direct sum of the exterior outputs, with one scalar at each vertex. -/
def childExterior (F : Path n) : State n →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j => (vertexExterior F j).comp (vertexInput j)

def scattering (F : Path n) : (Fin n → ℝ) × State n →ₗ[ℝ] (Fin n → ℝ) × State n :=
  ((childExterior F).prod (childInterior F)).comp (LinearMap.snd ℝ (Fin n → ℝ) (State n))

@[simp] theorem scattering_apply (F : Path n) (e : Fin n → ℝ) (x : State n) :
    scattering F (e, x) = (childExterior F x, childInterior F x) := rfl

@[simp] theorem child_interior_active (F : Path n) (x : State n) (j : Fin n) :
    childInterior F x (j, port F j .a) = 0 := vertex_interior_active F j _

@[simp] theorem child_interior_dummy (F : Path n) (x : State n) (j : Fin n) :
    childInterior F x (j, port F j .b) = incomingAttenuation F j * x (j, port F j .a) :=
  vertex_interior_dummy F j _

@[simp] theorem child_interior_weak (F : Path n) (x : State n) (j : Fin n) :
    childInterior F x (j, port F j .c) = (1 - F.weak j) * x (j, port F j .c) :=
  vertex_interior_weak F j _

theorem scattering_passive (F : Path n) : PassiveFeedback.Contractive euclidean euclidean (scattering F) := by
  rintro ⟨e, x⟩
  simp only [PassiveFeedback.productForm_apply, scattering_apply, euclidean_self]
  refine le_trans ?_ (le_add_of_nonneg_left (energy_nonneg e))
  rw [energy, energy, energy, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => vertex_joint_energy F j (x ∘ Prod.mk j)

private def chartIndex (F : Path n) (i : Coord n) : Coord n := (i.1, port F i.1 i.2)

private theorem chart_involutive (F : Path n) : Function.Involutive (chartIndex F) := by
  rintro ⟨j, p⟩
  exact congrArg (Prod.mk j) (port_involutive F j p)

private def chart (F : Path n) : Equiv.Perm (Coord n) := (chart_involutive F).toPerm (chartIndex F)

private def logicalSeam : Coord n → Coord n
  | (j, .a) => if h : j.val + 1 < n then (⟨j.val + 1, h⟩, .b) else (j, .a)
  | (j, .b) => if h : 0 < j.val then (⟨j.val - 1, by omega⟩, .a) else (j, .b)
  | (j, .c) => (j, .c)

private theorem logical_seam_involutive : Function.Involutive (logicalSeam (n := n)) := by
  rintro ⟨⟨j, hj⟩, p⟩
  cases p with
  | a =>
    by_cases h : j + 1 < n
    · simp [logicalSeam, h]
    · simp [logicalSeam, h]
  | b =>
    cases j with
    | zero => simp [logicalSeam]
    | succ j => simp [logicalSeam, hj]
  | c => rfl

private def logicalSeamPerm : Equiv.Perm (Coord n) := logical_seam_involutive.toPerm logicalSeam

/-- Actual paired physical endpoints, after the registered a/c choices. -/
def seamIndex (F : Path n) : Equiv.Perm (Coord n) := ((chart F).trans logicalSeamPerm).trans (chart F)

private def logicalSeamSign (F : Path n) : Coord n → ℝ
  | (j, .a) => if j.val + 1 < n then edgeSign (coeff F j.val) else 1
  | (j, .b) => if 0 < j.val then edgeSign (coeff F (j.val - 1)) else 1
  | (_, .c) => 1

/-- Both directions across an edge carry its sign. Self-returns have sign one. -/
def seamSign (F : Path n) (i : Coord n) : ℝ := logicalSeamSign F (chartIndex F i)

/-- The signed permutation returning outgoing physical ports to incoming physical ports. -/
def seam (F : Path n) : State n →ₗ[ℝ] State n :=
  LinearMap.pi fun i => seamSign F i • LinearMap.proj (seamIndex F i)

@[simp] theorem seam_apply (F : Path n) (x : State n) (i : Coord n) :
    seam F x i = seamSign F i * x (seamIndex F i) := rfl

private theorem seam_sign_sq (F : Path n) (i : Coord n) : seamSign F i ^ 2 = 1 := by
  rcases i with ⟨j, p⟩
  unfold seamSign chartIndex
  cases port F j p <;> simp [logicalSeamSign, apply_ite (· ^ 2), edgeSign_sq]

theorem seam_preserves (F : Path n) : PassiveFeedback.Preserves euclidean (seam F) := by
  intro x y
  change (∑ i, seam F x i * seam F y i) = ∑ i, x i * y i
  calc
    _ = ∑ i, x (seamIndex F i) * y (seamIndex F i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [seam_apply, seam_apply]
      calc
        _ = seamSign F i ^ 2 * (x (seamIndex F i) * y (seamIndex F i)) := by ring
        _ = _ := by rw [seam_sign_sq, one_mul]
    _ = _ := Equiv.sum_comp (seamIndex F) (fun i => x i * y i)

theorem seam_isometry (F : Path n) (x : State n) : energy (seam F x) = energy x := by
  simpa only [euclidean_self] using seam_preserves F x x

private theorem seam_index_apply (F : Path n) (j : Fin n) (p : Port) :
    seamIndex F (j, port F j p) = chartIndex F (logicalSeam (j, p)) := by
  change chartIndex F (logicalSeam (j, port F j (port F j p))) = _
  rw [port_involutive F j p]

private theorem seam_sign_apply (F : Path n) (j : Fin n) (p : Port) :
    seamSign F (j, port F j p) = logicalSeamSign F (j, p) := by
  unfold seamSign chartIndex
  rw [port_involutive F j p]

theorem seam_active_next (F : Path n) (x : State n) (j : Fin n) (h : j.val + 1 < n) :
    seam F x (j, port F j .a) =
      edgeSign (coeff F j.val) * x (⟨j.val + 1, h⟩, port F ⟨j.val + 1, h⟩ .b) := by
  simp [seam_index_apply, seam_sign_apply, logicalSeam, logicalSeamSign, chartIndex, h]

theorem seam_dummy_prev (F : Path n) (x : State n) (j : Fin n) (h : 0 < j.val) :
    seam F x (j, port F j .b) =
      edgeSign (coeff F (j.val - 1)) * x (⟨j.val - 1, by omega⟩, port F ⟨j.val - 1, by omega⟩ .a) := by
  rw [seam_apply, seam_index_apply, seam_sign_apply]
  simp [logicalSeam, logicalSeamSign, chartIndex, h]

theorem seam_active_end (F : Path n) (x : State n) (j : Fin n) (h : ¬j.val + 1 < n) :
    seam F x (j, port F j .a) = x (j, port F j .a) := by
  simp [seam_index_apply, seam_sign_apply, logicalSeam, logicalSeamSign, chartIndex, h]

theorem seam_dummy_root (F : Path n) (x : State n) :
    seam F x (0, port F 0 .b) = x (0, port F 0 .b) := by
  rw [seam_apply, seam_index_apply, seam_sign_apply]
  simp [logicalSeam, logicalSeamSign, chartIndex]

theorem seam_weak (F : Path n) (x : State n) (j : Fin n) :
    seam F x (j, port F j .c) = x (j, port F j .c) := by
  simp [seam_index_apply, seam_sign_apply, logicalSeam, logicalSeamSign, chartIndex]

/-- The actual interior return, assembled from the physical child and registered seam. -/
def returned (F : Path n) : State n →ₗ[ℝ] State n := (seam F).comp (childInterior F)

theorem returned_active (F : Path n) (x : State n) (j : Fin n) :
    returned F x (j, port F j .a) = coeff F j.val * read F x (j.val + 1) .a := by
  change seam F (childInterior F x) (j, port F j .a) = _
  by_cases h : j.val + 1 < n
  · have hn : (⟨j.val + 1, h⟩ : Fin n) ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp at this
    rw [seam_active_next F _ j h, child_interior_dummy]
    simp only [incomingAttenuation, hn, if_false, Nat.add_sub_cancel, ← mul_assoc, edgeSign_mul_abs]
    simp [read, reader, h]
  · rw [seam_active_end F _ j h, child_interior_active]
    simp [read, reader, h]

theorem returned_dummy (F : Path n) (x : State n) (j : Fin n) :
    returned F x (j, port F j .b) = 0 := by
  change seam F (childInterior F x) (j, port F j .b) = 0
  by_cases h : 0 < j.val
  · rw [seam_dummy_prev F _ j h, child_interior_active, mul_zero]
  · have hj : j = 0 := Fin.ext (show j.val = 0 by omega)
    subst j
    rw [seam_dummy_root, child_interior_dummy]
    simp [incomingAttenuation]

theorem returned_weak (F : Path n) (x : State n) (j : Fin n) :
    returned F x (j, port F j .c) = (1 - F.weak j) * x (j, port F j .c) := by
  change seam F (childInterior F x) (j, port F j .c) = _
  rw [seam_weak, child_interior_weak]

/-- Equality of assembled and modeled defects on every original physical row. -/
theorem feedback_defect_eq (F : Path n) : PassiveFeedback.feedbackDefect (scattering F) (seam F) = defect F := by
  apply LinearMap.ext
  intro x
  apply state_ext F
  intro j p
  rw [PassiveFeedback.feedbackDefect_apply, scattering_apply]
  change x (j, port F j p) - returned F x (j, port F j p) = _
  cases p with
  | a => rw [returned_active, defect_active]
  | b => rw [returned_dummy, sub_zero, port_b, defect_dummy]
  | c => rw [returned_weak, defect_weak]; ring

theorem exterior_drive_zero (F : Path n) : PassiveFeedback.drive (scattering F) (seam F) = 0 := by
  apply LinearMap.ext
  intro e
  simp only [PassiveFeedback.drive_apply, scattering_apply, map_zero, LinearMap.zero_apply]

/-- Selection of the measured exterior output is exactly the registered scalar target. -/
theorem exterior_readout_eq (F : Path n) (x : State n) : childExterior F x 0 = target x := by
  change vertexExterior F 0 (vertexInput 0 x) = _
  rw [vertex_exterior_apply, if_pos rfl]
  change x (0, port F 0 .a) / 2 = _
  rw [port_root, target_apply]

end
end Max.PositiveExteriorPath
