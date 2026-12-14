import Max.BackwardEuler.PeriodLift
import Max.Remeshing.RemeshingAdaptiveHalo
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Pointwise exact prefixes of physical observations

An ordered group of rows contributes its kernel. Intersecting this kernel with
the kernels of all earlier groups gives the changes still invisible to the
prefix. Consecutive minimum-energy representatives differ by perpendicular
increments. One allocation preserves every prefix that any output can preserve
at the input's budget.
-/

namespace Max.RemeshingAdaptiveHalo

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open PeriodLift (IsMinimumLift)

set_option autoImplicit false

variable {K V : Type*} [Field K] [LinearOrder K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {M : BilinForm K V}

/-- The minimum-energy representative of the coset of a vector modulo `U`.
The quotient retains exactly the observations whose common kernel is `U`. -/
noncomputable def representative (hM : IsMetric M) (U : Submodule K V) : V →ₗ[K] V :=
  ((PeriodLift.minimum_lift_exists_iff M hM.symm hM.pos U.mkQ U.mkQ).2 le_rfl).choose

private theorem representative_spec (hM : IsMetric M) (U : Submodule K V) :
    IsMinimumLift M U.mkQ U.mkQ (representative hM U) :=
  ((PeriodLift.minimum_lift_exists_iff M hM.symm hM.pos U.mkQ U.mkQ).2 le_rfl).choose_spec

private theorem residual_mem (hM : IsMetric M) (U : Submodule K V) (v : V) :
    v - representative hM U v ∈ U :=
  (Submodule.Quotient.eq U).mp ((representative_spec hM U).period_eq v).symm

private theorem representative_orthogonal (hM : IsMetric M) {U : Submodule K V}
    (v : V) {z : V} (hz : z ∈ U) : M (representative hM U v) z = 0 :=
  (hM.symm.eq _ _).trans ((representative_spec hM U).orthogonal v z
    ((Submodule.Quotient.mk_eq_zero U).mpr hz))

@[simp] theorem representative_top (hM : IsMetric M) (v : V) :
    representative hM ⊤ v = 0 := by
  by_contra nonzero
  exact (hM.pos _ nonzero).ne' (representative_orthogonal hM v Submodule.mem_top)

/-- A supplied mass solve identifies the canonical representative by two residuals,
membership of the data difference in the kernel and orthogonality to that kernel. -/
theorem representative_eq_of_orthogonal (hM : IsMetric M) (U : Submodule K V) (v u : V)
    (realizes : v - u ∈ U) (orth : ∀ z ∈ U, M u z = 0) :
    representative hM U v = u := by
  have inside : representative hM U v - u ∈ U := by
    convert U.sub_mem realizes (residual_mem hM U v) using 1
    abel
  apply sub_eq_zero.mp
  by_contra nonzero
  have positive := hM.pos _ nonzero
  rw [BilinForm.sub_left, representative_orthogonal hM v inside, orth _ inside, sub_self] at positive
  exact (lt_irrefl _) positive

/-- The exact energy threshold on a single observation fiber, against arbitrary outputs. -/
theorem representative_fits_iff [IsStrictOrderedRing K] (hM : IsMetric M)
    (U : Submodule K V) (v : V) (b : K) :
    M (representative hM U v) (representative hM U v) ≤ b ↔
      ∃ y : V, y - v ∈ U ∧ M y y ≤ b := by
  constructor
  · intro fits
    exact ⟨_, (Submodule.Quotient.eq U).mp ((representative_spec hM U).period_eq v), fits⟩
  · rintro ⟨y, realizes, fits⟩
    exact ((representative_spec hM U).minimal hM.symm hM.pos v
      ((Submodule.Quotient.eq U).mpr realizes)).trans fits

section Matrix

open Matrix

/-- The minimum solve in native coordinates is certified by the actual row equations
and a mass multiplier. Such a multiplier exists even when the observation rows
are dependent. All equations are over the original scalar field. -/
theorem representative_matrix_iff {c o : Type*} [Fintype c] [DecidableEq c] [Fintype o]
    (G : Matrix c c K) (hG : IsMetric G.toBilin') (A : Matrix o c K) (v u : c → K) :
    representative hG A.mulVecLin.ker v = u ↔
      A *ᵥ u = A *ᵥ v ∧ ∃ lam : o → K, G *ᵥ u = Aᵀ *ᵥ lam := by
  constructor
  · rintro rfl
    let U := A.mulVecLin.ker
    let r := representative hG U v
    have same : r - v ∈ U := (Submodule.Quotient.eq U).mp ((representative_spec hG U).period_eq v)
    have rows : A.mulVecLin (r - v) = 0 := same
    rw [map_sub, sub_eq_zero] at rows
    refine ⟨rows, ?_⟩
    have annihilates : G.toBilin' r ∈ A.mulVecLin.ker.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun _ hz => representative_orthogonal hG v hz
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at annihilates
    obtain ⟨φ, represents⟩ := annihilates
    classical
    let basis := Pi.basisFun K o
    let lam := fun i => φ (basis i)
    have coordinates (y : o → K) : φ y = lam ⬝ᵥ y := by
      conv_lhs => rw [← basis.sum_repr y]
      simp [basis, lam, dotProduct, mul_comm]
    refine ⟨lam, ?_⟩
    have pair (z : c → K) : z ⬝ᵥ (G *ᵥ r) = z ⬝ᵥ (Aᵀ *ᵥ lam) := by
      rw [← Matrix.toBilin'_apply', hG.symm.eq z r, ← LinearMap.congr_fun represents z]
      change φ (A *ᵥ z) = z ⬝ᵥ (Aᵀ *ᵥ lam)
      rw [coordinates, dotProduct_mulVec z, vecMul_transpose, dotProduct_comm]
    funext i
    simpa using pair (Pi.single i 1)
  · rintro ⟨observes, lam, balance⟩
    apply representative_eq_of_orthogonal
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      exact observes.symm
    · intro z hz
      rw [hG.symm.eq u z, Matrix.toBilin'_apply', balance, dotProduct_mulVec, vecMul_transpose,
        show A *ᵥ z = 0 from hz, zero_dotProduct]

end Matrix

/-- Changes inside `U` which are invisible to all groups in the list. -/
def remainingKernel (U : Submodule K V) (groups : List (Submodule K V)) : Submodule K V :=
  groups.foldl (· ⊓ ·) U

omit [LinearOrder K] [FiniteDimensional K V] in
theorem mem_remainingKernel (U : Submodule K V) (groups : List (Submodule K V)) (z : V) :
    z ∈ remainingKernel U groups ↔ z ∈ U ∧ ∀ W ∈ groups, z ∈ W := by
  induction groups generalizing U with
  | nil => simp [remainingKernel]
  | cons W groups ih =>
    change z ∈ remainingKernel (U ⊓ W) groups ↔ _
    rw [ih]
    simp only [Submodule.mem_inf, List.forall_mem_cons, and_assoc]

omit [LinearOrder K] [FiniteDimensional K V] in
private theorem remaining_le (U : Submodule K V) (groups : List (Submodule K V)) :
    remainingKernel U groups ≤ U := fun z hz => ((mem_remainingKernel U groups z).mp hz).1

omit [LinearOrder K] [FiniteDimensional K V] in
private theorem remaining_append (U : Submodule K V) (first rest : List (Submodule K V)) :
    remainingKernel U (first ++ rest) = remainingKernel (remainingKernel U first) rest :=
  List.foldl_append

/-- Successive minimum representatives agree modulo every earlier observation kernel.
Their differences are the ordered increments passed to the allocator. -/
noncomputable def increments (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v : V) : List V :=
  match groups with
  | [] => []
  | W :: rest =>
    (representative hM (U ⊓ W) v - representative hM U v) :: increments hM (U ⊓ W) rest v

private theorem increment_mem (hM : IsMetric M) (U W : Submodule K V) (v : V) :
    representative hM (U ⊓ W) v - representative hM U v ∈ U := by
  have old := residual_mem hM U v
  have next := (residual_mem hM (U ⊓ W) v).1
  convert U.sub_mem old next using 1
  abel

private theorem increments_mem (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v : V) : ∀ w ∈ increments hM U groups v, w ∈ U := by
  induction groups generalizing U with
  | nil => simp [increments]
  | cons W groups ih =>
    rw [increments, List.forall_mem_cons]
    exact ⟨increment_mem hM U W v, fun w hw => (ih (U ⊓ W) w hw).1⟩

private theorem increments_sum (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v : V) :
    (increments hM U groups v).sum = representative hM (remainingKernel U groups) v -
      representative hM U v := by
  induction groups generalizing U with
  | nil => simp [increments, remainingKernel]
  | cons W groups ih =>
    rw [increments, List.sum_cons, ih]
    change _ = representative hM (remainingKernel (U ⊓ W) groups) v - _
    abel

private theorem increments_append (hM : IsMetric M) (U : Submodule K V)
    (first rest : List (Submodule K V)) (v : V) :
    increments hM U (first ++ rest) v =
      increments hM U first v ++ increments hM (remainingKernel U first) rest v := by
  induction first generalizing U with
  | nil => rfl
  | cons W first ih =>
    simp only [List.cons_append, increments, ih, remainingKernel, List.foldl_cons]

private theorem increments_smul (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (a : K) (v : V) :
    increments hM U groups (a • v) = (increments hM U groups v).map (a • ·) := by
  induction groups generalizing U with
  | nil => rfl
  | cons W groups ih => simp only [increments, List.map_cons, map_smul, smul_sub, ih]

/-- All requested increments, followed by the physically orthogonal component
of a preferred vector invisible to every requested group. Set the preference
to zero to spend energy only on the supplied observations. -/
noncomputable def directions (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v preferred : V) : List V :=
  increments hM U groups v ++
    [preferred - representative hM (remainingKernel U groups) preferred]

private theorem directions_mem (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v preferred : V) :
    ∀ z ∈ directions hM U groups v preferred, z ∈ U := by
  simp only [directions, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨increments_mem hM U groups v,
    remaining_le U groups (residual_mem hM (remainingKernel U groups) preferred)⟩

/-- Orthogonality follows from the nested kernels, including for dependent and zero rows. -/
theorem directions_orthogonal (hM : IsMetric M) (U : Submodule K V)
    (groups : List (Submodule K V)) (v preferred : V) :
    (directions hM U groups v preferred).Pairwise (fun x y => M x y = 0) := by
  induction groups generalizing U with
  | nil => simp [directions, increments]
  | cons W groups ih =>
    let T := U ⊓ W
    change ((representative hM T v - representative hM U v) ::
      directions hM T groups v preferred).Pairwise _
    refine List.pairwise_cons.mpr ⟨?_, ih T⟩
    intro z hz
    have inside := directions_mem hM T groups v preferred z hz
    rw [BilinForm.sub_left, representative_orthogonal hM v inside,
      representative_orthogonal hM v inside.1, sub_self]

/-- Kernels can come from groups with different observation spaces. The common
target vector specifies their consistent requested values. -/
noncomputable def selectKernels (hM : IsMetric M) (b : K) (groups : List (Submodule K V))
    (v preferred : V) : V :=
  allocate M b (directions hM ⊤ groups v preferred)

variable [IsStrictOrderedRing K]

theorem selectKernels_energy_le (hM : IsMetric M) {b : K} (hb : 0 ≤ b)
    (groups : List (Submodule K V)) (v preferred : V) :
    M (selectKernels hM b groups v preferred) (selectKernels hM b groups v preferred) ≤ b :=
  allocate_energy_le hM.symm hb _ (directions_orthogonal ..)

theorem selectKernels_smul (hM : IsMetric M) (a b : K)
    (groups : List (Submodule K V)) (v preferred : V) :
    selectKernels hM (a ^ 2 * b) groups (a • v) (a • preferred) =
      a • selectKernels hM b groups v preferred := by
  unfold selectKernels
  rw [← allocate_smul]
  simp only [directions, List.map_append, increments_smul, List.map_cons, List.map_nil,
    map_smul, smul_sub]

/-- When the preferred vector supplies the requested data and already fits, the entire
vector is returned, including its component invisible to the rows. -/
theorem selectKernels_of_fits (hM : IsMetric M) {b : K} (groups : List (Submodule K V))
    (v : V) (fits : M v v ≤ b) : selectKernels hM b groups v v = v := by
  let ws := directions hM ⊤ groups v v
  have total : ws.sum = v := by
    simp only [ws, directions, List.sum_append, increments_sum, representative_top, sub_zero,
      List.sum_cons, List.sum_nil, add_zero, add_sub_cancel]
  have ortho := directions_orthogonal hM ⊤ groups v v
  have exactPrefix := allocate_append_of_fits hM (b := b) ws [] (by simpa using ortho)
    (by simpa only [total] using fits)
  change allocate M b ws = v
  simpa only [List.append_nil, total, allocate, add_zero] using exactPrefix

/-- The selector keeps exactly those nested prefixes whose physical minimum fits.
Its later increments and its optional preference all remain in the prefix kernel. -/
theorem selectKernels_prefix_iff (hM : IsMetric M) {b : K} (hb : 0 ≤ b)
    (first rest : List (Submodule K V)) (v preferred : V) :
    let U := remainingKernel ⊤ first
    selectKernels hM b (first ++ rest) v preferred - v ∈ U ↔
      M (representative hM U v) (representative hM U v) ≤ b := by
  let U := remainingKernel (⊤ : Submodule K V) first
  change _ ∈ U ↔ _
  constructor
  · intro exactRows
    exact (representative_fits_iff hM U v b).2
      ⟨_, exactRows, selectKernels_energy_le hM hb _ _ _⟩
  · intro fits
    let head := increments hM ⊤ first v
    let tail := directions hM U rest v preferred
    have split : directions hM ⊤ (first ++ rest) v preferred = head ++ tail := by
      simp only [head, tail, directions, increments_append, remaining_append, U, List.append_assoc]
    have total : head.sum = representative hM U v := by
      simp only [head, increments_sum, representative_top, sub_zero, U]
    have orth := directions_orthogonal hM ⊤ (first ++ rest) v preferred
    rw [split] at orth
    unfold selectKernels
    rw [split, allocate_append_of_fits hM head tail orth (total ▸ fits), total]
    have inside := allocate_mem M (b - M (representative hM U v) (representative hM U v)) tail U
      (directions_mem hM U rest v preferred)
    convert U.sub_mem inside (residual_mem hM U v) using 1
    abel

variable {Y : Type*} [AddCommGroup Y] [Module K Y]

/-- The observation equations that an output must copy from a target vector. -/
def Agrees (groups : List (V →ₗ[K] Y)) (y v : V) : Prop := ∀ A ∈ groups, A y = A v

def observationKernel (groups : List (V →ₗ[K] Y)) : Submodule K V :=
  remainingKernel ⊤ (groups.map LinearMap.ker)

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] in
theorem agrees_iff (groups : List (V →ₗ[K] Y)) (y v : V) :
    Agrees groups y v ↔ y - v ∈ observationKernel groups := by
  simp only [Agrees, observationKernel, mem_remainingKernel, Submodule.mem_top, true_and,
    List.forall_mem_map, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- A single pointwise choice for every ordered observation prefix. -/
noncomputable def select (hM : IsMetric M) (b : K) (groups : List (V →ₗ[K] Y))
    (v preferred : V) : V :=
  selectKernels hM b (groups.map LinearMap.ker) v preferred

/-- The exact numerical test for reproducing all rows of the prefix. -/
theorem exact_prefix_iff_threshold (hM : IsMetric M) {b : K} (hb : 0 ≤ b)
    (first rest : List (V →ₗ[K] Y)) (v preferred : V) :
    let u := representative hM (observationKernel first) v
    Agrees first (select hM b (first ++ rest) v preferred) v ↔ M u u ≤ b := by
  simp only [agrees_iff, select, List.map_append, observationKernel]
  exact selectKernels_prefix_iff hM hb _ _ _ _

/-- Each actual row equation in `first` holds exactly when its simultaneous
equations fit the budget. The comparison permits any output vector. -/
theorem exact_prefix_iff_feasible (hM : IsMetric M) {b : K} (hb : 0 ≤ b)
    (first rest : List (V →ₗ[K] Y)) (v preferred : V) :
    Agrees first (select hM b (first ++ rest) v preferred) v ↔
      ∃ y : V, Agrees first y v ∧ M y y ≤ b := by
  refine (exact_prefix_iff_threshold hM hb first rest v preferred).trans ?_
  simpa only [agrees_iff] using representative_fits_iff hM (observationKernel first) v b

/-- One output stays within budget and realizes every feasible prefix simultaneously. -/
theorem optimal_prefixes (hM : IsMetric M) {b : K} (hb : 0 ≤ b)
    (groups : List (V →ₗ[K] Y)) (v preferred : V) :
    let y := select hM b groups v preferred
    M y y ≤ b ∧ ∀ k, Agrees (groups.take k) y v ↔
      ∃ z : V, Agrees (groups.take k) z v ∧ M z z ≤ b := by
  refine ⟨selectKernels_energy_le hM hb _ _ _, fun k => ?_⟩
  have exactRows := exact_prefix_iff_feasible hM hb (groups.take k) (groups.drop k) v preferred
  rwa [List.take_append_drop] at exactRows

end Max.RemeshingAdaptiveHalo

/-- info: 'Max.RemeshingAdaptiveHalo.representative_matrix_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.representative_matrix_iff

/-- info: 'Max.RemeshingAdaptiveHalo.exact_prefix_iff_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.exact_prefix_iff_threshold

/-- info: 'Max.RemeshingAdaptiveHalo.optimal_prefixes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.optimal_prefixes

/-- info: 'Max.RemeshingAdaptiveHalo.selectKernels_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.selectKernels_smul
