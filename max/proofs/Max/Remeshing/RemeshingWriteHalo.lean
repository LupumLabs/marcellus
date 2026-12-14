import Max.BackwardEuler.PassiveFeedback
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Exact write halos for norm-one Whitney coarsening

An observable compatible with an isometric injection can be kept at unit physical gain
exactly when the mass adjoint already keeps it. Orthogonal details give refusal witnesses
that apply to any remap, including nonlinear maps of the entire fine field.
-/

namespace Max.RemeshingWriteHalo

open LinearMap (BilinForm IsAdjointPair)
open Module (Dual)
open PassiveFeedback (IsMetric productForm)

set_option autoImplicit false

variable {K C E : Type*} [Field K] [LinearOrder K]
  [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]

/-- The canonical injection preserves the physical pairing. -/
structure NestedMass (Mc : BilinForm K C) (Mf : BilinForm K E) (I : C →ₗ[K] E) : Prop where
  coarseMetric : IsMetric Mc
  fineMetric : IsMetric Mf
  isometry : ∀ c c', Mf (I c) (I c') = Mc c c'

/-- Unit squared gain measured from the zero field, for an arbitrary remap. -/
def EnergyNonincreasing (Mc : BilinForm K C) (Mf : BilinForm K E) (R : E → C) : Prop :=
  ∀ x, Mc (R x) (R x) ≤ Mf x x

variable {Mc : BilinForm K C} {Mf : BilinForm K E} {I : C →ₗ[K] E} {P : E →ₗ[K] C}

private theorem metric_nonneg {V : Type*} [AddCommGroup V] [Module K V]
    {M : BilinForm K V} (hM : IsMetric M) (v : V) : 0 ≤ M v v := by
  by_cases zero : v = 0
  · simp [zero]
  · exact (hM.pos v zero).le

private theorem metric_nondegenerate {V : Type*} [AddCommGroup V] [Module K V]
    {M : BilinForm K V} (hM : IsMetric M) : M.Nondegenerate := by
  constructor <;> intro v vanishes <;> by_contra nonzero <;> exact (hM.pos v nonzero).ne' (vanishes v)

/-- The mass equation for the Riesz representative of a row. -/
noncomputable def riesz {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {M : BilinForm K V} (hM : IsMetric M) (l : Dual K V) : V :=
  (M.toDual (metric_nondegenerate hM)).symm l

@[simp] theorem riesz_apply {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {M : BilinForm K V} (hM : IsMetric M) (l : Dual K V) (v : V) :
    M (riesz hM l) v = l v :=
  BilinForm.apply_toDual_symm_apply l v

private theorem riesz_ne_zero {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {M : BilinForm K V} (hM : IsMetric M) {l : Dual K V} (nonzero : l ≠ 0) : riesz hM l ≠ 0 := by
  intro zero
  apply nonzero
  ext v
  simp only [LinearMap.zero_apply, ← riesz_apply hM l v, zero, BilinForm.zero_left]

namespace NestedMass

variable (mass : NestedMass Mc Mf I)
include mass

/-- In finite dimension the mass-adjoint equation always has a solution. -/
theorem exists_massAdjoint [FiniteDimensional K C] : ∃ P : E →ₗ[K] C, IsAdjointPair Mc Mf I P := by
  let P := (Mc.toDual (metric_nondegenerate mass.coarseMetric)).symm.toLinearMap ∘ₗ I.dualMap ∘ₗ Mf
  refine ⟨P, fun c x => ?_⟩
  change Mf (I c) x = Mc c (P x)
  rw [mass.coarseMetric.symm.eq c, mass.fineMetric.symm.eq (I c)]
  simp [P]

theorem leftInverse (adjoint : IsAdjointPair Mc Mf I P) : P.comp I = LinearMap.id := by
  ext c
  apply eq_of_sub_eq_zero
  apply (metric_nondegenerate mass.coarseMetric).2
  intro c'
  change Mc c' (P (I c) - c) = 0
  rw [BilinForm.sub_right, ← adjoint, mass.isometry, sub_self]

theorem orthogonal_residual (adjoint : IsAdjointPair Mc Mf I P) (x : E) (c : C) :
    Mf (I c) (x - I (P x)) = 0 := by
  rw [BilinForm.sub_right, adjoint, mass.isometry, sub_self]

/-- The orthogonal splitting holds for mixed pairings as well as energies. -/
theorem pairing_split (adjoint : IsAdjointPair Mc Mf I P) (x y : E) :
    Mf x y = Mc (P x) (P y) + Mf (x - I (P x)) (y - I (P y)) := by
  rw [BilinForm.sub_left, BilinForm.sub_right, mass.fineMetric.symm.eq x (I (P y)),
    adjoint, mass.orthogonal_residual adjoint, mass.coarseMetric.symm.eq (P y) (P x)]
  ring

variable {lc : Dual K C} {lf : Dual K E}

theorem project_row_lift (adjoint : IsAdjointPair Mc Mf I P) (nested : lf.comp I = lc)
    {a : C} {b : E} (coarse_lift : ∀ c, Mc a c = lc c) (fine_lift : ∀ x, Mf b x = lf x) :
    P b = a := by
  apply eq_of_sub_eq_zero
  apply (metric_nondegenerate mass.coarseMetric).2
  intro c
  rw [BilinForm.sub_right, ← adjoint, mass.fineMetric.symm.eq (I c) b, fine_lift,
    mass.coarseMetric.symm.eq c a, coarse_lift, sub_eq_zero]
  exact LinearMap.congr_fun nested c

/-- The nested dual-Gram gap is the energy of the part of the fine row lift orthogonal
to the injected coarse space. Both lifts can be supplied by exact mass solves. -/
theorem dual_gram_gap (nested : lf.comp I = lc)
    {a : C} {b : E} (coarse_lift : ∀ c, Mc a c = lc c) (fine_lift : ∀ x, Mf b x = lf x) :
    Mf b b - Mc a a = Mf (b - I a) (b - I a) := by
  have mixed : Mf b (I a) = Mc a a := by
    rw [fine_lift, coarse_lift]
    exact LinearMap.congr_fun nested a
  simp only [BilinForm.sub_left, BilinForm.sub_right, mass.fineMetric.symm.eq (I a) b,
    mass.isometry, mixed, sub_self, sub_zero]

variable [IsStrictOrderedRing K]

theorem energy_nonincreasing (adjoint : IsAdjointPair Mc Mf I P) : EnergyNonincreasing Mc Mf P := by
  intro x
  rw [mass.pairing_split adjoint x x]
  exact le_add_of_nonneg_right (metric_nonneg mass.fineMetric _)

variable {R : E → C}

/-- An injected coarse row lift plus a scaled orthogonal detail certifies a lower bound
on the squared gain of every map that copies the row. -/
theorem orthogonal_row_gain [FiniteDimensional K C] (nested : lf.comp I = lc)
    (nonzero : lc ≠ 0) {z : E} (orthogonal : ∀ c, Mf (I c) z = 0) (observed : lf z ≠ 0)
    (copies : ∀ x, lc (R x) = lf x) :
    ∃ x, 0 < Mf x x ∧
      (1 + (lf z) ^ 2 / (Mf z z * Mc (riesz mass.coarseMetric lc) (riesz mass.coarseMetric lc))) *
        Mf x x ≤ Mc (R x) (R x) := by
  let a := riesz mass.coarseMetric lc
  let h := Mc a a
  let t := Mf z z
  let s := lf z
  have h_pos : 0 < h := mass.coarseMetric.pos a (riesz_ne_zero mass.coarseMetric nonzero)
  have t_pos : 0 < t := mass.fineMetric.pos z (fun zero => observed (by simp [zero]))
  let x := I a + (s / t) • z
  have energy : Mf x x = h + s ^ 2 / t := by
    simp only [x, BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
      mass.fineMetric.symm.eq z (I a), orthogonal, mass.isometry, mul_zero, add_zero, zero_add]
    change h + (s / t) * (s / t * t) = _
    rw [div_mul_cancel₀ s t_pos.ne']
    ring
  have row : lf x = h + s ^ 2 / t := by
    have pair := LinearMap.congr_fun nested a
    change lf (I a) = lc a at pair
    simp only [x, map_add, map_smul, smul_eq_mul, pair, ← riesz_apply mass.coarseMetric lc a]
    change h + s / t * s = _
    ring
  have bound : (lf x) ^ 2 ≤ h * Mc (R x) (R x) := by
    rw [← copies, ← riesz_apply mass.coarseMetric lc (R x)]
    exact Mc.apply_sq_le_of_symm (metric_nonneg mass.coarseMetric)
      (BilinForm.isSymm_iff.mp mass.coarseMetric.symm) a (R x)
  refine ⟨x, energy ▸ add_pos_of_pos_of_nonneg h_pos (div_nonneg (sq_nonneg s) t_pos.le), ?_⟩
  change (1 + s ^ 2 / (t * h)) * Mf x x ≤ _
  apply le_of_mul_le_mul_left (a := h) _ h_pos
  calc
    h * ((1 + s ^ 2 / (t * h)) * Mf x x) = (lf x) ^ 2 := by
      rw [row, energy]
      field_simp [t_pos.ne', h_pos.ne']
    _ ≤ _ := bound

/-- A nonzero observed value on a mass-orthogonal detail rules out unit gain. -/
theorem not_copies_of_orthogonal [FiniteDimensional K C] (nested : lf.comp I = lc)
    {z : E} (orthogonal : ∀ c, Mf (I c) z = 0) (observed : lf z ≠ 0)
    (bound : EnergyNonincreasing Mc Mf R) : ¬ ∀ x, lc (R x) = lf x := by
  intro copies
  by_cases nonzero : lc = 0
  · exact observed (by simpa [nonzero] using (copies z).symm)
  obtain ⟨x, x_pos, gain⟩ := mass.orthogonal_row_gain nested nonzero orthogonal observed copies
  have z_pos := mass.fineMetric.pos z (fun zero => observed (by simp [zero]))
  have a_pos := mass.coarseMetric.pos _ (riesz_ne_zero mass.coarseMetric nonzero)
  have gap := div_pos (sq_pos_of_ne_zero observed) (mul_pos z_pos a_pos)
  have strict := mul_lt_mul_of_pos_right (lt_add_of_pos_right 1 gap) x_pos
  rw [one_mul] at strict
  exact ((strict.trans_le gain).not_ge (bound x))

variable {Y : Type*} [AddCommGroup Y] [Module K Y]
  {Lc : C →ₗ[K] Y} {Lf : E →ₗ[K] Y}

/-- Any unit-gain map preserving the nested observations forces the mass-adjoint row identities. -/
theorem saturates [FiniteDimensional K C] (adjoint : IsAdjointPair Mc Mf I P)
    (nested : Lf.comp I = Lc) (bound : EnergyNonincreasing Mc Mf R)
    (observes : ∀ x, Lc (R x) = Lf x) : Lc.comp P = Lf := by
  ext x
  apply Module.eval_apply_injective K
  ext φ
  let lc := φ.comp Lc
  let lf := φ.comp Lf
  have row_nested : lf.comp I = lc := by
    change (φ.comp Lf).comp I = φ.comp Lc
    rw [LinearMap.comp_assoc, nested]
  have copies (v : E) : lc (R v) = lf v := congrArg φ (observes v)
  let z := x - I (P x)
  have zero : lf z = 0 := by
    by_contra nonzero
    exact mass.not_copies_of_orthogonal row_nested (mass.orthogonal_residual adjoint x) nonzero bound copies
  have paired : lf (I (P x)) = lc (P x) := LinearMap.congr_fun row_nested (P x)
  change lc (P x) = lf x
  exact (sub_eq_zero.mp (by simpa only [z, map_sub, paired] using zero)).symm

/-- The mass adjoint is a simultaneous witness for any compatible family of observations
that admits a unit-gain remap. -/
theorem exact_observations_iff [FiniteDimensional K C] (adjoint : IsAdjointPair Mc Mf I P)
    (nested : Lf.comp I = Lc) :
    (∃ R : E → C, EnergyNonincreasing Mc Mf R ∧ ∀ x, Lc (R x) = Lf x) ↔ Lc.comp P = Lf := by
  refine ⟨fun ⟨R, bound, observes⟩ => mass.saturates adjoint nested bound observes, ?_⟩
  intro observes
  exact ⟨P, mass.energy_nonincreasing adjoint, LinearMap.congr_fun observes⟩

/-- After global feasibility, a family of unchanged rows can all be copied exactly when
they are already copied by the mass adjoint. The index can be the exterior of any halo. -/
theorem exact_copies_iff [FiniteDimensional K C] {ι : Type*}
    {copyCoarse : ι → Dual K C} {copyFine : ι → Dual K E}
    (adjoint : IsAdjointPair Mc Mf I P) (global : Lc.comp P = Lf)
    (nested : ∀ i, (copyFine i).comp I = copyCoarse i) :
    (∃ R : E → C, EnergyNonincreasing Mc Mf R ∧ (∀ x, Lc (R x) = Lf x) ∧
      ∀ i x, copyCoarse i (R x) = copyFine i x) ↔
    ∀ i, (copyCoarse i).comp P = copyFine i := by
  refine ⟨fun ⟨R, bound, _, copies⟩ i => mass.saturates adjoint (nested i) bound (copies i), ?_⟩
  intro copies
  exact ⟨P, mass.energy_nonincreasing adjoint, LinearMap.congr_fun global,
    fun i => LinearMap.congr_fun (copies i)⟩

end NestedMass

section DetailCoordinates

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- `A` integrates old edges, `D` inserts the new detail coordinates, and `F` extracts them.
The two blocks give coordinates on the entire fine space. -/
structure DetailCoordinates (I : C →ₗ[K] E) (A : E →ₗ[K] C)
    (D : W →ₗ[K] E) (F : E →ₗ[K] W) : Prop where
  old_injection : A.comp I = LinearMap.id
  old_detail : A.comp D = 0
  extract_injection : F.comp I = 0
  extract_detail : F.comp D = LinearMap.id
  complete : I.comp A + D.comp F = LinearMap.id

/-- Detail basis vectors with their injected mass projections removed. -/
def orthogonalDetails (I : C →ₗ[K] E) (P : E →ₗ[K] C) (D : W →ₗ[K] E) : W →ₗ[K] E :=
  D - I.comp (P.comp D)

omit [LinearOrder K] in
@[simp] theorem orthogonalDetails_apply (I : C →ₗ[K] E) (P : E →ₗ[K] C) (D : W →ₗ[K] E) (d : W) :
    orthogonalDetails I P D d = D d - I (P (D d)) := rfl

/-- The physical Gram form of the orthogonal details. -/
def detailSchur (Mf : BilinForm K E) (I : C →ₗ[K] E) (P : E →ₗ[K] C) (D : W →ₗ[K] E) :
    BilinForm K W :=
  Mf.comp (orthogonalDetails I P D) (orthogonalDetails I P D)

namespace DetailCoordinates

variable {A : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}
variable (coordinates : DetailCoordinates I A D F)
include coordinates

omit [LinearOrder K] in
theorem decompose (x : E) : I (A x) + D (F x) = x := LinearMap.congr_fun coordinates.complete x

omit [LinearOrder K] in
theorem projected_detail (Q : W →ₗ[K] C) : (A + Q.comp F).comp D = Q := by
  rw [LinearMap.add_comp, coordinates.old_detail, LinearMap.comp_assoc, coordinates.extract_detail,
    LinearMap.comp_id, zero_add]

variable (mass : NestedMass Mc Mf I)
include mass

/-- Solving the mass equation on all detail columns suffices to certify the full adjoint. -/
theorem massAdjoint_iff_detail_solve (Q : W →ₗ[K] C) :
    IsAdjointPair Mc Mf I (A + Q.comp F) ↔ ∀ c d, Mc c (Q d) = Mf (I c) (D d) := by
  constructor
  · intro adjoint c d
    have old : A (D d) = 0 := LinearMap.congr_fun coordinates.old_detail d
    have detail : F (D d) = d := LinearMap.congr_fun coordinates.extract_detail d
    have solved : Mc c (A (D d) + Q (F (D d))) = Mf (I c) (D d) := (adjoint c (D d)).symm
    simpa only [old, detail, zero_add] using solved
  · intro solved c x
    change Mf (I c) x = Mc c (A x + Q (F x))
    calc
      Mf (I c) x = Mf (I c) (I (A x) + D (F x)) :=
        congrArg (Mf (I c)) (coordinates.decompose x).symm
      _ = _ := by rw [BilinForm.add_right, mass.isometry, ← solved, BilinForm.add_right]

/-- A mass adjoint is old-edge integration plus the projected detail correction. -/
theorem massAdjoint_factor (adjoint : IsAdjointPair Mc Mf I P) : P = A + (P.comp D).comp F := by
  ext x
  have left : P (I (A x)) = A x := LinearMap.congr_fun (mass.leftInverse adjoint) (A x)
  change P x = A x + P (D (F x))
  calc
    P x = P (I (A x) + D (F x)) := congrArg P (coordinates.decompose x).symm
    _ = _ := by rw [map_add, left]

variable {Y : Type*} [AddCommGroup Y] [Module K Y]
  {Lc : C →ₗ[K] Y} {Lf : E →ₗ[K] Y}

omit mass [LinearOrder K] in
theorem nested_rows (old : Lf = Lc.comp A) : Lf.comp I = Lc := by
  rw [old, LinearMap.comp_assoc, coordinates.old_injection, LinearMap.comp_id]

/-- Stokes' identity or old-edge copying reduces an effective row test to the projected
detail coordinates. -/
theorem effective_rows_iff_projected_zero (adjoint : IsAdjointPair Mc Mf I P)
    (old : Lf = Lc.comp A) : Lc.comp P = Lf ↔ Lc.comp (P.comp D) = 0 := by
  constructor
  · intro effective
    ext d
    have old_detail : A (D d) = 0 := LinearMap.congr_fun coordinates.old_detail d
    change Lc (P (D d)) = 0
    rw [show Lc (P (D d)) = Lf (D d) from LinearMap.congr_fun effective (D d)]
    simp [old, old_detail]
  · intro checked
    ext x
    have factor : P x = A x + P (D (F x)) :=
      LinearMap.congr_fun (coordinates.massAdjoint_factor mass adjoint) x
    have zero : Lc (P (D (F x))) = 0 := LinearMap.congr_fun checked (F x)
    change Lc (P x) = Lf x
    simp only [factor, map_add, zero, add_zero, old, LinearMap.comp_apply]

omit mass [LinearOrder K] in
theorem extract_orthogonalDetail (d : W) : F (orthogonalDetails I P D d) = d := by
  have injected : F (I (P (D d))) = 0 := LinearMap.congr_fun coordinates.extract_injection (P (D d))
  have detail : F (D d) = d := LinearMap.congr_fun coordinates.extract_detail d
  simp only [orthogonalDetails_apply, map_sub, injected, detail, sub_zero]

theorem residual_factor (adjoint : IsAdjointPair Mc Mf I P) (x : E) :
    x - I (P x) = orthogonalDetails I P D (F x) := by
  have factor : P x = A x + P (D (F x)) :=
    LinearMap.congr_fun (coordinates.massAdjoint_factor mass adjoint) x
  calc
    x - I (P x) = I (A x) + D (F x) - I (A x + P (D (F x))) := by
      exact congrArg₂ Sub.sub (coordinates.decompose x).symm (congrArg I factor)
    _ = _ := by rw [orthogonalDetails_apply, map_add]; abel

/-- The detail extraction is a left inverse of the orthogonal detail columns, so their
physical Gram form is positive definite. -/
theorem detailSchur_metric : IsMetric (detailSchur Mf I P D) := by
  refine ⟨⟨fun d d' => mass.fineMetric.symm.eq _ _⟩, fun d nonzero => ?_⟩
  apply mass.fineMetric.pos (orthogonalDetails I P D d)
  intro zero
  apply nonzero
  simpa only [zero, map_zero] using (coordinates.extract_orthogonalDetail (P := P) d).symm

omit coordinates in
theorem detailSchur_eq_sub (adjoint : IsAdjointPair Mc Mf I P) (d d' : W) :
    detailSchur Mf I P D d d' = Mf (D d) (D d') - Mc (P (D d)) (P (D d')) := by
  change Mf (D d - I (P (D d))) (D d' - I (P (D d'))) = _
  rw [mass.pairing_split adjoint (D d) (D d'), add_sub_cancel_left]

/-- The full physical contraction defect factors through the complete small detail space. -/
theorem deficit_factor (adjoint : IsAdjointPair Mc Mf I P) (x y : E) :
    Mf x y - Mc (P x) (P y) = detailSchur Mf I P D (F x) (F y) := by
  change Mf x y - Mc (P x) (P y) = Mf (orthogonalDetails I P D (F x)) (orthogonalDetails I P D (F y))
  rw [← coordinates.residual_factor mass adjoint x, ← coordinates.residual_factor mass adjoint y,
    mass.pairing_split adjoint x y, add_sub_cancel_left]

omit mass [LinearOrder K] in
/-- A preserved old-edge observable evaluates on an orthogonal detail as the negative
of its projected detail coefficient. -/
theorem row_on_orthogonalDetail (old : Lf = Lc.comp A) (d : W) :
    Lf (orthogonalDetails I P D d) = -Lc (P (D d)) := by
  have detail : A (D d) = 0 := LinearMap.congr_fun coordinates.old_detail d
  have injected : A (I (P (D d))) = P (D d) := LinearMap.congr_fun coordinates.old_injection (P (D d))
  simp only [old, LinearMap.comp_apply, orthogonalDetails_apply, map_sub, detail, injected, map_zero, zero_sub]

/-- The dual-Gram gap of an old-edge observable is calculated by a solve against the
small Schur form. `resolved` is the exact equation for the supplied Schur solve. -/
theorem dual_gram_gap_of_detail_solve {lc : Dual K C} {lf : Dual K E}
    (adjoint : IsAdjointPair Mc Mf I P) (old : lf = lc.comp A) {a : C} {b : E} {r : W}
    (coarse_lift : ∀ c, Mc a c = lc c) (fine_lift : ∀ x, Mf b x = lf x)
    (resolved : ∀ d, detailSchur Mf I P D r d = lc (P (D d))) :
    Mf b b - Mc a a = detailSchur Mf I P D r r := by
  let S := detailSchur Mf I P D
  have paired (d : W) : S (F b) d = -lc (P (D d)) := by
    have orthogonal : Mf (I (P b)) (orthogonalDetails I P D d) = 0 :=
      mass.orthogonal_residual adjoint (D d) (P b)
    change Mf (orthogonalDetails I P D (F b)) (orthogonalDetails I P D d) = _
    rw [← coordinates.residual_factor mass adjoint b, BilinForm.sub_left, fine_lift,
      orthogonal, sub_zero, coordinates.row_on_orthogonalDetail old]
  have signed : F b = -r := by
    apply eq_of_sub_eq_zero
    apply (metric_nondegenerate (coordinates.detailSchur_metric (P := P) mass)).1
    intro d
    change S (F b - -r) d = 0
    rw [BilinForm.sub_left, BilinForm.neg_left, paired, resolved, sub_self]
  have nested := coordinates.nested_rows old
  have projection := mass.project_row_lift adjoint nested coarse_lift fine_lift
  calc
    Mf b b - Mc a a = Mf (b - I a) (b - I a) := mass.dual_gram_gap nested coarse_lift fine_lift
    _ = S (F b) (F b) := by
      rw [← projection, coordinates.residual_factor mass adjoint b]
      rfl
    _ = S r r := by rw [signed, BilinForm.neg_left, BilinForm.neg_right, neg_neg]

variable [IsStrictOrderedRing K]

/-- A single mass adjoint realizes all electric conservation and exterior-copy rows exactly
when every corresponding projected detail row vanishes. -/
theorem exact_halo_iff [FiniteDimensional K C] {ι : Type*}
    {copyCoarse : ι → Dual K C} {copyFine : ι → Dual K E}
    (adjoint : IsAdjointPair Mc Mf I P) (old : Lf = Lc.comp A)
    (old_copy : ∀ i, copyFine i = (copyCoarse i).comp A) :
    (∃ R : E → C, EnergyNonincreasing Mc Mf R ∧ (∀ x, Lc (R x) = Lf x) ∧
      ∀ i x, copyCoarse i (R x) = copyFine i x) ↔
    Lc.comp (P.comp D) = 0 ∧ ∀ i, (copyCoarse i).comp (P.comp D) = 0 := by
  have global := (mass.exact_observations_iff adjoint (coordinates.nested_rows old)).trans
    (coordinates.effective_rows_iff_projected_zero mass adjoint old)
  constructor
  · rintro ⟨R, bound, observed, copied⟩
    refine ⟨global.mp ⟨R, bound, observed⟩, fun i => ?_⟩
    apply (coordinates.effective_rows_iff_projected_zero mass adjoint (old_copy i)).mp
    exact mass.saturates adjoint (coordinates.nested_rows (old_copy i)) bound (copied i)
  · rintro ⟨checked, checked_copy⟩
    have effective := (coordinates.effective_rows_iff_projected_zero mass adjoint old).mpr checked
    refine ⟨P, mass.energy_nonincreasing adjoint, LinearMap.congr_fun effective, fun i => ?_⟩
    exact LinearMap.congr_fun
      ((coordinates.effective_rows_iff_projected_zero mass adjoint (old_copy i)).mpr (checked_copy i))

end DetailCoordinates

end DetailCoordinates

section ElectricMagnetic

variable [IsStrictOrderedRing K] [FiniteDimensional K C]
  {Bc Bf W : Type*} [AddCommGroup Bc] [Module K Bc] [FiniteDimensional K Bc]
  [AddCommGroup Bf] [Module K Bf] [AddCommGroup W] [Module K W]
  {Nc : BilinForm K Bc} {Nf : BilinForm K Bf} {J : Bc →ₗ[K] Bf} {PB : Bf →ₗ[K] Bc}
  {A : E →ₗ[K] C} {D : W →ₗ[K] E} {F : E →ₗ[K] W}
  {Cc : C →ₗ[K] Bc} {Cf : E →ₗ[K] Bf} {O : Bf →ₗ[K] Bc}

/-- The electric and magnetic admission tests apply even when the remap may mix input blocks.
Stokes' identity computes each parent circulation by old-edge integration. The magnetic
observation fixes the entire magnetic block, including the unchanged faces it copies. -/
theorem exact_curl_magnetic_halo_iff {ι : Type*}
    {copyCoarse : ι → Dual K C} {copyFine : ι → Dual K E}
    (electric : NestedMass Mc Mf I) (magnetic : NestedMass Nc Nf J)
    (coordinates : DetailCoordinates I A D F)
    (adjointE : IsAdjointPair Mc Mf I P) (adjointB : IsAdjointPair Nc Nf J PB)
    (stokes : Cc.comp A = O.comp Cf) (nested_flux : O.comp J = LinearMap.id)
    (old_copy : ∀ i, copyFine i = (copyCoarse i).comp A) :
    (∃ R : E × Bf → C × Bc,
      EnergyNonincreasing (productForm Mc Nc) (productForm Mf Nf) R ∧
      (∀ x, Cc (R x).1 = O (Cf x.1)) ∧ (∀ x, (R x).2 = O x.2) ∧
      ∀ i x, copyCoarse i (R x).1 = copyFine i x.1) ↔
    PB = O ∧ Cc.comp (P.comp D) = 0 ∧ ∀ i, (copyCoarse i).comp (P.comp D) = 0 := by
  constructor
  · rintro ⟨R, bound, circulation, flux, copies⟩
    let RE (x : E) := (R (x, 0)).1
    let RB (b : Bf) := (R (0, b)).2
    have electricBound : EnergyNonincreasing Mc Mf RE := by
      intro x
      have total := bound (x, 0)
      simp only [PassiveFeedback.productForm_apply, BilinForm.zero_left, add_zero] at total
      exact (le_add_of_nonneg_right (metric_nonneg magnetic.coarseMetric (R (x, 0)).2)).trans total
    have magneticBound : EnergyNonincreasing Nc Nf RB := by
      intro b
      have total := bound (0, b)
      simp only [PassiveFeedback.productForm_apply, BilinForm.zero_left, zero_add] at total
      exact (le_add_of_nonneg_left (metric_nonneg electric.coarseMetric (R (0, b)).1)).trans total
    have magneticRows := magnetic.saturates adjointB nested_flux magneticBound (fun b => flux (0, b))
    rw [LinearMap.id_comp] at magneticRows
    exact ⟨magneticRows, (coordinates.exact_halo_iff electric adjointE stokes.symm old_copy).mp
      ⟨RE, electricBound, fun x => circulation (x, 0), fun i x => copies i (x, 0)⟩⟩
  · rintro ⟨magneticRows, electricRows, exteriorRows⟩
    have circulation :=
      (coordinates.effective_rows_iff_projected_zero electric adjointE stokes.symm).mpr electricRows
    refine ⟨fun x => (P x.1, PB x.2), ?_, fun x => ?_, fun x => ?_, fun i x => ?_⟩
    · intro x
      exact add_le_add (electric.energy_nonincreasing adjointE x.1) (magnetic.energy_nonincreasing adjointB x.2)
    · exact LinearMap.congr_fun circulation x.1
    · exact LinearMap.congr_fun magneticRows x.2
    · exact LinearMap.congr_fun
        ((coordinates.effective_rows_iff_projected_zero electric adjointE (old_copy i)).mpr (exteriorRows i)) x.1

/-- The global preflight checks the magnetic observation and the electric curl of every
projected detail. -/
theorem exact_curl_magnetic_iff
    (electric : NestedMass Mc Mf I) (magnetic : NestedMass Nc Nf J)
    (coordinates : DetailCoordinates I A D F)
    (adjointE : IsAdjointPair Mc Mf I P) (adjointB : IsAdjointPair Nc Nf J PB)
    (stokes : Cc.comp A = O.comp Cf) (nested_flux : O.comp J = LinearMap.id) :
    (∃ R : E × Bf → C × Bc,
      EnergyNonincreasing (productForm Mc Nc) (productForm Mf Nf) R ∧
      (∀ x, Cc (R x).1 = O (Cf x.1)) ∧ ∀ x, (R x).2 = O x.2) ↔
    PB = O ∧ Cc.comp (P.comp D) = 0 := by
  simpa using exact_curl_magnetic_halo_iff (copyCoarse := fun i : Empty => i.elim)
    (copyFine := fun i : Empty => i.elim) electric magnetic coordinates adjointE adjointB stokes
    nested_flux (fun i => i.elim)

end ElectricMagnetic

section Matrix

open Matrix

variable {c e w : Type*} [Fintype c] [Fintype e] [Fintype w]

theorem isMetric_of_matrix_posDef [DecidableEq c] [StarRing K] [TrivialStar K]
    {M : Matrix c c K} (positive : M.PosDef) : IsMetric M.toBilin' := by
  refine ⟨⟨fun x y => ?_⟩, fun x nonzero => ?_⟩
  · have symmetric := Matrix.isHermitian_iff_isSymm.mp positive.isHermitian
    simp only [Matrix.toBilin'_apply']
    simpa only [symmetric.eq] using dotProduct_transpose_mulVec M x y
  · rw [Matrix.toBilin'_apply']
    simpa only [star_trivial] using positive.dotProduct_mulVec_pos nonzero

/-- An exact matrix pullback identity certifies nested mass pairings. -/
theorem nestedMass_of_matrix [DecidableEq c] [DecidableEq e] [StarRing K] [TrivialStar K]
    {Mc : Matrix c c K} {Mf : Matrix e e K} {I : Matrix e c K}
    (coarse : Mc.PosDef) (fine : Mf.PosDef) (pullback : Iᵀ * Mf * I = Mc) :
    NestedMass Mc.toBilin' Mf.toBilin' I.mulVecLin := by
  refine ⟨isMetric_of_matrix_posDef coarse, isMetric_of_matrix_posDef fine, fun x y => ?_⟩
  have identity := Matrix.toBilin'_comp Mf I I
  rw [pullback] at identity
  exact congrArg (fun H : BilinForm K (c → K) => H x y) identity

omit [LinearOrder K] in
/-- The full physical residual certifies the mass-adjoint equation. -/
theorem massAdjoint_of_matrix [DecidableEq c] [DecidableEq e]
    {Mc : Matrix c c K} {Mf : Matrix e e K} {I : Matrix e c K} {P : Matrix c e K}
    (residual : Mc * P = Iᵀ * Mf) : IsAdjointPair Mc.toBilin' Mf.toBilin' I.mulVecLin P.mulVecLin :=
  (isAdjointPair_toLinearMap₂' Mc Mf I P).mpr residual.symm

omit [LinearOrder K] in
/-- One column of the fine mass residual certifies that a refusal witness is orthogonal. -/
theorem orthogonal_of_matrix_residual [DecidableEq e] {Mf : Matrix e e K} {I : Matrix e c K}
    {z : e → K} (residual : (Iᵀ * Mf) *ᵥ z = 0) (x : c → K) :
    Mf.toBilin' (I.mulVecLin x) z = 0 := by
  rw [Matrix.toBilin'_apply', Matrix.mulVecLin_apply, dotProduct_comm (I *ᵥ x), dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, residual, zero_dotProduct]

omit [LinearOrder K] in
/-- The coordinate identities can be checked directly in the native matrices. -/
theorem detailCoordinates_of_matrix [DecidableEq c] [DecidableEq e] [DecidableEq w]
    {I : Matrix e c K} {A : Matrix c e K} {D : Matrix e w K} {F : Matrix w e K}
    (old_injection : A * I = 1) (old_detail : A * D = 0)
    (extract_injection : F * I = 0) (extract_detail : F * D = 1)
    (complete : I * A + D * F = 1) :
    DetailCoordinates I.mulVecLin A.mulVecLin D.mulVecLin F.mulVecLin := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (fun M : Matrix c c K => M.mulVecLin) old_injection
  · simpa using congrArg (fun M : Matrix c w K => M.mulVecLin) old_detail
  · simpa using congrArg (fun M : Matrix w c K => M.mulVecLin) extract_injection
  · simpa using congrArg (fun M : Matrix w w K => M.mulVecLin) extract_detail
  · simpa using congrArg (fun M : Matrix e e K => M.mulVecLin) complete

omit [LinearOrder K] in
/-- A projected-detail matrix solve yields the full mass adjoint `A + Q * F`. -/
theorem massAdjoint_of_matrix_detail_solve [DecidableEq c] [DecidableEq e]
    {Mc : Matrix c c K} {Mf : Matrix e e K} {I : Matrix e c K} {A : Matrix c e K}
    {D : Matrix e w K} {F : Matrix w e K} {Q : Matrix c w K}
    (pullback : Iᵀ * Mf * I = Mc) (complete : I * A + D * F = 1)
    (solve : Mc * Q = Iᵀ * Mf * D) :
    IsAdjointPair Mc.toBilin' Mf.toBilin' I.mulVecLin (A + Q * F).mulVecLin := by
  apply massAdjoint_of_matrix
  calc
    Mc * (A + Q * F) = Mc * A + (Mc * Q) * F := by simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (Iᵀ * Mf * I) * A + (Iᵀ * Mf * D) * F := by rw [pullback, solve]
    _ = (Iᵀ * Mf) * (I * A + D * F) := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = Iᵀ * Mf := by rw [complete, Matrix.mul_one]

/-- Native matrix observations specified by old-edge integration admit a unit-gain remap
exactly when their matrix of projected detail coefficients is zero. The rows of `L` can
include every circulation and every required exterior copy. -/
theorem exact_matrix_observations_iff_projected_zero [IsStrictOrderedRing K]
    [DecidableEq c] [DecidableEq e] [DecidableEq w] [StarRing K] [TrivialStar K] {o : Type*}
    {Mc : Matrix c c K} {Mf : Matrix e e K} {I : Matrix e c K} {A : Matrix c e K}
    {D : Matrix e w K} {F : Matrix w e K} {Q : Matrix c w K}
    (coarse : Mc.PosDef) (fine : Mf.PosDef) (pullback : Iᵀ * Mf * I = Mc)
    (coordinates : DetailCoordinates I.mulVecLin A.mulVecLin D.mulVecLin F.mulVecLin)
    (solve : Mc * Q = Iᵀ * Mf * D) (L : Matrix o c K) :
    (∃ R : (e → K) → (c → K), (∀ x, R x ⬝ᵥ Mc *ᵥ R x ≤ x ⬝ᵥ Mf *ᵥ x) ∧
      ∀ x, L *ᵥ R x = (L * A) *ᵥ x) ↔ L * Q = 0 := by
  have complete : I * A + D * F = 1 := by
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_add, Matrix.mulVecLin_one]
      using coordinates.complete
  have mass := nestedMass_of_matrix coarse fine pullback
  have adjoint := massAdjoint_of_matrix_detail_solve (A := A) (F := F) pullback complete solve
  have old : (L * A).mulVecLin = L.mulVecLin.comp A.mulVecLin := Matrix.mulVecLin_mul L A
  have decision := (mass.exact_observations_iff adjoint (coordinates.nested_rows old)).trans
    (coordinates.effective_rows_iff_projected_zero mass adjoint old)
  have projected : (A + Q * F).mulVecLin.comp D.mulVecLin = Q.mulVecLin := by
    simpa only [Matrix.mulVecLin_mul, Matrix.mulVecLin_add] using coordinates.projected_detail Q.mulVecLin
  rw [projected, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_zero] at decision
  simp only [EnergyNonincreasing, Matrix.toBilin'_apply', Matrix.mulVecLin_apply] at decision
  exact decision.trans (Matrix.toLin'.injective.eq_iff (a := L * Q) (b := 0))

end Matrix

end Max.RemeshingWriteHalo

/-- info: 'Max.RemeshingWriteHalo.NestedMass.orthogonal_row_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.NestedMass.orthogonal_row_gain

/-- info: 'Max.RemeshingWriteHalo.NestedMass.dual_gram_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.NestedMass.dual_gram_gap

/-- info: 'Max.RemeshingWriteHalo.NestedMass.exact_copies_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.NestedMass.exact_copies_iff

/-- info: 'Max.RemeshingWriteHalo.DetailCoordinates.deficit_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.DetailCoordinates.deficit_factor

/-- info: 'Max.RemeshingWriteHalo.DetailCoordinates.dual_gram_gap_of_detail_solve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.DetailCoordinates.dual_gram_gap_of_detail_solve

/-- info: 'Max.RemeshingWriteHalo.exact_curl_magnetic_halo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.exact_curl_magnetic_halo_iff

/-- info: 'Max.RemeshingWriteHalo.exact_matrix_observations_iff_projected_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHalo.exact_matrix_observations_iff_projected_zero
