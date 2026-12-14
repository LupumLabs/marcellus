import Max.Remeshing.RemeshingWriteHalo

/-! # Minimum-mass lift of simultaneous copied rows

Work inside the allowed correction space with its inherited mass. A lift of the copied
rows is minimized by removing its component in the row kernel. The Riesz representatives
of row multipliers give the exact quadratic budget test over the original ordered field.
-/

namespace Max.RemeshingJointCopy

open LinearMap (BilinForm)
open Module (Dual)
open PassiveFeedback (IsMetric)
open RemeshingWriteHalo (riesz riesz_apply)

set_option autoImplicit false

variable {K V D Row : Type*} [Field K] [LinearOrder K]
  [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
  [AddCommGroup Row] [Module K Row]
  {M : BilinForm K V} {S : BilinForm K D}

/-- An allowed subspace inherits the original mass without changing its units. -/
theorem restrictMetric (hM : IsMetric M) (U : Submodule K V) : IsMetric (M.restrict U) := by
  refine ⟨⟨fun v w => hM.symm.eq (v : V) (w : V)⟩, fun v nonzero => ?_⟩
  exact hM.pos (v : V) fun zero => nonzero (Subtype.ext zero)

private theorem metric_eq_zero_of_nonpos (hM : IsMetric M) {v : V} (h : M v v ≤ 0) :
    v = 0 := by
  by_contra nonzero
  exact (hM.pos v nonzero).not_ge h

private theorem eq_of_pairings (hM : IsMetric M) {v w : V} (h : ∀ z, M v z = M w z) :
    v = w := by
  apply sub_eq_zero.mp (metric_eq_zero_of_nonpos hM _)
  rw [BilinForm.sub_left, h, sub_self]

/-- The pairing residual identifies a submitted Riesz representative. -/
theorem riesz_eq_of_pairing [FiniteDimensional K V] (hM : IsMetric M) (l : Dual K V) {v : V}
    (paired : ∀ x, M v x = l x) : riesz hM l = v :=
  eq_of_pairings hM fun x => (riesz_apply hM l x).trans (paired x).symm

omit [LinearOrder K] in
/-- A supplied feasible lift certifies the range inclusion. -/
theorem compatible_of_lift {J : V →ₗ[K] Row} {B : D →ₗ[K] Row} {L : D →ₗ[K] V}
    (copies : J.comp L = B) : LinearMap.range B ≤ LinearMap.range J := by
  rintro _ ⟨d, rfl⟩
  exact ⟨L d, LinearMap.congr_fun copies d⟩

omit [LinearOrder K] in
/-- Each relation among the allowed rows must also hold for their discrepancies. -/
theorem compatible_iff_row_relations (J : V →ₗ[K] Row) (B : D →ₗ[K] Row) :
    LinearMap.range B ≤ LinearMap.range J ↔
      ∀ y : Dual K Row, y.comp J = 0 → y.comp B = 0 := by
  constructor
  · intro compatible y relation
    ext d
    obtain ⟨v, hv⟩ := compatible (LinearMap.mem_range_self B d)
    change y (B d) = 0
    rw [← hv]
    exact LinearMap.congr_fun relation v
  · intro relations r hr
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range J) r).mp
    intro y hy
    obtain ⟨d, rfl⟩ := hr
    rw [Submodule.mem_dualAnnihilator] at hy
    have relation : y.comp J = 0 := LinearMap.ext fun v => hy _ (LinearMap.mem_range_self J v)
    exact LinearMap.congr_fun (relations y relation) d

omit [LinearOrder K] in
/-- Stationarity on the row kernel can be replayed by a multiplier equation on all of
the correction space. -/
theorem stationary_iff_row_multiplier (J : V →ₗ[K] Row) (v : V) :
    (∀ k, J k = 0 → M v k = 0) ↔ ∃ y : Dual K Row, ∀ x, M v x = y (J x) := by
  constructor
  · intro stationary
    have mem : M v ∈ LinearMap.range J.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun k hk => stationary k (LinearMap.mem_ker.mp hk)
    obtain ⟨y, hy⟩ := mem
    exact ⟨y, fun x => (LinearMap.congr_fun hy x).symm⟩
  · rintro ⟨y, hy⟩ k hk
    rw [hy, hk, map_zero]

section LeastLift

variable (hM : IsMetric M) (J : V →ₗ[K] Row) (B : D →ₗ[K] Row)
include hM

private theorem orthogonal_restriction_injective :
    Function.Injective (J.domRestrict (M.orthogonal (LinearMap.ker J))) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hker : (v : V) ∈ LinearMap.ker J := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)
  have zero : M (v : V) (v : V) = 0 := v.property (v : V) hker
  exact Subtype.ext (metric_eq_zero_of_nonpos hM zero.le)

variable [FiniteDimensional K V]

private theorem range_orthogonal_restriction :
    LinearMap.range (J.domRestrict (M.orthogonal (LinearMap.ker J))) = LinearMap.range J := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    let k := riesz (restrictMetric hM (LinearMap.ker J)) ((M v).domRestrict (LinearMap.ker J))
    refine ⟨⟨v - (k : V), ?_⟩, ?_⟩
    · intro w hw
      change M w (v - (k : V)) = 0
      rw [hM.symm.eq w, BilinForm.sub_left]
      exact sub_eq_zero.mpr
        (riesz_apply (restrictMetric hM (LinearMap.ker J)) ((M v).domRestrict (LinearMap.ker J))
          ⟨w, hw⟩).symm
    · change J (v - (k : V)) = J v
      rw [map_sub, LinearMap.mem_ker.mp k.property, sub_zero]

/-- Invert the copied rows on the orthogonal complement of their kernel, where their
restriction is injective with the same range as the original rows. -/
noncomputable def leastLift (compatible : LinearMap.range B ≤ LinearMap.range J) : D →ₗ[K] V :=
  let U := M.orthogonal (LinearMap.ker J)
  U.subtype.comp (B.codLift (J.domRestrict U) (orthogonal_restriction_injective hM J)
    (fun d => by
      change B d ∈ LinearMap.range (J.domRestrict U)
      rw [range_orthogonal_restriction hM J]
      exact compatible (LinearMap.mem_range_self B d)))

theorem leastLift_copies (compatible : LinearMap.range B ≤ LinearMap.range J) :
    J.comp (leastLift hM J B compatible) = B := by
  unfold leastLift
  rw [← LinearMap.comp_assoc, ← LinearMap.domRestrict]
  exact LinearMap.comp_codLift _ _ _ _

theorem leastLift_stationary (compatible : LinearMap.range B ≤ LinearMap.range J) (d : D)
    (k : V) (hk : J k = 0) : M (leastLift hM J B compatible d) k = 0 := by
  have orthogonal : leastLift hM J B compatible d ∈ M.orthogonal (LinearMap.ker J) := by
    unfold leastLift
    exact Submodule.coe_mem _
  rw [hM.symm.eq]
  exact (BilinForm.mem_orthogonal_iff.mp orthogonal) k (LinearMap.mem_ker.mpr hk)

/-- Range inclusion is sufficient for a linear lift over the same field. -/
theorem feasible_iff_compatible :
    (∃ L : D →ₗ[K] V, J.comp L = B) ↔ LinearMap.range B ≤ LinearMap.range J :=
  ⟨fun ⟨_, copies⟩ => compatible_of_lift copies,
    fun compatible => ⟨leastLift hM J B compatible, leastLift_copies hM J B compatible⟩⟩

/-- Exact row residuals and stationarity identify a submitted minimum-mass lift. -/
theorem leastLift_eq_of_stationary (compatible : LinearMap.range B ≤ LinearMap.range J)
    {L : D →ₗ[K] V} (copies : J.comp L = B)
    (stationary : ∀ d k, J k = 0 → M (L d) k = 0) : L = leastLift hM J B compatible := by
  ext d
  let k := L d - leastLift hM J B compatible d
  have hk : J k = 0 := by
    change J (L d - leastLift hM J B compatible d) = 0
    rw [map_sub]
    change (J.comp L) d - (J.comp (leastLift hM J B compatible)) d = 0
    rw [copies, leastLift_copies, sub_self]
  apply sub_eq_zero.mp (metric_eq_zero_of_nonpos hM (v := k) _)
  change M (L d - leastLift hM J B compatible d) k ≤ 0
  rw [BilinForm.sub_left, stationary d k hk, leastLift_stationary hM J B compatible d k hk, sub_self]

/-- A primal replay needs copied values on the detail basis and stationarity pairings
between that basis and a basis of the row kernel. -/
theorem leastLift_eq_of_basis_residuals (compatible : LinearMap.range B ≤ LinearMap.range J)
    {ι κ : Type*} (detailBasis : Module.Basis ι K D) (kernelBasis : Module.Basis κ K (LinearMap.ker J))
    {L : D →ₗ[K] V} (copies : ∀ i, J (L (detailBasis i)) = B (detailBasis i))
    (stationary : ∀ i j, M (L (detailBasis i)) (kernelBasis j) = 0) :
    L = leastLift hM J B compatible := by
  apply leastLift_eq_of_stationary hM J B compatible (detailBasis.ext copies)
  have pairing_zero : (M.domRestrict₂ (LinearMap.ker J)).comp L = 0 := by
    apply detailBasis.ext
    intro i
    exact kernelBasis.ext (stationary i)
  intro d k hk
  exact LinearMap.congr_fun (LinearMap.congr_fun pairing_zero d) ⟨k, LinearMap.mem_ker.mpr hk⟩

end LeastLift

section Optimality

private theorem metric_nonneg (hM : IsMetric M) (v : V) : 0 ≤ M v v := by
  by_cases zero : v = 0
  · simp [zero]
  · exact (hM.pos v zero).le

/-- Stationarity gives an exact energy decomposition for every other vector with
the same copied rows. -/
theorem energy_split_of_stationary (hM : IsMetric M) {J : V →ₗ[K] Row} {v z : V}
    (same_rows : J z = J v) (stationary : ∀ k, J k = 0 → M v k = 0) :
    M z z = M v v + M (z - v) (z - v) := by
  have zero : M v (z - v) = 0 := stationary _ (by rw [map_sub, same_rows, sub_self])
  conv_lhs => rw [← add_sub_cancel v z]
  rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right,
    hM.symm.eq (z - v) v, zero, add_zero, zero_add]

variable [IsStrictOrderedRing K] [FiniteDimensional K V]
  (hM : IsMetric M) (J : V →ₗ[K] Row) (B : D →ₗ[K] Row)
  (compatible : LinearMap.range B ≤ LinearMap.range J)

/-- Every distinct feasible vector has strictly greater mass in its detail direction. -/
theorem leastLift_strict (d : D) {z : V} (copies : J z = B d)
    (distinct : z ≠ leastLift hM J B compatible d) :
    M (leastLift hM J B compatible d) (leastLift hM J B compatible d) < M z z := by
  rw [energy_split_of_stationary hM
    (copies.trans (LinearMap.congr_fun (leastLift_copies hM J B compatible) d).symm)
    (leastLift_stationary hM J B compatible d)]
  exact lt_add_of_pos_right _ (hM.pos _ (sub_ne_zero.mpr distinct))

/-- The least lift minimizes the pulled-back mass in every detail direction at once. -/
theorem leastLift_optimal {L : D →ₗ[K] V} (copies : J.comp L = B) (d : D) :
    M (leastLift hM J B compatible d) (leastLift hM J B compatible d) ≤ M (L d) (L d) := by
  rw [energy_split_of_stationary hM
    ((LinearMap.congr_fun copies d).trans (LinearMap.congr_fun (leastLift_copies hM J B compatible) d).symm)
    (leastLift_stationary hM J B compatible d)]
  exact le_add_of_nonneg_right (metric_nonneg hM _)

end Optimality

section Budget

variable [IsStrictOrderedRing K]

private theorem metric_pairing_sq_le (hM : IsMetric M) (v w : V) :
    (M v w) ^ 2 ≤ M v v * M w w :=
  M.apply_sq_le_of_symm (metric_nonneg hM) (BilinForm.isSymm_iff.mp hM.symm) v w

private theorem energy_le_mul_of_sq_le_mul {ε a b : K} (nonnegative : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (bound : a ^ 2 ≤ a * (ε * b)) : a ≤ ε * b := by
  rcases ha.eq_or_lt with zero | positive
  · rw [← zero]
    exact mul_nonneg nonnegative hb
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using bound) positive

/-- A copied value within budget bounds the squared detail Riesz norm of every row
multiplier. The equations can be replayed with supplied representatives. -/
theorem dual_energy_le_of_lift (hM : IsMetric M) (hS : IsMetric S)
    {J : V →ₗ[K] Row} {B : D →ₗ[K] Row} {ε : K} (nonnegative : 0 ≤ ε)
    {y : Dual K Row} {u z : V} {w : D}
    (coarse_solve : ∀ x, M u x = y (J x)) (detail_solve : ∀ d, S w d = y (B d))
    (copies : J z = B w) (bound : M z z ≤ ε * S w w) : S w w ≤ ε * M u u := by
  have pairing : M u z = S w w := (coarse_solve z).trans ((congrArg y copies).trans (detail_solve w).symm)
  apply energy_le_mul_of_sq_le_mul nonnegative (metric_nonneg hS w) (metric_nonneg hM u)
  calc
    _ = (M u z) ^ 2 := by rw [pairing]
    _ ≤ M u u * M z z := metric_pairing_sq_le hM u z
    _ ≤ M u u * (ε * S w w) := mul_le_mul_of_nonneg_left bound (metric_nonneg hM u)
    _ = _ := by ac_rfl

/-- A strict dual certificate gives a failing input `w` for every candidate that
copies the specified rows at that input. -/
theorem budget_violation_of_dual_certificate (hM : IsMetric M) (hS : IsMetric S)
    {J : V →ₗ[K] Row} {B : D →ₗ[K] Row} {ε : K} (nonnegative : 0 ≤ ε)
    {y : Dual K Row} {u z : V} {w : D}
    (coarse_solve : ∀ x, M u x = y (J x)) (detail_solve : ∀ d, S w d = y (B d))
    (strict : ε * M u u < S w w) (copies : J z = B w) : ε * S w w < M z z :=
  lt_of_not_ge fun bound => strict.not_ge
    (dual_energy_le_of_lift hM hS nonnegative coarse_solve detail_solve copies bound)

/-- For a dual refusal the two Riesz residuals can be checked on bases of the
original correction and detail spaces. -/
theorem budget_violation_of_dual_basis (hM : IsMetric M) (hS : IsMetric S)
    {ι κ : Type*} (coarseBasis : Module.Basis ι K V) (detailBasis : Module.Basis κ K D)
    {J : V →ₗ[K] Row} {B : D →ₗ[K] Row} {ε : K} (nonnegative : 0 ≤ ε)
    {y : Dual K Row} {u z : V} {w : D}
    (coarse_solve : ∀ i, M u (coarseBasis i) = y (J (coarseBasis i)))
    (detail_solve : ∀ j, S w (detailBasis j) = y (B (detailBasis j)))
    (strict : ε * M u u < S w w) (copies : J z = B w) : ε * S w w < M z z := by
  have coarse : M u = y.comp J := coarseBasis.ext coarse_solve
  have detail : S w = y.comp B := detailBasis.ext detail_solve
  exact budget_violation_of_dual_certificate hM hS nonnegative (y := y)
    (LinearMap.congr_fun coarse) (LinearMap.congr_fun detail) strict copies

/-- The primal quadratic budget can be replayed as positive semidefiniteness of the
slack form in the original detail metric. -/
theorem budget_iff_slack_psd (hM : IsMetric M) (hS : IsMetric S) (L : D →ₗ[K] V) (ε : K) :
    (∀ d, M (L d) (L d) ≤ ε * S d d) ↔ (ε • S - M.comp L L).IsPosSemidef := by
  have symm : (ε • S - M.comp L L).IsSymm := ⟨fun d e => by
    change ε * S d e - M (L d) (L e) = ε * S e d - M (L e) (L d)
    rw [hS.symm.eq d e, hM.symm.eq (L d) (L e)]⟩
  exact ⟨fun bound => ⟨symm, ⟨fun d => sub_nonneg.mpr (bound d)⟩⟩,
    fun slack d => sub_nonneg.mp (slack.isNonneg.nonneg d)⟩

variable [FiniteDimensional K V] [FiniteDimensional K D]
  (hM : IsMetric M) (hS : IsMetric S) (J : V →ₗ[K] Row) (B : D →ₗ[K] Row)

/-- For the least lift, the primal budget is exactly the dual inequality on all
row multipliers, including multipliers that represent a row relation. -/
theorem leastLift_budget_iff_dual (compatible : LinearMap.range B ≤ LinearMap.range J)
    {ε : K} (nonnegative : 0 ≤ ε) :
    (∀ d, M (leastLift hM J B compatible d) (leastLift hM J B compatible d) ≤ ε * S d d) ↔
      ∀ y : Dual K Row, S (riesz hS (y.comp B)) (riesz hS (y.comp B)) ≤
        ε * M (riesz hM (y.comp J)) (riesz hM (y.comp J)) := by
  constructor
  · intro bound y
    exact dual_energy_le_of_lift hM hS nonnegative (riesz_apply hM (y.comp J))
      (riesz_apply hS (y.comp B))
      (LinearMap.congr_fun (leastLift_copies hM J B compatible) _) (bound _)
  · intro dual d
    let v := leastLift hM J B compatible d
    obtain ⟨y, coarse_solve⟩ := (stationary_iff_row_multiplier J v).mp
      (leastLift_stationary hM J B compatible d)
    let w := riesz hS (y.comp B)
    have copies : J v = B d := LinearMap.congr_fun (leastLift_copies hM J B compatible) d
    have pairing : S w d = M v v := by
      rw [coarse_solve, copies]
      exact riesz_apply hS (y.comp B) d
    have tested : S w w ≤ ε * M v v := by
      simpa only [riesz_eq_of_pairing hM (y.comp J) coarse_solve] using dual y
    change M v v ≤ ε * S d d
    apply energy_le_mul_of_sq_le_mul nonnegative (metric_nonneg hM v) (metric_nonneg hS d)
    calc
      _ = (S w d) ^ 2 := by rw [pairing]
      _ ≤ S w w * S d d := metric_pairing_sq_le hS w d
      _ ≤ (ε * M v v) * S d d := mul_le_mul_of_nonneg_right tested (metric_nonneg hS d)
      _ = _ := by ac_rfl

/-- The joint copied-row budget is feasible exactly when the two Riesz energies obey
the multiplier inequality. A zero restricted row enforces its own compatibility check. -/
theorem budget_iff_dual {ε : K} (nonnegative : 0 ≤ ε) :
    (∃ L : D →ₗ[K] V, J.comp L = B ∧ ∀ d, M (L d) (L d) ≤ ε * S d d) ↔
      ∀ y : Dual K Row, S (riesz hS (y.comp B)) (riesz hS (y.comp B)) ≤
        ε * M (riesz hM (y.comp J)) (riesz hM (y.comp J)) := by
  constructor
  · rintro ⟨L, copies, bound⟩ y
    exact dual_energy_le_of_lift hM hS nonnegative (riesz_apply hM (y.comp J))
      (riesz_apply hS (y.comp B)) (LinearMap.congr_fun copies _) (bound _)
  · intro dual
    have compatible : LinearMap.range B ≤ LinearMap.range J := by
      apply (compatible_iff_row_relations J B).mpr
      intro y relation
      have coarse_zero : riesz hM (y.comp J) = 0 :=
        riesz_eq_of_pairing hM (y.comp J) (by simp [relation])
      have detail_zero : riesz hS (y.comp B) = 0 := metric_eq_zero_of_nonpos hS (by
        simpa only [coarse_zero, BilinForm.zero_left, mul_zero] using dual y)
      ext d
      simpa only [detail_zero, BilinForm.zero_left, LinearMap.zero_apply]
        using (riesz_apply hS (y.comp B) d).symm
    exact ⟨leastLift hM J B compatible, leastLift_copies hM J B compatible,
      (leastLift_budget_iff_dual hM hS J B compatible nonnegative).mpr dual⟩

end Budget

/-- An invertible change of detail coordinates preserves the budget verdict when the
detail metric and copied discrepancy are both pulled back. -/
theorem budget_iff_change_detail_coordinates {D' : Type*} [AddCommGroup D'] [Module K D']
    (e : D' ≃ₗ[K] D) (J : V →ₗ[K] Row) (B : D →ₗ[K] Row) (ε : K) :
    (∃ L : D →ₗ[K] V, J.comp L = B ∧ ∀ d, M (L d) (L d) ≤ ε * S d d) ↔
      ∃ L : D' →ₗ[K] V, J.comp L = B.comp e.toLinearMap ∧
        ∀ d, M (L d) (L d) ≤ ε * S (e d) (e d) := by
  constructor
  · rintro ⟨L, copies, bound⟩
    refine ⟨L.comp e.toLinearMap, ?_, fun d => bound (e d)⟩
    rw [← LinearMap.comp_assoc, copies]
  · rintro ⟨L, copies, bound⟩
    refine ⟨L.comp e.symm.toLinearMap, ?_, fun d => ?_⟩
    · ext d
      change (J.comp L) (e.symm d) = B d
      rw [copies, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
    · change M (L (e.symm d)) (L (e.symm d)) ≤ ε * S d d
      simpa only [e.apply_symm_apply] using bound (e.symm d)

end Max.RemeshingJointCopy

/-- info: 'Max.RemeshingJointCopy.compatible_iff_row_relations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.compatible_iff_row_relations

/-- info: 'Max.RemeshingJointCopy.leastLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift

/-- info: 'Max.RemeshingJointCopy.leastLift_copies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift_copies

/-- info: 'Max.RemeshingJointCopy.leastLift_eq_of_basis_residuals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift_eq_of_basis_residuals

/-- info: 'Max.RemeshingJointCopy.leastLift_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift_strict

/-- info: 'Max.RemeshingJointCopy.leastLift_optimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift_optimal

/-- info: 'Max.RemeshingJointCopy.budget_violation_of_dual_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.budget_violation_of_dual_basis

/-- info: 'Max.RemeshingJointCopy.budget_iff_slack_psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.budget_iff_slack_psd

/-- info: 'Max.RemeshingJointCopy.leastLift_budget_iff_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.leastLift_budget_iff_dual

/-- info: 'Max.RemeshingJointCopy.budget_iff_dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.budget_iff_dual

/-- info: 'Max.RemeshingJointCopy.budget_iff_change_detail_coordinates' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.budget_iff_change_detail_coordinates
