import Max.Remeshing.RemeshingClosedInstrument

/-! # Lifting a patch gap to physical projection words

The restriction and starting extension encode the Whitney comparison fields,
Theorem B. A restriction is contractive in the physical norms. The extension
is a section on the local source, and its exact local common fields lift to
full common fields. Source fields in the restriction kernel are also common.
For Whitney spaces these properties require complete interface degrees of
freedom and the common retained exterior. The template Gram inequalities and
their relation to the full physical mass are inputs to this module.

The report's squared norm loss is twice the energy loss `loss` used here.
The closed read constant is `√α + √(α - 1)`, where `α` is the squared
extension constant divided by the local squared sine.
-/

namespace Max.RemeshingProjectionRestriction

open Max.RemeshingProjectionCycle
open scoped InnerProductSpace

set_option autoImplicit false

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The extension acts on the local source. A map defined on that subspace can
be precomposed with its local orthogonal projector to obtain the displayed type. -/
structure PatchRestriction (source target : Projection H)
    (localSource localTarget : Projection K) where
  restrict : H →ₗ[ℝ] K
  extend : K →ₗ[ℝ] H
  contractive : ∀ x, ‖restrict x‖ ≤ ‖x‖
  restrict_source : ∀ x, source x = x → localSource (restrict x) = restrict x
  restrict_target : ∀ x, target x = x → localTarget (restrict x) = restrict x
  section_on_source : ∀ q, localSource q = q → restrict (extend q) = q
  extend_source : ∀ q, localSource q = q → source (extend q) = extend q
  kernel_common : ∀ x, source x = x → restrict x = 0 → target x = x
  extend_common : ∀ q, localSource q = q → localTarget q = q → target (extend q) = extend q

variable {source target : Projection H} {localSource localTarget : Projection K}

/-- On the full source, local target membership determines exact full target
membership by splitting off the extension of the restriction. -/
theorem PatchRestriction.target_fixed_iff
    (patch : PatchRestriction source target localSource localTarget)
    {x : H} (hx : source x = x) :
    target x = x ↔ localTarget (patch.restrict x) = patch.restrict x := by
  refine ⟨patch.restrict_target x, ?_⟩
  intro localFixed
  let e := patch.extend (patch.restrict x)
  have localInSource := patch.restrict_source x hx
  have sourceFixed : source e = e := patch.extend_source _ localInSource
  have targetFixed : target e = e := patch.extend_common _ localInSource localFixed
  have restInSource : source (x - e) = x - e := by
    rw [map_sub, hx, sourceFixed]
  have restZero : patch.restrict (x - e) = 0 := by
    rw [map_sub, patch.section_on_source _ localInSource, sub_self]
  have restInTarget := patch.kernel_common _ restInSource restZero
  have added : target (x - e + e) = x - e + e := by
    rw [map_add, restInTarget, targetFixed]
  simpa only [sub_add_cancel] using added

/-- Every full target comparison restricts to a local comparison. -/
theorem PatchRestriction.target_residual_sq_le
    (patch : PatchRestriction source target localSource localTarget) (x : H) :
    ‖patch.restrict x - localTarget (patch.restrict x)‖ ^ 2 ≤ ‖x - target x‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    _ ≤ ‖patch.restrict x - patch.restrict (target x)‖ :=
      localTarget.residual_le_of_fixed _ _
        (patch.restrict_target _ (target.idempotent x))
    _ = ‖patch.restrict (x - target x)‖ := by rw [map_sub]
    _ ≤ _ := patch.contractive _

/-- Lift the local error from the common field and subtract it from the full
source. The restriction of the resulting comparison field is exactly common. -/
theorem PatchRestriction.common_residual_sq_le
    (patch : PatchRestriction source target localSource localTarget)
    (common : Projection H) (localCommon : Projection K) (extensionSq : ℝ)
    (common_exact : ∀ x, common x = x ↔ source x = x ∧ target x = x)
    (local_exact : ∀ q, localCommon q = q ↔ localSource q = q ∧ localTarget q = q)
    (stable : ∀ q, localSource q = q → ‖patch.extend q‖ ^ 2 ≤ extensionSq * ‖q‖ ^ 2)
    {x : H} (hx : source x = x) :
    ‖x - common x‖ ^ 2 ≤
      extensionSq * ‖patch.restrict x - localCommon (patch.restrict x)‖ ^ 2 := by
  let q := patch.restrict x
  let z := localCommon q
  let error := q - z
  have q_source : localSource q = q := patch.restrict_source _ hx
  obtain ⟨z_source, z_target⟩ := (local_exact z).mp (localCommon.idempotent q)
  have error_source : localSource error = error := by
    change localSource.toLinearMap (q - z) = _
    rw [map_sub, q_source, z_source]
  let comparison := x - patch.extend error
  have comparison_source : source comparison = comparison := by
    change source.toLinearMap (x - patch.extend error) = _
    rw [map_sub, hx, patch.extend_source _ error_source]
  have comparison_restrict : patch.restrict comparison = z := by
    change patch.restrict (x - patch.extend error) = z
    rw [map_sub, patch.section_on_source _ error_source]
    exact sub_sub_cancel q z
  have comparison_target : target comparison = comparison :=
    (patch.target_fixed_iff comparison_source).mpr (by rwa [comparison_restrict])
  have best := common.residual_le_of_fixed x comparison
    ((common_exact comparison).mpr ⟨comparison_source, comparison_target⟩)
  have bound : ‖x - common x‖ ≤ ‖patch.extend error‖ := by
    simpa only [comparison, sub_sub_cancel] using best
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (stable error error_source)

/-- A local squared sine bound transfers with the squared amplification of
the starting extension. The argument uses only membership and distances. -/
theorem PatchRestriction.lift_gap
    (patch : PatchRestriction source target localSource localTarget)
    (common : Projection H) (localCommon : Projection K) (extensionSq localGap : ℝ)
    (extension_nonneg : 0 ≤ extensionSq) (gap_nonneg : 0 ≤ localGap)
    (common_exact : ∀ x, common x = x ↔ source x = x ∧ target x = x)
    (local_exact : ∀ q, localCommon q = q ↔ localSource q = q ∧ localTarget q = q)
    (stable : ∀ q, localSource q = q → ‖patch.extend q‖ ^ 2 ≤ extensionSq * ‖q‖ ^ 2)
    (gap : ∀ q, localSource q = q →
      localGap * ‖q - localCommon q‖ ^ 2 ≤ ‖q - localTarget q‖ ^ 2)
    {x : H} (hx : source x = x) :
    localGap * ‖x - common x‖ ^ 2 ≤ extensionSq * ‖x - target x‖ ^ 2 := by
  calc
    _ ≤ localGap * (extensionSq * ‖patch.restrict x - localCommon (patch.restrict x)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (patch.common_residual_sq_le common localCommon
        extensionSq common_exact local_exact stable hx) gap_nonneg
    _ = extensionSq * (localGap * ‖patch.restrict x - localCommon (patch.restrict x)‖ ^ 2) := by
      rw [mul_left_comm]
    _ ≤ extensionSq * ‖patch.restrict x - localTarget (patch.restrict x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (gap _ (patch.restrict_source _ hx)) extension_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left (patch.target_residual_sq_le x) extension_nonneg

/-- Exact zero first-step loss can be tested with the local intersection on
every starting field, including fields supported entirely in the common kernel. -/
theorem PatchRestriction.zero_step_loss_iff
    (patch : PatchRestriction source target localSource localTarget)
    (localCommon : Projection K)
    (local_exact : ∀ q, localCommon q = q ↔ localSource q = q ∧ localTarget q = q)
    {x : H} (hx : source x = x) :
    loss [target] x = 0 ↔ localCommon (patch.restrict x) = patch.restrict x := by
  rw [zero_loss_iff, local_exact]
  simpa only [List.mem_singleton, forall_eq, patch.restrict_source _ hx, true_and] using
    patch.target_fixed_iff hx

/-- A local certificate for a target whose exact intersection with the full
start is the common space of the entire word. -/
structure PatchGap (source target common : Projection H) (localSource : Projection K)
    (extensionSq localGap : ℝ) where
  localTarget : Projection K
  localCommon : Projection K
  restriction : PatchRestriction source target localSource localTarget
  common_exact : ∀ x, common x = x ↔ source x = x ∧ target x = x
  local_exact : ∀ q, localCommon q = q ↔ localSource q = q ∧ localTarget q = q
  stable : ∀ q, localSource q = q → ‖restriction.extend q‖ ^ 2 ≤ extensionSq * ‖q‖ ^ 2
  gap : ∀ q, localSource q = q →
    localGap * ‖q - localCommon q‖ ^ 2 ≤ ‖q - localTarget q‖ ^ 2

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] in
private theorem loss_sub_fixed (w : List (Projection H)) (x c : H)
    (fixed : ∀ p ∈ w, p c = c) : loss w (x - c) = loss w x := by
  induction w generalizing x with
  | nil => rfl
  | cons p tail ih =>
    have shifted : p (x - c) = p x - c := by
      rw [map_sub, fixed p (List.mem_cons_self ..)]
    simp only [loss, shifted, sub_sub_sub_cancel_right]
    rw [ih (p x) (fun q hq => fixed q (List.mem_cons_of_mem _ hq))]

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] in
/-- A coercive window: if the squared distance of `x` from a space `common`
fixed by every target is at most `k` times twice the loss, then the endpoint
moves by at most `√k + √(k - 1)` times the square root of twice the loss. -/
theorem displacement_sq_of_loss (common : Projection H)
    (w : List (Projection H)) (x : H) (k : ℝ) (one_le_k : 1 ≤ k)
    (fixed : ∀ p ∈ w, p (common x) = common x)
    (gap : ‖x - common x‖ ^ 2 ≤ k * (2 * loss w x)) :
    ‖wordMap w x - x‖ ^ 2 ≤ (Real.sqrt k + Real.sqrt (k - 1)) ^ 2 * (2 * loss w x) := by
  let z := x - common x
  let y := wordMap w z
  have displacement : wordMap w x - x = y - z := by
    dsimp only [y, z]
    rw [map_sub, wordMap_fixes w (common x) fixed, sub_sub_sub_cancel_right]
  have energy : 2 * loss w x = ‖z‖ ^ 2 - ‖y‖ ^ 2 := by
    change _ = ‖x - common x‖ ^ 2 - ‖wordMap w (x - common x)‖ ^ 2
    rw [← word_loss, loss_sub_fixed w x _ fixed]
  change ‖z‖ ^ 2 ≤ k * (2 * loss w x) at gap
  have endpointSq : ‖y‖ ^ 2 ≤ (k - 1) * (2 * loss w x) := by
    nlinarith only [energy, gap]
  have startBound : ‖z‖ ≤ Real.sqrt k * Real.sqrt (2 * loss w x) := by
    rw [← Real.sqrt_mul (zero_le_one.trans one_le_k)]
    exact Real.le_sqrt_of_sq_le gap
  have endBound : ‖y‖ ≤ Real.sqrt (k - 1) * Real.sqrt (2 * loss w x) := by
    rw [← Real.sqrt_mul (sub_nonneg.mpr one_le_k)]
    exact Real.le_sqrt_of_sq_le endpointSq
  have distance : ‖y - z‖ ≤ (Real.sqrt k + Real.sqrt (k - 1)) * Real.sqrt (2 * loss w x) := by
    rw [add_mul]
    exact (norm_sub_le y z).trans (by linarith only [startBound, endBound])
  calc
    _ = ‖y - z‖ ^ 2 := by rw [displacement]
    _ ≤ ((Real.sqrt k + Real.sqrt (k - 1)) * Real.sqrt (2 * loss w x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) distance 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (loss_nonnegative w x))]

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] in
/-- Initial copies of the start leave its fields fixed. The first different
target supplies the loss bound, and the rest of the word can have any length. -/
theorem word_displacement_sq_of_target_gaps (start common : Projection H)
    (w : List (Projection H)) (x : H) (k : ℝ) (one_le_k : 1 ≤ k)
    (hx : start x = x)
    (fixed : ∀ p ∈ w, p (common x) = common x)
    (gap : ∀ p ∈ w, p ≠ start → ‖x - common x‖ ^ 2 ≤ k * ‖x - p x‖ ^ 2) :
    ‖wordMap w x - x‖ ^ 2 ≤ (Real.sqrt k + Real.sqrt (k - 1)) ^ 2 * (2 * loss w x) := by
  classical
  induction w with
  | nil => simp [loss]
  | cons p tail ih =>
    by_cases first : p = start
    · subst p
      have skip : loss (start :: tail) x = loss tail x := by simp [loss, hx]
      rw [wordMap_cons, hx, skip]
      exact ih (fun q hq => fixed q (List.mem_cons_of_mem _ hq))
        (fun q hq different => gap q (List.mem_cons_of_mem _ hq) different)
    · have firstLoss : ‖x - p x‖ ^ 2 ≤ 2 * loss (p :: tail) x := by
        change _ ≤ 2 * (‖x - p x‖ ^ 2 / 2 + loss tail (p x))
        linarith only [loss_nonnegative tail (p x)]
      have startBound := gap p (List.mem_cons_self ..) first
      exact displacement_sq_of_loss common _ x k one_le_k fixed
        (startBound.trans (mul_le_mul_of_nonneg_left firstLoss (zero_le_one.trans one_le_k)))

/-- Patch certificates with squared extension constant `extensionSq` and local
squared sine `sineSq` give the first-loss distance control with
`α = extensionSq / sineSq`. The hypotheses `sine_pos` and `sine_le` make `α ≥ 1`. -/
theorem word_displacement_sq_of_patches (start common : Projection H)
    (localStart : Projection K) (w : List (Projection H)) (x : H) (extensionSq sineSq : ℝ)
    (sine_pos : 0 < sineSq) (sine_le : sineSq ≤ extensionSq) (hx : start x = x)
    (fixed : ∀ p ∈ w, p (common x) = common x)
    (patches : ∀ p ∈ w, p ≠ start →
      Nonempty (PatchGap start p common localStart extensionSq sineSq)) :
    ‖wordMap w x - x‖ ^ 2 ≤
      (Real.sqrt (extensionSq / sineSq) + Real.sqrt (extensionSq / sineSq - 1)) ^ 2 *
        (2 * loss w x) := by
  have gaps (p : Projection H) (mem : p ∈ w) (different : p ≠ start) :
      ‖x - common x‖ ^ 2 ≤ extensionSq / sineSq * ‖x - p x‖ ^ 2 := by
    obtain ⟨patch⟩ := patches p mem different
    have lifted := patch.restriction.lift_gap common patch.localCommon extensionSq sineSq
      (sine_pos.le.trans sine_le) sine_pos.le patch.common_exact patch.local_exact
      patch.stable patch.gap hx
    rw [div_mul_eq_mul_div, le_div_iff₀ sine_pos]
    linarith only [lifted]
  exact word_displacement_sq_of_target_gaps start common w x _
    ((one_le_div sine_pos).mpr sine_le) hx fixed gaps

/-- A squared displacement bound with constant `c` gives the closed read bound
with the same constant, by the common-field reduction at both endpoints. -/
theorem closed_read_le_of_displacement (start registered : Projection H)
    (w : List (Projection H)) (g x : H) (c : ℝ) (c_nonneg : 0 ≤ c)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g)
    (displacement : ‖wordMap w x - x‖ ^ 2 ≤ c ^ 2 * (2 * loss w x)) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ c * ‖start g - registered g‖ * Real.sqrt (2 * loss w x) := by
  rw [Max.RemeshingClosedInstrument.closed_read_eq_sub_common
    start w g (registered g) x initial final registered_fixed]
  have energy_nonneg : 0 ≤ 2 * loss w x := mul_nonneg (by norm_num) (loss_nonnegative w x)
  have radius : ‖wordMap w x - x‖ ≤ c * Real.sqrt (2 * loss w x) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c_nonneg (Real.sqrt_nonneg _))).mp
    rwa [mul_pow, Real.sq_sqrt energy_nonneg]
  calc
    _ ≤ ‖start g - registered g‖ * ‖wordMap w x - x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖start g - registered g‖ * (c * Real.sqrt (2 * loss w x)) :=
      mul_le_mul_of_nonneg_left radius (norm_nonneg _)
    _ = _ := by ring

/-- A closed word with patch certificates of squared extension constant
`extensionSq` and local squared sine `sineSq` has read coefficient
`√α + √(α - 1)`, `α = extensionSq / sineSq`, for any projected observable and
any registered space fixed by every target. The constant does not depend on
the length of `w`. -/
theorem closed_signed_read_le_of_patches (start common registered : Projection H)
    (localStart : Projection K) (w : List (Projection H)) (g x : H) (extensionSq sineSq : ℝ)
    (sine_pos : 0 < sineSq) (sine_le : sineSq ≤ extensionSq)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (common_fixed : ∀ p ∈ w, p (common x) = common x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g)
    (patches : ∀ p ∈ w, p ≠ start →
      Nonempty (PatchGap start p common localStart extensionSq sineSq)) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      (Real.sqrt (extensionSq / sineSq) + Real.sqrt (extensionSq / sineSq - 1)) *
        ‖start g - registered g‖ * Real.sqrt (2 * loss w x) :=
  closed_read_le_of_displacement start registered w g x _ (by positivity) initial final
    registered_fixed (word_displacement_sq_of_patches start common localStart w x extensionSq
      sineSq sine_pos sine_le initial common_fixed patches)

/-- Round `√α + √(α - 1)` up to `c` when `α ≤ (c / 2)²`. -/
private theorem radius_le (extensionSq sineSq c : ℝ) (c_nonneg : 0 ≤ c)
    (rounded : extensionSq / sineSq ≤ (c / 2) ^ 2) :
    Real.sqrt (extensionSq / sineSq) + Real.sqrt (extensionSq / sineSq - 1) ≤ c := by
  have start : Real.sqrt (extensionSq / sineSq) ≤ c / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [c_nonneg], rounded⟩
  have finish : Real.sqrt (extensionSq / sineSq - 1) ≤ c / 2 :=
    (Real.sqrt_le_sqrt (by linarith only)).trans start
  linarith only [start, finish]

private theorem closed_read_rounded (extensionSq sineSq c : ℝ) (c_nonneg : 0 ≤ c)
    (rounded : extensionSq / sineSq ≤ (c / 2) ^ 2) (g x : H) (start registered : Projection H)
    (w : List (Projection H))
    (bound : |⟪g, wordMap w x - x⟫_ℝ| ≤
      (Real.sqrt (extensionSq / sineSq) + Real.sqrt (extensionSq / sineSq - 1)) *
        ‖start g - registered g‖ * Real.sqrt (2 * loss w x)) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ c * ‖start g - registered g‖ * Real.sqrt (2 * loss w x) :=
  bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (radius_le extensionSq sineSq c c_nonneg rounded) (norm_nonneg _)) (Real.sqrt_nonneg _))

/-- With local squared gap `1/16` and squared extension amplification at
most `30`, the first loss gives distance control with `α = 480`. The endpoint
estimate uses `√480 + √479 ≤ 44` in the doubled loss convention. -/
theorem word_displacement_sq_44 (start common : Projection H) (localStart : Projection K)
    (w : List (Projection H)) (x : H) (hx : start x = x)
    (fixed : ∀ p ∈ w, p (common x) = common x)
    (patches : ∀ p ∈ w, p ≠ start → Nonempty (PatchGap start p common localStart 30 (1 / 16))) :
    ‖wordMap w x - x‖ ^ 2 ≤ (44 : ℝ) ^ 2 * (2 * loss w x) := by
  apply (word_displacement_sq_of_patches start common localStart w x 30 (1 / 16)
    (by norm_num) (by norm_num) hx fixed patches).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (radius_le 30 (1 / 16) 44 (by norm_num) (by norm_num)) 2)
    (mul_nonneg (by norm_num) (loss_nonnegative w x))

/-- A closed word with the patch certificates has the registered loss-scaled
read bound for any projected observable and any common registered space. This
is `closed_signed_read_le_of_patches` at `α = 480`. -/
theorem closed_signed_read_le_44 (start common registered : Projection H)
    (localStart : Projection K) (w : List (Projection H)) (g x : H)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (common_fixed : ∀ p ∈ w, p (common x) = common x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g)
    (patches : ∀ p ∈ w, p ≠ start → Nonempty (PatchGap start p common localStart 30 (1 / 16))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ 44 * ‖start g - registered g‖ * Real.sqrt (2 * loss w x) :=
  closed_read_rounded 30 (1 / 16) 44 (by norm_num) (by norm_num) g x start registered w
    (closed_signed_read_le_of_patches start common registered localStart w g x 30 (1 / 16)
      (by norm_num) (by norm_num) initial final common_fixed registered_fixed patches)

/-- Squared extension constant `11` and local squared gap `1/16` give `α = 176`
and `√176 + √175 ≤ 27`. The report obtains `11` as `1 + σ` for shape bound
`σ ≤ 10` from the starting mass floor `I/6`; here `11` enters only through
`patches`. -/
theorem closed_signed_read_le_27 (start common registered : Projection H)
    (localStart : Projection K) (w : List (Projection H)) (g x : H)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (common_fixed : ∀ p ∈ w, p (common x) = common x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g)
    (patches : ∀ p ∈ w, p ≠ start → Nonempty (PatchGap start p common localStart 11 (1 / 16))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ 27 * ‖start g - registered g‖ * Real.sqrt (2 * loss w x) :=
  closed_read_rounded 11 (1 / 16) 27 (by norm_num) (by norm_num) g x start registered w
    (closed_signed_read_le_of_patches start common registered localStart w g x 11 (1 / 16)
      (by norm_num) (by norm_num) initial final common_fixed registered_fixed patches)

/-- Squared extension constant `3` and local squared gap `1/16` give `α = 48`
and `√48 + √47 ≤ 14`. The report computes `3` as the squared section norm on
its nine-square mesh. `WhitneyDriftTableChecks` checks that value on literal
5 × 5 tables that `proofs/whitney-drift-tables.py` rebuilds from the mesh, but
those tables are not bound to `patches`; here `3` enters only through
`patches`. -/
theorem closed_signed_read_le_14 (start common registered : Projection H)
    (localStart : Projection K) (w : List (Projection H)) (g x : H)
    (initial : start x = x) (final : start (wordMap w x) = wordMap w x)
    (common_fixed : ∀ p ∈ w, p (common x) = common x)
    (registered_fixed : ∀ p ∈ w, p (registered g) = registered g)
    (patches : ∀ p ∈ w, p ≠ start → Nonempty (PatchGap start p common localStart 3 (1 / 16))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ 14 * ‖start g - registered g‖ * Real.sqrt (2 * loss w x) :=
  closed_read_rounded 3 (1 / 16) 14 (by norm_num) (by norm_num) g x start registered w
    (closed_signed_read_le_of_patches start common registered localStart w g x 3 (1 / 16)
      (by norm_num) (by norm_num) initial final common_fixed registered_fixed patches)

end Max.RemeshingProjectionRestriction

/-- info: 'Max.RemeshingProjectionRestriction.closed_signed_read_le_of_patches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionRestriction.closed_signed_read_le_of_patches

/-- info: 'Max.RemeshingProjectionRestriction.closed_signed_read_le_27' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionRestriction.closed_signed_read_le_27

/-- info: 'Max.RemeshingProjectionRestriction.closed_signed_read_le_14' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionRestriction.closed_signed_read_le_14
