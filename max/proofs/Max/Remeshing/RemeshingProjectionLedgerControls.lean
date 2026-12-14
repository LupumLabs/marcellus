import Max.Remeshing.RemeshingProjectionLedger
import Max.Remeshing.RemeshingProjectionReversal

/-! # Rotating lines refuse every uniform step ledger

The family is the rotating-line word of `RemeshingProjectionReversal`, with
input and read both the first unit vector. The common space is zero, so the
potential is the norm of the actual state. A planar pair shows that
`ledger_of_pairs` fails without containment of the common space in the start.
-/

namespace Max.RemeshingProjectionLedgerControls

open RemeshingProjectionCycle RemeshingProjectionLedger RemeshingProjectionReversal
open scoped InnerProductSpace

set_option autoImplicit false

/-- The projector onto the zero subspace of the plane. -/
noncomputable def zeroCommon : Projection Plane := Projection.ofSubmodule ⊥

theorem zeroCommon_apply (y : Plane) : zeroCommon y = 0 := by
  change (⊥ : Submodule ℝ Plane).starProjection y = 0
  simp

/-- For `2 ≤ n`, the read by `u 0` of the change of `u 0` under the rotating word is the first
Cartesian coordinate of that change. -/
theorem read_eq_coordinate {n : ℕ} (hn : 2 ≤ n) :
    ⟪u 0, wordMap (word n) (u 0) - u 0⟫_ℝ = wordMap (word n) (u 0) 0 - u 0 0 := by
  rw [signed_change hn, rotating_endpoint (by omega), inner_sub_right, real_inner_smul_right,
    inner_neg_right, u_unit]
  ring

/-- For every coefficient `c` there is a rotating word with `2 ≤ n` on which the input `u 0`, with
read `u 0` and the zero common space, does not meet the ledger with coefficient `c` at every
incoming state. -/
theorem no_uniform_ledger (c : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ EachStep (fun _ => LedgerStep zeroCommon (u 0) c) (word n) (u 0) := by
  by_contra! all
  apply no_uniform_squared_coefficient
  refine ⟨4 * max c 0 ^ 2, fun n hn => ?_⟩
  have ledger : EachStep (fun _ => LedgerStep zeroCommon (u 0) (max c 0)) (word n) (u 0) :=
    (all n hn).mono fun _ _ _ step =>
      step.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (sq_nonneg _))
  have contained : ∀ p ∈ word n, ∀ y, p (zeroCommon y) = zeroCommon y := by
    intro p _ y
    rw [zeroCommon_apply, map_zero]
  have bound := (signed_read_le_of_ledger zeroCommon (word n) (u 0) (u 0) (max c 0)
    (le_max_right c 0) contained ledger).2.1
  rw [read_eq_coordinate hn] at bound
  have energy := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative (word n) (u 0))
  calc
    _ = |wordMap (word n) (u 0) 0 - u 0 0| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * max c 0 * Real.sqrt (2 * loss (word n) (u 0))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) bound 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt energy]; ring

section StartContainment

private noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem axis_inner (i j : Fin 2) :
    ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

private noncomputable def line (q : Plane) : Projection Plane :=
  Projection.ofSubmodule (Submodule.span ℝ {q})

private theorem line_apply (q x : Plane) : line q x = (⟪q, x⟫_ℝ / ‖q‖ ^ 2) • q :=
  Submodule.starProjection_singleton ℝ x

/-- There are a planar start projector fixing the input, a target containing the common space,
and a read `e` with the static pair certificate with coefficient zero, for which the start does not
contain the common space, the first step fails the ledger with coefficient zero, and the signed
read change is `-1`. -/
theorem start_containment_needed :
    ∃ (start common target : Projection Plane) (e x : Plane),
      start x = x ∧ (∀ y, target (common y) = common y) ∧
      PairCertificate start target common e 0 ∧ ¬ (∀ y, start (common y) = common y) ∧
      ¬ LedgerStep common e 0 target x ∧ ⟪e, wordMap [target] x - x⟫_ℝ = -1 := by
  let v := axis 0
  let g := axis 1
  have vv : ⟪v, v⟫_ℝ = 1 := (axis_inner 0 0).trans (if_pos rfl)
  have gg : ⟪g, g⟫_ℝ = 1 := (axis_inner 1 1).trans (if_pos rfl)
  have vg : ⟪v, g⟫_ℝ = 0 := by simp [v, g, axis_inner]
  have gv : ⟪g, v⟫_ℝ = 0 := (real_inner_comm v g).trans vg
  have v_sq : ‖v‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq v).symm.trans vv
  have g_norm : ‖g‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg g), ← real_inner_self_eq_norm_sq, gg, Real.sqrt_one]
  let s := v + g
  have vs : ⟪v, s⟫_ℝ = 1 := by simp only [s, inner_add_right, vv, vg, add_zero]
  have sv : ⟪s, v⟫_ℝ = 1 := (real_inner_comm v s).trans vs
  have gs : ⟪g, s⟫_ℝ = 1 := by simp only [s, inner_add_right, gv, gg, zero_add]
  have ss : ⟪s, s⟫_ℝ = 2 := by
    simp only [s, inner_add_left, inner_add_right, vv, vg, gv, gg]
    norm_num
  have s_sq : ‖s‖ ^ 2 = 2 := (real_inner_self_eq_norm_sq s).symm.trans ss
  have line_v (y : Plane) : line v y = ⟪v, y⟫_ℝ • v := by rw [line_apply, v_sq, div_one]
  have target_s : line v s = v := by rw [line_v, vs, one_smul]
  have residual : s - v = g := add_sub_cancel_left v g
  refine ⟨line s, line v, line v, g, s, ?_, fun y => (line v).idempotent y, ?_, ?_, ?_, ?_⟩
  · rw [line_apply, ss, s_sq, div_self two_ne_zero, one_smul]
  · intro y hy hc
    rw [line_v] at hc
    rw [line_apply, s_sq] at hy
    have hvy : ⟪v, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪v, z⟫_ℝ) hc
      simpa only [real_inner_smul_right, vv, mul_one, inner_zero_right] using h
    have hsy : ⟪s, y⟫_ℝ = 0 := by
      have h := congrArg (fun z => ⟪v, z⟫_ℝ) hy
      simp only [real_inner_smul_right, vs, hvy, mul_one] at h
      linarith
    have zero : y = 0 := by rw [← hy, hsy, zero_div, zero_smul]
    rw [zero, map_zero, sub_zero, norm_zero, mul_zero, zero_mul]
  · intro all
    have h := all v
    rw [line_v v, vv, one_smul, line_apply, s_sq, sv] at h
    have read := congrArg (fun z => ⟪g, z⟫_ℝ) h
    simp only [real_inner_smul_right, gs, gv] at read
    norm_num at read
  · intro ledger
    unfold LedgerStep at ledger
    rw [target_s, residual, gg, abs_one, g_norm] at ledger
    norm_num at ledger
  · rw [wordMap_single, target_s, inner_sub_right, gv, gs]
    norm_num

end StartContainment

end Max.RemeshingProjectionLedgerControls

/-- info: 'Max.RemeshingProjectionLedgerControls.no_uniform_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedgerControls.no_uniform_ledger

/-- info: 'Max.RemeshingProjectionLedgerControls.start_containment_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedgerControls.start_containment_needed
