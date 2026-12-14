import Navier.CyclicTail.ObservationCompression

/-!
# Stopping a compressed trial solve

Fix the reserve and both synthesis maps. A directional upper bound on
all competing trials can rule out this comparison without a solve.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {H P N U V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Symmetrize the single mixed block used by a scout solve. -/
def trialScout (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (W : V →L[ℝ] N) (D : U →L[ℝ] V) (u v : U) : ℝ :=
  a * ⟪B u, B v⟫_ℝ - ⟪Zp (B u), Zp (B v)⟫_ℝ +
    (⟪Zp (B u), Zm (W (D v))⟫_ℝ + ⟪Zm (W (D u)), Zp (B v)⟫_ℝ) / 2

variable [CompleteSpace H] [CompleteSpace N] [CompleteSpace V]

/-- Normal residual C - H D in the retained negative coordinates. -/
def trialResidual (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (W : V →L[ℝ] N) (D : U →L[ℝ] V) : U →L[ℝ] V :=
  (adjoint W).comp ((adjoint Zm).comp (Zp.comp B - Zm.comp (W.comp D)) - a • W.comp D)

variable (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (W : V →L[ℝ] N) (D : U →L[ℝ] V)

/-- The correction to the scout is linear in the residual. -/
theorem compressedTrial_eq_scout_add (u v : U) :
    compressedTrial a Zp Zm B (W.comp D) u v = trialScout a Zp Zm B W D u v +
      (⟪trialResidual a Zp Zm B W D u, D v⟫_ℝ +
        ⟪D u, trialResidual a Zp Zm B W D v⟫_ℝ) / 2 := by
  simp only [compressedTrial, trialScout, trialResidual, comp_apply, sub_apply, smul_apply,
    inner_sub_left, inner_sub_right, adjoint_inner_left, adjoint_inner_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Exact directional change, including the full negative metric. -/
theorem compressedTrial_change (u : U) (D' : U →L[ℝ] V) :
    compressedTrial a Zp Zm B (W.comp D') u u =
      compressedTrial a Zp Zm B (W.comp D) u u +
        2 * ⟪trialResidual a Zp Zm B W D u, D' u - D u⟫_ℝ -
        (‖Zm (W (D' u - D u))‖ ^ 2 + a * ‖W (D' u - D u)‖ ^ 2) := by
  simp only [compressedTrial, trialResidual, comp_apply, sub_apply, smul_apply,
    map_sub, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    adjoint_inner_left, real_inner_smul_left]
  rw [real_inner_comm (Zm (W (D' u))) (Zm (W (D u))), real_inner_comm (W (D' u)) (W (D u)),
    real_inner_comm (Zm (W (D' u))) (Zp (B u)), real_inner_comm (Zm (W (D u))) (Zp (B u))]
  ring

private theorem gain_le {c r q s t : ℝ} (hc : 0 < c)
    (cross : s ≤ r * t) (penalty : c * t ^ 2 ≤ q) :
    2 * s - q ≤ r ^ 2 / c := by
  apply (le_div_iff₀ hc).mpr
  linarith only [mul_le_mul_of_nonneg_right cross hc.le,
    mul_le_mul_of_nonneg_right penalty hc.le, sq_nonneg (r - c * t)]

variable {a Zp Zm B W D} {c : ℝ}

/-- For a verified stationary trial E, the loss pairs the normal
residual with the exact correction. No inverse is required. -/
theorem compressedTrial_of_stationary {E : U →L[ℝ] V} (u : U)
    (stationary : trialResidual a Zp Zm B W E u = 0) (D : U →L[ℝ] V) :
    compressedTrial a Zp Zm B (W.comp D) u u =
      compressedTrial a Zp Zm B (W.comp E) u u -
        ⟪trialResidual a Zp Zm B W D u, E u - D u⟫_ℝ := by
  have h := compressedTrial_change a Zp Zm B W E u D
  rw [stationary, inner_zero_left, ← neg_sub (E u) (D u), map_neg, map_neg,
    norm_neg, norm_neg] at h
  linarith only [h, compressedTrial_change a Zp Zm B W D u E]

/-- Only the residual along the failing direction is needed. -/
theorem compressedTrial_upper (hc : 0 < c)
    (coercive : ∀ d, c * ‖d‖ ^ 2 ≤ ‖Zm (W d)‖ ^ 2 + a * ‖W d‖ ^ 2)
    (D : U →L[ℝ] V) (u : U) (D' : U →L[ℝ] V) :
    compressedTrial a Zp Zm B (W.comp D') u u ≤
      compressedTrial a Zp Zm B (W.comp D) u u + ‖trialResidual a Zp Zm B W D u‖ ^ 2 / c := by
  rw [compressedTrial_change a Zp Zm B W D u D', add_sub_assoc]
  exact add_le_add_right (gain_le hc (real_inner_le_norm _ _) (coercive _)) _

/-- The operator norm test excludes every trial on these fixed ranges. -/
theorem compressedTrial_stop (hc : 0 < c)
    (coercive : ∀ d, c * ‖d‖ ^ 2 ≤ ‖Zm (W d)‖ ^ 2 + a * ‖W d‖ ^ 2) (u : U)
    (fail : compressedTrial a Zp Zm B (W.comp D) u u +
      ‖trialResidual a Zp Zm B W D‖ ^ 2 / c * ‖u‖ ^ 2 < 0) (D' : U →L[ℝ] V) :
    compressedTrial a Zp Zm B (W.comp D') u u < 0 := by
  refine lt_of_le_of_lt ((compressedTrial_upper hc coercive D u D').trans ?_) fail
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2) hc.le) _

/-- Any lift of the residual through W* works, even for dependent columns.
One choice is Zm* (Zp B u - Zm W D u) - a W D u. -/
theorem compressedTrial_upper_of_lift (ha : 0 < a) (u : U) (r : N)
    (lift : adjoint W r = trialResidual a Zp Zm B W D u) (D' : U →L[ℝ] V) :
    compressedTrial a Zp Zm B (W.comp D') u u ≤
      compressedTrial a Zp Zm B (W.comp D) u u + ‖r‖ ^ 2 / a := by
  rw [compressedTrial_change a Zp Zm B W D u D', ← lift, adjoint_inner_left, add_sub_assoc]
  exact add_le_add_right (gain_le ha (real_inner_le_norm _ _)
    (le_add_of_nonneg_left (sq_nonneg _))) _

/-- Even deducting the quadratic loss from the scout gives a false
positive. The stopping bound is attained by the exact solve. -/
theorem trialScout_false_positive {t : ℝ} (ht : 0 < t) (small : 45 * t < 2) :
    let I := ContinuousLinearMap.id ℝ ℝ
    let Z := (2 + t) • I
    let T := (1 / 2 + 2 * t) • I
    let R := trialResidual 3 Z I I I T
    let upper := compressedTrial 3 Z I I (I.comp T) 1 1 + ‖R‖ ^ 2 / 4
    ‖R‖ = 7 * t ∧
      (∀ u : ℝ, u ≠ 0 → ‖R‖ ^ 2 / 4 * ‖u‖ ^ 2 < trialScout 3 Z I I I T u u) ∧
      (∀ D' : ℝ →L[ℝ] ℝ, compressedTrial 3 Z I I (I.comp D') 1 1 < 0) ∧
      compressedTrial 3 Z I I (I.comp (((2 + t) / 4) • I)) 1 1 = upper ∧
      ¬ (∀ x : ℝ, ‖adjoint Z x‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + ‖adjoint I x‖ ^ 2) := by
  intro I Z T R upper
  have hR : R = (-7 * t) • I := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [R, trialResidual, Z, T, I, adjoint_id, comp_apply, sub_apply, smul_apply,
      id_apply, smul_eq_mul]
    ring
  have hnorm : ‖R‖ = 7 * t := by
    rw [hR, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  refine ⟨hnorm, fun u hu => ?_, fun D' => ?_, ?_, fun h => ?_⟩
  · rw [hnorm, Real.norm_eq_abs, sq_abs]
    simp only [trialScout, Z, T, I, smul_apply, smul_eq_mul, id_apply, Real.inner_apply]
    have gap : (7 * t) ^ 2 / 4 < t / 2 + t ^ 2 := by
      linarith only [mul_lt_mul_of_pos_right small ht]
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right gap (sq_pos_of_ne_zero hu)) ?_
    ring
  · refine compressedTrial_stop (D := T) (c := 4) (by norm_num) (fun d => ?_) 1 ?_ D'
    · simp only [I, id_apply]
      exact le_of_eq (by ring)
    · change compressedTrial 3 Z I I (I.comp T) 1 1 + ‖R‖ ^ 2 / 4 * ‖(1 : ℝ)‖ ^ 2 < 0
      rw [hnorm, norm_one]
      simp only [compressedTrial, Z, T, I, comp_apply, smul_apply, smul_eq_mul, id_apply,
        Real.inner_apply]
      nlinarith only [ht, sq_nonneg t]
  · unfold upper
    rw [hnorm]
    simp only [compressedTrial, Z, T, I, comp_apply, smul_apply, smul_eq_mul, id_apply,
      Real.inner_apply]
    ring
  · have bad := h 1
    simp only [Z, I, map_smul, adjoint_id, smul_apply, id_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs, sq_abs] at bad
    nlinarith only [bad, ht, sq_nonneg t]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_eq_scout_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_eq_scout_add

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_change' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_change

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_of_stationary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_stop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_stop

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper_of_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper_of_lift

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.trialScout_false_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.trialScout_false_positive
