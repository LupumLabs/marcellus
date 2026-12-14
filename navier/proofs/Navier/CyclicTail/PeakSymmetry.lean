import Navier.CyclicTail.FiveInvariant
import Navier.CyclicTail.PeakCurvature

/-!
# The fixed sector of the transient flow

Average all compensated signed rotations. The complementary projection
tests every competitor at once, including mixtures of tied sectors.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap Five SquareSymmetry

set_option autoImplicit false
noncomputable section

namespace Symmetry

variable (r : Fin 3) (e : Sector)

private def permutation : Equiv.Perm Wave :=
  Equiv.ofBijective (mode r e) ⟨mode_injective r e, fun k =>
    ⟨fun i => sign (e i) * k (i + r), by
      funext i
      simp only [mode, sub_add_cancel]
      cases e (i - r) <;> simp [sign]⟩⟩

private def transport (x : Lattice) : Lattice :=
  ⟨fun l => let k := (permutation r e).symm l
            phase e k • basis r e (x k), memℓp_gen (by
    apply (permutation r e).summable_iff.mp
    have hp (k : Wave) : |phase e k| = 1 := by unfold phase; split <;> simp
    simp only [Function.comp_def, Equiv.symm_apply_apply, norm_smul, Real.norm_eq_abs, hp,
      one_mul, LinearIsometryEquiv.norm_map]
    exact (lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x).summable)⟩

private theorem transported (x : Lattice) : carried r e x (transport r e x) := by
  intro k
  change phase e ((permutation r e).symm (permutation r e k)) •
    basis r e (x ((permutation r e).symm (permutation r e k))) = _
  rw [Equiv.symm_apply_apply]

private theorem unique {x y : Lattice} (h : carried r e x y) : transport r e x = y := by
  apply lp.ext
  funext l
  obtain ⟨k, rfl⟩ := (permutation r e).surjective l
  exact (transported r e x k).trans (h k).symm

/-- Move both the wave and the vector component, including the phase on the wave. -/
def action : Lattice →ₗᵢ[ℝ] Lattice where
  toFun := transport r e
  map_add' x y := unique r e (carried_add r e (transported r e x) (transported r e y))
  map_smul' c x := unique r e (carried_smul r e c (transported r e x))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact carried_inner r e (transported r e x) (transported r e x)

theorem action_mode (x : Lattice) : carried r e x (action r e x) := transported r e x

theorem action_inside (R : ℕ) (x : Lattice) :
    action r e (inside R x) = inside R (action r e x) :=
  unique r e (carried_inside r e R (action_mode r e x))

theorem action_flow (t : ℝ) (x : Lattice) :
    action r e (weightedFlow t x) = weightedFlow t (action r e x) := by
  have ha (y : Lattice) : action r e (atAmplitude 20 y) = atAmplitude 20 (action r e y) :=
    unique r e (carried_amp r e (action_mode r e y))
  have hc : Commute (action r e).toContinuousLinearMap (t • (-atAmplitude 20)) := by
    apply ContinuousLinearMap.ext
    intro y
    simp [ha]
  have he := DFunLike.congr_fun hc.exp_right.eq x
  simpa [weightedFlow] using congrArg (fun v : Lattice => Real.exp (t / 20) • v) he

private theorem on_columns {A B : Lattice →L[ℝ] Lattice}
    (h : ∀ σ u, A (column σ u) = B (column σ u)) : A = B := by
  have impulses (u : Key) : A (impulse u) = B (impulse u) := by
    let d : Sector := fun _ => true
    have hd : reflect d u = u := by
      apply Prod.ext
      · funext i
        rw [reflect_coord]
        simp [d, sign]
      · simp [reflect, moved]
    have hn : (mult u.1 : ℝ) * twist d u ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast (mult_pos u.1).ne') ?_
      exact left_ne_zero_of_mul_eq_one (twist_sq d u)
    apply smul_right_injective _ hn
    dsimp only
    rw [← map_smul, ← map_smul]
    have hi := column_inversion d u
    rw [hd] at hi
    rw [← hi]
    simp only [map_sum, map_smul, h]
  apply lp.ext_continuousLinearMap (by norm_num)
  intro k
  apply ContinuousLinearMap.ext
  intro v
  have hv : (∑ a, v a • EuclideanSpace.single a (1 : ℝ)) = v := by
    apply ext_inner_right ℝ
    intro y
    rw [sum_inner, PiLp.inner_apply v y]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  rw [← hv]
  simp only [map_sum, map_smul, comp_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun z : Lattice => v a • z) (impulses (k, a))

theorem action_column (σ : Sector) (u : Key) :
    action r e (column σ u) = char σ e • column (turn r σ) (rotate r u) :=
  unique r e (carried_column r e σ u)

/-- The reflection character 000, restricted to the cyclic fixed space. -/
def candidate : Lattice →L[ℝ] Lattice :=
  (1 / 24 : ℝ) • ∑ s : Fin 3, ∑ d : Sector, (action s d).toContinuousLinearMap

private theorem trivial_char : char (fun _ => false) e = 1 := by
  unfold char
  apply Finset.prod_eq_one
  intro i _
  cases e i <;> rfl

theorem candidate_column (σ : Sector) (u : Key) :
    candidate (column σ u) = if σ = (fun _ => false) then
      (1 / 3 : ℝ) • ∑ s : Fin 3, column σ (rotate s u) else 0 := by
  have ho := char_orth σ (fun _ => false)
  simp only [trivial_char, mul_one] at ho
  simp only [candidate, smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    action_column, ← Finset.sum_smul, ho]
  split
  · subst σ
    simp only [show ∀ s, turn s (fun _ => false) = (fun _ => false) from fun _ => rfl,
      ← Finset.smul_sum, smul_smul]
    norm_num
  · simp

theorem action_candidate (x : Lattice) : action r e (candidate x) = candidate x := by
  suffices (action r e).toContinuousLinearMap.comp candidate = candidate from
    DFunLike.congr_fun this x
  apply on_columns
  intro σ u
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, candidate_column]
  split
  · subst σ
    simp only [map_smul, map_sum, action_column, trivial_char, one_smul, rotate_add]
    exact congrArg (fun z : Lattice => (1 / 3 : ℝ) • z)
      (Equiv.sum_comp (Equiv.addRight r) (fun s => column (fun _ => false) (rotate s u)))
  · exact map_zero _

theorem candidate_eq_iff (x : Lattice) :
    candidate x = x ↔ ∀ s d, action s d x = x := by
  constructor
  · intro h s d
    exact h ▸ action_candidate s d x
  · intro h
    simp [candidate, h, Sector, smul_smul]
    module

theorem candidate_idem (x : Lattice) : candidate (candidate x) = candidate x :=
  (candidate_eq_iff _).mpr fun s d => action_candidate s d x

theorem candidate_inner (x y : Lattice) : ⟪candidate x, y⟫_ℝ = ⟪x, candidate y⟫_ℝ := by
  have fix (u v : Lattice) : ⟪candidate u, candidate v⟫_ℝ = ⟪u, candidate v⟫_ℝ := by
    have h (s : Fin 3) (d : Sector) : ⟪action s d u, candidate v⟫_ℝ = ⟪u, candidate v⟫_ℝ := by
      simpa only [action_candidate] using (action s d).inner_map_map u (candidate v)
    conv_lhs => lhs; unfold candidate
    simp only [smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap,
      real_inner_smul_left, sum_inner, h, Finset.sum_const, Finset.card_univ, Sector,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [real_inner_comm, ← fix y x, real_inner_comm, fix x y]

/-- All nontrivial sectors, without selecting any particular basis in them. -/
def rivals : Lattice →L[ℝ] Lattice := 1 - candidate

theorem rivals_apply (x : Lattice) : rivals x = x - candidate x := rfl

theorem decompose (x : Lattice) : candidate x + rivals x = x := by
  rw [rivals_apply, add_sub_cancel]

theorem pythagoras (x : Lattice) : ‖candidate x‖ ^ 2 + ‖rivals x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h : ⟪candidate x, rivals x⟫_ℝ = 0 := by
    rw [candidate_inner, rivals_apply, map_sub, candidate_idem, sub_self, inner_zero_right]
  simpa only [decompose, h, mul_zero, add_zero] using
    (norm_add_sq_real (candidate x) (rivals x)).symm

theorem rivals_inside (R : ℕ) (x : Lattice) :
    rivals (inside R x) = inside R (rivals x) := by
  simp only [rivals_apply, candidate, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, action_inside, map_sub, map_smul, map_sum]

theorem candidate_flow (t : ℝ) (x : Lattice) :
    candidate (weightedFlow t x) = weightedFlow t (candidate x) := by
  simp only [candidate, smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    action_flow, map_smul, map_sum]

theorem rivals_flow (t : ℝ) (x : Lattice) :
    rivals (weightedFlow t x) = weightedFlow t (rivals x) := by
  rw [rivals_apply, rivals_apply, candidate_flow, map_sub]

theorem rivals_idem (x : Lattice) : rivals (rivals x) = rivals x := by
  simp only [rivals_apply, map_sub, candidate_idem, sub_self, sub_zero]

theorem rivals_adjoint : adjoint rivals = rivals := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, rivals_apply, rivals_apply, inner_sub_left, inner_sub_right,
    candidate_inner]

theorem candidate_le (x : Lattice) : ‖candidate x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (pythagoras x))

theorem rivals_le (x : Lattice) : ‖rivals x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (pythagoras x))

theorem restricted_le (G P : Lattice →L[ℝ] Lattice) (h : ∀ x, ‖P x‖ ≤ ‖x‖) :
    ‖G.comp P‖ ≤ ‖G‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x =>
    (G.le_opNorm (P x)).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))

/-- Exact even when neither restricted norm has a maximizing vector. -/
theorem norm_flow (t : ℝ) :
    ‖weightedFlow t‖ = max ‖(weightedFlow t).comp candidate‖ ‖(weightedFlow t).comp rivals‖ := by
  refine le_antisymm ?_ (max_le (restricted_le _ _ candidate_le) (restricted_le _ _ rivals_le))
  let G := weightedFlow t
  let m := max ‖G.comp candidate‖ ‖G.comp rivals‖
  have hm : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  apply opNorm_le_bound _ hm
  intro x
  have bound (P : Lattice →L[ℝ] Lattice) (idem : P (P x) = P x)
      (cap : ‖G.comp P‖ ≤ m) : ‖G (P x)‖ ^ 2 ≤ (m * ‖P x‖) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [comp_apply, idem] using (G.comp P).le_of_opNorm_le cap (P x)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [← pythagoras (weightedFlow t x), candidate_flow, rivals_flow,
    mul_pow, ← pythagoras x, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (bound _ (candidate_idem x) (le_max_left _ _))
    (bound _ (rivals_idem x) (le_max_right _ _))

end Symmetry
end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_mode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_mode

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_inside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_inside

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.action_flow

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.candidate_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.candidate_column

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.candidate_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.candidate_eq_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.rivals_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.rivals_adjoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.norm_flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.norm_flow
