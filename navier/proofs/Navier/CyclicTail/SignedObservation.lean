import Navier.CyclicTail.DirectGram

/-!
# Signed quadrature stacks for transient growth

The positive and negative synthesis maps have a common real Hilbert target.
Completing two squares transfers a variational test on the positive coefficient
space to an inequality on every ambient input. The trial map is arbitrary.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {H P N : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- The bilinear form of (VT). Grouping the two synthesis maps in one
difference retains both cross terms and the full trial penalty. -/
def signedTrial (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H) (X : P →L[ℝ] N)
    (u v : P) : ℝ :=
  a * ⟪u, v⟫_ℝ - ⟪(Zp - Zm.comp X) u, (Zp - Zm.comp X) v⟫_ℝ -
    a * ⟪X u, X v⟫_ℝ

/-- Supplies the symmetry obligation of the direct Gram checker. -/
theorem signedTrial_symm (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (X : P →L[ℝ] N) (u v : P) :
    signedTrial a Zp Zm X u v = signedTrial a Zp Zm X v u := by
  unfold signedTrial
  rw [real_inner_comm u v, real_inner_comm (X u), real_inner_comm ((Zp - Zm.comp X) u)]

theorem signedTrial_diag (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (X : P →L[ℝ] N) (u : P) :
    signedTrial a Zp Zm X u u =
      a * ‖u‖ ^ 2 - ‖Zp u‖ ^ 2 + 2 * ⟪Zp u, Zm (X u)⟫_ℝ -
        (a * ‖X u‖ ^ 2 + ‖Zm (X u)‖ ^ 2) := by
  simp only [signedTrial, real_inner_self_eq_norm_sq, sub_apply, comp_apply,
    norm_sub_sq_real]
  ring

variable [CompleteSpace H] [CompleteSpace P] [CompleteSpace N]

/-- Exact slack decomposition. The first square lives in the ambient space,
the second in the negative coefficient space. -/
theorem signed_observation_identity (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (X : P →L[ℝ] N) (x : H) :
    let u := adjoint Zp x
    a * (a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 - ‖u‖ ^ 2) =
      signedTrial a Zp Zm X u u + ‖a • x - (Zp u - Zm (X u))‖ ^ 2 +
        a * ‖adjoint Zm x - X u‖ ^ 2 := by
  dsimp only
  have hp : ⟪x, Zp (adjoint Zp x)⟫_ℝ = ‖adjoint Zp x‖ ^ 2 := by
    rw [← adjoint_inner_left, real_inner_self_eq_norm_sq]
  simp only [signedTrial, real_inner_self_eq_norm_sq, sub_apply, comp_apply]
  rw [norm_sub_sq_real (a • x), norm_sub_sq_real (adjoint Zm x),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    inner_sub_right, hp, adjoint_inner_left]
  ring

variable {a : ℝ} {Zp : P →L[ℝ] H} {Zm : N →L[ℝ] H} {X : P →L[ℝ] N}

/-- The variational test (VT) implies the ambient signed inequality (SG).
No rank, gap, or optimality condition is needed for either stack or the trial. -/
theorem signed_observation (ha : 0 < a)
    (test : ∀ u, 0 ≤ signedTrial a Zp Zm X u u) (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ ha
  rw [signed_observation_identity a Zp Zm X x]
  exact add_nonneg (add_nonneg (test _) (sq_nonneg _)) (mul_nonneg ha.le (sq_nonneg _))

/-- A finite matrix test can use any spanning family of positive coefficients.
The family need not be orthogonal or independent. -/
theorem signed_observation_of_matrix {ι : Type*} [Fintype ι]
    (ha : 0 < a) (b : ι → P) (span : ∀ u, ∃ c : ι → ℝ, u = ∑ i, c i • b i)
    (positive : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, signedTrial a Zp Zm X (b i) (b j) * c i * c j)
    (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 := by
  refine signed_observation (X := X) ha ?_ x
  intro u
  obtain ⟨c, rfl⟩ := span u
  refine (positive c).trans_eq ?_
  simp only [signedTrial, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A finite Gram check can use any spanning family of positive coefficients.
The family need not be orthogonal or independent. -/
theorem signed_observation_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ha : 0 < a) (b : ι → P) (span : ∀ u, ∃ c : ι → ℝ, u = ∑ i, c i • b i)
    {M Z : ι → ι → ℤ}
    (gram : DirectGram (fun i j => signedTrial a Zp Zm X (b i) (b j)) M Z) (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 :=
  signed_observation_of_matrix (X := X) ha b span gram.nonneg x

/-- A factor of the shifted trial matrix can be certified by bounding the
operator norm of the full residual by the reserved shift. -/
theorem signed_observation_of_residual {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (ha : 0 < a) (R : P →L[ℝ] F) (δ : ℝ)
    (residual :
      let W := Zp - Zm.comp X
      ‖a • ContinuousLinearMap.id ℝ P - (adjoint W).comp W -
        a • (adjoint X).comp X - (adjoint R).comp R -
        δ • ContinuousLinearMap.id ℝ P‖ ≤ δ) (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 := by
  refine signed_observation (X := X) ha ?_ x
  intro u
  let W := Zp - Zm.comp X
  let E := a • ContinuousLinearMap.id ℝ P - (adjoint W).comp W -
    a • (adjoint X).comp X - (adjoint R).comp R - δ • ContinuousLinearMap.id ℝ P
  have bound : |⟪E u, u⟫_ℝ| ≤ δ * ‖u‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((E.le_opNorm u).trans (mul_le_mul_of_nonneg_right residual (norm_nonneg _)))
      (norm_nonneg _))
  have form : ⟪E u, u⟫_ℝ = signedTrial a Zp Zm X u u - ‖R u‖ ^ 2 - δ * ‖u‖ ^ 2 := by
    simp only [E, sub_apply, comp_apply, smul_apply, id_apply, inner_sub_left,
      real_inner_smul_left, adjoint_inner_left, real_inner_self_eq_norm_sq]
    simp only [signedTrial, W, real_inner_self_eq_norm_sq]
  rw [form] at bound
  linarith only [(abs_le.mp bound).1, sq_nonneg ‖R u‖]

/-- Spend the scalar baseline and all observation errors exactly once at a
time node. Each of the three signed observation lemmas supplies `signed`. -/
theorem signed_node_bound {base loss cap : ℝ} (G : H →L[ℝ] H) (hc : 0 ≤ cap)
    (energy : ∀ x, ‖G x‖ ^ 2 ≤ (base + loss) * ‖x‖ ^ 2 +
      ‖adjoint Zp x‖ ^ 2 - ‖adjoint Zm x‖ ^ 2)
    (budget : base + loss + a ≤ cap ^ 2)
    (signed : ∀ x, ‖adjoint Zp x‖ ^ 2 ≤ a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2) :
    ‖G‖ ≤ cap := by
  refine opNorm_le_of_unit_norm hc fun x hx => le_of_sq_le_sq ?_ hc
  have h := energy x
  have b := signed x
  rw [hx] at h b
  linarith only [h, b, budget]

/-- Removing the trial penalty admits a false certificate even in dimension
one. Take positive stack 2, negative stack 1, trial 1 and reserve 1. -/
theorem signed_trial_penalty_necessary :
    let I := ContinuousLinearMap.id ℝ ℝ
    let Zp := I + I
    (∀ u : ℝ, ‖Zp u - I (I u)‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
      signedTrial 1 Zp I I 1 1 < 0 ∧
      ¬ (∀ x : ℝ, ‖adjoint Zp x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖adjoint I x‖ ^ 2) := by
  dsimp only
  refine ⟨fun u => ?_, ?_, fun h => ?_⟩
  · simp only [add_apply, id_apply, add_sub_cancel_right, le_refl]
  · norm_num [signedTrial_diag, Real.norm_eq_abs, Real.inner_apply]
  · have bad := h 1
    norm_num [adjoint_id, Real.norm_eq_abs] at bad

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signedTrial_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signedTrial_symm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signedTrial_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signedTrial_diag

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_identity

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_gram

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_residual

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_node_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_node_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_trial_penalty_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_trial_penalty_necessary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_matrix
