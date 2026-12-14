import Max.Frontiers.MixedPairing
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact mixed-front replay and its interpretation on the physical constraint kernel. -/

namespace Max.PatchMixedCongruence

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

variable {K P J N M : Type*} [Field K]

section Front

variable [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]

/-- The triangular coordinate change is defined even when the proposed pivot is singular. -/
def shear (L : Matrix P J K) : Matrix (P ⊕ J) (P ⊕ J) K :=
  fromBlocks 1 L 0 1

theorem shear_inverse (L : Matrix P J K) :
    shear L * shear (-L) = 1 ∧ shear (-L) * shear L = 1 := by
  simp [shear, fromBlocks_multiply, fromBlocks_one]

/-- Replay the solve and the outgoing Schur block against the incoming front.
An exact solve suffices for the identity, even if it has several solutions. -/
theorem front_congruence (pivot : Matrix P P K) (C L : Matrix P J K)
    (Q S : Matrix J J K) (symm : pivotᵀ = pivot)
    (solve : pivot * L = C) (update : S = Q - Cᵀ * L) :
    (shear (-L))ᵀ * fromBlocks pivot C Cᵀ Q * shear (-L) =
      fromBlocks pivot 0 0 S := by
  have back : Lᵀ * pivot = Cᵀ := by
    simpa [transpose_mul, symm] using congrArg Matrix.transpose solve
  rw [Matrix.mul_assoc]
  simp [shear, fromBlocks_transpose, fromBlocks_multiply, solve, back, update, sub_eq_add_neg,
    add_comm]

end Front

theorem block_diagonal_energy {A D : Type*} [Fintype A] [Fintype D]
    (P : Matrix A A K) (S : Matrix D D K) (x : A → K) (y : D → K) :
    energy (fromBlocks P 0 0 S) (Sum.elim x y) = energy P x + energy S y := by
  simp [energy, mixed, fromBlocks_mulVec, Function.comp_def, sumElim_dotProduct_sumElim]

/-- The retained and retired energies after one checked local change of coordinates. -/
theorem front_energy [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]
    (pivot : Matrix P P K) (C L : Matrix P J K) (Q S : Matrix J J K)
    (symm : pivotᵀ = pivot) (solve : pivot * L = C) (update : S = Q - Cᵀ * L)
    (x : P → K) (y : J → K) :
    energy (fromBlocks pivot C Cᵀ Q) (shear (-L) *ᵥ Sum.elim x y) =
      energy pivot x + energy S y := by
  rw [← energy_pullback, front_congruence pivot C L Q S symm solve update,
    block_diagonal_energy]

section Saddle

variable [Fintype N] [Fintype M]

/-- The saddle includes each supplied constraint row and its transpose. -/
def saddle (H : Matrix N N K) (B : Matrix M N K) : Matrix (N ⊕ M) (N ⊕ M) K :=
  fromBlocks H Bᵀ B 0

theorem saddle_energy (H : Matrix N N K) (B : Matrix M N K) (q : N → K) (a : M → K) :
    energy (saddle H B) (Sum.elim q a) = energy H q + 2 * (a ⬝ᵥ (B *ᵥ q)) := by
  simp only [saddle, energy, mixed, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, dotProduct_add]
  rw [dotProduct_mulVec q Bᵀ, vecMul_transpose, dotProduct_comm (B *ᵥ q)]
  ring

/-- The two terms determine a linear slice of the saddle coordinates indexed by
one scalar and one coordinate for each constraint. -/
private def slice (H : Matrix N N K) (R : Matrix N M K) (q : N → K) :
    (K × (M → K)) →ₗ[K] ((N → K) × (M → K)) :=
  let scalar := LinearMap.fst K K (M → K)
  let rows := LinearMap.snd K K (M → K)
  let primal := scalar.smulRight q + R.mulVecLin.comp rows
  let dual := -(scalar.smulRight (Rᵀ *ᵥ (H *ᵥ q))) -
    (2 : K)⁻¹ • ((Rᵀ * H * R).mulVecLin.comp rows) - rows
  primal.prod dual

private theorem slice_energy [DecidableEq M] [LinearOrder K] [IsStrictOrderedRing K]
    (H : Matrix N N K) (B : Matrix M N K) (R : Matrix N M K) (q : N → K)
    (symm : Hᵀ = H) (rightInv : B * R = 1) (feasible : B *ᵥ q = 0)
    (s : K) (a : M → K) :
    let z := slice H R q (s, a)
    energy (saddle H B) (Sum.elim z.1 z.2) = s^2 * energy H q - 2 * (a ⬝ᵥ a) := by
  change energy (saddle H B) (Sum.elim (s • q + R *ᵥ a)
      (-(s • (Rᵀ *ᵥ (H *ᵥ q))) - (2 : K)⁻¹ • ((Rᵀ * H * R) *ᵥ a) - a)) = _
  have constraint : B *ᵥ (s • q + R *ᵥ a) = a := by
    rw [mulVec_add, mulVec_smul, feasible, smul_zero, zero_add, mulVec_mulVec, rightInv,
      one_mulVec]
  have cross : q ⬝ᵥ (H *ᵥ (R *ᵥ a)) = (R *ᵥ a) ⬝ᵥ (H *ᵥ q) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
  have crossDual : (Rᵀ *ᵥ (H *ᵥ q)) ⬝ᵥ a = (R *ᵥ a) ⬝ᵥ (H *ᵥ q) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  have quadDual : ((Rᵀ * H * R) *ᵥ a) ⬝ᵥ a = (R *ᵥ a) ⬝ᵥ (H *ᵥ (R *ᵥ a)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
      vecMul_transpose]
  rw [saddle_energy, constraint]
  simp only [energy, mixed, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, sub_dotProduct, neg_dotProduct]
  rw [cross, crossDual, quadDual]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq M]

/-- The rank witness forces a strictly negative family with one independent
direction per row. It does so even if the primal form has null directions. -/
theorem saddle_negative_family (H : Matrix N N K) (B : Matrix M N K) (R : Matrix N M K)
    (symm : Hᵀ = H) (rightInv : B * R = 1) :
    ∃ f : (M → K) →ₗ[K] ((N → K) × (M → K)), Function.Injective f ∧
      ∀ a ≠ 0, energy (saddle H B) (Sum.elim (f a).1 (f a).2) < 0 := by
  let f := (slice H R 0).comp (LinearMap.inr K K (M → K))
  have left (a : M → K) : B *ᵥ (f a).1 = a := by
    change B *ᵥ ((0 : K) • (0 : N → K) + R *ᵥ a) = a
    rw [zero_smul, zero_add, mulVec_mulVec, rightInv, one_mulVec]
  refine ⟨f, fun a b h => (left a).symm.trans ((congrArg (fun z => B *ᵥ z.1) h).trans (left b)),
    ?_⟩
  intro a ha
  change energy (saddle H B) (Sum.elim (slice H R 0 (0, a)).1 (slice H R 0 (0, a)).2) < 0
  rw [slice_energy H B R 0 symm rightInv (mulVec_zero _) 0 a]
  have normNonneg : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have normPos := lt_of_le_of_ne normNonneg (Ne.symm (mt dotProduct_self_eq_zero.mp ha))
  linarith

omit [DecidableEq M] [IsStrictOrderedRing K] in
/-- If the saddle is nonnegative when its designated coordinates vanish,
every strictly negative linear family has dimension at most the number of
designated coordinates. -/
theorem negative_family_finrank_le {V : Type*} [AddCommGroup V] [Module K V]
    (H : Matrix N N K) (B : Matrix M N K)
    (negative : ((N → K) × (M → K)) →ₗ[K] (M → K))
    (checked : ∀ z, negative z = 0 → 0 ≤ energy (saddle H B) (Sum.elim z.1 z.2))
    (f : V →ₗ[K] ((N → K) × (M → K)))
    (strict : ∀ x ≠ 0, energy (saddle H B) (Sum.elim (f x).1 (f x).2) < 0) :
    Module.finrank K V ≤ Fintype.card M := by
  have injective : Function.Injective (negative.comp f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    exact (strict x hn).not_ge (checked (f x) hx)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective injective

/-- A linear map into the constraint-row coordinates bounds the negative index
when the saddle is nonnegative on its kernel. Full row rank then implies
nonnegativity on the true primal kernel, including feasible equality. -/
theorem kernel_nonnegative_of_negative_coordinates
    (H : Matrix N N K) (B : Matrix M N K) (R : Matrix N M K)
    (symm : Hᵀ = H) (rightInv : B * R = 1)
    (negative : ((N → K) × (M → K)) →ₗ[K] (M → K))
    (checked : ∀ z, negative z = 0 → 0 ≤ energy (saddle H B) (Sum.elim z.1 z.2))
    (q : N → K) (feasible : B *ᵥ q = 0) : 0 ≤ energy H q := by
  by_contra! violation
  have dim := negative_family_finrank_le H B negative checked (slice H R q) (by
    rintro ⟨s, a⟩ nonzero
    rw [slice_energy H B R q symm rightInv feasible s a]
    by_contra! bound
    have normNonneg : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
    have scalarNonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) violation.le
    have aZero := dotProduct_self_eq_zero.mp (le_antisymm (by linarith) normNonneg)
    have sZero : s = 0 := by
      by_contra hn
      have := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) violation
      linarith
    exact nonzero (Prod.ext sZero aZero))
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi] at dim
  omega

/-- The designated rows of an exact signed factor give the linear map used
by the dimension bound. Exact zero weights in the remaining block are allowed. -/
theorem negative_coordinates_of_signed_factor [Fintype J] [DecidableEq J]
    (H : Matrix N N K) (B : Matrix M N K) (U : Matrix (M ⊕ J) (N ⊕ M) K) (d : M ⊕ J → K)
    (factor : saddle H B = Uᵀ * diagonal d * U) (remaining : ∀ j, 0 ≤ d (.inr j)) :
    ∃ negative : ((N → K) × (M → K)) →ₗ[K] (M → K),
      ∀ z, negative z = 0 → 0 ≤ energy (saddle H B) (Sum.elim z.1 z.2) := by
  let joined := (LinearEquiv.sumArrowLequivProdArrow N M K K).symm.toLinearMap
  let split := (LinearEquiv.sumArrowLequivProdArrow M J K K).toLinearMap
  let negative := (LinearMap.fst K (M → K) (J → K)).comp (split.comp (U.mulVecLin.comp joined))
  refine ⟨negative, ?_⟩
  intro z vanishes
  let w := U *ᵥ Sum.elim z.1 z.2
  have noNegative (a : M) : w (.inl a) = 0 := congrFun vanishes a
  rw [factor, energy_pullback]
  change 0 ≤ ∑ i, w i * (diagonal d *ᵥ w) i
  simp only [mulVec_diagonal, Fintype.sum_sum_type, noNegative, mul_zero,
    Finset.sum_const_zero, zero_add]
  exact Finset.sum_nonneg fun j _ => by
    rw [mul_left_comm]
    exact mul_nonneg (remaining j) (mul_self_nonneg _)

/-- A signed diagonal record may reserve one unrestricted entry for each constraint.
Every remaining entry must be nonnegative, so exact zero entries are admissible.
The factor identity alone suffices for this upper bound. -/
theorem kernel_nonnegative_of_signed_factor [Fintype J] [DecidableEq J]
    (H : Matrix N N K) (B : Matrix M N K) (R : Matrix N M K)
    (U : Matrix (M ⊕ J) (N ⊕ M) K) (d : M ⊕ J → K)
    (symm : Hᵀ = H) (rightInv : B * R = 1)
    (factor : saddle H B = Uᵀ * diagonal d * U)
    (remaining : ∀ j, 0 ≤ d (.inr j)) (q : N → K) (feasible : B *ᵥ q = 0) :
    0 ≤ energy H q := by
  obtain ⟨negative, checked⟩ := negative_coordinates_of_signed_factor H B U d factor remaining
  exact kernel_nonnegative_of_negative_coordinates H B R symm rightInv negative checked q feasible

/-- An exact change to signed diagonal coordinates, checked against the original
saddle matrix. A verified right inverse transports its diagonal back to that matrix. -/
theorem kernel_nonnegative_of_signed_congruence [Fintype J] [DecidableEq J] [DecidableEq N]
    (H : Matrix N N K) (B : Matrix M N K) (R : Matrix N M K)
    (T : Matrix (N ⊕ M) (M ⊕ J) K) (U : Matrix (M ⊕ J) (N ⊕ M) K) (d : M ⊕ J → K)
    (symm : Hᵀ = H) (rightInv : B * R = 1) (coordinates : T * U = 1)
    (record : Tᵀ * saddle H B * T = diagonal d) (remaining : ∀ j, 0 ≤ d (.inr j))
    (q : N → K) (feasible : B *ᵥ q = 0) : 0 ≤ energy H q := by
  apply kernel_nonnegative_of_signed_factor H B R U d symm rightInv _ remaining q feasible
  rw [← record, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, ← transpose_mul,
    coordinates, transpose_one, one_mul, Matrix.mul_assoc, coordinates, mul_one]

/-- Apply signed replay to the shifted graph energy. Over the reals this is
the `PatchComplement.KernelEnergyBound` premise of physical restriction. -/
theorem kernel_bound_of_signed_congruence [Fintype J] [DecidableEq J] [DecidableEq N]
    (graph cut : Matrix N N K) (B : Matrix M N K) (fraction : K) (R : Matrix N M K)
    (T : Matrix (N ⊕ M) (M ⊕ J) K) (U : Matrix (M ⊕ J) (N ⊕ M) K) (d : M ⊕ J → K)
    (symm : (fraction • graph - cut)ᵀ = fraction • graph - cut) (rightInv : B * R = 1)
    (coordinates : T * U = 1)
    (record : Tᵀ * saddle (fraction • graph - cut) B * T = diagonal d)
    (remaining : ∀ j, 0 ≤ d (.inr j)) :
    ∀ q, B *ᵥ q = 0 → energy cut q ≤ fraction * energy graph q := by
  intro q feasible
  have bound := kernel_nonnegative_of_signed_congruence _ B R T U d symm rightInv coordinates
    record remaining q feasible
  simpa only [energy, mixed, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using bound

end Saddle

end Max.PatchMixedCongruence

/-- info: 'Max.PatchMixedCongruence.front_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchMixedCongruence.front_energy

/-- info: 'Max.PatchMixedCongruence.kernel_nonnegative_of_signed_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchMixedCongruence.kernel_nonnegative_of_signed_congruence
