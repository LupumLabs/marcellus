import Max.BackwardEuler.BathCovarianceComposition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Covariance recovery from differences to a common anchor

The `none` mode is the anchor. Reading each other mode relative to the anchor
annihilates every constant mode vector. The joint covariance of these readings,
together with the registered input variances, determines the symmetric input
covariance.
-/

namespace Max.BathCovarianceDifferenceReadout

open Matrix BathCovarianceComposition
open BathReturnCalibration (polarity)
open scoped BigOperators

set_option autoImplicit false

variable {ι : Type*}

/-- Each output reads one named mode minus the shared anchor. -/
def readout (ι : Type*) [DecidableEq ι] : Matrix ι (Option ι) ℚ := fun i b =>
  match b with
  | none => -1
  | some j => if j = i then 1 else 0

private theorem signed_symmetric {B : Type*} {C : Matrix B B ℚ}
    (symmetric : C.IsSymm) (s : B → Bool) : (signedCov s C).IsSymm := by
  ext i j
  simp only [transpose_apply, signedCov, symmetric.apply i j]
  ring

private theorem signed_diag {B : Type*} (C : Matrix B B ℚ) (s : B → Bool) :
    (signedCov s C).diag = C.diag := by
  funext i
  cases h : s i <;> simp [Matrix.diag_apply, signedCov, polarity, h]

section

variable [Fintype ι] [DecidableEq ι]

private theorem readout_sum (v : Option ι → ℚ) (i : ι) :
    (∑ b, readout ι i b * v b) = v (some i) - v none := by
  simp [Fintype.sum_option, readout, ite_mul, sub_eq_add_neg, add_comm]

@[simp] theorem readout_mulVec (v : Option ι → ℚ) (i : ι) :
    (readout ι *ᵥ v) i = v (some i) - v none := readout_sum v i

theorem transportCov_apply (C : Matrix (Option ι) (Option ι) ℚ) (i j : ι) :
    transportCov (readout ι) C i j =
      C (some i) (some j) - C (some i) none - C none (some j) + C none none := by
  have left (b : Option ι) : (readout ι * C) i b = C (some i) b - C none b :=
    readout_sum (fun a => C a b) i
  calc
    _ = ∑ b, readout ι j b * (readout ι * C) i b := by
      rw [transportCov, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    _ = _ := by rw [readout_sum, left, left]; ring

/-- The projected variance and the two registered variances determine the
covariance of a mode with the anchor. -/
theorem recover_anchor (C : Matrix (Option ι) (Option ι) ℚ) (symmetric : C.IsSymm) (i : ι) :
    (C (some i) (some i) + C none none - transportCov (readout ι) C i i) / 2 =
      C (some i) none := by
  rw [transportCov_apply, symmetric.apply (some i) none]
  ring

/-- Reconstruct all input entries from registered variances and the joint
covariance of the differences. -/
def reconstruct (variances : Option ι → ℚ) (projected : Matrix ι ι ℚ) :
    Matrix (Option ι) (Option ι) ℚ :=
  let atAnchor (i : ι) := (variances (some i) + variances none - projected i i) / 2
  fun i j =>
    match i, j with
    | none, none => variances none
    | some i, none | none, some i => atAnchor i
    | some i, some j => projected i j + atAnchor i + atAnchor j - variances none

theorem reconstruct_transportCov (C : Matrix (Option ι) (Option ι) ℚ) (symmetric : C.IsSymm) :
    reconstruct C.diag (transportCov (readout ι) C) = C := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (recover_anchor C symmetric j).trans (symmetric.apply none (some j))
  | some i =>
    cases j with
    | none => exact recover_anchor C symmetric i
    | some j =>
      simp only [reconstruct, Matrix.diag_apply, recover_anchor C symmetric]
      rw [transportCov_apply, symmetric.apply (some j) none]
      ring

theorem transportCov_eq_iff {C D : Matrix (Option ι) (Option ι) ℚ}
    (symmetricC : C.IsSymm) (symmetricD : D.IsSymm) (same_diagonal : C.diag = D.diag) :
    transportCov (readout ι) C = transportCov (readout ι) D ↔ C = D := by
  constructor
  · intro projected
    calc
      C = reconstruct C.diag (transportCov (readout ι) C) :=
        (reconstruct_transportCov C symmetricC).symm
      _ = reconstruct D.diag (transportCov (readout ι) D) := by rw [same_diagonal, projected]
      _ = D := reconstruct_transportCov D symmetricD
  · exact congrArg (transportCov (readout ι))

/-- The same readout is injective on every symmetric class with a fixed diagonal. -/
theorem transportCov_injOn (variances : Option ι → ℚ) :
    Set.InjOn (transportCov (readout ι))
      {C : Matrix (Option ι) (Option ι) ℚ | C.IsSymm ∧ C.diag = variances} := by
  intro C hC D hD h
  exact (transportCov_eq_iff hC.1 hD.1 (hC.2.trans hD.2.symm)).mp h

theorem signed_transportCov_eq_iff (C : Matrix (Option ι) (Option ι) ℚ)
    (symmetric : C.IsSymm) (s t : Option ι → Bool) :
    transportCov (readout ι) (signedCov s C) = transportCov (readout ι) (signedCov t C) ↔
      signedCov s C = signedCov t C :=
  transportCov_eq_iff (signed_symmetric symmetric s) (signed_symmetric symmetric t)
    ((signed_diag C s).trans (signed_diag C t).symm)

theorem readout_mulVec_eq_zero_iff (v : Option ι → ℚ) :
    readout ι *ᵥ v = 0 ↔ ∀ i, v (some i) = v none := by
  constructor
  · intro h i
    exact sub_eq_zero.mp ((readout_mulVec v i).symm.trans (congrFun h i))
  · intro h
    funext i
    rw [readout_mulVec, h i, sub_self]
    rfl

/-- The nonzero constant vector precludes a left inverse, even with no
non-anchor modes. -/
theorem no_left_inverse : ¬ ∃ L : Matrix (Option ι) ι ℚ, L * readout ι = 1 := by
  rintro ⟨L, inverse⟩
  let v : Option ι → ℚ := fun _ => 1
  have zero : readout ι *ᵥ v = 0 := (readout_mulVec_eq_zero_iff v).mpr (fun _ => rfl)
  have lost : v = 0 := calc
    v = (1 : Matrix (Option ι) (Option ι) ℚ) *ᵥ v := (one_mulVec v).symm
    _ = L *ᵥ (readout ι *ᵥ v) := by rw [mulVec_mulVec, inverse]
    _ = 0 := by rw [zero, mulVec_zero]
  exact one_ne_zero (congrFun lost none)

end

/-- Recovery on a whole fixed-diagonal symmetric class requires at least as
many projected coordinates as non-anchor modes. Varying only the covariances
with the anchor tests injectivity of the non-anchor columns. -/
theorem card_le_of_uniform_recovery {O : Type*} [Fintype ι] [Fintype O]
    (T : Matrix O (Option ι) ℚ) (variances : Option ι → ℚ)
    (recovers : Set.InjOn (transportCov T)
      {C : Matrix (Option ι) (Option ι) ℚ | C.IsSymm ∧ C.diag = variances}) :
    Fintype.card ι ≤ Fintype.card O := by
  classical
  let named : Matrix O ι ℚ := fun o i => T o (some i)
  let lifted (v : ι → ℚ) : Option ι → ℚ := fun
    | none => 0
    | some i => v i
  let anchor : Option ι → ℚ := fun
    | none => 1
    | some _ => 0
  let covariance (v : ι → ℚ) : Matrix (Option ι) (Option ι) ℚ :=
    Matrix.diagonal variances + vecMulVec (lifted v) anchor + vecMulVec anchor (lifted v)
  have symmetric (v : ι → ℚ) : (covariance v).IsSymm := by
    ext i j
    simp only [covariance, transpose_apply, add_apply, vecMulVec_apply]
    rw [(isSymm_diagonal variances).apply i j]
    ring
  have same_diagonal (v : ι → ℚ) : (covariance v).diag = variances := by
    funext i
    cases i <;> simp [covariance, lifted, anchor, Matrix.diag_apply, vecMulVec_apply]
  have projected_vector (v : ι → ℚ) : T *ᵥ lifted v = named *ᵥ v := by
    funext o
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, lifted, named]
  have injective : Function.Injective named.mulVecLin := by
    intro u v projected
    have same_vector : T *ᵥ lifted u = T *ᵥ lifted v := by
      rw [projected_vector, projected_vector]
      exact projected
    have same_projection : transportCov T (covariance u) = transportCov T (covariance v) := by
      simp only [transportCov, covariance, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec,
        vecMulVec_mul, vecMul_transpose, same_vector]
    have same_covariance := recovers ⟨symmetric u, same_diagonal u⟩
      ⟨symmetric v, same_diagonal v⟩ same_projection
    funext i
    have at_anchor := congrFun (congrFun same_covariance (some i)) none
    simpa [covariance, lifted, anchor, vecMulVec_apply] using at_anchor
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective injective

end Max.BathCovarianceDifferenceReadout
