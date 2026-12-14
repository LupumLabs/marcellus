import Max.Remeshing.RemeshingQuadraticEnvelopeFlowReadBlock
import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReplay
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exact generator data and rejection on the projector read block

The six forms in the rejection test are the same family used by the accepted
projector certificate. At the rational witness the identity payoff is maximal,
so every nonnegative rate row has a nonpositive right-hand side.
-/

namespace Max.RemeshingQuadraticEnvelope.GeneratorReadBlock

set_option autoImplicit false

open FlowReadBlock (A3 B3)
open Projectors.Replay (pieces identityIndex)
open Matrix
open scoped BigOperators Matrix

attribute [local simp] Matrix.cons_val_two

abbrev ReadCoord := Fin 3
abbrev AugCoord := ReadCoord ⊕ Unit

def firstKernel : ReadCoord → ℚ := ![2, 2, -1]

def secondKernel : ReadCoord → ℚ := ![2, 1, -2]

theorem firstKernel_annihilated : A3 *ᵥ firstKernel = 0 := by decide +kernel

theorem secondKernel_annihilated : B3 *ᵥ secondKernel = 0 := by decide +kernel

theorem first_kernel (x : ReadCoord → ℚ) :
    A3 *ᵥ x = 0 ↔ ∃ t : ℚ, t • firstKernel = x := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    norm_num [A3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at h₀ h₁
    refine ⟨x 0 / 2, ?_⟩
    ext i
    fin_cases i
    · change x 0 / 2 * 2 = x 0
      ring
    · change x 0 / 2 * 2 = x 1
      linarith only [h₀, h₁]
    · change x 0 / 2 * (-1) = x 2
      linarith only [h₀, h₁]
  · rintro ⟨t, rfl⟩
    rw [mulVec_smul, firstKernel_annihilated, smul_zero]

theorem second_kernel (x : ReadCoord → ℚ) :
    B3 *ᵥ x = 0 ↔ ∃ t : ℚ, t • secondKernel = x := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₂ := congrFun h 2
    norm_num [B3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at h₀ h₂
    refine ⟨x 0 / 2, ?_⟩
    ext i
    fin_cases i
    · change x 0 / 2 * 2 = x 0
      ring
    · change x 0 / 2 * 1 = x 1
      linarith only [h₀, h₂]
    · change x 0 / 2 * (-2) = x 2
      linarith only [h₀, h₂]
  · rintro ⟨t, rfl⟩
    rw [mulVec_smul, secondKernel_annihilated, smul_zero]

private theorem rank_two_of_kernel (g : Form ReadCoord) (k : ReadCoord → ℚ) (hk : k ≠ 0)
    (h : ∀ x, g *ᵥ x = 0 ↔ ∃ t : ℚ, t • k = x) : g.rank = 2 := by
  have hker : LinearMap.ker g.mulVecLin = Submodule.span ℚ {k} := by
    ext x
    exact (h x).trans Submodule.mem_span_singleton.symm
  have hr := LinearMap.finrank_range_add_finrank_ker g.mulVecLin
  rw [hker, finrank_span_singleton hk, Module.finrank_pi, Fintype.card_fin] at hr
  unfold Matrix.rank
  omega

theorem A3_rank : A3.rank = 2 :=
  rank_two_of_kernel A3 firstKernel (by decide +kernel) first_kernel

theorem B3_rank : B3.rank = 2 :=
  rank_two_of_kernel B3 secondKernel (by decide +kernel) second_kernel

def lambdaDirection : AugCoord → ℚ := Sum.elim 0 (fun _ => 1)

private theorem liftGenerator_mulVec (g : Form ReadCoord) (y : AugCoord → ℚ) :
    liftGenerator g *ᵥ y = Sum.elim (-(g *ᵥ (y ∘ Sum.inl))) 0 := by
  simp [liftGenerator, fromBlocks_mulVec, Matrix.neg_mulVec]

theorem lambdaDirection_annihilated (g : Form ReadCoord) : liftGenerator g *ᵥ lambdaDirection = 0 := by
  have h : lambdaDirection ∘ Sum.inl = 0 := rfl
  rw [liftGenerator_mulVec, h, mulVec_zero, neg_zero]
  ext i
  cases i <;> rfl

private theorem augmented_kernel (g : Form ReadCoord) (k : ReadCoord → ℚ)
    (h : ∀ x, g *ᵥ x = 0 ↔ ∃ t : ℚ, t • k = x) (y : AugCoord → ℚ) :
    liftGenerator g *ᵥ y = 0 ↔ ∃ t lam : ℚ, Sum.elim (t • k) (fun _ => lam) = y := by
  rw [liftGenerator_mulVec]
  constructor
  · intro hz
    have hzero : -(g *ᵥ (y ∘ Sum.inl)) = 0 := by
      ext i
      exact congrFun hz (Sum.inl i)
    obtain ⟨t, ht⟩ := (h _).mp (neg_eq_zero.mp hzero)
    refine ⟨t, y (Sum.inr ()), ?_⟩
    ext i
    cases i with
    | inl i => exact congrFun ht i
    | inr i => cases i; rfl
  · rintro ⟨t, lam, rfl⟩
    have hzero := (h (t • k)).2 ⟨t, rfl⟩
    change Sum.elim (-(g *ᵥ (t • k))) 0 = 0
    rw [hzero, neg_zero]
    ext i
    cases i <;> rfl

theorem first_augmented_kernel (y : AugCoord → ℚ) :
    liftGenerator A3 *ᵥ y = 0 ↔ ∃ t lam : ℚ, Sum.elim (t • firstKernel) (fun _ => lam) = y :=
  augmented_kernel A3 firstKernel first_kernel y

theorem second_augmented_kernel (y : AugCoord → ℚ) :
    liftGenerator B3 *ᵥ y = 0 ↔ ∃ t lam : ℚ, Sum.elim (t • secondKernel) (fun _ => lam) = y :=
  augmented_kernel B3 secondKernel second_kernel y

def witnessQ : AugCoord → ℚ := Sum.elim ![0, 1/16, -1/16] (fun _ => 1)

def witnessValues : Fin 6 → ℚ := ![0, 1/192, 5/4224, -97/12672, 29/95832, -31/10648]

theorem witness_values_exact : ∀ i, witnessQ ⬝ᵥ (pieces i *ᵥ witnessQ) = witnessValues i := by
  decide +kernel

theorem witness_max_exact : ∀ i, witnessValues i ≤ witnessValues identityIndex := by
  decide +kernel

theorem witness_derivative_exact :
    witnessQ ⬝ᵥ (generatorDerivative B3 (pieces identityIndex) *ᵥ witnessQ) = 1/144 := by
  decide +kernel

noncomputable def witness (i : AugCoord) : ℝ := witnessQ i

private theorem eval_rat (h : Form AugCoord) (x : AugCoord → ℚ) :
    eval h (fun i => (x i : ℝ)) = (x ⬝ᵥ (h *ᵥ x) : ℚ) := by
  symm
  change Rat.castHom ℝ (x ⬝ᵥ (h *ᵥ x)) = _
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) h x i

theorem witness_values (i : Fin 6) : eval (pieces i) witness = (witnessValues i : ℝ) := by
  change eval (pieces i) (fun j => (witnessQ j : ℝ)) = _
  rw [eval_rat, witness_values_exact]

theorem witness_max (i : Fin 6) : eval (pieces i) witness ≤ eval (pieces identityIndex) witness := by
  rw [witness_values, witness_values]
  exact_mod_cast witness_max_exact i

theorem witness_derivative : eval (generatorDerivative B3 (pieces identityIndex)) witness = 1/144 := by
  change eval (generatorDerivative B3 (pieces identityIndex)) (fun j => (witnessQ j : ℝ)) = _
  rw [eval_rat, witness_derivative_exact]
  norm_num

/-- No proposed row for the identity piece passes the generator checker. -/
theorem rejects_identity_row (row : GeneratorRow (Fin 6) ReadCoord) :
    checkGeneratorRow B3 pieces identityIndex row = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hRates, hBound⟩ := generator_bound_of_checkGeneratorRow h
  have hsum : ∑ j, (row.rates j : ℝ) * (eval (pieces j) witness - eval (pieces identityIndex) witness) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hRates j) (sub_nonpos.mpr (witness_max j))
  have hd := hBound witness
  rw [witness_derivative] at hd
  linarith only [hd, hsum]

end Max.RemeshingQuadraticEnvelope.GeneratorReadBlock
