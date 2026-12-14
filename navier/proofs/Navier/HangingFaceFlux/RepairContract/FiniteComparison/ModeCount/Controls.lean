import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Dictionary
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Cutoff
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Tail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.EntranceCount
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Controls for the mode-count kernels: a tie at the threshold is not counted, an indefinite
reference breaks the eigenvalue reading, an infinite-dimensional space gives count zero despite
a negative direction (so the entrance counts assume `[FiniteDimensional ℝ V]`), an added space
of too small rank fails on `ℝ²`, the tail step fails once the tail couples to the low block, the
equation count of `modeCount_le_card_of_equations` is attained by two independent equations on
`ℝ³` and missed by a repeated one, and the general IMS identity agrees with a direct `3 × 3`
expansion. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Controls

noncomputable section

/-- A weight equal to the threshold is not a strict mode: weights `1/4` and `1/8` give one. -/
theorem modeCount_tie_control :
    modeCount (QuadraticMap.weightedSumSquares ℝ ![(1 / 4 : ℝ), 1 / 8])
      (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 2 => (1 : ℝ)) (1 / 4) = 1 := by
  rw [modeCount_eq_ncard (LinearEquiv.refl ℝ (Fin 2 → ℝ)) ![(1 / 4 : ℝ), 1 / 8]
    (fun x => by simp [QuadraticMap.weightedSumSquares_apply, sq])
    (fun x => by simp [QuadraticMap.weightedSumSquares_apply, sq])]
  rw [Set.ncard_eq_one]
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;> norm_num

/-- With the indefinite reference `QR = -x²` and `QB = QR` the pair has the single
generalized eigenvalue `1`, yet the shifted form `-3x²/4` has negative index one. So the
count reads as an eigenvalue count only for a positive-definite reference. -/
theorem modeCount_indefinite_control :
    let Q : QuadraticForm ℝ (Fin 1 → ℝ) := QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ)]
    (∀ x, x ≠ 0 → Q x < 0) ∧ modeCount Q Q (1 / 4) = 1 := by
  intro Q
  refine ⟨fun x hx => ?_, ?_⟩
  · have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    have hQ : Q x = -(x 0 * x 0) := by
      simp [Q, QuadraticMap.weightedSumSquares_apply]
    rw [hQ]
    exact neg_neg_of_pos (mul_self_pos.mpr h0)
  · have h : Q - (1 / 4 : ℝ) • Q = QuadraticMap.weightedSumSquares ℝ ![(-3 / 4 : ℝ)] := by
      ext x
      simp [Q, QuadraticMap.weightedSumSquares_apply]
      ring
    rw [modeCount, h, QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_one]
    exact ⟨0, by ext i; fin_cases i; norm_num⟩

/-- On the infinite-dimensional space `ℕ →₀ ℝ` the count is zero even though, with `QB = 0` and
`QR = x₀²`, the shifted form is negative on the first coordinate: `modeCount` is a count only in
finite dimension. -/
theorem modeCount_infinite_dimensional_zero :
    let QR : QuadraticForm ℝ (ℕ →₀ ℝ) := QuadraticMap.sq.comp (Finsupp.lapply 0)
    (0 - (1 / 4 : ℝ) • QR) (Finsupp.single 0 1) < 0 ∧ modeCount 0 QR (1 / 4) = 0 := by
  intro QR
  refine ⟨by simp [QR], ?_⟩
  have h0 : Module.finrank ℝ (ℕ →₀ ℝ) = 0 := by
    rw [Module.finrank, rank_finsupp_self]
    simp
  have h := sigPos_le_finrank (-(0 - (1 / 4 : ℝ) • QR))
  rw [h0] at h
  rw [modeCount, ← sigPos_neg]
  omega

private abbrev e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private abbrev e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem projection_e₂ : (ℝ ∙ e₁).starProjection e₂ = 0 := by
  rw [Submodule.starProjection_singleton, EuclideanSpace.inner_single_left]
  simp

/-- On `ℝ²` with base `span e₁`, the line `span e₂` has base fraction zero below `1/4`, and
adding nothing leaves `e₂` undetected: an added rank below the count fails. -/
theorem dictionary_rank_control :
    (∀ x ∈ ℝ ∙ e₂, x ≠ 0 → ‖(ℝ ∙ e₁).starProjection x‖ ^ 2 < 1 / 4 * ‖x‖ ^ 2) ∧
      Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) <
        Module.finrank ℝ (ℝ ∙ e₂) ∧
      ‖((ℝ ∙ e₁) ⊔ ⊥).starProjection e₂‖ ^ 2 < 1 / 4 * ‖e₂‖ ^ 2 := by
  have he₂ : e₂ ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at this
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, projection_e₂, smul_zero, norm_zero, zero_pow two_ne_zero]
    linarith [pow_pos (norm_pos_iff.mpr hx0) 2]
  · rw [finrank_bot, finrank_span_singleton he₂]
    norm_num
  · have h0 : ((ℝ ∙ e₁) ⊔ ⊥).starProjection e₂ = 0 := by
      refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
      simp only [sup_bot_eq, sub_zero]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
      simp
    rw [h0, norm_zero, zero_pow two_ne_zero]
    linarith [pow_pos (norm_pos_iff.mpr he₂) 2]

/-- The coupled `3 × 3` matrix used against the tail step: index `0` is low, `1` the gate,
`2` the tail. -/
def coupledTail : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 0; 1, 0, 2]

/-- The same matrix and data over `ℤ`, checked by `decide`. -/
theorem coupledTail_integer_data :
    (!![2, 0, 1; 0, 1, 0; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ ![-2, 0, 1] = ![-3, 0, 0] ∧
      (!![2, 0, 1; 0, 1, 0; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ≠ 0 := by
  decide

theorem coupledTail_posDef : coupledTail.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hs : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      have hsq (k : Fin 3) : x k ^ 2 = 0 := by
        fin_cases k <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      apply hx
      funext k
      exact pow_eq_zero_iff two_ne_zero |>.mp (hsq k)
    simp [coupledTail, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 2)]

/-- With tail-to-low coupling the conclusion of `tail_eq_zero_of_gate` fails: all its other
hypotheses hold with `μ = 0`, yet the tail value is `1`. -/
theorem tail_coupling_control :
    coupledTail.PosDef ∧ ¬ NoTailLowCoupling coupledTail {2} {1} ∧
      (coupledTail + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![-2, 0, 1] = ![-3, 0, 0] ∧
      (![-3, 0, 0] : Fin 3 → ℝ) 2 = 0 ∧ (![-2, 0, 1] : Fin 3 → ℝ) 1 = 0 ∧
      (![-2, 0, 1] : Fin 3 → ℝ) 2 ≠ 0 := by
  refine ⟨coupledTail_posDef, ?_, ?_, by simp, by simp, by simp⟩
  · intro h
    have := h 2 rfl 0 (by decide) (by decide)
    simp [coupledTail] at this
  · funext i
    fin_cases i <;> norm_num [coupledTail, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The equation count is attained. On `ℝ³` with base weights `1/8, 1/8, 1` against the sum of
squares, the coordinate functionals `x₀, x₁` are linearly independent, the hypothesis of
`modeCount_le_card_of_equations` holds at `1/4`, and the count below `1/4` is two, the number
of equations. -/
theorem entranceCount_attained_control :
    let QB : QuadraticForm ℝ (Fin 3 → ℝ) :=
      QuadraticMap.weightedSumSquares ℝ ![(1 / 8 : ℝ), 1 / 8, 1]
    let QR : QuadraticForm ℝ (Fin 3 → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ => (1 : ℝ)
    let f : Fin 2 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ![LinearMap.proj 0, LinearMap.proj 1]
    LinearIndependent ℝ f ∧ (∀ x, (∀ i, f i x = 0) → 1 / 4 * QR x ≤ QB x) ∧
      modeCount QB QR (1 / 4) = Fintype.card (Fin 2) := by
  intro QB QR f
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · refine LinearIndependent.pair_iff.mpr fun s t h => ⟨?_, ?_⟩
    · simpa [f] using congrArg (fun L => L (Pi.single 0 1)) h
    · simpa [f] using congrArg (fun L => L (Pi.single 1 1)) h
  · have h0 : x 0 = 0 := by simpa [f] using hx 0
    have h1 : x 1 = 0 := by simpa [f] using hx 1
    simp [QB, QR, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, h0, h1]
    nlinarith [sq_nonneg (x 2)]
  · rw [modeCount_eq_ncard (LinearEquiv.refl ℝ (Fin 3 → ℝ)) ![(1 / 8 : ℝ), 1 / 8, 1]
      (fun x => by simp [QB, QuadraticMap.weightedSumSquares_apply, sq])
      (fun x => by simp [QR, QuadraticMap.weightedSumSquares_apply, sq])]
    rw [Fintype.card_fin, Set.ncard_eq_two]
    refine ⟨0, 1, by decide, ?_⟩
    ext i
    fin_cases i <;> norm_num

/-- The equation count need not be attained. On `ℝ³` with base weights `1/8, 1, 1` against the
sum of squares, the functional `x₀` taken twice is a linearly dependent family satisfying the
hypothesis of `modeCount_le_card_of_equations` at `1/4`, and the count below `1/4` is one, below
the two equations. -/
theorem entranceCount_redundant_control :
    let QB : QuadraticForm ℝ (Fin 3 → ℝ) :=
      QuadraticMap.weightedSumSquares ℝ ![(1 / 8 : ℝ), 1, 1]
    let QR : QuadraticForm ℝ (Fin 3 → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ => (1 : ℝ)
    let f : Fin 2 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ![LinearMap.proj 0, LinearMap.proj 0]
    ¬ LinearIndependent ℝ f ∧ (∀ x, (∀ i, f i x = 0) → 1 / 4 * QR x ≤ QB x) ∧
      modeCount QB QR (1 / 4) = 1 ∧ modeCount QB QR (1 / 4) < Fintype.card (Fin 2) := by
  intro QB QR f
  have hcount : modeCount QB QR (1 / 4) = 1 := by
    rw [modeCount_eq_ncard (LinearEquiv.refl ℝ (Fin 3 → ℝ)) ![(1 / 8 : ℝ), 1, 1]
      (fun x => by simp [QB, QuadraticMap.weightedSumSquares_apply, sq])
      (fun x => by simp [QR, QuadraticMap.weightedSumSquares_apply, sq])]
    rw [Set.ncard_eq_one]
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> norm_num
  refine ⟨fun h => ?_, fun x hx => ?_, hcount, by rw [hcount, Fintype.card_fin]; norm_num⟩
  · have := h.injective (a₁ := 0) (a₂ := 1) (by simp [f])
    exact absurd this (by decide)
  · have h0 : x 0 = 0 := by simpa [f] using hx 0
    simp [QB, QR, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, h0]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Direct expansion of the IMS identity for a general symmetric `3 × 3` matrix, independent
of `ims_identity`. -/
theorem ims_three_control (a b c d e f r₀ r₁ r₂ u₀ u₁ u₂ : ℝ) :
    let K : Matrix (Fin 3) (Fin 3) ℝ := !![a, b, c; b, d, e; c, e, f]
    let χ : Fin 3 → ℝ := ![r₀, r₁, r₂]
    let u : Fin 3 → ℝ := ![u₀, u₁, u₂]
    (χ * u) ⬝ᵥ (K *ᵥ (χ * u)) - u ⬝ᵥ (K *ᵥ (χ ^ 2 * u)) =
      -(1 / 2) * ∑ α, ∑ β, K α β * (χ α - χ β) ^ 2 * u α * u β := by
  intro K χ u
  simp [K, χ, u, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Controls
