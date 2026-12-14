import Max.Whitney.CoarseSplitCertificate
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pressure-visible additive coarse corrections

The bounds concern the supplied matrix `Γ`. Before applying them to physical
pressure, the caller must establish that this matrix is the intended
observation in the registered compatible quotient coordinates. The transpose
`Γᵀ` pulls back tests written in those coordinates. Quadratic form comparisons
apply to exact rational witnesses in the same coordinates as the chosen metric.
-/

namespace Max.ProjectedCoarseCorrection

open Matrix Max.MixedPairing
open Max.CoarseSplit (energy_add_matrix energy_sub_matrix energy_smul_matrix)
open scoped BigOperators

set_option autoImplicit false

section Pullback

variable {K pressure primal coarse : Type*} [Field K]
variable [Fintype primal]

/-- Pull a single quadratic inequality through the actual pressure observation. -/
theorem pullback_energyLe [Fintype pressure] [LinearOrder K] [IsStrictOrderedRing K]
    (Γ : Matrix pressure primal K) {A B : Matrix primal primal K} (bound : EnergyLe A B) :
    EnergyLe (Γ * A * Γᵀ) (Γ * B * Γᵀ) := by
  intro q
  have form (C : Matrix primal primal K) :
      energy (Γ * C * Γᵀ) q = energy C (Γᵀ *ᵥ q) := by
    simpa only [transpose_transpose] using energy_pullback C Γᵀ q
  simpa only [form] using bound (Γᵀ *ᵥ q)

/-- A primal inverse comparison transfers with its two constants through `Γᵀ`. -/
theorem pullback_bounds [Fintype pressure] [LinearOrder K] [IsStrictOrderedRing K]
    (Γ : Matrix pressure primal K) {Finv B : Matrix primal primal K} {α β : K}
    (lower : EnergyLe (α • Finv) B) (upper : EnergyLe B (β • Finv)) :
    EnergyLe (α • (Γ * Finv * Γᵀ)) (Γ * B * Γᵀ) ∧
      EnergyLe (Γ * B * Γᵀ) (β • (Γ * Finv * Γᵀ)) := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using
    And.intro (pullback_energyLe Γ lower) (pullback_energyLe Γ upper)

/-- Project the base form and the whole coarse correction in one coordinate system. -/
theorem pullback_additive [Fintype coarse] (Γ : Matrix pressure primal K) (A : Matrix primal primal K)
    (Z : Matrix primal coarse K) (W : Matrix coarse coarse K) :
    Γ * (A + Z * W * Zᵀ) * Γᵀ = Γ * A * Γᵀ + (Γ * Z) * W * (Γ * Z)ᵀ := by
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]

end Pullback

section Rank

variable {K pressure deficient readout : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype pressure] [Fintype deficient]

private theorem deficient_kernel (V : Matrix pressure deficient K)
    {P S₁ : Matrix pressure pressure K} {η : K}
    (negative : ∀ c : deficient → K, c ≠ 0 → energy (Vᵀ * (S₁ - η • P) * V) c < 0)
    (R : Matrix readout pressure K) (small : R.rank < Fintype.card deficient) :
    ∃ q : pressure → K, q ≠ 0 ∧ R *ᵥ q = 0 ∧ energy S₁ q < η * energy P q := by
  let C := R * V
  have rankBound : C.rank < Fintype.card deficient := (rank_mul_le_left R V).trans_lt small
  have dimension := C.mulVecLin.finrank_range_add_finrank_ker
  change C.rank + Module.finrank K (LinearMap.ker C.mulVecLin) =
    Module.finrank K (deficient → K) at dimension
  rw [Module.finrank_fintype_fun_eq_card] at dimension
  have kernel : LinearMap.ker C.mulVecLin ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨c, hc, hc₀⟩ := (Submodule.ne_bot_iff _).mp kernel
  change C *ᵥ c = 0 at hc
  have gap := negative c hc₀
  rw [energy_pullback, energy_sub_matrix, energy_smul_matrix] at gap
  have nonzero : V *ᵥ c ≠ 0 := by
    intro zero
    rw [zero] at gap
    simp [mixed] at gap
  exact ⟨V *ᵥ c, nonzero, by simpa only [C, mulVec_mulVec] using hc, sub_neg.mp gap⟩

/-- Any additive correction whose rank is smaller than the strictly deficient
dimension misses the lower pressure target. -/
theorem additive_rank_obstruction (V : Matrix pressure deficient K)
    {P S₁ Q : Matrix pressure pressure K} {η : K}
    (negative : ∀ c : deficient → K, c ≠ 0 → energy (Vᵀ * (S₁ - η • P) * V) c < 0)
    (small : Q.rank < Fintype.card deficient) :
    ∃ q : pressure → K, q ≠ 0 ∧ Q *ᵥ q = 0 ∧ energy (S₁ + Q) q < η * energy P q := by
  obtain ⟨q, nonzero, kernel, gap⟩ := deficient_kernel V negative Q small
  have zero : energy Q q = 0 := by simp [mixed, kernel]
  exact ⟨q, nonzero, kernel, by rwa [energy_add_matrix, zero, add_zero]⟩

/-- The pressure image `Γ * Z` determines the rank obstruction even when the
injected columns are redundant. The failing pressure direction annihilates
the image, independently of the weights assigned to the coarse columns. -/
theorem projected_rank_obstruction {primal : Type*} [Fintype primal] [Fintype readout]
    (Γ : Matrix pressure primal K) (Z : Matrix primal readout K) (W : Matrix readout readout K)
    (V : Matrix pressure deficient K) {P S₁ : Matrix pressure pressure K} {η : K}
    (negative : ∀ c : deficient → K, c ≠ 0 → energy (Vᵀ * (S₁ - η • P) * V) c < 0)
    (small : (Γ * Z).rank < Fintype.card deficient) :
    ∃ q : pressure → K, q ≠ 0 ∧ (Γ * Z)ᵀ *ᵥ q = 0 ∧
      energy (S₁ + (Γ * Z) * W * (Γ * Z)ᵀ) q < η * energy P q := by
  obtain ⟨q, nonzero, kernel, gap⟩ :=
    deficient_kernel V negative (Γ * Z)ᵀ (by simpa only [rank_transpose] using small)
  have zero : energy ((Γ * Z) * W * (Γ * Z)ᵀ) q = 0 := by
    simp only [mixed, ← mulVec_mulVec, kernel, mulVec_zero, dotProduct_zero]
  exact ⟨q, nonzero, kernel, by rwa [energy_add_matrix, zero, add_zero]⟩

end Rank

section DiagonalRepair

variable {K pressure : Type*} [Field K]
variable [Fintype pressure] [DecidableEq pressure]

private theorem energy_diagonal (d q : pressure → K) :
    energy (diagonal d) q = ∑ i, d i * (q i) ^ 2 := by
  simp only [mixed, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- In represented simultaneous diagonal coordinates, shift each strictly
deficient channel up to the target. The resulting unrestricted pressure
addition preserves the existing upper endpoint and has rank equal to the
strict count. -/
theorem diagonal_repair (C : Matrix pressure pressure K) (p s : pressure → K)
    (invertible : IsUnit C.det) (positive : ∀ i, 0 < p i) {η β : K}
    (interval : η ≤ β) (upper : ∀ i, s i ≤ β * p i) :
    let shift := fun i => max 0 (η * p i - s i)
    let P := Cᵀ * diagonal p * C
    let S₁ := Cᵀ * diagonal s * C
    let Q := Cᵀ * diagonal shift * C
    Q.IsSymm ∧ QuadraticNonnegative Q ∧ Q.rank = Fintype.card {i // s i < η * p i} ∧
      EnergyLe (η • P) (S₁ + Q) ∧ EnergyLe (S₁ + Q) (β • P) := by
  intro shift P S₁ Q
  have form (d q : pressure → K) :
      energy (Cᵀ * diagonal d * C) q = ∑ i, d i * ((C *ᵥ q) i) ^ 2 := by
    rw [energy_pullback, energy_diagonal]
  have corrected (q : pressure → K) :
      energy (S₁ + Q) q = ∑ i, (s i + shift i) * ((C *ᵥ q) i) ^ 2 := by
    simp only [S₁, Q, energy_add_matrix, form, add_mul, Finset.sum_add_distrib]
  have shifted (i : pressure) : s i + shift i = max (s i) (η * p i) := by
    dsimp only [shift]
    rw [add_max, add_zero, add_comm (s i), sub_add_cancel]
  refine ⟨?_, weightedGram_nonnegative Q C shift (fun _ => le_max_left _ _) rfl, ?_, ?_, ?_⟩
  · simp only [Q, Matrix.IsSymm, transpose_mul, diagonal_transpose, transpose_transpose,
      Matrix.mul_assoc]
  · have unitTranspose : IsUnit (Cᵀ).det := by simpa only [det_transpose] using invertible
    change (Cᵀ * diagonal shift * C).rank = _
    rw [rank_mul_eq_left_of_isUnit_det C _ invertible,
      rank_mul_eq_right_of_isUnit_det Cᵀ _ unitTranspose, rank_diagonal]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    change max 0 (η * p i - s i) ≠ 0 ↔ s i < η * p i
    constructor
    · intro nonzero
      by_contra! notDeficient
      exact nonzero (max_eq_left (sub_nonpos.mpr notDeficient))
    · intro deficient
      exact ne_of_gt ((sub_pos.mpr deficient).trans_le (le_max_right _ _))
  · intro q
    dsimp only [P]
    rw [energy_smul_matrix, form, Finset.mul_sum, corrected]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc, shifted]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · intro q
    dsimp only [P]
    rw [energy_smul_matrix, form, Finset.mul_sum, corrected]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc, shifted]
      exact mul_le_mul_of_nonneg_right
        (max_le (upper i) (mul_le_mul_of_nonneg_right interval (positive i).le)) (sq_nonneg _)

/-- The strict diagonal count is a lower bound for every correction meeting
the lower endpoint, so `diagonal_repair` attains the minimum pressure rank. -/
theorem diagonal_count_le_rank (C : Matrix pressure pressure K) (p s : pressure → K)
    (invertible : IsUnit C.det) {η : K} {Q : Matrix pressure pressure K}
    (lower : EnergyLe (η • (Cᵀ * diagonal p * C)) (Cᵀ * diagonal s * C + Q)) :
    Fintype.card {i // s i < η * p i} ≤ Q.rank := by
  let D := {i // s i < η * p i}
  let select : D → pressure := Subtype.val
  let J := (1 : Matrix pressure pressure K).submatrix (Equiv.refl pressure) select
  let V := C⁻¹ * J
  have coordinates : C * V = J := by
    dsimp only [V]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ invertible, Matrix.one_mul]
  have compression : Vᵀ * (Cᵀ * diagonal s * C - η • (Cᵀ * diagonal p * C)) * V =
      diagonal (fun i : D => s i - η * p i) := calc
    _ = (C * V)ᵀ * diagonal (fun i => s i - (η • p) i) * (C * V) := by
      rw [← diagonal_sub s (η • p), diagonal_smul]
      simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [coordinates]
      simp only [J, transpose_submatrix, transpose_one]
      rw [one_submatrix_mul select (Equiv.refl pressure),
        mul_submatrix_one (Equiv.refl pressure) select]
      exact submatrix_diagonal (fun i => s i - (η • p) i) select Subtype.val_injective
  have negative (c : D → K) (nonzero : c ≠ 0) :
      energy (Vᵀ * (Cᵀ * diagonal s * C - η • (Cᵀ * diagonal p * C)) * V) c < 0 := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! zero
      exact nonzero (funext zero)
    rw [compression, energy_diagonal]
    calc
      _ < ∑ _ : D, (0 : K) := Finset.sum_lt_sum
        (fun j _ => mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr j.property).le (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (sub_neg.mpr i.property) (sq_pos_of_ne_zero hi)⟩
      _ = 0 := Finset.sum_const_zero
  by_contra! small
  obtain ⟨q, -, -, gap⟩ := additive_rank_obstruction V negative small
  exact (not_le_of_gt gap) (by simpa only [energy_smul_matrix] using lower q)

end DiagonalRepair

section Tail

variable {K pressure : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype pressure]

/-- A dominated reference metric converts a tail budget to the physical pressure metric. -/
theorem tail_bound_of_reference {P P₀ tail : Matrix pressure pressure K} {b ε : K}
    (scale : 0 ≤ ε) (reference : EnergyLe P₀ (b • P)) (budget : EnergyLe tail (ε • P₀)) :
    EnergyLe tail ((ε * b) • P) := by
  intro q
  calc
    energy tail q ≤ energy (ε • P₀) q := budget q
    _ = ε * energy P₀ q := energy_smul_matrix ε P₀ q
    _ ≤ ε * energy (b • P) q := mul_le_mul_of_nonneg_left (reference q) scale
    _ = energy ((ε * b) • P) q := by rw [energy_smul_matrix, energy_smul_matrix, mul_assoc]

/-- Dropping a nonnegative tail charged to `δ • P` spends `δ` of the lower
margin and preserves the upper factor. -/
theorem truncate_bounds {P T tail : Matrix pressure pressure K} {η β δ : K}
    (lower : EnergyLe ((η + δ) • P) T) (upper : EnergyLe T (β • P))
    (nonnegative : QuadraticNonnegative tail) (budget : EnergyLe tail (δ • P)) :
    EnergyLe (η • P) (T - tail) ∧ EnergyLe (T - tail) (β • P) := by
  constructor
  · intro q
    have margin := lower q
    have charge := budget q
    rw [energy_smul_matrix, add_mul] at margin
    rw [energy_smul_matrix] at charge
    rw [energy_smul_matrix, energy_sub_matrix]
    linarith only [margin, charge]
  · intro q
    rw [energy_sub_matrix]
    exact (sub_le_self _ (nonnegative q)).trans (upper q)

end Tail

end Max.ProjectedCoarseCorrection

/-- info: 'Max.ProjectedCoarseCorrection.pullback_energyLe' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.pullback_energyLe

/-- info: 'Max.ProjectedCoarseCorrection.pullback_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.pullback_bounds

/-- info: 'Max.ProjectedCoarseCorrection.pullback_additive' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.pullback_additive

/-- info: 'Max.ProjectedCoarseCorrection.additive_rank_obstruction' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.additive_rank_obstruction

/-- info: 'Max.ProjectedCoarseCorrection.projected_rank_obstruction' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.projected_rank_obstruction

/-- info: 'Max.ProjectedCoarseCorrection.diagonal_repair' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.diagonal_repair

/-- info: 'Max.ProjectedCoarseCorrection.diagonal_count_le_rank' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.diagonal_count_le_rank

/-- info: 'Max.ProjectedCoarseCorrection.tail_bound_of_reference' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.tail_bound_of_reference

/-- info: 'Max.ProjectedCoarseCorrection.truncate_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.truncate_bounds
