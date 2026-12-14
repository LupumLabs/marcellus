import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! A finite family of checked patch normal equations identifies the weighted detector
form in global coefficients. Its nonnegativity relative to the global mass is equivalent to
the field inequality on the declared homogeneous space. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.NineCell.Excess

open Navier.HangingFaceFlux.RepairContract.FiniteComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : Type*} [Fintype n]

private theorem patch_projection_sq {m : Type*} [Fintype m]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    (Zpatch : m → E) (patchSpan : Submodule.span ℝ (Set.range Zpatch) = V)
    (Z : n → E) {A : Matrix m m ℝ} {B Y : Matrix m n ℝ}
    (patchGram : ∀ j k, A j k = inner ℝ (Zpatch j) (Zpatch k))
    (coupling : ∀ j k, B j k = inner ℝ (Zpatch j) (Z k)) (solves : A * Y = B)
    (y : n → ℝ) :
    ‖V.starProjection (synthesis Z y)‖ ^ 2 = y ⬝ᵥ ((Bᵀ * Y) *ᵥ y) := by
  subst V
  classical
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using
    (projection_sq_of_normal_equations (w := Z) (grad := Zpatch) (R := (1 : Matrix n n ℝ))
      patchGram coupling (by simpa only [Matrix.mul_one] using solves) y)

/-- Each `A i` is the mass Gram matrix of the generators of `V i`. The matrix `B i` records
their pairings with the global generators. The checked equation `A i * Y i = B i` gives
`(B i)ᵀ * Y i` as the quadratic form for the squared norm of the actual patch projection.
The span equalities bind both sets of generators to the declared subspaces.
The left condition follows from positive semidefiniteness via
`Matrix.PosSemidef.dotProduct_mulVec_nonneg`. -/
theorem gram_form_nonneg_iff_projection_floor {ι : Type*} {m : ι → Type*}
    [∀ i, Fintype (m i)] (s : Finset ι) (w : ι → ℝ)
    (W : Submodule ℝ E) (Z : n → E) (globalSpan : Submodule.span ℝ (Set.range Z) = W)
    (V : ι → Submodule ℝ E) [∀ i, (V i).HasOrthogonalProjection]
    (Zpatch : ∀ i, m i → E)
    (patchSpan : ∀ i ∈ s, Submodule.span ℝ (Set.range (Zpatch i)) = V i)
    (H : Matrix n n ℝ) (mass : ∀ j k, H j k = inner ℝ (Z j) (Z k))
    (A : ∀ i, Matrix (m i) (m i) ℝ) (B Y : ∀ i, Matrix (m i) n ℝ)
    (patchGram : ∀ i ∈ s, ∀ j k, A i j k = inner ℝ (Zpatch i j) (Zpatch i k))
    (coupling : ∀ i ∈ s, ∀ j k, B i j k = inner ℝ (Zpatch i j) (Z k))
    (solves : ∀ i ∈ s, A i * Y i = B i) (θ : ℝ) :
    (∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (((∑ i ∈ s, w i • ((B i)ᵀ * Y i)) - θ • H) *ᵥ y)) ↔
      ∀ e ∈ W, θ * ‖e‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖(V i).starProjection e‖ ^ 2 := by
  have hform (y : n → ℝ) :
      y ⬝ᵥ (((∑ i ∈ s, w i • ((B i)ᵀ * Y i)) - θ • H) *ᵥ y) =
        (∑ i ∈ s, w i * ‖(V i).starProjection (synthesis Z y)‖ ^ 2) -
          θ * ‖synthesis Z y‖ ^ 2 := by
    have hmass : ‖synthesis Z y‖ ^ 2 = y ⬝ᵥ (H *ᵥ y) := by
      rw [← real_inner_self_eq_norm_sq, inner_synthesis Z Z y y H mass]
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hmass]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [patch_projection_sq (Zpatch i) (patchSpan i hi) Z (patchGram i hi) (coupling i hi)
      (solves i hi) y]
  constructor
  · intro h e he
    rw [← globalSpan] at he
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp he
    change synthesis Z y = e at hy
    rw [← hy]
    exact sub_nonneg.mp (hform y ▸ h y)
  · intro h y
    rw [hform, sub_nonneg]
    exact h _ (globalSpan ▸ synthesis_mem_span Z y)

end Navier.HangingFaceFlux.NineCell.Excess
