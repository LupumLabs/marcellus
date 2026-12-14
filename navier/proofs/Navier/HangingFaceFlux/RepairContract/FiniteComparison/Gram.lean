import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! The finite test norm is certified by solving the Gram system with checked coefficients. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Synthesize a field from finitely many generators and real coefficients. -/
def synthesis (w : n → E) (u : n → ℝ) : E :=
  ∑ j, u j • w j

theorem synthesis_mem_span (w : n → E) (u : n → ℝ) :
    synthesis w u ∈ Submodule.span ℝ (Set.range w) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem inner_synthesis_right (v : E) (w : n → E) (u : n → ℝ) :
    inner ℝ v (synthesis w u) = ∑ j, inner ℝ v (w j) * u j := by
  simp only [synthesis, inner_sum, real_inner_smul_right, mul_comm]

theorem inner_synthesis (v : m → E) (w : n → E) (x : m → ℝ) (y : n → ℝ)
    (M : Matrix m n ℝ) (hM : ∀ i j, M i j = inner ℝ (v i) (w j)) :
    inner ℝ (synthesis v x) (synthesis w y) = x ⬝ᵥ (M *ᵥ y) := by
  rw [synthesis, sum_inner]
  simp only [real_inner_smul_left, inner_synthesis_right, Matrix.mulVec, dotProduct, hM,
    Finset.mul_sum, mul_assoc]

theorem dotProduct_transpose_mul (U : Matrix m n ℝ) (H : Matrix m p ℝ)
    (x : n → ℝ) (y : p → ℝ) :
    x ⬝ᵥ ((Uᵀ * H) *ᵥ y) = (U *ᵥ x) ⬝ᵥ (H *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- A checked diagonal factor supplies the positive-semidefinite part of the certificate. -/
theorem posSemidef_of_diagonal_factor {k : Type*} [Fintype k] [DecidableEq k]
    (F : Matrix k p ℝ) (d : k → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Fᵀ * Matrix.diagonal d * F).PosSemidef := by
  have hF : Fᴴ = Fᵀ := by ext i j; simp
  rw [← hF]
  exact (Matrix.PosSemidef.diagonal hd).conjTranspose_mul_mul_same F

/-- All matrix equalities link the supplied data to the ambient inner product. Columns of
`R` cover the orthogonal broken residual and `Y` gives its test-projection coefficients. -/
structure GramCertificate (V Zd : Submodule ℝ E) (w : n → E) (grad : m → E) (γ : ℝ)
    (p : Type*) [Fintype p] where
  G : Matrix n n ℝ
  S : Matrix m m ℝ
  B : Matrix m n ℝ
  R : Matrix n p ℝ
  Y : Matrix m p ℝ
  mass : ∀ i j, G i j = inner ℝ (w i) (w j)
  stiffness : ∀ i j, S i j = inner ℝ (grad i) (grad j)
  coupling : ∀ i j, B i j = inner ℝ (grad i) (w j)
  covers : ∀ r ∈ V ⊓ Zdᗮ, ∃ y, r = synthesis w (R *ᵥ y)
  solves : S * Y = B * R
  comparison : ((B * R)ᵀ * Y - γ • (Rᵀ * G * R)).PosSemidef

variable {V Zd : Submodule ℝ E} {w : n → E} {grad : m → E} {γ : ℝ}
variable [(Submodule.span ℝ (Set.range grad)).HasOrthogonalProjection]

/-- The normal equations bind the given coefficients to the physical test projection. -/
theorem projection_eq_of_normal_equations {S : Matrix m m ℝ} {B : Matrix m n ℝ}
    {R : Matrix n p ℝ} {Y : Matrix m p ℝ}
    (stiffness : ∀ i j, S i j = inner ℝ (grad i) (grad j))
    (coupling : ∀ i j, B i j = inner ℝ (grad i) (w j))
    (solves : S * Y = B * R) (y : p → ℝ) :
    (Submodule.span ℝ (Set.range grad)).starProjection (synthesis w (R *ᵥ y)) =
      synthesis grad (Y *ᵥ y) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (synthesis_mem_span grad _)
  let r := synthesis w (R *ᵥ y) - synthesis grad (Y *ᵥ y)
  have h : Submodule.span ℝ (Set.range grad) ≤ (ℝ ∙ r)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change inner ℝ (grad i) r = 0
    unfold r
    rw [inner_sub_right, sub_eq_zero, inner_synthesis_right, inner_synthesis_right]
    have hsol := congrFun (congrArg (fun M : Matrix m p ℝ => M *ᵥ y) solves) i
    change ((S * Y) *ᵥ y) i = ((B * R) *ᵥ y) i at hsol
    rw [← Matrix.mulVec_mulVec y S Y, ← Matrix.mulVec_mulVec y B R] at hsol
    simpa only [Matrix.mulVec, dotProduct, stiffness, coupling] using hsol.symm
  exact (Submodule.orthogonal_gc ℝ E _ _).mp h (Submodule.mem_span_singleton_self r)

/-- The projected Gram form is the squared physical norm of the test projection. -/
theorem projection_sq_of_normal_equations {S : Matrix m m ℝ} {B : Matrix m n ℝ}
    {R : Matrix n p ℝ} {Y : Matrix m p ℝ}
    (stiffness : ∀ i j, S i j = inner ℝ (grad i) (grad j))
    (coupling : ∀ i j, B i j = inner ℝ (grad i) (w j))
    (solves : S * Y = B * R) (y : p → ℝ) :
    ‖(Submodule.span ℝ (Set.range grad)).starProjection (synthesis w (R *ᵥ y))‖ ^ 2 =
      y ⬝ᵥ (((B * R)ᵀ * Y) *ᵥ y) := by
  rw [projection_eq_of_normal_equations stiffness coupling solves y,
    ← real_inner_self_eq_norm_sq, inner_synthesis grad grad _ _ S stiffness,
    dotProduct_transpose_mul, ← solves, ← Matrix.mulVec_mulVec, dotProduct_comm]

/-- The normal equations give an actual test field in the span of the named gradients. -/
theorem GramCertificate.projection_eq (cert : GramCertificate V Zd w grad γ p) (y : p → ℝ) :
    (Submodule.span ℝ (Set.range grad)).starProjection (synthesis w (cert.R *ᵥ y)) =
      synthesis grad (cert.Y *ᵥ y) :=
  projection_eq_of_normal_equations cert.stiffness cert.coupling cert.solves y

/-- The positive-semidefinite comparison certifies detection of every covered residual. -/
theorem GramCertificate.detects (cert : GramCertificate V Zd w grad γ p) {r : E}
    (hr : r ∈ V ⊓ Zdᗮ) :
    γ * ‖r‖ ^ 2 ≤ ‖(Submodule.span ℝ (Set.range grad)).starProjection r‖ ^ 2 := by
  obtain ⟨y, rfl⟩ := cert.covers r hr
  rw [projection_sq_of_normal_equations cert.stiffness cert.coupling cert.solves y,
    ← real_inner_self_eq_norm_sq, inner_synthesis w w _ _ cert.G cert.mass]
  have hN : y ⬝ᵥ ((cert.Rᵀ * cert.G * cert.R) *ᵥ y) =
      (cert.R *ᵥ y) ⬝ᵥ (cert.G *ᵥ (cert.R *ᵥ y)) := by
    rw [Matrix.mul_assoc, dotProduct_transpose_mul, ← Matrix.mulVec_mulVec]
  have h := cert.comparison.dotProduct_mulVec_nonneg y
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, hN, sub_nonneg] at h
  exact h

/-- The finite Gram certificate gives a comparison with constant `√(γ⁻¹)`.
The named tests must have the inherited values on every continuous repair. -/
theorem finite_comparison_of_gram (Zc : Submodule ℝ E)
    [Zd.HasOrthogonalProjection] [Zc.HasOrthogonalProjection]
    (hZdV : Zd ≤ V) (hZdZc : Zd ≤ Zc) {a q : E} (htarget : q - a ∈ V)
    (agrees : ∀ t : E, t - a ∈ Zc → ∀ i, inner ℝ (grad i) t = inner ℝ (grad i) a)
    (cert : GramCertificate V Zd w grad γ p) (hγ : 0 < γ) :
    minimumError Zd a q ≤ Real.sqrt γ⁻¹ * minimumError Zc a q ∧
      (minimumError Zd a q = 0 ↔ minimumError Zc a q = 0) := by
  refine finite_comparison V Zd Zc _ hZdV hZdZc (annihilates_span_of_agrees grad Zc a agrees)
    htarget (Real.sqrt_nonneg _) ?_
  intro r hr
  rw [Real.sq_sqrt (inv_nonneg.mpr hγ.le), ← div_eq_inv_mul, le_div_iff₀ hγ, mul_comm]
  exact cert.detects hr

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison
