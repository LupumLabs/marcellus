import Mhd.Joule.ConductanceUpdateAlgebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring a split conductance margin to the mixed edit matrix

The rows of `H` and `V` are old-energy coordinates, and their columns are additions and
downdates respectively.  The two physical inputs are a downdate budget and a margin after
eliminating the additions.  A variational comparison of shifted least-squares problems
gives a sharp, square-root-free test for the indefinite matrix. -/

namespace Mhd.ConductanceUpdateConditioning

open Matrix
open scoped MatrixOrder RealInnerProductSpace Topology

variable {G P N : Type*} [Fintype G] [Fintype P] [Fintype N]

/-- The real symmetric mixed edit matrix, with addition coordinates first. -/
def mixed [DecidableEq P] [DecidableEq N] (H : Matrix G P ℝ) (V : Matrix G N ℝ) :
    Matrix (P ⊕ N) (P ⊕ N) ℝ :=
  fromBlocks (1 + Hᵀ * H) (Hᵀ * V) (Vᵀ * H) (Vᵀ * V - 1)

/-- The downdate Gram matrix in the material strengthened by all additions. -/
noncomputable def splitLoss [DecidableEq G] (H : Matrix G P ℝ) (V : Matrix G N ℝ) :
    Matrix N N ℝ :=
  Vᵀ * (1 + H * Hᵀ)⁻¹ * V

private theorem normSq_nonneg {I : Type*} [Fintype I] (v : I → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

private theorem normSq_pos {I : Type*} [Fintype I] {v : I → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hv

private theorem transpose_work {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (x : J → ℝ) (y : I → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem work_mono {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (h : A ≤ B) (v : I → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

private theorem square_sub {I : Type*} [Fintype I] (u v : I → ℝ) (d : ℝ) :
    0 ≤ (u ⬝ᵥ u) - 2 * d * (u ⬝ᵥ v) + d ^ 2 * (v ⬝ᵥ v) := by
  have h := normSq_nonneg (u - d • v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_comm v u] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

private theorem square_add {I : Type*} [Fintype I] (u v : I → ℝ) (d : ℝ) :
    (u + d • v) ⬝ᵥ (u + d • v) =
      (u ⬝ᵥ u) + 2 * d * (v ⬝ᵥ u) + d ^ 2 * (v ⬝ᵥ v) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u v]
  ring

/-- The shifted normal equation minimizes the ridge least-squares energy. Scaling the
input by `d` permits a comparison with any trial `q` without dividing by a shift. -/
private theorem least_squares_comparison (H : Matrix G P ℝ) (v r : G → ℝ) (x : P → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hr : r = H *ᵥ x + v) (stationary : Hᵀ *ᵥ r = (-a) • x)
    (d : ℝ) (q : P → ℝ) :
    d ^ 2 * (v ⬝ᵥ r) ≤
      (H *ᵥ q + d • v) ⬝ᵥ (H *ᵥ q + d • v) + a * (q ⬝ᵥ q) := by
  have work (p : P → ℝ) : (H *ᵥ p) ⬝ᵥ r = -a * (p ⬝ᵥ x) := by
    rw [← transpose_work, stationary, dotProduct_smul, smul_eq_mul]
  have energy : v ⬝ᵥ r = (r ⬝ᵥ r) + a * (x ⬝ᵥ x) := by
    have eq := congrArg (fun u => u ⬝ᵥ r) hr
    change r ⬝ᵥ r = (H *ᵥ x + v) ⬝ᵥ r at eq
    rw [add_dotProduct, work] at eq
    linarith only [eq]
  have dual := square_sub (H *ᵥ q + d • v) r d
  have primal := mul_nonneg ha (square_sub q x d)
  have cross : (H *ᵥ q + d • v) ⬝ᵥ r = -a * (q ⬝ᵥ x) + d * (v ⬝ᵥ r) := by
    rw [add_dotProduct, work, smul_dotProduct, smul_eq_mul]
  rw [cross, energy] at dual
  rw [energy]
  linarith only [dual, primal]

/-- The inverse used in the split Gram always solves the unshifted normal equation. -/
private theorem split_normal [DecidableEq G] (H : Matrix G P ℝ) (v : G → ℝ) :
    let w := (1 + H * Hᵀ)⁻¹ *ᵥ v
    w + H *ᵥ (Hᵀ *ᵥ w) = v := by
  have hgram : (H * Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose H
  have hpos : (1 + H * Hᵀ).PosDef := PosDef.one.add_posSemidef hgram
  letI := hpos.isUnit.invertible
  dsimp only
  calc
    _ = (1 + H * Hᵀ) *ᵥ ((1 + H * Hᵀ)⁻¹ *ᵥ v) := by
      rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
    _ = v := by rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]

/-- The shifted response in a downdate direction obeys the tangent bound for the split
margin. The proof tests the shifted energy at the unshifted normal-equation trial. -/
private theorem shifted_response_le [DecidableEq G] (H : Matrix G P ℝ) (v r : G → ℝ)
    (x : P → ℝ) {μ m n : ℝ} (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (hr : r = H *ᵥ x + v) (stationary : Hᵀ *ᵥ r = (-(1 + μ)) • x)
    (budget : v ⬝ᵥ v ≤ n) (loss : v ⬝ᵥ ((1 + H * Hᵀ)⁻¹ *ᵥ v) ≤ m * n) :
    (1 + μ * m) * (v ⬝ᵥ r) ≤ (1 + μ) * m * n := by
  let w := (1 + H * Hᵀ)⁻¹ *ᵥ v
  let p := Hᵀ *ᵥ w
  have normal : w + H *ᵥ p = v := split_normal H v
  have pwork : p ⬝ᵥ p = (v ⬝ᵥ w) - (w ⬝ᵥ w) := by
    have eq := congrArg (fun u => u ⬝ᵥ w) normal
    change (w + H *ᵥ p) ⬝ᵥ w = v ⬝ᵥ w at eq
    rw [add_dotProduct, ← transpose_work H p w] at eq
    change (w ⬝ᵥ w) + (p ⬝ᵥ p) = v ⬝ᵥ w at eq
    linarith only [eq]
  have trial : H *ᵥ (-p) + (1 + μ * m) • v = w + (μ * m) • v := by
    rw [mulVec_neg, add_smul, one_smul, ← normal]
    abel
  have bound := least_squares_comparison H v r x (1 + μ) (by linarith) hr stationary
    (1 + μ * m) (-p)
  rw [trial, square_add, neg_dotProduct_neg, pwork] at bound
  have tangent := mul_nonneg hμ (square_sub w v m)
  rw [dotProduct_comm w v] at tangent
  change v ⬝ᵥ w ≤ m * n at loss
  have coeff : 0 ≤ 1 + μ := by linarith
  have data := add_le_add (mul_le_mul_of_nonneg_left loss coeff)
    (mul_le_mul_of_nonneg_left budget (mul_nonneg (mul_nonneg coeff hμ) (sq_nonneg m)))
  have hD : 0 < 1 + μ * m := by positivity
  apply le_of_mul_le_mul_left (a := 1 + μ * m) _ hD
  linarith only [bound, tangent, data]

variable [DecidableEq P] [DecidableEq N]

/-- The forward action in addition and downdate coordinates. -/
theorem mixed_action (H : Matrix G P ℝ) (V : Matrix G N ℝ) (x : P → ℝ) (y : N → ℝ) :
    let r := H *ᵥ x + V *ᵥ y
    mixed H V *ᵥ Sum.elim x y = Sum.elim (x + Hᵀ *ᵥ r) (Vᵀ *ᵥ r - y) := by
  dsimp only
  ext i
  cases i <;> simp [mixed, fromBlocks_mulVec, Function.comp_def, add_mulVec, neg_mulVec,
    ← mulVec_mulVec, mulVec_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

omit [Fintype P] [Fintype N] in
theorem mixed_isHermitian (H : Matrix G P ℝ) (V : Matrix G N ℝ) : (mixed H V).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  apply IsSymm.fromBlocks <;> simp [Matrix.IsSymm]

private theorem spectrum_iff_vector {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (eig : ℝ) :
    eig ∈ spectrum ℝ A ↔ ∃ z, z ≠ 0 ∧ A *ᵥ z = eig • z := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨z, hz, hn⟩ := h.exists_hasEigenvector
    exact ⟨z, hn, Module.End.mem_eigenspace_iff.mp hz⟩
  · rintro ⟨z, hn, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := z) ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩

variable [DecidableEq G]

/-- Every positive spectral value is at least one. Every remaining spectral value is
`-μ` with `μ + (1 - γ) μ² ≥ γ`, including the exclusion of zero when `γ > 0`. -/
theorem mixed_spectrum_alternative (H : Matrix G P ℝ) (V : Matrix G N ℝ) {γ eig : ℝ}
    (hγ : γ ≤ 1) (hV : Vᵀ * V ≤ 1) (hS : γ • 1 ≤ 1 - splitLoss H V)
    (hEig : eig ∈ spectrum ℝ (mixed H V)) :
    1 ≤ eig ∨ 0 ≤ -eig ∧ γ ≤ -eig + (1 - γ) * (-eig) ^ 2 := by
  obtain ⟨z, hz, he⟩ := (spectrum_iff_vector _ _).mp hEig
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  let v := V *ᵥ y
  let r := H *ᵥ x + v
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! zero
    apply hz
    funext i
    cases i with
    | inl j => exact congrFun zero.1 j
    | inr j => exact congrFun zero.2 j
  have action := mixed_action H V x y
  change mixed H V *ᵥ Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) =
    Sum.elim (x + Hᵀ *ᵥ r) (Vᵀ *ᵥ r - y) at action
  rw [Sum.elim_comp_inl_inr, he] at action
  have upper : x + Hᵀ *ᵥ r = eig • x := funext fun i => (congrFun action (Sum.inl i)).symm
  have lower : Vᵀ *ᵥ r - y = eig • y := funext fun i => (congrFun action (Sum.inr i)).symm
  have budget : v ⬝ᵥ v ≤ y ⬝ᵥ y := by
    simpa only [← mulVec_mulVec, transpose_work, one_mulVec] using work_mono hV y
  have loss : v ⬝ᵥ ((1 + H * Hᵀ)⁻¹ *ᵥ v) ≤ (1 - γ) * (y ⬝ᵥ y) := by
    have h := work_mono hS y
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec,
      dotProduct_sub, splitLoss, ← mulVec_mulVec, transpose_work] at h
    dsimp only [v]
    linarith only [h]
  have xwork := congrArg (fun u => x ⬝ᵥ u) upper
  change x ⬝ᵥ (x + Hᵀ *ᵥ r) = x ⬝ᵥ (eig • x) at xwork
  rw [dotProduct_add, transpose_work, dotProduct_smul, smul_eq_mul] at xwork
  have ywork : v ⬝ᵥ r = (1 + eig) * (y ⬝ᵥ y) := by
    have h := congrArg (fun u => y ⬝ᵥ u) lower
    change y ⬝ᵥ (Vᵀ *ᵥ r - y) = y ⬝ᵥ (eig • y) at h
    rw [dotProduct_sub, transpose_work, dotProduct_smul, smul_eq_mul] at h
    change (v ⬝ᵥ r) - (y ⬝ᵥ y) = eig * (y ⬝ᵥ y) at h
    linarith only [h]
  have balance : (1 - eig) * (x ⬝ᵥ x) + (H *ᵥ x) ⬝ᵥ (H *ᵥ x) +
      eig * (y ⬝ᵥ y) + ((y ⬝ᵥ y) - (v ⬝ᵥ v)) = 0 := by
    have xw := xwork
    have yw := ywork
    simp only [r, dotProduct_add, dotProduct_comm v (H *ᵥ x)] at xw yw
    linarith only [xw, yw]
  by_cases hp : 0 < eig
  · left
    by_contra! small
    rcases hxy with hx | hy
    · linarith only [balance, mul_pos (sub_pos.mpr small) (normSq_pos hx),
        mul_nonneg hp.le (normSq_nonneg y), normSq_nonneg (H *ᵥ x), budget]
    · linarith only [balance, mul_nonneg (sub_nonneg.mpr small.le) (normSq_nonneg x),
        mul_pos hp (normSq_pos hy), normSq_nonneg (H *ᵥ x), budget]
  · have hn : 0 ≤ -eig := neg_nonneg.mpr (le_of_not_gt hp)
    have hy : y ≠ 0 := by
      intro hy
      have hx := hxy.resolve_right (not_ne_iff.mpr hy)
      have hv : v = 0 := by simp [v, hy]
      simp only [hy, hv, dotProduct_zero, mul_zero] at balance
      linarith only [balance, mul_pos (by linarith only [hn] : 0 < 1 - eig) (normSq_pos hx),
        normSq_nonneg (H *ᵥ x)]
    have stationary : Hᵀ *ᵥ r = (-(1 + -eig)) • x := by
      rw [show -(1 + -eig) = eig - 1 by ring, sub_smul, one_smul]
      exact eq_sub_of_add_eq (by simpa only [add_comm] using upper)
    have bound := shifted_response_le H v r x hn (sub_nonneg.mpr hγ) rfl stationary budget loss
    rw [ywork] at bound
    refine Or.inr ⟨hn, le_of_mul_le_mul_right (a := y ⬝ᵥ y) ?_ (normSq_pos hy)⟩
    linarith only [bound]

/-- The rational scalar check gives a lower bound on the absolute value of every spectral
value of the finite mixed matrix. -/
theorem mixed_spectrum_gap (H : Matrix G P ℝ) (V : Matrix G N ℝ) {γ t eig : ℝ}
    (hγ : γ ≤ 1) (hV : Vᵀ * V ≤ 1) (hS : γ • 1 ≤ 1 - splitLoss H V)
    (check : t + (1 - γ) * t ^ 2 ≤ γ)
    (hEig : eig ∈ spectrum ℝ (mixed H V)) : t ≤ |eig| := by
  have hm := sub_nonneg.mpr hγ
  rcases mixed_spectrum_alternative H V hγ hV hS hEig with h | ⟨hn, h⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith only [check, mul_nonneg hm (sq_nonneg t), hγ, h]
  · rw [abs_of_nonpos (by linarith)]
    by_contra! small
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn small.le 2) hm
    linarith only [check, h, small, hsq]

/-- Parseval transfers a real symmetric matrix's spectral gap to the Euclidean norm. -/
private theorem norm_bound_of_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (gap : ∀ u ∈ spectrum ℝ A, t ≤ |u|) (z : EuclideanSpace ℝ I) :
    t * ‖z‖ ≤ ‖A.toEuclideanLin z‖ := by
  let b := hA.eigenvectorBasis
  have eigen (i : I) : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
    ext j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have coordinate (i : I) :
      ⟪b i, A.toEuclideanLin z⟫ = hA.eigenvalues i * ⟪b i, z⟫ := by
    rw [← isSymmetric_toEuclideanLin_iff.mpr hA (b i) z, eigen, real_inner_smul_left]
  apply (sq_le_sq₀ (mul_nonneg ht (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, ← b.sum_sq_inner_right z, Finset.mul_sum,
    ← b.sum_sq_inner_right (A.toEuclideanLin z)]
  apply Finset.sum_le_sum
  intro i _
  rw [coordinate, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ ht (gap _ (hA.eigenvalues_mem_spectrum_real i)) 2

/-- The square-root-free certificate for the smallest singular value of the mixed system.
The norm is the ordinary finite-dimensional Euclidean norm, and empty index types are allowed. -/
theorem mixed_norm_lower (H : Matrix G P ℝ) (V : Matrix G N ℝ) {γ t : ℝ}
    (hγ : γ ≤ 1) (hV : Vᵀ * V ≤ 1) (hS : γ • 1 ≤ 1 - splitLoss H V)
    (ht : 0 ≤ t) (check : t + (1 - γ) * t ^ 2 ≤ γ) (z : EuclideanSpace ℝ (P ⊕ N)) :
    t * ‖z‖ ≤ ‖(mixed H V).toEuclideanLin z‖ :=
  norm_bound_of_spectrum _ (mixed_isHermitian H V) ht
    (fun _ => mixed_spectrum_gap H V hγ hV hS check) z

/-- The positive root of the rational margin test, in a form also defined at `γ = 1`. -/
noncomputable def beta (γ : ℝ) : ℝ :=
  2 * γ / (1 + Real.sqrt (1 + 4 * γ * (1 - γ)))

/-- The sharp root passes the scalar check with equality. Its ratio to the split margin
is uniformly at least `2 / (1 + √2)`. -/
theorem beta_certificate {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    0 ≤ beta γ ∧ beta γ + (1 - γ) * (beta γ) ^ 2 = γ ∧
      2 * γ / (1 + Real.sqrt 2) ≤ beta γ := by
  let d := Real.sqrt (1 + 4 * γ * (1 - γ))
  have hm := sub_nonneg.mpr h1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have denom : 0 < 1 + d := by linarith
  have square : d ^ 2 = 1 + 4 * γ * (1 - γ) :=
    Real.sq_sqrt (by positivity)
  change 0 ≤ 2 * γ / (1 + d) ∧
    2 * γ / (1 + d) + (1 - γ) * (2 * γ / (1 + d)) ^ 2 = γ ∧
    2 * γ / (1 + Real.sqrt 2) ≤ 2 * γ / (1 + d)
  refine ⟨div_nonneg (by positivity) denom.le, ?_, ?_⟩
  · field_simp [denom.ne']
    linear_combination -γ * square
  · have cap : d ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (2 * γ - 1)])
    exact div_le_div_of_nonneg_left (by positivity) denom (by linarith only [cap])

/-- The closed-form margin of Theorem 2 for every finite Euclidean input vector. -/
theorem mixed_norm_beta (H : Matrix G P ℝ) (V : Matrix G N ℝ) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hV : Vᵀ * V ≤ 1) (hS : γ • 1 ≤ 1 - splitLoss H V)
    (z : EuclideanSpace ℝ (P ⊕ N)) : beta γ * ‖z‖ ≤ ‖(mixed H V).toEuclideanLin z‖ :=
  mixed_norm_lower H V h1 hV hS (beta_certificate h0 h1).1 (beta_certificate h0 h1).2.1.le z

/-- Ground one vertex of two equally oriented parallel edges. Both remaining incidence
entries are one. The conductances are in downdate, addition order. -/
def parallelLaplacian (down up : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  let B : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1
  B * diagonal ![down, up] * Bᵀ

private theorem parallel_laplacian_eq (down up : ℝ) :
    parallelLaplacian down up = (down + up) • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [parallelLaplacian, Matrix.mul_apply, Fin.sum_univ_two]

/-- Grounded matrix binding for the sharpness controls. The old Laplacian is the
identity. The squared normalized edit lengths are the two displayed conductance
differences, and the strengthened and new Laplacians give the exact split ratio. -/
theorem parallel_material_binding {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε' : 2 * ε < 1) :
    0 < 1 - ε ∧ 0 < ε + a ∧ 0 < (1 - ε) - ε ∧
      (ε + a) - ε = a ∧ (1 - ε) - ε = 1 - 2 * ε ∧
      parallelLaplacian (1 - ε) ε = 1 ∧
      parallelLaplacian (1 - ε) (ε + a) = (1 + a) • 1 ∧
      parallelLaplacian ε (ε + a) = (a + 2 * ε) • 1 := by
  simp only [parallel_laplacian_eq]
  refine ⟨by linarith, by linarith, by linarith, by ring, by ring, ?_, ?_, ?_⟩
  · rw [sub_add_cancel, one_smul]
  · rw [show 1 - ε + (ε + a) = 1 + a by ring]
  · rw [show ε + (ε + a) = a + 2 * ε by ring]

private abbrev Scalar := Matrix (Fin 1) (Fin 1) ℝ

private theorem parallel_gram (v : ℝ) :
    (v • (1 : Scalar))ᵀ * (v • 1) = v ^ 2 • 1 := by
  rw [transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_smul, pow_two]

private theorem parallel_split (h v : ℝ) :
    1 - splitLoss (h • (1 : Scalar)) (v • (1 : Scalar)) = (1 - v ^ 2 / (1 + h ^ 2)) • 1 := by
  have hp : 0 < 1 + h ^ 2 := by positivity
  have base : (1 : Scalar) + (h • (1 : Scalar)) * (h • (1 : Scalar))ᵀ =
      (1 + h ^ 2) • (1 : Scalar) := by
    rw [transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_smul, add_smul, one_smul, pow_two]
  have inv : ((1 + h ^ 2) • (1 : Scalar))⁻¹ = (1 + h ^ 2)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [splitLoss, base, inv]
  simp only [transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_smul]
  calc
    _ = (1 - v * (1 + h ^ 2)⁻¹ * v) • (1 : Scalar) := by rw [sub_smul, one_smul]
    _ = _ := by rw [div_eq_mul_inv]; congr 1; ring

/-- In a one-mode two-parallel-edge network, old conductances `5/8, 3/8` become
`3/8, 11/8`. Thus `H=1`, `V=1/2`, and the exact strengthened split margin is `7/8`.
The checker's trial `(-1/4,1)` shows directly that this margin overstates the mixed gap. -/
theorem parallel_edges_split_overstates :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V := (1/2 : ℝ) • H
    Vᵀ * V ≤ 1 ∧ (1 - splitLoss H V) = (7/8 : ℝ) • 1 ∧
      ∃ z : Fin 1 ⊕ Fin 1 → ℝ,
        ((mixed H V *ᵥ z) ⬝ᵥ (mixed H V *ᵥ z)) < (7/8 : ℝ) ^ 2 * (z ⬝ᵥ z) := by
  dsimp only
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hI : 0 ≤ I := PosSemidef.one.nonneg
  constructor
  · rw [parallel_gram]
    calc
      _ ≤ (1 : ℝ) • I := smul_le_smul_of_nonneg_right (by norm_num) hI
      _ = _ := one_smul _ _
  constructor
  · have split := parallel_split 1 (1/2)
    norm_num at split
    exact split
  · let x : Fin 1 → ℝ := fun _ => -1/4
    let y : Fin 1 → ℝ := fun _ => 1
    refine ⟨Sum.elim x y, ?_⟩
    have action : mixed I ((1/2 : ℝ) • I) *ᵥ Sum.elim x y =
        Sum.elim (fun _ => 0) (fun _ => -7/8) := by
      rw [mixed_action]
      funext i
      cases i <;> norm_num [x, y, I, smul_mulVec, transpose_smul]
    change ((mixed I _ *ᵥ Sum.elim x y) ⬝ᵥ (mixed I _ *ᵥ Sum.elim x y)) < _
    rw [action, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    norm_num [x, y, dotProduct, Fin.sum_univ_one]

/-- The magnitude of the negative eigenvalue for two parallel edges with old conductances
`1-ε, ε`, a decrease of `1-2ε` on the first edge and an increase of `a` on the second. -/
noncomputable def parallelMagnitude (a ε : ℝ) : ℝ :=
  (Real.sqrt ((a + 1 - 2 * ε) ^ 2 + 4 * (a + 2 * ε)) - (a + 1 - 2 * ε)) / 2

private theorem parallel_root {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hε' : 2 * ε ≤ 1) :
    0 < parallelMagnitude a ε ∧
      (parallelMagnitude a ε) ^ 2 + (a + 1 - 2 * ε) * parallelMagnitude a ε = a + 2 * ε := by
  let b := a + 1 - 2 * ε
  let c := a + 2 * ε
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hc : 0 < c := by dsimp only [c]; linarith
  have hs := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + 4 * c)
  have big : b < Real.sqrt (b ^ 2 + 4 * c) :=
    (Real.lt_sqrt hb).mpr (by linarith only [hc])
  change 0 < (Real.sqrt (b ^ 2 + 4 * c) - b) / 2 ∧
    ((Real.sqrt (b ^ 2 + 4 * c) - b) / 2) ^ 2 + b * ((Real.sqrt (b ^ 2 + 4 * c) - b) / 2) = c
  exact ⟨by linarith only [big], by linear_combination hs / 4⟩

private theorem parallel_eigenvalue (h v μ : ℝ) (hn : 0 ≤ μ)
    (poly : μ ^ 2 + (h ^ 2 + v ^ 2) * μ + v ^ 2 - 1 - h ^ 2 = 0) :
    -μ ∈ spectrum ℝ (mixed (h • (1 : Scalar)) (v • (1 : Scalar))) := by
  let x : Fin 1 → ℝ := fun _ => -(h * v)
  let y : Fin 1 → ℝ := fun _ => 1 + h ^ 2 + μ
  apply (spectrum_iff_vector _ _).mpr
  refine ⟨Sum.elim x y, ?_, ?_⟩
  · intro zero
    have hy : 1 + h ^ 2 + μ = 0 := congrFun zero (Sum.inr 0)
    linarith only [hy, hn, sq_nonneg h]
  · rw [mixed_action]
    funext i
    cases i <;> simp [x, y, smul_mulVec, transpose_smul]
    · ring
    · linear_combination poly

/-- The parallel-edge matrices have the displayed exact split margin and negative
eigenvalue for every `a > 0` and `0 ≤ 2 ε ≤ 1`. Strictly positive `ε < 1/2` gives
positive old and new conductances and a genuine downdate. -/
theorem parallel_edges_spectrum {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hε' : 2 * ε ≤ 1) :
    let H := Real.sqrt a • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let V := Real.sqrt (1 - 2 * ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Vᵀ * V ≤ 1 ∧ 1 - splitLoss H V = ((a + 2 * ε) / (1 + a)) • 1 ∧
      0 < parallelMagnitude a ε ∧ -parallelMagnitude a ε ∈ spectrum ℝ (mixed H V) := by
  dsimp only
  have hs := Real.sq_sqrt ha.le
  have vs := Real.sq_sqrt (sub_nonneg.mpr hε')
  obtain ⟨hm, root⟩ := parallel_root ha hε hε'
  refine ⟨?_, ?_, hm, ?_⟩
  · rw [parallel_gram, vs]
    calc
      _ ≤ (1 : ℝ) • (1 : Scalar) := smul_le_smul_of_nonneg_right (by linarith) PosSemidef.one.nonneg
      _ = _ := one_smul _ _
  · rw [parallel_split, hs, vs]
    congr 1
    field_simp [show 1 + a ≠ 0 by positivity]
    ring
  · apply parallel_eigenvalue _ _ _ hm.le
    rw [hs, vs]
    linarith only [root]

private theorem parallel_zero {a : ℝ} (ha : 0 < a) :
    parallelMagnitude a 0 = beta (a / (1 + a)) := by
  let γ := a / (1 + a)
  have hd : 0 < 1 + a := by linarith
  have h0 : 0 ≤ γ := div_nonneg ha.le hd.le
  have h1 : γ ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  obtain ⟨hμ, root⟩ := parallel_root ha (ε := 0) (by norm_num) (by norm_num)
  simp only [mul_zero, sub_zero, add_zero] at root
  have sharp : parallelMagnitude a 0 + (1 - γ) * (parallelMagnitude a 0) ^ 2 = γ := by
    dsimp only [γ]
    field_simp [hd.ne']
    linarith only [root]
  obtain ⟨hb, cert, _⟩ := beta_certificate h0 h1
  have hm := sub_nonneg.mpr h1
  change parallelMagnitude a 0 = beta γ
  rcases lt_trichotomy (parallelMagnitude a 0) (beta γ) with lt | eq | gt
  · have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le lt.le 2) hm
    linarith only [lt, sq, sharp, cert]
  · exact eq
  · have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb gt.le 2) hm
    linarith only [gt, sq, sharp, cert]

/-- Sharpness as a limit through positive new conductances. For every fixed addition
`a > 0`, the split margin tends to `a/(1+a)` and the negative eigenvalue magnitude tends
to precisely the certified root for this margin. -/
theorem parallel_edges_sharp_limit {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ => (a + 2 * ε) / (1 + a)) (𝓝[>] 0) (𝓝 (a / (1 + a))) ∧
      Filter.Tendsto (parallelMagnitude a) (𝓝[>] 0) (𝓝 (beta (a / (1 + a)))) := by
  have limit : Continuous (fun ε : ℝ => (a + 2 * ε) / (1 + a)) := by fun_prop
  have roots : Continuous (parallelMagnitude a) := by unfold parallelMagnitude; fun_prop
  constructor
  · simpa only [mul_zero, add_zero] using
      (limit.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · rw [← parallel_zero ha]
    exact (roots.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Each strictly interior margin occurs in the sharp parallel-edge limiting family. -/
theorem parallel_edges_sharp_at_margin {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ a : ℝ, 0 < a ∧
      Filter.Tendsto (fun ε : ℝ => (a + 2 * ε) / (1 + a)) (𝓝[>] 0) (𝓝 γ) ∧
      Filter.Tendsto (parallelMagnitude a) (𝓝[>] 0) (𝓝 (beta γ)) := by
  let a := γ / (1 - γ)
  have hd := sub_pos.mpr h1
  have ha : 0 < a := div_pos h0 hd
  have rep : a / (1 + a) = γ := by
    apply (div_eq_iff (by positivity : 1 + a ≠ 0)).mpr
    dsimp only [a]
    field_simp [hd.ne']
    ring
  refine ⟨a, ha, ?_⟩
  simpa only [rep] using parallel_edges_sharp_limit ha

/-- A unit addition attains the limiting universal ratio `2/(1+√2)` at split margin `1/2`. -/
theorem parallel_edges_uniform_ratio :
    Filter.Tendsto (fun ε : ℝ => parallelMagnitude 1 ε / (1/2 + ε)) (𝓝[>] 0)
      (𝓝 (2 / (1 + Real.sqrt 2))) := by
  have hc : ContinuousAt (fun ε : ℝ => parallelMagnitude 1 ε / (1/2 + ε)) 0 := by
    unfold parallelMagnitude
    fun_prop (disch := norm_num)
  have atZero : parallelMagnitude 1 0 / (1/2 + 0) = 2 / (1 + Real.sqrt 2) := by
    rw [parallel_zero (by norm_num)]
    norm_num [beta]
    ring
  rw [← atZero]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

section GroundedSolve

open ConductanceUpdateAlgebra

variable {vertex energy plus minus : Type*}

/-- Signed net conductance increments on the ordered set of edits. The input gives
absolute magnitudes. An addition is on the left and a downdate is on the right. -/
def signedIncrements [DecidableEq plus] [DecidableEq minus] (d : plus ⊕ minus → ℝ) :
    Matrix (plus ⊕ minus) (plus ⊕ minus) ℝ :=
  diagonal (Sum.elim (fun i => d (.inl i)) (fun j => -d (.inr j)))

/-- The diagonal change of edit coordinates `M = diag(sqrt |δ|)`. -/
noncomputable def editScale {ι : Type*} [DecidableEq ι] (d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => Real.sqrt (d i))

/-- Each normalized column is the old inverse factor applied to the corresponding
grounded incidence column, scaled by the square root of its edit magnitude. -/
noncomputable def normalizedEditColumns {ι : Type*} [Fintype vertex] [Fintype ι] [DecidableEq ι]
    (W : Matrix energy vertex ℝ) (U : Matrix vertex ι ℝ) (d : ι → ℝ) : Matrix energy ι ℝ :=
  W * U * editScale d

private theorem diagonal_right_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    diagonal f * diagonal (fun i => (f i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hf i))

private theorem editScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : editScale d * (editScale d)⁻¹ = 1 := by
  have inv := diagonal_right_inverse (fun i => Real.sqrt (d i)) (fun i => (Real.sqrt_pos.mpr (hd i)).ne')
  simpa only [editScale, inv_eq_right_inv inv] using inv

variable [Fintype plus] [Fintype minus] [DecidableEq plus] [DecidableEq minus]

private theorem scaled_increment_inverse (d : plus ⊕ minus → ℝ) (hd : ∀ i, 0 < d i) :
    editScale d * (signedIncrements d)⁻¹ * editScale d =
      diagonal (Sum.elim (fun _ : plus => (1 : ℝ)) (fun _ : minus => -1)) := by
  let δ := Sum.elim (fun i : plus => d (.inl i)) (fun j : minus => -d (.inr j))
  have nonzero (i) : δ i ≠ 0 := by
    cases i with
    | inl j => exact (hd (.inl j)).ne'
    | inr j => exact neg_ne_zero.mpr (hd (.inr j)).ne'
  have inv : (signedIncrements d)⁻¹ = diagonal (fun i => (δ i)⁻¹) :=
    inv_eq_right_inv (diagonal_right_inverse δ nonzero)
  rw [inv, editScale, diagonal_mul_diagonal, diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  cases i with
  | inl p =>
    change Real.sqrt (d (.inl p)) * (d (.inl p))⁻¹ * Real.sqrt (d (.inl p)) = 1
    rw [mul_right_comm, Real.mul_self_sqrt (hd _).le, mul_inv_cancel₀ (hd _).ne']
  | inr n =>
    change Real.sqrt (d (.inr n)) * (-d (.inr n))⁻¹ * Real.sqrt (d (.inr n)) = -1
    rw [mul_right_comm, Real.mul_self_sqrt (hd _).le, inv_neg, mul_neg, mul_inv_cancel₀ (hd _).ne']

variable [Fintype energy]

omit [Fintype plus] [Fintype minus] in
private theorem mixed_of_columns (C : Matrix energy (plus ⊕ minus) ℝ) :
    mixed (C.submatrix id Sum.inl) (C.submatrix id Sum.inr) =
      diagonal (Sum.elim (fun _ : plus => (1 : ℝ)) (fun _ : minus => -1)) + Cᵀ * C := by
  ext i j
  cases i <;> cases j <;>
    simp [mixed, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, sub_eq_add_neg, add_comm]
  split <;> simp_all

variable [Fintype vertex] [DecidableEq vertex]

/-- A positive-definite grounded operator supplies a square Gram factor for its inverse. -/
theorem exists_old_inverse_factor {A : Matrix vertex vertex ℝ} (hA : A.PosDef) :
    ∃ W : Matrix vertex vertex ℝ, Wᵀ * W = A⁻¹ := by
  obtain ⟨W, fact⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.inv.posSemidef.nonneg
  exact ⟨W, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using fact.symm⟩

/-- Congruence between the normalized mixed matrix and the scaled signed-update matrix.
The two blocks are columns of the same grounded `W U M` in the given edit order.
The witness `Wᵀ W = A⁻¹` admits a rectangular factor in arbitrary energy coordinates. -/
theorem mixed_eq_smallMatrix_congruence (A : Matrix vertex vertex ℝ)
    (U : Matrix vertex (plus ⊕ minus) ℝ) (W : Matrix energy vertex ℝ)
    (d : plus ⊕ minus → ℝ) (hd : ∀ i, 0 < d i) (factor : Wᵀ * W = A⁻¹) :
    let C := normalizedEditColumns W U d
    mixed (C.submatrix id Sum.inl) (C.submatrix id Sum.inr) =
      editScale d * smallMatrix A U (signedIncrements d) * editScale d := by
  dsimp only
  rw [mixed_of_columns, smallMatrix, Matrix.mul_add, Matrix.add_mul, scaled_increment_inverse d hd]
  congr 1
  simp only [normalizedEditColumns, transpose_mul, editScale, diagonal_transpose,
    transfer, ← factor, Matrix.mul_assoc]

/-- Residual identity for the original solve `K y = v`. The scaled error is
`M⁻¹ (y-h)` and the scaled residual is `M (v-K h)`. -/
theorem scaled_smallMatrix_residual (A : Matrix vertex vertex ℝ)
    (U : Matrix vertex (plus ⊕ minus) ℝ) (W : Matrix energy vertex ℝ)
    (d : plus ⊕ minus → ℝ) (hd : ∀ i, 0 < d i) (factor : Wᵀ * W = A⁻¹)
    {v y : plus ⊕ minus → ℝ} (h : plus ⊕ minus → ℝ)
    (solve : smallMatrix A U (signedIncrements d) *ᵥ y = v) :
    let C := normalizedEditColumns W U d
    mixed (C.submatrix id Sum.inl) (C.submatrix id Sum.inr) *ᵥ
      ((editScale d)⁻¹ *ᵥ (y - h)) = editScale d *ᵥ (v - smallMatrix A U (signedIncrements d) *ᵥ h) := by
  dsimp only
  rw [mixed_eq_smallMatrix_congruence A U W d hd factor]
  let M := editScale d
  let K := smallMatrix A U (signedIncrements d)
  calc
    _ = M *ᵥ (K *ᵥ ((M * M⁻¹) *ᵥ (y - h))) := by simp only [M, K, ← mulVec_mulVec]
    _ = _ := by rw [show M * M⁻¹ = 1 from editScale_cancel d hd, one_mulVec, mulVec_sub, solve]

/-- Theorem 2 bounds the error in the original edit correction from a trial's residual,
with separate scaling on the error and residual. Both norms are Euclidean. -/
theorem smallMatrix_scaled_error_bound [DecidableEq energy] (A : Matrix vertex vertex ℝ)
    (U : Matrix vertex (plus ⊕ minus) ℝ) (W : Matrix energy vertex ℝ)
    (d : plus ⊕ minus → ℝ) (hd : ∀ i, 0 < d i) (factor : Wᵀ * W = A⁻¹)
    {v y : plus ⊕ minus → ℝ} (h : plus ⊕ minus → ℝ)
    (solve : smallMatrix A U (signedIncrements d) *ᵥ y = v)
    {γ t : ℝ} (hγ : γ ≤ 1) (ht : 0 ≤ t) (check : t + (1 - γ) * t ^ 2 ≤ γ) :
    let C := normalizedEditColumns W U d
    let H := C.submatrix id Sum.inl
    let V := C.submatrix id Sum.inr
    Vᵀ * V ≤ 1 → γ • 1 ≤ 1 - splitLoss H V →
      t * ‖WithLp.toLp 2 ((editScale d)⁻¹ *ᵥ (y - h))‖ ≤
        ‖WithLp.toLp 2 (editScale d *ᵥ (v - smallMatrix A U (signedIncrements d) *ᵥ h))‖ := by
  dsimp only
  intro budget margin
  rw [← scaled_smallMatrix_residual A U W d hd factor h solve]
  exact mixed_norm_lower _ _ hγ budget margin ht check _

/-- With one addition of size 100, old coefficient 100 and unit incidence,
the original coefficient is `1/50` while the scaled mixed coefficient is `2`. -/
theorem single_addition_100 :
    let U := (1 : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) ℝ)
    let d := fun _ : Fin 1 ⊕ Fin 0 => (100 : ℝ)
    let A := (100 : ℝ) • U
    let W := (1/10 : ℝ) • U
    let C := normalizedEditColumns W U d
    smallMatrix A U (signedIncrements d) = (1/50 : ℝ) • 1 ∧
      mixed (C.submatrix id Sum.inl) (C.submatrix id Sum.inr) = (2 : ℝ) • 1 := by
  intro U d A W C
  have positive (e) : 0 < d e := by norm_num [d]
  have signed : signedIncrements d = A := by
    rw [signedIncrements, show A = (100 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) ℝ) from rfl,
      smul_one_eq_diagonal]
    apply congrArg diagonal
    funext e
    cases e with
    | inl _ => rfl
    | inr e => exact e.elim0
  have inverse : A⁻¹ = (1/100 : ℝ) • U := by
    apply Matrix.inv_eq_left_inv
    simp only [A, U, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have factor : Wᵀ * W = A⁻¹ := by
    rw [inverse]
    simp only [W, U, transpose_smul, transpose_one, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have scale : editScale d = (10 : ℝ) • U := by
    dsimp only [editScale, d, U]
    rw [smul_one_eq_diagonal, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have small : smallMatrix A U (signedIncrements d) = (1/50 : ℝ) • U := by
    rw [signed, smallMatrix, transfer, inverse]
    simp only [U, transpose_one, one_mul, mul_one, ← add_smul]
    norm_num
  refine ⟨small, ?_⟩
  change mixed ((normalizedEditColumns W U d).submatrix id Sum.inl) _ = _
  rw [mixed_eq_smallMatrix_congruence A U W d positive factor, small, scale]
  simp only [U, smul_mul_assoc, one_mul, smul_smul]
  norm_num

end GroundedSolve

/-- info: 'Mhd.ConductanceUpdateConditioning.exists_old_inverse_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_old_inverse_factor

/-- info: 'Mhd.ConductanceUpdateConditioning.mixed_eq_smallMatrix_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_eq_smallMatrix_congruence

/-- info: 'Mhd.ConductanceUpdateConditioning.scaled_smallMatrix_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_smallMatrix_residual

/-- info: 'Mhd.ConductanceUpdateConditioning.smallMatrix_scaled_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallMatrix_scaled_error_bound

/-- info: 'Mhd.ConductanceUpdateConditioning.single_addition_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_addition_100

/-- info: 'Mhd.ConductanceUpdateConditioning.mixed_norm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_norm_lower

/-- info: 'Mhd.ConductanceUpdateConditioning.mixed_norm_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_norm_beta

/-- info: 'Mhd.ConductanceUpdateConditioning.parallel_edges_split_overstates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallel_edges_split_overstates

/-- info: 'Mhd.ConductanceUpdateConditioning.parallel_edges_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallel_edges_spectrum

/-- info: 'Mhd.ConductanceUpdateConditioning.parallel_edges_sharp_at_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallel_edges_sharp_at_margin

/-- info: 'Mhd.ConductanceUpdateConditioning.parallel_edges_uniform_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parallel_edges_uniform_ratio

end Mhd.ConductanceUpdateConditioning
