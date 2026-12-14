import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Logic.Equiv.Fin.Basic
import Navier.RegisteredSchur.ScalarSchur
import Navier.RegisteredSchur.TraceSchur

/-! The registered bubble and edge gradients determine one scalar Gram. The
checked coupling solve identifies its Schur energy with the norm of the gradient
after subtracting the bubble correction. The trace floor then applies to its
actual edge coefficient vector. -/

namespace Navier.RegisteredSchur.SchurRealization

set_option autoImplicit false
set_option warningAsError true
open Matrix
open scoped BigOperators RealInnerProductSpace

noncomputable section

section Gradients

variable {b e i j H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Synthesize a field from the complete coefficient vector in the given family. -/
def gradientSum [Fintype i] (family : i → H) (v : i → ℝ) : H :=
  ∑ a, v a • family a

/-- Pair two families in the same physical inner product. -/
def crossGram (left : i → H) (right : j → H) : Matrix i j ℝ :=
  Matrix.of fun a b => ⟪left a, right b⟫

theorem jointGram_eq_gram (bubble : b → H) (edge : e → H) :
    ScalarSchur.gram (Matrix.gram ℝ bubble) (crossGram bubble edge) (Matrix.gram ℝ edge) =
      Matrix.gram ℝ (Sum.elim bubble edge) := by
  ext (a | a) (c | c) <;> simp [ScalarSchur.gram, crossGram, real_inner_comm]

private theorem crossGram_transpose (left : i → H) (right : j → H) :
    (crossGram left right)ᵀ = crossGram right left := by
  ext a b
  exact real_inner_comm _ _

private theorem crossGram_mulVec_apply [Fintype j]
    (left : i → H) (right : j → H) (v : j → ℝ) (a : i) :
    (crossGram left right *ᵥ v) a = ⟪left a, gradientSum right v⟫ := by
  simp only [Matrix.mulVec, dotProduct, crossGram, Matrix.of_apply, gradientSum,
    inner_sum, real_inner_smul_right, mul_comm]

variable [Fintype b] [Fintype e]

/-- The Schur block for the registered gradients and supplied coupling coefficients. -/
def gradientSchur (bubble : b → H) (edge : e → H) (X : Matrix b e ℝ) : Matrix e e ℝ :=
  ScalarSchur.schur (Matrix.gram ℝ edge) (crossGram bubble edge) X

/-- Subtract the bubble gradient with coefficients computed by the shared solve. -/
def residualGradient (bubble : b → H) (edge : e → H) (X : Matrix b e ℝ) (v : e → ℝ) : H :=
  gradientSum edge v - gradientSum bubble (X *ᵥ v)

theorem gradientSchur_mulVec_apply
    (bubble : b → H) (edge : e → H) (X : Matrix b e ℝ) (v : e → ℝ) (a : e) :
    (gradientSchur bubble edge X *ᵥ v) a = ⟪edge a, residualGradient bubble edge X v⟫ := by
  change ((crossGram edge edge - (crossGram bubble edge)ᵀ * X) *ᵥ v) a =
    ⟪edge a, gradientSum edge v - gradientSum bubble (X *ᵥ v)⟫
  rw [Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, crossGram_transpose,
    crossGram_mulVec_apply, crossGram_mulVec_apply, inner_sub_right]

/-- The coupling equation gives orthogonality to every registered bubble combination. -/
theorem residualGradient_orthogonal
    (bubble : b → H) (edge : e → H) {X : Matrix b e ℝ}
    (hX : Matrix.gram ℝ bubble * X = crossGram bubble edge) (v : e → ℝ) (c : b → ℝ) :
    ⟪gradientSum bubble c, residualGradient bubble edge X v⟫ = 0 := by
  have row (a : b) : ⟪bubble a, residualGradient bubble edge X v⟫ = 0 := by
    have h : (crossGram bubble bubble *ᵥ (X *ᵥ v)) a = (crossGram bubble edge *ᵥ v) a := by
      rw [Matrix.mulVec_mulVec]
      exact congrArg (fun M : Matrix b e ℝ => (M *ᵥ v) a) hX
    rw [crossGram_mulVec_apply, crossGram_mulVec_apply] at h
    rw [residualGradient, inner_sub_right, h, sub_self]
  simp only [gradientSum, sum_inner, real_inner_smul_left, row, mul_zero, Finset.sum_const_zero]

/-- The actual scalar Schur quadratic form is the squared norm of the common residualized
gradient. This equality uses only the supplied coupling equation. -/
theorem schurEnergy_eq_residualGradient_sq
    (bubble : b → H) (edge : e → H) {X : Matrix b e ℝ}
    (hX : Matrix.gram ℝ bubble * X = crossGram bubble edge) (v : e → ℝ) :
    v ⬝ᵥ (gradientSchur bubble edge X *ᵥ v) = ‖residualGradient bubble edge X v‖ ^ 2 := by
  let r := residualGradient bubble edge X v
  calc
    _ = ⟪gradientSum edge v, r⟫ := by
      simp only [r, dotProduct, gradientSchur_mulVec_apply, gradientSum, sum_inner,
        real_inner_smul_left]
    _ = ⟪r, r⟫ := by
      change ⟪gradientSum edge v, r⟫ =
        ⟪gradientSum edge v - gradientSum bubble (X *ᵥ v), r⟫
      rw [inner_sub_left, residualGradient_orthogonal bubble edge hX v, sub_zero]
    _ = _ := real_inner_self_eq_norm_sq r

end Gradients

open TraceSchur

/-- The two orders in each pair are indexed by `false` and `true`. The two
auxiliary pairs are in lower, then upper half order. -/
def edgeDataEquiv : EdgeData ≃ (RowIndex → ℝ) where
  toFun := EdgeData.value
  invFun v :=
    ⟨fun a => (v (.inl (a, false)), v (.inl (a, true))),
      (v (.inr (.inl false)), v (.inr (.inl true))),
      ((v (.inr (.inr (false, false))), v (.inr (.inr (false, true)))),
        (v (.inr (.inr (true, false))), v (.inr (.inr (true, true)))))⟩
  left_inv data := by
    cases data
    rfl
  right_inv v := by
    funext a
    rcases a with ⟨a, h⟩ | (h | ⟨upper, h⟩)
    · cases h <;> rfl
    · cases h <;> rfl
    · cases upper <;> cases h <;> rfl

/-- Flatten the edge indices with ordinary pairs first, followed by the coherent
pair and the lower and upper auxiliary pairs. -/
def registeredEdgeOrder : RowIndex ≃ Fin 32 :=
  let ordinary : (Fin 13 × Bool) ≃ Fin 26 :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  let auxiliary : (Bool × Bool) ≃ Fin 4 :=
    (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv
  let hanging : (Bool ⊕ (Bool × Bool)) ≃ Fin 6 :=
    (Equiv.sumCongr finTwoEquiv.symm auxiliary).trans finSumFinEquiv
  (Equiv.sumCongr ordinary hanging).trans finSumFinEquiv

theorem registeredEdgeOrder_ordinary (a : Fin 13) (high : Bool) :
    (registeredEdgeOrder (.inl (a, high))).val = (if high then 1 else 0) + 2 * a.val := by
  cases high <;> rfl

theorem registeredEdgeOrder_coarse (high : Bool) :
    (registeredEdgeOrder (.inr (.inl high))).val = 26 + (if high then 1 else 0) := by
  cases high <;> rfl

theorem registeredEdgeOrder_auxiliary (upper high : Bool) :
    (registeredEdgeOrder (.inr (.inr (upper, high)))).val =
      28 + 2 * (if upper then 1 else 0) + (if high then 1 else 0) := by
  cases upper <;> cases high <;> rfl

theorem rowIndex_card : Fintype.card RowIndex = 32 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr registeredEdgeOrder

theorem edgeSq_eq_dotProduct_values (data : EdgeData) :
    edgeSq data = data.value ⬝ᵥ data.value := by
  have pair (f : Bool → ℝ) (v : Pair) (low : f false = v.1) (high : f true = v.2) :
      (∑ h, f h * f h) = pairSq v := by
    rw [Fintype.sum_bool, high, low, pairSq, pow_two, pow_two, add_comm]
  have ordinary : (∑ (a : Fin 13), ∑ h,
      data.value (.inl (a, h)) * data.value (.inl (a, h))) =
      ∑ a, pairSq (data.ordinary a) :=
    Finset.sum_congr rfl fun a _ => pair _ (data.ordinary a) rfl rfl
  have coarse : (∑ h, data.value (.inr (.inl h)) * data.value (.inr (.inl h))) =
      pairSq data.coarse :=
    pair _ _ rfl rfl
  have auxiliary (upper : Bool) :
      (∑ h, data.value (.inr (.inr (upper, h))) * data.value (.inr (.inr (upper, h)))) =
        pairSq (if upper then data.halves.2 else data.halves.1) :=
    pair _ _ rfl rfl
  unfold edgeSq halvesSq dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ordinary, coarse, Fintype.sum_bool, auxiliary true, auxiliary false]
  simp only [Bool.false_eq_true, if_false, if_true]
  abel

/-- Relabel `EdgeData` by the declared order of the edge matrix columns. -/
def edgeCoefficients {e : Type*} (idx : e ≃ RowIndex) : EdgeData ≃ (e → ℝ) :=
  edgeDataEquiv.trans (Equiv.arrowCongr idx.symm (Equiv.refl ℝ))

@[simp]
theorem edgeCoefficients_apply {e : Type*} (idx : e ≃ RowIndex) (data : EdgeData) (a : e) :
    edgeCoefficients idx data a = data.value (idx a) := rfl

theorem edgeSq_eq_dotProduct_edgeCoefficients {e : Type*} [Fintype e]
    (idx : e ≃ RowIndex) (data : EdgeData) :
    edgeSq data = edgeCoefficients idx data ⬝ᵥ edgeCoefficients idx data := by
  rw [edgeSq_eq_dotProduct_values]
  exact (idx.sum_comp fun a => data.value a * data.value a).symm

section Floor

variable {b e H : Type*} [Fintype b] [Fintype e]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A checked recovery inequality for the measured curl work gives a Schur floor. The
constant counts the rows because the norm bound is used separately for each curl. -/
theorem schur_floor_of_recovered_rows {r : Type*} [Fintype r]
    (bubble : b → H) (edge : e → H) {X : Matrix b e ℝ}
    (hX : Matrix.gram ℝ bubble * X = crossGram bubble edge)
    (curl : r → H) (curl_norm : ∀ i, ‖curl i‖ ^ 2 ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (recovery : ∀ v : e → ℝ, v ⬝ᵥ v ≤
      C * ∑ i, ⟪residualGradient bubble edge X v, curl i⟫ ^ 2) (v : e → ℝ) :
    v ⬝ᵥ v ≤ ((Fintype.card r : ℝ) * C) * (v ⬝ᵥ (gradientSchur bubble edge X *ᵥ v)) := by
  let g := residualGradient bubble edge X v
  have row_bound (i : r) : ⟪g, curl i⟫ ^ 2 ≤ ‖g‖ ^ 2 := by
    calc
      _ ≤ ‖g‖ ^ 2 * ‖curl i‖ ^ 2 := by
        simpa only [pow_two, real_inner_self_eq_norm_sq] using
          real_inner_mul_inner_self_le g (curl i)
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (curl_norm i) (sq_nonneg ‖g‖)
  calc
    _ ≤ C * ∑ i, ⟪g, curl i⟫ ^ 2 := recovery v
    _ ≤ C * ∑ _i : r, ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => row_bound i) hC
    _ = _ := by
      rw [schurEnergy_eq_residualGradient_sq bubble edge hX v]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change C * ((Fintype.card r : ℝ) * ‖g‖ ^ 2) = (Fintype.card r * C) * ‖g‖ ^ 2
      rw [← mul_assoc, mul_comm C (Fintype.card r : ℝ)]

/-- A registered gradient floor for every bubble correction pays the Schur floor. -/
theorem schur_floor_of_gradient_bound (idx : e ≃ RowIndex)
    (bubble : b → H) (edge : e → H) {X : Matrix b e ℝ}
    (hX : Matrix.gram ℝ bubble * X = crossGram bubble edge) {K : ℝ}
    (bound : ∀ (data : EdgeData) (c : b → ℝ),
      edgeSq data ≤ K * ‖gradientSum edge (edgeCoefficients idx data) - gradientSum bubble c‖ ^ 2)
    (v : e → ℝ) : v ⬝ᵥ v ≤ K * (v ⬝ᵥ (gradientSchur bubble edge X *ᵥ v)) := by
  rw [schurEnergy_eq_residualGradient_sq bubble edge hX v]
  simpa only [edgeSq_eq_dotProduct_edgeCoefficients idx, Equiv.apply_symm_apply, residualGradient]
    using bound ((edgeCoefficients idx).symm v) (X *ᵥ v)

end Floor
end
end Navier.RegisteredSchur.SchurRealization

/-- info: 'Navier.RegisteredSchur.SchurRealization.schurEnergy_eq_residualGradient_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.SchurRealization.schurEnergy_eq_residualGradient_sq

/-- info: 'Navier.RegisteredSchur.SchurRealization.schur_floor_of_recovered_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.SchurRealization.schur_floor_of_recovered_rows
