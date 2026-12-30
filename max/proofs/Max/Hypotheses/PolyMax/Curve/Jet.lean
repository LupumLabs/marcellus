import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Interpolating the sum of a family of jets

Choose columns successively, only when needed. If the sum is not matched
through row m by the first m columns, some new column extends the
invertible minor. This includes arbitrary dependencies among the jets.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Matrix Finset

set_option autoImplicit false
noncomputable section

abbrev Jet := ℕ → ℝ → ℝ

variable {ι : Type*} {m : ℕ}

/-- The first m rows of the selected columns. -/
def matrix (f : ι → Jet) (v : Fin m → ι) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r j => f (v j) r.val x

/-- Match one row beyond the square matrix. -/
def Fits (f : ι → Jet) (v : Fin m → ι) (g : Jet) (x : ℝ) : Prop :=
  ∃ c : Fin m → ℝ, ∀ r ≤ m, ∑ j, f (v j) r x * c j = g r x

/-- Append a new column. -/
def extend (v : Fin m → ι) (i : ι) : Fin (m+1) → ι :=
  Fin.snoc v i

@[simp] theorem extend_last (v : Fin m → ι) (i : ι) :
    extend v i (Fin.last m) = i := Fin.snoc_last ..

@[simp] theorem extend_cast (v : Fin m → ι) (i : ι) (j : Fin m) :
    extend v i j.castSucc = v j := Fin.snoc_castSucc ..

def total [Fintype ι] (f : ι → Jet) : Jet := fun r x => ∑ i, f i r x

variable {f : ι → Jet} {v : Fin m → ι} {x : ℝ}

theorem injective_matrix (h : (matrix f v x).det ≠ 0) :
    Function.Injective (matrix f v x).mulVec :=
  mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

theorem size_le [Fintype ι] (h : (matrix f v x).det ≠ 0) : m ≤ Fintype.card ι := by
  have inj : Function.Injective v := by
    intro j k eq
    apply (linearIndependent_cols_of_det_ne_zero h).injective
    ext r
    simp [col, matrix, eq]
  simpa using Fintype.card_le_of_injective v inj

theorem zero_coeffs {c : Fin m → ℝ} (h : (matrix f v x).det ≠ 0)
    (eq : ∀ r < m, ∑ j, f (v j) r x * c j = 0) : c = 0 := by
  apply injective_matrix h
  rw [mulVec_zero]
  ext r
  exact eq r.val r.isLt

theorem extend_det {i : ι} (h : (matrix f v x).det ≠ 0) (fail : ¬Fits f v (f i) x) :
    (matrix f (extend v i) x).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro a b hab
  let c := a - b
  have hc : (matrix f (extend v i) x) *ᵥ c = 0 := by
    rw [show c = a - b from rfl, mulVec_sub, hab, sub_self]
  have eq (r : ℕ) (hr : r ≤ m) :
      ∑ j : Fin m, f (v j) r x * c j.castSucc + f i r x * c (Fin.last m) = 0 := by
    have e := congrFun hc ⟨r, Nat.lt_succ_of_le hr⟩
    simpa [mulVec, dotProduct, matrix, Fin.sum_univ_castSucc] using e
  have last : c (Fin.last m) = 0 := by
    by_contra nz
    apply fail
    refine ⟨fun j => c j.castSucc / (-c (Fin.last m)), fun r hr => ?_⟩
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [← div_eq_mul_inv]
    rw [div_eq_iff (neg_ne_zero.mpr nz), mul_neg]
    exact eq_neg_of_add_eq_zero_left (eq r hr)
  have lower := zero_coeffs (c := fun j => c j.castSucc) h fun r hr => by
    simpa [last] using eq r hr.le
  apply sub_eq_zero.mp
  change c = 0
  ext j
  exact Fin.lastCases (motive := fun j => c j = 0) last (fun k => congrFun lower k) j

theorem exists_extension [Fintype ι] (h : (matrix f v x).det ≠ 0)
    (fail : ¬ Fits f v (total f) x) :
    ∃ i, (matrix f (extend v i) x).det ≠ 0 := by
  by_contra! he
  have all (i) : Fits f v (f i) x := by
    by_contra bad
    exact extend_det h bad (he i)
  choose c hc using all
  apply fail
  refine ⟨fun j => ∑ i, c i j, fun r hr => ?_⟩
  simp only [total, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hc i r hr

end
end Max.Hypotheses.PolyMax.Curve
