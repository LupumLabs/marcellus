import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Rows

/-! # A square interpolation minor

Select a basis from the supplied columns and index it by all rows. The resulting
square minor has nonzero determinant. The selected column indices are distinct.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Minor

open PositiveGroup Dense Rows Matrix

set_option autoImplicit false
noncomputable section

variable {K L : ℕ} {s t u : Finset Site} {J : Type*} [Fintype J] {w : J → Site}

/-- Full row rank over the rationals produces an actual column embedding. -/
theorem select {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I J ℚ)
    (ha : LinearIndependent ℚ A.row) :
    ∃ e : I ↪ J, (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨ι, f, hf, hspan, hlin⟩ := exists_linearIndependent' ℚ A.col
  letI : Fintype ι := Fintype.ofInjective f hf
  have hcard : Fintype.card I = Fintype.card ι := by
    rw [← finrank_span_eq_card hlin, hspan, ← rank_eq_finrank_span_cols, ha.rank_matrix]
  let t := Fintype.equivOfCardEq hcard
  let e : I ↪ J := ⟨f ∘ t, hf.comp t.injective⟩
  have h : LinearIndependent ℚ (A.col ∘ e) := hlin.comp t t.injective
  refine ⟨e, ?_⟩
  intro bad
  obtain ⟨c, hn, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  refine hn (funext (Fintype.linearIndependent_iff.mp h c ?_))
  ext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Matrix.col, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, mul_comm]
    using congrFun hc i

/-- The selected rational interpolation determinant is nonzero. -/
theorem interpolation (h : Samples K L s t u) (hw : Covers w s t u) :
    ∃ e : Row K L ↪ J, (Matrix.of fun r i => entry r (w (e i))).det ≠ 0 :=
  select (table K L w) (independent h hw)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Minor
