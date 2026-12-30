import Max.Hypotheses.PolyMax.Sheet.Monic.Graph
import Max.Hypotheses.PolyMax.Sheet.Orientation

/-! # Columns of the monic change of variables

In the original order the upper block is the identity. With the
spatial coordinates fixed, each remaining column scales just its
own ratio by a positive pivot. -/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Bidegree (direction)
open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)} {p : Fin n → Space} {t : ℝ}

private theorem diff_encode (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ) :
    Differentiable ℝ (encode p j E t) := by
  unfold encode
  apply Differentiable.prodMk
  · apply differentiable_pi.mpr
    rintro (k|i) <;> simp only [Sum.elim_inl,Sum.elim_inr,Relative.D] <;> fun_prop
  exact differentiable_pi.mpr fun i => by fun_prop

def tangent (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) (k : Index j) : Point j E :=
  fderiv ℝ (encode p j E t) z (direction k)

theorem tangent_deriv (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) (k : Index j) :
    HasDerivAt (fun r : ℝ => encode p j E t (z + r • direction k)) (tangent p E t z k) 0 := by
  have line : HasDerivAt (fun r : ℝ => z + r • direction k) (direction k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (direction k)).const_add z
  have h := (diff_encode p j E t (z + (0 : ℝ) • direction k)).hasFDerivAt.comp_hasDerivAt 0 line
  simpa only [zero_smul,add_zero,Function.comp_def] using! h

def columns (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) : Matrix (Index j) (Index j) ℝ :=
  Matrix.of fun i k => Bidegree.coord (order j E i) (tangent p E t z k)

private theorem column_deriv (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (z : Relative.Point j) (i k : Index j) :
    HasDerivAt (fun r : ℝ => Bidegree.coord (order j E i)
      (encode p j E t (z + r • direction k))) (columns p E t z i k) 0 := by
  let L : Point j E →L[ℝ] ℝ :=
    match order j E i with
    | .inl a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)
    | .inr a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)
  have eq (u : Point j E) : Bidegree.coord (order j E i) u = L u := by
    unfold L
    cases order j E i <;> rfl
  simp only [columns,Matrix.of_apply,eq]
  exact L.hasFDerivAt.comp_hasDerivAt _ (tangent_deriv p E t z k)

private theorem upper (z : Relative.Point j) (i : Relative.Spatial) (k : Index j) :
    columns p E t z (.inl i) k = (Pi.single k 1 : Index j → ℝ) (.inl i) := by
  apply (column_deriv p E t z (.inl i) k).unique
  change HasDerivAt (fun r : ℝ => z.1 i + r * (Pi.single k 1 : Index j → ℝ) (.inl i)) _ _
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((Pi.single k 1 : Index j → ℝ) (.inl i))).const_add (z.1 i))

private theorem lower (z : Relative.Point j) (i k : Relative.Ratio j) :
    columns p E t z (.inr i) (.inr k) = Matrix.diagonal (pivot p E t z) i k := by
  let u : Relative.Point j := direction (.inr k)
  have fixed (r : ℝ) : Relative.D p j t (z + r • u) i.val = Relative.D p j t z i.val := by
    have hu : u.1 = 0 := by ext; simp [u,direction,Pi.single_apply]
    simp [Relative.D,hu]
  have entry (y : Relative.Point j) :
      Bidegree.coord (order j E (.inr i)) (encode p j E t y) = pivot p E t y i * y.2 i := by
    by_cases h : i.val ∈ E <;> simp [order,h,pivot,Bidegree.coord,encode,
      Bidegree.left,Bidegree.right]
  have constant (r : ℝ) : pivot p E t (z + r • u) i = pivot p E t z i := by
    simp [pivot,fixed]
  have d := column_deriv p E t z (.inr i) (.inr k)
  change HasDerivAt (fun r : ℝ => Bidegree.coord (order j E (.inr i))
    (encode p j E t (z+r • u))) _ _ at d
  simp only [entry,constant,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at d
  apply d.unique
  have eq : Matrix.diagonal (pivot p E t z) i k = pivot p E t z i * u.2 i := by
    simp [u,direction,Matrix.diagonal_apply,Pi.single_apply,mul_ite]
  rw [eq]
  simpa only [one_mul] using ((((hasDerivAt_id' (0 : ℝ)).mul_const (u.2 i)).const_add
    (z.2 i)).const_mul (pivot p E t z i))

theorem columns_pos {z : Relative.Point j} (d : ∀ i, 0 < Relative.D p j t z i) :
    0 < (columns p E t z).det := by
  have eq : (columns p E t z).det =
      (1 : Matrix Relative.Spatial Relative.Spatial ℝ).det *
      (Matrix.diagonal (pivot p E t z)).det := by
    apply Orientation.lower
    · intro i k
      simp [upper,Matrix.one_apply,Pi.single_apply]
    · intro i k
      simp [upper]
    exact lower z
  rw [eq,Matrix.det_one,one_mul,Matrix.det_diagonal]
  exact prod_pos fun i _ => pivot_pos d i

end
end Max.Hypotheses.PolyMax.Sheet.Monic
