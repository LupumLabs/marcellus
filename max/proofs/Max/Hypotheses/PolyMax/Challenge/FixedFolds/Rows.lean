import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Harmonic

/-! # Two independent coordinate rows of a balanced map -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev PairRows := Fin 3 × Fin 3

def unit (i : Fin 3) : Space := EuclideanSpace.basisFun (Fin 3) ℝ i

def coord (i : Fin 3) : Space →L[ℝ] ℝ := innerSL ℝ (unit i)

theorem coord_eq (i : Fin 3) (u : Space) : coord i u = u i := by
  simp [coord,unit,EuclideanSpace.inner_single_left]

def rows (j : PairRows) : Space →L[ℝ] ℝ × ℝ := (coord j.1).prod (coord j.2)

private theorem det_ne {L : EndSpace} (bal : Balanced L) (ne : L ≠ 0) :
    ∃ i j, coord i (L (unit i)) * coord j (L (unit j)) -
      coord j (L (unit i)) * coord i (L (unit j)) ≠ 0 := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let m (i j) := coord i (L (unit j))
  have sym (i j) : m i j = m j i := by
    change ⟪unit i,L (unit j)⟫ = ⟪unit j,L (unit i)⟫
    rw [← bal.symm,real_inner_comm]
  have tr : ∑ i, m i i = 0 := by
    have h := bal.trace
    rw [LinearMap.trace_eq_matrix_trace ℝ B.toBasis,Matrix.trace] at h
    simpa only [m,unit,coord_eq,B,Matrix.diag_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe] using h
  by_contra! bad
  have all (i j) : m i j = 0 := by
    have sum : ∑ k, (m i k)^2 = 0 := by
      calc
        _ = ∑ k, m i i * m k k := Finset.sum_congr rfl fun k _ => by
          rw [sq]
          exact (congrArg (· * m i k) (sym i k)).trans (sub_eq_zero.mp (bad i k)).symm
        _ = 0 := by rw [← Finset.mul_sum,tr,mul_zero]
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp sum j (Finset.mem_univ _))
  apply ne
  have z : L.toLinearMap = 0 := by
    apply B.toBasis.ext
    intro j
    change L (unit j) = 0
    ext i
    rw [← coord_eq]
    exact all i j
  exact ContinuousLinearMap.ext fun u => DFunLike.congr_fun z u

/-- A nonzero symmetric trace-free matrix in Euclidean coordinates
has a nonsingular principal minor of size two. -/
theorem Balanced.rows {L : EndSpace} (bal : Balanced L) (ne : L ≠ 0) :
    ∃ j, Function.Surjective (FixedFolds.rows j ∘ L) := by
  obtain ⟨i,j,h⟩ := det_ne bal ne
  let a := coord i (L (unit i))
  let b := coord i (L (unit j))
  let c := coord j (L (unit i))
  let d := coord j (L (unit j))
  let D := a*d-c*b
  have hd : D ≠ 0 := h
  refine ⟨(i,j),?_⟩
  rintro ⟨x,y⟩
  refine ⟨((d*x-b*y)/D) • unit i + ((a*y-c*x)/D) • unit j,?_⟩
  apply Prod.ext
  · change coord i (L _) = x
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    change (d*x-b*y)/D*a + (a*y-c*x)/D*b = x
    field_simp
    unfold D
    ring
  change coord j (L _) = y
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  change (d*x-b*y)/D*c + (a*y-c*x)/D*d = y
  field_simp
  unfold D
  ring

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
