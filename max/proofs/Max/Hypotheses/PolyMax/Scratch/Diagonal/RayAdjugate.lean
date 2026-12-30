import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayVolume

/-! # The cofactor action without an inverse

For a trace-free three-dimensional map J, transfer both derivative
columns in the scalar triple product onto the field column. The exact
cofactor is J²−tr(J²)I/2. No nonsingularity, eigenspace choice or
spectral gap is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAdjugate

open RayVolume
set_option autoImplicit false
noncomputable section

abbrev End := Space →L[ℝ] Space

def tr (J : End) := LinearMap.trace ℝ Space J.toLinearMap

def basis (i : Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ i

theorem coordinates (J : End) (u : Space) :
    J u = u 0 • J (basis 0) + u 1 • J (basis 1) + u 2 • J (basis 2) := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [basis]

theorem diagonal (J : End) :
    tr J = J (basis 0) 0 + J (basis 1) 1 + J (basis 2) 2 := by
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.trace]
  simp only [Fin.sum_univ_three,basis,Matrix.diag_apply,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe]

theorem leibniz (J : End) (u v w : Space) :
    triple (J u) v w + triple u (J v) w + triple u v (J w) = tr J * triple u v w := by
  rw [coordinates J u,coordinates J v,coordinates J w,diagonal]
  simp only [triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def energy (J : End) := tr (J.comp J) / 2

def action (J : End) (u : Space) := J (J u) - energy J • u

theorem transfer {J : End} (zero : tr J = 0) (u v w : Space) :
    triple u (J v) (J w) = triple (action J u) v w := by
  have a := leibniz J (J u) v w
  have b := leibniz J u (J v) w
  have c := leibniz J u v (J w)
  have d := leibniz (J.comp J) u v w
  simp only [zero,zero_mul,ContinuousLinearMap.comp_apply] at a b c d
  change _ = normal v w (J (J u) - energy J • u)
  rw [map_sub,map_smul,smul_eq_mul,energy]
  change _ = triple (J (J u)) v w - tr (J.comp J) / 2 * triple u v w
  linarith only [a,b,c,d]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAdjugate
