import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Algebra

/-! # Recovering a pole from the shape data -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

open Gram

variable {K : IntermediateField ℚ ℝ} {e v w X Y : Space}

private theorem recover_k (s : Site e v w X Y) (nh : h e v w X Y ≠ 0)
    (he : Known K e) (hv : Known K v) (hw : Known K w)
    (ht : IsAlgebraic K (ratio X Y)) : IsAlgebraic K (k e w X Y) := by
  apply linear_alg (K.mul_mem he.norm_sq hv.norm_sq) (K.mul_mem he.norm_sq hw.norm_sq)
    (K.mul_mem he.norm_sq (hv.dot hw)) (he.dot hv) (he.dot hw) ht
  simp only [chart,← sq (ratio X Y)]
  exact (s.input nh).reduce.2

theorem Site.recover (s : Site e v w X Y) (nh : h e v w X Y ≠ 0) (nv : v ≠ 0)
    (diff : pin e v ≠ ⟪e,v⟫^2) (he : Known K e) (hv : Known K v) (hw : Known K w)
    (i : Fin 3) : IsAlgebraic K (X i) := by
  let L := algebraicClosure K ℝ
  have lift {x : ℝ} (h : x ∈ K) : x ∈ L := L.algebraMap_mem ⟨x,h⟩
  have ne := s.ne
  have ht : IsAlgebraic K (ratio X Y) := ratio_alg
    (K.mul_mem he.norm_sq hv.norm_sq) (K.mul_mem he.norm_sq hw.norm_sq)
    (K.mul_mem he.norm_sq (hv.dot hw)) (he.dot hv) (he.dot hw)
    (by positivity) diff (s.pair nh).forward
  have rt : ratio X Y ∈ L := mem_algebraicClosure_iff.mpr ht
  have rev : IsAlgebraic K (ratio Y X) := mem_algebraicClosure_iff.mp (by
    rw [show ratio Y X = (ratio X Y)⁻¹ by rw [ratio,ratio,inv_div]]
    exact L.inv_mem rt)
  have nh' : h (-e) w v Y X ≠ 0 := by rw [s.flip_h]; exact div_ne_zero (neg_ne_zero.mpr nh) s.rp.ne'
  have hen : Known K (-e) := fun j => by simpa using K.neg_mem (he j)
  have km : k e w X Y ∈ L := mem_algebraicClosure_iff.mpr (recover_k s nh he hv hw ht)
  have k' : k (-e) v Y X ∈ L := mem_algebraicClosure_iff.mpr
    (recover_k s.flip nh' hen hw hv rev)
  have rm : r X Y ∈ L := L.pow_mem rt 3
  have um : u e v X ∈ L := by
    have eq : u e v X = r X Y * k (-e) v Y X := by
      have nx := norm_ne_zero_iff.mpr s.nx
      have ny := norm_ne_zero_iff.mpr s.ny
      simp only [r,k,u,ratio,norm_neg]
      field_simp
    rw [eq]
    exact L.mul_mem rm k'
  have eq := congrArg (fun Z : Space => Z i) s.left
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at eq
  apply mem_algebraicClosure_iff.mp
  rw [show X i = _ from (eq_div_iff nh).mpr ((mul_comm _ _).trans eq)]
  exact L.div_mem
    (L.sub_mem (L.sub_mem (L.mul_mem (lift he.norm_sq) (lift (hv i)))
      (L.mul_mem (L.mul_mem (lift he.norm_sq) rm) (lift (hw i)))) (L.mul_mem km (lift (he i))))
    (L.sub_mem um km)

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
