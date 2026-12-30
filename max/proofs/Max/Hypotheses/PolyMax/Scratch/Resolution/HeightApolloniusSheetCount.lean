import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSubstitute

/-! # Rank after clearing one sample sheet

Take the determinant of the actual secant matrix before substitution.
The diagonal still sees the physical derivative, even if the identities
subsequently used to clear radicals hold only at the selected rows.
One product of sample denominators suffices after the determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheetCount

open Electrostatics Diagonal.Secant HeightApolloniusCleared HeightApolloniusMatrix
open HeightApolloniusSubstitute HeightApolloniusSpace Finset

set_option autoImplicit false
noncomputable section

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {r : I → Space}
  {x : J → Space} {p : T → Space} {q : T → ℝ} {e d : ℕ} {C : T → J → ℝ}

theorem rank {M : Matrix J J ℝ} (paid : Paid p r x C e) (nz : ∀ i z, C i z ≠ 0)
    (low : ∀ j, Cost p x d (M.col j)) (live : ∀ j, M j j ≠ 0)
    (van : ∀ z j, z ≠ j → M z j = 0) :
    Fintype.card J ≤ 2^Fintype.card I * (d + Fintype.card T * e + 1)^3 := by
  let H := Matrix.of fun z j => clear C z * M z j
  have hg (j) : H j j ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => nz i j) (live j)
  have zero (z j) (ne : z ≠ j) : H z j = 0 := by simp [H,van z j ne]
  rw [← diagonal hg zero]
  exact HeightApolloniusSpace.rank (M := H) (fun j => substitute paid (member (low j)))

def price (n b e : ℕ) := 2^b * (12*n+n*e+1)^3

theorem sample (paid : Paid p r x C e) (nz : ∀ i z, C i z ≠ 0)
    (inj : Function.Injective x) (root : ∀ z, Nondegenerate p q (x z)) :
    Fintype.card J ≤ price (Fintype.card T) (Fintype.card I) e := by
  have h : Covers p x p :=
    ⟨fun i z => dist_pos.mpr ((root z).1.1 i),fun i => ⟨i,1,one_pos,fun _ => (one_mul _).symm⟩⟩
  let v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let K (z w : J) := LinearMap.toMatrix v v (B p q (x z) (x w)).toLinearMap
  have det (z w) : (K z w).det = (B p q (x z) (x w)).det := LinearMap.det_toMatrix ..
  let M := Matrix.of fun z w => (denom p x z w • K z w).det
  have live (j) : M j j ≠ 0 := by
    change (denom p x j j • K j j).det ≠ 0
    rw [Matrix.det_smul,det]
    exact mul_ne_zero (pow_ne_zero _ (safe h j j).ne') (regular (root j))
  have van (z j) (ne : z ≠ j) : M z j = 0 := by
    change (denom p x z j • K z j).det = 0
    rw [Matrix.det_smul,det,singular (root z).1 (root j).1 (inj.ne ne),mul_zero]
  rw [price,show 12*Fintype.card T = 3*(Fintype.card T*4) by ring]
  refine rank paid nz ?_ live van
  intro w
  apply determinant (M := fun z => denom p x z w • K z w)
  intro i j
  have entry (z) : K z w i j = B p q (x z) (x w) (EuclideanSpace.single j 1) i := by
    simp [K,v,LinearMap.toMatrix_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,entry]
  exact column h q w _ i

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheetCount
