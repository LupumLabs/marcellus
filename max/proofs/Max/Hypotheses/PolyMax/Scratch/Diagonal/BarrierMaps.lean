import Max.Hypotheses.PolyMax.Scratch.Diagonal.Slices

/-! # Linear changes of the tensor legs

Independent linear maps preserve an upper bound on exact slice rank.
Applying inverse matrices on the outer legs of a path recovers the
unit diagonal when its two edge matrices are invertible. No claim
about preserving the size of an approximation error is made here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.BarrierMaps

open Finset Tensor Projector Slices
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {V : Submodule ℝ (Euclid I)} {T : Cube I} {r : ℕ}

def transport (P : Transform I) : Euclid I →ₗ[ℝ] Euclid I :=
  let e := EuclideanSpace.equiv I ℝ
  e.symm.toLinearMap.comp (P.comp e.toLinearMap)

omit [Fintype I] in
theorem on_axis (P : Transform I) (h : Slices.Lines V T) :
    Slices.Lines (V.map (transport P)) (third P T) :=
  fun i j => ⟨WithLp.toLp 2 (T i j),h i j,rfl⟩

theorem along_first (P : Transform I) (h : Slices.Lines V T) :
    Slices.Lines V (first P T) := by
  classical
  intro i j
  have eq : (WithLp.toLp 2 (first P T i j) : Euclid I) =
      ∑ k, P (Pi.single k 1) i • (WithLp.toLp 2 (T k j) : Euclid I) := by
    ext l
    simp only [Tensor.x]
    rw [Tensor.expand]
    simp [mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k j)

theorem along_second (P : Transform I) (h : Slices.Lines V T) :
    Slices.Lines V (second P T) := by
  classical
  intro i j
  have eq : (WithLp.toLp 2 (second P T i j) : Euclid I) =
      ∑ k, P (Pi.single k 1) j • (WithLp.toLp 2 (T i k) : Euclid I) := by
    ext l
    simp only [Tensor.y]
    rw [Tensor.expand]
    simp [mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h i k)

theorem change_last (P : Transform I) (h : Has r T) : Has r (third P T) := by
  obtain ⟨U,V,W,A,B,C,cost,a,b,c,rfl⟩ := h
  refine ⟨U,V,W.map (transport P),second P A,first P B,third P C,?_,
    along_second P a,along_first P b,on_axis P c,?_⟩
  · exact (Nat.add_le_add_left (Submodule.finrank_map_le _ _) _).trans cost
  rw [map_add,map_add]
  rfl

omit [Fintype I] in
theorem turn (h : Has r T) : Has r (rotate T) := by
  obtain ⟨U,V,W,A,B,C,cost,a,b,c,rfl⟩ := h
  refine ⟨W,U,V,C,A,B,by omega,c,a,b,?_⟩
  rw [map_add,map_add]
  change rotate (rotate A) + B + rotate C = _
  abel

theorem change_first (P : Transform I) (h : Has r T) : Has r (first P T) :=
  turn (change_last P (turn (turn h)))

variable [DecidableEq I]

def path (A B : Matrix I I ℝ) : Cube I := fun i j k => A i j * B k j

omit [DecidableEq I] in
theorem transform (A B C D : Matrix I I ℝ) :
    first C.mulVecLin (third D.mulVecLin (path A B)) = path (C*A) (D*B) := by
  funext i j k
  simp only [Tensor.x,Tensor.z,path,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact sum_congr rfl fun b _ => by ring

theorem exact_path {A B : Matrix I I ℝ} (a : A.det ≠ 0) (b : B.det ≠ 0)
    (h : Has r (path A B)) : Fintype.card I ≤ r := by
  have g := change_first A⁻¹.mulVecLin (change_last B⁻¹.mulVecLin h)
  rw [transform,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr a),
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr b)] at g
  have eq : path (1 : Matrix I I ℝ) 1 = SliceEnergy.delta := by
    funext i j k
    rw [path,Matrix.one_apply,Matrix.one_apply,SliceEnergy.entry]
    by_cases h₁ : i = j
    · subst i
      by_cases h₂ : j = k
      · subst k
        simp
      simp [h₂,Ne.symm h₂]
    simp [h₁]
  rw [eq] at g
  exact Slices.exact_bound g

variable {J : Type*}

/-- Pull back a one-dimensional fibre along any sampling map. -/
def restrict (e : J → I) : Euclid I →ₗ[ℝ] Euclid J where
  toFun x := WithLp.toLp 2 (fun j => x (e j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem sample_lines (x y z : J → I) (h : Slices.Lines V T) :
    Slices.Lines (V.map (restrict z)) (fun i j k => T (x i) (y j) (z k)) :=
  fun i j => ⟨_,h (x i) (y j),rfl⟩

omit [DecidableEq I] in
theorem sample (x y z : J → I) (h : Has r T) :
    Has r (fun i j k => T (x i) (y j) (z k)) := by
  obtain ⟨U,V,W,A,B,C,cost,a,b,c,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,(Nat.add_le_add (Nat.add_le_add (Submodule.finrank_map_le _ _)
      (Submodule.finrank_map_le _ _)) (Submodule.finrank_map_le _ _)).trans cost,
    sample_lines y z x a,sample_lines z x y b,sample_lines x y z c,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.BarrierMaps
