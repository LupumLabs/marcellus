import Mathlib.Algebra.Order.Star.Real
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrack
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheetCount

/-! # Square secant by projection onto an anchor derivative

Any finite collection of scalar equations on physical space is allowed.
At each anchor their joint derivative must have trivial kernel.
The projection at that anchor is fixed on its entire sampled column.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackGram

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusCost
open HeightApolloniusMatrix Finset

set_option autoImplicit false
noncomputable section

variable {I J T : Type*}

def Regular (F : I → Space → ℝ) (y : Space) :=
  ∀ v : Space, (∀ i, ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (F i) L y ∧ L v = 0) → v = 0

def rows (L : I → Space →L[ℝ] ℝ) : Matrix I (Fin 3) ℝ :=
  Matrix.of fun i j => L i (EuclideanSpace.single j 1)

theorem apply (L : I → Space →L[ℝ] ℝ) (v : Space) :
    (rows L).mulVec v.ofLp = fun i => L i v := by
  have expansion : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  funext i
  have h := congrArg (L i) expansion
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [← h]
  change (∑ j, L i (EuclideanSpace.single j 1) * v j) = _
  exact sum_congr rfl fun j _ => mul_comm ..

variable [Fintype I]

def gram (L H : I → Space →L[ℝ] ℝ) : Mat 3 := (rows L).conjTranspose * rows H

theorem live {L : I → Space →L[ℝ] ℝ} (ker : ∀ v : Space, (∀ i, L i v = 0) → v = 0) :
    (gram L L).det ≠ 0 := by
  intro bad
  obtain ⟨v,nz,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have h : v ∈ ((rows L).conjTranspose * rows L).mulVecLin.ker :=
    LinearMap.mem_ker.mpr eq
  rw [Matrix.ker_mulVecLin_conjTranspose_mul_self,LinearMap.mem_ker,
    Matrix.mulVecLin_apply] at h
  let w : Space := WithLp.toLp 2 v
  have zero : w = 0 := by
    apply ker
    have q := (apply L w).symm.trans h
    exact fun i => congrFun q i
  exact nz (congrArg WithLp.ofLp zero)

theorem dead (L H : I → Space →L[ℝ] ℝ) {v : Space} (ne : v ≠ 0) (h : ∀ i, H i v = 0) :
    (gram L H).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v.ofLp,fun eq => ne ((WithLp.ofLp_injective 2) eq),?_⟩
  have hv : (rows H).mulVec v.ofLp = 0 := (apply H v).trans (funext h)
  rw [gram,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

theorem low {p : T → Space} {x : J → Space} {M : J → ℝ} {d : ℕ}
    (L : I → Space →L[ℝ] ℝ) {H : J → I → Space →L[ℝ] ℝ}
    (h : ∀ i v, Cost p x d (fun z => M z * H z i v)) :
    Cost p x (3*d) (fun z => (M z • gram L (H z)).det) := by
  apply determinant (M := fun z => M z • gram L (H z))
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,gram,Matrix.mul_apply,mul_sum]
  apply total univ
  intro k _
  exact change (HeightApolloniusCost.scale ((rows L).conjTranspose i k)
    (h k (EuclideanSpace.single j 1))) fun z => mul_left_comm ..

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackGram
