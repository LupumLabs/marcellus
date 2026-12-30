import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Real.Basic

/-! # Bounded coordinates on actual columns of any rank

Extend the physical columns by the coordinate axes. First minimize
the number of added axes in a basis, then maximize its absolute
determinant. Replacing an added axis by any physical column gives
zero determinant. Every other replacement costs at most one copy
of the chosen volume. This also works in dimension zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirBasis

open Finset Matrix
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

def feature (X : I → D → ℝ) : I ⊕ D → D → ℝ :=
  Sum.elim X fun a b => if b = a then 1 else 0

def fit (T : Finset I) : I ⊕ D → Prop := Sum.elim (· ∈ T) fun _ => True

def pad : I ⊕ D → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def mat (X : I → D → ℝ) (g : D → I ⊕ D) : Matrix D D ℝ :=
  Matrix.of fun a b => feature X (g b) a

def Best (X : I → D → ℝ) (T : Finset I) (g : D → I ⊕ D) :=
  (∀ b, fit T (g b)) ∧ (mat X g).det ≠ 0 ∧
    ∀ h, (∀ b, fit T (h b)) → (mat X h).det ≠ 0 →
      (∑ b, pad (g b)) ≤ ∑ b, pad (h b) ∧
      ((∑ b, pad (h b)) ≤ ∑ b, pad (g b) → |(mat X h).det| ≤ |(mat X g).det|)

theorem select (X : I → D → ℝ) (T : Finset I) : ∃ g, Best X T g := by
  let B := univ.filter fun g : D → I ⊕ D => (∀ b, fit T (g b)) ∧ (mat X g).det ≠ 0
  have non : B.Nonempty := by
    refine ⟨Sum.inr,mem_filter.mpr ⟨mem_univ _,fun _ => trivial,?_⟩⟩
    have id : mat X Sum.inr = 1 := by ext; simp [mat,feature,Matrix.one_apply]
    rw [id,det_one]
    exact one_ne_zero
  obtain ⟨a,ina,least⟩ := B.exists_min_image (fun g => ∑ b, pad (g b)) non
  let C := B.filter fun g => (∑ b, pad (g b)) ≤ ∑ b, pad (a b)
  obtain ⟨g,mem,big⟩ := C.exists_max_image (fun g => |(mat X g).det|)
    ⟨a,mem_filter.mpr ⟨ina,le_rfl⟩⟩
  obtain ⟨gb,le⟩ := mem_filter.mp mem
  obtain ⟨ok,live⟩ := (mem_filter.mp gb).2
  refine ⟨g,ok,live,fun h hh nz => ?_⟩
  have hb : h ∈ B := mem_filter.mpr ⟨mem_univ _,hh,nz⟩
  exact ⟨le.trans (least h hb),fun hle => big h (mem_filter.mpr ⟨hb,hle.trans le⟩)⟩

variable {X : I → D → ℝ} {T : Finset I} {g : D → I ⊕ D}

omit [Fintype I] in
theorem injective (h : Best X T g) : Function.Injective g := by
  intro a b eq
  by_contra ne
  exact h.2.1 (det_zero_of_column_eq ne fun i => by simp [mat,eq])

omit [Fintype I] [Fintype D] in
theorem update (X : I → D → ℝ) (g : D → I ⊕ D) (i : I) (b : D) :
    mat X (Function.update g b (.inl i)) = (mat X g).updateCol b (X i) := by
  ext r s
  rw [Matrix.updateCol_apply]
  by_cases h : s = b
  · simp [mat,feature,h]
  simp [mat,h]

omit [Fintype I] in
theorem cost (g : D → I ⊕ D) (i : I) (b : D) :
    (∑ a, pad (Function.update g b (.inl i) a)) + pad (g b) = ∑ a, pad (g a) := by
  have eq : (fun a => pad (Function.update g b (.inl i) a)) =
      Function.update (fun a => pad (g a)) b 0 := by
    funext a
    by_cases h : a = b <;> simp [pad,h]
  rw [eq,Finset.sum_update_of_mem (mem_univ _),zero_add]
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add _ _ (mem_univ b)

omit [Fintype I] in
theorem replace (best : Best X T g) {i : I} (hi : i ∈ T) (b : D)
    (nz : (mat X g).cramer (X i) b ≠ 0) :
    pad (g b) = 0 ∧ |(mat X g).cramer (X i) b| ≤ |(mat X g).det| := by
  rw [cramer_apply,← update] at nz ⊢
  let h := Function.update g b (.inl i)
  have valid (a) : fit T (h a) := by
    by_cases k : a = b
    · simpa [h,k,fit] using hi
    simpa [h,k] using best.1 a
  obtain ⟨lower,volume⟩ := best.2.2 h valid nz
  have eq := cost g i b
  change (∑ a, pad (h a)) + pad (g b) = _ at eq
  exact ⟨by omega,volume (by omega)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirBasis
