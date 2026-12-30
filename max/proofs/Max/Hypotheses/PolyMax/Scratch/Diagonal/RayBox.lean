import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJetArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAdjugate

/-! # Seven homogeneous rows for a translated affine model

Each component of G = b + J(x−c) is lifted by adding at most one
component of D(x−c), to avoid a constant scalar row. The three
components of D(x−c) and a shifted copy of the first supply the
other four rows. D may be anisotropic, even singular.

Neither G nor its derivative has to be nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBox

open RayJet RayAdjugate
set_option autoImplicit false
noncomputable section

structure Box where
  c : Space
  b : Space
  J : End
  D : End
  h : ℝ
  pos : 0 < h
  rows : ∀ i, ∃ v, D v i ≠ 0

def model (M : Box) (x : Space) := M.b + M.J (x-M.c)
def coord (M : Box) (x : Space) := M.D (x-M.c)

theorem shifted {L : Space →L[ℝ] ℝ} (c : Space) (b : ℝ) (live : ∃ v, L v ≠ 0) :
    ∃ r : Scalar, ∀ x, eval r x = b + L (x-c) := by
  obtain ⟨v,nz⟩ := live
  refine ⟨⟨L,c - (b/L v) • v⟩,fun x => ?_⟩
  change L (x-(c - (b/L v) • v)) = _
  rw [show x-(c - (b/L v) • v) = x-c + (b/L v) • v by abel,map_add,map_smul,
    smul_eq_mul,div_mul_cancel₀ _ nz,add_comm]

variable {M : Box}

theorem component (M : Box) (i : Fin 3) :
    ∃ a : ℝ, ∃ r : Scalar, |a| ≤ 1 ∧
      ∀ x, eval r x = model M x i + a * coord M x i := by
  by_cases live : ∃ v, M.J v i ≠ 0
  · obtain ⟨r,hr⟩ := shifted (L := (EuclideanSpace.proj i).comp M.J) M.c (M.b i) live
    refine ⟨0,r,by norm_num,fun x => ?_⟩
    rw [hr,zero_mul,add_zero]
    rfl
  push Not at live
  obtain ⟨r,hr⟩ := shifted (L := (EuclideanSpace.proj i).comp M.D) M.c (M.b i) (M.rows i)
  refine ⟨1,r,by norm_num,fun x => ?_⟩
  rw [hr,model,PiLp.add_apply,live,add_zero,one_mul]
  rfl

structure Chart (M : Box) where
  a : Fin 3 → ℝ
  row : Fin 3 → Scalar
  anchor : Scalar
  small : ∀ i, |a i| ≤ 1
  project : ∀ i x, eval (row i) x = model M x i + a i * coord M x i
  offset : ∀ x, eval anchor x = M.h + coord M x 0

theorem exists_chart (M : Box) : Nonempty (Chart M) := by
  choose a row small project using component M
  obtain ⟨r,hr⟩ := shifted (L := (EuclideanSpace.proj 0).comp M.D) M.c M.h (M.rows 0)
  exact ⟨a,row,r,small,project,hr⟩

abbrev Slot := Option (Fin 3 ⊕ Fin 3)

def rows (C : Chart M) : Slot → Scalar
  | none => C.anchor
  | some (.inl i) => C.row i
  | some (.inr i) => ⟨(EuclideanSpace.proj i).comp M.D,M.c⟩

theorem radius (C : Chart M) (i : Fin 3) (x : Space) :
    eval (rows C (some (.inr i))) x = coord M x i := rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBox
