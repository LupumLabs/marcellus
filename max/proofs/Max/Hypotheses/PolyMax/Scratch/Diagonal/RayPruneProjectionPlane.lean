import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSignal
import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # A common plane for all physical receivers

The normal is perpendicular to the weak axis and to the signed
sum of inverted displacements. The axial changes then cancel
exactly when weighted by the inverted normal coordinate. The
plane itself contains at most three sites in general position.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPlane

open Electrostatics Challenge Resolution.BranchEigen RayPruneProjectionAtom Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space}

def Normal (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) :=
  v ≠ 0 ∧ ⟪v,e⟫ = 0 ∧ ∑ i, q i * linear x v (p i) = 0

def force (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (j i : Fin n) :=
  delta p q x e j i * linear x v (p i)

theorem choose (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :
    ∃ v, Normal p q x e v := by
  let B := ∑ i, (q i / dist x (p i)^2) • (x-p i)
  obtain ⟨v,nz,h,u⟩ := Offplane.Twin.exists_perp e B
  refine ⟨v,nz,(real_inner_comm _ _).trans h,?_⟩
  rw [show B = _ from rfl,sum_inner] at u
  apply Eq.trans _ u
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,linear]
  ring

theorem cancel (off : ∀ i, x ≠ p i) (ax : Axis p q x e)
    (norm : Normal p q x e v) (j : Fin n) :
    ∑ i, force p q x e v j i = 0 := by
  have a := tilt off q e v
  obtain ⟨_,r,eq⟩ := ax
  rw [eq,real_inner_smul_right,norm.2.1,mul_zero,mul_zero,sub_zero] at a
  have split (i) : force p q x e v j i =
      axial x e (p j) * (q i * linear x v (p i)) -
        q i * axial x e (p i) * linear x v (p i) := by unfold force delta; ring
  simp only [split,Finset.sum_sub_distrib,← Finset.mul_sum,norm.2.2,mul_zero]
  linarith only [a]

theorem three (gp : GeneralPosition p) (nz : v ≠ 0) {T : Finset (Fin n)}
    (on : ∀ i ∈ T, ⟪x-p i,v⟫ = 0) : T.card ≤ 3 := by
  by_contra! many
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := ↥T)
    (by simpa using show 4 ≤ T.card from many)
  let g : Fin 4 ↪ Fin n := f.trans (Function.Embedding.subtype _)
  let d (i : Fin 3) := p (g i.succ) - p (g 0)
  have li : LinearIndependent ℝ d := by
    apply LinearIndependent.of_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero (gp g)
  let K := LinearMap.ker (innerSL ℝ v).toLinearMap
  have all : ⊤ ≤ K := by
    rw [← li.span_eq_top_of_card_eq_finrank (by simp [Space])]
    refine Submodule.span_le.mpr (range_subset_iff.mpr fun i => ?_)
    have eq (a : Fin 4) : ⟪x-p (g a),v⟫ = 0 := on _ (f a).property
    change ⟪v,d i⟫ = 0
    rw [real_inner_comm,show d i = (x-p (g 0)) - (x-p (g i.succ)) by unfold d; abel,
      inner_sub_left,eq,eq,sub_self]
  have live : ⟪v,v⟫ = 0 := all (show v ∈ (⊤ : Submodule ℝ Space) from Submodule.mem_top)
  exact nz (inner_self_eq_zero.mp live)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPlane
