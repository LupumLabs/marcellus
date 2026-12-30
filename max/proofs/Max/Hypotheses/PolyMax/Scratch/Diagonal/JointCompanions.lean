import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPacking
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoom

/-! # Same original companions across all bias and reversal columns

The bias placements are fixed before we ask for a companion group.
Any retained anchor and any affordable reversal subset may be used.
No requirement is placed on companions for two different requests
to coincide. Each answer keeps its anchor, its original cells and
its assigned endpoints on every chosen bias ray.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompanions

open Electrostatics RaySurface JointScreen JointRows JointPicking JointColumns JointPacking
open RaySignedPlan JointExponent Set MeasureTheory SignSpread SignSpread.DeleteWitness
open SignSpread.ArcJoint SignSpread.ArcRate

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l d b : ℕ} [NeZero n] {C D : ℝ}
  {A : Table n} {π : κ → ι → Plan n l} {I : Finset κ} {U : Finset Space}
  {Y : κ → Set Plane} {a : κ → Plane} {g : κ → Space → Space}

def previous (A : Table n) : Set Space :=
  range fun e : A.T × ArcConflict.View n => ArcConflict.sight A e.2 e.1

def Richer (A : Table n) (d : ℕ) (I : Finset κ) (U : Finset Space)
    (g : κ → Space → Space) : Prop :=
  let e := Rates.depth n d
  ∀ x ∈ U, ∀ S ⊆ A.L, TubeWidth.Fits n e S.card →
    ∃ V ⊆ U, x ∈ V ∧ 2^(e/4) < V.card ∧
      Shared A e x S V ∧ Separate A V ∧ Distinct A.p g I V

theorem rich (h : Hard A d) (old : Rich A d) (sub : U ⊆ A.T)
    (keep : A.T.card ≤ I.card * loss n (bits n d) + U.card)
    (bundle : Bundle A.p A.q π (bits n d) b D (previous A) Y I U a g)
    (live : I.Nonempty) (pay : JointRoom.Fits n d I.card) :
    Richer A d I U g := by
  intro x hx S inc fit
  obtain ⟨T,ts,tx,len,joint,sep⟩ := old x (sub hx) S inc fit
  obtain ⟨V,vs,vx,num,ind⟩ := JointPacking.pack h.1.inj h.1.active bundle live
    Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hx,tx⟩)
  have inside : V ⊆ T := vs.trans Finset.inter_subset_right
  refine ⟨V,vs.trans Finset.inter_subset_left,vx,?_,
    fun i hi y hy => joint i hi y (inside hy),fun y hy z hz => sep y (inside hy) z (inside hz),ind⟩
  by_contra! bad
  have le := Finset.card_le_card (Finset.union_subset sub ts)
  have eq := Finset.card_union_add_card_inter U T
  have small := num.trans (Nat.mul_le_mul_right _ bad)
  unfold JointRoom.Fits at pay
  dsimp only at pay
  omega

theorem mixed (h : Bundle A.p A.q π (bits n d) b D (previous A) Y I U a g)
    {j : κ} (hj : j ∈ I) {x y : Space} (hx : x ∈ U) (hy : y ∈ A.T)
    (i : Fin n) (v : ArcConflict.View n) (t : ℝ) :
    g j x - A.p i ≠ t • ArcConflict.sight A v y := by
  have s := (h.runs j hj).actual
  exact h.fresh j hj _ (s.legal x hx) (s.angle x hx) i _ ⟨(⟨y,hy⟩,v),rfl⟩ t

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompanions
