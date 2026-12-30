import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSix

/-! # The midpoint of each reversal counts against a smaller physical field

At zero moving charge, the field equals that of the other sites as a
function on all of space. Regular visits on the original component
inject into the isolated equilibria of this one deleted array. The
removed site need never be counted as a permissible visit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteLift

open Electrostatics Challenge Transport Trajectory Component Topology

set_option autoImplicit false
noncomputable section

open Set Finset

def half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

theorem pos : 0 < half := by change (0:ℝ) < 1/2; norm_num

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x z : Space}

def Survives (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∃ z, Visit p q i x half z

theorem survives (h : Nondegenerate p q x) (ok : Carries p q i x) :
    Survives p q i x := by
  obtain ⟨g,cg,init,reg⟩ := ok
  let φ : unitInterval → Graph.solutions p (move q i) := fun t => ⟨(t,g t),reg t⟩
  have cont : Continuous φ := (continuous_id.prodMk cg).subtype_mk _
  have base : Component.base h i ∈ Set.range φ := ⟨0,Subtype.ext (Prod.ext rfl init)⟩
  exact ⟨g half,pos,h,φ half,(isPreconnected_range cont).subset_connectedComponent base
    (mem_range_self half),rfl⟩

theorem early {t : unitInterval} (data : Prepared.Data p q)
    (h : ¬Survives p q i x) (a : EndMap.Ends p q i x t z) : (t : ℝ) < 1/2 := by
  have hit := EndMap.hit a
  refine lt_of_le_of_ne (le_of_not_gt ?_) (Incidence.event data hit).2.1
  intro late
  exact h ((Trajectory.domain hit pos).mpr (show half < t from late)).exists

theorem remove {m : ℕ} (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    field p (move q i half) = field (p ∘ i.succAbove) (q ∘ i.succAbove) := by
  funext y
  rw [field,Fin.sum_univ_succAbove _ i,field]
  have zero : move q i half i = 0 := by norm_num [move,half]
  have rest (j : Fin m) : move q i half (i.succAbove j) = q (i.succAbove j) := by
    rw [move,Function.update_of_ne (Fin.succAbove_ne i j)]
  simp only [weight,zero,rest,zero_div,zero_smul,zero_add,Function.comp_apply]

theorem count (data : Prepared.Data p q) (T : Finset Space)
    (live : ∀ x ∈ T, Survives p q i x) : T.card ≤ maxCount (n-1) := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    choose! f vis using live
    have inj : Set.InjOn f (T : Set Space) := by
      intro u hu v hv eq
      exact (Trajectory.unique data (vis u hu) (eq.symm ▸ vis v hv :
        Visit p q i v half (f u))).2.2
    let a := p ∘ i.succAbove
    let b := q ∘ i.succAbove
    have sub : (T.image f : Set Space) ⊆ isolatedLocus a b := by
      apply le_isolated
      intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      have h := Trajectory.regular (vis u hu)
      have eq : field p (move q i half) = field a b := remove _ _ _
      refine mem_nondegenerate_iff.mpr ⟨⟨fun j => h.1.1 _,?_⟩,?_⟩
      · rw [← eq]; exact h.1.2
      rw [← eq]
      exact h.2
    have bd := (Set.encard_mono sub).trans (isolated_le_maxCount
      (p := a) (q := b) (data.inj.comp Fin.succAbove_right_injective)
      (fun j => data.active (i.succAbove j)))
    rw [Set.encard_coe_eq_coe_finsetCard,card_image_of_injOn inj,ENat.coe_le_coe] at bd
    exact bd

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteLift
