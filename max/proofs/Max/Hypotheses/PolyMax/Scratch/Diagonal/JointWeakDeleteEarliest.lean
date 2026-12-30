import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFoldTrace
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrigin
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCancel

/-! # The first spatial event consumes two original starts

No interior singularity can precede this reached event, and none
elsewhere can accompany it. Every earlier nearby spatial root has
an original label. Both roots of the turning chart therefore come
from distinct original starts. Their initial orientations cancel.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEarliest

open Electrostatics Challenge SignSpread Index Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeletePairs
open JointWeakDeleteSafe JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteInventory JointWeakDeleteMultiplicity JointWeakDeleteStops
open JointWeakDeleteFoldTrace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {r : Ready p q} {d : Directed q i j} {t : unitInterval} {y : Space}

def Earliest (r : Ready p q) (d : Directed q i j) (t : unitInterval) (y : Space) :=
  (t,y) ∈ events r d ∧ ∀ u ∈ events r d, t ≤ u.1

theorem exists_first (hn : 4 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (d : Directed q i j) : ∃ t y, Earliest r d t y := by
  have many : 2 ≤ (events r d).card := by
    cases n with
    | zero => omega
    | succ n => exact (JointWeakDeleteCarry.necessary hn r full d).2.1
  obtain ⟨⟨s,z⟩,mem,low⟩ := Finset.exists_min_image (events r d) Prod.fst
    (Finset.card_pos.mp (by omega))
  exact ⟨s,z,mem,low⟩

theorem earlier (f : Earliest r d t y) {s : unitInterval} (lt : s < t) : Before r d s :=
  ⟨lt.trans_le (unitInterval.le_one t),fun u hu => lt.trans_le (f.2 u hu)⟩

theorem first (f : Earliest r d t y) (full : DeleteStart.Full p q)
    {s : unitInterval} {z : Space} (e : Event p q i j s z) : t < s ∨ s = t ∧ z = y := by
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (e.2.2 (JointWeakDeleteSaturated.regular (slice (earlier f lt) full).1 e.2.1)).elim
  · subst s
    exact .inr ⟨rfl,single r d e ((mem r d).mp f.1).1⟩
  exact .inl gt

theorem two_origins (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    ∃ x z, x ≠ z ∧ Hits p q i j t y x ∧ Hits p q i j t y z := by
  obtain ⟨e,x,hit⟩ := (mem r d).mp f.1
  change Event p q i j t y at e
  obtain ⟨V,hv,U,hu,same⟩ := mem_nhds_prod_iff.mp (JointWeakDeleteOrigin.nearby r e)
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp hu
  have shrink : ∀ᶠ R in 𝓝[>] (0:ℝ), R < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)
  obtain ⟨R,lt,normal⟩ := (shrink.and (count r d e hit)).exists
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,e.1.1⟩
  have both : ∀ᶠ s in 𝓝[<] t, s ∈ V ∧ _ := mem_nhdsWithin_of_mem_nhds (inter_mem hv normal)
  obtain ⟨s,⟨hs,eq⟩,low⟩ := (both.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s < t)).exists
  simp only [mem_setOf_eq,if_pos low] at eq
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_encard_iff.mp
    (show 1 < (localRoots p q i j y R s).encard from by rw [eq]; norm_num)
  have origin {u} (h : u ∈ localRoots p q i j y R s) :
      ∃ z, At p q i j s z u ∧ Hits p q i j t y z := by
    obtain ⟨z,hz⟩ := (slice (earlier f low) full).2 _ h.2
    exact ⟨z,hz,same (a := (s,u)) ⟨hs,small (Metric.ball_subset_ball lt.le h.1)⟩ z hz⟩
  obtain ⟨l,⟨_,left⟩,hl⟩ := origin ha
  obtain ⟨k,⟨_,right⟩,hk⟩ := origin hb
  refine ⟨l,k,?_,hl,hk⟩
  rintro rfl
  exact ne (congrArg Prod.snd (JointWeakDeleteFirst.unique left right rfl))

theorem pair (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    ∃ x z, x ≠ z ∧ incoming p q i j (t,y) = {x,z} ∧
      orientation (jac p q x) + orientation (jac p q z) = 0 := by
  classical
  obtain ⟨x,z,ne,a,b⟩ := two_origins f full
  have e := ((mem r d).mp f.1).1
  refine ⟨x,z,ne,?_,JointWeakDeleteCancel.opposite r d e ne a b⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ((hit r).mpr a) (Finset.singleton_subset_iff.mpr ((hit r).mpr b))
  have cap := two r d e (A := incoming p q i j (t,y)) (fun _ hx => (hit r).mp hx)
  simpa [ne] using cap

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEarliest
