import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection

/-! # A ray comparison confined to a compact spatial set

Only terminal solutions inside the set occupied by the initial components
need to be regular and counted. There may be further inverse images of
the final target outside this set. The count first concerns starts, then
distinct reached positions with the transverse multiplicity cost two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCount

open Electrostatics Level Set RayChart RayEnd RayCount RayZero RayDirection
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {v : unitInterval → Space} {z : Fin m → Space} {K : Set Space} {c : Space} {R : ℝ}

def fiber (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (K : Set Space) :=
  {x ∈ K | field p q x = c}

structure Finish (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (K : Set Space) (k : ℕ) : Prop where
  finite : (fiber p q c K).Finite
  bound : (fiber p q c K).ncard ≤ k
  good : ∀ x ∈ fiber p q c K, x ∈ interior K ∧ Regular p q c x

def Confined (s : Sample p q (v 0) z) (K : Set Space) :=
  ∀ j, closure (arc (starts v s j)) ⊆ Prod.snd ⁻¹' K

theorem incidence (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (nz : ∀ t, 0 < t → v t ≠ 0)
    (s : Sample p q (v 0) z) (stay : Confined s K) (last : Finish p q (v 1) K k) :
    m ≤ k + (events v s).card := by
  let D := Finset.univ.filter fun j => ¬ Stops (starts v s j)
  have exit (j : D) : ∃ u ∈ connectedComponent (starts v s j), time u = 1 := by
    apply top cv rfl
    exact of_not_not fun bad => (Finset.mem_filter.mp j.property).2
      ((lost_iff hp hq cv nz rfl).mp bad)
  choose u join eq using exit
  have inj : Function.Injective (fun j => point (u j)) := by
    intro i j e
    have id : u i = u j := Subtype.ext (Prod.ext ((eq i).trans (eq j).symm) e)
    have h := same_start cv (a := starts v s i) (b := starts v s j) rfl
      (join i) (id.symm ▸ join j)
    exact Subtype.ext (s.inj (congrArg point h))
  have sub : range (fun j => point (u j)) ⊆ fiber p q (v 1) K := by
    rintro _ ⟨j,rfl⟩
    exact ⟨stay j (subset_closure ⟨_,join j,rfl⟩),
      (reg _).value.trans (congrArg v (eq j))⟩
  have le := (ncard_le_ncard sub last.finite).trans last.bound
  rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_coe] at le
  have sum : (events v s).card + D.card = Finset.univ.card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_univ,Fintype.card_fin] at sum
  omega

theorem distinct (hc : c ≠ 0) (pos : 0 < R) (s : Sample p q 0 z)
    (stay : Confined (sample c R s) K) (last : Finish p q (R • c) K k)
    (ok : Good p q c) :
    ∃ P : Finset Space, (events (path c R) (sample c R s)).card ≤ 2 * P.card ∧
      ∀ x ∈ P, x ∈ K ∧ Accessible c s x := by
  let v := path c R
  let s' := sample c R s
  have hit (j t x) (h : Reaches (starts v s' j) t x) : x ∈ K ∧ Accessible c s x := by
    have mem : x ∈ K := stay j h.2.2
    refine ⟨mem,R,pos,j,t,⟨?_,?_⟩,h⟩
    · change (0 : unitInterval) ∈ Iio t
      rw [← RayTerminal.times (line hc pos).cont rfl h]
      exact ⟨_,mem_connectedComponent,rfl⟩
    refine lt_of_le_of_ne (unitInterval.le_one _) ?_
    rintro rfl
    have val : field p q x = R • c := h.2.1.trans (final c R)
    exact (det_ne_iff_bijective _).mpr (last.good x ⟨mem,val⟩).2.bij h.1.2
  have emp : RayDrop.exceptions v c s' = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hj
    obtain ⟨t,x,h⟩ := (Finset.mem_filter.mp mem).2
    exact bad ⟨x,ok x (on_ray (hit j t x h).2),t,h⟩
  obtain ⟨P,le,reached⟩ := RayDrop.selects (line hc pos) s'
  unfold v at emp
  rw [emp,Finset.card_empty,add_zero] at le
  refine ⟨P,le,?_⟩
  intro x hx
  obtain ⟨_,j,t,h⟩ := reached x hx
  exact hit j t x h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCount
