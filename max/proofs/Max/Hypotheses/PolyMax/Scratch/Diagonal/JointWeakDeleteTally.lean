import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCrossing

/-! # Exact counts on the two sides of the first turn

At the turn the physical fiber has M−1 points, including its unique
singular point. Every slightly later fiber has exactly M−2 points,
all regular and bearing their old labels and orientations. The time
window is common to the entire list but need not reach the next
event of an original label.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTally

open Electrostatics Challenge SignSpread Index Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSafe
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeletePairs
open JointWeakDeleteEarliest JointWeakDeleteStops JointWeakDeleteIndex
open JointWeakDeleteUnbroken JointWeakDeleteCrossing
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {r : Ready p q} {d : Directed q i j} {t s : unitInterval} {y : Space}

def census (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval) :=
  {z | Equilibrium p (w q (merge q i j) t) z}

theorem origin {x z : Space} (hit : At p q i j t x z) :
    orientation (jac p q x) = orientation (jac p (w q (merge q i j) t) z) := by
  obtain ⟨_,on⟩ := hit
  have val := JointWeakDeleteAlong.same (a := (t,z)) on
  dsimp only at val
  exact val

theorem target {x z u : Space} (a : At p q i j t x z) (b : At p q i j t x u) : z = u := by
  obtain ⟨_,left⟩ := a
  obtain ⟨_,right⟩ := b
  exact congrArg Prod.snd (JointWeakDeleteFirst.unique left right rfl)

theorem size {T : Finset Space} {g : T → Space} (inj : Function.Injective g) :
    (range g).encard = T.card := by
  rw [← image_univ,inj.encard_image,encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_coe]

theorem labels (r : Ready p q) (i j : Fin n) (t : unitInterval) :
    ∃ g : list p q i j t → Space, Function.Injective g ∧
      (∀ x : list p q i j t, At p q i j t x (g x) ∧
        orientation (jac p q x) = orientation (jac p (w q (merge q i j) t) (g x))) ∧
      (range g = {z | ∃ x, At p q i j t x z}) ∧
      (range g).encard = (list p q i j t).card := by
  choose g traj using fun x : list p q i j t => (at_time r).mp x.property
  have inj : Function.Injective g := by
    intro a b eq
    obtain ⟨_,ha⟩ := traj a
    obtain ⟨_,hb⟩ := traj b
    rw [eq] at ha
    exact Subtype.ext (JointWeakDeleteFirst.separate ha hb)
  refine ⟨g,inj,fun x => ⟨traj x,origin (traj x)⟩,?_,size inj⟩
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,traj a⟩
  rintro ⟨x,h,on⟩
  let b : list p q i j t := ⟨x,(at_time r).mpr ⟨z,h,on⟩⟩
  exact ⟨b,target (traj b) ⟨h,on⟩⟩

theorem middle (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    (census p q i j t).encard + 1 = maxCount n ∧
      ∀ z ∈ census p q i j t, ¬ Nondegenerate p (w q (merge q i j) t) z ↔ z = y := by
  obtain ⟨g,_,on,eq,card⟩ := labels r i j t
  have bad : ¬ Nondegenerate p (w q (merge q i j) t) y := ((mem r d).mp f.1).1.2.2
  have outside : y ∉ range g := by
    rintro ⟨a,e⟩
    exact bad (e ▸ (regular (on a).1.choose_spec : Nondegenerate p (w q (merge q i j) t) (g a)))
  have seen : census p q i j t = insert y (range g) := by
    rw [eq]
    exact Set.ext (at_turn f full)
  constructor
  · rw [seen,encard_insert_of_notMem outside,card,← stock f full]
    push_cast
    ring
  intro z hz
  constructor
  · intro no
    rcases (at_turn f full z).mp hz with h|⟨_,_,a⟩
    · exact h
    exact (no (regular a)).elim
  rintro rfl
  exact bad

theorem later (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    ∀ᶠ s in 𝓝[>] t, (census p q i j s).encard + 2 = maxCount n ∧
      (∀ z ∈ census p q i j s, Nondegenerate p (w q (merge q i j) s) z) ∧
      list p q i j s = list p q i j t := by
  have keep := (right r d t).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)
  filter_upwards [after f full,keep] with s old eq
  obtain ⟨g,_,on,seen,card⟩ := labels r i j s
  have census_eq : census p q i j s = range g := by
    rw [seen]
    exact Set.Subset.antisymm (fun z hz => old z hz) (by
      rintro z ⟨_,_,a⟩
      exact (regular a).1)
  refine ⟨?_,?_,eq⟩
  · rw [census_eq,card,eq,← stock f full]
    push_cast
    rfl
  rintro z hz
  obtain ⟨_,_,a⟩ := old z hz
  exact regular a

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTally
