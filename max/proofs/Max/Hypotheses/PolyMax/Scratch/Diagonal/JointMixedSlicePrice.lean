import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceDetector
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceLift

/-! # A single large time minor pays for the entire mixed component

It suffices to find any interior point with one large maximal minor
using the time column. The point can be a fold, and no second
derivative lower bound is imposed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlicePrice

open Electrostatics SignSpread EventModel Set
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteGeneric JointWeakDeleteSpine
open JointMixedSliceMap JointMixedSliceChannel JointMixedMinority JointMixedLocus JointMixedComponent
open JointMixedRegions
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {C : Block} {T : Finset Space}

theorem isolated (r : Ready p q) (d : Directed q i j) (mix : C ∈ mixed p q i j T) :
    let S := surface p q (merge q i j)
    C ⊆ S ∧ IsCompact C ∧ Disjoint C (closure (S \ C)) := by
  obtain ⟨x,_,y,_,l,rfl⟩ := (member r d).mp mix
  obtain ⟨cp,cc⟩ := complete r d l.1
  have ne : ((0:ℝ),x) ≠ (0,y) := fun h => distinct l (congrArg Prod.snd h)
  have sub : component p q i j x ⊆ surface p q (merge q i j) := connectedComponentIn_subset ..
  exact ⟨sub,cp,(JointMixedEnds.pair (JointMixedCoordinates.coords r d) ne
    (JointMixedCoordinates.initial r _ l.1) (JointMixedCoordinates.initial r _ l.2.1)
    sub cp cc (seated l.1 i j) ((link r d).mp l).2.2.2).2.2⟩

variable [NeZero n]

def seen (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (T : Finset Space)
    (k : Axis) :=
  (mixed p q i j T).filter fun C => ∃ w ∈ C, w ∈ hits p q (merge q i j) k m

def Visible (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (C : Block) :=
  ∃ k, ∃ w ∈ C, w ∈ hits p q (merge q i j) k m

def allSeen (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (T : Finset Space) :=
  (mixed p q i j T).filter (Visible p q i j m)

theorem single :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ (m : ℕ) (T : Finset Space) (k : Axis),
      (seen p q i j m T k).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := JointMixedSliceDetector.separated
  refine ⟨K,?_⟩
  intro n _ p q i j r d m T k
  let Q := merge q i j
  let F := seen p q i j m T k
  have live := active (r.prepared.active i) d.ne
  choose w hw vis using fun C : F => (Finset.mem_filter.mp C.property).2
  have fam (C : F) : C.val ∈ family p q i j T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp C.property).1).1
  have wi : Function.Injective w := by
    intro C D e
    exact Subtype.ext (shared (fam C) (fam D) (hw C) (e.symm ▸ hw D))
  let U := Finset.univ.image w
  have size : U.card = F.card := by
    rw [show U = Finset.univ.image w from rfl,Finset.card_image_of_injective _ wi,
      Finset.card_univ,Fintype.card_coe]
  have mem : ∀ z ∈ U, z ∈ hits p q Q k m := by
    intro z hz
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hz
    exact vis C
  have sep : InjOn (connectedComponentIn (sectionTube p q Q k m)) (U : Set Point) := by
    intro x hx y hy eq
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hy
    have near : w D ∈ connectedComponentIn (sectionTube p q Q k m) (w C) := by
      rw [eq]
      exact mem_connectedComponentIn (JointMixedSliceChannel.subset live (vis D))
    obtain ⟨sub,cp,apart⟩ := isolated r d (Finset.mem_filter.mp C.property).1
    have same := JointMixedSliceLift.separator (aligned d) live sub cp apart (vis C) (hw C) (vis D) near
    exact congrArg w (Subtype.ext (shared (fam C) (fam D) same (hw D)))
  exact size.ge.trans (pay (aligned d) live k m U mem sep)

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ m : ℕ, ∀ T : Finset Space,
      (allSeen p q i j m T).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := single
  refine ⟨3*K,?_⟩
  intro n _ p q i j r d m T
  have sub : allSeen p q i j m T ⊆ Finset.univ.biUnion (seen p q i j m T) := by
    intro C hc
    obtain ⟨mix,k,h⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨mix,h⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun k _ => pay r d m T k)).trans_eq ?_))
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlicePrice
