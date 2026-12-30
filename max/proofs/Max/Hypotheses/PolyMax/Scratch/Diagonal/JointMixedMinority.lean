import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedComponent
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOne

/-! # Count the minority sign on each actual moving component

The population is the original finite set restricted to that component
at time zero. On a Ready directed transfer the minority count is zero
or one. Every mixed component supplies exactly one pair, and distinct
mixed components use disjoint labels. In particular the identity holds
after all the exclusions in the one-donor test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMinority

open Electrostatics Level Challenge Index Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeletePairs JointWeakDeletePolynomialContact JointMixedPacking
open JointMixedLocus JointMixedComponent
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {T : Finset Space} {C : Set (ℝ × Space)}

def starts (T : Finset Space) (C : Set (ℝ × Space)) :=
  T.filter fun x => ((0:ℝ),x) ∈ C

def family (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  T.image (component p q i j)

def mixed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  (family p q i j T).filter fun C => 0 < minorityCount p q (starts T C)

theorem recover (hc : C ∈ family p q i j T) (h : ((0:ℝ),x) ∈ C) :
    C = component p q i j x := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hc
  exact connectedComponentIn_eq h

theorem shared {D : Set (ℝ × Space)} {u : ℝ × Space}
    (hc : C ∈ family p q i j T) (hd : D ∈ family p q i j T) (a : u ∈ C) (b : u ∈ D) :
    C = D := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hd
  exact (connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm

theorem member (r : Ready p q) (d : Directed q i j) :
    C ∈ mixed p q i j T ↔ ∃ x ∈ T, ∃ y ∈ T, Link p q i j x y ∧ C = component p q i j x := by
  constructor
  · rintro h
    obtain ⟨fam,lo⟩ := Finset.mem_filter.mp h
    obtain ⟨pos,neg⟩ := lt_min_iff.mp lo
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨y,hy⟩ := Finset.card_pos.mp neg
    obtain ⟨mx,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨my,ny⟩ := Finset.mem_filter.mp hy
    obtain ⟨xt,xc⟩ := Finset.mem_filter.mp mx
    obtain ⟨yt,yc⟩ := Finset.mem_filter.mp my
    have eq := recover fam xc
    exact ⟨x,xt,y,yt,(link r d).mpr ⟨zero (eq ▸ xc),px,ny,eq ▸ yc⟩,eq⟩
  rintro ⟨x,xt,y,yt,h,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ xt,lt_min ?_ ?_⟩
  · exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨xt,seated h.1 _ _⟩,h.2.2.1⟩⟩
  exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨yt,((link r d).mp h).2.2.2⟩,h.2.2.2.1⟩⟩

theorem signs (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    ∃ x y, (starts T C).filter (fun z => 0 < jac p q z) = {x} ∧
      (starts T C).filter (fun z => jac p q z < 0) = {y} ∧ Link p q i j x y := by
  obtain ⟨x,xt,y,yt,l,rfl⟩ := (member r d).mp h
  refine ⟨x,y,?_,?_,l⟩
  · ext z
    simp only [starts,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_,hz⟩,pos⟩
      exact (JointMixedComponent.singleton r d l hz).resolve_right fun e =>
        l.2.2.2.1.not_ge (e ▸ pos.le)
    rintro rfl
    exact ⟨⟨xt,seated l.1 _ _⟩,l.2.2.1⟩
  ext z
  simp only [starts,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_,hz⟩,neg⟩
    exact (JointMixedComponent.singleton r d l hz).resolve_left fun e =>
      l.2.2.1.not_ge (e ▸ neg.le)
  rintro rfl
  exact ⟨⟨yt,((link r d).mp l).2.2.2⟩,l.2.2.2.1⟩

theorem one (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    minorityCount p q (starts T C) = 1 := by
  obtain ⟨_,_,pos,neg,_⟩ := signs r d h
  change min ((starts T C).filter (fun z => 0 < jac p q z)).card
    ((starts T C).filter (fun z => jac p q z < 0)).card = 1
  rw [pos,neg,Finset.card_singleton,Finset.card_singleton,min_self]

theorem fold (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    ∃ w ∈ C, w ∈ singular p q (merge q i j) ∧ IsMaxOn Prod.fst C w := by
  obtain ⟨_,_,_,_,l,rfl⟩ := (member r d).mp h
  exact summit r d l.1 (distinct l) ((link r d).mp l).2.2.2

theorem cardinality (r : Ready p q) (d : Directed q i j) (T : Finset Space) :
    JointMixedPacking.count p q i j T = (mixed p q i j T).card := by
  let F := mixed p q i j T
  apply le_antisymm
  · obtain ⟨b⟩ := JointMixedPacking.maximum p q i j T
    let f (a) : F := ⟨component p q i j (b.pos a),(member r d).mpr
      ⟨_,(b.keep a).1,_,(b.keep a).2,b.link a,rfl⟩⟩
    have inj : Function.Injective f := by
      intro a c eq
      have same : component p q i j (b.pos a) = component p q i j (b.pos c) :=
        congrArg Subtype.val eq
      have hit := seated (b.link a).1 i j
      rw [same] at hit
      exact b.left ((JointMixedComponent.singleton r d (b.link c) hit).resolve_right fun e =>
        (b.link c).2.2.2.1.not_ge (e ▸ (b.link a).2.2.1.le))
    simpa [F] using Fintype.card_le_of_injective f inj
  choose f hf g hg l eq using fun c : F => (member r d).mp c.property
  have fi : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((eq a).trans ((congrArg (component p q i j) h).trans (eq b).symm))
  have right (a : F) : a.val = component p q i j (g a) :=
    (eq a).trans (connectedComponentIn_eq ((link r d).mp (l a)).2.2.2)
  have gi : Function.Injective g := by
    intro a b h
    exact Subtype.ext ((right a).trans ((congrArg (component p q i j) h).trans (right b).symm))
  let e := F.equivFin.symm
  exact JointMixedPacking.below ⟨f ∘ e,g ∘ e,fi.comp e.injective,gi.comp e.injective,
    fun a => l (e a),fun a => ⟨hf (e a),hg (e a)⟩⟩

theorem sum (r : Ready p q) (d : Directed q i j) (T : Finset Space) :
    JointMixedPacking.count p q i j T =
      ∑ C ∈ family p q i j T, minorityCount p q (starts T C) := by
  rw [cardinality r d]
  have eq : ∑ C ∈ family p q i j T, minorityCount p q (starts T C) =
      ∑ C ∈ mixed p q i j T, minorityCount p q (starts T C) := by
    rw [mixed,Finset.sum_filter]
    exact Finset.sum_congr rfl fun C _ => by
      split
      · rfl
      omega
  rw [eq,Finset.sum_congr rfl (fun _ h => one r d h),Finset.sum_const,smul_eq_mul,mul_one]

theorem retained [NeZero n] {z : Fin (maxCount n) → Space} (r : Ready p q)
    (s : Sample p q 0 z) (d : Directed q i j) (τ : ℝ) (a : RaySurface.Plane) :
    JointMixedMatch.amount s τ i j 8 a =
      ∑ C ∈ family p q i j (JointMixedKept.kept s τ 8 a),
        minorityCount p q (starts (JointMixedKept.kept s τ 8 a) C) :=
  sum r d _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMinority
