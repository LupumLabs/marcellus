import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleEnds

/-! # Local degree on a clopen part of the full transfer

If the part avoids the disappearing pole, project the other part
out of the off-site domain. The physical clock makes this projection
injective. The degree now compares the two actual endpoint inventories
without any restriction on intermediate folds.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleDegree

open Electrostatics Challenge Index Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointWeakDeleteIndex
open JointWeakDeleteRegion JointCycleEnds
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {U : Set (track p q i j)} {x : Space}

def proj (z : track p q i j) := z.val.2
def zone (U : Set (track p q i j)) := {x | ∀ k, x ≠ p k} \ (proj '' Uᶜ)

theorem injective (r : Ready p q) (d : Directed q i j) :
    Function.Injective (proj (p := p) (q := q) (i := i) (j := j)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
  rw [JointMixedLocus.graph r d] at hx hy
  replace eq : x.2 = y.2 := eq
  apply Subtype.ext
  change x = y
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  exact congrArg (lift p q (merge q i j)) (show a = b from eq)

theorem projection (r : Ready p q) (d : Directed q i j) (part : IsClopen U) :
    IsCompact (proj '' U) := by
  haveI := isCompact_iff_compactSpace.mp (JointMixedLocus.compact r d)
  exact part.isClosed.isCompact.image continuous_subtype_val.snd

theorem off (r : Ready p q) (d : Directed q i j)
    (miss : point r d (.inr (.inr ())) ∉ U)
    {z : track p q i j} (mem : z ∈ U) : ∀ k, proj z ≠ p k := by
  rcases z.property.2 with a|⟨time,k,eq,gone⟩
  · exact a.1
  have same : z = point r d (.inr (.inr ())) :=
    Subtype.ext (Prod.ext time (eq.trans (congrArg p (lost r d gone))))
  exact (miss (same ▸ mem)).elim

theorem accept (r : Ready p q) (d : Directed q i j) (U : Set (track p q i j))
    (z : track p q i j) (away : ∀ k, proj z ≠ p k) : proj z ∈ zone U ↔ z ∈ U := by
  refine ⟨fun h => by_contra fun no => h.2 ⟨z,no,rfl⟩,fun hz => ⟨away,?_⟩⟩
  rintro ⟨w,no,eq⟩
  exact no ((injective r d eq).symm ▸ hz)

theorem degree (r : Ready p q) (d : Directed q i j) (part : IsClopen U)
    (miss : point r d (.inr (.inr ())) ∉ U) :
    let B := reduced p q i j
    signed p q (JointWeakDeleteIndex.part p q (zone U)) =
      signed B.1 B.2 (JointWeakDeleteIndex.part B.1 B.2 (zone U)) := by
  let B := reduced p q i j
  let H := JointMixedCageTrack.fieldAt p q (merge q i j)
  have start : (fun y => H (0,y)) = field p q :=
    funext (JointMixedCageTrack.initial p q _)
  have endpt : (fun y => H (1,y)) = field B.1 B.2 := by
    rw [field_eq d]
    simp [H,JointMixedCageTrack.fieldAt]
  have op : IsOpen (zone U) := by
    refine IsOpen.sdiff ?_ (projection r d part.compl).isClosed
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun continuous_id continuous_const
  have sub : proj '' U ⊆ zone U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (accept r d U z (off r d miss hz)).mpr hz
  have smooth (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ zone U) :
      ContDiffAt ℝ 2 H (t,x) := JointMixedCageTrack.smooth hx.1 _ _ _
  have trap (t) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ zone U)
      (zero : H (t,x) = 0) : x ∈ proj '' U := by
    let z : track p q i j := ⟨(t,x),ht,Or.inl ⟨hx.1,zero⟩⟩
    exact ⟨z,(accept r d U z hx.1).mp hx,rfl⟩
  have a (x) : x ∈ JointWeakDeleteIndex.part p q (zone U) ↔ x ∈ zone U ∧ H (0,x) = 0 := by
    rw [JointWeakDeleteIndex.part,Finset.mem_filter,(before r).zeros,congrFun start x]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩
  have b (x) : x ∈ JointWeakDeleteIndex.part B.1 B.2 (zone U) ↔ x ∈ zone U ∧ H (1,x) = 0 := by
    rw [JointWeakDeleteIndex.part,Finset.mem_filter,(after r d).zeros,congrFun endpt x]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun k => h.1.1 (i.succAbove k),h.2⟩,h.1⟩⟩
  have eq := LocalDegree.invariant op smooth (projection r d part) sub trap a b
    (by rw [start]; exact fun _ hx => ((before r).regular _ (Finset.mem_filter.mp hx).1).2)
    (by rw [endpt]; exact fun _ hx => ((after r d).regular _ (Finset.mem_filter.mp hx).1).2)
  rw [start,endpt] at eq
  exact eq

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleDegree
