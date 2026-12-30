import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeSection

/-! # Genuine through components, with no reuse of final roots

A through component has one initial root and one regular shortened
root. It cannot serve another original root of the same transfer,
even via a different comparison. No pole counts as a shortened root.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeEnd

open Electrostatics SignSpread.EventModel Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate JointMixedLocus JointMixedEnds
open JointMixedSliceMap JointMixedStar JointBridgeSection JointCycleEnds
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y z w : Space} {k : Axis} {h : ℝ → Point}

structure Through (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x z : Space) : Prop where
  first : Equilibrium p q x
  last : Equilibrium p (merge q i j) z
  path : ((1:ℝ),z) ∈ component p q i j x

theorem Through.not_paired (g : Through p q i j x z) (r : Ready p q) (d : Directed q i j)
    (y : Space) : ¬Paired p q i j x y := by
  intro pair
  exact lt_irrefl (1:ℝ) ((JointMixedComponent.exhausted r d g.first (other pair)
    (ends r d pair).2).2 _ g.path).1

theorem Through.only (g : Through p q i j x z) (r : Ready p q) (d : Directed q i j)
    {a : Point} (ha : a ∈ component p q i j x)
    (tip : Tip (surface p q (merge q i j)) a) : a = (0,x) ∨ a = (1,z) := by
  obtain ⟨cp,cn⟩ := complete r d g.first
  have ne : ((0:ℝ),x) ≠ (1,z) := fun e => zero_ne_one (congrArg Prod.fst e)
  have first := JointMixedCoordinates.initial r (merge q i j) g.first
  have last := JointMixedCoordinates.terminal r d (x := z)
    (connectedComponentIn_subset _ _ g.path)
  exact (JointMixedEnds.pair (JointMixedCoordinates.coords r d) ne first last
    (connectedComponentIn_subset ..) cp cn (seated g.first _ _) g.path).2.1 _ ha tip

theorem Through.once (g : Through p q i j x z) (r : Ready p q) (d : Directed q i j)
    (h : Through p q i j y z) : x = y := by
  have same : component p q i j y = component p q i j x :=
    (connectedComponentIn_eq h.path).trans (connectedComponentIn_eq g.path).symm
  have hit : ((0:ℝ),y) ∈ component p q i j x := same ▸ seated h.first i j
  rcases g.only r d hit (JointMixedCoordinates.initial r _ h.first) with e|e
  · exact congrArg Prod.snd e.symm
  exact (zero_ne_one (congrArg Prod.fst e)).elim

theorem Through.unique (g : Through p q i j x z) (r : Ready p q) (d : Directed q i j)
    (h : Through p q i j x w) : z = w := by
  rcases g.only r d h.path (JointMixedCoordinates.terminal r d
    (connectedComponentIn_subset _ _ h.path)) with e|e
  · exact (one_ne_zero (congrArg Prod.fst e)).elim
  exact congrArg Prod.snd e.symm

theorem Through.at_one (g : Through p q i j x z) (d : Directed q i j) :
    i ∈ JointMixedMeeting.through p q j z :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨d.ne,Finset.mem_univ _⟩,1,zero_lt_one,
    by simpa [load] using g.last⟩

theorem reduced_root {P : Fin (m+1) → Space} {Q : Fin (m+1) → ℝ}
    {a b : Fin (m+1)} (r : Ready P Q) (d : Directed Q a b) (g : Through P Q a b x z) :
    z ∈ JointWeakDeleteIndex.all (reduced P Q a b).1 (reduced P Q a b).2 :=
  ((after r d).zeros _).mpr ((finish r d).mpr g.last)

variable [NeZero n]

theorem nonnegative (arc : Arc p q i j x y k L h) {u} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ (h u).1 := by
  rcases hu.1.eq_or_lt with e|lo
  · simp [← e,arc.first]
  rcases hu.2.eq_or_lt with e|hi
  · simp [e,arc.last]
  exact (arc.positive u ⟨lo,hi⟩).le

theorem along (arc : Arc p q i j x y k L h) {D : Set ℝ}
    (inc : D ⊆ Icc 0 1) (pc : IsPreconnected D) (limit : ∀ u ∈ D, (h u).1 ≤ 1)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (start : h a = (0,w)) :
    h b ∈ component p q i j w := by
  have sub : h '' D ⊆ surface p q (merge q i j) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨nonnegative arc (inc hu),limit u hu⟩,Or.inl (arc.zero _ (inc hu))⟩
  exact (pc.image h (arc.cont.mono inc)).subset_connectedComponentIn
    (show ((0:ℝ),w) ∈ h '' D from ⟨a,ha,start⟩) sub (mem_image_of_mem h hb)

theorem cross (arc : Arc p q i j x y k L h) (rx : Equilibrium p q x) (ry : Equilibrium p q y)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (above : 1 < (h c).1) :
    ∃ z w, z ≠ w ∧ Through p q i j x z ∧ Through p q i j y w := by
  obtain ⟨a,b,lo,ac,cb,hi,ea,eb,fa,fb⟩ := JointBridgeInterval.exits
    (t := fun u => (h u).1) (continuous_fst.comp_continuousOn arc.cont)
    (by rw [arc.first]) (by rw [arc.last]) hc above
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨lo.le,ac.le.trans hc.2⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans cb.le,hi.le⟩
  have finish' (u) (hu : u ∈ Icc (0:ℝ) 1) (e : (h u).1 = 1) :
      Equilibrium p (merge q i j) (h u).2 := by
    simpa [e,load] using arc.zero u hu
  refine ⟨(h a).2,(h b).2,?_,⟨rx,finish' a ha ea,?_⟩,ry,finish' b hb eb,?_⟩
  · intro bad
    exact (ac.trans cb).ne ((arc.ordered a ha).symm.trans
      ((congrArg _ (show h a = h b from Prod.ext (ea.trans eb.symm) bad)).trans
        (arc.ordered b hb)))
  · have step := along arc (Icc_subset_Icc_right ha.2) isPreconnected_Icc fa
      (left_mem_Icc.mpr lo.le) (right_mem_Icc.mpr lo.le) arc.first
    exact (show h a = (1,(h a).2) from Prod.ext ea rfl) ▸ step
  have step := along arc (Icc_subset_Icc_left hb.1) isPreconnected_Icc fb
    (right_mem_Icc.mpr hi.le) (left_mem_Icc.mpr hi.le) arc.last
  exact (show h b = (1,(h b).2) from Prod.ext eb rfl) ▸ step

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeEnd
