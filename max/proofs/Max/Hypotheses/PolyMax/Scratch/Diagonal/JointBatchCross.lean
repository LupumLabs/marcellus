import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchThrough

/-! # A signed excursion beyond one protects two actual roots

Use the first and last hits of the shortened time. Both pieces
stay on the physical interval and both endpoints are regular.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCross

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open JointBatchSection JointBatchThrough
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

def Regular (p : Fin n → Space) (Q : Fin n → ℝ) :=
  ∀ x, Equilibrium p Q x → Nondegenerate p Q x

theorem stay (g : Line p q Q x y k h) {D : Set ℝ} (inc : D ⊆ Icc 0 1)
    (cp : IsCompact D) (pc : IsConnected D) (low : ∀ u ∈ D, (h u).1 ≤ 1)
    {b c : ℝ} (hb : b ∈ D) (hc : c ∈ D) (start : h b = (0,z)) (stop : (h c).1 = 1)
    (reg : Regular p Q) : Reach p q Q z (h c).2 := by
  have eq := g.zero c (inc hc)
  change Equilibrium p (load q Q (h c).1) (h c).2 at eq
  refine ⟨reg _ (by simpa [stop,load] using eq),h '' D,?_,cp.image_of_continuousOn
    (g.cont.mono inc),pc.image h (g.cont.mono inc),⟨_,hb,start⟩,⟨_,hc,Prod.ext stop rfl⟩⟩
  rintro _ ⟨u,hu,rfl⟩
  have hi := inc hu
  refine ⟨⟨?_,low u hu⟩,g.zero u hi,_,g.regular u hi⟩
  rcases hi.1.eq_or_lt with e|a
  · simp [← e,g.first]
  rcases hi.2.eq_or_lt with e|b
  · simp [e,g.last]
  exact (g.positive _ ⟨a,b⟩).le

theorem exits (g : Line p q Q x y k h) (reg : Regular p Q) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (high : 1 < (h u).1) :
    ∃ z v, z ≠ v ∧ Reach p q Q x z ∧ Reach p q Q y v := by
  obtain ⟨a,b,lo,ac,cb,hi,ea,eb,fa,fb⟩ := JointBridgeInterval.exits
    (t := fun u => (h u).1) (continuous_fst.comp_continuousOn g.cont)
    (by rw [g.first]) (by rw [g.last]) hu high
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨lo.le,ac.le.trans hu.2⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨hu.1.trans cb.le,hi.le⟩
  refine ⟨(h a).2,(h b).2,?_,?_,?_⟩
  · intro bad
    have same : h a = h b := Prod.ext (ea.trans eb.symm) bad
    exact (ac.trans cb).ne ((g.ordered a ha).symm.trans
      ((congrArg (progress k x y) same).trans (g.ordered b hb)))
  · exact stay g (Icc_subset_Icc_right ha.2) isCompact_Icc (isConnected_Icc lo.le)
      fa (left_mem_Icc.mpr lo.le) (right_mem_Icc.mpr lo.le) g.first ea reg
  exact stay g (Icc_subset_Icc_left hb.1) isCompact_Icc (isConnected_Icc hi.le)
    fb (right_mem_Icc.mpr hi.le) (left_mem_Icc.mpr hi.le) g.last eb reg

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCross
