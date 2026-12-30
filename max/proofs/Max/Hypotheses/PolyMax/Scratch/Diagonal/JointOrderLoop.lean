import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCapacity

/-! # A visible transfer cannot leave its original small-field cell

This covers movement inside the edge as well as the two ends. In
the given packing such an initial edge must be a loop. A two-cell
exchange can only use an invisible donor at the retained edge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLoop

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointMixedMate JointMixedLocus JointMixedRegularTest JointOrderScale
open JointOrderStar JointOrderSides JointCycleFlux JointCycleEnds JointCycleJoin Set
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {k : Axis} {T : Finset Space}

theorem inside (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (out : x ∉ bad p q j T m) (vis : Visible p q (merge q i j) k m x)
    (le : L ≤ m) : Prod.snd '' component p q i j x ⊆ cell p q L x := by
  have rx := (ends r d pair).1
  have stay := (JointOrderMates.single r d pair tx out vis).1.2
  have pc := (complete r d rx).2.2.image Prod.snd continuous_snd.continuousOn
  refine pc.subset_connectedComponentIn (mem_image_of_mem Prod.snd (seated rx i j)) ?_
  rintro _ ⟨w,hw,rfl⟩
  have st := stay w hw
  exact ⟨st.1,st.2.trans_le (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le)
    (Resolution.Component.scale_positive ⟨i,r.prepared.active i⟩ st.1).le)⟩

theorem both (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (ty : y ∈ T) (ox : x ∉ bad p q j T (2*n^17))
    (oy : y ∉ bad p q j T (2*n^17))
    (vis : Bright p q j x i ∨ Bright p q j y i) (le : L ≤ 2*n^17) :
    cell p q L x = cell p q L y ∧ Prod.snd '' component p q i j x ⊆ cell p q L x := by
  have go {a b} (h : Paired p q i j a b) (ta : a ∈ T) (o : a ∉ bad p q j T (2*n^17))
      (v : Bright p q j a i) :
      cell p q L a = cell p q L b ∧ Prod.snd '' component p q i j a ⊆ cell p q L a := by
    obtain ⟨l,hl⟩ := v
    have v' : Visible p q (merge q i j) l (2*n^17) a :=
      (mul_le_mul_of_nonneg_right (JointOrderPivot.mono (by omega : n^17 ≤ 2*n^17))
        (pow_nonneg (JointMixedLinear.slope_nonneg p q a) 3)).trans hl
    have sub := inside r d h ta o v' le
    exact ⟨connectedComponentIn_eq (sub (mem_image_of_mem Prod.snd (ends r d h).2)),sub⟩
  rcases vis with v|v
  · exact go pair tx ox v
  obtain ⟨eq,sub⟩ := go (JointMixedMate.reverse pair) ty oy v
  have same : component p q i j x = component p q i j y :=
    connectedComponentIn_eq (ends r d pair).2
  exact ⟨eq.symm,by rw [same,← eq]; exact sub⟩

section
variable [NeZero m] {P : Fin (m+1) → Space} {Q : Fin (m+1) → ℝ}
  {u v : Fin (m+1)} {r : Ready P Q} {d : Directed Q u v}
  {B : Book r d L} {a : B.Slot} {z w : old P Q}

theorem loop (h : B.Initial a z w) (tz : z.val ∈ T) (tw : w.val ∈ T)
    (oz : z.val ∉ bad P Q v T (2*(m+1)^17)) (ow : w.val ∉ bad P Q v T (2*(m+1)^17))
    (vis : Bright P Q v z.val u ∨ Bright P Q v w.val u) (le : L ≤ 2*(m+1)^17) :
    B.succ a = a ∧ Prod.snd '' B.block a ⊆ cell P Q L z.val := by
  obtain ⟨eq,sub⟩ := both r d (Or.inl h.link) tz tw oz ow vis le
  exact ⟨h.loop.mpr eq,by rw [h.block_eq]; exact sub⟩

end
end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLoop
