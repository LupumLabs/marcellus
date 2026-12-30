import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShared

/-! # A common initial region supplies whole pairs to every selected donor

The region of the original array embeds at time zero into each
moving band. Every copied starting label carries its whole true
component with it. All these components are distinct within a donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSharedRegion

open Electrostatics Conditioned Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteSpine JointWeakDeleteMerge JointMixedStar JointMixedCorridor
open JointMixedMinority JointMixedNetwork JointMixedScales JointMixedRepeat JointMixedScaleBudget
open JointMixedMate JointMixedWalk JointMixedShared JointMixedStationary JointMixedLocus
open JointMixedRegularTest JointMixedTolerance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n r m a k L l : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T U : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)}
  {x y : Space} {D : Fin r → Fin n}

theorem widen {s t : ℝ} (low : 0 < s) (le : s ≤ t) :
    near p q s ⊆ near p q t := by
  rintro z ⟨⟨off,force⟩,det⟩
  have pos : 0 ≤ scale p q z :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans force.le) low
  exact ⟨⟨off,force.trans_le (mul_le_mul_of_nonneg_right le pos)⟩,
    det.trans_le (mul_le_mul_of_nonneg_right le (pow_nonneg (JointMixedLinear.slope_nonneg ..) _))⟩

theorem seated (hy : y ∈ small p q L) : y ∈ cell p q L y :=
  mem_connectedComponentIn (widen (by positivity)
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 1024)) hy)

theorem lift (hy : y ∈ cell p q L x) (Q : Fin n → ℝ) :
    ((0:ℝ),y) ∈ connectedComponentIn (band p q Q L) (0,x) := by
  let f := fun z : Space => ((0:ℝ),z)
  have sub : f '' near p q (tol L) ⊆ band p q Q L := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨le_rfl,zero_lt_one⟩,by simpa [f,load]⟩
  have hx : x ∈ near p q (tol L) := connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩
  exact connectedComponentIn_mono _ sub
    ((show Continuous f by fun_prop).mapsTo_connectedComponentIn hx hy)

theorem route (ready : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : Family p q j T I k a m F) (le : l ≤ a)
    (hy : y ∈ cell p q (bits n l) x) (use : i ∈ donors T y F) :
    component p q i j y ⊆ connectedComponentIn (band p q (merge q i j) (bits n l)) (0,x) := by
  have active := used ready big (h.mixed.trans (sub hi)) use
  have tr := track ready big hi h.toAtScales active.2.2.2.2
    (includes n le) (pow_pos (NeZero.pos n) _)
  have weak : tol (10*n^l+86) ≤ tol (bits n l) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold bits; omega))
  have inc : component p q i j y ⊆ band p q (merge q i j) (bits n l) :=
    fun _ hz => ⟨(tr.2 hz).1,widen (pos _) weak (tr.2 hz).2⟩
  rw [connectedComponentIn_eq (lift hy (merge q i j))]
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp
    (JointMixedNetwork.member.mp (h.mixed.trans (sub hi) active.2.2.2.2)).1).1,big i⟩
  exact tr.1.2.subset_connectedComponentIn (JointMixedLocus.seated
    (JointMixedMate.ends ready dir active.1).1 i j) inc

omit [NeZero n] in
theorem unique {u v : Space} (ready : Ready p q) (dir : Directed q i j)
    (left : Paired p q i j x u) (right : Paired p q i j y v)
    (sign : plus p q x = plus p q y) (eq : component p q i j x = component p q i j y) :
    x = y := by
  have en := JointMixedMate.ends ready dir left
  have cur : ((0:ℝ),y) ∈ component p q i j x :=
    eq.symm ▸ JointMixedLocus.seated (JointMixedMate.ends ready dir right).1 _ _
  rcases (JointMixedComponent.exhausted ready dir en.1 (other left) en.2).1 y cur with h|h
  · exact h.symm
  exact ((JointMixedMate.opposite left) (sign.trans (congrArg (plus p q) h))).elim

theorem count (ready : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : Family p q j T I k a m F) (le : l ≤ a)
    (all : ∀ y ∈ U, Shared p q j i T D F (bits n l) x y) (s : Slot r) :
    let d := donor i D s
    let W := connectedComponentIn (band p q (merge q d j) (bits n l)) (0,x)
    U.card ≤ ((slice F d).filter (fun C => C ⊆ W)).card := by
  let d := donor i D s
  have use (y) (hy : y ∈ U) : d ∈ donors T y F := (all y hy).all s
  have active (y) (hy : y ∈ U) := used ready big (h.mixed.trans (sub hi)) (use y hy)
  refine Finset.card_le_card_of_injOn (component p q d j) ?_ ?_
  · intro y hy
    have hy' := (all y hy).same ▸ seated (all y hy).inside
    exact Finset.mem_filter.mpr ⟨in_slice.mpr (active y hy).2.2.2.2,
      route ready big hi h le hy' (use y hy)⟩
  intro y hy z hz eq
  have dir : Directed q d j := ⟨(Finset.mem_erase.mp
    (JointMixedNetwork.member.mp (h.mixed.trans (sub hi) (active y hy).2.2.2.2)).1).1,big d⟩
  exact unique ready dir (active y hy).1 (active z hz).1
    ((all y hy).sign.trans (all z hz).sign.symm) eq

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSharedRegion
