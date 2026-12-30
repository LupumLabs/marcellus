import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleBudget

/-! # What must happen at every fold of every surviving pair -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleProfile

open Electrostatics SignSpread FoldSpectral JointMixedNetwork JointMixedStar
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedScales JointMixedScaleBudget JointMixedMinority JointMixedRegions
open JointMixedComponent JointMixedResolved JointMixedThreshold
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k a l : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {e : Edge n}
  {w : ℝ × Space}

theorem many (h : AtScales p q j T I k (tests n a) F) (he : e ∈ F)
    (le : l ≤ a) (hw : w ∈ e.2) (s : w ∈ singular p q (merge q e.1 j)) :
    n^(order a-3*l) < ((slice F e.1).filter (visiting p q e.1 j (10*n^l+86)
      (zone p q e.1 j (10*n^l+86) w))).card :=
  h.folds e he _ (includes n le) _ ⟨w,hw,s,rfl⟩

/-- A surviving component has no fold with the four-row gain at any
precision covered by this probe, independently of the other folds. -/
theorem unresolved (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n a) F) (he : e ∈ F) (le : l ≤ a) (hw : w ∈ e.2) :
    ¬ RegularAt p q e.1 j (10*n^l+86) w := by
  intro g
  have d : Directed q e.1 j :=
    ⟨(Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed he)).1)).1,big e.1⟩
  have count := many h he le hw g.1
  have low := (Nat.one_le_pow (order a-3*l) n (Nat.pos_of_ne_zero (NeZero.ne n))).trans_lt count
  apply low.not_ge
  apply Finset.card_le_one.mpr
  intro C hc D hd
  obtain ⟨c,v⟩ := Finset.mem_filter.mp hc
  obtain ⟨d',u⟩ := Finset.mem_filter.mp hd
  have x := (Finset.mem_filter.mp (Finset.mem_sigma.mp (h.mixed (in_slice.mp c))).2).1
  have y := (Finset.mem_filter.mp (Finset.mem_sigma.mp (h.mixed (in_slice.mp d'))).2).1
  exact shared x y (alone (r.prepared.active e.1) d g v) (alone (r.prepared.active e.1) d g u)

theorem fails (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n a) F) (he : e ∈ F) :
    ¬ Pass p q e.1 j e.2 (n^a) := by
  rintro ⟨w,hw,s,E,frame,checks⟩
  have live := active (r.prepared.active e.1)
    (Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed he)).1)).1
  exact unresolved r big hi h he le_rfl hw
    ⟨s,5*n^a+16,by omega,JointMixedPhysical.controlled s live frame checks⟩

/-- Although a finite common threshold exists, a component surviving
the simultaneous tests needs more than n^a bits at every fold. -/
theorem precision (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n a) F) (he : e ∈ F)
    (hw : w ∈ e.2) (s : w ∈ singular p q (merge q e.1 j)) {E : Axes}
    (frame : Frame (fderiv ℝ (field p (load q (merge q e.1 j) w.1)) w.2) E) :
    let a' := load q (merge q e.1 j) w.1
    let b := merge q e.1 j - q
    Weak p a' b w.2 (E 1) (n^a) ∧
    ∃ m : ℕ, n^a < m ∧ JointMixedChecks.Checks p a' b w.2 (E 1) (2^m) := by
  have d : Directed q e.1 j :=
    ⟨(Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed he)).1)).1,big e.1⟩
  have bad := fails r big hi h he
  obtain ⟨m,g⟩ := JointMixedPrecision.finite r d s frame
  refine ⟨weak bad hw s frame,m,?_,g⟩
  by_contra! le
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le
  have gp := Resolution.SplitScale.gap_pos s.2.1.1
  exact bad ⟨w,hw,s,E,frame,g.change.trans (by gcongr),g.transverse.trans (by gcongr),
    g.axial.trans (by gcongr)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleProfile
