import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSection

/-! # Small excursions stay inside one initial region

Use the same initial force and determinant test for every transfer.
An entire surviving component with a sufficiently small excursion
projects into one initial cell. The minority threshold there counts
distinct retained starts from the very same donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedConfinement

open Electrostatics Conditioned Index Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedNetwork JointMixedStar JointMixedScales
open JointMixedMinority JointMixedRegularTest JointMixedStationary JointMixedRepeat
open JointMixedScaleBudget JointMixedMate JointMixedComponent JointMixedLocus JointMixedExcursion
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k a l m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {τ : ℝ} {e : Edge n}
  {w : ℝ × Space}

def level (n l : ℕ) := tol (bits n l + 16)

theorem original (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n a) F) (le : l ≤ a) (he : e ∈ F) (hw : w ∈ e.2)
    (low : ‖field p q w.2‖ ≤ level n l * scale p q w.2) :
    w.2 ∈ JointMixedTolerance.near p q (tol (bits n l)) := by
  obtain ⟨mem,mix⟩ := Finset.mem_sigma.mp (h.mixed he)
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  obtain ⟨x,_,y,_,paired,eq⟩ := (member r d).mp mix
  have ha : w ∈ component p q e.1 j x := eq ▸ hw
  obtain ⟨lt,root⟩ := (exhausted r d paired.1 (distinct paired) ((link r d).mp paired).2.2.2).2 w ha
  have same : tol (10*n^l+86) = tol (bits n l)/1024 := by
    rw [tol,tol,show 10*n^l+86 = bits n l + 10 by unfold bits; omega,pow_add,mul_inv]
    norm_num [div_eq_mul_inv]
  have fine : level n l < tol (bits n l)/32768 := by
    rw [level,tol,tol,pow_add,mul_inv]
    linarith only [show 0 < ((2:ℝ)^(bits n l))⁻¹ by positivity]
  refine JointMixedReturn.original d (connectedComponentIn_subset _ _ ha).1.1 lt.le
    (pos _) root ?_ (low.trans_lt (mul_lt_mul_of_pos_right fine
      (Resolution.Component.scale_positive ⟨e.1,r.prepared.active _⟩ root.1)))
  simpa only [probe,same] using JointMixedCorridor.thin h he (includes n le)
    (pow_pos (NeZero.pos n) _) hw

def inCell (T : Finset Space) (U : Set Space) := T.filter (· ∈ U)

def crowded (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (a l : ℕ) :=
  (cells p q T l).filter fun U => n^(order a - 3*l) < minorityCount p q (inCell T U)

theorem confined (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : JointMixedWalk.Family p q j T I k a (m+1) F) (le : l ≤ a) (he : e ∈ F)
    (small : τ ≤ level n l) (low : ¬ above p q τ e.2) :
    ∃ U ∈ crowded p q T a l, Prod.snd '' e.2 ⊆ U ∧ e ∈ pool p q j (inCell T U) := by
  obtain ⟨mem,mix⟩ := Finset.mem_sigma.mp (h.mixed he)
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  obtain ⟨x,hx,y,hy,paired,eq⟩ := (member r d).mp mix
  have start : ((0:ℝ),x) ∈ e.2 := eq.symm ▸ seated paired.1 _ _
  have stop : ((0:ℝ),y) ∈ e.2 := eq.symm ▸ ((link r d).mp paired).2.2.2
  let U := cell p q (bits n l) x
  have near : Prod.snd '' e.2 ⊆ JointMixedTolerance.near p q (tol (bits n l)) := by
    rintro _ ⟨w,hw,rfl⟩
    have off := ((JointMixedCorridor.track r big hi h.toAtScales he (includes n le)
      (pow_pos (NeZero.pos n) _)).2 hw).2.1.1
    exact original r big hi h.toAtScales le he hw
      ((le_of_not_gt fun gt => low ⟨w,hw,gt⟩).trans (mul_le_mul_of_nonneg_right small
        (Resolution.Component.scale_positive ⟨e.1,r.prepared.active _⟩ off).le))
  have con : IsPreconnected e.2 := by rw [eq]; exact isPreconnected_connectedComponentIn
  have cover : Prod.snd '' e.2 ⊆ U := (con.image _ continuous_snd.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem Prod.snd start) near
  have xt : x ∈ starts T e.2 := Finset.mem_filter.mpr ⟨hx,start⟩
  have name : U ∈ cells p q T l := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
    ⟨hx,JointMixedRepeatRoots.initial r h.toAtScales he xt le⟩,rfl⟩
  have use : e.1 ∈ donors T x F := Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,xt⟩,rfl⟩
  have ey : y ∈ U := cover (mem_image_of_mem Prod.snd stop)
  have same : cell p q (bits n l) (mate p q e.1 j x) = U := by
    rw [JointMixedMate.eq r d (Or.inl paired)]
    exact (connectedComponentIn_eq ey).symm
  have many := JointMixedStatic.internal r big hi h le use same
  have sub : JointMixedStatic.localStarts p q T e.1 F (bits n l) x ⊆ inCell T U := by
    intro z hz
    obtain ⟨keep,_,inside⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨keep,inside⟩
  refine ⟨U,Finset.mem_filter.mpr ⟨name,many.trans_le ?_⟩,cover,
    JointMixedNetwork.member.mpr ⟨hi mem,(member r d).mpr
      ⟨x,Finset.mem_filter.mpr ⟨hx,cover (mem_image_of_mem Prod.snd start)⟩,y,
        Finset.mem_filter.mpr ⟨hy,ey⟩,paired,eq⟩⟩⟩
  exact min_le_min (Finset.card_le_card (Finset.filter_subset_filter _ sub))
    (Finset.card_le_card (Finset.filter_subset_filter _ sub))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedConfinement
