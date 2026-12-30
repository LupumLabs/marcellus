import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScales
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTrapped

/-! # Crowding along entire components, including both initial roots

Use the relative force and determinant tests also at time zero.
A surviving mixed component is wholly in one connected region.
All surviving components sharing any fold region with it are
wholly inside that same region, with disjoint pairs of starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridor

open Electrostatics Conditioned Set
open JointWeakDeleteTips JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteSpine
open JointMixedNetwork JointMixedScales JointMixedMinority JointMixedRegions JointMixedStar
open JointMixedComponent JointMixedLocus JointMixedRegularTest JointMixedTolerance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {S : Tests} {F : Finset (Edge n)}
  {e : Edge n} {a : ℕ × ℕ} {w : ℝ × Space}

def band (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) :=
  {w : ℝ × Space | w.1 ∈ Ico (0:ℝ) 1 ∧ w.2 ∈ near p (load q Q w.1) (tol m)}

theorem thin (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2)
    (hw : w ∈ e.2) :
    let b := load q (merge q e.1 j) w.1
    |(fderiv ℝ (field p b) w.2).det| < tol a.1 * slope p b w.2 ^ 3 :=
  lt_of_not_ge fun g => h.quiet e he a ha pos (Or.inl ⟨w,hw,g⟩)

theorem time_thin (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2)
    (hw : w ∈ e.2) (ht : 0 < w.1) (v : SignSpread.EventModel.Axis) :
    let Q := merge q e.1 j
    |JointMixedSliceChannel.minor p q Q v w| < tol a.1 * slope p (load q Q w.1) w.2 ^ 3 := by
  obtain ⟨mem,mix⟩ := Finset.mem_sigma.mp (h.mixed he)
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  obtain ⟨x,_,y,_,l,eq⟩ := (member r d).mp mix
  have hx : w ∈ component p q e.1 j x := eq ▸ hw
  obtain ⟨lt,root⟩ := (exhausted r d l.1 (distinct l) ((link r d).mp l).2.2.2).2 w hx
  exact lt_of_not_ge fun g => h.quiet e he a ha pos (Or.inr ⟨v,w,hw,⟨ht,lt⟩,root,g⟩)

theorem track (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2) :
    IsConnected e.2 ∧ e.2 ⊆ band p q (merge q e.1 j) a.1 := by
  obtain ⟨mem,mix⟩ := Finset.mem_sigma.mp (h.mixed he)
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  obtain ⟨x,_,y,_,l,eq⟩ := (member r d).mp mix
  refine ⟨eq.symm ▸ (complete r d l.1).2,fun w hw => ?_⟩
  have hx : w ∈ component p q e.1 j x := eq ▸ hw
  obtain ⟨lt,root⟩ := (exhausted r d l.1 (distinct l) ((link r d).mp l).2.2.2).2 w hx
  have live : ∃ i, load q (merge q e.1 j) w.1 i ≠ 0 := by
    refine ⟨e.1,?_⟩
    have val : load q (merge q e.1 j) w.1 e.1 = (1-w.1) * q e.1 := by
      simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
        JointWeakDeleteMerge.zero _ d.ne]
      ring
    rw [val]
    exact mul_ne_zero (sub_pos.mpr lt).ne' (r.prepared.active _)
  exact ⟨⟨(connectedComponentIn_subset _ _ hx).1.1,lt⟩,
    Resolution.Barrier.root_mem live root (JointMixedRegularTest.pos _),thin h he ha pos hw⟩

theorem common (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2)
    (hw : w ∈ e.2) :
    let U := connectedComponentIn (band p q (merge q e.1 j) a.1) w
    e.2 ⊆ U ∧ a.2 < ((slice F e.1).filter (fun C => C ⊆ U)).card := by
  let B := band p q (merge q e.1 j) a.1
  have path := track r big hi h he ha pos
  have sub : e.2 ⊆ connectedComponentIn B w := path.1.2.subset_connectedComponentIn hw path.2
  obtain ⟨mem,mix⟩ := Finset.mem_sigma.mp (h.mixed he)
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp (hi mem)).1,big _⟩
  obtain ⟨v,hv,s,_⟩ := JointMixedMinority.fold r d mix
  have many := h.folds e he a ha _ (show visiting p q e.1 j a.1
    (zone p q e.1 j a.1 v) e.2 from ⟨v,hv,s,rfl⟩)
  refine ⟨sub,many.trans_le (Finset.card_le_card ?_)⟩
  intro C hc
  obtain ⟨f,z,hz,g,eq⟩ := Finset.mem_filter.mp hc
  have enter : z ∈ zone p q e.1 j a.1 v := by
    rw [← eq]
    exact mem_connectedComponentIn (JointMixedRegions.inside (active (r.prepared.active _) d.ne)
      g (by positivity))
  have widen : JointMixedTube.tube p q (merge q e.1 j) (tol a.1) ⊆ B :=
    fun _ u => ⟨⟨u.1.1.le,u.1.2⟩,u.2⟩
  have zmem : z ∈ connectedComponentIn B w := by
    rw [connectedComponentIn_eq (sub hv)]
    exact connectedComponentIn_mono _ widen enter
  have pc := track r big hi h (in_slice.mp f) ha pos
  refine Finset.mem_filter.mpr ⟨f,?_⟩
  rw [connectedComponentIn_eq zmem]
  exact pc.1.2.subset_connectedComponentIn hz pc.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridor
