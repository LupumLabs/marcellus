import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSharedRegion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridorSigns

/-! # Pairs internal to a common initial region and pairs leaving it

Even one internal pair forces high minority occupancy there on
the original array. A pair to another initial region forces many
departures of the same sign. A departing component must cross the
original force or determinant threshold somewhere in space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStatic

open Electrostatics Index Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedScales JointMixedMinority JointMixedLocus
open JointMixedMate JointMixedWalk JointMixedWalkCopies JointMixedRepeat JointMixedStationary
open JointMixedSharedRegion JointMixedComponent JointMixedRegularTest JointMixedTolerance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m a k l L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {x y : Space}

def localStarts (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (i : Fin n)
    (F : Finset (Edge n)) (L : ℕ) (x : Space) :=
  T.filter fun z => i ∈ donors T z F ∧ z ∈ cell p q L x

theorem copies (h : Family p q j T I k a (m+1) F) (le : l ≤ a) (hx : i ∈ donors T x F) :
    let L := bits n l
    ∃ U : Finset Space, n^(JointMixedScaleBudget.order a - 3*l) < U.card ∧
      ∀ y ∈ U, y ∈ localStarts p q T i F L x ∧ plus p q y = plus p q x ∧
        (cell p q L (mate p q i j y) = cell p q L x ↔
          cell p q L (mate p q i j x) = cell p q L x) := by
  obtain ⟨U,large,ok⟩ := JointMixedWalkCopies.copies h le (r := 0) (Nat.zero_le _) hx Fin.elim0
  refine ⟨U,large,?_⟩
  intro y hy
  have g := ok y hy
  have use := g.used (stay (m+1) 0) none
  rw [begin_at,begin_at] at use
  have inCell := g.same ▸ JointMixedSharedRegion.seated g.inside
  refine ⟨Finset.mem_filter.mpr ⟨g.kept,use hx,inCell⟩,?_,?_⟩
  · simpa only [begin_at] using g.signs (stay (m+1) 0)
  simpa only [JointMixedWalk.next,begin_at,g.same,donor,Option.elim_none] using g.regions (step m none) (stay (m+1) 0)

theorem internal (ready : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : Family p q j T I k a (m+1) F) (le : l ≤ a) (hx : i ∈ donors T x F)
    (together : cell p q (bits n l) (mate p q i j x) = cell p q (bits n l) x) :
    n^(JointMixedScaleBudget.order a - 3*l) <
      minorityCount p q (localStarts p q T i F (bits n l) x) := by
  let V := localStarts p q T i F (bits n l) x
  have sub := h.mixed.trans (JointMixedScales.sub hi)
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp
    (JointMixedNetwork.member.mp (sub (used ready big sub hx).2.2.2.2)).1).1,big i⟩
  obtain ⟨U,large,ok⟩ := copies h le hx
  have use (y) (hy : y ∈ U) : i ∈ donors T y F := (Finset.mem_filter.mp (ok y hy).1).2.1
  have active (y) (hy : y ∈ U) := used ready big sub (use y hy)
  have both (y) (hy : y ∈ U) : mate p q i j y ∈ V := by
    obtain ⟨_,keep,mem,_⟩ := active y hy
    refine Finset.mem_filter.mpr ⟨keep,mem,?_⟩
    rw [← (ok y hy).2.2.mpr together]
    obtain ⟨e,he,_⟩ := Finset.mem_image.mp mem
    obtain ⟨edge,start⟩ := Finset.mem_filter.mp he
    exact JointMixedSharedRegion.seated (JointMixedRepeatRoots.initial ready h.toAtScales edge start le)
  refine large.trans_le (le_trans ?_ (JointMixedCorridorSigns.upper p q i j V))
  rw [cardinality ready dir]
  refine Finset.card_le_card_of_injOn (component p q i j) ?_ ?_
  · intro y hy
    refine (JointMixedMinority.member ready dir).mpr ?_
    rcases (active y hy).1 with link|link
    · exact ⟨_,(ok y hy).1,_,both y hy,link,rfl⟩
    exact ⟨_,both y hy,_,(ok y hy).1,link,
      connectedComponentIn_eq (JointMixedMate.ends ready dir (active y hy).1).2⟩
  intro y hy z hz eq
  exact unique ready dir (active y hy).1 (active z hz).1
    ((ok y hy).2.1.trans (ok z hz).2.1.symm) eq

theorem exits (ready : Ready p q) (dir : Directed q i j) (h : Paired p q i j x y)
    (apart : cell p q L y ≠ cell p q L x) :
    ∃ w ∈ component p q i j x, w.2 ∉ near p q (tol L) := by
  by_contra! bad
  obtain ⟨root,seat⟩ := JointMixedMate.ends ready dir h
  have sub : Prod.snd '' component p q i j x ⊆ near p q (tol L) := by
    rintro _ ⟨w,hw,rfl⟩
    exact bad w hw
  have same := ((complete ready dir root).2.2.image Prod.snd continuous_snd.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem Prod.snd (JointMixedLocus.seated root i j)) sub
  exact apart (connectedComponentIn_eq (same (mem_image_of_mem Prod.snd seat))).symm

theorem external (ready : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : Family p q j T I k a (m+1) F) (le : l ≤ a) (hx : i ∈ donors T x F)
    (apart : cell p q (bits n l) (mate p q i j x) ≠ cell p q (bits n l) x) :
    let L := bits n l
    ∃ U : Finset Space, n^(JointMixedScaleBudget.order a - 3*l) < U.card ∧
      ∀ y ∈ U, y ∈ localStarts p q T i F L x ∧ plus p q y = plus p q x ∧
        mate p q i j y ∉ cell p q L x ∧
        ∃ w ∈ component p q i j y, w.2 ∉ near p q (tol L) := by
  have sub := h.mixed.trans (JointMixedScales.sub hi)
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp
    (JointMixedNetwork.member.mp (sub (used ready big sub hx).2.2.2.2)).1).1,big i⟩
  obtain ⟨U,large,ok⟩ := copies h le hx
  refine ⟨U,large,?_⟩
  intro y hy
  obtain ⟨keep,sign,iff⟩ := ok y hy
  obtain ⟨_,use,inside⟩ := Finset.mem_filter.mp keep
  have ne := mt iff.mp apart
  refine ⟨keep,sign,fun hit => ne (connectedComponentIn_eq hit).symm,?_⟩
  exact exits ready dir (used ready big sub use).1
    (fun eq => ne (eq.trans (connectedComponentIn_eq inside).symm))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStatic
