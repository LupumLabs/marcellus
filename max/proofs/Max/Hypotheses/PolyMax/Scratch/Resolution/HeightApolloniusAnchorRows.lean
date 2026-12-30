import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWord
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorCost

/-! # A retained population for simultaneous anchored tests

The tags are fixed before choosing a family of tube and column tests.
Every retained row has many companions in this same population for
each test, with both cells and marker positions held fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorRows

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness
open HeightApolloniusAnchorCost HeightApolloniusWord HeightApolloniusCluster Finset

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n d e b : ℕ} {A : Table n} {V W : Finset Space}
  {D : Option (Fin n) → Set Space} {f : Tags n} {a : Test n} {x : Space}

def Family (A : Table n) (e b : ℕ) (E : Finset (Test n)) :=
  E.card ≤ 2^(e/8) ∧ ∀ a ∈ E, Allowed A e b a

def Together (A : Table n) (e : ℕ) (f : Tags n) (E : Finset (Test n))
    (U : Finset Space) :=
  ∀ x ∈ U, ∀ a ∈ E, ∃ Y ⊆ U, x ∈ Y ∧ 2^(e/2) < Y.card ∧
    ∀ y ∈ Y, code A e f a y = code A e f a x

theorem retain (he : 8 ≤ e) (large : 2^e ≤ A.T.card)
    (live : TubeJoint.Together A.p A.q A.L A.T A.f e) (sub : V ⊆ A.T)
    (few : (A.T \ V).card ≤ 2^(e/4)) (tag : Tagging A V D b f)
    {E : Finset (Test n)} (fam : Family A e b E) :
    ∃ U ⊆ V, 2^(e/8)*(A.T \ U).card ≤ A.T.card ∧ Together A e f E U := by
  have bound := Retain.price (code A e f) E V (A.T.card/2^e * 2^(e/8))
    (fun a ha => HeightApolloniusWord.image_le (paid live sub tag (fam.2 a ha)))
  obtain ⟨U,inc,cost,all⟩ := Retain.retain (code A e f) E (2^(e/2)) V
  refine ⟨U,inc,?_,?_⟩
  · have total : (A.T \ U).card ≤ fee e A.T.card := by
      have atV := card_sdiff_add_card_eq_card sub
      have atU := card_sdiff_add_card_eq_card (inc.trans sub)
      have step := cost.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_left _ fam.1))) _)
      unfold fee
      omega
    exact (Nat.mul_le_mul_left _ total).trans (fraction he large)
  intro y hy a ha
  letI : DecidablePred (fun z => code A e f a z = code A e f a y) :=
    fun _ => Classical.propDecidable _
  refine ⟨_,?_,?_,all y hy a ha,?_⟩
  · exact filter_subset ..
  · exact mem_filter.mpr ⟨hy,rfl⟩
  exact fun _ h => (mem_filter.mp h).2

theorem cluster (tag : Tagging A V D b f) (sub : W ⊆ V) (hx : x ∈ W)
    (ok : Allowed A e b a) (eq : ∀ y ∈ W, code A e f a y = code A e f a x) :
    Cluster A D b a.2 W := by
  intro j hj
  have good := (tag j (ok.2.2.1 hj)).2
  refine ⟨f j x,(good x (sub hx)).1,?_⟩
  intro y hy
  have match' : f j y = f j x := TubeWords.same (congrArg Prod.snd (eq y hy)) hj
  rw [← match']
  exact (good y (sub hy)).2

theorem cells [NeZero n] (hard : Hard A d) (sub : W ⊆ A.T)
    (ok : Allowed A e b a) (eq : ∀ y ∈ W, code A e f a y = code A e f a x) :
    ArcJoint.Shared A e x a.1 W := by
  intro i hi y hy
  have match' : sites A e a.1 i y = sites A e a.1 i x :=
    TubeWords.same (congrArg Prod.fst (eq y hy)) hi
  change A.f y i ∈ sites A e a.1 i x
  rw [← match']
  have hit := hard.2.2.2.2.2.1.ends y (sub hy) i (ok.1 hi)
  exact mem_connectedComponentIn (EventTube.inside (EventZeros.event.mp hit.1).1 _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorRows
