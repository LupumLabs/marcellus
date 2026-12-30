import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeRequest

/-! # Distinct shortened roots across the common receiver star

Each request that overran the physical interval supplies two different
final roots. Within a donor the offered pairs are disjoint. In space
any position can be offered by at most two donors. Hall's theorem
gives a simultaneous assignment, one different position per request.
The actual shortened array for each assignment is recorded.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAssign

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar JointOrderStar
open JointBridgeEnd JointBridgeRequest JointMixedMeeting JointCycleEnds Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y z : Space} {e f : Name n}

def Offer {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (e : Name n) (z : Space) :=
  ∃ x ∈ endsOf e, Through p q e.1 j x z

theorem offers (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (e : ↥(missed p q j T F m)) :
    ∃ S : Finset Space, S.card = 2 ∧ ∀ z ∈ S, Offer p q j e.val z := by
  obtain ⟨u,v,ne,left,right⟩ := returned r big sub good e.property
  refine ⟨{u,v},by simp [ne],?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq|mem
  · exact ⟨_,mem_insert_self ..,eq.symm ▸ left⟩
  exact ⟨e.val.2.2,by simp [endsOf],(mem_singleton.mp mem).symm ▸ right⟩

theorem distinct (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (he : e ∈ missed p q j T F m)
    (hf : f ∈ missed p q j T F m) (same : e.1 = f.1)
    (a : Offer p q j e z) (b : Offer p q j f z) : e = f := by
  obtain ⟨u,hu,first⟩ := a
  obtain ⟨v,hv,second⟩ := b
  have here := (mem_filter.mp he).1
  have there := (mem_filter.mp hf).1
  rw [same] at first
  have eq := first.once r (direct big there) second
  exact once r big sub good here there same hu (eq.symm ▸ hv)

private theorem hall (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F)
    (P : ↥(missed p q j T F m) → Finset Space) (two : ∀ a, (P a).card = 2)
    (offered : ∀ a, ∀ u ∈ P a, Offer p q j a.val u)
    (S : Finset ↥(missed p q j T F m)) : S.card ≤ (S.biUnion P).card := by
  let label (a : Σ _ : ↥(missed p q j T F m), Space) : Σ _ : Space, Fin n := ⟨a.2,a.1.val.1⟩
  have h : (S.sigma P).card ≤ ((S.biUnion P).sigma (through p q j)).card := by
    refine card_le_card_of_injOn label ?_ ?_
    · rintro ⟨a,z⟩ ha
      obtain ⟨inS,hz⟩ := mem_sigma.mp ha
      obtain ⟨_,_,g⟩ := offered a z hz
      exact mem_sigma.mpr ⟨mem_biUnion.mpr ⟨a,inS,hz⟩,
        g.at_one (direct big (mem_filter.mp a.property).1)⟩
    rintro ⟨a,z⟩ ha ⟨b,w⟩ hb eq
    have id : z = w := congrArg Sigma.fst eq
    subst w
    have name : a.val.1 = b.val.1 := congrArg (fun u : Σ _ : Space, Fin n => u.2) eq
    have ab : a = b := Subtype.ext (distinct r big sub good a.property b.property name
      (offered a z (mem_sigma.mp ha).2) (offered b z (mem_sigma.mp hb).2))
    rw [ab]
  rw [card_sigma,card_sigma] at h
  have b := h.trans (sum_le_sum fun z _ => JointMixedMeeting.bound r j z)
  simp only [two,sum_const,smul_eq_mul] at b
  omega

theorem assign (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    ∃ g : ↥(missed p q j T F m) → Space, Function.Injective g ∧
      ∀ a, Offer p q j a.val (g a) := by
  choose P two offered using offers r big sub good
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp
    (hall r big sub good P two offered)
  exact ⟨g,inj,fun a => offered a _ (mem a)⟩

theorem shortened {a : ℕ} {P : Fin (a+1) → Space} {Q : Fin (a+1) → ℝ}
    {b : Fin (a+1)} {G : Finset (Edge (a+1))} (r : Ready P Q) (big : Hub Q b)
    (sub : G ⊆ pool P Q b T) (good : Good P Q b T m G) :
    ∃ g : ↥(missed P Q b T G m) → Space, Function.Injective g ∧
      ∀ u, Offer P Q b u.val (g u) ∧
        g u ∈ JointWeakDeleteIndex.all (reduced P Q u.val.1 b).1 (reduced P Q u.val.1 b).2 := by
  obtain ⟨g,inj,h⟩ := assign r big sub good
  refine ⟨g,inj,fun u => ⟨h u,?_⟩⟩
  obtain ⟨_,_,path⟩ := h u
  exact reduced_root r (direct big (mem_filter.mp u.property).1) path

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAssign
