import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRank

/-! # Pay only for events on one traversal of the physical interval

A continuous right inverse pulls the finite cover back to the
original time axis. Every trajectory, observation and population
count is kept in physical coordinates. Only the exceptional times
on the selected branch enter the price.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceChange

open Set JointSlicePanel JointSliceDouble JointSliceSweep JointSliceNetwork JointSliceCharge
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X σ ι α : Type*} [TopologicalSpace X] [Fintype σ] [Fintype ι]
  {D k b : ℕ} {J : Set ℝ} {C : α → Region X} {Y : ℝ → Set X} {T : Finset α} {w : α → ℝ × X}
  {S W : Region X} {ρ τ : ℝ → ℝ}

def lift (τ : ℝ → ℝ) (z : ℝ × X) := (τ z.1,z.2)

theorem transfer {F : Finset (Region X)} (ct : Continuous τ) (net : Network W (τ '' J) F) :
    ∃ G : Finset (Region X), G.card ≤ F.card ∧ Network (lift τ ⁻¹' W) J G := by
  have c : Continuous (lift τ (X := X)) := (ct.comp continuous_fst).prodMk continuous_snd
  refine ⟨F.image (Set.preimage (lift τ)),Finset.card_image_le,?_,?_,?_⟩
  · rintro z ⟨hz,hj⟩
    obtain ⟨A,ha,hit⟩ := net.cover (lift τ z) ⟨hz,mem_image_of_mem τ hj⟩
    exact ⟨_,Finset.mem_image_of_mem _ ha,hit⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨sub,cl,con⟩ := net.piece B hb
    exact ⟨preimage_mono sub,cl.preimage c,fun t ht => con _ (mem_image_of_mem τ ht)⟩
  intro A ha B hb hit t ht
  obtain ⟨L,hl,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz⟩ := hit
  exact net.meet L hl R hr ⟨lift τ z,hz⟩ _ (mem_image_of_mem τ ht)

abbrev OpenTime := Ioo (0:ℝ) 1

def Traversals (ρ : ℝ → ℝ) (b : ℕ) : Prop :=
  ∀ B : Finset ℝ, ∃ (τ : ℝ → ℝ) (E : Finset ℝ), Continuous τ ∧
    MapsTo τ OpenTime OpenTime ∧ (∀ t ∈ OpenTime, ρ (τ t) = t) ∧
    b * E.card ≤ B.card ∧ ∀ t ∈ OpenTime, τ t ∈ B → t ∈ E

theorem count [T2Space X] (P : ι → Panel σ X D) (hd : 0 < D) (fit : ∀ i j, Compatible (P i) (P j))
    (passes : Traversals ρ b) (iv : Convex ℝ J) (sub : J ⊆ OpenTime)
    (lo : ∀ z : ℝ × X, (ρ z.1,z.2) ∈ S → z ∈ area P)
    (hi : ∀ z ∈ area P, z.2 ∈ Y (ρ z.1)) (o : Observations T C w S Y J k) :
    b * T.card ≤ (2 * events (Fintype.card ι) (Fintype.card σ) D + b) *
      (Fintype.card ι * D ^ Fintype.card σ * (k+k)) := by
  obtain ⟨B,bd,cover⟩ := construct P hd fit
  obtain ⟨τ,E,ct,mt,inv,be,ev⟩ := passes B
  let W := lift τ ⁻¹' area P
  have u : Observations T C w W Y J k := by
    refine ⟨o.con,o.early,?_,?_,o.time,o.point,o.few⟩
    · intro a ha z hz
      apply lo (lift τ z)
      simp only [lift,inv _ (sub hz.2)]
      exact o.cover _ ha hz
    intro t ht x hx
    have hit : x ∈ Y (ρ (τ t)) := hi (τ t,x) hx
    rwa [inv t (sub ht)] at hit
  let m := Fintype.card ι * D ^ Fintype.card σ
  have one (I : Set ℝ) (inc : I ⊆ J) (ci : IsCompact I) (vi : Convex ℝ I)
      (ne : I.Nonempty) (ok : I.Subsingleton ∨ Disjoint I (E : Set ℝ)) :
      ∃ F : Finset (Region X), F.card ≤ m ∧ Network W I F := by
    have it : τ '' I ⊆ UnitTime := by
      rintro _ ⟨t,ht,rfl⟩
      exact Ioo_subset_Icc_self (mt (sub (inc ht)))
    have iv' : Convex ℝ (τ '' I) :=
      (vi.isPreconnected.image τ ct.continuousOn).ordConnected.convex
    have good : (τ '' I).Subsingleton ∨ Disjoint (τ '' I) (B : Set ℝ) := by
      rcases ok with a|a
      · exact .inl (a.image τ)
      right
      apply disjoint_left.mpr
      rintro _ ⟨t,ht,rfl⟩ hb
      exact disjoint_left.mp a ht (ev t (sub (inc ht)) hb)
    obtain ⟨F,bd,net⟩ := cover _ it (ci.image ct).isClosed iv' (ne.image τ) good
    obtain ⟨G,sg,n⟩ := transfer ct net
    exact ⟨G,sg.trans bd,n⟩
  have pay := Nat.mul_le_mul_left b (JointSliceRank.from_events E iv u one)
  rw [← mul_assoc,show b * (2 * E.card + 1) = 2 * (b*E.card) + b by ring] at pay
  exact pay.trans (Nat.mul_le_mul_right _ (by have := be.trans bd; omega))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceChange
