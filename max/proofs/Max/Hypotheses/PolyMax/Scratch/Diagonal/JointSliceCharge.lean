import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCage

/-! # One sparse observation per trajectory

In one group, separate the trajectories reaching down from those
reaching up. The earliest downward observation sees every downward
trajectory in its spatial component at the very same time. The
latest upward observation does the same for the other class.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharge

open Set JointSliceNetwork JointSlicePanel JointSliceCage
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X α : Type*} [TopologicalSpace X] {W U : Region X} {J : Set ℝ} {k : ℕ}
  {C : α → Region X} {Y : ℝ → Set X} {w : α → ℝ × X} {T : Finset α}

/-- Count labels once even if a trajectory meets the cell at many points. -/
def population (T : Finset α) (C : α → Region X) (Y : ℝ → Set X) (z : ℝ × X) :=
  (T.filter fun a => ∃ y ∈ connectedComponentIn (Y z.1) z.2, (z.1,y) ∈ C a).card

theorem mono {R : Finset α} (sub : R ⊆ T) (C : α → Region X) (Y : ℝ → Set X) (z : ℝ × X) :
    population R C Y z ≤ population T C Y z :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

structure Observations (T : Finset α) (C : α → Region X) (w : α → ℝ × X)
    (W : Region X) (Y : ℝ → Set X) (J : Set ℝ) (k : ℕ) : Prop where
  con : ∀ a ∈ T, IsPreconnected (C a)
  early : ∀ a ∈ T, ∃ z ∈ C a, ∀ t ∈ J, z.1 < t
  cover : ∀ a ∈ T, window (C a) J ⊆ W
  inside : ∀ t ∈ J, fiber W t ⊆ Y t
  time : ∀ a ∈ T, (w a).1 ∈ J
  point : ∀ a ∈ T, w a ∈ C a
  few : ∀ a ∈ T, population T C Y (w a) ≤ k

theorem Observations.restrict (o : Observations T C w W Y J k) {R : Finset α} (sub : R ⊆ T) :
    Observations R C w W Y J k :=
  ⟨fun a h => o.con a (sub h),fun a h => o.early a (sub h),fun a h => o.cover a (sub h),
    o.inside,fun a h => o.time a (sub h),fun a h => o.point a (sub h),
    fun a h => (mono sub C Y (w a)).trans (o.few a (sub h))⟩

theorem at_observation (o : Observations T C w W Y J k) (cage : Cage W J U)
    (hit : ∀ a ∈ T, w a ∈ U) {a : α} (ha : a ∈ T)
    (reach : ∀ b ∈ T, Touch (C b) U (w a).1) : T.card ≤ k := by
  apply le_trans _ (o.few a ha)
  apply Finset.card_le_card
  intro b hb
  obtain ⟨y,hy,hu⟩ := reach b hb
  have h := cage.same _ (o.time a ha) (w a).2 (hit a ha) (show y ∈ fiber U (w a).1 from hu)
  exact Finset.mem_filter.mpr ⟨hb,y,connectedComponentIn_mono _ (o.inside _ (o.time a ha)) h,hy⟩

theorem charge (o : Observations T C w W Y J k) (iv : Convex ℝ J) (cage : Cage W J U)
    (hit : ∀ a ∈ T, w a ∈ U) : T.card ≤ k + k := by
  let s (a : α) := (w a).1
  let L := T.filter fun a => Down (C a) U J (s a)
  let R := T.filter fun a => Up (C a) U J (s a)
  have cov : T ⊆ L ∪ R := by
    intro a ha
    rcases passage cage iv (o.con a ha) (o.early a ha) (o.cover a ha)
        (show w a ∈ C a ∩ U from ⟨o.point a ha,hit a ha⟩) with l|r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,l⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,r⟩)
  refine (Finset.card_le_card cov).trans ((Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · rcases L.eq_empty_or_nonempty with e|h
    · simp [e]
    obtain ⟨a,ha,low⟩ := L.exists_min_image s h
    have sub : L ⊆ T := Finset.filter_subset ..
    exact at_observation (o.restrict sub) cage (fun b hb => hit b (sub hb)) ha
      (fun b hb => (Finset.mem_filter.mp hb).2 _ (o.time a (sub ha)) (low b hb))
  rcases R.eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨a,ha,high⟩ := R.exists_max_image s h
  have sub : R ⊆ T := Finset.filter_subset ..
  exact at_observation (o.restrict sub) cage (fun b hb => hit b (sub hb)) ha
    (fun b hb => (Finset.mem_filter.mp hb).2 _ (o.time a (sub ha)) (high b hb))

theorem interval (o : Observations T C w W Y J k) (iv : Convex ℝ J)
    {F : Finset (Region X)} (net : Network W J F) :
    T.card ≤ F.card * (k + k) := by
  let E (A : Region X) := T.filter fun a => w a ∈ A
  have sub : T ⊆ F.biUnion E := by
    intro a ha
    have h : w a ∈ window (C a) J := ⟨o.point a ha,o.time a ha⟩
    obtain ⟨A,hA,hit⟩ := net.cover _ ⟨o.cover a ha h,o.time a ha⟩
    exact Finset.mem_biUnion.mpr ⟨A,hA,Finset.mem_filter.mpr ⟨ha,hit⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  rw [← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun A ha => ?_
  obtain ⟨U,su,cage⟩ := group net ha
  exact charge (o.restrict (Finset.filter_subset ..)) iv cage
    (fun a h => su (Finset.mem_filter.mp h).2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharge
