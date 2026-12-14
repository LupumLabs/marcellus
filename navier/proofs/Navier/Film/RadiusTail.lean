import Navier.Film.RadiusMap
import Navier.Film.RadiusPacking
import Navier.Film.WorkReconstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! Monotone Boolean rejection from the original occupied graph. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film.Coalescence
open Navier.SourceProofs.Film.Contact

namespace Navier.SourceProofs.Film.RadiusTail

def occupied {N : Usize} (drops : Drops N) : Finset (Fin N.val) :=
  Finset.univ.filter fun i => (slot drops i.val).isSome

theorem mem_occupied {N : Usize} {drops : Drops N} {i : Fin N.val} :
    i ∈ occupied drops ↔ ∃ d, slot drops i.val = some d := by
  cases h : slot drops i.val <;> simp [occupied, h]

private theorem occupied_map_live {N : Usize} (drops : Drops N) :
    (occupied drops).map Fin.valEmbedding = WorkReconstruction.live drops := by
  ext i
  simp only [occupied, WorkReconstruction.live, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_range, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨j, present, rfl⟩
    exact ⟨j.isLt, present⟩
  · exact fun ⟨bound, present⟩ => ⟨⟨i, bound⟩, present, rfl⟩

def deleted {N : Usize} (input output : Drops N) : Finset (Fin N.val) :=
  occupied input \ occupied output

theorem prefix_deleted_count {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    (deleted input drops).card = work.merges.val := by
  obtain ⟨records, recorded⟩ := WorkReconstruction.prefix_has_records history
  have accounts := WorkReconstruction.recorded_accounts recorded
  have same : (deleted input drops).map Fin.valEmbedding = (records.map Prod.snd).toFinset := by
    rw [deleted, Finset.map_sdiff, occupied_map_live, occupied_map_live]
    ext i
    simp only [Finset.mem_sdiff, List.mem_toFinset, accounts.target_iff]
  rw [← Finset.card_map (f := Fin.valEmbedding), same, List.toFinset_card_of_nodup accounts.distinctTargets,
    List.length_map, accounts.merges]

/-- The edge uses the original centres and includes contact equality. -/
def Edge {N : Usize} (input : Drops N) (radius : U16) (i j : Fin N.val) : Prop :=
  i < j ∧ ∃ a b, slot input i.val = some a ∧ slot input j.val = some b ∧ touches a b radius

theorem Edge.mono {N : Usize} {input : Drops N} {radius later : U16} {i j : Fin N.val}
    (hit : Edge input radius i j) (order : radius.val ≤ later.val) : Edge input later i j := by
  obtain ⟨ordered, a, b, ha, hb, touch⟩ := hit
  exact ⟨ordered, a, b, ha, hb, le_trans touch (Nat.mul_self_le_mul_self order)⟩

/-- The deleted original slots of a successful captured scan cover every
original edge. Separation may be applied to their retained centres. -/
theorem successful_cover {N : Usize} {input : Drops N} {radius : U16} {allowance arrivals moves : U32}
    {value : Value N} (success : Successful input radius allowance arrivals moves value)
    {i j : Fin N.val} (edge : Edge input radius i j) : i ∈ deleted input value.1 ∨ j ∈ deleted input value.1 := by
  obtain ⟨order, a, b, a_at, b_at, touch⟩ := edge
  by_contra absent
  push Not at absent
  have survives {p : Fin N.val} {d : film.Drop} (original : slot input p.val = some d)
      (kept : p ∉ deleted input value.1) : p ∈ occupied value.1 := by
    have before := (mem_occupied (i := p)).mpr ⟨d, original⟩
    simpa only [deleted, Finset.mem_sdiff, before, true_and, not_not] using kept
  obtain ⟨c, c_at⟩ := mem_occupied.mp (survives a_at absent.1)
  obtain ⟨d, d_at⟩ := mem_occupied.mp (survives b_at absent.2)
  have sep := (successful_properties success).2.2.2
  obtain ⟨left, right, history, _⟩ := success
  obtain ⟨cx, cy⟩ := prefix_centres history i.val a c a_at c_at
  obtain ⟨dx, dy⟩ := prefix_centres history j.val b d b_at d_at
  apply sep i.val j.val order j.isLt c d c_at d_at
  unfold touches at touch ⊢
  simpa only [squaredDistance, cx, cy, dx, dy] using touch

theorem successful_deleted_le {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {value : Value N}
    (success : Successful input radius allowance arrivals moves value) : (deleted input value.1).card ≤ allowance.val := by
  obtain ⟨left, right, history, _⟩ := success
  rw [prefix_deleted_count history]
  exact (prefix_bounds history).merges_le

/-- A cover meets every touching original pair. -/
def Covers {N : Usize} (input : Drops N) (radius : U16) (cover : Finset (Fin N.val)) : Prop :=
  ∀ ⦃i j⦄, Edge input radius i j → i ∈ cover ∨ j ∈ cover

/-- A certified cover lower bound persists, even when individual refusals do not. -/
theorem cover_bound_refuses_tail {N : Usize} {input : Drops N} {start later : U16}
    (bounded : N.val ≤ 64) (allowance arrivals moves : U32)
    (exceeds : ∀ cover, Covers input start cover → allowance.val < cover.card)
    (time : start.val ≤ later.val) :
    ∃ refusal, film.coalescence.evaluate input later allowance arrivals moves = ok (.Err refusal) := by
  obtain ⟨outcome, called, spec⟩ := evaluate_spec input later allowance arrivals moves bounded
  cases outcome with
  | Err refusal => exact ⟨refusal, called⟩
  | Ok value =>
    have lower := exceeds (deleted input value.1) fun _ _ edge => successful_cover spec (edge.mono time)
    exact False.elim (not_lt_of_ge (successful_deleted_le spec) lower)

def Neighbors {N : Usize} (input : Drops N) (radius : U16) (i j : Fin N.val) : Prop :=
  Edge input radius i j ∨ Edge input radius j i

private theorem touches_comm (a b : film.Drop) (radius : U16) :
    touches a b radius ↔ touches b a radius := by
  simp only [touches, squaredDistance]
  rw [Nat.dist_comm a.x.val b.x.val, Nat.dist_comm a.y.val b.y.val]

private theorem Neighbors.originals {N : Usize} {input : Drops N} {radius : U16} {i j : Fin N.val}
    (neighbors : Neighbors input radius i j) :
    ∃ a b, slot input i.val = some a ∧ slot input j.val = some b ∧ touches a b radius := by
  rcases neighbors with ⟨_, a, b, ha, hb, hit⟩ | ⟨_, b, a, hb, ha, hit⟩
  · exact ⟨a, b, ha, hb, hit⟩
  · exact ⟨a, b, ha, hb, (touches_comm b a radius).mp hit⟩

private theorem neighbors_of_touch {N : Usize} {input : Drops N} {radius : U16} {i j : Fin N.val}
    {a b : film.Drop} (different : i ≠ j) (first : slot input i.val = some a)
    (second : slot input j.val = some b) (hit : touches a b radius) : Neighbors input radius i j := by
  rcases lt_or_gt_of_ne different with forward | backward
  · exact Or.inl ⟨forward, a, b, first, second, hit⟩
  · exact Or.inr ⟨backward, b, a, second, first, (touches_comm a b radius).mp hit⟩

/-- Each listed site supplies one incident contact at the start of the tail. -/
structure ActiveWitness {N : Usize} (input : Drops N) (radius : U16) where
  sites : Finset (Fin N.val)
  incident : ∀ i ∈ sites, ∃ j, Neighbors input radius i j

private noncomputable def outsideNeighbors {N : Usize} (input : Drops N) (radius : U16)
    (cover : Finset (Fin N.val)) (i : Fin N.val) : Finset (Fin N.val) := by
  classical
  exact (Finset.univ \ cover).filter (Neighbors input radius i)

private theorem mem_outsideNeighbors {N : Usize} {input : Drops N} {radius : U16}
    {cover : Finset (Fin N.val)} {i j : Fin N.val} :
    j ∈ outsideNeighbors input radius cover i ↔ j ∉ cover ∧ Neighbors input radius i j := by
  classical
  simp [outsideNeighbors]

private theorem ActiveWitness.card_le_of_degree {N : Usize} {input : Drops N} {radius : U16}
    (witness : ActiveWitness input radius) {cover : Finset (Fin N.val)} (meets : Covers input radius cover)
    (degree : ∀ i ∈ cover, (outsideNeighbors input radius cover i).card ≤ 5) :
    witness.sites.card ≤ 6 * cover.card := by
  classical
  have union : witness.sites \ cover ⊆ cover.biUnion (outsideNeighbors input radius cover) := by
    intro i hi
    obtain ⟨found, outside⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j, oriented⟩ := witness.incident i found
    have inside : j ∈ cover := oriented.elim (fun ij => (meets ij).resolve_left outside)
      (fun ji => (meets ji).resolve_right outside)
    exact Finset.mem_biUnion.mpr ⟨j, inside, mem_outsideNeighbors.mpr ⟨outside, Or.symm oriented⟩⟩
  have outside := (Finset.card_le_card union).trans
    (Finset.card_biUnion_le_card_mul cover (outsideNeighbors input radius cover) 5 degree)
  have inside := Finset.card_le_card (Finset.inter_subset_right (s₁ := witness.sites) (s₂ := cover))
  have partition := Finset.card_sdiff_add_card_inter witness.sites cover
  omega

private theorem outsideNeighbors_card_le_five {N : Usize} {input : Drops N} {radius : U16}
    {cover : Finset (Fin N.val)} (meets : Covers input radius cover) (i : Fin N.val) :
    (outsideNeighbors input radius cover i).card ≤ 5 := by
  classical
  let near := outsideNeighbors input radius cover i
  change near.card ≤ 5
  by_cases nonempty : near.Nonempty
  · obtain ⟨j, hj⟩ := nonempty
    obtain ⟨anchor, _, atAnchor, _, _⟩ := (mem_outsideNeighbors.mp hj).2.originals
    have original (p : {j // j ∈ near}) : ∃ d, slot input p.val.val = some d := by
      obtain ⟨_, d, _, hd, _⟩ := (mem_outsideNeighbors.mp p.property).2.originals
      exact ⟨d, hd⟩
    let drop (p : {j // j ∈ near}) := Classical.choose (original p)
    have atDrop (p : {j // j ∈ near}) : slot input p.val.val = some (drop p) :=
      Classical.choose_spec (original p)
    have inside (p : {j // j ∈ near}) : touches (drop p) anchor radius := by
      obtain ⟨a, b, ha, hb, hit⟩ := (mem_outsideNeighbors.mp p.property).2.originals
      rw [Option.some.inj (ha.symm.trans atAnchor), Option.some.inj (hb.symm.trans (atDrop p))] at hit
      exact (touches_comm anchor (drop p) radius).mp hit
    have separated (p q : {j // j ∈ near}) (different : p ≠ q) :
        radius.val * radius.val < squaredDistance (drop p) (drop q) := by
      apply Nat.lt_of_not_ge
      intro hit
      have ordered := neighbors_of_touch (fun same => different (Subtype.ext same)) (atDrop p) (atDrop q) hit
      have p_outside := (mem_outsideNeighbors.mp p.property).1
      have q_outside := (mem_outsideNeighbors.mp q.property).1
      exact ordered.elim (fun pq => (meets pq).elim p_outside q_outside)
        (fun qp => (meets qp).elim q_outside p_outside)
    simpa only [Finset.card_attach] using
      RadiusPacking.card_le_five_nat near.attach (fun p => (drop p).x.val) (fun p => (drop p).y.val)
        anchor.x.val anchor.y.val (radius.val * radius.val) (fun p _ => inside p)
        (fun p _ q _ different => separated p q different)
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem ActiveWitness.card_le_cover {N : Usize} {input : Drops N} {radius : U16}
    (witness : ActiveWitness input radius) {cover : Finset (Fin N.val)} (meets : Covers input radius cover) :
    witness.sites.card ≤ 6 * cover.card :=
  witness.card_le_of_degree meets fun i _ => outsideNeighbors_card_le_five meets i

/-- More than six incident sites per merge credit certifies a rejected tail. -/
theorem active_refuses_tail {N : Usize} {input : Drops N} {start later : U16}
    (bounded : N.val ≤ 64) (allowance arrivals moves : U32)
    (witness : ActiveWitness input start) (exceeds : 6 * allowance.val < witness.sites.card)
    (time : start.val ≤ later.val) :
    ∃ refusal, film.coalescence.evaluate input later allowance arrivals moves = ok (.Err refusal) := by
  refine cover_bound_refuses_tail bounded allowance arrivals moves (fun cover meets => ?_) time
  have bound := witness.card_le_cover meets
  omega

/-- Separate the edges within a cover from the at most five external edges per cover site. -/
theorem edge_card_le_cover {N : Usize} {input : Drops N} {radius : U16}
    (edges : Finset (Fin N.val × Fin N.val))
    (contact : ∀ e ∈ edges, Edge input radius e.1 e.2)
    {cover : Finset (Fin N.val)} (meets : Covers input radius cover) :
    edges.card ≤ cover.card.choose 2 + 5 * cover.card := by
  classical
  let internal (e : Fin N.val × Fin N.val) := e.1 ∈ cover ∧ e.2 ∈ cover
  let boundary := edges.filter fun e => ¬ internal e
  have internalSubset : edges.filter internal ⊆ WorkReconstruction.increasingPairs cover := by
    intro e he
    obtain ⟨listed, left, right⟩ := Finset.mem_filter.mp he
    exact WorkReconstruction.mem_increasingPairs.mpr ⟨left, right, (contact e listed).1⟩
  have internalCount := (Finset.card_le_card internalSubset).trans_eq
    (WorkReconstruction.increasingPairs_card cover)
  let orient (e : Fin N.val × Fin N.val) := if e.1 ∈ cover then e else e.swap
  let sortPair (e : Fin N.val × Fin N.val) := (min e.1 e.2, max e.1 e.2)
  have sorted (e : Fin N.val × Fin N.val) (he : e ∈ boundary) : sortPair (orient e) = e := by
    have ordered := (contact e (Finset.mem_filter.mp he).1).1.le
    by_cases h : e.1 ∈ cover
    · simp [sortPair, orient, h, min_eq_left ordered, max_eq_right ordered]
    · simp [sortPair, orient, h, min_eq_right ordered, max_eq_left ordered]
  have inject : Set.InjOn orient (boundary : Set (Fin N.val × Fin N.val)) := by
    intro e he f hf same
    rw [← sorted e he, ← sorted f hf, same]
  let fromSite (i : Fin N.val) := (outsideNeighbors input radius cover i).image fun j => (i, j)
  have boundarySubset : boundary.image orient ⊆ cover.biUnion fromSite := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨listed, crosses⟩ := Finset.mem_filter.mp he
    have edge := contact e listed
    by_cases left : e.1 ∈ cover
    · have right : e.2 ∉ cover := fun h => crosses ⟨left, h⟩
      exact Finset.mem_biUnion.mpr ⟨e.1, left, Finset.mem_image.mpr
        ⟨e.2, mem_outsideNeighbors.mpr ⟨right, Or.inl edge⟩, by simp [orient, left]⟩⟩
    · have right := (meets edge).resolve_left left
      exact Finset.mem_biUnion.mpr ⟨e.2, right, Finset.mem_image.mpr
        ⟨e.1, mem_outsideNeighbors.mpr ⟨left, Or.inr edge⟩, by simp [orient, left, Prod.swap]⟩⟩
  have boundaryCount : boundary.card ≤ cover.card * 5 := by
    rw [← Finset.card_image_of_injOn inject]
    exact (Finset.card_le_card boundarySubset).trans
      (Finset.card_biUnion_le_card_mul cover fromSite 5 fun i _ =>
        Finset.card_image_le.trans (outsideNeighbors_card_le_five meets i))
  have split : (edges.filter internal).card + boundary.card = edges.card :=
    Finset.card_filter_add_card_filter_not internal
  omega

/-- Too many distinct touching pairs also give a persistent Boolean obstruction. -/
theorem edge_count_refuses_tail {N : Usize} {input : Drops N} {start later : U16}
    (bounded : N.val ≤ 64) (allowance arrivals moves : U32)
    (edges : Finset (Fin N.val × Fin N.val)) (contact : ∀ e ∈ edges, Edge input start e.1 e.2)
    (exceeds : allowance.val.choose 2 + 5 * allowance.val < edges.card)
    (time : start.val ≤ later.val) :
    ∃ refusal, film.coalescence.evaluate input later allowance arrivals moves = ok (.Err refusal) := by
  refine cover_bound_refuses_tail bounded allowance arrivals moves (fun cover meets => ?_) time
  by_contra lower
  have atMost := Nat.le_of_not_gt lower
  have pairs : cover.card.choose 2 ≤ allowance.val.choose 2 := (Nat.choose_mono 2) atMost
  have count := edge_card_le_cover edges contact meets
  omega

/-- Cover a bounded query by replay cells before the cutoff and Boolean rejection from the cutoff. -/
theorem evaluate_prefix_or_tail {N : Usize} {input : Drops N} {cut : U16} {allowance arrivals moves : U32}
    {cells : List (RadiusMap.Cell input allowance arrivals moves)}
    (bounded : N.val ≤ 64) (adjacent : RadiusMap.Adjacent 0 cut.val (cells.map RadiusMap.Cell.window))
    (exceeds : ∀ cover, Covers input cut cover → allowance.val < cover.card) (radius : U16) :
    (radius.val < cut.val ∧ ∃ cell ∈ cells, cell.window.Contains radius.val ∧
      film.coalescence.evaluate input radius allowance arrivals moves = ok cell.outcome) ∨
    (cut.val ≤ radius.val ∧ ∃ refusal,
      film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal)) := by
  by_cases before : radius.val < cut.val
  · exact Or.inl ⟨before, RadiusMap.evaluate_map bounded adjacent (Nat.zero_le _) before⟩
  · have after := Nat.le_of_not_gt before
    exact Or.inr ⟨after, cover_bound_refuses_tail bounded allowance arrivals moves exceeds after⟩

/-- A matching certificate concerns touching original pairs at one radius. -/
structure Matching {N : Usize} (input : Drops N) (radius : U16) where
  pairs : Finset (Fin N.val × Fin N.val)
  touching : ∀ e ∈ pairs, Edge input radius e.1 e.2
  disjoint : ∀ e ∈ pairs, ∀ f ∈ pairs, e ≠ f → Disjoint ({e.1, e.2} : Finset _) {f.1, f.2}

theorem Matching.card_le_cover {N : Usize} {input : Drops N} {radius : U16} (witness : Matching input radius)
    (cover : Finset (Fin N.val)) (meets : ∀ e ∈ witness.pairs, e.1 ∈ cover ∨ e.2 ∈ cover) :
    witness.pairs.card ≤ cover.card := by
  let pick (e : Fin N.val × Fin N.val) := if e.1 ∈ cover then e.1 else e.2
  have endpoint (e : Fin N.val × Fin N.val) : pick e ∈ ({e.1, e.2} : Finset _) := by
    by_cases h : e.1 ∈ cover <;> simp [pick, h]
  have inject : Set.InjOn pick (witness.pairs : Set (Fin N.val × Fin N.val)) := by
    intro e he f hf same
    by_contra different
    exact Finset.disjoint_left.mp (witness.disjoint e he f hf different)
      (endpoint e) (same ▸ endpoint f)
  have subset : witness.pairs.image pick ⊆ cover := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    rcases meets e he with left | right
    · simp [pick, left]
    · by_cases h : e.1 ∈ cover <;> simp [pick, h, right]
  rw [← Finset.card_image_of_injOn inject]
  exact Finset.card_le_card subset

theorem matching_refuses_tail {N : Usize} {input : Drops N} {start later : U16}
    (bounded : N.val ≤ 64) (allowance arrivals moves : U32)
    (witness : Matching input start) (exceeds : allowance.val < witness.pairs.card) (time : start.val ≤ later.val) :
    ∃ refusal, film.coalescence.evaluate input later allowance arrivals moves = ok (.Err refusal) := by
  exact cover_bound_refuses_tail bounded allowance arrivals moves
    (fun cover meets => exceeds.trans_le (witness.card_le_cover cover fun e he => meets (witness.touching e he))) time

/-- A clique gives a small cover lower bound when a disjoint-pair witness
would be too weak, such as three mutually touching slots at allowance one. -/
structure Clique {N : Usize} (input : Drops N) (start : U16) where
  sites : Finset (Fin N.val)
  live : sites ⊆ occupied input
  touching : ∀ i ∈ sites, ∀ j ∈ sites, i < j → Edge input start i j

theorem clique_refuses_tail {N : Usize} {input : Drops N} {start later : U16}
    (bounded : N.val ≤ 64) (allowance arrivals moves : U32)
    (witness : Clique input start) (exceeds : allowance.val + 1 < witness.sites.card) (time : start.val ≤ later.val) :
    ∃ refusal, film.coalescence.evaluate input later allowance arrivals moves = ok (.Err refusal) := by
  refine cover_bound_refuses_tail bounded allowance arrivals moves (fun cut meets => ?_) time
  have one : (witness.sites \ cut).card ≤ 1 := by
    refine Finset.card_le_one_iff_subsingleton.mpr ?_
    intro i hi j hj
    obtain ⟨i_site, i_kept⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j_site, j_kept⟩ := Finset.mem_sdiff.mp hj
    rcases lt_trichotomy i j with order | same | order
    · exact False.elim ((meets (witness.touching i i_site j j_site order)).elim i_kept j_kept)
    · exact same
    · exact False.elim ((meets (witness.touching j j_site i i_site order)).elim j_kept i_kept)
  have covered := Finset.card_le_card (Finset.inter_subset_right (s₁ := witness.sites) (s₂ := cut))
  have partition := Finset.card_sdiff_add_card_inter witness.sites cut
  omega

private def fullDrop : film.Drop := ⟨0#u16, 0#u16, 4294967295#u32, 0#u64⟩
private def nextDrop : film.Drop := ⟨1#u16, 0#u16, 1#u32, 0#u64⟩
private def overflowInput : Drops 2#usize := ⟨[some fullDrop, some nextDrop], by simp⟩

/-- The first occupied pair can spend a merge credit before overflowing,
with the successful prefix still at its initial two live slots. -/
theorem volume_overflow_debits :
    film.coalescence.evaluate overflowInput 1#u16 1#u32 2#u32 0#u32 =
      ok (.Err ⟨.VolumeOverflow, ⟨2#u32, 1#u32, 0#u32, 1#u32⟩⟩) := by
  apply (evaluate_return_iff _ _ _ _ _ (by decide) _).mpr
  refine ⟨overflowInput, initialWork 2#u32 0#u32, 0#usize, 1#usize, fullDrop, nextDrop,
    Prefix.initial, by decide, by decide, rfl, rfl, Or.inr ?_⟩
  refine ⟨by decide +kernel, by decide, by rw [U32.max_eq]; decide +kernel, rfl, ?_⟩
  constructor <;> decide

private def coincident : Drops 2#usize := ⟨[some fullDrop, some fullDrop], by rfl⟩

/-- At zero allowance a contact at radius zero gives a tail with an empty replay prefix. -/
theorem coincident_rejects_with_empty_prefix (r : U16) :
    ∃ refusal, film.coalescence.evaluate coincident r 0#u32 2#u32 0#u32 = ok (.Err refusal) := by
  have contact : Edge coincident 0#u16 ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    ⟨by decide, fullDrop, fullDrop, rfl, rfl, by decide +kernel⟩
  have impossible (cover : Finset (Fin (2#usize).val)) (meets : Covers coincident 0#u16 cover) :
      (0#u32).val < cover.card := by
    apply Finset.card_pos.mpr
    exact (meets contact).elim (fun first => ⟨_, first⟩) (fun second => ⟨_, second⟩)
  rcases evaluate_prefix_or_tail (cut := 0#u16) (allowance := 0#u32) (arrivals := 2#u32) (moves := 0#u32) (cells := [])
      (by decide) rfl impossible r with before | after
  · exact (Nat.not_lt_zero _ before.1).elim
  · exact after.2

end Navier.SourceProofs.Film.RadiusTail

/-- info: 'Navier.SourceProofs.Film.RadiusTail.active_refuses_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusTail.active_refuses_tail

/-- info: 'Navier.SourceProofs.Film.RadiusTail.edge_count_refuses_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusTail.edge_count_refuses_tail

/-- info: 'Navier.SourceProofs.Film.RadiusTail.evaluate_prefix_or_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusTail.evaluate_prefix_or_tail
