import Navier.Film.Coalescence
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Pairwise

/-!
The live rows of a successful fixed-radius coalescence pass. A row compares its
first live vertex with every later live vertex and removes its neighbors. The
anchor's center is fixed. The graph model uses unbounded work counters and assumes
every reached merge can complete. The bounded native return and refusal contracts
are in `Navier.Film.Coalescence`. The public Rust path sorts the slots before entering
this traversal. These comparisons vary the order supplied to the traversal.
-/

namespace Navier.Film.CoalescenceOrder

set_option autoImplicit false

variable {Vertex : Type*}

structure Group (Vertex : Type*) where
  anchor : Vertex
  absorbed : List Vertex
  deriving DecidableEq

def Group.members (group : Group Vertex) : List Vertex := group.anchor :: group.absorbed

structure Pass (Vertex : Type*) where
  groups : List (Group Vertex)
  pairChecks : Nat
  merges : Nat
  deriving DecidableEq

def scan (near : Vertex → Vertex → Bool) (order : List Vertex) : Pass Vertex :=
  match order with
  | [] => ⟨[], 0, 0⟩
  | anchor :: tail =>
    let remaining := scan near (tail.filter fun x => !(near anchor x))
    let absorbed := tail.filter (near anchor)
    ⟨⟨anchor, absorbed⟩ :: remaining.groups, tail.length + remaining.pairChecks,
      absorbed.length + remaining.merges⟩
termination_by order.length
decreasing_by
  simpa only [List.unattach_filter, List.unattach_attach, List.length_cons, Nat.lt_succ_iff] using
    (List.length_filter_le (l := tail) (p := fun x => !(near anchor x)))

def anchors (result : Pass Vertex) : List Vertex := result.groups.map Group.anchor

def SameGroup (result : Pass Vertex) (a b : Vertex) : Prop :=
  ∃ group ∈ result.groups, a ∈ group.members ∧ b ∈ group.members

private theorem groups_partition (near : Vertex → Vertex → Bool) (order : List Vertex) :
    ((scan near order).groups.flatMap Group.members).Perm order := by
  cases order with
  | nil => simp [scan]
  | cons anchor tail =>
    rw [scan]
    simp only [List.flatMap_cons, Group.members, List.cons_append]
    apply List.Perm.cons
    exact (List.Perm.append_left _ (groups_partition near
      (tail.filter fun x => !(near anchor x)))).trans (List.filter_append_perm _ _)
termination_by order.length
decreasing_by
  simpa only [List.length_cons, Nat.lt_succ_iff] using
    (List.length_filter_le (l := tail) (p := fun x => !(near anchor x)))

private theorem anchor_mem {near : Vertex → Vertex → Bool} {order : List Vertex} {a : Vertex}
    (ha : a ∈ anchors (scan near order)) : a ∈ order := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact (groups_partition near order).mem_iff.mp
    (List.mem_flatMap.mpr ⟨g, hg, by simp [Group.members]⟩)

private theorem group_mem {near : Vertex → Vertex → Bool} {order : List Vertex}
    {group : Group Vertex} {a : Vertex} (hg : group ∈ (scan near order).groups)
    (ha : a ∈ group.members) : a ∈ order :=
  (groups_partition near order).mem_iff.mp (List.mem_flatMap.mpr ⟨group, hg, ha⟩)

private theorem anchor_independent (near : Vertex → Vertex → Bool) (order : List Vertex) :
    (anchors (scan near order)).Pairwise (fun a b => near a b = false) := by
  cases order with
  | nil => simp [scan, anchors]
  | cons anchor tail =>
    rw [anchors, scan, List.map_cons, List.pairwise_cons]
    constructor
    · intro b hb
      have h := (List.mem_filter.mp (anchor_mem hb)).2
      simpa only [Bool.not_eq_true'] using h
    · exact anchor_independent near (tail.filter fun x => !(near anchor x))
termination_by order.length
decreasing_by
  simpa only [List.length_cons, Nat.lt_succ_iff] using
    (List.length_filter_le (l := tail) (p := fun x => !(near anchor x)))

private theorem group_member_near (near : Vertex → Vertex → Bool) (order : List Vertex) :
    ∀ g ∈ (scan near order).groups, ∀ b ∈ g.members, g.anchor = b ∨ near g.anchor b = true := by
  cases order with
  | nil => simp [scan]
  | cons anchor tail =>
    rw [scan]
    intro g hg b hb
    rcases List.mem_cons.mp hg with eq | ht
    · subst g
      rcases List.mem_cons.mp hb with eq | hv
      · exact Or.inl eq.symm
      · exact Or.inr (List.mem_filter.mp hv).2
    · exact group_member_near near (tail.filter fun x => !(near anchor x)) g ht b hb
termination_by order.length
decreasing_by
  simpa only [List.length_cons, Nat.lt_succ_iff] using
    (List.length_filter_le (l := tail) (p := fun x => !(near anchor x)))

/-- Every input occurs in exactly one group's membership when the input vertices are distinct. -/
theorem partition (near : Vertex → Vertex → Bool) (order : List Vertex) (distinct : order.Nodup) :
    ((scan near order).groups.flatMap Group.members).Perm order ∧
      ((scan near order).groups.flatMap Group.members).Nodup := by
  have p := groups_partition near order
  exact ⟨p, p.nodup_iff.mpr distinct⟩

/-- For symmetric fixed-radius contact, the anchors form a maximal independent set
in the input graph. Independence follows from the ordered pair condition and symmetry.
Every input outside the anchors has a contact edge to an anchor. -/
theorem anchors_maximalIndependent (near : Vertex → Vertex → Bool)
    (symmetric : ∀ a b, near a b = near b a) (order : List Vertex) (distinct : order.Nodup) :
    (anchors (scan near order)).Nodup ∧
    (∀ a ∈ anchors (scan near order), a ∈ order) ∧
    (∀ a ∈ anchors (scan near order), ∀ b ∈ anchors (scan near order),
      a ≠ b → near a b = false) ∧
    (∀ b ∈ order, b ∉ anchors (scan near order) →
      ∃ a ∈ anchors (scan near order), near a b = true) := by
  have independence := anchor_independent near order
  have nodup : (anchors (scan near order)).Nodup := by
    have sub : ∀ (gs : List (Group Vertex)),
        (gs.map Group.anchor).Sublist (gs.flatMap Group.members) := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simpa only [List.map_cons, List.flatMap_cons, Group.members, List.cons_append] using
          (ih.trans (List.sublist_append_right g.absorbed _)).cons_cons g.anchor
    exact (sub _).nodup (partition near order distinct).2
  refine ⟨nodup, fun _ => anchor_mem, ?_, ?_⟩
  · letI : Std.Symm (fun a b => near a b = false) :=
      ⟨fun {a b} h => (symmetric b a).trans h⟩
    intro a ha b hb hne
    exact independence.forall ha hb hne
  · intro b hb outside
    obtain ⟨g, hg, hgb⟩ := List.mem_flatMap.mp ((groups_partition near order).mem_iff.mpr hb)
    have ha : g.anchor ∈ anchors (scan near order) := List.mem_map.mpr ⟨g, hg, rfl⟩
    refine ⟨g.anchor, ha, ?_⟩
    rcases group_member_near near order g hg b hgb with eq | edge
    · exact (outside (eq ▸ ha)).elim
    · exact edge

/-- Equality is included because the contact graph has distinct input vertices, even
when two drops share the same physical center. -/
def NeighborOrEqual (near : Vertex → Vertex → Bool) (a b : Vertex) : Prop :=
  a = b ∨ near a b = true

private theorem neighbor_symmetric {near : Vertex → Vertex → Bool}
    (symmetric : ∀ a b, near a b = near b a) :
    ∀ {a b}, NeighborOrEqual near a b → NeighborOrEqual near b a := by
  intro a b h
  rcases h with eq | edge
  · exact Or.inl eq.symm
  · exact Or.inr ((symmetric b a).trans edge)

/-- Transitive contact with equality determines the pairwise `SameGroup` relation.
With distinct input vertices, `partition` also gives disjoint clique classes. -/
theorem sameGroup_iff_neighborOrEqual (near : Vertex → Vertex → Bool)
    (symmetric : ∀ a b, near a b = near b a) (order : List Vertex)
    (transitive : ∀ {x y z}, x ∈ order → y ∈ order → z ∈ order →
      NeighborOrEqual near x y → NeighborOrEqual near y z → NeighborOrEqual near x z)
    {a b : Vertex} (ha : a ∈ order) (hb : b ∈ order) :
    SameGroup (scan near order) a b ↔ NeighborOrEqual near a b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, hga, hgb⟩
    have anchor_at : g.anchor ∈ order := group_mem hg (by simp [Group.members])
    exact transitive ha anchor_at hb
      (neighbor_symmetric symmetric (group_member_near near order g hg a hga))
      (group_member_near near order g hg b hgb)
  · intro hab
    cases order with
    | nil => simp at ha
    | cons anchor tail =>
      have anchor_at : anchor ∈ anchor :: tail := List.mem_cons_self
      have belongs {v : Vertex} (hv : v ∈ anchor :: tail) (related : NeighborOrEqual near anchor v) :
          v ∈ (Group.mk anchor (tail.filter (near anchor))).members := by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact List.mem_cons_self
        · rcases related with eq | edge
          · exact List.mem_cons.mpr (Or.inl eq.symm)
          · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hv, edge⟩))
      by_cases h : NeighborOrEqual near anchor a
      · exact ⟨⟨anchor, tail.filter (near anchor)⟩, by rw [scan]; exact List.mem_cons_self,
          belongs ha h, belongs hb (transitive anchor_at ha hb h hab)⟩
      · have h' : ¬ NeighborOrEqual near anchor b :=
          fun h' => h (transitive anchor_at hb ha h' (neighbor_symmetric symmetric hab))
        have stays {v : Vertex} (hv : v ∈ anchor :: tail) (outside : ¬ NeighborOrEqual near anchor v) :
            v ∈ tail.filter (fun x => !(near anchor x)) := by
          refine List.mem_filter.mpr ⟨?_, ?_⟩
          · exact (List.mem_cons.mp hv).resolve_left (fun eq => outside (Or.inl eq.symm))
          · cases edge : near anchor v with
            | false => rfl
            | true => exact (outside (Or.inr edge)).elim
        have transitive_rest {u v w : Vertex}
            (hu : u ∈ tail.filter fun x => !(near anchor x))
            (hv : v ∈ tail.filter fun x => !(near anchor x))
            (hw : w ∈ tail.filter fun x => !(near anchor x)) :
            NeighborOrEqual near u v → NeighborOrEqual near v w → NeighborOrEqual near u w :=
          transitive (List.mem_cons_of_mem _ (List.mem_filter.mp hu).1)
            (List.mem_cons_of_mem _ (List.mem_filter.mp hv).1)
            (List.mem_cons_of_mem _ (List.mem_filter.mp hw).1)
        obtain ⟨g, hg, hga, hgb⟩ :=
          (sameGroup_iff_neighborOrEqual near symmetric (tail.filter fun x => !(near anchor x))
            transitive_rest (stays ha h) (stays hb h')).2 hab
        exact ⟨g, by rw [scan]; exact List.mem_cons_of_mem _ hg, hga, hgb⟩
termination_by order.length
decreasing_by
  subst order
  exact Nat.lt_succ_of_le (List.length_filter_le (fun x => !(near anchor x)) tail)

/-- There are no distinct vertices a, b, c with edges a–b and b–c and a missing edge a–c. -/
def NoInducedPath (near : Vertex → Vertex → Bool) (input : List Vertex) : Prop :=
  ∀ a ∈ input, ∀ b ∈ input, ∀ c ∈ input, a ≠ b → b ≠ c → a ≠ c →
    near a b = true → near b c = true → near a c = true

/-- The partition is the relation of belonging to the same group. -/
def PartitionOrderIndependent (near : Vertex → Vertex → Bool) (input : List Vertex) : Prop :=
  ∀ first second : List Vertex, first.Perm input → second.Perm input →
    ∀ a ∈ input, ∀ b ∈ input, SameGroup (scan near first) a b ↔ SameGroup (scan near second) a b

theorem partitionOrderIndependent_iff_noInducedPath [DecidableEq Vertex]
    (near : Vertex → Vertex → Bool) (symmetric : ∀ a b, near a b = near b a)
    (input : List Vertex) (distinct : input.Nodup) :
    PartitionOrderIndependent near input ↔ NoInducedPath near input := by
  constructor
  · intro invariant a ha b hb c hc ab bc ac edgeAB edgeBC
    by_contra missing
    have a_at : a ∈ input.erase b := (List.mem_erase_of_ne ab).mpr ha
    have c_at : c ∈ (input.erase b).erase a :=
      (List.mem_erase_of_ne ac.symm).mpr ((List.mem_erase_of_ne bc.symm).mpr hc)
    let tail := ((input.erase b).erase a).erase c
    have lastTwo : (a :: c :: tail).Perm (input.erase b) :=
      ((List.perm_cons_erase c_at).symm.cons a).trans (List.perm_cons_erase a_at).symm
    have centered : (b :: a :: c :: tail).Perm input :=
      (lastTwo.cons b).trans (List.perm_cons_erase hb).symm
    have endFirst : (a :: b :: c :: tail).Perm input :=
      (List.Perm.swap b a (c :: tail)).trans centered
    have joined : SameGroup (scan near (b :: a :: c :: tail)) a c := by
      refine ⟨⟨b, (a :: c :: tail).filter (near b)⟩, by rw [scan]; exact List.mem_cons_self, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self,
          (symmetric b a).trans edgeAB⟩)
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨List.mem_cons_of_mem _ List.mem_cons_self, edgeBC⟩)
    obtain ⟨g, hg, hga, hgc⟩ := (invariant _ _ centered endFirst a ha c hc).mp joined
    rw [scan] at hg
    rcases List.mem_cons.mp hg with eq | later
    · subst g
      have edge := group_member_near near (a :: b :: c :: tail)
        ⟨a, (b :: c :: tail).filter (near a)⟩ (by rw [scan]; exact List.mem_cons_self) c hgc
      exact missing (edge.resolve_left ac)
    · have a_later := (List.mem_filter.mp (group_mem later hga)).1
      exact (List.nodup_cons.mp (endFirst.nodup_iff.mpr distinct)).1 a_later
  · intro noPath first second fp sp a ha b hb
    have related (order : List Vertex) (perm : order.Perm input) :
        SameGroup (scan near order) a b ↔ NeighborOrEqual near a b := by
      apply sameGroup_iff_neighborOrEqual near symmetric order _ (perm.mem_iff.mpr ha)
        (perm.mem_iff.mpr hb)
      intro x y z hx hy hz xy yz
      rcases xy with rfl | xy
      · exact yz
      rcases yz with rfl | yz
      · exact Or.inr xy
      by_cases xne : x = y
      · rw [xne]
        exact Or.inr yz
      by_cases yne : y = z
      · rw [← yne]
        exact Or.inr xy
      by_cases xz : x = z
      · exact Or.inl xz
      · exact Or.inr (noPath x (perm.mem_iff.mp hx) y (perm.mem_iff.mp hy) z (perm.mem_iff.mp hz)
          xne yne xz xy yz)
    exact (related first fp).trans (related second sp).symm

/-- Each row pays for its absorbed vertices and for every vertex in a later group.
In a clique graph, these are the ordered clique sizes. -/
def groupPairChecks : List (Group Vertex) → Nat
  | [] => 0
  | group :: rest => group.absorbed.length + (rest.map (fun g => g.members.length)).sum +
      groupPairChecks rest

private theorem sum_member_lengths (groups : List (Group Vertex)) :
    (groups.map (fun g => g.members.length)).sum = (groups.flatMap Group.members).length := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

theorem pairChecks_eq_groupPairChecks (near : Vertex → Vertex → Bool) (order : List Vertex) :
    (scan near order).pairChecks = groupPairChecks (scan near order).groups := by
  cases order with
  | nil => simp [scan, groupPairChecks]
  | cons anchor tail =>
    rw [scan]
    dsimp only [groupPairChecks]
    rw [pairChecks_eq_groupPairChecks near (tail.filter fun x => !(near anchor x)),
      sum_member_lengths, (groups_partition near (tail.filter fun x => !(near anchor x))).length_eq,
      ← List.length_append, (List.filter_append_perm _ _).length_eq]
termination_by order.length
decreasing_by
  simpa only [List.length_cons, Nat.lt_succ_iff] using
    (List.length_filter_le (l := tail) (p := fun x => !(near anchor x)))

structure Drop where
  x : Nat
  volume : Nat
  deriving DecidableEq

def unitDrop (x : Nat) : Drop := ⟨x, 1⟩

def lineContact (radius : Nat) (a b : Drop) : Bool :=
  decide (a.x ≤ b.x + radius ∧ b.x ≤ a.x + radius)

def physical (result : Pass Drop) : List (Nat × Nat) :=
  result.groups.map fun group => (group.anchor.x, (group.members.map Drop.volume).sum)

/-- Repeated vertex labels can occur in different groups. -/
theorem duplicate_vertices_can_overlap :
    (scan (fun a b : Bool => a != b) [false, false, true]).groups.map Group.members =
      [[false, true], [false]] := by
  decide +kernel

/-- The radius-one path on centers 0, 1, 2 changes the successful physical output. -/
theorem radiusOne_path :
    let center := scan (lineContact 1) ([1, 0, 2].map unitDrop)
    let endpoints := scan (lineContact 1) ([0, 2, 1].map unitDrop)
    physical center = [(1, 3)] ∧ physical endpoints = [(0, 2), (2, 1)] ∧
      center.merges = 2 ∧ endpoints.merges = 1 := by
  decide +kernel

/-- A radius-zero three-drop clique and one isolated vertex have the same physical
output and merge count in two orders, with different pair-check work. -/
theorem equalPhysical_differentWork :
    let clusterFirst := scan (lineContact 0) ([0, 0, 0, 10].map unitDrop)
    let singletonFirst := scan (lineContact 0) ([10, 0, 0, 0].map unitDrop)
    (physical clusterFirst).Perm (physical singletonFirst) ∧
      clusterFirst.merges = 2 ∧ singletonFirst.merges = 2 ∧
      clusterFirst.pairChecks = 3 ∧ singletonFirst.pairChecks = 5 := by
  have equalCluster : physical (scan (lineContact 0) ([0, 0, 0, 10].map unitDrop)) =
      [(0, 3), (10, 1)] := by decide +kernel
  have equalSingleton : physical (scan (lineContact 0) ([10, 0, 0, 0].map unitDrop)) =
      [(10, 1), (0, 3)] := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [equalCluster, equalSingleton]
    exact List.Perm.swap _ _ []
  · decide +kernel

end Navier.Film.CoalescenceOrder

open Aeneas Aeneas.Std NavierFilmSource
open Navier.SourceProofs.Film.Contact

namespace Navier.SourceProofs.Film.Coalescence

private theorem written_slot {N : Usize} (drops : Drops N) (atIndex : Usize)
    (value : Option film.Drop) (bound : atIndex.val < N.val) (index : Nat) :
    slot (drops.set atIndex value) index =
      if index = atIndex.val then value else slot drops index := by
  by_cases same : index = atIndex.val
  · simp only [if_pos same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq drops atIndex index value
        ⟨same.symm, by simpa [same] using bound⟩
  · simp only [if_neg same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne drops atIndex index value (Ne.symm same)

/-- A removed source slot has a surviving earlier slot in contact with its original center. -/
def AnchorsDominate {N : Usize} (input output : Drops N) (radius : U16) : Prop :=
  ∀ index original, slot input index = some original → slot output index = none →
    ∃ anchor < index, ∃ survivor, slot output anchor = some survivor ∧
      touches survivor original radius

private theorem prefix_removed_has_anchor {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    ∀ index original, slot input index = some original → slot drops index = none →
      ∃ anchor < index, anchor ≤ left.val ∧ ∃ survivor, slot drops anchor = some survivor ∧
        touches survivor original radius := by
  induction history with
  | initial =>
    intro index original present absent
    rw [present] at absent
    contradiction
  | skip _ _ _ _ _ ih => exact ih
  | row _ _ _ next _ ih =>
    intro index original present absent
    obtain ⟨anchor, earlier, reached, survivor, at_anchor, contact⟩ :=
      ih index original present absent
    exact ⟨anchor, earlier, by omega, survivor, at_anchor, contact⟩
  | @pair before _ left right _ first second returned prior left_bound right_bound
      first_at second_at success _ ih =>
    let after := (before.set left (some returned.1)).set right returned.2.1
    have ordered : left.val < right.val := (prefix_bounds prior).ordered
    have left_center : returned.1.x = first.x ∧ returned.1.y = first.y := by
      rcases success with plain | merged
      · rw [plain.2.1]
        exact ⟨rfl, rfl⟩
      · exact ⟨merged.2.2.2.1, merged.2.2.2.2.1⟩
    have kept_left : slot after left.val = some returned.1 := by
      dsimp only [after]
      rw [written_slot _ right _ right_bound, if_neg (by omega),
        written_slot _ left _ left_bound, if_pos rfl]
    have kept_elsewhere {index : Nat} (different_left : index ≠ left.val)
        (different_right : index ≠ right.val) : slot after index = slot before index := by
      dsimp only [after]
      rw [written_slot _ right _ right_bound, if_neg different_right,
        written_slot _ left _ left_bound, if_neg different_left]
    intro index original original_at removed
    change slot after index = none at removed
    by_cases equals_right : index = right.val
    · subst index
      rcases success with plain | merged
      · dsimp only [after] at removed
        rw [written_slot _ right _ right_bound, if_pos rfl, plain.2.2.1] at removed
        contradiction
      · obtain ⟨x, y⟩ := prefix_centres prior right.val original second original_at second_at
        refine ⟨left.val, ordered, le_rfl, returned.1, kept_left, ?_⟩
        simpa only [touches, squaredDistance, left_center.1, left_center.2, ← x, ← y] using merged.1
    · have equals_not_left : index ≠ left.val := by
        intro same
        rw [same, kept_left] at removed
        contradiction
      obtain ⟨anchor, earlier, reached, survivor, at_anchor, contact⟩ :=
        ih index original original_at ((kept_elsewhere equals_not_left equals_right).symm.trans removed)
      by_cases equals_left : anchor = left.val
      · subst anchor
        have equals_first : first = survivor := Option.some.inj (first_at.symm.trans at_anchor)
        subst survivor
        refine ⟨left.val, earlier, reached, returned.1, kept_left, ?_⟩
        simpa only [touches, squaredDistance, left_center.1, left_center.2] using contact
      · exact ⟨anchor, earlier, reached, survivor,
          (kept_elsewhere equals_left (by omega)).trans at_anchor, contact⟩

/-- On a bounded native success, the retained centers give an independent and
dominating subset of the original live slots. -/
theorem evaluate_retainedAnchors {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {value : Value N} (bounded : N.val ≤ 64)
    (returned : film.coalescence.evaluate input radius allowance arrivals moves = Result.ok (.Ok value)) :
    Refines input value.1 ∧ Separated value.1 radius ∧ AnchorsDominate input value.1 radius := by
  have success : Successful input radius allowance arrivals moves value :=
    (evaluate_return_iff input radius allowance arrivals moves bounded _).mp returned
  have properties := successful_properties success
  obtain ⟨left, right, history, _⟩ := success
  refine ⟨properties.2.2.1, properties.2.2.2, ?_⟩
  intro index original present absent
  obtain ⟨anchor, earlier, _, survivor, at_anchor, contact⟩ :=
    prefix_removed_has_anchor history index original present absent
  exact ⟨anchor, earlier, survivor, at_anchor, contact⟩

end Navier.SourceProofs.Film.Coalescence

/-- info: 'Navier.Film.CoalescenceOrder.anchors_maximalIndependent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.anchors_maximalIndependent

/-- info: 'Navier.Film.CoalescenceOrder.sameGroup_iff_neighborOrEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.sameGroup_iff_neighborOrEqual

/-- info: 'Navier.Film.CoalescenceOrder.partitionOrderIndependent_iff_noInducedPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.partitionOrderIndependent_iff_noInducedPath

/-- info: 'Navier.Film.CoalescenceOrder.pairChecks_eq_groupPairChecks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.pairChecks_eq_groupPairChecks

/-- info: 'Navier.Film.CoalescenceOrder.radiusOne_path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.radiusOne_path

/-- info: 'Navier.Film.CoalescenceOrder.equalPhysical_differentWork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Film.CoalescenceOrder.equalPhysical_differentWork

/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_retainedAnchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_retainedAnchors
