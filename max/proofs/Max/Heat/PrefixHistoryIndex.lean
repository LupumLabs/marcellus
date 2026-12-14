import Max.Heat.PrefixHistorySplit

/-! # Recovering a split map from leaf pairs

Two candidates suffice at each occupied image prefix. Take the longest
common physical prefix of its interior, or of its exterior and flip.
The candidate contains the requested side. Counting tests equality. -/

namespace Max.PrefixHistory.Embeds

open HarmonicLiftBatches

set_option autoImplicit false

namespace Index

def common : Word → Word → Word
  | x :: xs, y :: ys => if x = y then x :: common xs ys else []
  | _, _ => []

theorem prefix_common (p x y : Word) :
    p <+: common x y ↔ p <+: x ∧ p <+: y := by
  induction p generalizing x y with
  | nil => simp
  | cons b p ih =>
    cases x <;> cases y <;> simp [common]
    split <;> simp [ih] <;> grind

/-- An empty family imposes no constraint on the common prefix. -/
abbrev Hull := Option Word

def merge : Hull → Hull → Hull
  | none, y => y
  | x, none => x
  | some x, some y => some (common x y)

def Fits (p : Word) (h : Hull) : Prop := ∀ x ∈ h, p <+: x

theorem fits_merge (p : Word) (h k : Hull) :
    Fits p (merge h k) ↔ Fits p h ∧ Fits p k := by
  cases h <;> cases k <;> simp [Fits, merge, prefix_common]

theorem fits_self (h : Hull) : Fits (h.getD []) h := by
  cases h <;> simp [Fits]

structure Summary where
  count : ℕ := 0
  hull : Hull := none

def Summary.push (s : Summary) (x : Word) : Summary :=
  ⟨s.count + 1, merge (some x) s.hull⟩

/-- Keys are image words. Each subtree summarizes the physical preimages. -/
inductive Tree where
  | empty
  | node (all : Summary) (here : Hull) (left right : Tree)

namespace Tree

def total : Tree → Summary
  | empty => {}
  | node s _ _ _ => s

def tip : Tree → Hull
  | empty => none
  | node _ h _ _ => h

def child (b : Bool) : Tree → Tree
  | empty => empty
  | node _ _ l r => if b then r else l

def insert (t : Tree) (x : Word) : Word → Tree
  | [] => node (t.total.push x) (merge (some x) t.tip) (t.child false) (t.child true)
  | false :: q => node (t.total.push x) t.tip ((t.child false).insert x q) (t.child true)
  | true :: q => node (t.total.push x) t.tip (t.child false) ((t.child true).insert x q)

def inside (t : Tree) : Word → Summary
  | [] => t.total
  | b :: q => (t.child b).inside q

def away (t : Tree) (b : Bool) : Hull :=
  merge t.tip (t.child (!b)).total.hull

def outside (t : Tree) : Word → Hull
  | [] => none
  | b :: q => merge (t.away b) ((t.child b).outside q)

theorem total_insert (t : Tree) (x y : Word) :
    (t.insert x y).total = t.total.push x := by
  cases y with
  | nil => rfl
  | cons b _ => cases b <;> rfl

theorem inside_insert (t : Tree) (x y q : Word) :
    (t.insert x y).inside q = if q <+: y then (t.inside q).push x else t.inside q := by
  induction q generalizing t y with
  | nil => simp [inside, total_insert]
  | cons b q ih =>
    cases y with
    | nil => cases b <;> simp [inside, insert, child]
    | cons c y => cases b <;> cases c <;> simp [inside, insert, child, ih]

theorem outside_insert (t : Tree) (x y q p : Word) :
    Fits p ((t.insert x y).outside q) ↔
      (¬q <+: y → p <+: x) ∧ Fits p (t.outside q) := by
  induction q generalizing t y with
  | nil => simp [outside]
  | cons b q ih =>
    cases y with
    | nil =>
      cases b <;> simp [outside, away, insert, tip, child, fits_merge, and_assoc] <;> simp [Fits]
    | cons c y =>
      cases b <;> cases c <;>
        simp [outside, away, insert, tip, child, total_insert, Summary.push, fits_merge, ih] <;>
        simp [Fits] <;> tauto

theorem inside_empty (q : Word) : empty.inside q = {} := by
  induction q <;> simp [inside, child, total, *]

theorem outside_empty (q : Word) : empty.outside q = none := by
  induction q <;> simp [outside, away, child, total, tip, merge, *]

/-- One local test per occupied key prefix in a full traversal. -/
def nodes : Tree → ℕ
  | empty => 0
  | node _ _ l r => 1 + l.nodes + r.nodes

private def descendants (t : Tree) := (t.child false).nodes + (t.child true).nodes

private theorem nodes_bounds (t : Tree) :
    t.descendants ≤ t.nodes ∧ t.nodes ≤ t.descendants + 1 := by
  cases t <;> simp [descendants, nodes, child]
  omega

private theorem descendants_insert (t : Tree) (x y : Word) :
    (t.insert x y).descendants ≤ t.descendants + y.length := by
  induction y generalizing t with
  | nil => simp [descendants, insert, child]
  | cons b y ih =>
    have recBound := ih (t.child b)
    have upper := (nodes_bounds ((t.child b).insert x y)).2
    have lower := (nodes_bounds (t.child b)).1
    cases b <;> rw [descendants, descendants] <;> simp [insert, child] at * <;> omega

end Tree

variable {n m : ℕ} {a : Trie n} {b : Trie m} {xs : List Word} {f : Word → Word}

def build (xs : List Word) (f g : Word → Word) : Tree :=
  xs.foldl (fun t x => t.insert (g x) (f x)) .empty

/-- After the root, each insertion adds at most one node per key bit. -/
theorem nodes_build {g : Word → Word} (len : ∀ x ∈ xs, (f x).length = m) :
    (build xs f g).nodes ≤ 1 + xs.length * m := by
  apply (Tree.nodes_bounds _).2.trans
  rw [Nat.add_comm 1]
  apply Nat.add_le_add_right
  induction xs using List.reverseRecOn with
  | nil => simp [build, Tree.descendants, Tree.child, Tree.nodes]
  | append_singleton xs x ih =>
    have add := Tree.descendants_insert (build xs f g) (g x) (f x)
    rw [len x (by simp)] at add
    have old := ih fun y hy => len y (by simp [hy])
    simp only [build, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, Nat.succ_mul] at add old ⊢
    omega

theorem count_build (xs : List Word) (f g : Word → Word) (q : Word) :
    ((build xs f g).inside q).count = xs.countP (fun x => decide (q <+: f x)) := by
  induction xs using List.reverseRecOn with
  | nil => simp [build, Tree.inside_empty]
  | append_singleton xs x ih =>
    simp only [build, List.foldl_append, List.foldl_cons, List.foldl_nil, Tree.inside_insert,
      List.countP_append, List.countP_singleton, decide_eq_true_eq] at ih ⊢
    split <;> simp [Summary.push, ih]

theorem fits_inside (xs : List Word) (f g : Word → Word) (q p : Word) :
    Fits p ((build xs f g).inside q).hull ↔ ∀ x ∈ xs, q <+: f x → p <+: g x := by
  induction xs using List.reverseRecOn with
  | nil => simp [build, Tree.inside_empty, Fits]
  | append_singleton xs x ih =>
    simp only [build, List.foldl_append, List.foldl_cons, List.foldl_nil, Tree.inside_insert,
      List.mem_append, List.mem_singleton] at ih ⊢
    split <;> simp only [Summary.push, fits_merge, ih]
    · simp [Fits]
      grind
    grind

theorem fits_outside (xs : List Word) (f g : Word → Word) (q p : Word) :
    Fits p ((build xs f g).outside q) ↔ ∀ x ∈ xs, ¬q <+: f x → p <+: g x := by
  induction xs using List.reverseRecOn with
  | nil => simp [build, Tree.outside_empty, Fits]
  | append_singleton xs x ih =>
    simp only [build, List.foldl_append, List.foldl_cons, List.foldl_nil, Tree.outside_insert,
      List.mem_append, List.mem_singleton] at ih ⊢
    rw [ih]
    grind

def size (t : Tree) (h : Hull) : ℕ := (t.inside (h.getD [])).count

/-- The exterior can be empty. Then the interior is the entire support. -/
def test (t : Tree) (s : Summary) (e : Hull) : Bool :=
  size t s.hull == s.count || size t e + s.count == t.total.count

def visit (t : Tree) : Tree → Hull → Bool
  | .empty, _ => true
  | .node s h l r, e =>
    (s.count == 0 || test t s e) &&
    visit t l (merge e (merge h r.total.hull)) &&
    visit t r (merge e (merge h l.total.hull))

private theorem merge_assoc (x y z : Hull) :
    merge (merge x y) z = merge x (merge y z) := by
  cases x <;> cases y <;> cases z <;> simp [merge]
  have ext {a b : Word} (eq : ∀ p, p <+: a ↔ p <+: b) : a = b :=
    ((eq a).mp List.prefix_rfl).eq_of_length_le ((eq b).mpr List.prefix_rfl).length_le
  apply ext
  intro p
  simp only [prefix_common, and_assoc]

theorem visit_iff (t u : Tree) (e : Hull) :
    visit t u e = true ↔ ∀ q, 0 < (u.inside q).count →
      test t (u.inside q) (merge e (u.outside q)) = true := by
  induction u generalizing e with
  | empty => simp [visit, Tree.inside_empty]
  | node s h l r il ir =>
    simp only [visit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, il, ir]
    have nil : merge e none = e := by cases e <;> rfl
    constructor
    · rintro ⟨⟨base, left⟩, right⟩ (_ | ⟨(_ | _), q⟩) pos
      · change 0 < s.count at pos
        rw [Tree.outside, nil]
        exact base.resolve_left (by omega)
      · rw [Tree.outside, ← merge_assoc]
        exact left q pos
      rw [Tree.outside, ← merge_assoc]
      exact right q pos
    intro all
    refine ⟨⟨or_iff_not_imp_left.mpr fun pos => ?_, fun q pos => ?_⟩, fun q pos => ?_⟩
    · have go := all [] (Nat.pos_of_ne_zero pos)
      rw [Tree.outside, nil] at go
      exact go
    · rw [merge_assoc]
      exact all (false :: q) pos
    rw [merge_assoc]
    exact all (true :: q) pos

def physical (xs : List Word) := build xs id (fun _ => [])
def image (xs : List Word) (f : Word → Word) := build xs f id

private theorem physical_count (xs : List Word) (p : Word) :
    ((physical xs).inside p).count = xs.countP (fun x => decide (p <+: x)) :=
  count_build ..

private theorem physical_total (xs : List Word) : (physical xs).total.count = xs.length := by
  simpa [Tree.inside] using physical_count xs []

private theorem image_count (xs : List Word) (f : Word → Word) (q : Word) :
    ((image xs f).inside q).count = xs.countP (fun x => decide (q <+: f x)) :=
  count_build ..

private theorem exact_side {h : Hull} {P : Word → Bool}
    (spec : ∀ p, Fits p h ↔ ∀ x ∈ xs, P x → p <+: x)
    (eq : size (physical xs) h = xs.countP P) :
    ∀ x ∈ xs, h.getD [] <+: x ↔ P x := by
  let Q := fun x => decide (h.getD [] <+: x)
  have incl := (spec _).mp (fits_self h)
  have all : (xs.filter Q).countP P = (xs.filter Q).length := by
    rw [List.countP_filter, ← List.countP_eq_length_filter, ← physical_count]
    apply Eq.trans _ eq.symm
    apply List.countP_congr
    intro x hx
    simpa [Q] using incl x hx
  intro x hx
  exact ⟨fun hit => List.countP_eq_length.mp all x
    (List.mem_filter.mpr ⟨hx, decide_eq_true hit⟩), incl x hx⟩

private theorem side_count {h : Hull} {P : Word → Bool} {p : Word}
    (spec : ∀ r, Fits r h ↔ ∀ x ∈ xs, P x → r <+: x)
    (pos : 0 < xs.countP P) (exactly : ∀ x ∈ xs, p <+: x ↔ P x) :
    size (physical xs) h = xs.countP P := by
  obtain ⟨x, hx, hit⟩ := List.countP_pos_iff.mp pos
  have fit := (spec p).mpr fun y hy => (exactly y hy).mpr
  have below : p <+: h.getD [] := by
    cases h with
    | some _ => simpa [Fits] using fit
    | none =>
      have bad := (spec (false :: x)).mp (by simp [Fits]) x hx hit
      simpa using bad.length_le
  rw [size, physical_count]
  exact List.countP_congr fun y hy => by
    simp only [decide_eq_true_eq]
    exact ⟨fun h' => (exactly y hy).mp (below.trans h'), (spec _).mp (fits_self h) y hy⟩

private def hit (q : Word) (f : Word → Word) (x : Word) := decide (q <+: f x)
private def miss (q : Word) (f : Word → Word) (x : Word) := decide ¬hit q f x

private theorem complement (xs : List Word) (q : Word) (f : Word → Word) :
    xs.length = xs.countP (hit q f) + xs.countP (miss q f) :=
  List.length_eq_countP_add_countP _

private theorem interior (xs : List Word) (q : Word) (f : Word → Word) (p : Word) :
    Fits p ((image xs f).inside q).hull ↔ ∀ x ∈ xs, hit q f x → p <+: x := by
  simp [image, fits_inside, hit]

private theorem exterior (xs : List Word) (q : Word) (f : Word → Word) (p : Word) :
    Fits p ((image xs f).outside q) ↔ ∀ x ∈ xs, miss q f x → p <+: x := by
  simp [image, fits_outside, miss, hit]

private theorem dominates {h : Hull} {P : Word → Bool}
    (spec : ∀ p, Fits p h ↔ ∀ x ∈ xs, P x → p <+: x)
    (len : ∀ x ∈ xs, x.length = n) : (h.getD []).length ≤ n := by
  by_cases pos : ∃ x ∈ xs, P x
  · obtain ⟨x, hx, hp⟩ := pos
    exact ((spec _).mp (fits_self h) x hx hp).length_le.trans_eq (len x hx)
  cases h with
  | none => exact Nat.zero_le _
  | some x =>
    have bad := (spec (false :: x)).mpr fun y hy hit' => (pos ⟨y, hy, hit'⟩).elim
    simp [Fits] at bad
    simpa using bad.length_le

/-- A reference prefix missing the entire image has constant false truth. -/
def route (t u : Tree) (q : Word) : Split :=
  let s := u.inside q
  if s.count = 0 then ⟨[], true⟩
  else if size t s.hull = s.count then ⟨s.hull.getD [], false⟩
  else ⟨(u.outside q).getD [], true⟩

private theorem legal (len : ∀ x ∈ xs, x.length = n) (q : Word) :
    (route (physical xs) (image xs f) q).probe.length ≤ n := by
  unfold route
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact dominates (interior xs q f) len
  exact dominates (exterior xs q f) len

private theorem agrees (ok : visit (physical xs) (image xs f) none = true)
    (q x : Word) (hx : x ∈ xs) : (route (physical xs) (image xs f) q).matches q x (f x) := by
  unfold route
  dsimp only
  split
  · next empty =>
      rw [image_count, List.countP_eq_zero] at empty
      have off : ¬q <+: f x := fun ht => empty x hx (decide_eq_true ht)
      simp [Split.matches, off]
  next pos =>
    have t := (visit_iff ..).mp ok q (Nat.pos_of_ne_zero pos)
    simp only [test, Bool.or_eq_true, beq_iff_eq, merge, physical_total] at t
    split
    · next direct =>
        rw [image_count] at direct
        have eq := exact_side (interior xs q f) direct x hx
        simp [Split.matches, eq, hit]
    next other =>
      have eq := t.resolve_left other
      rw [image_count] at eq
      have sizeEq : size (physical xs) ((image xs f).outside q) = xs.countP (miss q f) := by
        change _ + xs.countP (hit q f) = _ at eq
        have := complement xs q f
        omega
      have side := exact_side (exterior xs q f) sizeEq x hx
      simp [Split.matches, side, miss, hit]

private theorem complete {q : Word} {s : Split}
    (pos : 0 < ((image xs f).inside q).count)
    (same : ∀ x ∈ xs, s.matches q x (f x)) :
    test (physical xs) ((image xs f).inside q) ((image xs f).outside q) = true := by
  rw [image_count] at pos
  simp only [test, Bool.or_eq_true, beq_iff_eq, physical_total, image_count]
  by_cases full : xs.countP (miss q f) = 0
  · left
    apply side_count (p := []) (interior xs q f) pos
    intro x hx
    have off := List.countP_eq_zero.mp full x hx
    simpa [miss] using off
  cases flip : s.flip with
  | false =>
    left
    apply side_count (p := s.probe) (interior xs q f) pos
    intro x hx
    simpa [Split.matches, flip, hit] using same x hx
  | true =>
    right
    rw [complement xs q f, Nat.add_comm]
    apply congrArg (xs.countP (hit q f) + ·)
    apply side_count (p := s.probe) (exterior xs q f) (Nat.pos_of_ne_zero full)
    intro x hx
    have := same x hx
    by_cases hp : s.probe <+: x <;> simp [Split.matches, flip, hp, miss, hit] at this ⊢ <;>
      simp [this]

private theorem nodup {g : Word → Word} (len : ∀ x ∈ xs, (f x).length = m) :
    (xs.map f).Nodup ↔ ∀ x ∈ xs, ((build xs f g).inside (f x)).count = 1 := by
  have count (x) (hx : x ∈ xs) :
      (xs.map f).count (f x) = ((build xs f g).inside (f x)).count := by
    rw [count_build, List.count_eq_countP, List.countP_map]
    apply List.countP_congr
    intro y hy
    simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun eq => eq ▸ List.prefix_rfl,
      fun pre => (pre.eq_of_length ((len x hx).trans (len y hy).symm)).symm⟩
  rw [List.nodup_iff_count_eq_one]
  constructor
  · intro all x hx
    rw [← count x hx]
    exact all _ (List.mem_map_of_mem hx)
  intro all y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [count x hx, all x hx]

/-- Only the list of live physical words and the map are supplied. -/
def accepts (a : Trie n) (b : Trie m) (xs : List Word) (f : Word → Word) : Bool :=
  let t := physical xs
  let u := image xs f
  decide (xs.length = a.volume 0 ∧ ∀ x ∈ xs,
    0 < a.weight x ∧ a.weight x ≤ b.weight (f x) ∧
    (t.inside x).count = 1 ∧ (u.inside (f x)).count = 1) && visit t u none

def synthesize (xs : List Word) (f : Word → Word) : Word → Split :=
  route (physical xs) (image xs f)

theorem to_check (ok : accepts a b xs f = true) :
    check a b xs f (synthesize xs f) = true := by
  obtain ⟨rows, go⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sizeEq, all⟩ := of_decide_eq_true rows
  have phys (x) (hx : x ∈ xs) := a.support x (all x hx).1
  have ref (x) (hx : x ∈ xs) := b.support _ ((all x hx).1.trans_le (all x hx).2.1)
  have uniq := (nodup (f := id) (g := fun _ => []) phys).mpr fun x hx => (all x hx).2.2.1
  refine decide_eq_true ⟨by simpa using uniq, sizeEq,
    (nodup (g := id) ref).mpr fun x hx => (all x hx).2.2.2, fun q hq x hx => ?_⟩
  obtain ⟨y, hy, hit'⟩ := (mem_probes ..).mp hq
  exact ⟨(legal phys _).trans_eq (phys _ hx).symm,
    hit'.length_le.trans_eq ((ref y hy).trans (ref x hx).symm),
    (all x hx).1, (all x hx).2.1, agrees go q x hx⟩

theorem of_check {r : Word → Split} (ok : check a b xs f r = true) :
    accepts a b xs f = true := by
  obtain ⟨uniq, sizeEq, mapped, rows⟩ := of_decide_eq_true ok
  have base (x) (hx : x ∈ xs) :=
    rows [] ((mem_probes ..).mpr ⟨x, hx, List.nil_prefix⟩) x hx
  have phys (x) (hx : x ∈ xs) := a.support x (base x hx).2.2.1
  have ref (x) (hx : x ∈ xs) := b.support _ ((base x hx).2.2.1.trans_le (base x hx).2.2.2.1)
  have src := (nodup (f := id) (g := fun _ => []) phys).mp (by simpa using uniq)
  have dst := (nodup (g := id) ref).mp mapped
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨sizeEq, fun x hx =>
    ⟨(base x hx).2.2.1, (base x hx).2.2.2.1, src x hx, dst x hx⟩⟩, ?_⟩
  apply (visit_iff ..).mpr
  intro q pos
  apply complete (s := r q) pos
  rw [image_count] at pos
  obtain ⟨y, hy, hq⟩ := List.countP_pos_iff.mp pos
  exact fun x hx => (rows q ((mem_probes ..).mpr ⟨y, hy, of_decide_eq_true hq⟩) x hx).2.2.2.2

theorem realized (ok : accepts a b xs f = true) :
    Realizes a b f (synthesize xs f) := by
  have eq : recover xs f (synthesize xs f) = synthesize xs f := by
    funext q
    unfold recover
    split
    · rfl
    next miss' =>
      have empty : ((image xs f).inside q).count = 0 := by
        rw [image_count, List.countP_eq_zero]
        exact fun x hx hit' => miss' ⟨x, hx, of_decide_eq_true hit'⟩
      simp [synthesize, route, empty]
  rw [← eq]
  exact checked (to_check ok)

/-- Rejection refutes this map when the physical list is certified independently. -/
theorem iff_list (uniq : xs.Nodup) (count : xs.length = a.volume 0)
    (live : ∀ x ∈ xs, 0 < a.weight x) : Embeds a b f ↔ accepts a b xs f = true := by
  refine ⟨fun ab => ?_, fun ok => (realized ok).embedding⟩
  choose r bound same using ab.pull
  apply of_check (r := r)
  have len (x) (hx : x ∈ xs) := b.support _ ((live x hx).trans_le (ab.bound x))
  refine decide_eq_true ⟨uniq, count,
    (List.nodup_map_iff_inj_on uniq).mpr (fun x hx y hy => ab.injective (live x hx) (live y hy)),
    fun q hq x hx => ?_⟩
  obtain ⟨y, hy, hit'⟩ := (mem_probes ..).mp hq
  exact ⟨(bound q).trans_eq (a.support x (live x hx)).symm,
    hit'.length_le.trans_eq ((len y hy).trans (len x hx).symm),
    live x hx, ab.bound x, same q x (live x hx)⟩

theorem iff_accepts : Embeds a b f ↔ ∃ xs, accepts a b xs f = true := by
  rw [iff_check]
  exact ⟨fun ⟨xs, _, h⟩ => ⟨xs, of_check h⟩, fun ⟨xs, h⟩ => ⟨xs, _, to_check h⟩⟩

open HarmonicLiftRobust

/-- Below four live leaves one side of every split is empty or a singleton. -/
theorem small (few : a.volume 0 ≤ 3)
    (inj : Set.InjOn f {x | 0 < a.weight x}) (bound : ∀ x, a.weight x ≤ b.weight (f x)) :
    Embeds a b f := by
  let A := (words n).filter (fun x => 0 < a.weight x)
  have mem (x) (hx : 0 < a.weight x) : x ∈ A :=
    Finset.mem_filter.mpr ⟨mem_words.mpr (a.support x hx), hx⟩
  have card : A.card = a.volume 0 := by
    unfold A
    rw [Trie.volume_eq, Finset.card_filter]
    simp [PrefixExchange.ball]
  have one (P : Word → Prop) [DecidablePred P] (h : (A.filter P).card ≤ 1) :
      ∃ s : Split, s.probe.length ≤ n ∧ ∀ x, 0 < a.weight x →
        (decide (s.probe <+: x) ^^ s.flip) = decide (P x) := by
    by_cases pos : ∃ x, 0 < a.weight x ∧ P x
    · obtain ⟨y, hy, hp⟩ := pos
      refine ⟨⟨y, false⟩, (a.support y hy).le, fun x hx => ?_⟩
      have eq : y <+: x ↔ P x := by
        constructor
        · intro hit'
          rw [← hit'.eq_of_length ((a.support y hy).trans (a.support x hx).symm)]
          exact hp
        intro hit'
        have same := Finset.card_le_one_iff.mp h
          (Finset.mem_filter.mpr ⟨mem y hy, hp⟩) (Finset.mem_filter.mpr ⟨mem x hx, hit'⟩)
        rw [same]
      simp [eq]
    refine ⟨⟨[], true⟩, Nat.zero_le _, fun x hx => ?_⟩
    simp [show ¬P x from fun h' => pos ⟨x, hx, h'⟩]
  refine ⟨inj, bound, fun q => ?_⟩
  let P := fun x => q <+: f x
  by_cases pos : (A.filter P).card ≤ 1
  · exact one P pos
  have partition := Finset.card_filter_add_card_filter_not (s := A) P
  obtain ⟨s, len, agree⟩ := one (fun x => ¬P x) (by omega)
  refine ⟨⟨s.probe, !s.flip⟩, len, fun x hx => ?_⟩
  have eq := agree x hx
  unfold P at eq
  cases flip : s.flip <;> simp [Split.matches, flip] at eq ⊢ <;> simp [eq]

private def four : List Word := [[false,false], [false,true], [true,false], [true,true]]

private def bent : Word → Word
  | [true, true] => [true, false, false]
  | x => false :: x

/-- The three words below 0 require a flip. Swapping two physical labels
keeps all image counts and weights but destroys the split below 00. -/
theorem four_control :
    let a : Trie 2 := .uniform 1
    let b : Trie 3 := .uniform 1
    Realizes a b bent (synthesize four bent) ∧
    (synthesize four bent [false]).probe = [true, true] ∧
    (synthesize four bent [false]).flip = true ∧
    (∀ s : Split, (∀ x ∈ four, s.matches [false] x (bent x)) → s.flip = true) ∧
    (∀ q, ((image four bent).inside q).count =
      ((image four (bent ∘ List.reverse)).inside q).count) ∧
    ¬Embeds a b (bent ∘ List.reverse) := by
  intro a b
  refine ⟨realized (by decide +kernel), rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨(_ | ⟨c, p⟩), (_ | _)⟩ same <;> try rfl
    · have := same [true, true] (by decide)
      simp [Split.matches, bent] at this
    have left := same [false, false] (by decide)
    have right := same [true, false] (by decide)
    simp [Split.matches, bent] at left right
    grind
  · intro q
    rw [image_count, image_count]
    simp only [four, List.countP_cons, List.countP_nil, Function.comp_apply,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    omega
  rw [iff_list (xs := four) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

example :
    let a : Trie 2 := .uniform 1
    accepts a a (four.set 0 [false,true]) id = false ∧
    accepts a a four (fun _ => [false,true]) = false ∧
    accepts a a (four.drop 1) id = false ∧
    accepts a (.uniform 0 : Trie 2) four id = false ∧
    accepts (.uniform 0 : Trie 2) a [] id = true := by decide +kernel

end Index
end Max.PrefixHistory.Embeds
