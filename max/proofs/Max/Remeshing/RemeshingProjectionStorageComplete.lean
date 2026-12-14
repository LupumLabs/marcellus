import Max.Remeshing.RemeshingProjectionNested

/-! # Storage certificates are complete

Fix letters `letter : L → Projection H`, a read `g`, a constant `c`, labelled edges
`edge : N → L → N → Prop` with a start node and accepting nodes, and a set `X₀` of start states.
The supply bound says that `-(c * lam ^ 2) ≤ supply g lam (w.map letter) x` for every word `w`
that some path from the start node reads into an accepting node, every `x ∈ X₀` and every `lam`.
By `supply_lower`, every storage certificate satisfies this inequality for every word it accepts
from its start node, every reachable state `x` of its start node and every `lam`.

`exists_storageCertificate` is the converse, with no hypothesis on `c` or `X₀`. The certificate
`valueCertificate` lives on `Option N`. From `o`, it has an edge labelled `l` to `some n'` for
every edge of `edge` from `o.getD start` to `n'` labelled `l` such that some word is accepted from
`n'` (`Live`); no edge enters the start node `none`, whose reachable states are exactly `X₀`
(`rootReach_none`). By `accepts_rootEdge`, `o` accepts the words that `edge` accepts from
`o.getD start`. The storage at `o` is `value` at `o.getD start`, Mathlib's `iSup` in `ℝ` over
the accepted words `w` of `-supply g lam (w.map letter) x`, when some word is accepted from
`o.getD start`, and `c * lam ^ 2` otherwise. That `iSup` is the least upper bound of a family
that is nonempty and bounded above, and Mathlib's fallback value `0` otherwise, when no least
upper bound exists; `RootReach.bounded` bounds the family above at every reachable state, from the
supply bound and one edge at a time (`bounded_edge`).

`supply_bound_iff` combines both directions. For `0 ≤ c`, `read_bound_iff` states the same with
the bound of `StorageCertificate.read_sq_le` in place of the supply bound.

In `RemeshingProjectionStorageCompleteControls`, `reentrant_bound` and `reentrant_no_certificate`
give labelled edges on `Bool` and `X₀ = {(3, 4)}` for which the supply bound holds but no
certificate on `Bool` accepts the same words with `(3, 4)` reachable at its start node.
`dead_value_step_fails` gives an edge into a node from which no word is accepted along which
`value` breaks the step inequality, and `dead_start_value_exceeds` a start node from which no word
is accepted where `value` exceeds `c * lam ^ 2`. By `read_bound_needs_nonneg`, the two sides of
`read_bound_iff` differ in an example with `c = -1`.

`value_le_storage`: the storage of every certificate is at least `value` of its own edges and
accepting nodes, at its reachable states of nodes from which some word is accepted. The last
clause of `exists_storageCertificate` follows: its certificate has at most the storage of every
certificate on `Option N` with the same edges and accepting nodes, at the reachable states of the
latter at such nodes. `value_isLUB` is the dynamic programming identity: at such a node, if the
family is bounded above, `value n x lam` is the least upper bound of `0` (when `n` accepts) and of
the numbers `value n' (letter l x) lam - (‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ)`
over the edges from `n` labelled `l` to nodes `n'` from which some word is accepted.

`exists_state_storage_iff` concerns every word over the letters. A single storage `S` with
`S (letter l x) lam - S x lam ≤ ‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ` for
every letter `l` at every `x` of the orbit `Orbit letter X₀`, nonnegative on the orbit and at most
`c * lam ^ 2` on `X₀`, exists if and only if the supply bound holds on `X₀` for every word.

There is no conflict with `per_letter_storage_impossible` and
`StorageCertificate.per_letter_impossible`. They apply only to storages of the shape
`A y + lam * B y + s * lam ^ 2` with a constant `s`, and nothing here asserts that shape; the
second also requires every state to be reachable at the start node.
-/

namespace Max.RemeshingProjectionStorageComplete

open RemeshingProjectionCycle RemeshingProjectionNested
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N L : Type*}
  {letter : L → Projection H} {g : H} {c : ℝ}

section Value

/-- Some word is accepted from `n`. -/
def Live (edge : N → L → N → Prop) (accept : N → Prop) (n : N) : Prop :=
  ∃ w, Accepts edge accept n w

/-- Mathlib's `iSup` in `ℝ` of the family `-supply g lam (w.map letter) x` over the words `w`
accepted from `n`: its least upper bound if the family is nonempty and bounded above, and the
fallback value `0` otherwise. -/
noncomputable def value (letter : L → Projection H) (g : H) (edge : N → L → N → Prop)
    (accept : N → Prop) (n : N) (x : H) (lam : ℝ) : ℝ :=
  ⨆ w : {w : List L // Accepts edge accept n w}, -supply g lam (w.1.map letter) x

variable {edge : N → L → N → Prop} {accept : N → Prop}

/-- If the family is bounded above, `-supply g lam (w.map letter) x ≤ value` for every word `w`
accepted from `n`. -/
theorem le_value {n : N} {x : H} {lam B : ℝ}
    (bdd : ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) {w : List L}
    (acc : Accepts edge accept n w) :
    -supply g lam (w.map letter) x ≤ value letter g edge accept n x lam :=
  le_ciSup (f := fun w : {w : List L // Accepts edge accept n w} =>
    -supply g lam (w.1.map letter) x) ⟨B, by rintro _ ⟨w, rfl⟩; exact bdd w.1 w.2⟩ ⟨w, acc⟩

/-- At a node from which some word is accepted, `value` is at most every bound on the family. -/
theorem value_le {n : N} {x : H} {lam B : ℝ} (live : Live edge accept n)
    (bdd : ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) :
    value letter g edge accept n x lam ≤ B := by
  obtain ⟨w, hw⟩ := live
  have : Nonempty {w : List L // Accepts edge accept n w} := ⟨⟨w, hw⟩⟩
  exact ciSup_le fun w => bdd w.1 w.2

/-- `value` depends only on the accepted words. -/
theorem value_congr {N' : Type*} {edge' : N' → L → N' → Prop} {accept' : N' → Prop} {n : N}
    {n' : N'} (h : ∀ w, Accepts edge accept n w ↔ Accepts edge' accept' n' w) (x : H) (lam : ℝ) :
    value letter g edge accept n x lam = value letter g edge' accept' n' x lam := by
  show sSup (Set.range _) = sSup (Set.range _)
  congr 1
  ext v
  constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨w, (h w).mp hw⟩, rfl⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨w, (h w).mpr hw⟩, rfl⟩

/-- A bound on the family at `n` and `x` gives one at `n'` and `letter l x` along an edge. -/
theorem bounded_edge {n n' : N} {l : L} {x : H} {lam : ℝ} (he : edge n l n')
    (bdd : ∃ B, ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) :
    ∃ B, ∀ w, Accepts edge accept n' w → -supply g lam (w.map letter) (letter l x) ≤ B := by
  obtain ⟨B, hB⟩ := bdd
  refine ⟨B + (‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ), fun w hw => ?_⟩
  have h := hB (l :: w) ⟨n', he, hw⟩
  simp only [List.map_cons, supply] at h
  linarith

/-- If the family at `n` and `x` is bounded above, `value` satisfies the step inequality along
every edge from `n` to a node from which some word is accepted. -/
theorem value_step {n n' : N} {l : L} {x : H} {lam : ℝ} (he : edge n l n')
    (live : Live edge accept n')
    (bdd : ∃ B, ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) :
    value letter g edge accept n' (letter l x) lam - value letter g edge accept n x lam ≤
      ‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ := by
  obtain ⟨B, hB⟩ := bdd
  have h : value letter g edge accept n' (letter l x) lam ≤ value letter g edge accept n x lam +
      (‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ) :=
    value_le live fun w hw => by
      have := le_value hB (w := l :: w) ⟨n', he, hw⟩
      simp only [List.map_cons, supply] at this
      linarith
  linarith

/-- If the family is bounded above, `value` is nonnegative at an accepting node. -/
theorem value_nonneg {n : N} {x : H} {lam : ℝ} (acc : accept n)
    (bdd : ∃ B, ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) :
    0 ≤ value letter g edge accept n x lam := by
  obtain ⟨B, hB⟩ := bdd
  have h := le_value (letter := letter) (g := g) hB (w := []) acc
  simpa [supply] using h

/-- The dynamic programming identity: at a node from which some word is accepted, if the family
is bounded above, `value` is the least upper bound of `0` (when `n` accepts) and of
`value n' (letter l x) lam - (‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ)` over the
edges from `n` labelled `l` to nodes `n'` from which some word is accepted. -/
theorem value_isLUB {n : N} {x : H} {lam : ℝ} (live : Live edge accept n)
    (bdd : ∃ B, ∀ w, Accepts edge accept n w → -supply g lam (w.map letter) x ≤ B) :
    IsLUB {v | (accept n ∧ v = 0) ∨ ∃ l n', edge n l n' ∧ Live edge accept n' ∧
        v = value letter g edge accept n' (letter l x) lam -
          (‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ)}
      (value letter g edge accept n x lam) := by
  refine ⟨?_, fun b hb => value_le live fun w hw => ?_⟩
  · rintro v (⟨acc, rfl⟩ | ⟨l, n', he, live', rfl⟩)
    · exact value_nonneg acc bdd
    · have := value_step he live' bdd
      linarith
  · cases w with
    | nil =>
      have := hb (a := 0) (Or.inl ⟨hw, rfl⟩)
      simpa [supply] using this
    | cons l w =>
      obtain ⟨n', he, hw'⟩ := hw
      have h1 := hb (Or.inr ⟨l, n', he, ⟨w, hw'⟩, rfl⟩)
      obtain ⟨B', hB'⟩ := bounded_edge he bdd
      have h2 := le_value hB' hw'
      simp only [List.map_cons, supply]
      linarith

end Value

section Certificate

/-- Soundness in supply form: for every word accepted from the start node and every reachable state
`x` of the start node, `-(c * lam ^ 2) ≤ supply g lam (w.map letter) x`. -/
theorem supply_lower (C : StorageCertificate N L letter g c) {w : List L}
    {x : H} (hx : C.reach C.start x) (acc : Accepts C.edge C.accept C.start w) (lam : ℝ) :
    -(c * lam ^ 2) ≤ supply g lam (w.map letter) x := by
  have h1 := C.tail lam w C.start x hx acc
  have h2 := C.start_le x lam hx
  linarith

/-- The Bellman inequality: the storage of a certificate is at least `value` of its edges and
accepting nodes, at reachable states of nodes from which some word is accepted. -/
theorem value_le_storage (C : StorageCertificate N L letter g c) {n : N}
    {x : H} (lam : ℝ) (hx : C.reach n x) (live : Live C.edge C.accept n) :
    value letter g C.edge C.accept n x lam ≤ C.storage n x lam :=
  value_le live fun w hw => by
    have := C.tail lam w n x hx hw
    linarith

/-- The edges of the value certificate: from `o` to `some n'` labelled `l` for every edge of `edge`
from `o.getD start` to `n'` labelled `l` such that some word is accepted from `n'`. No edge
enters `none`. -/
def rootEdge (edge : N → L → N → Prop) (accept : N → Prop) (start : N) (o : Option N) (l : L)
    (o' : Option N) : Prop :=
  ∃ n', o' = some n' ∧ edge (o.getD start) l n' ∧ Live edge accept n'

/-- With the accepting nodes `o` such that `accept (o.getD start)`, `rootEdge` accepts from `o`
the words that `edge` accepts from `o.getD start`. -/
theorem accepts_rootEdge (edge : N → L → N → Prop) (accept : N → Prop) (start : N) (o : Option N)
    (w : List L) :
    Accepts (rootEdge edge accept start) (fun o => accept (o.getD start)) o w ↔
      Accepts edge accept (o.getD start) w := by
  induction w generalizing o with
  | nil => exact Iff.rfl
  | cons l w ih =>
    constructor
    · rintro ⟨o', ⟨n', rfl, he, -⟩, h⟩
      exact ⟨n', he, (ih (some n')).mp h⟩
    · rintro ⟨n', he, h⟩
      exact ⟨some n', ⟨n', rfl, he, w, h⟩, (ih (some n')).mpr h⟩

/-- The reachable states of the value certificate: the states of `X₀` at `none`, and `letter l x`
at `some n'` whenever `x` is reachable at `o` and `edge (o.getD start) l n'`. -/
inductive RootReach (edge : N → L → N → Prop) (start : N) (letter : L → Projection H)
    (X₀ : Set H) : Option N → H → Prop
  | root (x : H) : x ∈ X₀ → RootReach edge start letter X₀ none x
  | step (o : Option N) (l : L) (n' : N) (x : H) : RootReach edge start letter X₀ o x →
      edge (o.getD start) l n' → RootReach edge start letter X₀ (some n') (letter l x)

/-- The reachable states at `none` are the states of `X₀`. -/
theorem rootReach_none {edge : N → L → N → Prop} {start : N} {X₀ : Set H} {x : H} :
    RootReach edge start letter X₀ none x ↔ x ∈ X₀ :=
  ⟨fun h => by cases h; assumption, RootReach.root x⟩

/-- Under the supply bound, if `x` is reachable at `o`, the family defining `value` at
`o.getD start` and `x` is bounded above. -/
theorem RootReach.bounded {edge : N → L → N → Prop} {start : N} {accept : N → Prop} {X₀ : Set H}
    (bound : ∀ w, Accepts edge accept start w → ∀ x ∈ X₀, ∀ lam,
      -(c * lam ^ 2) ≤ supply g lam (w.map letter) x)
    {o : Option N} {x : H} (h : RootReach edge start letter X₀ o x) (lam : ℝ) :
    ∃ B, ∀ w, Accepts edge accept (o.getD start) w → -supply g lam (w.map letter) x ≤ B := by
  induction h with
  | root x hx => exact ⟨c * lam ^ 2, fun w hw => by linarith [bound w hw x hx lam]⟩
  | step o l n' x _ he ih => exact bounded_edge he ih

open scoped Classical in
/-- The storage of the value certificate: `value` at `o.getD start` when some word is accepted
there, and `c * lam ^ 2` otherwise. -/
noncomputable def rootStorage (edge : N → L → N → Prop) (accept : N → Prop) (start : N)
    (letter : L → Projection H) (g : H) (c : ℝ) (o : Option N) (x : H) (lam : ℝ) : ℝ :=
  if Live edge accept (o.getD start) then value letter g edge accept (o.getD start) x lam
  else c * lam ^ 2

/-- The value certificate on `Option N`, under the supply bound. -/
noncomputable def valueCertificate (edge : N → L → N → Prop) (start : N) (accept : N → Prop)
    (X₀ : Set H) (bound : ∀ w, Accepts edge accept start w → ∀ x ∈ X₀, ∀ lam,
      -(c * lam ^ 2) ≤ supply g lam (w.map letter) x) :
    StorageCertificate (Option N) L letter g c where
  edge := rootEdge edge accept start
  start := none
  accept o := accept (o.getD start)
  reach := RootReach edge start letter X₀
  storage := rootStorage edge accept start letter g c
  reach_edge := by
    rintro o l o' x ⟨n', rfl, he, -⟩ hx
    exact RootReach.step o l n' x hx he
  step := by
    rintro o l o' x lam ⟨n', rfl, he, live'⟩ hx
    have live : Live edge accept (o.getD start) := by
      obtain ⟨w, hw⟩ := live'
      exact ⟨l :: w, n', he, hw⟩
    have live'' : Live edge accept ((some n').getD start) := live'
    rw [rootStorage, rootStorage, if_pos live, if_pos live'']
    exact value_step he live' (hx.bounded bound lam)
  start_le := by
    intro x lam hx
    have hx' := rootReach_none.mp hx
    rw [rootStorage]
    split_ifs with live
    · exact value_le live fun w hw => by linarith [bound w hw x hx' lam]
    · exact le_rfl
  accept_nonneg := by
    intro o x lam acc hx
    have live : Live edge accept (o.getD start) := ⟨[], acc⟩
    rw [rootStorage, if_pos live]
    exact value_nonneg acc (hx.bounded bound lam)

/-- Completeness: under the supply bound on `X₀` for every word accepted from `start`, some
certificate `C` on `Option N` accepts from its start node exactly these words, has exactly `X₀` as
reachable states of its start node, and has storage `value` of its own edges and accepting nodes at
every node `o` from which some word is accepted. For every certificate `C'` on `Option N` with the
same edges and accepting nodes, `C.storage o x lam ≤ C'.storage o x lam` at such `o` and every
reachable state `x` of `C'` at `o`. -/
theorem exists_storageCertificate (edge : N → L → N → Prop) (start : N) (accept : N → Prop)
    (X₀ : Set H) (bound : ∀ w, Accepts edge accept start w → ∀ x ∈ X₀, ∀ lam,
      -(c * lam ^ 2) ≤ supply g lam (w.map letter) x) :
    ∃ C : StorageCertificate (Option N) L letter g c,
      (∀ w, Accepts C.edge C.accept C.start w ↔ Accepts edge accept start w) ∧
      (∀ x, C.reach C.start x ↔ x ∈ X₀) ∧
      (∀ o, Live C.edge C.accept o → ∀ x lam,
        C.storage o x lam = value letter g C.edge C.accept o x lam) ∧
      ∀ C' : StorageCertificate (Option N) L letter g c, C'.edge = C.edge →
        C'.accept = C.accept → ∀ o x lam, C'.reach o x → Live C.edge C.accept o →
          C.storage o x lam ≤ C'.storage o x lam := by
  set C := valueCertificate edge start accept X₀ bound
  have acc : ∀ o w, Accepts C.edge C.accept o w ↔ Accepts edge accept (o.getD start) w :=
    accepts_rootEdge edge accept start
  have storage : ∀ o, Live C.edge C.accept o → ∀ x lam,
      C.storage o x lam = value letter g C.edge C.accept o x lam := by
    intro o live x lam
    have live' : Live edge accept (o.getD start) := by
      obtain ⟨w, hw⟩ := live
      exact ⟨w, (acc o w).mp hw⟩
    change rootStorage edge accept start letter g c o x lam = _
    rw [rootStorage, if_pos live', value_congr (acc o)]
  refine ⟨C, acc none, fun x => rootReach_none, storage, ?_⟩
  intro C' hedge haccept o x lam hx live
  rw [storage o live]
  have h := value_le_storage C' lam hx (by rwa [hedge, haccept])
  rwa [hedge, haccept] at h

/-- Soundness and completeness: the supply bound on `X₀` for every word accepted from `start`
holds if and only if some certificate on `Option N` accepts from its start node exactly these
words and has every state of `X₀` reachable at its start node. -/
theorem supply_bound_iff (edge : N → L → N → Prop) (start : N) (accept : N → Prop) (X₀ : Set H) :
    (∀ w, Accepts edge accept start w → ∀ x ∈ X₀, ∀ lam,
        -(c * lam ^ 2) ≤ supply g lam (w.map letter) x) ↔
      ∃ C : StorageCertificate (Option N) L letter g c,
        (∀ w, Accepts C.edge C.accept C.start w ↔ Accepts edge accept start w) ∧
          ∀ x ∈ X₀, C.reach C.start x := by
  refine ⟨fun bound => ?_, ?_⟩
  · obtain ⟨C, hacc, hreach, -⟩ := exists_storageCertificate edge start accept X₀ bound
    exact ⟨C, hacc, fun x hx => (hreach x).mpr hx⟩
  · rintro ⟨C, hacc, hreach⟩ w hw x hx lam
    exact supply_lower C (hreach x hx) ((hacc w).mpr hw) lam

/-- For `0 ≤ c`: `⟪g, wordMap (w.map letter) x - x⟫_ℝ ^ 2 ≤ c * (2 * loss (w.map letter) x)` for
every word `w` accepted from `start` and every `x ∈ X₀` if and only if some certificate on
`Option N` accepts from its start node exactly these words and has every state of `X₀` reachable
at its start node. -/
theorem read_bound_iff (hc : 0 ≤ c) (edge : N → L → N → Prop) (start : N) (accept : N → Prop)
    (X₀ : Set H) :
    (∀ w, Accepts edge accept start w → ∀ x ∈ X₀,
        ⟪g, wordMap (w.map letter) x - x⟫_ℝ ^ 2 ≤ c * (2 * loss (w.map letter) x)) ↔
      ∃ C : StorageCertificate (Option N) L letter g c,
        (∀ w, Accepts C.edge C.accept C.start w ↔ Accepts edge accept start w) ∧
          ∀ x ∈ X₀, C.reach C.start x :=
  Iff.trans (forall₂_congr fun _ _ => forall₂_congr fun x _ => (supply_iff g _ x c hc).symm)
    (supply_bound_iff edge start accept X₀)

end Certificate

section State

/-- The orbit of `X₀` under the letters. -/
inductive Orbit (letter : L → Projection H) (X₀ : Set H) : H → Prop
  | base (x : H) : x ∈ X₀ → Orbit letter X₀ x
  | step (l : L) (x : H) : Orbit letter X₀ x → Orbit letter X₀ (letter l x)

/-- A single storage `S` with
`S (letter l x) lam - S x lam ≤ ‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ` for every
letter `l` at every `x` of the orbit of `X₀`, nonnegative on the orbit and at most `c * lam ^ 2`
on `X₀` exists if and only if `-(c * lam ^ 2) ≤ supply g lam (w.map letter) x` for every word `w`,
every `x ∈ X₀` and every `lam`. The upper bound is required on `X₀` only.
`per_letter_storage_impossible` applies only to storages of the shape
`A y + lam * B y + s * lam ^ 2` with a constant `s`, and nothing here asserts that shape. -/
theorem exists_state_storage_iff (X₀ : Set H) :
    (∃ S : H → ℝ → ℝ,
      (∀ l x lam, Orbit letter X₀ x →
        S (letter l x) lam - S x lam ≤ ‖x - letter l x‖ ^ 2 - 2 * lam * ⟪g, x - letter l x⟫_ℝ) ∧
      (∀ x lam, x ∈ X₀ → S x lam ≤ c * lam ^ 2) ∧ ∀ x lam, Orbit letter X₀ x → 0 ≤ S x lam) ↔
    ∀ (w : List L), ∀ x ∈ X₀, ∀ lam, -(c * lam ^ 2) ≤ supply g lam (w.map letter) x := by
  constructor
  · rintro ⟨S, step, upper, nonneg⟩ w x hx lam
    have tail : ∀ (w : List L) (y : H), Orbit letter X₀ y →
        -S y lam ≤ supply g lam (w.map letter) y := by
      intro w
      induction w with
      | nil =>
        intro y hy
        have := nonneg y lam hy
        simp only [List.map_nil, supply]
        linarith
      | cons l w ih =>
        intro y hy
        have h1 := ih _ (Orbit.step l y hy)
        have h2 := step l y lam hy
        simp only [List.map_cons, supply]
        linarith
    have h1 := tail w x (Orbit.base x hx)
    have h2 := upper x lam hx
    linarith
  · intro bound
    have live : Live (fun (_ : Unit) (_ : L) (_ : Unit) => True) (fun _ => True) () :=
      ⟨[], trivial⟩
    have bdd : ∀ x, Orbit letter X₀ x → ∀ lam, ∃ B, ∀ w,
        Accepts (fun (_ : Unit) (_ : L) (_ : Unit) => True) (fun _ => True) () w →
          -supply g lam (w.map letter) x ≤ B := by
      intro x hx lam
      induction hx with
      | base x hx => exact ⟨c * lam ^ 2, fun w _ => by linarith [bound w x hx lam]⟩
      | step l x _ ih => exact bounded_edge trivial ih
    exact ⟨value letter g (fun (_ : Unit) (_ : L) (_ : Unit) => True) (fun _ => True) (),
      fun l x lam hx => value_step trivial live (bdd x hx lam),
      fun x lam hx => value_le live fun w _ => by linarith [bound w x hx lam],
      fun x lam hx => value_nonneg trivial (bdd x hx lam)⟩

end State

end Max.RemeshingProjectionStorageComplete

/-- info: 'Max.RemeshingProjectionStorageComplete.exists_storageCertificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.exists_storageCertificate

/-- info: 'Max.RemeshingProjectionStorageComplete.supply_bound_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.supply_bound_iff

/-- info: 'Max.RemeshingProjectionStorageComplete.read_bound_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.read_bound_iff

/-- info: 'Max.RemeshingProjectionStorageComplete.value_le_storage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.value_le_storage

/-- info: 'Max.RemeshingProjectionStorageComplete.value_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.value_isLUB

/-- info: 'Max.RemeshingProjectionStorageComplete.exists_state_storage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageComplete.exists_state_storage_iff
