import Max.Generated.WhitneyGraphSource
import Max.Whitney.WhitneyChainKernelSoundness
import Max.Whitney.WhitneyPatchGraphTopology

/-! Correctness of the captured seam-graph admission scans. `first_bad_seam` returns `none` if
and only if every declared pair is ordered, below the patch count and strictly after its
predecessor in lexicographic order, and otherwise `some k` for the least failing seam `k`.
`earlier_neighbors` returns `true` if and only if every marked patch after the least marked one
has a declared seam into it from a marked patch. Neither capture fails under its preconditions:
`lefts` no longer than `rights` for the first; `rights` no longer than `lefts`, and every seam
that ends inside the occurrence word starting inside it, for the second, which equal lengths
and a `none` from the first imply. Every read is in bounds, `seam - 1` runs only for positive
`seam`, and each index increment is at most a slice length, which `Slice` bounds by
`Usize.max`. On words recording a Lean seam list, passing scans give the topology's `Ordered`
and `Glued`. -/

namespace Max.WhitneyGraphKernelSoundness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxWhitneyGraphSource.patch_curl.graph.kernel
open WhitneyChainKernelSoundness (bitAt)
open WhitneyPatchGraphTopology (Ordered Glued EarlierNeighbors scan scan_iff
  glued_of_earlierNeighbors)

set_option autoImplicit false

/-- Entry `j` of a `usize` word, or zero past its end. -/
def wordAt (word : Slice Usize) (j : Nat) : Nat := (word.val[j]?.getD 0#usize).val

/-- Seam `j` runs from a lower to a higher patch below `patches` and, after the first seam,
strictly follows seam `j - 1` in lexicographic order. -/
def GoodSeam (lefts rights : Slice Usize) (patches j : Nat) : Prop :=
  wordAt lefts j < wordAt rights j ∧ wordAt rights j < patches ∧
    (0 < j → wordAt lefts (j - 1) < wordAt lefts j ∨
      wordAt lefts (j - 1) = wordAt lefts j ∧ wordAt rights (j - 1) < wordAt rights j)

/-- Every seam of the `lefts` word passes the declaration test. -/
def DeclaredWords (lefts rights : Slice Usize) (patches : Nat) : Prop :=
  ∀ j < lefts.length, GoodSeam lefts rights patches j

/-- `k` is the least seam of the `lefts` word that fails the declaration test. -/
def FirstBadSeam (lefts rights : Slice Usize) (patches k : Nat) : Prop :=
  k < lefts.length ∧ ¬ GoodSeam lefts rights patches k ∧ ∀ j < k, GoodSeam lefts rights patches j

private theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (h : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem read_usize (xs : Slice Usize) (i : Usize) (h : i.val < xs.length) :
    ∃ x : Usize, x.val = wordAt xs i.val ∧ xs.index_usize i = ok x :=
  ⟨_, rfl, read_word xs i 0#usize h⟩

private theorem advance_index (i : Usize) {limit : Nat} (within : i.val < limit)
    (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem bad_run (lefts rights : Slice Usize) (patches : Nat)
    (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (stop : ∀ i : Usize, i.val = lefts.length → body i = ok (done none))
    (step : ∀ i : Usize, i.val < lefts.length →
      (¬ GoodSeam lefts rights patches i.val → body i = ok (done (some i))) ∧
      (GoodSeam lefts rights patches i.val →
        ∃ next : Usize, next.val = i.val + 1 ∧ body i = ok (cont next)))
    (i : Usize) (bounded : i.val ≤ lefts.length)
    (before : ∀ j < i.val, GoodSeam lefts rights patches j) :
    ∃ r, loop body i = ok r ∧ (r = none → DeclaredWords lefts rights patches) ∧
      ∀ k : Usize, r = some k → FirstBadSeam lefts rights patches k.val := by
  rw [loop.eq_1]
  by_cases inside : i.val < lefts.length
  · by_cases good : GoodSeam lefts rights patches i.val
    · obtain ⟨next, nextVal, ran⟩ := (step i inside).2 good
      obtain ⟨r, rest, declared, first⟩ := bad_run lefts rights patches body stop step next
        (by omega) (fun j hj => by
          by_cases here : j = i.val
          · exact here ▸ good
          · exact before j (by omega))
      exact ⟨r, by simpa [ran] using rest, declared, first⟩
    · refine ⟨some i, by simp [(step i inside).1 good], by simp, ?_⟩
      intro k same
      obtain rfl := Option.some.inj same.symm
      exact ⟨inside, good, before⟩
  · have endAt : i.val = lefts.length := by omega
    exact ⟨none, by simp [stop i endAt], fun _ j hj => before j (endAt ▸ hj), by simp⟩
termination_by lefts.length - i.val
decreasing_by omega

private theorem bad_step (lefts rights : Slice Usize) (patches : Usize)
    (shape : lefts.length ≤ rights.length) (i : Usize) (inside : i.val < lefts.length) :
    (¬ GoodSeam lefts rights patches.val i.val →
      first_bad_seam_loop.body lefts rights patches i = ok (done (some i))) ∧
    (GoodSeam lefts rights patches.val i.val → ∃ next : Usize, next.val = i.val + 1 ∧
      first_bad_seam_loop.body lefts rights patches i = ok (cont next)) := by
  obtain ⟨next, inc, nextVal⟩ := advance_index i inside lefts.length_ineq
  obtain ⟨l, hl, readL⟩ := read_usize lefts i inside
  obtain ⟨r, hr, readR⟩ := read_usize rights i (by omega)
  have body : first_bad_seam_loop.body lefts rights patches i =
      if r.val ≤ l.val ∨ patches.val ≤ r.val then ok (done (some i))
      else if 0 < i.val ∧ (wordAt lefts (i.val - 1) > l.val ∨
          (wordAt lefts (i.val - 1) = l.val ∧ wordAt rights (i.val - 1) ≥ r.val))
        then ok (done (some i)) else ok (cont next) := by
    have zero : (0#usize).val = 0 := rfl
    by_cases root : i.val = 0
    · have root' : ¬ 0 < i.val := by omega
      simp only [first_bad_seam_loop.body, Slice.len_val, UScalar.lt_equiv, inside, if_true,
        readL, readR, bind_tc_ok, GE.ge, UScalar.le_equiv, GT.gt, zero, root', false_and, inc]
      split_ifs <;> first | rfl | (exfalso; omega)
    · obtain ⟨p, sub, pVal⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize)
        (by simp; omega))
      have pEq : p.val = i.val - 1 := by simp at pVal; omega
      obtain ⟨b, hb, readB⟩ := read_usize lefts p (by omega)
      obtain ⟨c, hc, readC⟩ := read_usize rights p (by omega)
      have pos : 0 < i.val := by omega
      rw [pEq] at hb hc
      simp only [first_bad_seam_loop.body, Slice.len_val, UScalar.lt_equiv, inside, if_true,
        readL, readR, bind_tc_ok, GE.ge, UScalar.le_equiv, GT.gt, zero, pos, true_and, sub,
        readB, readC, UScalar.eq_equiv, inc, ← hb, ← hc]
      split_ifs <;> first | rfl | (exfalso; omega)
  rw [body]
  unfold GoodSeam
  rw [← hl, ← hr]
  constructor
  · intro bad
    split
    · rfl
    · split
      · rfl
      · exact absurd ⟨by omega, by omega, fun pos => by omega⟩ bad
  · rintro ⟨lr, rp, lex⟩
    refine ⟨next, nextVal, ?_⟩
    rw [if_neg (by omega), if_neg ?_]
    rintro ⟨pos, late⟩
    have := lex pos
    omega

/-- For any patch count and words with `lefts.length ≤ rights.length`, the captured declaration
scan returns with no index or arithmetic failure. It returns `none` if and only if every seam
passes the order, range and strict-increase test, and otherwise `some k` for the least seam `k`
that fails it. `WhitneyPatchGraphCurlSystem::new` in `src/patch_curl/graph.rs` builds both words
from one seam slice, so their lengths agree; that is checked by inspection. -/
theorem first_bad_seam_spec (lefts rights : Slice Usize) (patches : Usize)
    (shape : lefts.length ≤ rights.length) :
    ∃ r, first_bad_seam lefts rights patches = ok r ∧
      (r = none ↔ DeclaredWords lefts rights patches.val) ∧
      ∀ k : Usize, r = some k → FirstBadSeam lefts rights patches.val k.val := by
  obtain ⟨r, ran, declared, first⟩ := bad_run lefts rights patches.val
    (first_bad_seam_loop.body lefts rights patches)
    (fun i endAt => by simp [first_bad_seam_loop.body, endAt])
    (bad_step lefts rights patches shape) 0#usize (by simp) (by simp)
  refine ⟨r, ran, ⟨declared, fun words => ?_⟩, first⟩
  cases r with
  | none => rfl
  | some k =>
    obtain ⟨inside, bad, -⟩ := first k rfl
    exact absurd (words k.val inside) bad

theorem first_bad_seam_eq_none_iff (lefts rights : Slice Usize) (patches : Usize)
    (shape : lefts.length ≤ rights.length) :
    first_bad_seam lefts rights patches = ok none ↔ DeclaredWords lefts rights patches.val := by
  obtain ⟨r, ran, declared, -⟩ := first_bad_seam_spec lefts rights patches shape
  rw [ran, ← declared, Result.ok.injEq]

/-- Some seam of the `rights` word ends at patch `p`, and the word marks its `lefts` entry. -/
def Fed (occurs : Slice Bool) (lefts rights : Slice Usize) (p : Nat) : Prop :=
  ∃ s < rights.length, wordAt rights s = p ∧ bitAt occurs (wordAt lefts s) = true

/-- Every marked patch after the least marked one is fed. -/
def EarlierWord (occurs : Slice Bool) (lefts rights : Slice Usize) : Prop :=
  ∀ p < occurs.length, bitAt occurs p = true → (∃ k < p, bitAt occurs k = true) →
    Fed occurs lefts rights p

/-- Every seam of the `rights` word that ends inside the occurrence word starts inside it. -/
def InWord (occurs : Slice Bool) (lefts rights : Slice Usize) : Prop :=
  ∀ s < rights.length, wordAt rights s < occurs.length → wordAt lefts s < occurs.length

private theorem neighbor_run (occurs : Slice Bool) (lefts rights : Slice Usize) (p : Nat)
    (body : Usize → Result (ControlFlow Usize Bool))
    (stop : ∀ i : Usize, i.val = rights.length → body i = ok (done false))
    (step : ∀ i : Usize, i.val < rights.length →
      ((wordAt rights i.val = p ∧ bitAt occurs (wordAt lefts i.val) = true) →
        body i = ok (done true)) ∧
      (¬ (wordAt rights i.val = p ∧ bitAt occurs (wordAt lefts i.val) = true) →
        ∃ next : Usize, next.val = i.val + 1 ∧ body i = ok (cont next)))
    (i : Usize) (bounded : i.val ≤ rights.length) :
    ∃ b, loop body i = ok b ∧ (b = true ↔ ∃ s, i.val ≤ s ∧ s < rights.length ∧
      wordAt rights s = p ∧ bitAt occurs (wordAt lefts s) = true) := by
  rw [loop.eq_1]
  by_cases inside : i.val < rights.length
  · by_cases hit : wordAt rights i.val = p ∧ bitAt occurs (wordAt lefts i.val) = true
    · exact ⟨true, by simp [(step i inside).1 hit],
        ⟨fun _ => ⟨i.val, le_rfl, inside, hit⟩, fun _ => rfl⟩⟩
    · obtain ⟨next, nextVal, ran⟩ := (step i inside).2 hit
      obtain ⟨b, rest, iff⟩ := neighbor_run occurs lefts rights p body stop step next (by omega)
      refine ⟨b, by simpa [ran] using rest, iff.trans ⟨?_, ?_⟩⟩
      · rintro ⟨s, lo, hi, h⟩
        exact ⟨s, by omega, hi, h⟩
      · rintro ⟨s, lo, hi, h⟩
        rcases Nat.eq_or_lt_of_le lo with same | lt
        · subst same
          exact absurd h hit
        · exact ⟨s, by omega, hi, h⟩
  · have endAt : i.val = rights.length := by omega
    refine ⟨false, by simp [stop i endAt], ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s lo hi
    omega
termination_by rights.length - i.val
decreasing_by omega

private theorem neighbor_step (occurs : Slice Bool) (lefts rights : Slice Usize) (patch : Usize)
    (shape : rights.length ≤ lefts.length)
    (reach : ∀ s < rights.length, wordAt rights s = patch.val → wordAt lefts s < occurs.length)
    (i : Usize) (inside : i.val < rights.length) :
    ((wordAt rights i.val = patch.val ∧ bitAt occurs (wordAt lefts i.val) = true) →
      has_earlier_neighbor_loop.body occurs lefts rights patch i = ok (done true)) ∧
    (¬ (wordAt rights i.val = patch.val ∧ bitAt occurs (wordAt lefts i.val) = true) →
      ∃ next : Usize, next.val = i.val + 1 ∧
        has_earlier_neighbor_loop.body occurs lefts rights patch i = ok (cont next)) := by
  obtain ⟨next, inc, nextVal⟩ := advance_index i inside rights.length_ineq
  obtain ⟨r, hr, readR⟩ := read_usize rights i inside
  by_cases ends : r.val = patch.val
  · have same : r = patch := UScalar.eq_imp r patch ends
    obtain ⟨l, hl, readL⟩ := read_usize lefts i (by omega)
    have within : l.val < occurs.length := hl ▸ reach i.val inside (hr ▸ ends)
    have readB : occurs.index_usize l = ok (bitAt occurs l.val) := read_word occurs l false within
    have body : has_earlier_neighbor_loop.body occurs lefts rights patch i =
        if bitAt occurs l.val then ok (done true) else ok (cont next) := by
      simp only [has_earlier_neighbor_loop.body, Slice.len_val, UScalar.lt_equiv, inside, if_true,
        readR, bind_tc_ok, same, readL, readB, inc]
    rw [body, ← hl, ← hr]
    refine ⟨fun hit => by rw [if_pos hit.2], fun miss => ⟨next, nextVal, ?_⟩⟩
    rw [if_neg fun bit => miss ⟨ends, bit⟩]
  · have differ : r ≠ patch := fun same => ends (congrArg UScalar.val same)
    have body : has_earlier_neighbor_loop.body occurs lefts rights patch i = ok (cont next) := by
      simp only [has_earlier_neighbor_loop.body, Slice.len_val, UScalar.lt_equiv, inside, if_true,
        readR, bind_tc_ok, differ, if_false, inc]
    rw [← hr]
    exact ⟨fun hit => absurd hit.1 ends, fun _ => ⟨next, nextVal, body⟩⟩

/-- When `rights` is no longer than `lefts` and every seam ending at `patch` starts inside the
occurrence word, the captured seam search returns without failure. It returns `true` if and
only if some declared seam ends at `patch` and starts at a marked patch. It does not compare
the two ends; the declaration scan does. -/
theorem has_earlier_neighbor_spec (occurs : Slice Bool) (lefts rights : Slice Usize)
    (patch : Usize) (shape : rights.length ≤ lefts.length)
    (reach : ∀ s < rights.length, wordAt rights s = patch.val → wordAt lefts s < occurs.length) :
    ∃ b, has_earlier_neighbor occurs lefts rights patch = ok b ∧
      (b = true ↔ Fed occurs lefts rights patch.val) := by
  obtain ⟨b, ran, iff⟩ := neighbor_run occurs lefts rights patch.val
    (has_earlier_neighbor_loop.body occurs lefts rights patch)
    (fun i endAt => by simp [has_earlier_neighbor_loop.body, endAt])
    (neighbor_step occurs lefts rights patch shape reach) 0#usize (by simp)
  refine ⟨b, ran, iff.trans ⟨fun ⟨s, _, hi, h⟩ => ⟨s, hi, h⟩, fun ⟨s, hi, h⟩ => ⟨s, ?_, hi, h⟩⟩⟩
  simp

private abbrev ScanState := Bool × Usize

private theorem earlier_run (occurs : Slice Bool) (Good : Nat → Prop)
    (body : ScanState → Result (ControlFlow ScanState Bool))
    (stop : ∀ (seen : Bool) (i : Usize), i.val = occurs.length → body (seen, i) = ok (done true))
    (absent : ∀ (seen : Bool) (i : Usize), i.val < occurs.length → bitAt occurs i.val = false →
      ∃ next : Usize, next.val = i.val + 1 ∧ body (seen, i) = ok (cont (seen, next)))
    (first : ∀ i : Usize, i.val < occurs.length → bitAt occurs i.val = true →
      ∃ next : Usize, next.val = i.val + 1 ∧ body (false, i) = ok (cont (true, next)))
    (pass : ∀ i : Usize, i.val < occurs.length → bitAt occurs i.val = true → Good i.val →
      ∃ next : Usize, next.val = i.val + 1 ∧ body (true, i) = ok (cont (true, next)))
    (refuse : ∀ i : Usize, i.val < occurs.length → bitAt occurs i.val = true → ¬ Good i.val →
      body (true, i) = ok (done false))
    (seen : Bool) (i : Usize) (bounded : i.val ≤ occurs.length)
    (flag : seen = true ↔ ∃ k < i.val, bitAt occurs k = true) :
    ∃ b, loop body (seen, i) = ok b ∧ (b = true ↔ ∀ p, i.val ≤ p → p < occurs.length →
      bitAt occurs p = true → (∃ k < p, bitAt occurs k = true) → Good p) := by
  by_cases inside : i.val < occurs.length
  · have rest (seen' : Bool) (next : Usize) (nextVal : next.val = i.val + 1)
        (ran : body (seen, i) = ok (cont (seen', next)))
        (flag' : seen' = true ↔ ∃ k < next.val, bitAt occurs k = true)
        (here : bitAt occurs i.val = true → (∃ k < i.val, bitAt occurs k = true) → Good i.val) :
        ∃ b, loop body (seen, i) = ok b ∧ (b = true ↔ ∀ p, i.val ≤ p → p < occurs.length →
          bitAt occurs p = true → (∃ k < p, bitAt occurs k = true) → Good p) := by
      obtain ⟨b, tail, iff⟩ := earlier_run occurs Good body stop absent first pass refuse seen'
        next (by omega) flag'
      refine ⟨b, by rw [loop.eq_1]; simpa [ran] using tail,
        iff.trans ⟨fun later p lo => ?_, fun all p lo => ?_⟩⟩
      · rcases Nat.eq_or_lt_of_le lo with same | lt
        · subst same
          exact fun _ => here
        · exact later p (by omega)
      · exact all p (by omega)
    cases hp : bitAt occurs i.val with
    | false =>
      obtain ⟨next, nextVal, ran⟩ := absent seen i inside hp
      refine rest seen next nextVal ran (flag.trans ⟨fun ⟨k, lt, hk⟩ => ⟨k, by omega, hk⟩,
        fun ⟨k, lt, hk⟩ => ⟨k, ?_, hk⟩⟩) (by simp [hp])
      rcases Nat.lt_succ_iff_lt_or_eq.mp (nextVal ▸ lt) with lt | same
      · exact lt
      · exact absurd (same ▸ hk) (by simp [hp])
    | true =>
      cases seen with
      | false =>
        obtain ⟨next, nextVal, ran⟩ := first i inside hp
        exact rest true next nextVal ran
          ⟨fun _ => ⟨i.val, by omega, hp⟩, fun _ => rfl⟩
          (fun _ earlier => absurd (flag.mpr earlier) (by simp))
      | true =>
        by_cases good : Good i.val
        · obtain ⟨next, nextVal, ran⟩ := pass i inside hp good
          exact rest true next nextVal ran
            ⟨fun _ => ⟨i.val, by omega, hp⟩, fun _ => rfl⟩ (fun _ _ => good)
        · refine ⟨false, by rw [loop.eq_1]; simp [refuse i inside hp good], ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          exact fun all => good (all i.val le_rfl inside hp (flag.mp rfl))
  · have endAt : i.val = occurs.length := by omega
    exact ⟨true, by rw [loop.eq_1]; simp [stop seen i endAt],
      ⟨fun _ p lo hi => absurd hi (by omega), fun _ => rfl⟩⟩
termination_by occurs.length - i.val
decreasing_by omega

/-- When `rights` is no longer than `lefts` and every seam ending inside the occurrence word
starts inside it, the captured scan returns with no index or arithmetic failure. It returns
`true` if and only if every marked patch after the least marked one is fed by a declared seam
from a marked patch. -/
theorem earlier_neighbors_spec (occurs : Slice Bool) (lefts rights : Slice Usize)
    (shape : rights.length ≤ lefts.length) (inWord : InWord occurs lefts rights) :
    ∃ b, earlier_neighbors occurs lefts rights = ok b ∧
      (b = true ↔ EarlierWord occurs lefts rights) := by
  let body := fun (s : ScanState) => earlier_neighbors_loop.body occurs lefts rights s.1 s.2
  have search (i : Usize) (inside : i.val < occurs.length) :=
    has_earlier_neighbor_spec occurs lefts rights i shape
      (fun s hs ends => inWord s hs (ends ▸ inside))
  have step (seen : Bool) (i : Usize) (inside : i.val < occurs.length) :
      ∃ next : Usize, next.val = i.val + 1 ∧ i + 1#usize = ok next ∧
        occurs.index_usize i = ok (bitAt occurs i.val) :=
    have ⟨next, inc, nextVal⟩ := advance_index i inside occurs.length_ineq
    ⟨next, nextVal, inc, read_word occurs i false inside⟩
  obtain ⟨b, ran, iff⟩ := earlier_run occurs (Fed occurs lefts rights) body
    (fun seen i endAt => by simp [body, earlier_neighbors_loop.body, endAt])
    (fun seen i inside hp => by
      obtain ⟨next, nextVal, inc, read⟩ := step seen i inside
      exact ⟨next, nextVal, by
        simp [body, earlier_neighbors_loop.body, inside, read, hp, inc]⟩)
    (fun i inside hp => by
      obtain ⟨next, nextVal, inc, read⟩ := step false i inside
      exact ⟨next, nextVal, by
        simp [body, earlier_neighbors_loop.body, inside, read, hp, inc]⟩)
    (fun i inside hp fed => by
      obtain ⟨next, nextVal, inc, read⟩ := step true i inside
      obtain ⟨c, found, hc⟩ := search i inside
      have : c = true := hc.mpr fed
      subst this
      exact ⟨next, nextVal, by
        simp [body, earlier_neighbors_loop.body, inside, read, hp, found, inc]⟩)
    (fun i inside hp starved => by
      obtain ⟨next, nextVal, inc, read⟩ := step true i inside
      obtain ⟨c, found, hc⟩ := search i inside
      have : c = false := by
        cases c with
        | false => rfl
        | true => exact absurd (hc.mp rfl) starved
      subst this
      simp [body, earlier_neighbors_loop.body, inside, read, hp, found])
    false 0#usize (by simp) (by simp)
  refine ⟨b, ran, iff.trans ⟨fun all p hi => all p (by simp) hi,
    fun word p _ hi => word p hi⟩⟩

/-- If the seam words have equal length and the declaration scan returned `none` for some patch
count, the earlier-neighbor scan returns on every occurrence word with the verdict of
`earlier_neighbors_spec`. `graph.rs` builds both words from one seam slice and calls this scan
only after the declaration scan returned `None`; both facts are checked by inspection. -/
theorem earlier_neighbors_spec_of_declared (occurs : Slice Bool) (lefts rights : Slice Usize)
    (patches : Usize) (shape : lefts.length = rights.length)
    (declared : first_bad_seam lefts rights patches = ok none) :
    ∃ b, earlier_neighbors occurs lefts rights = ok b ∧
      (b = true ↔ EarlierWord occurs lefts rights) := by
  have words := (first_bad_seam_eq_none_iff lefts rights patches shape.le).mp declared
  exact earlier_neighbors_spec occurs lefts rights shape.ge
    fun s hs ends => lt_trans (words s (shape ▸ hs)).1 ends

/-! Words recording a Lean seam list `left`, `right` on `n + 1` patches. -/

section Recorded

variable {n m : ℕ} (left right : Fin m → Fin (n + 1)) (lefts rights : Slice Usize)

/-- With `lefts` of length `m` and both words recording `left` and `right`, the words pass the
declaration test on `n + 1` patches if and only if the seams satisfy the topology's `Ordered`
and strictly increase lexicographically. The range test always holds for ends in `Fin (n + 1)`. -/
theorem declaredWords_iff (shape : lefts.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s) :
    DeclaredWords lefts rights (n + 1) ↔
      Ordered left right ∧ StrictMono fun s => toLex (left s, right s) := by
  have lex (s t : Fin m) : toLex (left s, right s) < toLex (left t, right t) ↔
      wordAt lefts s < wordAt lefts t ∨
        wordAt lefts s = wordAt lefts t ∧ wordAt rights s < wordAt rights t := by
    rw [Prod.Lex.toLex_lt_toLex, (record s).1, (record s).2, (record t).1, (record t).2]
    simp only [Fin.lt_def, Fin.val_inj]
  constructor
  · intro declared
    refine ⟨fun s => ?_, ?_⟩
    · have good := (declared s (shape ▸ s.isLt)).1
      rwa [(record s).1, (record s).2, ← Fin.lt_def] at good
    · cases m with
      | zero => exact fun a => a.elim0
      | succ k =>
        refine Fin.strictMono_iff_lt_succ.mpr fun j => (lex _ _).mpr ?_
        have good := (declared (j.val + 1) (by omega)).2.2 (by omega)
        simpa using good
  · rintro ⟨ordered, mono⟩ j hj
    let s : Fin m := ⟨j, shape ▸ hj⟩
    have hs := record s
    refine ⟨?_, ?_, fun pos => ?_⟩
    · have := ordered s
      rw [Fin.lt_def, ← hs.1, ← hs.2] at this
      exact this
    · have := (right s).isLt
      rw [← hs.2] at this
      exact this
    · let t : Fin m := ⟨j - 1, by omega⟩
      have := (lex t s).mp (mono (show t < s from Fin.lt_def.mpr (by simp [t, s]; omega)))
      simpa [t, s] using this

/-- With patch count `n + 1` and seam words of length `m` recording `left` and `right`, the
captured declaration scan returns `none` if and only if the seams satisfy `Ordered` and strictly
increase lexicographically. -/
theorem first_bad_seam_iff (patches : Usize) (count : patches.val = n + 1)
    (shapeL : lefts.length = m) (shapeR : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s) :
    first_bad_seam lefts rights patches = ok none ↔
      Ordered left right ∧ StrictMono fun s => toLex (left s, right s) := by
  rw [first_bad_seam_eq_none_iff lefts rights patches (by omega), count]
  exact declaredWords_iff left right lefts rights shapeL record

/-- With `rights` of length `m`, both words recording seams `left` and `right` that satisfy
`Ordered`, and one word entry per patch, `EarlierWord` holds if and only if the marked patches
satisfy the topology's `EarlierNeighbors`. -/
theorem earlierWord_iff (shape : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s)
    (ordered : Ordered left right) (occurs : Slice Bool) (width : occurs.length = n + 1) :
    EarlierWord occurs lefts rights ↔
      EarlierNeighbors left right {i | bitAt occurs i.val = true} := by
  constructor
  · intro word i hi ⟨k, hk, lt⟩
    obtain ⟨s, hs, ends, starts⟩ := word i.val (by omega) hi ⟨k.val, Fin.lt_def.mp lt, hk⟩
    let t : Fin m := ⟨s, by omega⟩
    have ht := record t
    have rightEq : right t = i := Fin.ext (ht.2.symm.trans ends)
    refine ⟨t, rightEq, ?_, rightEq ▸ ordered t⟩
    change bitAt occurs (left t).val = true
    rw [← ht.1]
    exact starts
  · intro scan p hp hi ⟨k, lt, hk⟩
    let i : Fin (n + 1) := ⟨p, by omega⟩
    obtain ⟨t, ends, starts, -⟩ := scan i hi ⟨⟨k, by omega⟩, hk, Fin.lt_def.mpr lt⟩
    have ht := record t
    refine ⟨t.val, shape ▸ t.isLt, ?_, ?_⟩
    · rw [ht.2, ends]
    · rw [ht.1]
      exact starts

/-- With `rights` of length `m` and both words recording the seams, every seam of the words
starts below its end if and only if the seams satisfy `Ordered`. -/
theorem ordered_iff (shape : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s) :
    (∀ s < rights.length, wordAt lefts s < wordAt rights s) ↔ Ordered left right := by
  constructor
  · intro words s
    have := words s (shape ▸ s.isLt)
    rwa [(record s).1, (record s).2, ← Fin.lt_def] at this
  · intro ordered s hs
    have := ordered ⟨s, shape ▸ hs⟩
    rwa [Fin.lt_def, ← (record _).1, ← (record _).2] at this

/-- With seam words of length `m` recording seams that satisfy `Ordered`, and one word entry per
patch, the captured scan returns `true` if and only if the marked patches satisfy
`EarlierNeighbors`. -/
theorem earlier_neighbors_iff (shapeL : lefts.length = m) (shapeR : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s)
    (ordered : Ordered left right) (occurs : Slice Bool) (width : occurs.length = n + 1) :
    earlier_neighbors occurs lefts rights = ok true ↔
      EarlierNeighbors left right {i | bitAt occurs i.val = true} := by
  have words := (ordered_iff left right lefts rights shapeR record).mpr ordered
  obtain ⟨b, ran, iff⟩ := earlier_neighbors_spec occurs lefts rights (by omega)
    fun s hs ends => lt_trans (words s hs) ends
  rw [ran, Result.ok.injEq, iff]
  exact earlierWord_iff left right lefts rights shapeR record ordered occurs width

/-- Under the same hypotheses, the captured scan returns `true` if and only if the topology's
`scan` accepts the word. -/
theorem earlier_neighbors_iff_scan (shapeL : lefts.length = m) (shapeR : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s)
    (ordered : Ordered left right) (occurs : Slice Bool) (width : occurs.length = n + 1) :
    earlier_neighbors occurs lefts rights = ok true ↔
      scan left right (fun i => bitAt occurs i.val) = true := by
  rw [scan_iff]
  exact earlier_neighbors_iff left right lefts rights shapeL shapeR record ordered occurs width

/-- Passing captured scans glue the recorded seam graph. Let the seam words have length `m` and
record `left` and `right`, and let each edge's word have one entry per patch and record its
membership. If the declaration scan returns `none`, for any patch count, and the
earlier-neighbor scan accepts every edge's word, then the seams satisfy `Ordered` and every
occurrence graph is preconnected. -/
theorem admission_glued {E : Type*} (active : Fin (n + 1) → Set E) (patches : Usize)
    (shapeL : lefts.length = m) (shapeR : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s)
    (words : E → Slice Bool) (width : ∀ e, (words e).length = n + 1)
    (membership : ∀ e (i : Fin (n + 1)), bitAt (words e) i.val = true ↔ e ∈ active i)
    (declared : first_bad_seam lefts rights patches = ok none)
    (accepted : ∀ e, earlier_neighbors (words e) lefts rights = ok true) :
    Ordered left right ∧ Glued left right active := by
  have good := (first_bad_seam_eq_none_iff lefts rights patches (by omega)).mp declared
  have ordered : Ordered left right :=
    (ordered_iff left right lefts rights shapeR record).mp fun s hs => (good s (by omega)).1
  refine ⟨ordered, glued_of_earlierNeighbors left right fun e => ?_⟩
  have scan := (earlier_neighbors_iff left right lefts rights shapeL shapeR record ordered
    (words e) (width e)).mp (accepted e)
  rwa [show {i | bitAt (words e) i.val = true} = {i | e ∈ active i} from
    Set.ext fun i => membership e i] at scan

/-- With patch count `n + 1`, seam words of length `m` recording `left` and `right`, and one
membership word per edge, both captured scans accept if and only if the seams satisfy `Ordered`,
strictly increase lexicographically, and pass `EarlierNeighbors` on every edge. -/
theorem scans_iff {E : Type*} (active : Fin (n + 1) → Set E) (patches : Usize)
    (count : patches.val = n + 1) (shapeL : lefts.length = m) (shapeR : rights.length = m)
    (record : ∀ s : Fin m, wordAt lefts s = left s ∧ wordAt rights s = right s)
    (words : E → Slice Bool) (width : ∀ e, (words e).length = n + 1)
    (membership : ∀ e (i : Fin (n + 1)), bitAt (words e) i.val = true ↔ e ∈ active i) :
    (first_bad_seam lefts rights patches = ok none ∧
        ∀ e, earlier_neighbors (words e) lefts rights = ok true) ↔
      (Ordered left right ∧ StrictMono fun s => toLex (left s, right s)) ∧
        ∀ e, EarlierNeighbors left right {i | e ∈ active i} := by
  rw [first_bad_seam_iff left right lefts rights patches count shapeL shapeR record]
  refine and_congr_right fun declared => forall_congr' fun e => ?_
  rw [earlier_neighbors_iff left right lefts rights shapeL shapeR record declared.1 (words e)
    (width e)]
  exact iff_of_eq (congrArg _ (Set.ext fun i => membership e i))

end Recorded

end Max.WhitneyGraphKernelSoundness

/-- info: 'Max.WhitneyGraphKernelSoundness.first_bad_seam_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.first_bad_seam_spec

/-- info: 'Max.WhitneyGraphKernelSoundness.has_earlier_neighbor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.has_earlier_neighbor_spec

/-- info: 'Max.WhitneyGraphKernelSoundness.earlier_neighbors_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.earlier_neighbors_spec

/-- info: 'Max.WhitneyGraphKernelSoundness.earlier_neighbors_spec_of_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.earlier_neighbors_spec_of_declared

/-- info: 'Max.WhitneyGraphKernelSoundness.first_bad_seam_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.first_bad_seam_iff

/-- info: 'Max.WhitneyGraphKernelSoundness.earlier_neighbors_iff_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.earlier_neighbors_iff_scan

/-- info: 'Max.WhitneyGraphKernelSoundness.admission_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.admission_glued

/-- info: 'Max.WhitneyGraphKernelSoundness.scans_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelSoundness.scans_iff
