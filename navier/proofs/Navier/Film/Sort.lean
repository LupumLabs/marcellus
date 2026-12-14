import Navier.FilmSource.Funs
import Mathlib.Data.List.Sort

/-! Canonical insertion sorting of arbitrary slots, including holes and duplicates. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Sort

abbrev Drops (N : Usize) := Array (Option film.Drop) N

def slot {N : Usize} (drops : Drops N) (index : Nat) : Option film.Drop := drops.val[index]!

/-- A specification-only complete key; the native code never packs it into a word. -/
def dropKey (drop : film.Drop) : Nat :=
  drop.y.val * 2 ^ 112 + drop.x.val * 2 ^ 96 + drop.volume_nl.val * 2 ^ 64 + drop.born.val

/-- `none` is strictly above even a drop with every field at its maximum. -/
def key : Option film.Drop → Nat
  | none => 2 ^ 128
  | some drop => dropKey drop

def SlotLE (left right : Option film.Drop) : Prop := key left ≤ key right

instance : DecidableRel SlotLE := fun left right => Nat.decLe (key left) (key right)

theorem dropKey_bound (drop : film.Drop) : dropKey drop < 2 ^ 128 := by
  have y := drop.y.hmax
  have x := drop.x.hmax
  have volume := drop.volume_nl.hmax
  have birth := drop.born.hmax
  unfold dropKey
  scalar_tac

theorem dropKey_injective : Function.Injective dropKey := by
  intro first second equal
  have fy := first.y.hmax
  have fx := first.x.hmax
  have fv := first.volume_nl.hmax
  have fb := first.born.hmax
  have sy := second.y.hmax
  have sx := second.x.hmax
  have sv := second.volume_nl.hmax
  have sb := second.born.hmax
  simp only [UScalarTy.U16_numBits_eq, UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq] at *
  unfold dropKey at equal
  have same_y : first.y.val = second.y.val := by omega
  have same_x : first.x.val = second.x.val := by omega
  have same_volume : first.volume_nl.val = second.volume_nl.val := by omega
  have same_birth : first.born.val = second.born.val := by omega
  have yEq := UScalar.eq_of_val_eq same_y
  have xEq := UScalar.eq_of_val_eq same_x
  have vEq := UScalar.eq_of_val_eq same_volume
  have bEq := UScalar.eq_of_val_eq same_birth
  cases first
  cases second
  simp_all

theorem key_injective : Function.Injective key := by
  intro first second equal
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some drop => have bound := dropKey_bound drop; simp only [key] at equal; omega
  | some first =>
    cases second with
    | none => have bound := dropKey_bound first; simp only [key] at equal; omega
    | some second => exact congrArg some (dropKey_injective equal)

instance : Std.Total SlotLE where
  total left right := Nat.le_total (key left) (key right)

instance : IsTrans (Option film.Drop) SlotLE where
  trans _ _ _ first second := Nat.le_trans first second

instance : Std.Antisymm SlotLE where
  antisymm _ _ first second := key_injective (Nat.le_antisymm first second)

def Canonical {N : Usize} (input output : Drops N) : Prop :=
  output.val.Pairwise SlotLE ∧ output.val.Perm input.val

def model {N : Usize} (input : Drops N) : Drops N :=
  ⟨input.val.insertionSort SlotLE, (List.perm_insertionSort SlotLE input.val).length_eq.trans input.property⟩

theorem model_canonical {N : Usize} (input : Drops N) : Canonical input (model input) :=
  ⟨List.pairwise_insertionSort SlotLE input.val, List.perm_insertionSort SlotLE input.val⟩

theorem canonical_unique {N : Usize} {input first second : Drops N}
    (a : Canonical input first) (b : Canonical input second) : first = second := by
  apply Subtype.ext
  exact List.Perm.eq_of_pairwise' a.1 b.1 (a.2.trans b.2.symm)

theorem before_eq (left right : Option film.Drop) :
    film.before left right = ok (decide (key left < key right)) := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some drop =>
      have bound := dropKey_bound drop
      simp [film.before, key]
      omega
  | some first =>
    cases right with
    | none =>
      have bound := dropKey_bound first
      simp [film.before, key]
      omega
    | some second =>
      have fy := first.y.hmax
      have fx := first.x.hmax
      have fv := first.volume_nl.hmax
      have fb := first.born.hmax
      have sy := second.y.hmax
      have sx := second.x.hmax
      have sv := second.volume_nl.hmax
      have sb := second.born.hmax
      simp only [UScalarTy.U16_numBits_eq, UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq] at *
      simp only [film.before, key, bne_iff_ne, UScalar.neq_to_neq_val]
      split_ifs with y x volume
      all_goals congr 1; apply decide_eq_decide.mpr
      all_goals unfold dropKey; scalar_tac

theorem before_irrefl (value : Option film.Drop) : film.before value value = ok false := by
  rw [before_eq]
  simp

theorem before_some_none (drop : film.Drop) : film.before (some drop) none = ok true :=
  (before_eq _ _).trans (congrArg ok (decide_eq_true (dropKey_bound drop)))

theorem before_none (value : Option film.Drop) : film.before none value = ok false := by
  cases value <;> rfl

private def PrefixSorted {N : Usize} (drops : Drops N) (limit : Nat) : Prop :=
  ∀ left right, left < right → right < limit → SlotLE (slot drops left) (slot drops right)

private structure Inserting {N : Usize} (drops : Drops N) (limit pivot : Nat) : Prop where
  pivot_lt : pivot < limit
  limit_le : limit ≤ N.val
  except : ∀ left right, left < right → right < limit → left ≠ pivot → right ≠ pivot →
    SlotLE (slot drops left) (slot drops right)
  right : ∀ index, pivot < index → index < limit → SlotLE (slot drops pivot) (slot drops index)

private def adjacentSwap {α : Type} [Inhabited α] (values : List α) (previous : Nat) : List α :=
  (values.set previous values[previous + 1]!).set (previous + 1) values[previous]!

private theorem adjacentSwap_length {α : Type} [Inhabited α] (values : List α) (previous : Nat) :
    (adjacentSwap values previous).length = values.length := by simp [adjacentSwap]

private theorem adjacentSwap_read {α : Type} [Inhabited α] (values : List α) (previous index : Nat)
    (valid : previous + 1 < values.length) :
    (adjacentSwap values previous)[index]! =
      if index = previous then values[previous + 1]!
      else if index = previous + 1 then values[previous]! else values[index]! := by
  unfold adjacentSwap
  split_ifs <;> grind

private theorem adjacentSwap_perm {α : Type} [Inhabited α] (values : List α) (previous : Nat)
    (valid : previous + 1 < values.length) :
    (adjacentSwap values previous).Perm values := by
  induction previous generalizing values with
  | zero =>
    cases values with
    | nil => simp at valid
    | cons first rest =>
      cases rest with
      | nil => simp at valid
      | cons second rest => simpa [adjacentSwap] using List.Perm.swap first second rest
  | succ previous ih =>
    cases values with
    | nil => simp at valid
    | cons first rest =>
      simpa [adjacentSwap, Nat.add_assoc] using (ih rest (by simpa using valid)).cons first

private structure Swapped {N : Usize} (before after : Drops N) (previous current : Nat) : Prop where
  left : slot after previous = slot before current
  right : slot after current = slot before previous
  other : ∀ index, index ≠ previous → index ≠ current → slot after index = slot before index
  perm : after.val.Perm before.val

private theorem swap_array_spec {N : Usize} (drops : Drops N) (previous current : Usize)
    (valid : current.val < N.val) (adjacent : current.val = previous.val + 1) :
    (do
      let (slice, back) ← lift (Array.to_slice_mut drops)
      let swapped ← core.slice.Slice.swap slice previous current
      ok (back swapped))
    ⦃ after => Swapped drops after previous.val current.val ⦄ := by
  obtain ⟨swapped, called, facts⟩ := spec_imp_exists
    (core.slice.Slice.swap_spec (Array.to_slice drops) previous current
      (by simpa using (show previous.val < N.val by omega)) (by simpa using valid))
  have length : swapped.val.length = N.val := by simpa using facts.1
  let after := Array.from_slice drops swapped
  have left : slot after previous.val = slot drops current.val := by
    simpa only [after, slot, Array.from_slice_val _ _ length, Array.val_to_slice] using facts.2.1
  have right : slot after current.val = slot drops previous.val := by
    simpa only [after, slot, Array.from_slice_val _ _ length, Array.val_to_slice] using facts.2.2.1
  have other : ∀ index, index ≠ previous.val → index ≠ current.val → slot after index = slot drops index := by
    intro index first second
    simpa only [after, slot, Array.from_slice_val _ _ length, Array.val_to_slice] using facts.2.2.2 index first second
  have equal : after.val = adjacentSwap drops.val previous.val := by
    apply List.ext_getElem (by simp [adjacentSwap_length])
    intro index first second
    have reads := adjacentSwap_read drops.val previous.val index (by simpa [← adjacent] using valid)
    rw [← adjacent] at reads
    have same : slot after index = (adjacentSwap drops.val previous.val)[index]! := by
      rw [reads]
      split_ifs with atPrevious atCurrent
      · subst index; exact left
      · subst index; exact right
      · exact other index atPrevious atCurrent
    rw [List.Inhabited_getElem_eq_getElem! _ _ first,
      List.Inhabited_getElem_eq_getElem! _ _ second]
    exact same
  change (do
    let swapped ← core.slice.Slice.swap (Array.to_slice drops) previous current
    ok (Array.from_slice drops swapped)) ⦃ after => Swapped drops after previous.val current.val ⦄
  simp only [called, bind_tc_ok]
  exact ⟨left, right, other, equal ▸ adjacentSwap_perm drops.val previous.val (by simpa [← adjacent] using valid)⟩

private theorem inserting_initial {N : Usize} (drops : Drops N) (pivot : Nat)
    (valid : pivot < N.val) (sorted : PrefixSorted drops pivot) : Inserting drops (pivot + 1) pivot := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro left right ordered bound _ different
    exact sorted left right ordered (by omega)
  · intro index before bound
    omega

private theorem inserting_swap {N : Usize} {before after : Drops N} {limit previous current : Nat}
    (invariant : Inserting before limit current) (adjacent : current = previous + 1)
    (swapped : Swapped before after previous current)
    (hit : key (slot before current) < key (slot before previous)) : Inserting after limit previous := by
  have currentLt := invariant.pivot_lt
  refine ⟨by omega, invariant.limit_le, ?_, ?_⟩
  · intro left right ordered bound leftOther rightOther
    by_cases rightCurrent : right = current
    · subst right
      rw [swapped.right, swapped.other left leftOther (by omega)]
      exact invariant.except left previous (by omega) (by omega) (by omega) (by omega)
    · by_cases leftCurrent : left = current
      · subst left
        rw [swapped.right, swapped.other right rightOther rightCurrent]
        exact invariant.except previous right (by omega) bound (by omega) rightCurrent
      · rw [swapped.other left leftOther leftCurrent, swapped.other right rightOther rightCurrent]
        exact invariant.except left right ordered bound leftCurrent rightCurrent
  · intro index ordered bound
    rw [swapped.left]
    by_cases atCurrent : index = current
    · subst index
      rw [swapped.right]
      exact Nat.le_of_lt hit
    · rw [swapped.other index (by omega) atCurrent]
      exact invariant.right index (by omega) bound

private theorem inserting_done {N : Usize} {drops : Drops N} {limit pivot : Nat}
    (invariant : Inserting drops limit pivot)
    (stopped : pivot = 0 ∨ key (slot drops (pivot - 1)) ≤ key (slot drops pivot)) :
    PrefixSorted drops limit := by
  intro left right ordered bound
  by_cases leftPivot : left = pivot
  · subst left
    exact invariant.right right ordered bound
  · by_cases rightPivot : right = pivot
    · subst right
      rcases stopped with zero | preceding
      · omega
      · by_cases previous : left = pivot - 1
        · subst left; exact preceding
        · have before := invariant.except left (pivot - 1) (by omega) (by omega) leftPivot (by omega)
          exact Nat.le_trans before preceding
    · exact invariant.except left right ordered bound leftPivot rightPivot

private theorem read_slot {N : Usize} (drops : Drops N) (index : Usize) (valid : index.val < N.val) :
    Array.index_usize drops index = ok (slot drops index.val) := by
  obtain ⟨value, called, equal⟩ := spec_imp_exists
    (Array.index_usize_spec drops index (by simpa using valid))
  simpa only [equal, slot, List.Inhabited_getElem_eq_getElem! drops.val index.val (by simpa using valid)] using called

private theorem inner_body_spec {N : Usize} (drops : Drops N) (pivot : Usize) (limit : Nat)
    (invariant : Inserting drops limit pivot.val) :
    film.sort_loop0_loop0.body drops pivot
    ⦃ flow => match flow with
      | .cont (after, next) => Inserting after limit next.val ∧ after.val.Perm drops.val ∧ next.val < pivot.val
      | .done after => PrefixSorted after limit ∧ after.val.Perm drops.val ⦄ := by
  have pivotLt := invariant.pivot_lt
  have limitLe := invariant.limit_le
  by_cases positive : 0 < pivot.val
  · have condition : pivot > 0#usize := by simpa using positive
    obtain ⟨previous, subCalled, subValue⟩ := spec_imp_exists
      (Usize.sub_spec (x := pivot) (y := 1#usize) (by scalar_tac))
    have previousValue : previous.val = pivot.val - 1 := by simpa using subValue.1
    have adjacent : pivot.val = previous.val + 1 := by omega
    have valid : pivot.val < N.val := by omega
    by_cases hit : key (slot drops pivot.val) < key (slot drops previous.val)
    · have beforeCalled : film.before (slot drops pivot.val) (slot drops previous.val) = ok true :=
        (before_eq _ _).trans (congrArg ok (decide_eq_true hit))
      simp only [film.sort_loop0_loop0.body, if_pos condition, read_slot drops pivot valid,
        subCalled, read_slot drops previous (by omega), beforeCalled, bind_tc_ok]
      simp only [↓reduceIte]
      obtain ⟨after, swapCalled, swapped⟩ := spec_imp_exists (swap_array_spec drops previous pivot valid adjacent)
      obtain ⟨slice, rawCalled, _⟩ := spec_imp_exists
        (core.slice.Slice.swap_spec (Array.to_slice drops) previous pivot
          (by simpa using (show previous.val < N.val by omega)) (by simpa using valid))
      simp only [lift, Array.to_slice_mut, bind_tc_ok] at swapCalled ⊢
      change (do
        let swapped ← core.slice.Slice.swap (Array.to_slice drops) previous pivot
        ok (Array.from_slice drops swapped)) = ok after at swapCalled
      change (do
        let swapped ← core.slice.Slice.swap (Array.to_slice drops) previous pivot
        ok (ControlFlow.cont (Array.from_slice drops swapped, previous) : ControlFlow (Drops N × Usize) (Drops N))) ⦃ flow => match flow with
          | .cont (after, next) => Inserting after limit next.val ∧ after.val.Perm drops.val ∧ next.val < pivot.val
          | .done after => PrefixSorted after limit ∧ after.val.Perm drops.val ⦄
      simp only [rawCalled, bind_tc_ok] at swapCalled ⊢
      have equal := Result.ok.inj swapCalled
      change Inserting (Array.from_slice drops slice) limit previous.val ∧
        (Array.from_slice drops slice).val.Perm drops.val ∧ previous.val < pivot.val
      rw [equal]
      exact ⟨inserting_swap invariant adjacent swapped hit, swapped.perm, by omega⟩
    · have beforeCalled : film.before (slot drops pivot.val) (slot drops previous.val) = ok false :=
        (before_eq _ _).trans (congrArg ok (decide_eq_false hit))
      simp only [film.sort_loop0_loop0.body, if_pos condition, read_slot drops pivot valid,
        subCalled, read_slot drops previous (by omega), beforeCalled, bind_tc_ok]
      exact ⟨inserting_done invariant (Or.inr (by
        rw [← previousValue]
        exact Nat.le_of_not_gt hit)), List.Perm.refl _⟩
  · have condition : ¬pivot > 0#usize := by simpa using positive
    simp only [film.sort_loop0_loop0.body, if_neg condition]
    exact ⟨inserting_done invariant (Or.inl (by omega)), List.Perm.refl _⟩

private theorem inner_spec {N : Usize} (drops : Drops N) (pivot : Usize)
    (valid : pivot.val < N.val) (sorted : PrefixSorted drops pivot.val) :
    film.sort_loop0_loop0 drops pivot
    ⦃ after => PrefixSorted after (pivot.val + 1) ∧ after.val.Perm drops.val ⦄ := by
  unfold film.sort_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Drops N × Usize) => state.2.val)
    (inv := fun state => Inserting state.1 (pivot.val + 1) state.2.val ∧ state.1.val.Perm drops.val)
    (post := fun after => PrefixSorted after (pivot.val + 1) ∧ after.val.Perm drops.val)
  · intro current invariant
    apply spec_mono (inner_body_spec current.1 current.2 (pivot.val + 1) invariant.1)
    intro flow result
    cases flow with
    | cont next => exact ⟨⟨result.1, result.2.1.trans invariant.2⟩, result.2.2⟩
    | done after => exact ⟨result.1, result.2.trans invariant.2⟩
  · exact ⟨inserting_initial drops pivot.val valid sorted, List.Perm.refl _⟩

private theorem prefix_pairwise {N : Usize} (drops : Drops N) (sorted : PrefixSorted drops N.val) :
    drops.val.Pairwise SlotLE := by
  apply List.pairwise_iff_getElem.mpr
  intro left right leftValid rightValid ordered
  rw [List.Inhabited_getElem_eq_getElem! _ _ leftValid,
    List.Inhabited_getElem_eq_getElem! _ _ rightValid]
  exact sorted left right ordered (by simpa using rightValid)

private theorem outer_body_spec {N : Usize} (iter : core.ops.range.Range Usize) (drops : Drops N)
    (endEq : iter.end = N) (sorted : PrefixSorted drops iter.start.val) :
    film.sort_loop0.body iter drops
    ⦃ flow => match flow with
      | .cont (next, after) => next.end = N ∧ next.start.val = iter.start.val + 1 ∧ next.start.val ≤ N.val ∧
        PrefixSorted after next.start.val ∧ after.val.Perm drops.val
      | .done after => PrefixSorted after N.val ∧ after.val.Perm drops.val ⦄ := by
  by_cases active : iter.start.val < iter.end.val
  · obtain ⟨⟨option, next⟩, nextCalled, nextFacts⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter active)
    obtain ⟨rfl, nextValue, nextEnd⟩ := nextFacts
    have valid : iter.start.val < N.val := by simpa only [endEq] using active
    obtain ⟨after, innerCalled, properties⟩ := spec_imp_exists (inner_spec drops iter.start valid sorted)
    simp only [film.sort_loop0.body, nextCalled, bind_tc_ok]
    change (do
      let after ← film.sort_loop0_loop0 drops iter.start
      ok (ControlFlow.cont (next, after) : ControlFlow (core.ops.range.Range Usize × Drops N) (Drops N)))
      ⦃ flow => match flow with
        | .cont (next, after) => next.end = N ∧ next.start.val = iter.start.val + 1 ∧ next.start.val ≤ N.val ∧
          PrefixSorted after next.start.val ∧ after.val.Perm drops.val
        | .done after => PrefixSorted after N.val ∧ after.val.Perm drops.val ⦄
    simp only [innerCalled, bind_tc_ok]
    exact ⟨nextEnd.trans endEq, nextValue, by omega, nextValue ▸ properties.1, properties.2⟩
  · obtain ⟨⟨option, next⟩, nextCalled, nextFacts⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    obtain ⟨optionEq, nextEq⟩ := nextFacts
    have nextCalled' : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter) := by
      simpa only [optionEq, nextEq] using nextCalled
    simp only [film.sort_loop0.body, nextCalled', bind_tc_ok]
    refine ⟨?_, List.Perm.refl _⟩
    intro left right ordered bound
    have ended : N.val ≤ iter.start.val := by rw [endEq] at active; omega
    exact sorted left right ordered (by omega)

private theorem outer_spec {N : Usize} (input : Drops N) (iter : core.ops.range.Range Usize)
    (capacity : N.val ≤ 64) (endEq : iter.end = N) (startBound : iter.start.val ≤ 65)
    (sorted : PrefixSorted input iter.start.val) :
    film.sort_loop0 iter input ⦃ output => Canonical input output ⦄ := by
  unfold film.sort_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : core.ops.range.Range Usize × Drops N) => N.val - state.1.start.val)
    (inv := fun state => state.1.end = N ∧ state.1.start.val ≤ 65 ∧
      PrefixSorted state.2 state.1.start.val ∧ state.2.val.Perm input.val)
    (post := fun output => Canonical input output)
  · intro current invariant
    apply spec_mono (outer_body_spec current.1 current.2 invariant.1 invariant.2.2.1)
    intro flow result
    cases flow with
    | cont next =>
      obtain ⟨endEq, advanced, bounded, sorted, permutation⟩ := result
      exact ⟨⟨endEq, by omega, sorted, permutation.trans invariant.2.2.2⟩, by omega⟩
    | done output => exact ⟨prefix_pairwise output result.1, result.2.trans invariant.2.2.2⟩
  · exact ⟨endEq, startBound, sorted, List.Perm.refl _⟩

theorem sort_spec {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) :
    film.sort input ⦃ output => Canonical input output ⦄ := by
  unfold film.sort
  apply outer_spec input _ bounded rfl (by simp)
  intro left right ordered bound
  have oneValue : (1#usize).val = 1 := by simp
  rw [oneValue] at bound
  omega

theorem sort_eq_model {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) :
    film.sort input = ok (model input) := by
  obtain ⟨output, actual, canonical⟩ := spec_imp_exists (sort_spec input bounded)
  have equal := canonical_unique canonical (model_canonical input)
  simpa only [equal] using actual

theorem sort_returns {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : Canonical input output := by
  have equal := Result.ok.inj ((sort_eq_model input bounded).symm.trans actual)
  exact equal ▸ model_canonical input

theorem sort_return_iff {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N) :
    film.sort input = ok output ↔ Canonical input output := by
  constructor
  · exact sort_returns input bounded output
  · intro canonical
    have equal := canonical_unique (model_canonical input) canonical
    simpa only [equal] using sort_eq_model input bounded

theorem sort_sorted {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : output.val.Pairwise SlotLE :=
  (sort_returns input bounded output actual).1

theorem sort_permutation {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : output.val.Perm input.val :=
  (sort_returns input bounded output actual).2

theorem sort_unique {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (first second : Drops N)
    (a : film.sort input = ok first) (b : film.sort input = ok second) : first = second :=
  canonical_unique (sort_returns input bounded first a) (sort_returns input bounded second b)

theorem model_eq_self {N : Usize} (input : Drops N) (sorted : input.val.Pairwise SlotLE) :
    model input = input := by
  apply Subtype.ext
  exact sorted.insertionSort_eq

theorem model_idempotent {N : Usize} (input : Drops N) : model (model input) = model input :=
  model_eq_self _ (model_canonical input).1

theorem sort_already_sorted {N : Usize} (input : Drops N) (bounded : N.val ≤ 64)
    (sorted : input.val.Pairwise SlotLE) : film.sort input = ok input := by
  rw [sort_eq_model input bounded, model_eq_self input sorted]

theorem sort_idempotent {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : film.sort output = ok output :=
  sort_already_sorted output bounded (sort_sorted input bounded output actual)

theorem sort_small {N : Usize} (input : Drops N) (small : N.val ≤ 1) : film.sort input = ok input := by
  apply sort_already_sorted input (by omega)
  apply List.pairwise_iff_getElem.mpr
  intro left right leftValid rightValid ordered
  have length := input.property
  omega

theorem sort_no_failure {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (error : Error) :
    film.sort input ≠ fail error := by
  rw [sort_eq_model input bounded]
  simp

theorem sort_no_divergence {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) :
    film.sort input ≠ div := by
  rw [sort_eq_model input bounded]
  simp

def amount : Option film.Drop → Nat
  | none => 0
  | some drop => drop.volume_nl.val

def occupied : Option film.Drop → Nat
  | none => 0
  | some _ => 1

def totalVolume {N : Usize} (drops : Drops N) : Nat := (drops.val.map amount).sum

def liveCount {N : Usize} (drops : Drops N) : Nat := (drops.val.map occupied).sum

theorem canonical_observation {N : Usize} {input output : Drops N} (canonical : Canonical input output)
    (observe : Option film.Drop → Nat) : (output.val.map observe).sum = (input.val.map observe).sum :=
  (canonical.2.map observe).sum_eq

theorem sort_total_volume {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : totalVolume output = totalVolume input :=
  canonical_observation (sort_returns input bounded output actual) amount

theorem sort_live_count {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) : liveCount output = liveCount input :=
  canonical_observation (sort_returns input bounded output actual) occupied

theorem sort_observations {N : Usize} {α : Type} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (observe : Option film.Drop → α) :
    (output.val.map observe).Perm (input.val.map observe) :=
  (sort_permutation input bounded output actual).map observe

theorem sort_live_drops {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) :
    (output.val.filterMap id).Perm (input.val.filterMap id) :=
  (sort_permutation input bounded output actual).filterMap id

theorem sort_births {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) :
    ((output.val.filterMap id).map film.Drop.born).Perm ((input.val.filterMap id).map film.Drop.born) :=
  (sort_live_drops input bounded output actual).map film.Drop.born

private theorem permutation_index_origin {N : Usize} (input output : Drops N)
    (permutation : output.val.Perm input.val) (index : Nat) (valid : index < N.val) :
    ∃ origin, origin < N.val ∧ slot output index = slot input origin := by
  have valid' : index < output.val.length := by simpa using valid
  have member : slot output index ∈ output.val := by
    change output.val[index]! ∈ output.val
    rw [← List.Inhabited_getElem_eq_getElem! _ _ valid']
    exact List.getElem_mem valid'
  obtain ⟨origin, originValid, equal⟩ := List.mem_iff_getElem.mp (permutation.mem_iff.mp member)
  refine ⟨origin, by simpa using originValid, ?_⟩
  change slot output index = input.val[origin]!
  rw [← List.Inhabited_getElem_eq_getElem! _ _ originValid]
  exact equal.symm

/-- Every output slot is an unchanged input slot; the permutation also retains multiplicities. -/
theorem sort_index_origin {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (index : Nat) (valid : index < N.val) :
    ∃ origin, origin < N.val ∧ slot output index = slot input origin :=
  permutation_index_origin input output (sort_permutation input bounded output actual) index valid

theorem sort_index_destination {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (index : Nat) (valid : index < N.val) :
    ∃ destination, destination < N.val ∧ slot input index = slot output destination :=
  permutation_index_origin output input (sort_permutation input bounded output actual).symm index valid

theorem sort_drop_origin {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (index : Nat) (valid : index < N.val) (drop : film.Drop)
    (present : slot output index = some drop) :
    ∃ origin, origin < N.val ∧ slot input origin = some drop := by
  obtain ⟨origin, originValid, equal⟩ := sort_index_origin input bounded output actual index valid
  exact ⟨origin, originValid, equal.symm.trans present⟩

/-- Sorting transports slot predicates using origins; it adds no validity premise or authority. -/
theorem sort_transport {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (property : Option film.Drop → Prop)
    (inputProperty : ∀ index, index < N.val → property (slot input index)) :
    ∀ index, index < N.val → property (slot output index) := by
  intro index valid
  obtain ⟨origin, originValid, equal⟩ := sort_index_origin input bounded output actual index valid
  rw [equal]
  exact inputProperty origin originValid

theorem sort_holes_last {N : Usize} (input : Drops N) (bounded : N.val ≤ 64) (output : Drops N)
    (actual : film.sort input = ok output) (left right : Nat) (ordered : left < right)
    (rightValid : right < N.val) (empty : slot output left = none) : slot output right = none := by
  have sorted := sort_sorted input bounded output actual
  have leftValid : left < output.val.length := by simpa using (show left < N.val by omega)
  have rightValid' : right < output.val.length := by simpa using rightValid
  have relation := List.pairwise_iff_getElem.mp sorted left right leftValid rightValid' ordered
  rw [List.Inhabited_getElem_eq_getElem! _ _ leftValid,
    List.Inhabited_getElem_eq_getElem! _ _ rightValid'] at relation
  change SlotLE (slot output left) (slot output right) at relation
  rw [empty] at relation
  cases present : slot output right with
  | none => rfl
  | some drop =>
    have bound := dropKey_bound drop
    simp only [SlotLE, key, present] at relation
    omega

end Navier.SourceProofs.Film.Sort


/-- info: 'Navier.SourceProofs.Film.Sort.dropKey_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.dropKey_bound

/-- info: 'Navier.SourceProofs.Film.Sort.dropKey_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.dropKey_injective

/-- info: 'Navier.SourceProofs.Film.Sort.key_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.key_injective

/-- info: 'Navier.SourceProofs.Film.Sort.model_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.model_canonical

/-- info: 'Navier.SourceProofs.Film.Sort.canonical_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.canonical_unique

/-- info: 'Navier.SourceProofs.Film.Sort.before_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.before_eq

/-- info: 'Navier.SourceProofs.Film.Sort.before_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.before_irrefl

/-- info: 'Navier.SourceProofs.Film.Sort.before_some_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.before_some_none

/-- info: 'Navier.SourceProofs.Film.Sort.before_none' does not depend on any axioms -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.before_none

/-- info: 'Navier.SourceProofs.Film.Sort.sort_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_spec

/-- info: 'Navier.SourceProofs.Film.Sort.sort_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_eq_model

/-- info: 'Navier.SourceProofs.Film.Sort.sort_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_returns

/-- info: 'Navier.SourceProofs.Film.Sort.sort_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_return_iff

/-- info: 'Navier.SourceProofs.Film.Sort.sort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_sorted

/-- info: 'Navier.SourceProofs.Film.Sort.sort_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_permutation

/-- info: 'Navier.SourceProofs.Film.Sort.sort_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_unique

/-- info: 'Navier.SourceProofs.Film.Sort.model_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.model_eq_self

/-- info: 'Navier.SourceProofs.Film.Sort.model_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.model_idempotent

/-- info: 'Navier.SourceProofs.Film.Sort.sort_already_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_already_sorted

/-- info: 'Navier.SourceProofs.Film.Sort.sort_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_idempotent

/-- info: 'Navier.SourceProofs.Film.Sort.sort_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_small

/-- info: 'Navier.SourceProofs.Film.Sort.sort_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_no_failure

/-- info: 'Navier.SourceProofs.Film.Sort.sort_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_no_divergence

/-- info: 'Navier.SourceProofs.Film.Sort.canonical_observation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.canonical_observation

/-- info: 'Navier.SourceProofs.Film.Sort.sort_total_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_total_volume

/-- info: 'Navier.SourceProofs.Film.Sort.sort_live_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_live_count

/-- info: 'Navier.SourceProofs.Film.Sort.sort_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_observations

/-- info: 'Navier.SourceProofs.Film.Sort.sort_live_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_live_drops

/-- info: 'Navier.SourceProofs.Film.Sort.sort_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_births

/-- info: 'Navier.SourceProofs.Film.Sort.sort_index_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_index_origin

/-- info: 'Navier.SourceProofs.Film.Sort.sort_index_destination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_index_destination

/-- info: 'Navier.SourceProofs.Film.Sort.sort_drop_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_drop_origin

/-- info: 'Navier.SourceProofs.Film.Sort.sort_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_transport

/-- info: 'Navier.SourceProofs.Film.Sort.sort_holes_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Sort.sort_holes_last
