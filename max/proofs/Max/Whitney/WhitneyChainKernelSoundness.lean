import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Whitney.WhitneyPatchChainSoundness

/-! Correctness of the bounded verifier's support-word scan. -/

namespace Max.WhitneyChainKernelSoundness

open Aeneas Aeneas.Std Result ControlFlow WP

set_option autoImplicit false

/-- The support bits for one global edge, indexed in owner order. -/
def bitAt (word : Slice Bool) (i : Nat) : Bool := word.val[i]?.getD false

/-- Every index between two occurrences of the edge also carries it. -/
def IntervalWord (word : Slice Bool) : Prop :=
  ∀ i j k : Nat, i ≤ j → j ≤ k → k < word.length →
    bitAt word i = true → bitAt word k = true → bitAt word j = true

/-- A scan consumes the maximal run of the requested bit starting at `start`. -/
private structure Run (word : Slice Bool) (expected : Bool) (start stop : Nat) : Prop where
  lower : start ≤ stop
  upper : stop ≤ word.length
  skipped : ∀ j, start ≤ j → j < stop → bitAt word j = expected
  stopped : stop < word.length → bitAt word stop ≠ expected

private theorem scan_run (word : Slice Bool) (expected : Bool)
    (body : Usize → Result (ControlFlow Usize Usize))
    (stop : ∀ i : Usize, i.val = word.length → body i = ok (done i))
    (mismatch : ∀ i : Usize, i.val < word.length → bitAt word i.val ≠ expected →
      body i = ok (done i))
    (advance : ∀ i : Usize, i.val < word.length → bitAt word i.val = expected →
      ∃ next : Usize, next.val = i.val + 1 ∧ body i = ok (cont next))
    (i : Usize) (bounded : i.val ≤ word.length) :
    ∃ out : Usize, loop body i = ok out ∧ Run word expected i.val out.val := by
  by_cases inside : i.val < word.length
  · by_cases same : bitAt word i.val = expected
    · obtain ⟨next, nextVal, step⟩ := advance i inside same
      obtain ⟨out, ran, run⟩ := scan_run word expected body stop mismatch advance next (by omega)
      refine ⟨out, ?_, ⟨by have := run.lower; omega, run.upper, ?_, run.stopped⟩⟩
      · rw [loop.eq_1, step]
        exact ran
      · intro j left right
        by_cases here : j = i.val
        · rwa [here]
        · exact run.skipped j (by omega) right
    · refine ⟨i, ?_, le_rfl, bounded, by intros; omega, fun _ => same⟩
      rw [loop.eq_1, mismatch i inside same]
  · refine ⟨i, ?_, le_rfl, bounded, by intros; omega, fun h => (inside h).elim⟩
    rw [loop.eq_1, stop i (by omega)]
termination_by word.length - i.val
decreasing_by omega

private theorem three_runs (word : Slice Bool) {first after last : Nat}
    (leading : Run word false 0 first) (active : Run word true first after)
    (trailing : Run word false after last) : last = word.length ↔ IntervalWord word := by
  constructor
  · intro finished i j k ij jk bound left right
    have firstLe : first ≤ i := by
      by_contra! h
      have before := leading.skipped i (Nat.zero_le i) h
      simp_all
    have kLt : k < after := by
      by_contra! h
      have outside := trailing.skipped k h (finished ▸ bound)
      simp_all
    exact active.skipped j (by omega) (by omega)
  · intro interval
    apply le_antisymm trailing.upper
    by_contra! short
    have startBit : bitAt word first = true := by
      simpa using leading.stopped (lt_of_le_of_lt (active.lower.trans trailing.lower) short)
    have gap := active.stopped (lt_of_le_of_lt trailing.lower short)
    have endBit : bitAt word last = true := by simpa using trailing.stopped short
    exact gap (interval first after last active.lower trailing.lower short startBit endBit)

open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic

private theorem advance_index (i : Usize) {limit : Nat} (within : i.val < limit)
    (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (h : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

open MaxEllipsoidCurlSource.patch_curl.chain.kernel

private theorem skip_equal_spec (word : Slice Bool) (start : Usize) (expected : Bool)
    (bounded : start.val ≤ word.length) :
    ∃ out, skip_equal word start expected = ok out ∧ Run word expected start.val out.val := by
  apply scan_run word expected (skip_equal_loop.body word expected) _ _ _ start bounded
  · intro i endAt
    simp [skip_equal_loop.body, UScalar.lt_equiv, endAt]
  · intro i inside different
    have read : word.index_usize i = ok (bitAt word i.val) := read_word word i false inside
    simp [skip_equal_loop.body, UScalar.lt_equiv, inside, read, different]
  · intro i inside same
    obtain ⟨next, step, nextVal⟩ := advance_index i inside word.length_ineq
    have read : word.index_usize i = ok (bitAt word i.val) := read_word word i false inside
    exact ⟨next, nextVal, by simp [skip_equal_loop.body, UScalar.lt_equiv, inside, read, same, step]⟩

/-- The captured three-pass scan always returns a verdict, including on an empty word. -/
theorem support_is_interval_spec (word : Slice Bool) :
    ∃ b, support_is_interval word = ok b ∧ (b = true ↔ IntervalWord word) := by
  obtain ⟨first, ranFirst, leading⟩ := skip_equal_spec word 0#usize false (by simp)
  obtain ⟨after, ranAfter, active⟩ := skip_equal_spec word first true leading.upper
  obtain ⟨last, ranLast, trailing⟩ := skip_equal_spec word after false active.upper
  refine ⟨decide (last = word.len), ?_, ?_⟩
  · simp only [support_is_interval, ranFirst, bind_tc_ok, ranAfter, ranLast]
  · rw [decide_eq_true_eq, UScalar.eq_equiv, Slice.len_val]
    exact three_runs word leading active trailing

/-- Acceptance is equivalent to order convexity of the edge occurrences. -/
theorem support_is_interval_iff (word : Slice Bool) :
    support_is_interval word = ok true ↔ IntervalWord word := by
  obtain ⟨b, ran, spec⟩ := support_is_interval_spec word
  simpa only [ran, Result.ok.injEq] using spec

/-- When each scanned word gives actual membership, acceptance for every edge is
equivalent to the geometric running-intersection condition. -/
theorem supports_iff_runningIntersection {n : Nat} {E : Type*}
    (active : Fin (n + 1) → Set E) (words : E → Slice Bool)
    (shape : ∀ e, (words e).length = n + 1)
    (membership : ∀ e (i : Fin (n + 1)), bitAt (words e) i.val = true ↔ e ∈ active i) :
    (∀ e, support_is_interval (words e) = ok true) ↔
      WhitneyPatchChainSoundness.RunningIntersection active := by
  constructor
  · intro allAccepted e i j k ij jk left right
    apply (membership e j).mp
    exact (support_is_interval_iff (words e)).mp (allAccepted e) i.val j.val k.val
      ij jk (by rw [shape]; exact k.isLt) ((membership e i).mpr left) ((membership e k).mpr right)
  · intro interval e
    apply (support_is_interval_iff (words e)).mpr
    intro i j k ij jk bound left right
    rw [shape] at bound
    let a : Fin (n+1) := ⟨i, by omega⟩
    let b : Fin (n+1) := ⟨j, by omega⟩
    let c : Fin (n+1) := ⟨k, bound⟩
    exact (membership e b).mpr
      (interval (i := a) (j := b) (k := c) ij jk ((membership e a).mp left) ((membership e c).mp right))

/-- The rational represented by a word in a row-major table or field vector. -/
def entry (xs : Slice Rational) (i : Nat) : ℚ := value (xs.val[i]?.getD Rational.ZERO)

/-- The exact rational pairing of a strided slice with a field vector. -/
def dotValue (left : Slice Rational) (offset stride : Nat) (right : Slice Rational) : ℚ :=
  ∑ i ∈ Finset.range right.length, entry left (offset + i * stride) * entry right i

private theorem fold_sound {S : Type} (body : S → Result (ControlFlow S (Option Rational)))
    (remaining : S → Nat) (inv : S → Prop) (post : Rational → Prop)
    (step : ∀ s f, inv s → body s = ok f →
      match f with
      | done none => True
      | done (some out) => post out
      | cont next => remaining next < remaining s ∧ inv next)
    (s : S) {out : Rational} (valid : inv s) (accepted : loop body s = ok (some out)) :
    post out := by
  rw [loop.eq_1] at accepted
  cases transition : body s with
  | fail | div => simp [transition] at accepted
  | ok f =>
    have reached := step s f valid transition
    cases f with
    | done ans =>
      have same : ans = some out := by simpa [transition] using accepted
      subst ans
      exact reached
    | cont next =>
      obtain ⟨decrease, good⟩ := reached
      exact fold_sound body remaining inv post step next good (by simpa [transition] using accepted)
termination_by remaining s

private abbrev SumStep := ControlFlow (Rational × Usize) (Option Rational)

private def Advances (total : Rational) (i : Usize) (term : ℚ) (f : SumStep) : Prop :=
  f = done none ∨ ∃ next j, f = cont (next, j) ∧ j.val = i.val + 1 ∧
    Valid next ∧ value next = value total + term

/-- Both loops multiply a checked pair, add it to the running total, and increment the index. -/
private def addProduct (total x y : Rational) (j : Usize) : Result SumStep := do
  let product ← x.mul y
  match product with
  | none => ok (done none)
  | some term =>
    let sum ← total.add term
    match sum with
    | none => ok (done none)
    | some next => ok (cont (next, j))

private theorem addProduct_sound {total x y : Rational} {i j : Usize} {f : SumStep}
    (valid : Valid total) (inc : j.val = i.val + 1) (ran : addProduct total x y j = ok f) :
    Advances total i (value x * value y) f := by
  cases hp : x.mul y with
  | fail | div => simp [addProduct, hp] at ran
  | ok p =>
    cases p with
    | none =>
      exact Or.inl (by simpa [addProduct, hp] using ran.symm)
    | some p =>
      obtain ⟨vp, product⟩ := mul_sound hp
      cases ha : total.add p with
      | fail | div => simp [addProduct, hp, ha] at ran
      | ok sum =>
        cases sum with
        | none => exact Or.inl (by simpa [addProduct, hp, ha] using ran.symm)
        | some sum =>
          obtain ⟨vs, counts⟩ := add_sound valid vp ha
          exact Or.inr ⟨sum, j, by simpa [addProduct, hp, ha] using ran.symm, inc, vs,
            by rwa [product] at counts⟩

private theorem sum_loop_sound (body : Rational × Usize → Result SumStep)
    (limit : Nat) (term : Nat → ℚ)
    (step : ∀ (total : Rational) (i : Usize) (f : SumStep), Valid total →
      i.val < limit → body (total, i) = ok f → Advances total i (term i.val) f)
    (stop : ∀ (total : Rational) (i : Usize), i.val = limit →
      body (total, i) = ok (done (some total)))
    (initial : Rational) (valid : Valid initial) {out : Rational}
    (ran : loop body (initial, 0#usize) = ok (some out)) :
    Valid out ∧ value out = value initial + ∑ j ∈ Finset.range limit, term j := by
  let inv (s : Rational × Usize) :=
    s.2.val ≤ limit ∧ Valid s.1 ∧
      value s.1 = value initial + ∑ j ∈ Finset.range s.2.val, term j
  apply fold_sound body (fun s => limit - s.2.val) inv _ _ (initial, 0#usize) _ ran
  · rintro ⟨total, i⟩ f ⟨bounded, vt, counted⟩ executed
    change i.val ≤ limit at bounded
    change value total = value initial + ∑ j ∈ Finset.range i.val, term j at counted
    by_cases inside : i.val < limit
    · rcases step total i f vt inside executed with h | ⟨next, j, h, inc, vn, added⟩
      · subst f
        trivial
      · subst f
        change limit - j.val < limit - i.val ∧ j.val ≤ limit ∧ Valid next ∧
          value next = value initial + ∑ k ∈ Finset.range j.val, term k
        refine ⟨by omega, by omega, vn, ?_⟩
        rw [inc, Finset.sum_range_succ, added, counted, add_assoc]
    · have endAt : i.val = limit := by omega
      have same := Result.ok.inj ((stop total i endAt).symm.trans executed)
      subst f
      exact ⟨vt, by rwa [endAt] at counted⟩
  · exact ⟨by simp, valid, by simp⟩

/-- On a successful Rust return, the selected strided entries give the exact rational
dot product. Failure of checked multiplication or addition yields no certificate. -/
theorem checked_dot_sound (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (addresses : ∀ i < right.length, offset.val + i * stride.val < left.length) {out : Rational}
    (ran : checked_dot left offset stride right = ok (some out)) :
    Valid out ∧ value out = dotValue left offset.val stride.val right := by
  let body := fun (s : Rational × Usize) =>
    checked_dot_loop.body left offset stride right s.1 s.2
  let term := fun i => entry left (offset.val + i * stride.val) * entry right i
  have step (total : Rational) (i : Usize) (f : SumStep) (vt : Valid total)
      (inside : i.val < right.length) (executed : body (total, i) = ok f) :
      Advances total i (term i.val) f := by
    have bound := addresses i.val inside
    have fits : left.length ≤ Usize.max := left.length_ineq
    obtain ⟨shift, mulRun, shiftVal⟩ := spec_imp_exists (Usize.mul_spec (x := i) (y := stride) (by omega))
    obtain ⟨pos, addRun, posVal⟩ := spec_imp_exists (Usize.add_spec (x := offset) (y := shift) (by omega))
    have address : pos.val = offset.val + i.val * stride.val := by omega
    obtain ⟨j, incRun, inc⟩ := advance_index i inside right.length_ineq
    let x := left.val[pos.val]?.getD Rational.ZERO
    let y := right.val[i.val]?.getD Rational.ZERO
    have readX : left.index_usize pos = ok x := read_word left pos Rational.ZERO (by omega)
    have readY : right.index_usize i = ok y := read_word right i Rational.ZERO inside
    have pair : addProduct total x y j = ok f := by
      simp only [body, checked_dot_loop.body, UScalar.lt_equiv, Slice.len_val, inside,
        if_true, mulRun, addRun, readX, readY, incRun, bind_tc_ok] at executed
      unfold addProduct
      exact executed
    simpa only [term, entry, x, y, address] using addProduct_sound vt inc pair
  have stop (total : Rational) (i : Usize) (endAt : i.val = right.length) :
      body (total, i) = ok (done (some total)) := by
    simp [body, checked_dot_loop.body, UScalar.lt_equiv, endAt]
  have exactSum := sum_loop_sound body right.length term step stop Rational.ZERO
    (by norm_num [Valid, Rational.ZERO]) ran
  simpa only [show value Rational.ZERO = 0 by norm_num [value, Rational.ZERO], zero_add, dotValue,
    term] using exactSum

/-- The row-major quadratic form evaluated by one patch's retained Gram. -/
def energyValue (gram field : Slice Rational) : ℚ :=
  ∑ row ∈ Finset.range field.length,
    entry field row * dotValue gram (row * field.length) 1 field

/-- A successful energy fold adds the exact quadratic form to the incoming subtotal. -/
theorem energy_from_sound (initial : Rational) (gram field : Slice Rational)
    (valid : Valid initial) (shape : gram.length = field.length * field.length) {out : Rational}
    (ran : energy_from initial gram field = ok (some out)) :
    Valid out ∧ value out = value initial + energyValue gram field := by
  let body := fun (s : Rational × Usize) => energy_from_loop.body gram field field.len s.1 s.2
  let term := fun i => entry field i * dotValue gram (i * field.length) 1 field
  have step (total : Rational) (i : Usize) (f : SumStep) (vt : Valid total)
      (inside : i.val < field.length) (executed : body (total, i) = ok f) :
      Advances total i (term i.val) f := by
    have rowBound : i.val * field.len.val ≤ Usize.max :=
      ((Nat.mul_le_mul_right field.length inside.le).trans_eq shape.symm).trans gram.length_ineq
    obtain ⟨offset, offsetRun, offsetVal⟩ := spec_imp_exists (Usize.mul_spec rowBound)
    have addresses (k : Nat) (hk : k < field.length) :
        offset.val + k * (1#usize : Usize).val < gram.length := by
      have bound := Nat.mul_le_mul_right field.length (Nat.succ_le_of_lt inside)
      rw [Nat.succ_mul, ← shape] at bound
      rw [offsetVal, Slice.len_val, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one]
      omega
    obtain ⟨j, incRun, inc⟩ := advance_index i inside field.length_ineq
    let x := field.val[i.val]?.getD Rational.ZERO
    have read : field.index_usize i = ok x := read_word field i Rational.ZERO inside
    simp only [body, energy_from_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
      offsetRun, bind_tc_ok] at executed
    cases dot : checked_dot gram offset 1#usize field with
    | fail | div => simp [dot] at executed
    | ok answer =>
      cases answer with
      | none => exact Or.inl (by simpa [dot] using executed.symm)
      | some action =>
        have exactDot := (checked_dot_sound gram offset 1#usize field addresses dot).2
        have pair : addProduct total x action j = ok f := by
          simp only [dot, bind_tc_ok, read, incRun] at executed
          unfold addProduct
          exact executed
        have advanced := addProduct_sound vt inc pair
        simpa only [x, term, entry, exactDot, offsetVal, Slice.len_val,
          show (1#usize : Usize).val = 1 by rfl] using advanced
  have stop (total : Rational) (i : Usize) (endAt : i.val = field.length) :
      body (total, i) = ok (done (some total)) := by
    simp [body, energy_from_loop.body, UScalar.lt_equiv, endAt]
  exact sum_loop_sound body field.length term step stop initial valid ran

/-- Each accepted stationarity row equates its action to signed work plus reaction. -/
theorem balanced_column_sound {action work reaction : Rational} (vw : Valid work)
    (vr : Valid reaction) (ran : balanced_column action work reaction = ok (some true)) :
    value action = value work + value reaction := by
  cases add : work.add reaction with
  | fail | div => simp [balanced_column, add] at ran
  | ok answer =>
    cases answer with
    | none => simp [balanced_column, add] at ran
    | some force =>
      have sum := (add_sound vw vr add).2
      cases cmp : action.same force with
      | fail | div => simp [balanced_column, add, cmp] at ran
      | ok b =>
        have accepted : b = true := by simpa [balanced_column, add, cmp] using ran
        subst b
        exact (EllipsoidCurlVerifiedChecks.same_sound cmp).trans sum

end Max.WhitneyChainKernelSoundness

/-- info: 'Max.WhitneyChainKernelSoundness.support_is_interval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelSoundness.support_is_interval_spec

/-- info: 'Max.WhitneyChainKernelSoundness.supports_iff_runningIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelSoundness.supports_iff_runningIntersection

/-- info: 'Max.WhitneyChainKernelSoundness.checked_dot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelSoundness.checked_dot_sound

/-- info: 'Max.WhitneyChainKernelSoundness.energy_from_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelSoundness.energy_from_sound

/-- info: 'Max.WhitneyChainKernelSoundness.balanced_column_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelSoundness.balanced_column_sound
