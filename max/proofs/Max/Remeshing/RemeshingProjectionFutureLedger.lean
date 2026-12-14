import Max.Remeshing.RemeshingProjectionLedger

/-! # Future ledgers for projection words

The common projector of `RemeshingProjectionLedger` becomes a step-indexed
family. The projector of step `k` only has to be contained in the targets of
step `k` and later. Its distance then dominates the root of the remaining
doubled loss, which telescopes. A purely reached form needs no projector.
Segmented words add one root per segment.
-/

namespace Max.RemeshingProjectionFutureLedger

open RemeshingProjectionCycle RemeshingProjectionLedger
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Scalar

private theorem scalar_step {a s t r c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (drop : s ^ 2 - t ^ 2 = r ^ 2) (ledger : a * s ≤ c * r ^ 2) (zero : r = 0 → a = 0) :
    a ≤ 2 * c * (s - t) := by
  have below : t ≤ s := by nlinarith [sq_nonneg r]
  rcases hs.eq_or_lt with flat | positive
  · have residual : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg t]
    rw [zero residual, ← flat, show t = 0 by linarith]
    ring_nf
    exact le_rfl
  · by_cases nonneg : 0 ≤ c
    · have scaled : a * s ≤ 2 * c * (s - t) * s := by
        nlinarith [mul_nonneg nonneg (sub_nonneg.mpr below)]
      exact le_of_mul_le_mul_right scaled positive
    · have residual : r ^ 2 = 0 := by nlinarith [sq_nonneg r, mul_nonneg ha hs]
      have equal : t = s := by nlinarith
      rw [zero (pow_eq_zero_iff two_ne_zero |>.mp residual), equal, sub_self, mul_zero]

/-- For nonnegative `a`, with `T k` the sum of `a j` over `k ≤ j < n`, the sum over `k < n` of
`a k / √(T k)` is at most `2 * √(T 0)`. A term with `T k = 0` is zero by the convention
`x / 0 = 0`. -/
theorem tail_sum_le (a : ℕ → ℝ) (n : ℕ) (nonneg : ∀ k, 0 ≤ a k) :
    ∑ k ∈ Finset.range n, a k / Real.sqrt (∑ j ∈ Finset.Ico k n, a j) ≤
      2 * Real.sqrt (∑ j ∈ Finset.range n, a j) := by
  let T : ℕ → ℝ := fun k => ∑ j ∈ Finset.Ico k n, a j
  have tail_nonneg (k : ℕ) : 0 ≤ T k := Finset.sum_nonneg fun j _ => nonneg j
  have split (k : ℕ) (hk : k < n) : T k = a k + T (k + 1) :=
    Finset.sum_eq_sum_Ico_succ_bot hk a
  have step (k : ℕ) (hk : k < n) :
      a k / Real.sqrt (T k) ≤ 2 * (Real.sqrt (T k) - Real.sqrt (T (k + 1))) := by
    have root := Real.sq_sqrt (tail_nonneg k)
    have next := Real.sq_sqrt (tail_nonneg (k + 1))
    have increment := Real.sq_sqrt (nonneg k)
    have bound := scalar_step (a := a k / Real.sqrt (T k)) (s := Real.sqrt (T k))
      (t := Real.sqrt (T (k + 1))) (r := Real.sqrt (a k)) (c := 1)
      (div_nonneg (nonneg k) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [root, next, increment, split k hk]; ring)
      (by
        rw [increment, one_mul]
        rcases (Real.sqrt_nonneg (T k)).eq_or_lt with zero | positive
        · rw [← zero, div_zero, zero_mul]
          exact nonneg k
        · rw [div_mul_cancel₀ _ positive.ne'])
      (fun zero => by
        rw [Real.sqrt_eq_zero (nonneg k)] at zero
        rw [zero, zero_div])
    linarith
  calc
    _ ≤ ∑ k ∈ Finset.range n, 2 * (Real.sqrt (T k) - Real.sqrt (T (k + 1))) :=
      Finset.sum_le_sum fun k hk => step k (Finset.mem_range.mp hk)
    _ = 2 * (Real.sqrt (T 0) - Real.sqrt (T n)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => Real.sqrt (T k))]
    _ = _ := by
      simp only [T, Finset.Ico_self, Finset.sum_empty, Real.sqrt_zero, sub_zero,
        Finset.range_eq_Ico]

end Scalar

section Reached

private theorem remaining_core (e : H) (c : ℝ) (w : List (Projection H)) (x : H)
    (ledger : ∀ (k : ℕ) (hk : k < w.length),
      |⟪e, wordMap (w.take k) x - w[k] (wordMap (w.take k) x)⟫_ℝ| *
          Real.sqrt (2 * loss (w.drop k) (wordMap (w.take k) x)) ≤
        c * ‖wordMap (w.take k) x - w[k] (wordMap (w.take k) x)‖ ^ 2) :
    readVariation e w x ≤ 2 * c * Real.sqrt (2 * loss w x) := by
  induction w generalizing x with
  | nil => simp [readVariation, loss]
  | cons p w ih =>
    have first := ledger 0 (by simp)
    simp only [List.take_zero, wordMap_nil, List.getElem_cons_zero, List.drop_zero] at first
    have tail := ih (p x) fun k hk => by
      have h := ledger (k + 1) (by simpa using hk)
      simp only [List.take_succ_cons, wordMap_cons, List.drop_succ_cons] at h
      exact h
    have energy : 2 * loss (p :: w) x = ‖x - p x‖ ^ 2 + 2 * loss w (p x) := by
      simp only [loss]
      ring
    have later := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative w (p x))
    have whole := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative (p :: w) x)
    have current := scalar_step (t := Real.sqrt (2 * loss w (p x))) (abs_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt whole, Real.sq_sqrt later, energy]; ring) first
      (fun zero => by rw [norm_eq_zero.mp zero, inner_zero_right, abs_zero])
    change |⟪e, x - p x⟫_ℝ| + readVariation e w (p x) ≤ _
    linarith

/-- If at every step `k` with incoming state `y` the absolute read increment times the root of
the remaining doubled loss `2 * loss (w.drop k) y` is at most `c` times the squared residual,
the sum of the absolute read increments is at most `2 * c` times the root of twice the loss. -/
theorem readVariation_le_of_remaining (w : List (Projection H)) (e x : H) (c : ℝ)
    (ledger : EachStep (fun k p y =>
      |⟪e, y - p y⟫_ℝ| * Real.sqrt (2 * loss (w.drop k) y) ≤ c * ‖y - p y‖ ^ 2) w x) :
    readVariation e w x ≤ 2 * c * Real.sqrt (2 * loss w x) :=
  remaining_core e c w x ((eachStep_iff _ w x).mp ledger)

/-- If at every step `k` with incoming state `y` the absolute read increment times the root of
the remaining doubled loss `2 * loss (w.drop k) y` is at most `c` times the squared residual,
the absolute signed read change is at most `2 * c` times the root of twice the loss. -/
theorem signed_read_le_of_remaining (w : List (Projection H)) (e x : H) (c : ℝ)
    (ledger : EachStep (fun k p y =>
      |⟪e, y - p y⟫_ℝ| * Real.sqrt (2 * loss (w.drop k) y) ≤ c * ‖y - p y‖ ^ 2) w x) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w x) :=
  (abs_read_le_readVariation e w x).trans (readVariation_le_of_remaining w e x c ledger)

end Reached

section Family

/-- If the target of step `j` fixes the range of `common k` whenever `k ≤ j`, the remaining
doubled loss from step `k` is at most the squared distance from the incoming state of step `k`
to the range of `common k`. -/
theorem remaining_le_distance (common : ℕ → Projection H) (w : List (Projection H)) (x : H)
    (contained : ∀ k j (hj : j < w.length), k ≤ j → ∀ y, w[j] (common k y) = common k y)
    (k : ℕ) :
    2 * loss (w.drop k) (wordMap (w.take k) x) ≤
      ‖wordMap (w.take k) x - common k (wordMap (w.take k) x)‖ ^ 2 := by
  have later : ∀ p ∈ w.drop k, ∀ y, p (common k y) = common k y := by
    intro p hp y
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_drop]
    exact contained k (k + i) _ (Nat.le_add_right k i) y
  have drop := distance_word (common k) (w.drop k) later (wordMap (w.take k) x)
  nlinarith [sq_nonneg ‖wordMap (w.drop k) (wordMap (w.take k) x) -
    common k (wordMap (w.drop k) (wordMap (w.take k) x))‖]

/-- If the target of step `j` fixes the range of `common k` whenever `k ≤ j`, and every step `k`
meets the ledger for `common k` with coefficient `c` at its incoming state, the sum of the
absolute read increments is at most `2 * c` times the root of twice the loss. -/
theorem readVariation_le_of_future_ledger (common : ℕ → Projection H) (w : List (Projection H))
    (e x : H) (c : ℝ)
    (contained : ∀ k j (hj : j < w.length), k ≤ j → ∀ y, w[j] (common k y) = common k y)
    (ledger : EachStep (fun k => LedgerStep (common k) e c) w x) :
    readVariation e w x ≤ 2 * c * Real.sqrt (2 * loss w x) := by
  apply remaining_core e c w x
  intro k hk
  have step := (eachStep_iff _ w x).mp ledger k hk
  unfold LedgerStep at step
  have root : Real.sqrt (2 * loss (w.drop k) (wordMap (w.take k) x)) ≤
      ‖wordMap (w.take k) x - common k (wordMap (w.take k) x)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (wordMap (w.take k) x - common k (wordMap (w.take k) x)))]
    exact Real.sqrt_le_sqrt (remaining_le_distance common w x contained k)
  exact (mul_le_mul_of_nonneg_left root (abs_nonneg _)).trans step

/-- If the target of step `j` fixes the range of `common k` whenever `k ≤ j`, and every step `k`
meets the ledger for `common k` with coefficient `c` at its incoming state, the absolute signed
read change is at most `2 * c` times the root of twice the loss. -/
theorem signed_read_le_of_future_ledger (common : ℕ → Projection H) (w : List (Projection H))
    (e x : H) (c : ℝ)
    (contained : ∀ k j (hj : j < w.length), k ≤ j → ∀ y, w[j] (common k y) = common k y)
    (ledger : EachStep (fun k => LedgerStep (common k) e c) w x) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w x) :=
  (abs_read_le_readVariation e w x).trans
    (readVariation_le_of_future_ledger common w e x c contained ledger)

/-- If every target contains the common space and every step meets the ledger with coefficient
`c` at its incoming state, the absolute signed read change is at most `2 * c` times the root of
twice the loss. This is the second bound of `signed_read_le_of_ledger`, without `0 ≤ c`. -/
theorem signed_read_le_of_constant_ledger (common : Projection H) (w : List (Projection H))
    (e x : H) (c : ℝ) (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (ledger : EachStep (fun _ => LedgerStep common e c) w x) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w x) :=
  signed_read_le_of_future_ledger (fun _ => common) w e x c
    (fun _ j hj _ => contained w[j] (List.getElem_mem hj)) ledger

end Family

section Pairs

/-- `EachPair pair start w` says that every consecutive pair `(source, target)` of `start :: w`,
with `target` the step `k` of `w`, satisfies `pair k source target`. -/
def EachPair (pair : ℕ → Projection H → Projection H → Prop) :
    Projection H → List (Projection H) → Prop
  | _, [] => True
  | source, p :: w => pair 0 source p ∧ EachPair (fun k => pair (k + 1)) p w

/-- If the start fixes the input, the source and the target of every step `k` fix the range of
`common k`, and every step `k` has the static pair certificate for `common k` with read `e` and
coefficient `c`, then every step `k` meets the ledger for `common k` with read `e` and coefficient
`c` at its incoming state. -/
theorem future_ledger_of_pairs (start : Projection H) (common : ℕ → Projection H)
    (w : List (Projection H)) (e x : H) (c : ℝ) (initial : start x = x)
    (pairs : EachPair (fun k source target => (∀ y, source (common k y) = common k y) ∧
      (∀ y, target (common k y) = common k y) ∧ PairCertificate source target (common k) e c)
      start w) :
    EachStep (fun k => LedgerStep (common k) e c) w x := by
  induction w generalizing start common x with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨⟨source_contained, target_contained, certificate⟩, rest⟩ := pairs
    refine ⟨?_, ih p (fun k => common (k + 1)) (p x) (p.idempotent x) rest⟩
    have source_fixed : start (x - common 0 x) = x - common 0 x := by
      rw [start.toLinearMap.map_sub, initial, source_contained]
    have orthogonal : common 0 (x - common 0 x) = 0 := by
      rw [(common 0).toLinearMap.map_sub, (common 0).idempotent, sub_self]
    have residual : (x - common 0 x) - p (x - common 0 x) = x - p x := by
      rw [p.toLinearMap.map_sub, target_contained]
      abel
    have bound := certificate (x - common 0 x) source_fixed orthogonal
    rw [residual] at bound
    exact bound

/-- If the start fixes the input, the target of step `j` fixes the range of `common k` whenever
`k ≤ j`, the source of every step `k` fixes the range of `common k`, and every step `k` has the
static pair certificate for `common k` with read `e` and coefficient `c`, the absolute signed read
change is at most `2 * c` times the root of twice the loss. -/
theorem signed_read_le_of_future_pairs (start : Projection H) (common : ℕ → Projection H)
    (w : List (Projection H)) (e x : H) (c : ℝ) (initial : start x = x)
    (contained : ∀ k j (hj : j < w.length), k ≤ j → ∀ y, w[j] (common k y) = common k y)
    (pairs : EachPair (fun k source target => (∀ y, source (common k y) = common k y) ∧
      PairCertificate source target (common k) e c) start w) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w x) := by
  apply signed_read_le_of_future_ledger common w e x c contained
  apply future_ledger_of_pairs start common w e x c initial
  clear initial
  induction w generalizing start common with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨⟨source_contained, certificate⟩, rest⟩ := pairs
    refine ⟨⟨source_contained, contained 0 0 (by simp) le_rfl, certificate⟩, ?_⟩
    exact ih p (fun k => common (k + 1))
      (fun k j hj le y => contained (k + 1) (j + 1) (by simpa using hj) (by omega) y)
      rest

end Pairs

section Segments

/-- `EachSegment seg ws x` says that every segment `u` of `ws` satisfies `seg u y` at its actual
incoming state `y`. -/
def EachSegment (seg : List (Projection H) → H → Prop) : List (List (Projection H)) → H → Prop
  | [], _ => True
  | u :: ws, x => seg u x ∧ EachSegment seg ws (wordMap u x)

/-- The sum over the segments of the root of twice the segment loss at its incoming state. -/
noncomputable def segmentRoots : List (List (Projection H)) → H → ℝ
  | [], _ => 0
  | u :: ws, x => Real.sqrt (2 * loss u x) + segmentRoots ws (wordMap u x)

private theorem loss_append (u v : List (Projection H)) (x : H) :
    loss (u ++ v) x = loss u x + loss v (wordMap u x) := by
  have whole := word_loss (u ++ v) x
  have first := word_loss u x
  have second := word_loss v (wordMap u x)
  rw [wordMap_append] at whole
  linarith

private theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
  have le : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    nlinarith only [sq_nonneg (a * d - c * b)]
  have a2 := add_nonneg (sq_nonneg a) (sq_nonneg c)
  have b2 := add_nonneg (sq_nonneg b) (sq_nonneg d)
  have rhs : (Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2)) ^ 2 =
      (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    rw [mul_pow, Real.sq_sqrt a2, Real.sq_sqrt b2]
  have l0 := add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)
  have r0 := mul_nonneg (Real.sqrt_nonneg (a ^ 2 + c ^ 2)) (Real.sqrt_nonneg (b ^ 2 + d ^ 2))
  nlinarith only [le, rhs, l0, r0]

/-- If every segment has absolute signed read change at most `2 * c` times the root of twice its
loss at its incoming state, the absolute signed read change of the concatenated word is at most
`2 * c` times the sum of those roots. -/
theorem signed_read_le_of_segments (ws : List (List (Projection H))) (e x : H) (c : ℝ)
    (segments : EachSegment (fun u y =>
      |⟪e, wordMap u y - y⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss u y)) ws x) :
    |⟪e, wordMap ws.flatten x - x⟫_ℝ| ≤ 2 * c * segmentRoots ws x := by
  induction ws generalizing x with
  | nil => simp [segmentRoots]
  | cons u ws ih =>
    obtain ⟨first, rest⟩ := segments
    have tail := ih (wordMap u x) rest
    have split : ⟪e, wordMap (u :: ws).flatten x - x⟫_ℝ =
        ⟪e, wordMap ws.flatten (wordMap u x) - wordMap u x⟫_ℝ + ⟪e, wordMap u x - x⟫_ℝ := by
      rw [List.flatten_cons, wordMap_append, ← inner_add_right, sub_add_sub_cancel]
    rw [split]
    change _ ≤ 2 * c * (Real.sqrt (2 * loss u x) + segmentRoots ws (wordMap u x))
    linarith [abs_add_le ⟪e, wordMap ws.flatten (wordMap u x) - wordMap u x⟫_ℝ
      ⟪e, wordMap u x - x⟫_ℝ]

/-- The sum over `J` segments of the roots of twice their losses is at most `√J` times the root
of twice the loss of the concatenated word. -/
theorem segmentRoots_le (ws : List (List (Projection H))) (x : H) :
    segmentRoots ws x ≤ Real.sqrt ws.length * Real.sqrt (2 * loss ws.flatten x) := by
  induction ws generalizing x with
  | nil => simp [segmentRoots]
  | cons u ws ih =>
    have tail := ih (wordMap u x)
    have first := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative u x)
    have rest := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (loss_nonnegative ws.flatten (wordMap u x))
    have main := combine zero_le_one (Real.sqrt_nonneg (2 * loss u x))
      (Real.sqrt_nonneg (ws.length : ℝ)) (Real.sqrt_nonneg (2 * loss ws.flatten (wordMap u x)))
    rw [one_pow, Real.sq_sqrt first, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt rest,
      one_mul] at main
    have length : ((u :: ws).length : ℝ) = 1 + ws.length := by
      rw [List.length_cons, Nat.cast_succ, add_comm]
    have energy : 2 * loss (u :: ws).flatten x =
        2 * loss u x + 2 * loss ws.flatten (wordMap u x) := by
      rw [List.flatten_cons, loss_append]
      ring
    change Real.sqrt (2 * loss u x) + segmentRoots ws (wordMap u x) ≤ _
    rw [length, energy]
    linarith

/-- If `0 ≤ c` and every segment `u`, at its incoming state, has a family `common` such that the
target of step `j` of `u` fixes the range of `common k` whenever `k ≤ j` and every step `k` of
`u` meets the ledger for `common k` with coefficient `c`, then the absolute signed read change of
the concatenated word is at most `2 * c` times the sum of the segment roots, which is at most
`2 * c * √J` times the root of twice the loss for `J` segments. -/
theorem signed_read_le_of_future_segments (ws : List (List (Projection H))) (e x : H) (c : ℝ)
    (nonneg : 0 ≤ c)
    (segments : EachSegment (fun u y => ∃ common : ℕ → Projection H,
      (∀ k j (hj : j < u.length), k ≤ j → ∀ z, u[j] (common k z) = common k z) ∧
        EachStep (fun k => LedgerStep (common k) e c) u y) ws x) :
    |⟪e, wordMap ws.flatten x - x⟫_ℝ| ≤ 2 * c * segmentRoots ws x ∧
      2 * c * segmentRoots ws x ≤
        2 * c * Real.sqrt ws.length * Real.sqrt (2 * loss ws.flatten x) := by
  refine ⟨signed_read_le_of_segments ws e x c ?_, ?_⟩
  · clear nonneg
    induction ws generalizing x with
    | nil => trivial
    | cons u ws ih =>
      obtain ⟨⟨common, contained, ledger⟩, rest⟩ := segments
      exact ⟨signed_read_le_of_future_ledger common u e x c contained ledger, ih _ rest⟩
  · rw [mul_assoc (2 * c)]
    exact mul_le_mul_of_nonneg_left (segmentRoots_le ws x) (by linarith)

end Segments

end Max.RemeshingProjectionFutureLedger

/-- info: 'Max.RemeshingProjectionFutureLedger.tail_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedger.tail_sum_le

/-- info: 'Max.RemeshingProjectionFutureLedger.signed_read_le_of_remaining' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedger.signed_read_le_of_remaining

/-- info: 'Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_ledger

/-- info: 'Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_pairs

/-- info: 'Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_segments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFutureLedger.signed_read_le_of_future_segments
