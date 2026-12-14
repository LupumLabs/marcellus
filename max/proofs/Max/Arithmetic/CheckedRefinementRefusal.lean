import Max.Arithmetic.CheckedRefinementVerdict

/-! Acceptance, rejection and arithmetic refusal through the extracted primal and adjoint
verdict loops. The equalities to the proof stages locate the first refusal or mismatch.
The instances include aligned, decoded witness words and a receipt with one moment, stated
with its original `i64` numerator and common `u32` denominator.

The one-patch examples use encodable unit or identity tables. At the same true or false
exact predicate, the checked arithmetic can refuse. The tree hub uses the edge lists and
reactions of `hub_adds_child_reactions_before_its_parent_reaction` in
`tests/whitney_patch_tree.rs`, with zero Gram and work tables because its field and covector
are zero. In seam order the two child reactions can overflow before the parent subtraction.
When their denominators agree the force is assembled and the hub's first balance column
rejects. -/

namespace Max.CheckedRefinementRefusal

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open EllipsoidCurlWordReplay
open CheckedRefinement CheckedRefinementWords CheckedRefinementAdjoint CheckedRefinementVerdict
open MaxWhitneyVerdictSource.patch_curl.chain.verdict (PrimalFailure AdjointFailure)
open EllipsoidCurlVerifiedChecks (Exact gcd_replay div_replay)
open WhitneyChainKernelEval (dotRun energyRun balanceRun)
open WhitneyChainKernelSoundness (entry dotValue energyValue checked_dot_sound)

set_option autoImplicit false

private theorem dot_replay (l : Slice Rational) (o s : Usize) (r : Slice Rational) :
    checked_dot l o s r = (dotRun l o s r).val := (dotRun l o s r).property.symm

private theorem energy_replay (t : Rational) (g f : Slice Rational) :
    energy_from t g f = (energyRun t g f).val := (energyRun t g f).property.symm

private theorem balance_replay (a w r : Rational) :
    balanced_column a w r = (balanceRun a w r).val := (balanceRun a w r).property.symm

private theorem add_replay (x y : Rational) : x.add y = (Exact.addRun x y).val :=
  (Exact.addRun x y).property.symm

private theorem sub_replay (x y : Rational) : x.sub y = (Exact.subRun x y).val :=
  (Exact.subRun x y).property.symm

private theorem mul_replay (x y : Rational) : x.mul y = (Exact.mulRun x y).val :=
  (Exact.mulRun x y).property.symm

private def pointRun (x t : Rational) : {v // v = x.strict_point t} := by
  refine' ⟨_, Eq.symm ?_⟩
  swap
  simp only [Rational.strict_point, mul_replay, strict_less, Rational.compare, Rational.align,
    gcd_replay, div_replay]
  rfl

private theorem point_replay (x t : Rational) : x.strict_point t = (pointRun x t).val :=
  (pointRun x t).property.symm

private def atMostRun (x t : Rational) : {v // v = x.at_most t} := by
  refine' ⟨_, Eq.symm ?_⟩
  swap
  simp only [Rational.at_most, Rational.compare, Rational.align, gcd_replay, div_replay]
  rfl

private theorem at_most_replay (x t : Rational) : x.at_most t = (atMostRun x t).val :=
  (atMostRun x t).property.symm

private def fromWordRun (n : I64) (d : U64) : {v // v = Rational.from_word n d} := by
  refine' ⟨_, Eq.symm ?_⟩
  swap
  simp only [Rational.from_word, Rational.reduce, gcd_replay, reduce_words, div_replay]
  rfl

private def wordIs (r : Result Rational) (w : Rational) : Bool :=
  match r with
  | ok v => v.numerator.val == w.numerator.val && v.denominator.val == w.denominator.val
  | _ => false

private theorem from_word_eq {n : I64} {d : U64} {w : Rational}
    (h : wordIs (fromWordRun n d).val w = true) : Rational.from_word n d = ok w := by
  rw [← (fromWordRun n d).property]
  revert h
  cases (fromWordRun n d).val with
  | ok v =>
    intro h
    simp only [wordIs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨vn, vd⟩ := v
    obtain ⟨wn, wd⟩ := w
    simp only at h
    rw [IScalar.eq_of_val_eq h.1, IScalar.eq_of_val_eq h.2]
  | fail _ => intro h; simp [wordIs] at h
  | div => intro h; simp [wordIs] at h

private def slice {α : Type} (xs : List α) (h : xs.length ≤ 16) : Slice α :=
  ⟨xs, by simp only [Usize.max]; scalar_tac⟩

private def word (n d : ℤ) (hn : IScalar.cMin .I128 ≤ n ∧ n ≤ IScalar.cMax .I128 := by decide)
    (hd : IScalar.cMin .I128 ≤ d ∧ d ≤ IScalar.cMax .I128 := by decide) : Rational :=
  ⟨IScalar.ofInt n hn, IScalar.ofInt d hd⟩

private def table (rows columns : ℕ) (xs : List Rational) (h : xs.length ≤ 16) : Table :=
  ⟨rows, columns, slice xs h⟩

/-- One patch on frame edge `0` with Gram `[g]`, work row `[w]`, no trace; moment `b`. -/
def unitPatch (g w b : Rational) : System where
  patches := [⟨[0], table 1 1 [w] (by simp), table 0 1 [] (by simp), table 1 1 [g] (by simp), []⟩]
  seams := []
  target := slice [b] (by simp)

/-- One patch on frame edges `0, 1` with the identity Gram, work row `[1, 1]`, no trace;
moment `b`. -/
def pairPatch (b : Rational) : System where
  patches := [⟨[0, 1], table 1 2 [word 1 1, word 1 1] (by simp), table 0 2 [] (by simp),
    table 2 2 [word 1 1, word 0 1, word 0 1, word 1 1] (by simp), []⟩]
  seams := []
  target := slice [b] (by simp)

private theorem one_patch_lookup {α : Type} {a b : α} {p : ℕ} (h : [a][p]? = some b) :
    p = 0 ∧ b = a := by
  rcases p with _ | p
  · simp at h; exact ⟨rfl, h.symm⟩
  · simp at h

theorem unitPatch_registered {g w b : Rational} (hg : Normal g) (hw : Normal w)
    (hb : MomentWord b) : Registered (unitPatch g w b) where
  patchCount := by simp [unitPatch]
  seamCount := by simp [unitPatch]
  seamEndpoints := by intro j seam hs; simp [unitPatch] at hs
  edges := by intro P hP; simp [unitPatch] at hP; subst hP; simp
  seamEdges := by intro j seam P Q hs; simp [unitPatch] at hs
  traceEdges := by
    intro p P hP
    obtain ⟨rfl, rfl⟩ := one_patch_lookup hP
    simp [unitPatch, lowerSeams, higherSeams]
  gram := by intro P hP; simp [unitPatch] at hP; subst hP; simp [table, slice, Slice.length]
  work := by intro P hP; simp [unitPatch] at hP; subst hP; simp [unitPatch, table, slice, Slice.length]
  trace := by intro P hP; simp [unitPatch] at hP; subst hP; simp [table, slice, Slice.length]
  normal := by
    intro P hP v hv
    simp [unitPatch] at hP; subst hP
    simp [table, slice] at hv
    rcases hv with rfl | rfl
    · exact hw
    · exact hg
  target := by
    obtain ⟨n, d, hd, hd', run⟩ := hb
    refine ⟨by simp [unitPatch, slice, Slice.length], d, hd, hd', ?_⟩
    intro v hv
    simp [unitPatch, slice] at hv
    subst hv
    exact ⟨n, run⟩

theorem unitPatch_full_coordinates (g w b : Rational) : FullCoordinates (unitPatch g w b) := by
  intro P hP
  simp [unitPatch] at hP
  subst hP
  simp [table]

private theorem word_normal (n d : ℤ) (hn) (hd) (h : decide (0 < d) = true)
    (g : Nat.gcd n.natAbs d.natAbs = 1) : Normal (word n d hn hd) := by
  refine ⟨?_, ?_⟩
  · simp only [word, IScalar.ofInt_val_eq]; simpa using h
  · simp only [word, IScalar.ofInt_val_eq]; exact g

theorem pairPatch_registered {b : Rational} (hb : MomentWord b) : Registered (pairPatch b) where
  patchCount := by simp [pairPatch]
  seamCount := by simp [pairPatch]
  seamEndpoints := by intro j seam hs; simp [pairPatch] at hs
  edges := by intro P hP; simp [pairPatch] at hP; subst hP; simp
  seamEdges := by intro j seam P Q hs; simp [pairPatch] at hs
  traceEdges := by
    intro p P hP
    obtain ⟨rfl, rfl⟩ := one_patch_lookup hP
    simp [pairPatch, lowerSeams, higherSeams]
  gram := by intro P hP; simp [pairPatch] at hP; subst hP; simp [table, slice, Slice.length]
  work := by intro P hP; simp [pairPatch] at hP; subst hP; simp [pairPatch, table, slice, Slice.length]
  trace := by intro P hP; simp [pairPatch] at hP; subst hP; simp [table, slice, Slice.length]
  normal := by
    intro P hP v hv
    simp [pairPatch] at hP; subst hP
    simp [table, slice] at hv
    have one : Normal (word 1 1) := word_normal 1 1 _ _ (by decide) (by decide)
    have zero : Normal (word 0 1) := word_normal 0 1 _ _ (by decide) (by decide)
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  target := by
    obtain ⟨n, d, hd, hd', run⟩ := hb
    refine ⟨by simp [pairPatch, slice, Slice.length], d, hd, hd', ?_⟩
    intro v hv
    simp [pairPatch, slice] at hv
    subst hv
    exact ⟨n, run⟩

theorem pairPatch_full_coordinates (b : Rational) : FullCoordinates (pairPatch b) := by
  intro P hP
  simp [pairPatch] at hP
  subst hP
  simp [table]

private def rawMoment (n : I64) (d : U64) : RawMoments := ⟨slice [n] (by simp), d⟩

private theorem rawMoment_encodes (n : I64) (d : U64) (w : Rational)
    (hd : 0 < d.val) (bound : d.val ≤ 2 ^ 32 - 1)
    (run : wordIs (fromWordRun n d).val w = true) :
    (rawMoment n d).Encodes (slice [w] (by simp)) := by
  refine ⟨hd, bound, rfl, ?_⟩
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  exact from_word_eq run

private theorem adjoint_accepts {r : Result (Option AdjointFailure)}
    (h : projectAdjoint r = ok (some true)) : r = ok none := by
  cases r with
  | fail | div => simp [project, projectAdjoint] at h
  | ok o =>
    cases o with
    | none => rfl
    | some failure => cases failure <;> simp [project, projectAdjoint, adjointCode] at h

private theorem adjoint_refuses {r : Result (Option AdjointFailure)}
    (h : projectAdjoint r = ok none) : r = ok (some .Arithmetic) := by
  cases r with
  | fail | div => simp [project, projectAdjoint] at h
  | ok o =>
    cases o with
    | none => simp [project, projectAdjoint, ret] at h
    | some failure =>
      cases failure <;> first | rfl | simp [project, projectAdjoint, adjointCode] at h

private theorem primal_refuses {r : Result (Option PrimalFailure)}
    (h : projectPrimal r = ok none) : r = ok (some .Arithmetic) := by
  cases r with
  | fail | div => simp [project, projectPrimal] at h
  | ok o =>
    cases o with
    | none => simp [project, projectPrimal, ret] at h
    | some failure =>
      cases failure <;> first | rfl | simp [project, projectPrimal, primalCode] at h

private theorem primal_replay {S : System} {raw : RawMoments} {fields : List (Slice Rational)}
    {budget : Rational} (hS : Registered S) (receipt : raw.Encodes S.target)
    (shape : primalShapes S fields = true) :
    projectPrimal (primalKernel S budget fields raw) = primalStages S budget fields := by
  simpa only [primalVerdict, shape, if_true] using
    (primalVerdict_eq (budget := budget) (fields := fields) hS receipt)

private theorem adjoint_replay {S : System} {raw : RawMoments} {fields : List (Slice Rational)}
    {budget : Rational} {y : Slice Rational} {reactions : List (Slice Rational)}
    (hS : Registered S) (receipt : raw.Encodes S.target) (shape : witnessShapes S fields y reactions = true) :
    projectAdjoint (adjointKernel S budget fields y reactions raw) = adjointStages S budget fields y reactions := by
  simpa only [adjointVerdict, shape, if_true] using
    (adjointVerdict_eq (budget := budget) (fields := fields) (y := y) (reactions := reactions) hS receipt)

private def patchLocation : Result (Option AdjointFailure) → Option (ℕ × ℕ)
  | ok (some (.PatchEquilibrium patch column)) => some (patch.val, column.val)
  | _ => none

private theorem patchLocation_eq {r : Result (Option AdjointFailure)} {p c : Usize}
    (h : patchLocation r = some (p.val, c.val)) : r = ok (some (.PatchEquilibrium p c)) := by
  match r, h with
  | ok (some (.PatchEquilibrium patch column)), h =>
    simp only [patchLocation, Option.some.injEq, Prod.mk.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2]

private def traceLocation : Result (Option PrimalFailure) → Option (ℕ × ℕ)
  | ok (some (.TraceMismatch seam edge)) => some (seam.val, edge.val)
  | _ => none

private theorem traceLocation_eq {r : Result (Option PrimalFailure)} {s e : Usize}
    (h : traceLocation r = some (s.val, e.val)) : r = ok (some (.TraceMismatch s e)) := by
  match r, h with
  | ok (some (.TraceMismatch seam edge)), h =>
    simp only [traceLocation, Option.some.injEq, Prod.mk.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2]

/-- The extracted adjoint kernel on field `[u]`, covector `[y]` and no reactions. -/
private def unitKernel (g w b budget u y : Rational) (raw : RawMoments) :
    Result (Option AdjointFailure) :=
  adjointKernel (unitPatch g w b) budget [slice [u] (by simp)] (slice [y] (by simp)) [] raw

private theorem workRow_eta (S : System) (fields : List (Slice Rational)) :
    workRow S fields = fun row =>
      bindC (carryC (fun total (b : Patch × Slice Rational) =>
        bindC (rowAction b.1.work row b.2) fun w => total.add w) Rational.ZERO
          (S.patches.zip fields)) fun total =>
      bindC (lookupC S.target.val row) fun m => liftC (total.same m) := rfl

private theorem patchStage_eta (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) :
    patchStage S fields y reactions = fun p =>
      bindC (lookupC S.patches p) fun P =>
      bindC (lookupC fields p) fun u =>
      bindC (forceVector S reactions p P) fun force =>
      equilibrium P u y force := rfl

private theorem columnCheck_eta (P : Patch) (u y force : Slice Rational) :
    columnCheck P u y force = fun c =>
      bindC (rowAction P.gram c u) fun action =>
      bindC (columnAction P.work c y) fun work =>
      bindC (columnAction P.trace c force) fun reaction =>
      balanced_column action work reaction := rfl

private def outcome (r : Checked Bool) : Option (Option Bool) :=
  match r with
  | ok o => some o
  | _ => none

private theorem outcome_eq {r : Checked Bool} {o : Option Bool} (h : outcome r = some o) :
    r = ok o := by
  match r, h with
  | ok _, h => simp only [outcome, Option.some.injEq] at h; rw [h]

private theorem wire_of (n : I64) (d : U64) {w : Rational} (hd : 0 < d.val)
    (h : wordIs (fromWordRun n d).val w = true) : WireWord w := ⟨n, d, hd, from_word_eq h⟩

private theorem moment_of (n : I64) (d : U64) {w : Rational} (hd : 0 < d.val)
    (hd' : d.val ≤ 2 ^ 32 - 1) (h : wordIs (fromWordRun n d).val w = true) : MomentWord w :=
  ⟨n, d, hd, hd', from_word_eq h⟩

private theorem budget_of (n : I64) (d : U64) {w : Rational} (hn : 0 ≤ n.val)
    (hn' : n.val ≤ 2 ^ 32 - 1) (hd : 0 < d.val) (hd' : d.val ≤ 2 ^ 32 - 1)
    (h : wordIs (fromWordRun n d).val w = true) : BudgetWord w :=
  ⟨n, d, hn, hn', hd, hd', from_word_eq h⟩

private theorem unit_decoded {u y budget : Rational} (hu : WireWord u) (hy : WireWord y)
    (hb : BudgetWord budget) :
    Decoded [slice [u] (by simp)] (slice [y] (by simp)) [] budget where
  fields := by intro f hf v hv; simp [slice] at hf; subst hf; simp at hv; subst hv; exact hu
  covector := by intro v hv; simp [slice] at hv; subst hv; exact hy
  reactions := by intro r hr; simp at hr
  budget := hb

/-- The exact premises on `unitPatch`: one equilibrium row and the strict inequality. -/
theorem unitPatch_excludes {g w b budget u y : Rational}
    (eq : value g * value u = value w * value y)
    (st : value budget * (value u * (value g * value u)) < (value b * value y) ^ 2) :
    Excludes (unitPatch g w b) budget [slice [u] (by simp)] (slice [y] (by simp)) [] where
  balance := by
    intro p P v hP hv c hc
    obtain ⟨rfl, rfl⟩ := one_patch_lookup hP
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    have c0 : c = 0 := by simp [slice, Slice.length] at hc; omega
    subst c0
    simp [ColumnBalances, dotValue, entry, Table.row, table, slice, Slice.length, eq]
  strict := by
    simpa [energyExact, energyValue, dotValue, entry, unitPatch, table, slice, Slice.length]
      using st

/-! ### Reading exact values off the checked stages -/

private theorem returns_value {r : Checked Rational} {n d : ℤ} (h : returns r n d = true) :
    ∃ e, r = ok (some e) ∧ value e = (n : ℚ) / d := by
  match r, h with
  | ok (some e), h =>
    simp only [returns, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e, rfl, by simp only [value, h.1, h.2]⟩

/-- A returned energy word gives `energyExact` (`totalEnergy_refines`). -/
private theorem energy_of {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (shape : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) {n d : ℤ}
    (h : returns (totalEnergy S fields) n d = true) : energyExact S fields = (n : ℚ) / d := by
  obtain ⟨e, run, val⟩ := returns_value h
  rw [← (totalEnergy_refines hS.shaped shape e run).2, val]

/-- A returned pairing word gives the exact pairing (`checked_dot_sound`). -/
private theorem pairing_of {S : System} {y : Slice Rational} (len : y.length ≤ S.target.length)
    {n d : ℤ} (h : returns (checked_dot S.target 0#usize 1#usize y) n d = true) :
    dotValue S.target 0 1 y = (n : ℚ) / d := by
  obtain ⟨e, run, val⟩ := returns_value h
  have addresses : ∀ i < y.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < S.target.length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  rw [← val]
  exact ((checked_dot_sound S.target 0#usize 1#usize y addresses run).2).symm

private def refusedSlice (r : Checked (Slice Rational)) : Bool :=
  match r with
  | ok none => true
  | _ => false

private theorem refusedSlice_eq {r : Checked (Slice Rational)} (h : refusedSlice r = true) :
    r = ok none := by
  match r, h with
  | ok none, _ => rfl

/-- The words of a returned force vector. -/
private def forceWords (r : Checked (Slice Rational)) : Option (List (ℤ × ℤ)) :=
  match r with
  | ok (some f) => some (f.val.map fun w => (w.numerator.val, w.denominator.val))
  | _ => none

local macro "stage" : tactic =>
  `(tactic| (simp only [adjointStages, adjointTail, primalStages, primalShapes,
      workStage, primalTail, workRow_eta, patchStage_eta, columnCheck_eta, patchStage,
      columnCheck, equilibria, equilibrium,
      traceAgreement, traceAt, totalEnergy, rowAction, columnAction, forceVector, forceAt,
      reactionSum, reactionAt, lowerSeams, higherSeams, dot_replay, energy_replay, balance_replay,
      add_replay, sub_replay,
      mul_replay, point_replay, at_most_replay]; decide +kernel))

/-! ### One-patch instances -/

private abbrev big : ℤ := 9223372036854775807

private theorem one_registered (w b : Rational) (hw : Normal w) (hb : MomentWord b) :
    Registered (unitPatch (word 1 1) w b) :=
  unitPatch_registered (word_normal _ _ _ _ (by decide) (by decide)) hw hb

/-- `1/2 * 1 < 1 ^ 2` with Gram, work, field, covector and moment all `1`: registered, decoded,
shapes true, `Excludes` true, equilibrium and tail accept, and the kernel accepts. -/
theorem accepts_small :
    Registered (unitPatch (word 1 1) (word 1 1) (word 1 1)) ∧
      Decoded [slice [word 1 1] (by simp)] (slice [word 1 1] (by simp)) [] (word 1 2) ∧
      witnessShapes (unitPatch (word 1 1) (word 1 1) (word 1 1)) [slice [word 1 1] (by simp)]
        (slice [word 1 1] (by simp)) [] = true ∧
      Excludes (unitPatch (word 1 1) (word 1 1) (word 1 1)) (word 1 2)
        [slice [word 1 1] (by simp)] (slice [word 1 1] (by simp)) [] ∧
      outcome (equilibria (unitPatch (word 1 1) (word 1 1) (word 1 1))
        [slice [word 1 1] (by simp)] (slice [word 1 1] (by simp)) []) = some (some true) ∧
      outcome (adjointTail (unitPatch (word 1 1) (word 1 1) (word 1 1)) (word 1 2)
        [slice [word 1 1] (by simp)] (slice [word 1 1] (by simp))) = some (some true) ∧
      unitKernel (word 1 1) (word 1 1) (word 1 1) (word 1 2) (word 1 1) (word 1 1)
        (rawMoment 1#i64 1#u64) = ok none := by
  have hS : Registered (unitPatch (word 1 1) (word 1 1) (word 1 1)) :=
    one_registered _ _ (word_normal _ _ _ _ (by decide) (by decide))
    (moment_of 1#i64 1#u64 (w := word 1 1) (by decide) (by decide) (by decide +kernel))
  refine ⟨hS,
    unit_decoded (wire_of 1#i64 1#u64 (by decide) (by decide +kernel))
      (wire_of 1#i64 1#u64 (by decide) (by decide +kernel))
      (budget_of 1#i64 2#u64 (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel)), by decide +kernel,
    unitPatch_excludes (by decide +kernel) (by decide +kernel), by stage, by stage, ?_⟩
  apply adjoint_accepts
  unfold unitKernel
  rw [adjoint_replay hS (rawMoment_encodes 1#i64 1#u64 (word 1 1)
    (by decide) (by decide) (by decide +kernel))]
  · apply outcome_eq
    stage
  · decide +kernel

/-- R8. A true exclusion is refused. Field, covector and moment are `2^63 - 1`: registered,
decoded, shapes true, `Excludes` true. Equilibrium accepts and the tail refuses: the pairing
word is `(2^63 - 1)^2` and `mul` refuses to square it in `strict_point`. -/
theorem true_exclusion_refused :
    Registered (unitPatch (word 1 1) (word 1 1) (word big 1)) ∧
      Decoded [slice [word big 1] (by simp)] (slice [word big 1] (by simp)) [] (word 1 1) ∧
      witnessShapes (unitPatch (word 1 1) (word 1 1) (word big 1)) [slice [word big 1] (by simp)]
        (slice [word big 1] (by simp)) [] = true ∧
      Excludes (unitPatch (word 1 1) (word 1 1) (word big 1)) (word 1 1)
        [slice [word big 1] (by simp)] (slice [word big 1] (by simp)) [] ∧
      outcome (equilibria (unitPatch (word 1 1) (word 1 1) (word big 1))
        [slice [word big 1] (by simp)] (slice [word big 1] (by simp)) []) = some (some true) ∧
      outcome (adjointTail (unitPatch (word 1 1) (word 1 1) (word big 1)) (word 1 1)
        [slice [word big 1] (by simp)] (slice [word big 1] (by simp))) = some none ∧
      returns (checked_dot (slice [word big 1] (by simp)) 0#usize 1#usize
        (slice [word big 1] (by simp))) 85070591730234615847396907784232501249 1 = true ∧
      Rational.mul (word 85070591730234615847396907784232501249 1)
        (word 85070591730234615847396907784232501249 1) = ok none ∧
      unitKernel (word 1 1) (word 1 1) (word big 1) (word 1 1) (word big 1) (word big 1)
        (rawMoment 9223372036854775807#i64 1#u64) = ok (some .Arithmetic) := by
  have hS : Registered (unitPatch (word 1 1) (word 1 1) (word big 1)) :=
    one_registered _ _ (word_normal _ _ _ _ (by decide) (by decide))
    (moment_of 9223372036854775807#i64 1#u64 (w := word big 1)
      (by decide) (by decide) (by decide +kernel))
  refine ⟨hS,
    unit_decoded (wire_of 9223372036854775807#i64 1#u64 (by decide) (by decide +kernel))
      (wire_of 9223372036854775807#i64 1#u64 (by decide) (by decide +kernel))
      (budget_of 1#i64 1#u64 (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel)), by decide +kernel,
    unitPatch_excludes (by decide +kernel) (by decide +kernel), by stage, by stage,
    by rw [dot_replay]; decide +kernel, mul_refused (by decide +kernel), ?_⟩
  apply adjoint_refuses
  unfold unitKernel
  rw [adjoint_replay hS (rawMoment_encodes 9223372036854775807#i64 1#u64 (word big 1)
    (by decide) (by decide) (by decide +kernel))]
  · apply outcome_eq
    stage
  · decide +kernel

/-- `2^32` and `2^32 - 1`. -/
private abbrev p32 : ℤ := 4294967296
private abbrev m32 : ℤ := 4294967295

private def falseSystem : System := unitPatch (word 1 1) (word 1 1) (word 1 m32)
private def falseFields : List (Slice Rational) := [slice [word 1 p32] (by simp)]
private def falseCovector : Slice Rational := slice [word 1 p32] (by simp)

/-- R8. A false exclusion claim is refused rather than rejected. The moment `1/(2^32 - 1)` has
a `u32` denominator and the decoded covector and field are `1/2^32`: registered, decoded, shapes
true, and `Excludes` false (energy `1/2^64`, pairing `1/((2^32 - 1) 2^32)`). Equilibrium accepts
and the tail refuses: `mul` refuses to square the pairing word. -/
theorem false_exclusion_refused :
    Registered falseSystem ∧ Decoded falseFields falseCovector [] (word 1 1) ∧
      witnessShapes falseSystem falseFields falseCovector [] = true ∧
      ¬ Excludes falseSystem (word 1 1) falseFields falseCovector [] ∧
      outcome (equilibria falseSystem falseFields falseCovector []) = some (some true) ∧
      outcome (adjointTail falseSystem (word 1 1) falseFields falseCovector) = some none ∧
      returns (checked_dot falseSystem.target 0#usize 1#usize falseCovector)
        1 18446744069414584320 = true ∧
      Rational.mul (word 1 18446744069414584320) (word 1 18446744069414584320) = ok none ∧
      adjointKernel falseSystem (word 1 1) falseFields falseCovector []
        (rawMoment 1#i64 4294967295#u64) = ok (some .Arithmetic) := by
  have hS : Registered falseSystem := one_registered _ _
    (word_normal _ _ _ _ (by decide) (by decide))
    (moment_of 1#i64 4294967295#u64 (by decide) (by decide) (by decide +kernel))
  have run : returns (totalEnergy falseSystem falseFields) 1 18446744073709551616 = true := by
    simp only [falseSystem, falseFields, unitPatch, totalEnergy, energy_replay]
    decide +kernel
  have energy : energyExact falseSystem falseFields = (1 : ℤ) / (18446744073709551616 : ℤ) :=
    energy_of hS (by decide +kernel) run
  have pairing : dotValue falseSystem.target 0 1 falseCovector =
      (1 : ℤ) / (18446744069414584320 : ℤ) :=
    pairing_of (by decide +kernel) (by rw [dot_replay]; decide +kernel)
  refine ⟨hS, unit_decoded (wire_of 1#i64 4294967296#u64 (by decide) (by decide +kernel))
      (wire_of 1#i64 4294967296#u64 (by decide) (by decide +kernel))
      (budget_of 1#i64 1#u64 (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel)), by decide +kernel, fun h => ?_, by stage, by stage,
    by rw [dot_replay]; decide +kernel, mul_refused (by decide +kernel), ?_⟩
  · have st := h.strict
    rw [energy, pairing] at st
    have : value (word 1 1) = 1 := by decide +kernel
    rw [this] at st
    norm_num at st
  · apply adjoint_refuses
    rw [adjoint_replay hS (rawMoment_encodes 1#i64 4294967295#u64 (word 1 m32)
      (by decide) (by decide) (by decide +kernel))]
    · apply outcome_eq
      stage
    · decide +kernel

/-- `2^62 + 1`, `2^62`. -/
private abbrev q62 : ℤ := 4611686018427387905
private abbrev p62 : ℤ := 4611686018427387904

/-- The two decoded field words `(2^62 + 1)/2^62` and `-1/2^62`. -/
private def pairField : Slice Rational := slice [word q62 p62, word (-1) p62] (by simp)

private def pairSystem : System := pairPatch (word 1 1)

private theorem pair_registered : Registered pairSystem :=
  pairPatch_registered (moment_of 1#i64 1#u64 (by decide) (by decide) (by decide +kernel))

private theorem pair_wire : ∀ u ∈ [pairField], ∀ w ∈ u.val, WireWord w := by
  intro u hu v hv
  simp only [List.mem_singleton] at hu
  subst hu
  simp only [pairField, slice, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact wire_of 4611686018427387905#i64 4611686018427387904#u64 (by decide) (by decide +kernel)
  · exact wire_of (-1)#i64 4611686018427387904#u64 (by decide) (by decide +kernel)

/-- The exact energy of `pairField`, from its checked energy word. -/
private theorem pair_energy : energyExact pairSystem [pairField] =
    (10633823966279326987842142500670144513 : ℤ) /
      (10633823966279326983230456482242756608 : ℤ) :=
  energy_of pair_registered (by decide +kernel) (by
    simp only [pairSystem, pairPatch, totalEnergy, energy_replay]
    decide +kernel)

private theorem pair_raw : (rawMoment 1#i64 1#u64).Encodes pairSystem.target :=
  rawMoment_encodes 1#i64 1#u64 (word 1 1) (by decide) (by decide) (by decide +kernel)

/-- Seam agreement and work for `pairField`, from the accepting run at budget `2`. -/
private theorem pair_premises :
    (∀ j, SeamAgrees pairSystem [pairField] j) ∧
      ∀ row < pairSystem.target.length, WorkMatches pairSystem [pairField] row := by
  have accept : primalVerdict pairSystem (word 2 1) [pairField] (rawMoment 1#i64 1#u64) =
      ok (some true) := by
    rw [primalVerdict_eq pair_registered pair_raw]
    apply outcome_eq
    simp only [pairSystem]
    stage
  have admits := primalVerdict_sound pair_registered pair_raw pair_wire
    (budget_of 2#i64 1#u64 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)) accept
  exact ⟨admits.trace, admits.work⟩

/-- R8. A true admission is refused. Registered, decoded field and budget `18/17`, shapes true,
and `Admits` true at `18/17` (energy `(2^123 + 2^62 + 1)/2^123`). The trace and work stages
accept and the tail refuses: `at_most` refuses on the energy word against `18/17`, since
aligning `2^123` with `17` needs `17 * 2^123`, out of range. -/
theorem true_admission_refused :
    Registered pairSystem ∧ (∀ u ∈ [pairField], ∀ w ∈ u.val, WireWord w) ∧
      BudgetWord (word 18 17) ∧ primalShapes pairSystem [pairField] = true ∧
      Admits pairSystem (word 18 17) [pairField] ∧
      outcome (traceAgreement pairSystem [pairField]) = some (some true) ∧
      outcome (workStage pairSystem [pairField]) = some (some true) ∧
      outcome (primalTail pairSystem (word 18 17) [pairField]) = some none ∧
      outcome ((word 10633823966279326987842142500670144513
        10633823966279326983230456482242756608).at_most (word 18 17)) = some none ∧
      primalKernel pairSystem (word 18 17) [pairField] (rawMoment 1#i64 1#u64) =
        ok (some .Arithmetic) := by
  obtain ⟨trace, work⟩ := pair_premises
  refine ⟨pair_registered, pair_wire,
    budget_of 18#i64 17#u64 (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
    by decide +kernel, ⟨trace, work, ?_⟩, by simp only [pairSystem]; stage,
    by simp only [pairSystem]; stage, by simp only [pairSystem]; stage,
    by rw [at_most_replay]; decide +kernel, ?_⟩
  · rw [pair_energy, show value (word 18 17) = (18 : ℚ) / 17 by decide +kernel]
    norm_num
  · apply primal_refuses
    rw [primal_replay pair_registered pair_raw]
    · apply outcome_eq
      simp only [pairSystem]
      stage
    · decide +kernel

/-- A false admission claim is refused rather than rejected. The same field with budget `16/17`:
registered, decoded, shapes true, and `Admits` false (the energy exceeds `16/17`). The trace and
work stages accept and the tail refuses, since aligning `2^123` with `17` leaves the range. So a
false premise can still produce an arithmetic refusal. -/
theorem inadmissible_refused :
    Registered pairSystem ∧ (∀ u ∈ [pairField], ∀ w ∈ u.val, WireWord w) ∧
      BudgetWord (word 16 17) ∧ primalShapes pairSystem [pairField] = true ∧
      ¬ Admits pairSystem (word 16 17) [pairField] ∧
      outcome (traceAgreement pairSystem [pairField]) = some (some true) ∧
      outcome (workStage pairSystem [pairField]) = some (some true) ∧
      outcome (primalTail pairSystem (word 16 17) [pairField]) = some none ∧
      primalKernel pairSystem (word 16 17) [pairField] (rawMoment 1#i64 1#u64) =
        ok (some .Arithmetic) := by
  refine ⟨pair_registered, pair_wire,
    budget_of 16#i64 17#u64 (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
    by decide +kernel, fun h => ?_, by simp only [pairSystem]; stage,
    by simp only [pairSystem]; stage, by simp only [pairSystem]; stage,
    ?_⟩
  · have e := h.budget
    rw [pair_energy, show value (word 16 17) = (16 : ℚ) / 17 by decide +kernel] at e
    norm_num at e
  · apply primal_refuses
    rw [primal_replay pair_registered pair_raw]
    · apply outcome_eq
      simp only [pairSystem]
      stage
    · decide +kernel

/-! ### The hub of `tests/whitney_patch_tree.rs`

`hub_adds_child_reactions_before_its_parent_reaction` admits five patches over the chain
fixture with owners `[4, 0, 1, 2, 3]` and parents `[0, 1, 1, 0]`. Transcribed by inspection,
not bound to a Lean fixture module: the patch frames `[0, 1, 2]`, `[0, 2, 3]`, `[0, 3, 6]`,
`[0, 7]`, `[0, 1, 4, 5]` (the selected edges of target cells `1, 2, 3, 4, 0`), the seam edges
`[0, 2]`, `[0, 3]`, `[0]`, `[0, 1]` (asserted by the test), the trace edges and 0/1 trace
selections they determine, the moment `1/320`, the budget `BELOW_MINIMUM = 65346/3279827360`,
the zero fields and covector, and the reaction words. The test's Gram and work tables come from
the fixture geometry and are not transcribed: the instance uses zero words of the registered
shapes. Every Gram and work product meets the zero field or covector, where `mul` returns
`ZERO` from its zero shortcut whatever the table word; this independence is by inspection and
is not proved here. -/

private abbrev u64max : ℤ := 18446744073709551615
private abbrev u64max1 : ℤ := 18446744073709551614

private def z : Rational := word 0 1
private def o : Rational := word 1 1

private def zeros (n : ℕ) : List Rational := List.replicate n z

private def hubP0 : Patch :=
  ⟨[0, 1, 2], table 1 3 (zeros 3) (by simp [zeros]),
    table 3 3 [o, z, z, z, o, z, z, z, o] (by simp), table 3 3 (zeros 9) (by simp [zeros]),
    [0, 1, 2]⟩

/-- The hub, patch `1`. -/
private def hubP1 : Patch :=
  ⟨[0, 2, 3], table 1 3 (zeros 3) (by simp [zeros]),
    table 3 3 [o, z, z, z, o, z, z, z, o] (by simp), table 3 3 (zeros 9) (by simp [zeros]),
    [0, 2, 3]⟩

private def hubP2 : Patch :=
  ⟨[0, 3, 6], table 1 3 (zeros 3) (by simp [zeros]), table 2 3 [o, z, z, z, o, z] (by simp),
    table 3 3 (zeros 9) (by simp [zeros]), [0, 3]⟩

private def hubP3 : Patch :=
  ⟨[0, 7], table 1 2 (zeros 2) (by simp [zeros]), table 1 2 [o, z] (by simp),
    table 2 2 (zeros 4) (by simp [zeros]), [0]⟩

private def hubP4 : Patch :=
  ⟨[0, 1, 4, 5], table 1 4 (zeros 4) (by simp [zeros]),
    table 2 4 [o, z, z, z, z, o, z, z] (by simp), table 4 4 (zeros 16) (by simp [zeros]),
    [0, 1]⟩

private def hubPatches : List Patch := [hubP0, hubP1, hubP2, hubP3, hubP4]

private def hubSeams : List Seam :=
  [⟨0, 1, [0, 2]⟩, ⟨1, 2, [0, 3]⟩, ⟨1, 3, [0]⟩, ⟨0, 4, [0, 1]⟩]

/-- The hub system: patch `1` is the hub, with parent seam `0` and child seams `1, 2`. -/
def hub : System where
  patches := hubPatches
  seams := hubSeams
  target := slice [word 1 320] (by simp)

private def hubU1 : Slice Rational := slice (zeros 3) (by simp [zeros])

private def hubFields : List (Slice Rational) :=
  [slice (zeros 3) (by simp [zeros]), hubU1, slice (zeros 3) (by simp [zeros]),
    slice (zeros 2) (by simp [zeros]), slice (zeros 4) (by simp [zeros])]

private def hubCovector : Slice Rational := slice [z] (by simp)

private def hubBudget : Rational := word 32673 1639913680

/-- The test's reactions: `small, zero`; `small, zero`; `smaller`; `negative, zero`, with
`small = 1/(2^64 - 1)`, `smaller = 1/(2^64 - 2)`, `negative = -1/(2^64 - 1)`. -/
private def hubReactions : List (Slice Rational) :=
  [slice [word 1 u64max, z] (by simp), slice [word 1 u64max, z] (by simp),
    slice [word 1 u64max1] (by simp), slice [word (-1) u64max, z] (by simp)]

/-- The test's `equal` reactions: the second child word is `small` as well. -/
private def hubEqual : List (Slice Rational) :=
  [slice [word 1 u64max, z] (by simp), slice [word 1 u64max, z] (by simp),
    slice [word 1 u64max] (by simp), slice [word (-1) u64max, z] (by simp)]

private theorem lookup5 {α : Type} {a b c d e x : α} {p : ℕ} (h : [a, b, c, d, e][p]? = some x) :
    (p = 0 ∧ x = a) ∨ (p = 1 ∧ x = b) ∨ (p = 2 ∧ x = c) ∨ (p = 3 ∧ x = d) ∨ (p = 4 ∧ x = e) := by
  rcases p with _ | _ | _ | _ | _ | p <;> simp_all

private theorem lookup4 {α : Type} {a b c d x : α} {p : ℕ} (h : [a, b, c, d][p]? = some x) :
    (p = 0 ∧ x = a) ∨ (p = 1 ∧ x = b) ∨ (p = 2 ∧ x = c) ∨ (p = 3 ∧ x = d) := by
  rcases p with _ | _ | _ | _ | p <;> simp_all

private theorem z_normal : Normal z := word_normal 0 1 _ _ (by decide) (by decide)
private theorem o_normal : Normal o := word_normal 1 1 _ _ (by decide) (by decide)

/-- The hub uses registered seam, trace and table words. -/
theorem hub_registered : Registered hub where
  patchCount := by decide
  seamCount := by decide
  seamEndpoints := by
    intro j seam hs
    rcases lookup4 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  edges := by
    intro P hP
    simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> decide
  seamEdges := by
    intro j seam P Q hs hP hQ
    rcases lookup4 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hub, hubSeams, hubPatches] at hP hQ <;> subst P <;> subst Q <;> decide
  traceEdges := by
    intro p P hP
    rcases lookup5 hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  gram := by
    intro P hP
    simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;>
      simp [hubP0, hubP1, hubP2, hubP3, hubP4, table, slice, Slice.length, zeros]
  work := by
    intro P hP
    simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;>
      simp [hub, hubP0, hubP1, hubP2, hubP3, hubP4, table, slice, Slice.length, zeros]
  trace := by
    intro P hP
    simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> decide
  normal := by
    intro P hP w hw
    have oz : w = o ∨ w = z := by
      simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl <;>
        simp [hubP0, hubP1, hubP2, hubP3, hubP4, table, slice, zeros] at hw <;> tauto
    rcases oz with rfl | rfl
    · exact o_normal
    · exact z_normal
  target := by
    refine ⟨by decide, 320#u64, by decide, by decide, ?_⟩
    intro w hw
    simp only [hub, slice, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ⟨1#i64, from_word_eq (by decide +kernel)⟩

theorem hub_full_coordinates : FullCoordinates hub := by
  intro P hP
  simp only [hub, hubPatches, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem z_wire : WireWord z := wire_of 0#i64 1#u64 (by decide) (by decide +kernel)

private theorem small_wire : WireWord (word 1 u64max) :=
  wire_of 1#i64 18446744073709551615#u64 (by decide) (by decide +kernel)

private theorem negative_wire : WireWord (word (-1) u64max) :=
  wire_of (-1)#i64 18446744073709551615#u64 (by decide) (by decide +kernel)

private theorem smaller_wire : WireWord (word 1 u64max1) :=
  wire_of 1#i64 18446744073709551614#u64 (by decide) (by decide +kernel)

private theorem hub_decoded (rs : List (Slice Rational))
    (hr : ∀ r ∈ rs, ∀ w ∈ r.val, WireWord w) : Decoded hubFields hubCovector rs hubBudget where
  fields := by
    intro u hu w hw
    simp only [hubFields, hubU1, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [slice, zeros] at hw <;> subst hw <;>
      exact z_wire
  covector := by
    intro w hw
    simp only [hubCovector, slice, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact z_wire
  reactions := hr
  budget := budget_of 65346#i64 3279827360#u64 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- With the zero field and covector the exclusion is false for every reaction list: energy
and pairing are both `0`, so `budget * energy < pairing ^ 2` fails. -/
private theorem hub_not_excludes (rs : List (Slice Rational)) :
    ¬ Excludes hub hubBudget hubFields hubCovector rs := by
  have energy : energyExact hub hubFields = (0 : ℤ) / (1 : ℤ) :=
    energy_of hub_registered (by decide +kernel) (by
      simp only [hub, hubPatches, totalEnergy, energy_replay]
      decide +kernel)
  have pairing : dotValue hub.target 0 1 hubCovector = (0 : ℤ) / (1 : ℤ) :=
    pairing_of (by decide +kernel) (by rw [dot_replay]; decide +kernel)
  intro h
  have st := h.strict
  rw [energy, pairing] at st
  norm_num at st

/-- Mirrors the first assertion of `hub_adds_child_reactions_before_its_parent_reaction`
(`ArithmeticOutOfRange`). Registered, decoded, shapes true, `Excludes` false. The root's patch
stage accepts and the hub's force vector refuses, producing a typed arithmetic failure.
The child words `1/(2^64 - 1)` and `1/(2^64 - 2)` refuse when summed, while subtracting the
parent word `1/(2^64 - 1)` from the first child first gives `0`, to which the second child adds
without refusal. -/
theorem hub_children_first_refused :
    Registered hub ∧ Decoded hubFields hubCovector hubReactions hubBudget ∧
      witnessShapes hub hubFields hubCovector hubReactions = true ∧
      ¬ Excludes hub hubBudget hubFields hubCovector hubReactions ∧
      outcome (patchStage hub hubFields hubCovector hubReactions 0) = some (some true) ∧
      refusedSlice (forceVector hub hubReactions 1 hubP1) = true ∧
      outcome (patchStage hub hubFields hubCovector hubReactions 1) = some none ∧
      adjointKernel hub hubBudget hubFields hubCovector hubReactions (rawMoment 1#i64 320#u64) =
        ok (some .Arithmetic) ∧
      Rational.add (word 1 u64max) (word 1 u64max1) = ok none ∧
      returns (Exact.subRun (word 1 u64max) (word 1 u64max)).val 0 1 = true ∧
      returns (Exact.addRun z (word 1 u64max1)).val 1 u64max1 = true := by
  refine ⟨hub_registered, hub_decoded _ (by
      intro r hr w hw
      simp only [hubReactions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [slice] at hw <;>
        rcases hw with rfl | rfl <;>
        first | exact small_wire | exact negative_wire | exact smaller_wire | exact z_wire),
    by decide +kernel, hub_not_excludes _, by simp only [hub, hubPatches]; stage,
    by simp only [hub, hubPatches]; stage, by simp only [hub, hubPatches]; stage,
    ?_, add_refused (by decide +kernel), by decide +kernel, by decide +kernel⟩
  apply adjoint_refuses
  rw [adjoint_replay hub_registered (rawMoment_encodes 1#i64 320#u64 (word 1 320)
    (by decide) (by decide) (by decide +kernel))]
  · apply outcome_eq
    simp only [hub, hubPatches]
    stage
  · decide +kernel

/-- Mirrors the second assertion (`PatchEquilibrium { patch: 1, column: 0 }`). Registered,
decoded, shapes true, `Excludes` false. The root's patch stage accepts, the hub's force vector
assembles to `[1/(2^64 - 1), 0, 0]`, its column check at column `0` rejects, so the hub's patch
stage and the extracted verdict reject before the tail. -/
theorem hub_equilibrium_rejected :
    Registered hub ∧ Decoded hubFields hubCovector hubEqual hubBudget ∧
      witnessShapes hub hubFields hubCovector hubEqual = true ∧
      ¬ Excludes hub hubBudget hubFields hubCovector hubEqual ∧
      outcome (patchStage hub hubFields hubCovector hubEqual 0) = some (some true) ∧
      forceWords (forceVector hub hubEqual 1 hubP1) = some [(1, u64max), (0, 1), (0, 1)] ∧
      outcome (bindC (forceVector hub hubEqual 1 hubP1) fun force =>
        columnCheck hubP1 hubU1 hubCovector force 0) = some (some false) ∧
      outcome (patchStage hub hubFields hubCovector hubEqual 1) = some (some false) ∧
      outcome (equilibria hub hubFields hubCovector hubEqual) = some (some false) ∧
      adjointKernel hub hubBudget hubFields hubCovector hubEqual (rawMoment 1#i64 320#u64) =
        ok (some (.PatchEquilibrium 1#usize 0#usize)) := by
  refine ⟨hub_registered, hub_decoded _ (by
      intro r hr w hw
      simp only [hubEqual, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [slice] at hw <;>
        rcases hw with rfl | rfl <;>
        first | exact small_wire | exact negative_wire | exact z_wire),
    by decide +kernel, hub_not_excludes _, by simp only [hub, hubPatches]; stage,
    by simp only [hub, hubPatches]; stage, by simp only [hub, hubPatches]; stage,
    by simp only [hub, hubPatches]; stage, by simp only [hub, hubPatches]; stage,
    ?_⟩
  rw [adjointKernel_stages, adjoint_stage_eq_scan hub_registered
    (by decide +kernel : witnessShapes hub hubFields hubCovector hubEqual = true) .full]
  have first : firstFailure (patchCheck hub hubFields hubCovector hubEqual)
      (List.range hubFields.length) = ok (some (.PatchEquilibrium 1#usize 0#usize)) := by
    apply patchLocation_eq
    change patchLocation (firstFailure (patchCheck hub hubFields hubCovector hubEqual)
      [0, 1, 2, 3, 4]) = some (1, 0)
    simp only [hub, hubPatches, patchCheck, afterWord, firstFailure, onPass, hubFields,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    unfold checkColumn
    stage
  rw [first]
  rfl

private def hubTraceFields : List (Slice Rational) :=
  slice [o, z, o] (by simp) :: hubFields.drop 1

/-- Two edges of seam `0` disagree and the work is zero. The extracted primal verdict
reports the first seam edge before checking work. -/
theorem trace_precedes_work :
    primalKernel hub hubBudget hubTraceFields (rawMoment 1#i64 320#u64) =
      ok (some (.TraceMismatch 0#usize 0#usize)) := by
  rw [primalKernel_stages, trace_stage_eq_scan hub_registered
    (by decide +kernel : primalShapes hub hubTraceFields = true) .full]
  have first : firstFailure (seamCheck hub hubTraceFields) (List.range hub.seams.length) =
      ok (some (.TraceMismatch 0#usize 0#usize)) := by
    apply traceLocation_eq
    change traceLocation (firstFailure (seamCheck hub hubTraceFields) [0, 1, 2, 3]) = some (0, 0)
    simp only [hub, hubPatches, hubSeams, seamCheck, edgeCheck, firstFailure, onPass,
      checkedFailure, List.getElem?_cons_zero, List.getElem?_cons_succ]
    stage
  rw [first]
  rfl

end Max.CheckedRefinementRefusal

/-- info: 'Max.CheckedRefinementRefusal.trace_precedes_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.trace_precedes_work

/-- info: 'Max.CheckedRefinementRefusal.unitPatch_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.unitPatch_registered

/-- info: 'Max.CheckedRefinementRefusal.pairPatch_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.pairPatch_registered

/-- info: 'Max.CheckedRefinementRefusal.unitPatch_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.unitPatch_excludes

/-- info: 'Max.CheckedRefinementRefusal.accepts_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.accepts_small

/-- info: 'Max.CheckedRefinementRefusal.true_exclusion_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.true_exclusion_refused

/-- info: 'Max.CheckedRefinementRefusal.false_exclusion_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.false_exclusion_refused

/-- info: 'Max.CheckedRefinementRefusal.true_admission_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.true_admission_refused

/-- info: 'Max.CheckedRefinementRefusal.hub_children_first_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.hub_children_first_refused

/-- info: 'Max.CheckedRefinementRefusal.hub_equilibrium_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.hub_equilibrium_rejected

/-- info: 'Max.CheckedRefinementRefusal.hub_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.hub_registered

/-- info: 'Max.CheckedRefinementRefusal.inadmissible_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementRefusal.inadmissible_refused
