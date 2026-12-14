import Navier.Film.Contact

/-! Exact ordinary returns of the production pair helper, including refusal work. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource
open Navier.SourceProofs.Film.Contact

namespace Navier.SourceProofs.Film.Pair

abbrev Value := film.Drop × Option film.Drop × film.Work
abbrev Outcome := core.result.Result Value film.Refusal

/-- The helper starts one pair check; only a reached merge spends a merge credit. -/
structure WorkStep (before after : film.Work) (debit : Nat) : Prop where
  arrivals : after.arrivals = before.arrivals
  moves : after.moves = before.moves
  pairs : after.pair_checks.val = before.pair_checks.val + 1
  merges : after.merges.val = before.merges.val + debit

/-- These are arithmetic premises for one helper call, not a proof of the enclosing loop. -/
structure Admitted (work : film.Work) (allowance : U32) : Prop where
  pairs : work.pair_checks.val < U32.max
  merges : work.merges.val ≤ allowance.val

theorem admitted_of_reachable (work : film.Work) (allowance : U32)
    (pairs : work.pair_checks.val < 2016) (merges : work.merges.val ≤ allowance.val) :
    Admitted work allowance :=
  ⟨by rw [U32.max_eq]; omega, merges⟩

def Successful (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (returned : Value) : Prop :=
  (¬ touches left right radius ∧ returned.1 = left ∧ returned.2.1 = some right ∧
    WorkStep work returned.2.2 0) ∨
  (touches left right radius ∧ work.merges.val < allowance.val ∧
    returned.2.1 = none ∧ returned.1.x = left.x ∧ returned.1.y = left.y ∧
    returned.1.volume_nl.val = left.volume_nl.val + right.volume_nl.val ∧
    returned.1.born.val = min left.born.val right.born.val ∧
    WorkStep work returned.2.2 1)

def Refused (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (refusal : film.Refusal) : Prop :=
  (touches left right radius ∧ work.merges = allowance ∧ refusal.reason = .Merges ∧
    WorkStep work refusal.work 0) ∨
  (touches left right radius ∧ work.merges.val < allowance.val ∧
    U32.max < left.volume_nl.val + right.volume_nl.val ∧
    refusal.reason = .VolumeOverflow ∧ WorkStep work refusal.work 1)

def Returned (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) : Outcome → Prop
  | .Ok value => Successful left right radius allowance work value
  | .Err refusal => Refused left right radius allowance work refusal

private theorem work_unique {before a b : film.Work} {debit : Nat}
    (first : WorkStep before a debit) (second : WorkStep before b debit) : a = b := by
  cases a
  cases b
  simp only [film.Work.mk.injEq]
  exact ⟨first.arrivals.trans second.arrivals.symm,
    UScalar.eq_of_val_eq (first.merges.trans second.merges.symm),
    first.moves.trans second.moves.symm,
    UScalar.eq_of_val_eq (first.pairs.trans second.pairs.symm)⟩

private theorem drop_unique (a b : film.Drop) (x : a.x = b.x) (y : a.y = b.y)
    (volume : a.volume_nl.val = b.volume_nl.val) (born : a.born.val = b.born.val) : a = b := by
  cases a
  cases b
  simp only [film.Drop.mk.injEq]
  exact ⟨x, y, UScalar.eq_of_val_eq volume, UScalar.eq_of_val_eq born⟩

private theorem success_unique {left right : film.Drop} {radius : U16} {allowance : U32}
    {work : film.Work} {a b : Value}
    (first : Successful left right radius allowance work a)
    (second : Successful left right radius allowance work b) : a = b := by
  rcases first with first | first <;> rcases second with second | second
  · exact Prod.ext (first.2.1.trans second.2.1.symm)
      (Prod.ext (first.2.2.1.trans second.2.2.1.symm)
        (work_unique first.2.2.2 second.2.2.2))
  · exact False.elim (first.1 second.1)
  · exact False.elim (second.1 first.1)
  · obtain ⟨_, _, ar, ax, ay, av, ab, aw⟩ := first
    obtain ⟨_, _, br, bx, byCoord, bv, bb, bw⟩ := second
    exact Prod.ext (drop_unique _ _ (ax.trans bx.symm) (ay.trans byCoord.symm)
      (av.trans bv.symm) (ab.trans bb.symm))
      (Prod.ext (ar.trans br.symm) (work_unique aw bw))

private theorem refusal_unique {left right : film.Drop} {radius : U16} {allowance : U32}
    {work : film.Work} {a b : film.Refusal}
    (first : Refused left right radius allowance work a)
    (second : Refused left right radius allowance work b) : a = b := by
  rcases first with first | first <;> rcases second with second | second
  · cases a
    cases b
    simp only [film.Refusal.mk.injEq]
    exact ⟨first.2.2.1.trans second.2.2.1.symm, work_unique first.2.2.2 second.2.2.2⟩
  · have same := congrArg UScalar.val first.2.1
    have available := second.2.1
    omega
  · have same := congrArg UScalar.val second.2.1
    have available := first.2.1
    omega
  · cases a
    cases b
    simp only [film.Refusal.mk.injEq]
    exact ⟨first.2.2.2.1.trans second.2.2.2.1.symm, work_unique first.2.2.2.2 second.2.2.2.2⟩

private theorem success_refusal_disjoint {left right : film.Drop} {radius : U16}
    {allowance : U32} {work : film.Work} {value : Value} {refusal : film.Refusal}
    (success : Successful left right radius allowance work value)
    (failure : Refused left right radius allowance work refusal) : False := by
  rcases success with success | success <;> rcases failure with failure | failure
  · exact success.1 failure.1
  · exact success.1 failure.1
  · have same := congrArg UScalar.val failure.2.1
    have available := success.2.1
    omega
  · have value_bound : value.1.volume_nl.val ≤ U32.max := by scalar_tac
    have volume := success.2.2.2.2.2.1
    have overflow := failure.2.2.1
    omega

theorem returned_unique {left right : film.Drop} {radius : U16} {allowance : U32}
    {work : film.Work} {a b : Outcome}
    (first : Returned left right radius allowance work a)
    (second : Returned left right radius allowance work b) : a = b := by
  cases a with
  | Ok a =>
    cases b with
    | Ok b => exact congrArg core.result.Result.Ok (success_unique first second)
    | Err b => exact False.elim (success_refusal_disjoint first second)
  | Err a =>
    cases b with
    | Ok b => exact False.elim (success_refusal_disjoint second first)
    | Err b => exact congrArg core.result.Result.Err (refusal_unique first second)

theorem tick_min_eq (a b : film.Tick) :
    core.cmp.Ord.min.trait_default film.Tick.Insts.CoreCmpOrd a b =
      ok (core.cmp.impls.OrdU64.min a b) := by
  by_cases order : a.val < b.val <;>
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default,
    core.cmp.Ord.min_body,
    core.cmp.PartialOrd.lt_body, film.Tick.Insts.CoreCmpPartialOrdTick.partial_cmp,
    film.Tick.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.min, Nat.compare_eq_lt, order]

private theorem increment (word : U32) (bounded : word.val < U32.max) :
    ∃ next, word + 1#u32 = ok next ∧ next.val = word.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (U32.add_spec (x := word) (y := 1#u32) (by scalar_tac))
  exact ⟨next, called, by simpa using value⟩

theorem inspect_spec (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) :
    ∃ returned, film.pair.inspect left right radius allowance work = ok returned ∧
      Returned left right radius allowance work returned := by
  obtain ⟨pairs, pair_eq, pair_value⟩ := increment work.pair_checks admitted.pairs
  by_cases contact : touches left right radius
  · have near := (near_true_iff left right radius).mpr contact
    by_cases exhausted : work.merges = allowance
    · refine ⟨.Err ⟨.Merges, { work with pair_checks := pairs }⟩, ?_, ?_⟩
      · simp only [film.pair.inspect, pair_eq, near, bind_tc_ok, exhausted, if_true]
      · exact Or.inl ⟨contact, exhausted, rfl, ⟨rfl, rfl, pair_value, by simp⟩⟩
    · have available : work.merges.val < allowance.val := by
        have different : work.merges.val ≠ allowance.val := by
          intro same
          apply exhausted
          scalar_tac
        have within := admitted.merges
        omega
      obtain ⟨merges, merge_eq, merge_value⟩ := increment work.merges
        (by scalar_tac)
      have checked := U32.checked_add_bv_spec left.volume_nl right.volume_nl
      cases sum_eq : U32.checked_add left.volume_nl right.volume_nl with
      | none =>
        simp only [sum_eq] at checked
        refine ⟨.Err ⟨.VolumeOverflow, { work with merges := merges, pair_checks := pairs }⟩,
          ?_, ?_⟩
        · simp only [film.pair.inspect, pair_eq, near, bind_tc_ok, if_true,
            if_neg exhausted, merge_eq, lift, sum_eq]
        · exact Or.inr ⟨contact, available, checked, rfl,
            ⟨rfl, rfl, pair_value, merge_value⟩⟩
      | some volume =>
        simp only [sum_eq] at checked
        let born := core.cmp.impls.OrdU64.min left.born right.born
        refine ⟨.Ok ({ left with volume_nl := volume, born := born }, none,
          { work with merges := merges, pair_checks := pairs }), ?_, ?_⟩
        · simp only [film.pair.inspect, pair_eq, near, bind_tc_ok, if_true,
            if_neg exhausted, merge_eq, lift, sum_eq, tick_min_eq, born]
        · exact Or.inr ⟨contact, available, rfl, rfl, rfl, checked.2.1,
            core.cmp.impls.OrdU64.min_val _ _, ⟨rfl, rfl, pair_value, merge_value⟩⟩
  · have near : film.near left right radius = ok false := by
      rw [near_eq]
      simp only [contact, decide_false]
    refine ⟨.Ok (left, some right, { work with pair_checks := pairs }), ?_, ?_⟩
    · simp only [film.pair.inspect, pair_eq, near, bind_tc_ok, Bool.false_eq_true, if_false]
    · exact Or.inl ⟨contact, rfl, rfl, ⟨rfl, rfl, pair_value, by simp⟩⟩

theorem inspect_returns (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) (returned : Outcome)
    (actual : film.pair.inspect left right radius allowance work = ok returned) :
    Returned left right radius allowance work returned := by
  obtain ⟨value, source, specification⟩ := inspect_spec left right radius allowance work admitted
  have same := Result.ok.inj (source.symm.trans actual)
  subst returned
  exact specification

theorem inspect_return_iff (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) (returned : Outcome) :
    film.pair.inspect left right radius allowance work = ok returned ↔
      Returned left right radius allowance work returned := by
  constructor
  · exact inspect_returns left right radius allowance work admitted returned
  · intro specification
    obtain ⟨value, source, actual⟩ := inspect_spec left right radius allowance work admitted
    rw [source, returned_unique actual specification]

theorem inspect_no_failure (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) (error : Error) :
    film.pair.inspect left right radius allowance work ≠ fail error := by
  obtain ⟨value, source, _⟩ := inspect_spec left right radius allowance work admitted
  rw [source]
  intro impossible
  cases impossible

theorem inspect_no_divergence (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) :
    film.pair.inspect left right radius allowance work ≠ div := by
  obtain ⟨value, source, _⟩ := inspect_spec left right radius allowance work admitted
  rw [source]
  intro impossible
  cases impossible

theorem success_merge_semantics (left right : film.Drop) (radius : U16) (allowance : U32)
    (work : film.Work) (admitted : Admitted work allowance) (returned : Value)
    (actual : film.pair.inspect left right radius allowance work = ok (.Ok returned))
    (contact : touches left right radius) :
    meaning returned.1 = Navier.Film.merge (meaning left) (meaning right) ∧
      returned.2.1 = none ∧ WorkStep work returned.2.2 1 := by
  have result := inspect_returns left right radius allowance work admitted (.Ok returned) actual
  rcases result with separated | merged
  · exact False.elim (separated.1 contact)
  · obtain ⟨_, _, removed, x, y, volume, born, debit⟩ := merged
    refine ⟨?_, removed, debit⟩
    change Navier.Film.Drop.mk _ _ _ _ = Navier.Film.Drop.mk _ _ _ _
    congr 1
    · exact congrArg UScalar.val x
    · exact congrArg UScalar.val y

end Navier.SourceProofs.Film.Pair

/-- info: 'Navier.SourceProofs.Film.Pair.admitted_of_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.admitted_of_reachable

/-- info: 'Navier.SourceProofs.Film.Pair.returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.returned_unique

/-- info: 'Navier.SourceProofs.Film.Pair.tick_min_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.tick_min_eq

/-- info: 'Navier.SourceProofs.Film.Pair.inspect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.inspect_spec

/-- info: 'Navier.SourceProofs.Film.Pair.inspect_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.inspect_returns

/-- info: 'Navier.SourceProofs.Film.Pair.inspect_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.inspect_return_iff

/-- info: 'Navier.SourceProofs.Film.Pair.inspect_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.inspect_no_failure

/-- info: 'Navier.SourceProofs.Film.Pair.inspect_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.inspect_no_divergence

/-- info: 'Navier.SourceProofs.Film.Pair.success_merge_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Pair.success_merge_semantics
