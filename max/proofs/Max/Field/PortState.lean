import Max.Generated.FieldPortSource

/-! Exact state preservation at the joint field and meter admission check. -/

namespace Max.Field.Port

open Aeneas Aeneas.Std Result
open MaxFieldPortSource.field.step.port

set_option autoImplicit false

variable {F M P E R : Type}

/-- A refused loan cannot publish either state, even if given an arbitrary
replacement for the returned pair of references. -/
theorem refused_loan (f : F) (m : M) (p : core.result.Result P E) (e : E)
    (back : core.result.Result (F × M × P) E → F × M) :
    begin_step f m p = ok (.Err e, back) ↔ p = .Err e ∧ ∀ write, back write = (f, m) := by
  cases p with
  | Ok => simp [begin_step]
  | Err reason =>
    simp only [begin_step, ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq]
    exact and_congr_right fun _ => ⟨fun h write => congrFun h.symm write,
      fun h => (funext h).symm⟩

/-- Model the continuation after the extracted check. Even a continuation
that fails or diverges cannot affect a refused plan. -/
def run (f : F) (m : M) (p : core.result.Result P E)
    (step : F → P → Result (F × M × R)) : Result (core.result.Result R E × F × M) := do
  let (loan, back) ← begin_step f m p
  match loan with
  | .Err e => ok (.Err e, back (.Err e))
  | .Ok (field, _, plan) =>
    let (next, meter, report) ← step field plan
    ok (.Ok report, back (.Ok (next, meter, plan)))

theorem rollback (f f' : F) (m m' : M) (p : core.result.Result P E) (e : E)
    (step : F → P → Result (F × M × R)) :
    run f m p step = ok (.Err e, f', m') ↔ p = .Err e ∧ f' = f ∧ m' = m := by
  cases p with
  | Err => simp [run, begin_step, eq_comm]
  | Ok i =>
    cases h : step f i with
    | ok result =>
      obtain ⟨next, meter, report⟩ := result
      simp [run, begin_step, h]
    | _ => simp [run, begin_step, h]

theorem commit (f f' : F) (m m' : M) (p : core.result.Result P E) (r : R)
    (step : F → P → Result (F × M × R)) :
    run f m p step = ok (.Ok r, f', m') ↔
      ∃ i, p = .Ok i ∧ step f i = ok (f', m', r) := by
  cases p with
  | Err => simp [run, begin_step]
  | Ok i =>
    cases h : step f i with
    | ok result =>
      obtain ⟨next, meter, report⟩ := result
      simp [run, begin_step, h, and_comm, and_assoc]
    | _ => simp [run, begin_step, h]

end Max.Field.Port

/-- info: 'Max.Field.Port.refused_loan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.refused_loan

/-- info: 'Max.Field.Port.rollback' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.rollback

/-- info: 'Max.Field.Port.commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.commit
