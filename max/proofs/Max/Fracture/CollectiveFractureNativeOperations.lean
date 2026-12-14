import Max.Fracture.CollectiveFractureNativeTrace

/-! The arithmetic rows reached by successful join, minimum and transfer scans. -/

namespace Max.CollectiveFracture.NativeOperations

open Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource MaxCollectiveFractureSource.collective_fracture
open NativeTrace ReplayLogic

set_option autoImplicit false

private theorem add_row_sound {trace : Trace} {stage : Stage} {left : Polynomial}
    {right : collective_fracture.Envelope} {start : Usize}
    (run : check_add_row trace stage left right start = ok (.Ok ())) :
    ∀ j < branchCount right,
      PolyValid (candidateAt trace stage (start.val + j)) ∧
        arithmetic.sum_matches left (branchAt trace right j)
          (candidateAt trace stage (start.val + j)) = ok (some true) := by
  let fact (j : Nat) := PolyValid (candidateAt trace stage (start.val + j)) ∧
    arithmetic.sum_matches left (branchAt trace right j)
      (candidateAt trace stage (start.val + j)) = ok (some true)
  let body := check_add_row_loop.body trace.nodes trace.joins trace.polynomials trace.kept trace.cells
    stage left right start
  change okPost (fun _ : Unit => ∀ j < branchCount right, fact j) (.Ok () : core.result.Result Unit Fault)
  refine loop_accept body (fun i => ∀ j < i.val, fact j) _ ?_ 0#usize (by simp) (.Ok ()) run
  intro i before flow step
  unfold body check_add_row_loop.body at step
  simp only [count_run, bind_tc_ok] at step
  split at step
  next past =>
    obtain rfl : flow = done (.Ok ()) := (Result.ok.inj step).symm
    intro j hj
    exact before j (lt_of_lt_of_le hj (show branchCount right ≤ i.val from past))
  next =>
    obtain ⟨atSlot, addRun, step⟩ := bind_accept step
    obtain ⟨sum, sumRun, step⟩ := bind_accept step
    obtain ⟨valid, validRun, step⟩ := bind_accept step
    cases valid
    · simp at step
      subst flow
      trivial
    obtain ⟨other, readRun, step⟩ := bind_accept step
    obtain ⟨test, computed, step⟩ := bind_accept step
    obtain ⟨accepted, required, step⟩ := bind_accept step
    cases accepted with
    | Err fault =>
      simp at step
      subst flow
      trivial
    | Ok yes =>
      cases yes
      obtain ⟨next, inc, step⟩ := bind_accept step
      obtain rfl : flow = cont next := (Result.ok.inj step).symm
      refine extend_prefix (by simpa using add_value inc) before ?_
      have hw := candidate_sound sumRun
      rw [add_value addRun] at hw
      have hu := branch_sound readRun
      have testTrue := require_sound required
      rw [testTrue] at computed
      exact ⟨hw ▸ poly_valid_sound validRun, by simpa only [hw, hu] using computed⟩

theorem retained_rows_sound {trace : Trace} {stage : Stage}
    {env : collective_fracture.Envelope} {stiffness : Rational}
    (run : check_retained trace stage env stiffness = ok (.Ok ())) :
    ∀ j < branchCount env,
      PolyValid (candidateAt trace stage j) ∧
        arithmetic.retain_matches (branchAt trace env j) stiffness
          (candidateAt trace stage j) = ok (some true) := by
  let fact (j : Nat) := PolyValid (candidateAt trace stage j) ∧
    arithmetic.retain_matches (branchAt trace env j) stiffness
      (candidateAt trace stage j) = ok (some true)
  let body := check_retained_loop.body trace.nodes trace.joins trace.polynomials trace.kept trace.cells
    stage env stiffness
  change okPost (fun _ : Unit => ∀ j < branchCount env, fact j) (.Ok () : core.result.Result Unit Fault)
  refine loop_accept body (fun i => ∀ j < i.val, fact j) _ ?_ 0#usize (by simp) (.Ok ()) run
  intro i before flow step
  unfold body check_retained_loop.body at step
  simp only [count_run, bind_tc_ok] at step
  split at step
  next past =>
    obtain rfl : flow = done (.Ok ()) := (Result.ok.inj step).symm
    intro j hj
    exact before j (lt_of_lt_of_le hj (show branchCount env ≤ i.val from past))
  next =>
    obtain ⟨retained, retainedRun, step⟩ := bind_accept step
    obtain ⟨valid, validRun, step⟩ := bind_accept step
    cases valid
    · simp at step
      subst flow
      trivial
    obtain ⟨child, readRun, step⟩ := bind_accept step
    obtain ⟨test, computed, step⟩ := bind_accept step
    obtain ⟨accepted, required, step⟩ := bind_accept step
    cases accepted with
    | Err fault =>
      simp at step
      subst flow
      trivial
    | Ok yes =>
      cases yes
      obtain ⟨next, inc, step⟩ := bind_accept step
      obtain rfl : flow = cont next := (Result.ok.inj step).symm
      refine extend_prefix (by simpa using add_value inc) before ?_
      have hw := candidate_sound retainedRun
      have hu := branch_sound readRun
      have testTrue := require_sound required
      rw [testTrue] at computed
      exact ⟨hw ▸ poly_valid_sound validRun, by simpa only [hw, hu] using computed⟩

theorem check_minimum_sound {trace : Trace} {env : collective_fracture.Envelope}
    {anchor : Option Rational} {minimum : Rational}
    (run : check_minimum trace env anchor minimum = ok (.Ok ())) :
    0 < minimum.denominator.val ∧ ∀ j < branchCount env, ∃ difference : I128,
      arithmetic.score_difference (branchAt trace env j) anchor minimum = ok (some difference) ∧
      0 ≤ difference.val := by
  unfold check_minimum at run
  by_cases zero : minimum.denominator = 0#u64
  · simp [zero] at run
  simp only [if_neg zero] at run
  refine ⟨Nat.pos_of_ne_zero (fun h => zero ((UScalar.eq_equiv _ _).mpr h)), ?_⟩
  let fact (j : Nat) := ∃ difference : I128,
    arithmetic.score_difference (branchAt trace env j) anchor minimum = ok (some difference) ∧
    0 ≤ difference.val
  let body := fun state : Bool × Usize =>
    check_minimum_loop.body trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      env anchor minimum.numerator minimum.denominator state.1 state.2
  change okPost (fun _ : Unit => ∀ j < branchCount env, fact j) (.Ok () : core.result.Result Unit Fault)
  refine loop_accept body (fun state => ∀ j < state.2.val, fact j) _
    ?_ (false, 0#usize) (by simp) (.Ok ()) run
  rintro ⟨seen, i⟩ before flow step
  unfold body check_minimum_loop.body at step
  simp only [count_run, bind_tc_ok] at step
  split at step
  next past =>
    cases seen
    · simp at step
      subst flow
      trivial
    · simp at step
      subst flow
      intro j hj
      exact before j (lt_of_lt_of_le hj (show branchCount env ≤ i.val from past))
  next =>
    obtain ⟨poly, readRun, step⟩ := bind_accept step
    obtain ⟨difference, score, step⟩ := bind_accept step
    cases difference with
    | none =>
      simp at step
      subst flow
      trivial
    | some d =>
      simp only at step
      split at step
      next =>
        obtain rfl : flow = done (.Err .Algebra) := (Result.ok.inj step).symm
        trivial
      next nonnegative =>
        obtain ⟨nextSeen, _, step⟩ := bind_accept step
        obtain ⟨next, inc, step⟩ := bind_accept step
        obtain rfl : flow = cont (nextSeen, next) := (Result.ok.inj step).symm
        refine extend_prefix (by simpa using add_value inc) before ⟨d, ?_, ?_⟩
        · rw [branch_sound readRun]
          cases minimum
          exact score
        · exact Int.le_of_not_gt nonnegative

structure AddChecks (trace : Trace) (stage : Stage) (left right : collective_fracture.Envelope) : Prop where
  shape : StageShape trace stage
  count : stage.candidates.len.val = branchCount left * branchCount right
  rows : ∀ i < branchCount left, ∀ j < branchCount right,
    let out := candidateAt trace stage (i * branchCount right + j)
    PolyValid out ∧ arithmetic.sum_matches (branchAt trace left i) (branchAt trace right j) out =
      ok (some true)
  cover : check_cover trace stage = ok (.Ok ())

theorem check_add_sound {trace : Trace} {stage : Stage} {left right : collective_fracture.Envelope}
    {fuel remaining : Usize}
    (run : check_add trace stage left right fuel = ok (.Ok remaining)) :
    AddChecks trace stage left right := by
  unfold check_add at run
  obtain ⟨admitted, shapeRun, run⟩ := bind_accept run
  cases admitted with
  | Err fault => simp at run
  | Ok reserve =>
    have shape := admit_stage_sound shapeRun
    simp only [count_run, bind_tc_ok] at run
    obtain ⟨count, countRun, run⟩ := bind_accept run
    split at run
    next => cases run
    next same =>
      have countEq : stage.candidates.len.val = branchCount left * branchCount right := by
        have eq : stage.candidates.len.val = count.val := by simpa using same
        rw [eq, mul_value countRun]
        rfl
      let fact (i : Nat) := ∀ j < branchCount right,
        let out := candidateAt trace stage (i * branchCount right + j)
        PolyValid out ∧ arithmetic.sum_matches (branchAt trace left i) (branchAt trace right j) out =
          ok (some true)
      let body := check_add_loop.body trace.nodes trace.joins trace.polynomials trace.kept trace.cells
        stage.candidates.start stage.candidates.len stage.kept stage.cells left right reserve
        (countWord right)
      have checked : (∀ i < branchCount left, fact i) ∧ check_cover trace stage = ok (.Ok ()) := by
        change okPost (fun _ : Usize =>
          (∀ i < branchCount left, fact i) ∧ check_cover trace stage = ok (.Ok ()))
          (.Ok remaining : core.result.Result Usize Fault)
        refine loop_accept body (fun i => ∀ j < i.val, fact j) _ ?_ 0#usize (by simp) (.Ok remaining) run
        intro i before flow step
        unfold body check_add_loop.body at step
        simp only [count_run, bind_tc_ok] at step
        split at step
        next past =>
          obtain ⟨covered, coverRun, step⟩ := bind_accept step
          cases covered with
          | Err fault =>
            simp at step
            subst flow
            trivial
          | Ok yes =>
            obtain rfl : flow = done (.Ok reserve) := (Result.ok.inj step).symm
            cases yes
            exact ⟨fun j hj => before j (lt_of_lt_of_le hj (show branchCount left ≤ i.val from past)),
              coverRun⟩
        next =>
          obtain ⟨leftPoly, readLeft, step⟩ := bind_accept step
          obtain ⟨start, multiplied, step⟩ := bind_accept step
          obtain ⟨added, addRun, step⟩ := bind_accept step
          cases added with
          | Err fault =>
            simp at step
            subst flow
            trivial
          | Ok yes =>
            cases yes
            obtain ⟨next, inc, step⟩ := bind_accept step
            obtain rfl : flow = cont next := (Result.ok.inj step).symm
            apply extend_prefix (by simpa using add_value inc) before
            have row := add_row_sound addRun
            rwa [mul_value multiplied, ← branch_sound readLeft] at row
      exact ⟨shape, countEq, checked.1, checked.2⟩

end Max.CollectiveFracture.NativeOperations
