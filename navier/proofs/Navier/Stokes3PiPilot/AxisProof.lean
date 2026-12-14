import Navier.Stokes3PiPilot.AxisFuns
import Mathlib.Tactic

/-! Ordered results and first refusal of the emitted inclusive-axis initializer. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row
open NavierStokes3PiPilot.cartesian.stokes3.stress.patch (TurnSpan3)
open NavierStokes3PiPilot.cartesian.stokes3.certificate (CertificateRefusal)

namespace Navier.Stokes3PiPilot

set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev AxisWords := Array I64 2#usize
abbrev AxisVec := alloc.vec.Vec AxisWords
abbrev PiBox := Array I128 2#usize
abbrev AxisReply := core.result.Result AxisVec CertificateRefusal

/-- Actual signed singleton calls supplying every word already pushed. -/
def AxisPrefix (span : TurnSpan3) (E : I64) (pi : PiBox) (out : AxisVec) : Prop :=
  ∀ i : Fin out.val.length, ∃ n : I64,
    n.val = (i.val : ℤ) - E.val ∧ sinc_fixed n span pi = ok (.Ok (out.val.get i))

/-- An in-range failure position with successful calls at all earlier positions. -/
def FirstStop (span : TurnSpan3) (E : I64) (pi : PiBox) (n : I64) : Prop :=
  -E.val ≤ n.val ∧ n.val ≤ E.val ∧
    ∀ k : I64, -E.val ≤ k.val → k.val < n.val → ∃ words, sinc_fixed k span pi = ok (.Ok words)

/-- The returned Rust refusal, or propagated Aeneas execution outcome, comes
from the first unsuccessful `sinc_fixed` call. Successful outputs still record
which exact calls populated them. -/
def AxisOutcome (span : TurnSpan3) (E : I64) (pi : PiBox) : Result AxisReply → Prop
  | ok (.Ok out) => (out.val.length : ℤ) = 2 * E.val + 1 ∧ AxisPrefix span E pi out
  | ok (.Err refusal) => ∃ n, FirstStop span E pi n ∧ sinc_fixed n span pi = ok (.Err refusal)
  | fail err => ∃ n, FirstStop span E pi n ∧ sinc_fixed n span pi = fail err
  | div => ∃ n, FirstStop span E pi n ∧ sinc_fixed n span pi = div

private theorem firstStop_of_prefix (span : TurnSpan3) (E : I64) (pi : PiBox) (out : AxisVec) (n : I64)
    (lo : -E.val ≤ n.val) (hi : n.val ≤ E.val)
    (length : (out.val.length : ℤ) = n.val + E.val) (history : AxisPrefix span E pi out) :
    FirstStop span E pi n := by
  refine ⟨lo,hi,?_⟩
  intro k kLower kUpper
  have nonnegative : 0 ≤ k.val + E.val := by omega
  have before : k.val + E.val < (out.val.length : ℤ) := by omega
  let i : Fin out.val.length := ⟨(k.val + E.val).toNat,(Int.toNat_lt nonnegative).mpr before⟩
  have iVal : (i.val : ℤ) = k.val + E.val := Int.toNat_of_nonneg nonnegative
  obtain ⟨m,meaning,call⟩ := history i
  have equal : m = k := IScalar.eq_of_val_eq (by omega)
  exact ⟨out.val.get i, equal ▸ call⟩

private theorem append_axis_word (span : TurnSpan3) (E : I64) (pi : PiBox) (out next : AxisVec) (n : I64)
    (length : (out.val.length : ℤ) = n.val + E.val) (history : AxisPrefix span E pi out)
    (word : AxisWords) (call : sinc_fixed n span pi = ok (.Ok word))
    (pushed : next.val = out.val ++ [word]) :
    (next.val.length : ℤ) = n.val + 1 + E.val ∧ AxisPrefix span E pi next := by
  have nextLength : next.val.length = out.val.length + 1 := by
    simp only [pushed, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  refine ⟨by omega, ?_⟩
  intro i
  by_cases before : i.val < out.val.length
  · obtain ⟨m,meaning,prior⟩ := history ⟨i.val,before⟩
    have pair : next.val.get i = out.val.get ⟨i.val,before⟩ := by
      change next.val[i.val] = out.val[i.val]
      rw [List.getElem_of_eq pushed, List.getElem_append_left before]
    exact ⟨m,meaning,pair.symm ▸ prior⟩
  · have atEnd : i.val = out.val.length := by have := i.isLt; omega
    have pair : next.val.get i = word := by
      change next.val[i.val] = word
      rw [List.getElem_of_eq pushed, List.getElem_append_right (by omega)]
      have offset : i.val - out.val.length = 0 := by omega
      simp only [offset, List.getElem_cons_zero]
    exact ⟨n,by omega,pair.symm ▸ call⟩

private theorem advance (n : I64) {E : ℤ} (lo : -E ≤ n.val) (hi : n.val ≤ E) (Ecap : E ≤ 2^20) :
    ∃ next, n + 1#i64 = ok next ∧ next.val = n.val + 1 := by
  have one : (1#i64 : I64).val = 1 := by decide
  have roomLo : I64.min ≤ n.val + (1#i64 : I64).val := by rw [I64.min_eq, one]; omega
  have roomHi : n.val + (1#i64 : I64).val ≤ I64.max := by rw [I64.max_eq, one]; omega
  obtain ⟨next, call, meaning⟩ := spec_imp_exists (I64.add_spec (x:=n) (y:=1#i64) roomLo roomHi)
  exact ⟨next,call,by rw [meaning,one]⟩

private theorem axis_loop_outcome (span : TurnSpan3) (E : I64) (pi : PiBox)
    (cap : 2 * E.val + 1 ≤ 2^20) (out : AxisVec) (n : I64)
    (lo : -E.val ≤ n.val) (hi : n.val ≤ E.val + 1)
    (length : (out.val.length : ℤ) = n.val + E.val) (history : AxisPrefix span E pi out) :
    AxisOutcome span E pi (sinc_table_loop span E pi out n) := by
  have byRank (rank : ℕ) : ∀ (out : AxisVec) (n : I64),
      -E.val ≤ n.val → n.val ≤ E.val + 1 → (out.val.length : ℤ) = n.val + E.val →
      AxisPrefix span E pi out → (E.val + 1 - n.val).toNat = rank →
      AxisOutcome span E pi (sinc_table_loop span E pi out n) := by
    induction rank using Nat.strong_induction_on with
    | h rank smaller =>
      intro out n lo hi length history nRank
      rw [sinc_table_loop,loop.eq_def]
      by_cases active : n ≤ E
      · have hactive : n.val ≤ E.val := active
        have here := firstStop_of_prefix span E pi out n lo hactive length history
        cases called : sinc_fixed n span pi with
        | ok r =>
          cases r with
          | Ok words =>
            have maxUsize : (2 : ℕ)^20 ≤ Usize.max := by
              exact (show (2 : ℕ)^20 ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
            have pushRoom : out.val.length < Usize.max := by omega
            obtain ⟨next,pushCall,pushed⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out words pushRoom)
            obtain ⟨m,inc,mVal⟩ := advance n lo hactive (by omega)
            have body : sinc_table_loop.body span E pi out n = ok (.cont (next,m)) := by
              simp only [sinc_table_loop.body, if_pos active, called, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, pushCall, inc]
            simp only [body]
            have step := append_axis_word span E pi out next n length history words called pushed
            have decreases : (E.val + 1 - m.val).toNat < rank := by omega
            exact smaller _ decreases next m (by omega) (by omega) (by omega) step.2 rfl
          | Err refusal =>
            have body : sinc_table_loop.body span E pi out n =
                ok (.done (.Err refusal)) := by
              simp only [sinc_table_loop.body, if_pos active, called, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
            simp only [body]
            exact ⟨n,here,called⟩
        | fail err =>
          simp only [sinc_table_loop.body, if_pos active, called, bind_tc_fail]
          exact ⟨n,here,called⟩
        | div =>
          simp only [sinc_table_loop.body, if_pos active, called, bind_tc_div]
          exact ⟨n,here,called⟩
      · have atEnd : n.val = E.val + 1 := by
          have hn : ¬ n.val ≤ E.val := active
          omega
        simp only [sinc_table_loop.body, if_neg active]
        exact ⟨by omega,history⟩
  exact byRank _ out n lo hi length history rfl

/-- Under the original table cap, the emitted initializer takes consecutive
signed steps, returns the exact inclusive axis, or stops at the first refusal.
No total-success premise for singleton sinc calls is needed. -/
theorem sinc_table_outcome (span : TurnSpan3) (E : I64) (pi : PiBox)
    (nonnegative : 0 ≤ E.val) (capacity : 2 * E.val + 1 ≤ 2^20) :
    AxisOutcome span E pi (sinc_table span E pi) := by
  have fits : E.val ≠ I64.min := by rw [I64.min_eq]; omega
  obtain ⟨n, negated, nVal⟩ := spec_imp_exists
    (IScalar.neg_step E (by rw [IScalar.min_IScalarTy_I64_eq]; exact fits))
  have call : (-. E) = ok n := negated
  simp only [sinc_table, call, bind_tc_ok]
  apply axis_loop_outcome span E pi capacity _ n (by omega) (by omega)
  · change (0 : ℤ) = n.val + E.val
    omega
  · intro i
    have empty : i.val < 0 := i.isLt
    omega

/-- Specialization to the exact axis vector obtained by a caller. -/
theorem sinc_table_successful_words (span : TurnSpan3) (E : I64) (pi : PiBox) (out : AxisVec)
    (nonnegative : 0 ≤ E.val) (capacity : 2 * E.val + 1 ≤ 2^20)
    (called : sinc_table span E pi = ok (.Ok out)) :
    (out.val.length : ℤ) = 2 * E.val + 1 ∧ AxisPrefix span E pi out := by
  have outcome := sinc_table_outcome span E pi nonnegative capacity
  rwa [called] at outcome

/-- info: 'Navier.Stokes3PiPilot.sinc_table_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_table_outcome

/-- info: 'Navier.Stokes3PiPilot.sinc_table_successful_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_table_successful_words

end Navier.Stokes3PiPilot
