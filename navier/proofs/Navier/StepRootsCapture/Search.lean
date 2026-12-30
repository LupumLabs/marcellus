import Navier.StepRootsCapture.Funs

/-! Total correctness of the hint and bisection search. The caller only
needs to implement the comparison on the initial closed interval. -/

namespace Navier.StepRootsCapture

open Aeneas Aeneas.Std Result WP NavierStepRootsCapture

set_option autoImplicit false

variable {T : Type} (fn : core.ops.function.Fn T U64 Bool) (ctx : T)
  (P : ℕ → Prop) (L H : ℕ)

def Tests : Prop :=
  ∀ x : U64, L ≤ x.val → x.val ≤ H → ∃ b, fn.call ctx x = ok b ∧ (b = true ↔ P x.val)

def Bracket (lo hi : U64) : Prop :=
  L ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ H ∧ ¬P lo.val ∧ P hi.val

def Cut (r : U64) : Prop := L < r.val ∧ r.val ≤ H ∧ ¬P (r.val - 1) ∧ P r.val

private theorem bisect (test : Tests fn ctx P L H) (lo hi : U64) (init : Bracket P L H lo hi) :
    roots.bisect fn lo hi ctx ⦃ r => Cut P L H r ⦄ := by
  unfold roots.bisect roots.bisect_loop
  apply loop.spec_decr_nat (measure := fun p : U64 × U64 => p.2.val - p.1.val)
    (inv := fun p => Bracket P L H p.1 p.2)
  · rintro ⟨a,b⟩ ⟨left,lt,right,low,high⟩
    dsimp only at *
    obtain ⟨w, sub, hw, _⟩ := spec_imp_exists (U64.sub_spec (x := b) (y := a) lt.le)
    simp only [roots.bisect_loop.body, sub, bind_tc_ok]
    by_cases next : w > 1#u64
    · have wide : 1 < w.val := next
      obtain ⟨k, half, hk⟩ := spec_imp_exists (U64.div_spec w (y := 2#u64) (by decide))
      change k.val = w.val / 2 at hk
      obtain ⟨mid, add, hm⟩ := spec_imp_exists (U64.add_spec (x := a) (y := k) (by scalar_tac))
      obtain ⟨q, call, ok⟩ := test mid (by omega) (by omega)
      simp only [if_pos next, half, add, call, bind_tc_ok]
      cases q
      · simp only [Bool.false_eq_true, if_false, spec_ok]
        exact ⟨⟨by omega, by omega, right, fun h => Bool.false_ne_true (ok.mpr h), high⟩, by omega⟩
      · simp only [if_true, spec_ok]
        exact ⟨⟨left, by omega, by omega, low, ok.mp rfl⟩, by omega⟩
    · have narrow : w.val ≤ 1 := by scalar_tac
      simp only [if_neg next, spec_ok]
      exact ⟨by omega, right, by rwa [show b.val - 1 = a.val by omega], high⟩
  · exact init

/-- The candidate can be any `u64`. Only the verified comparison can
discard part of the bracket. -/
theorem first_spec (test : Tests fn ctx P L H) (lo hi : U64)
    (init : Bracket P L H lo hi) (hint : U64) :
    roots.first fn lo hi hint ctx ⦃ r => Cut P L H r ⦄ := by
  unfold roots.first
  by_cases small : hint ≤ lo
  · rw [if_pos small]
    exact bisect fn ctx P L H test lo hi init
  rw [if_neg small]
  by_cases large : hint ≥ hi
  · rw [if_pos large]
    exact bisect fn ctx P L H test lo hi init
  rw [if_neg large]
  obtain ⟨left, lt, right, low, high⟩ := init
  have a : lo.val < hint.val := by scalar_tac
  have b : hint.val < hi.val := by scalar_tac
  obtain ⟨answer, run, spec⟩ := test hint (by omega) (by omega)
  cases answer
  · have no : ¬P hint.val := fun h => Bool.false_ne_true (spec.mpr h)
    obtain ⟨n, add, hn⟩ := spec_imp_exists
      (U64.add_spec (x := hint) (y := 1#u64) (by scalar_tac))
    change n.val = hint.val + 1 at hn
    obtain ⟨q, call, ok⟩ := test n (by omega) (by omega)
    simp only [run, bind_tc_ok, Bool.false_eq_true, if_false, add, call]
    cases q
    · have reject : ¬P n.val := fun h => Bool.false_ne_true (ok.mpr h)
      have diff : n.val ≠ hi.val := fun h => reject (h.symm ▸ high)
      exact bisect fn ctx P L H test n hi ⟨by omega, by omega, right, reject, high⟩
    · exact ⟨by omega, by omega, by rwa [hn, Nat.add_sub_cancel], ok.mp rfl⟩
  · have yes := spec.mp rfl
    obtain ⟨n, sub, hn, _⟩ := spec_imp_exists
      (U64.sub_spec (x := hint) (y := 1#u64) (by scalar_tac))
    change n.val = hint.val - 1 at hn
    obtain ⟨q, call, ok⟩ := test n (by omega) (by omega)
    simp only [run, bind_tc_ok, if_true, sub, call]
    cases q
    · have reject : ¬P n.val := fun h => Bool.false_ne_true (ok.mpr h)
      exact ⟨by omega, by omega, hn ▸ reject, yes⟩
    · have accept := ok.mp rfl
      have diff : lo.val ≠ n.val := fun h => low (h.symm ▸ accept)
      exact bisect fn ctx P L H test lo n ⟨left, by omega, by omega, low, accept⟩
/-- info: 'Navier.StepRootsCapture.first_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_spec

end Navier.StepRootsCapture
