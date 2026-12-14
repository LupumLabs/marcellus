import Max.Heat.BacktrackCapture
import Max.Heat.HarmonicLiftRoot

/-! # Refinement of the root planner

At a positive-credit root of height at least three, the planner adds
one digit to the first block of the shorter search.
-/

namespace Max.BacktrackRootCapture

open Aeneas Aeneas.Std Result WP MaxBacktrackSource.backtrack
open TreeLies AdaptiveProbes HarmonicLiftBatches HarmonicLiftBacktrack

set_option autoImplicit false

def width (n t : ℕ) : ℕ :=
  if n < 3 ∨ t = 0 then
    if n = 0 ∨ t = 0 then n else Rounded.width n t
  else Rounded.width (n-1) t + 1

def price (n t : ℕ) : ℕ :=
  if n < 3 ∨ t = 0 then fixedCost n t (width n t)
  else n + 2*t + Rounded.envelope (n-1) t - 2

variable {digits lies w : U32} {k : U64}

theorem fallback (edge : digits.val < 3 ∨ lies.val = 0) :
    plan_backtrack_root digits lies = plan_backtrack digits lies := by
  simp only [plan_backtrack_root, UScalar.lt_equiv, UScalar.eq_equiv,
    show (3#u32).val = 3 from rfl, show (0#u32).val = 0 from rfl]
  split
  · rfl
  rw [if_pos (by omega)]

/-- The returned count and first width are exact. Neither increment
can overflow, even at the largest two inputs. -/
theorem plan_backtrack_root_spec (digits lies : U32) :
    ∃ k w, plan_backtrack_root digits lies = ok (k,w) ∧
      k.val = price digits.val lies.val ∧ w.val = width digits.val lies.val := by
  by_cases edge : digits.val < 3 ∨ lies.val = 0
  · obtain ⟨k,w,run,kv,wv⟩ := BacktrackCapture.plan_backtrack_spec digits lies
    have eq : w.val = width digits.val lies.val := by rw [width, if_pos edge]; exact wv
    exact ⟨k,w,(fallback edge).trans run, by rw [price, if_pos edge, ← eq, kv], eq⟩
  have large : ¬digits.val < 3 := by omega
  have tp : 0 < lies.val := by omega
  obtain ⟨h, sub, hv, -⟩ := spec_imp_exists
    (U32.sub_spec (x := digits) (y := 1#u32) (by scalar_tac))
  change h.val = digits.val - 1 at hv
  have hp : 0 < h.val := by omega
  obtain ⟨k,w,run,-,-⟩ := BacktrackCapture.plan_backtrack_spec h lies
  obtain ⟨wv,kv,best⟩ := BacktrackCapture.positive hp tp run
  change w.val = Rounded.width h.val lies.val at wv
  have fits := (wv.le.trans (Rounded.width_le hp lies.val))
  have small := best 1 (by decide)
  simp [fixedCost, hp.ne', tp.ne'] at small
  obtain ⟨count, inc, cv⟩ := spec_imp_exists
    (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
  obtain ⟨block, add, bv⟩ := spec_imp_exists
    (U32.add_spec (x := w) (y := 1#u32) (by scalar_tac))
  refine ⟨count,block,?_,?_,?_⟩
  · simp only [plan_backtrack_root, UScalar.lt_equiv, UScalar.eq_equiv,
      show (3#u32).val = 3 from rfl, show (0#u32).val = 0 from rfl,
      if_neg large, if_neg tp.ne', sub, run, Aeneas.Std.uncurry, bind_tc_ok, inc, add]
  · change count.val = k.val + 1 at cv
    simp only [Rounded.budget, Rounded.price, if_neg tp.ne', hv] at kv
    rw [price, if_neg edge]
    omega
  · rw [width, if_neg edge, bv, wv, hv]
    rfl

/-- The returned first block fits. Its digits and the subsequent
check budget account for the entire root price. -/
theorem positive (large : 3 ≤ digits.val) (tp : 0 < lies.val)
    (run : plan_backtrack_root digits lies = ok (k,w)) :
    w.val = Rounded.width (digits.val-1) lies.val + 1 ∧
    2 ≤ w.val ∧ w.val ≤ digits.val ∧
    k.val = w.val + Rounded.price (digits.val-w.val) lies.val := by
  obtain ⟨k',w',exec,kv,wv⟩ := plan_backtrack_root_spec digits lies
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
  have hp : 0 < digits.val-1 := by omega
  have edge : ¬(digits.val < 3 ∨ lies.val = 0) := by omega
  rw [width, if_neg edge] at wv
  rw [price, if_neg edge] at kv
  have pos := Rounded.width_pos (digits.val-1) lies.val
  have le := Rounded.width_le hp lies.val
  refine ⟨wv, by omega, by omega, ?_⟩
  have push := Rounded.push_eq hp tp
  rw [show digits.val-w'.val = digits.val-1-Rounded.width (digits.val-1) lies.val by omega]
  simp only [Rounded.price, if_neg tp.ne'] at push ⊢
  omega

/-- A root plan never costs more than the ordinary plan. At most
one question separates the two budgets. -/
theorem comparison {old : U64} {v : U32}
    (run : plan_backtrack_root digits lies = ok (k,w))
    (original : plan_backtrack digits lies = ok (old,v)) :
    k.val ≤ old.val ∧ old.val ≤ k.val + 1 := by
  by_cases edge : digits.val < 3 ∨ lies.val = 0
  · rw [fallback edge, original] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj run)
    omega
  have np : 0 < digits.val := by omega
  have tp : 0 < lies.val := by omega
  have oldPrice := (BacktrackCapture.positive np tp original).2.1
  simp only [Rounded.budget, Rounded.price, if_neg tp.ne'] at oldPrice
  obtain ⟨k',w',exec,kv,-⟩ := plan_backtrack_root_spec digits lies
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
  rw [price, if_neg edge] at kv
  have le := Rounded.mono tp (Nat.sub_le digits.val 1)
  have drop := Rounded.decrement np tp
  have bound := Rounded.mono tp (Nat.sub_le_sub_left
    (show 1 ≤ Rounded.width digits.val lies.val from Rounded.width_pos _ _) digits.val)
  omega

/-- Erasures cost one retry each, independently of the root choice. -/
theorem sufficient {Q : Type*} {ask : Q → Word → Prop}
    (sel : Selects ask digits.val) (run : plan_backtrack_root digits lies = ok (k,w)) (u : ℕ) :
    Sequential ask {x | x.length = digits.val} (k.val + u) u lies.val := by
  by_cases edge : digits.val < 3 ∨ lies.val = 0
  · rw [fallback edge] at run
    exact BacktrackCapture.sufficient sel run u
  obtain ⟨k',w',exec,kv,-⟩ := plan_backtrack_root_spec digits lies
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
  rw [kv, price, if_neg edge]
  exact HarmonicLiftRoot.rounded sel (by omega) (by omega) u

end Max.BacktrackRootCapture
