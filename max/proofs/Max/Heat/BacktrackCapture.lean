import Max.Generated.BacktrackSource
import Max.Heat.TreeBacktrackCrossing
import Max.Heat.HarmonicLiftBacktrack

/-! # Refinement of the stack planner

The first search brackets a crossing of adjacent unrounded costs.
Only on the interval up to that crossing is the second search justified. -/

namespace Max.BacktrackCapture

open Aeneas Aeneas.Std Result WP MaxBacktrackSource.backtrack
open TreeLies AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftBacktrack

set_option autoImplicit false

private theorem cost_spec (n t d : U128) (np : 0 < n.val) (ns : n.val ≤ U32.max)
    (ts : t.val ≤ U32.max) (dp : 0 < d.val) (ds : d.val ≤ U32.max) :
    ∃ c, cost n t d = ok c ∧ c.val = Rounded.cost n.val t.val d.val := by
  obtain ⟨x, sub, xv, -⟩ := spec_imp_exists
    (U128.sub_spec (x := n) (y := 1#u128) (by scalar_tac))
  obtain ⟨q, div, qv⟩ := spec_imp_exists (U128.div_spec x dp.ne')
  have small := (Nat.div_le_self x.val d.val)
  obtain ⟨b, inc, bv⟩ := spec_imp_exists
    (U128.add_spec (x := q) (y := 1#u128) (by scalar_tac))
  have bound := Nat.mul_le_mul ds ts
  obtain ⟨p, mul, pv⟩ := spec_imp_exists
    (U128.mul_spec (x := d) (y := t) (by scalar_tac))
  obtain ⟨c, add, cv⟩ := spec_imp_exists
    (U128.add_spec (x := b) (y := p) (by scalar_tac))
  refine ⟨c, by simp only [cost, sub, div, inc, mul, add, bind_tc_ok], ?_⟩
  rw [cv, bv, qv, xv, pv, Rounded.cost, show n.val+d.val-1 = n.val-1+d.val by omega,
    Nat.add_div_right _ dp]
  rfl

private theorem midpoint (lo hi : U128) (lt : lo.val < hi.val) (hs : hi.val ≤ U32.max) :
    ∃ s m i, lo + hi = ok s ∧ s / 2#u128 = ok m ∧ m + 1#u128 = ok i ∧
      lo.val ≤ m.val ∧ m.val < hi.val ∧ i.val = m.val + 1 := by
  obtain ⟨s, add, sv⟩ := spec_imp_exists
    (U128.add_spec (x := lo) (y := hi) (by scalar_tac))
  obtain ⟨m, div, mv⟩ := spec_imp_exists (U128.div_spec s (y := 2#u128) (by decide))
  change m.val = s.val / 2 at mv
  obtain ⟨i, inc, iv⟩ := spec_imp_exists
    (U128.add_spec (x := m) (y := 1#u128) (by scalar_tac))
  exact ⟨s, m, i, add, div, inc, by omega, by omega, iv⟩

private theorem crossing_search (n t lo hi : U128) (ts : t.val ≤ U32.max)
    (pos : 0 < lo.val) (le : lo.val ≤ hi.val) (hs : hi.val ≤ U32.max)
    (left : (lo.val-1)*lo.val*t.val < n.val)
    (right : n.val ≤ hi.val*(hi.val+1)*t.val) :
    ∃ d, plan_backtrack_loop0 n t lo hi = ok (d,d) ∧ 0 < d.val ∧ d.val ≤ U32.max ∧
      (d.val-1)*d.val*t.val < n.val ∧ n.val ≤ d.val*(d.val+1)*t.val := by
  rw [plan_backtrack_loop0, loop.eq_1]
  simp only [plan_backtrack_loop0.body, UScalar.lt_equiv]
  by_cases lt : lo.val < hi.val
  · rw [if_pos lt]
    obtain ⟨s, m, i, add, div, inc, low, high, iv⟩ := midpoint lo hi lt hs
    have sq := Nat.mul_le_mul (high.le.trans hs) (show i.val ≤ U32.max by omega)
    obtain ⟨p, mul, pv⟩ := spec_imp_exists
      (U128.mul_spec (x := m) (y := i) (by scalar_tac))
    have cube := Nat.mul_le_mul sq ts
    obtain ⟨c, prod, cv⟩ := spec_imp_exists
      (U128.mul_spec (x := p) (y := t) (by rw [pv]; scalar_tac))
    simp only [add, div, inc, mul, prod, bind_tc_ok, cv, pv, iv]
    by_cases below : m.val * (m.val + 1) * t.val < n.val
    · rw [if_pos below]
      exact crossing_search n t i hi ts (by omega) (by omega) hs
        (by simpa only [iv, Nat.add_sub_cancel] using below) right
    · rw [if_neg below]
      exact crossing_search n t lo m ts pos low (high.le.trans hs) left (by omega)
  · rw [if_neg lt]
    have eq : lo = hi := by rw [UScalar.eq_equiv]; omega
    subst hi
    exact ⟨lo, rfl, pos, hs, left, right⟩
termination_by hi.val - lo.val
decreasing_by all_goals omega

/-- The minimum is attained throughout the part of this interval
starting at the desired width. -/
private theorem tie_search (n t best lo hi : U128) (np : 0 < n.val) (ns : n.val ≤ U32.max)
    (ts : t.val ≤ U32.max) (pos : 0 < lo.val) (hs : hi.val ≤ U32.max)
    (left : lo.val ≤ Rounded.width n.val t.val) (right : Rounded.width n.val t.val ≤ hi.val)
    (test : ∀ j, 0 < j → j ≤ hi.val →
      (Rounded.cost n.val t.val j ≤ best.val ↔ Rounded.width n.val t.val ≤ j)) :
    ∃ d, plan_backtrack_loop1 n t lo hi best = ok d ∧ d.val = Rounded.width n.val t.val := by
  rw [plan_backtrack_loop1, loop.eq_1]
  simp only [plan_backtrack_loop1.body, UScalar.lt_equiv, UScalar.le_equiv]
  by_cases lt : lo.val < hi.val
  · rw [if_pos lt]
    obtain ⟨s, m, i, add, div, inc, low, high, iv⟩ := midpoint lo hi lt hs
    obtain ⟨c, run, cv⟩ := cost_spec n t m np ns ts (pos.trans_le low) (high.le.trans hs)
    simp only [add, div, run, bind_tc_ok, cv, test _ (pos.trans_le low) high.le]
    by_cases hit : Rounded.width n.val t.val ≤ m.val
    · rw [if_pos hit]
      exact tie_search n t best lo m np ns ts pos (high.le.trans hs) left hit
        (fun j jp jl => test j jp (jl.trans high.le))
    · rw [if_neg hit, inc]
      exact tie_search n t best i hi np ns ts (by omega) hs (by omega) right test
  · rw [if_neg lt]
    exact ⟨lo, rfl, by omega⟩
termination_by hi.val - lo.val
decreasing_by all_goals omega

private theorem searches (n t : U128) (np : 0 < n.val) (ns : n.val ≤ U32.max)
    (tp : 0 < t.val) (ts : t.val ≤ U32.max) :
    ∃ d best w, plan_backtrack_loop0 n t 1#u128 n = ok (d,d) ∧ cost n t d = ok best ∧
      plan_backtrack_loop1 n t 1#u128 d best = ok w ∧
      best.val = Rounded.envelope n.val t.val ∧ w.val = Rounded.width n.val t.val := by
  have cover : n.val ≤ n.val*(n.val+1)*t.val := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left n.val (show 1 ≤ n.val+1 by omega)) tp
  obtain ⟨d, find, dp, ds, lo, hi⟩ :=
    crossing_search n t 1#u128 n ts (by decide) np ns (by
      change (1-1)*1*t.val < n.val
      simpa using np) cover
  obtain ⟨best, run, bv⟩ := cost_spec n t d np ns ts dp ds
  have test (j : ℕ) (jp : 0 < j) (le : j ≤ d.val) :
      Rounded.cost n.val t.val j ≤ best.val ↔ Rounded.width n.val t.val ≤ j := by
    rw [bv]
    exact Rounded.before_crossing np tp dp lo hi jp le
  have right := (test d.val dp le_rfl).mp bv.ge
  obtain ⟨w, ties, wv⟩ :=
    tie_search n t best 1#u128 d np ns ts (by decide) ds (Rounded.width_pos _ _) right test
  exact ⟨d, best, w, find, run, ties, bv.trans (Rounded.crossing np tp dp lo hi), wv⟩

private theorem total (n t best : U128) (np : 0 < n.val) (ns : n.val ≤ U32.max)
    (tp : 0 < t.val) (ts : t.val ≤ U32.max) (bv : best.val = Rounded.envelope n.val t.val) :
    ∃ x y z k : U128, 2#u128 * t = ok x ∧ n + x = ok y ∧ y + best = ok z ∧
      z - 2#u128 = ok k ∧ (UScalar.cast .U64 k).val = n.val + 2*t.val + best.val - 2 := by
  have bound : best.val ≤ n.val + t.val := by
    rw [bv]
    simpa [Rounded.cost] using (Rounded.minimum n.val tp (show 0 < 1 by decide)).1
  obtain ⟨x, mul, xv⟩ := spec_imp_exists
    (U128.mul_spec (x := 2#u128) (y := t) (by scalar_tac))
  obtain ⟨y, add, yv⟩ := spec_imp_exists
    (U128.add_spec (x := n) (y := x) (by scalar_tac))
  obtain ⟨z, plus, zv⟩ := spec_imp_exists
    (U128.add_spec (x := y) (y := best) (by scalar_tac))
  obtain ⟨k, sub, kv, -⟩ := spec_imp_exists
    (U128.sub_spec (x := z) (y := 2#u128) (by scalar_tac))
  refine ⟨x,y,z,k,mul,add,plus,sub,?_⟩
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), kv, zv, yv, xv]
  rfl

/-- Both searches terminate, and the final casts preserve the exact price
and the smallest minimizing width. At zero credit take the entire suffix. -/
theorem plan_backtrack_spec (digits lies : U32) :
    ∃ k w, plan_backtrack digits lies = ok (k,w) ∧
      k.val = fixedCost digits.val lies.val w.val ∧
      w.val = if digits.val = 0 ∨ lies.val = 0 then digits.val
        else Rounded.width digits.val lies.val := by
  simp only [plan_backtrack, UScalar.eq_equiv, show (0#u32).val = 0 from rfl, lift, bind_tc_ok]
  split
  · rename_i empty
    exact ⟨_, _, rfl, by simp [fixedCost, empty], by simp [empty]⟩
  rename_i nonempty
  split
  · rename_i clean
    exact ⟨_, _, rfl, by simp [fixedCost, clean], by simp [clean]⟩
  rename_i live
  let widen := core.convert.num.FromU128U32.from
  have val (x : U32) : (widen x).val = x.val := core.convert.num.FromU128U32.from_val_eq x
  have small (x : U32) : (widen x).val ≤ U32.max := by rw [val]; scalar_tac
  have np : 0 < (widen digits).val := by rw [val]; omega
  have tp : 0 < (widen lies).val := by rw [val]; omega
  obtain ⟨d,best,width,find,run,ties,bv,wv⟩ :=
    searches _ _ np (small digits) tp (small lies)
  obtain ⟨x,y,z,k,mul,add,plus,sub,kv⟩ :=
    total _ _ _ np (small digits) tp (small lies) bv
  have fits := (Rounded.width_le np (widen lies).val).trans (small digits)
  have cast : (UScalar.cast .U32 width).val = width.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [widen] at find run ties mul add
  simp only [find, Aeneas.Std.uncurry, run, ties, bind_tc_ok, mul, add, plus, sub]
  rw [val, val, bv, val, val] at kv
  rw [val, val] at wv
  refine ⟨_, _, rfl, ?_, by simp [cast, wv, nonempty, live]⟩
  rw [kv, cast, wv, fixedCost, if_neg (by simp [nonempty, live]), Rounded.envelope,
    Rounded.cost, Nat.add_mul]
  omega

/-- The output at every extension agrees with the global stack policy,
including its tie rule. Its initial budget beats or ties every fixed bound. -/
theorem positive {digits lies w : U32} {k : U64}
    (np : 0 < digits.val) (tp : 0 < lies.val) (run : plan_backtrack digits lies = ok (k,w)) :
    w.val = Rounded.budget.width digits.val lies.val ∧
    k.val = Rounded.budget.price digits.val lies.val - 1 ∧
    ∀ d > 0, k.val ≤ fixedCost digits.val lies.val d := by
  obtain ⟨k',w',exec,price,width⟩ := plan_backtrack_spec digits lies
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
  simp only [fixedCost, np.ne', tp.ne', or_self, if_false] at price width
  refine ⟨width, ?_, fun d dp => ?_⟩
  · rw [price, width]
    simp only [Rounded.budget, Rounded.price, if_neg tp.ne', Rounded.envelope, Rounded.cost,
      Nat.add_mul]
    omega
  · rw [price, width, fixedCost, if_neg (by omega)]
    have best := (Rounded.minimum digits.val tp dp).1
    unfold Rounded.envelope Rounded.cost at best
    rw [Nat.add_mul, Nat.add_mul]
    omega

/-- The returned question count applies to a uniform start. Erasures
consume additional probes without changing the stack. -/
theorem sufficient {Q : Type*} {ask : Q → Word → Prop} {digits lies w : U32} {k : U64}
    (sel : Selects ask digits.val) (run : plan_backtrack digits lies = ok (k,w)) (u : ℕ) :
    Sequential ask {x | x.length = digits.val} (k.val + u) u lies.val := by
  by_cases edge : digits.val = 0 ∨ lies.val = 0
  · obtain ⟨k',w',exec,price,_⟩ := plan_backtrack_spec digits lies
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
    rw [price]
    simpa only [fixedCost, if_pos edge] using fixed sel (show 0 < 1 by decide) lies.val u
  have np : 0 < digits.val := by omega
  have tp : 0 < lies.val := by omega
  rw [(positive np tp run).2.1]
  exact adaptive_pos sel Rounded.budget np tp u

end Max.BacktrackCapture
