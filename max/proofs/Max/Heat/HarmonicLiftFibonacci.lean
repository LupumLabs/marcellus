import Max.Heat.HarmonicLiftFrontierPolicy
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Card

/-!
# Fibonacci thresholds for truthful prefix search

A prefix probe cannot bisect every support. The first support that can
exceed k probes has exactly fib (k+3) leaves, at every height above k.
-/

namespace Max.HarmonicLiftFibonacci

open HarmonicLiftBatches HarmonicLiftFrontier
open Nat (fib)

set_option autoImplicit false

variable {i k m n x y : ℕ}

/-- Charge for a demand in a block of capacity 2^m. Crossing the
halfway point costs the next Fibonacci threshold, with a credit
against the excess demand. -/
def charge : ℕ → ℕ → ℕ
  | 0, x => x
  | m+1, x =>
    if x ≤ 2^m then charge m x
    else fib (m+3) + (charge m (x-2^m) - fib (m+1))

private theorem fib_step (m : ℕ) : fib (m+3) = fib (m+1) + fib (m+2) :=
  Nat.fib_add_two

private theorem next_fib (m : ℕ) : fib (m+1+3) = fib (m+2) + fib (m+3) :=
  Nat.fib_add_two

private theorem endpoint (m : ℕ) : charge m (2^m) + 1 = fib (m+3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have p := Nat.two_pow_pos m
    have := fib_step m
    have := next_fib m
    have := Nat.fib_pos.mpr (show 0 < m+2 by omega)
    rw [charge, Nat.pow_succ, if_neg (by omega : ¬2^m*2 ≤ 2^m),
      show 2^m*2-2^m = 2^m by omega]
    omega

private theorem positive (h : 0 < x) : 0 < charge m x := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [charge]
    have := Nat.fib_pos.mpr (show 0 < m+3 by omega)
    split <;> omega

private theorem crossed (lo : 2^k < x) (hi : x ≤ 2^m) : fib (k+3) ≤ charge m x := by
  have km := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_le hi)
  induction m, km using Nat.le_induction with
  | base => rw [charge, if_neg lo.not_ge]; omega
  | succ m lt ih =>
    rw [charge]
    split
    · exact ih ‹_›
    exact le_trans (Nat.fib_mono (by omega : k+3 ≤ m+3)) (Nat.le_add_right ..)

private theorem overflow (a : x ≤ 2^m) (b : y ≤ 2^m) (big : 2^m < x+y) :
    fib (m+3) ≤ charge m x + charge m y := by
  induction m generalizing x y with
  | zero =>
    simp only [pow_zero] at a b big
    change 2 ≤ x+y
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at a b big
    rw [charge, charge]
    have := fib_step m
    have := next_fib m
    split <;> split
    · omega
    · have := ih (x := x) (y := y-2^m) (by omega) (by omega) (by omega)
      omega
    · have := ih (x := x-2^m) (y := y) (by omega) (by omega) (by omega)
      omega
    omega

private theorem large_child (big : 2^m < x+y) (order : y ≤ x) (a : x ≤ 2^m) :
    fib (m+3) ≤ charge m x + fib (m+1) := by
  cases m with
  | zero =>
    change 1 < x+y at big
    change 2 ≤ x+1
    omega
  | succ m =>
    rw [Nat.pow_succ] at big
    have := crossed (k := m) (by omega : 2^m < x) a
    rw [next_fib m, show m+1+1=m+2 by rfl]
    omega

/-- Taking a top slot from one of the children increases the charge
by at most what it would have cost to attach the other child below. -/
private theorem take_top (a : 2^m ≤ x) (room : x+y ≤ 2^(m+1))
    (ih : charge m (merge m (x-2^m) y) ≤ charge m (x-2^m) + charge m y) :
    charge (m+1) (2^m + merge m (x-2^m) y) ≤ charge (m+1) x + charge (m+1) y := by
  rw [Nat.pow_succ] at room
  have b : y ≤ 2^m := by omega
  rw [charge, charge, charge, if_pos b, Nat.add_sub_cancel_left]
  have := endpoint m
  have := Nat.fib_pos.mpr (show 0 < m+1 by omega)
  by_cases eq : x = 2^m
  · subst x
    rw [Nat.sub_self, merge_zero b, if_pos le_rfl]
    by_cases z : y = 0
    · subst y
      simp
    have := positive (m := m) (by omega : 0 < y)
    split <;> omega
  have h := (merge_bounds (i := m) (x := x-2^m) (y := y) (by omega)).1
  rw [if_neg (by omega : ¬x ≤ 2^m), if_neg (by omega : ¬2^m + merge m (x-2^m) y ≤ 2^m)]
  omega

/-- No binary fork can create more charge than its children pay. -/
theorem charge_merge (room : x+y ≤ 2^m) :
    charge m (merge m x y) ≤ charge m x + charge m y := by
  induction m generalizing x y with
  | zero => exact le_rfl
  | succ m ih =>
    by_cases fit : x+y ≤ 2^m
    · rw [merge, if_pos fit, charge, if_pos (merge_bounds fit).2,
        charge, if_pos (by omega : x ≤ 2^m), charge, if_pos (by omega : y ≤ 2^m)]
      exact ih fit
    rw [merge, if_neg fit]
    by_cases l : 2^m ≤ x
    · rw [if_pos l]
      exact take_top l room (ih (by rw [Nat.pow_succ] at room; omega))
    by_cases r : 2^m ≤ y
    · have sub : x+(y-2^m) ≤ 2^m := by rw [Nat.pow_succ] at room; omega
      rw [if_neg l,if_pos r,merge_comm sub, Nat.add_comm (charge (m+1) x)]
      exact take_top r (by rwa [Nat.add_comm]) (ih (by omega))
    have extra := overflow (by omega : x ≤ 2^m) (by omega : y ≤ 2^m) (by omega)
    rw [if_neg l, if_neg r, charge, if_neg (by omega : ¬2^m + min x y ≤ 2^m),
      Nat.add_sub_cancel_left, charge, if_pos (by omega : x ≤ 2^m), charge,
      if_pos (by omega : y ≤ 2^m)]
    rcases le_total x y with h | h
    · have := large_child (by omega : 2^m < y+x) h (by omega)
      rw [min_eq_left h]
      omega
    have := large_child (by omega : 2^m < x+y) h (by omega)
    rw [min_eq_right h]
    omega

variable {p : Word} {live : Word → Bool}

theorem count_bound (live : Word → Bool) (p : Word) (m : ℕ) :
    (region live p m).Finite ∧ charge m (demand live p m) ≤ (region live p m).ncard := by
  induction m generalizing p with
  | zero =>
    have eq : region live p 0 = if live p then {p} else ∅ := by
      ext x
      simp [region,extensions]
      grind
    rw [eq,demand,charge]
    split <;> simp
  | succ m ih =>
    obtain ⟨fl,l⟩ := ih (p ++ [false])
    obtain ⟨fr,r⟩ := ih (p ++ [true])
    have a := demand_bound live (p ++ [false]) m
    have b := demand_bound live (p ++ [true]) m
    rw [region_succ, demand]
    refine ⟨fl.union fr, ?_⟩
    rw [Set.ncard_union_eq ((children_disjoint p m).mono (fun _ h => h.1) (fun _ h => h.1)) fl fr]
    refine (charge_merge (by rw [Nat.pow_succ]; omega)).trans ?_
    rw [charge, if_pos a, charge, if_pos b]
    exact Nat.add_le_add l r

variable {Q : Type*} {ask : Q → Word → Prop}

theorem sufficient (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (small : (region live p m).ncard < fib (k+3)) :
    Solves ask k (region live p m) := by
  rw [exact_budget model sel len]
  by_contra! bad
  exact small.not_ge ((crossed bad (demand_bound live p m)).trans (count_bound live p m).2)

/-- Demands of the extremal trees. Adjacent demands add to one more
than the next capacity. -/
def peak : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(k+1) + 1 - peak k

private theorem peak_bounds (k : ℕ) : 0 < peak k ∧ peak k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [peak, Nat.pow_succ]
    omega

private theorem peak_pair (k : ℕ) : peak k + peak (k-1) = 2^k+1 := by
  cases k with
  | zero => rfl
  | succ k =>
    have := peak_bounds k
    rw [peak, Nat.succ_sub_one, Nat.pow_succ]
    omega

private theorem peak_merge (k : ℕ) :
    merge (k+1) (peak k) (peak (k-1)) = peak (k+1) := by
  have pair := peak_pair k
  have := peak_bounds k
  have := peak_bounds (k-1)
  have le : peak (k-1) ≤ peak k := by
    cases k with
    | zero => decide
    | succ k =>
      have := peak_bounds k
      rw [Nat.succ_sub_one, peak, Nat.pow_succ]
      omega
  rw [merge, if_neg (by omega : ¬peak k + peak (k-1) ≤ 2^k)]
  by_cases e : 2^k ≤ peak k
  · rw [if_pos e, Nat.sub_eq_zero_of_le (by omega), merge_zero (by omega)]
    rw [peak, Nat.pow_succ]
    omega
  rw [if_neg e, if_neg (by omega : ¬2^k ≤ peak (k-1)), min_eq_right le, peak, Nat.pow_succ]
  omega

/-- Build the extremal support in any sufficiently tall prefix.
Shorter children can be embedded without increasing their demand. -/
theorem extremal (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (le : k ≤ m) :
    ∃ s ⊆ extensions p m, s.Finite ∧ s.ncard = fib (k+2) ∧ Profile ask s (peak k) := by
  induction k using Nat.strong_induction_on generalizing m p with
  | h k ih =>
    cases k with
    | zero =>
      let w := p ++ List.replicate m false
      refine ⟨{w}, Set.singleton_subset_iff.mpr ⟨_, List.length_replicate, rfl⟩,
        Set.finite_singleton _, Set.ncard_singleton _, ?_⟩
      simpa [peak] using leaf (ask := ask) (s := {w}) Set.subsingleton_singleton
    | succ k =>
      obtain _ | m := m
      · omega
      have left : (p ++ [false]).length + m = n := by simp; omega
      have right : (p ++ [true]).length + m = n := by simp; omega
      obtain ⟨s, a, fs, cs, ps⟩ := ih k (by omega) left (by omega)
      obtain ⟨t, b, ft, ct, pt⟩ := ih (k-1) (by omega) right (by omega)
      refine ⟨s ∪ t, Set.union_subset (a.trans (child _ _ _)) (b.trans (child _ _ _)),
        fs.union ft, ?_, ?_⟩
      · rw [Set.ncard_union_eq ((children_disjoint _ _).mono a b) fs ft, cs, ct]
        cases k with
        | zero => decide
        | succ k =>
          rw [Nat.succ_sub_one, Nat.add_comm]
          exact Nat.fib_add_two.symm
      rw [← peak_merge]
      exact Profile.join ((siblings model sel len).sub a b) ps pt (by
        rw [peak_pair, Nat.pow_succ]
        have := Nat.two_pow_pos k
        omega)

/-- The first cardinality that can defeat k probes, with a matching
witness requiring exactly one more probe. -/
theorem sharp (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (lt : k < m) :
    (∀ s ⊆ extensions p m, s.ncard < fib (k+3) → Solves ask k s) ∧
    ∃ s ⊆ extensions p m, s.ncard = fib (k+3) ∧ ¬ Solves ask k s ∧ Solves ask (k+1) s := by
  classical
  constructor
  · intro s sub small
    let live : Word → Bool := fun x => decide (x ∈ s)
    have e : region live p m = s := by
      ext x
      simp [region,live,and_iff_right_of_imp (fun h => sub h)]
    rw [← e] at small ⊢
    exact sufficient model sel len small
  obtain ⟨s,sub,_,card,profile⟩ := extremal model sel len lt
  refine ⟨s,sub,card,?_,profile.solves.mpr (peak_bounds _).2⟩
  rw [profile.solves, peak, Nat.pow_succ]
  have := peak_bounds k
  omega

/-- Exact guarantee when only the ambient height and candidate cap are known. -/
theorem guarantee (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (cap : ℕ) :
    (∀ s ⊆ extensions p m, s.ncard ≤ cap → Solves ask k s) ↔
      m ≤ k ∨ cap < fib (k+3) := by
  classical
  by_cases h : m ≤ k
  · refine iff_of_true (fun s sub _ => ?_) (.inl h)
    let live : Word → Bool := fun x => decide (x ∈ s)
    have e : region live p m = s := by
      ext x
      simp [region,live,and_iff_right_of_imp (fun h => sub h)]
    rw [← e, exact_budget model sel len]
    exact (demand_bound live p m).trans (Nat.pow_le_pow_right (by decide) h)
  obtain ⟨all,s,sub,eq,bad,_⟩ := sharp model sel len (lt_of_not_ge h)
  exact ⟨fun win => .inr (by by_contra! large; exact bad (win s sub (by omega))),
    fun ok t ht small => all t ht (small.trans_lt (ok.resolve_left h))⟩

end Max.HarmonicLiftFibonacci
