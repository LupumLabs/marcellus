import Max.Heat.AdaptiveProbes
import Mathlib.Data.Fintype.Basic

/-!
# A nested state where the proposed first moves miss the optimum

In the prefix game, S(4,3,0) has a seven-probe strategy beginning
with 00. Even unrestricted six-probe continuations cannot rescue either
of the proposed first moves 0 and 0000. The fresh subtree is a leaf, so
it has no children. Optimality of the recurrence from uniform starting
states remains a separate question.
-/

namespace Max.PrefixExchange

open AdaptiveProbes

set_option autoImplicit false

/-- Leaves are m-bit words in lexicographic order. -/
abbrev Leaf (m : ℕ) := Fin (2 ^ m)

/-- A prefix is specified by the number of free low bits and the integer
written by its fixed high bits. Height m represents the empty prefix. -/
structure Query (m : ℕ) where
  height : Fin (m + 1)
  idx : Fin (2 ^ (m - height.val))

variable {m k : ℕ}

def ask (q : Query m) (x : Leaf m) : Prop :=
  x.val / 2 ^ q.height.val = q.idx.val

/-- All three subtrees are left-aligned. Membership in each contributes
one to the weight, including when boundaries coincide. -/
def nested (m r s : ℕ) (x : Leaf m) : ℕ :=
  1 + (if x.val < 2 ^ r then 1 else 0) + (if x.val < 2 ^ s then 1 else 0)

/-- Entire fresh or middle subtree, or either child of the fresh subtree. -/
def Restricted (r s : ℕ) (q : Query m) : Prop :=
  (q.idx.val = 0 ∧ (q.height.val = s ∨ q.height.val = r)) ∨
  (q.height.val + 1 = s ∧ q.idx.val < 2)

/-- The first query is fixed. Both continuations have full prefix access. -/
def First (w : Leaf m → ℕ) (q : Query m) (k : ℕ) : Prop :=
  ∀ b, Wins ask k 0 (update ask w q b)

/-- The proposed exchange principle at the optimum. A self-loop cannot
win with one fewer probe, and a terminal state cannot satisfy the premise. -/
def Exchange : Prop :=
  ∀ m r s k : ℕ, s ≤ r → r ≤ m →
    Wins ask (k+1) 0 (nested m r s) → ¬ Wins ask k 0 (nested m r s) →
    ∃ q, Restricted r s q ∧ First (nested m r s) q k

section Demand

variable {A Q : Type*} [Fintype A] {w : A → ℕ} {probe : Q → A → Prop}

/-- Number of length-k transcripts compatible with a candidate of weight t.
The two summands correspond to agreement and disagreement. -/
def ball : ℕ → ℕ → ℕ
  | 0, t => if 0 < t then 1 else 0
  | k+1, t => ball k t + ball k (t-1)

def demand (k : ℕ) (w : A → ℕ) : ℕ := ∑ x, ball k (w x)

theorem ball_zero (k : ℕ) : ball k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ball, ih]

theorem ball_le (k t : ℕ) : ball k t ≤ 2 ^ k := by
  induction k generalizing t with
  | zero => simp [ball]; split <;> decide
  | succ k ih =>
    rw [ball, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih t) (ih (t-1))

private theorem done_le (h : Done w) (k : ℕ) : demand k w ≤ 2 ^ k := by
  by_cases live : ∃ x, 0 < w x
  · obtain ⟨x, hx⟩ := live
    unfold demand
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · exact ball_le _ _
    intro y _ ne
    have hy : ¬ 0 < w y := fun pos => ne (h pos hx)
    rw [Nat.eq_zero_of_not_pos hy, ball_zero]
  push Not at live
  simp [demand, fun x => Nat.eq_zero_of_le_zero (live x), ball_zero]

private theorem done_of_demand (h : demand 0 w ≤ 1) : Done w := by
  classical
  intro x hx y hy
  by_contra ne
  have le := Finset.single_le_sum (f := fun z => ball 0 (w z)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ x⟩)
  unfold demand at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)] at h
  change 0 < w x at hx
  change 0 < w y at hy
  rw [ball, if_pos hx] at le
  rw [ball, if_pos hy] at h
  omega

theorem demand_split (probe : Q → A → Prop) (w : A → ℕ) (q : Q) (k : ℕ) :
    demand (k+1) w = demand k (update probe w q False) + demand k (update probe w q True) := by
  unfold demand
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : probe q x <;> simp [ball, update, hit, Nat.add_comm]

/-- The sphere bound holds for arbitrary adaptive probes, including early stops. -/
theorem demand_le (win : Wins probe k 0 w) : demand k w ≤ 2 ^ k := by
  induction k generalizing w with
  | zero => exact done_le win _
  | succ k ih =>
    rcases win with h | ⟨q, _, next⟩
    · exact done_le h _
    rw [demand_split probe w q k, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih (next False)) (ih (next True))

end Demand

/-- Executable version of the update, with no permutation of the leaves. -/
private def child (w : Leaf m → ℕ) (q : Query m) (b : Bool) (x : Leaf m) : ℕ :=
  if decide (x.val / 2 ^ q.height.val = q.idx.val) = b then w x else w x - 1

private theorem child_eq (w : Leaf m → ℕ) (q : Query m) (b : Bool) :
    child w q b = update ask w q (b = true) := by
  funext x
  by_cases hit : x.val / 2 ^ q.height.val = q.idx.val <;>
    cases b <;> simp [child, update, ask, hit]

private theorem no_eq (w : Leaf m → ℕ) (q : Query m) :
    update ask w q False = child w q false := by simp [child_eq]

private theorem yes_eq (w : Leaf m → ℕ) (q : Query m) :
    update ask w q True = child w q true := by simp [child_eq]

/-- The three prefix names used at the root. -/
def middle : Query 4 := ⟨3, 0⟩  -- 0
def fresh : Query 4 := ⟨0, 0⟩   -- 0000
def quarter : Query 4 := ⟨2, 0⟩ -- 00

abbrev state := nested 4 3 0

/-- Two affirmative replies to legal prefix probes give this exact state,
starting from the full two-lie game. -/
theorem reachable :
    update ask (update ask (initial Set.univ 2) middle True) fresh True = state := by
  rw [yes_eq, yes_eq, show initial (Set.univ : Set (Leaf 4)) 2 = fun _ => 3 by
    funext x
    simp [initial]]
  exact funext (by decide +kernel)

section Upper

/-- Stop, or probe with the negative subtree first. -/
private inductive Plan where
  | stop
  | probe (q : Query 4) (no yes : Plan)

private def check : ℕ → (Leaf 4 → ℕ) → Plan → Bool
  | _, w, .stop => decide (demand 0 w ≤ 1)
  | 0, _, .probe .. => false
  | k+1, w, .probe q no yes => check k (child w q false) no && check k (child w q true) yes

private theorem both {w : Leaf 4 → ℕ} {q : Query 4}
    (no : Wins ask k 0 (child w q false)) (yes : Wins ask k 0 (child w q true)) :
    First w q k := by
  intro b
  by_cases h : b
  · simpa only [yes_eq, show b = True from eq_true h] using yes
  simpa only [no_eq, show b = False from eq_false h] using no

private theorem sound {w : Leaf 4 → ℕ} {t : Plan} (h : check k w t = true) :
    Wins ask k 0 w := by
  induction t generalizing k w with
  | stop =>
    rw [check] at h
    exact done (done_of_demand (of_decide_eq_true h))
  | probe q no yes hn hy =>
    cases k with
    | zero => simp [check] at h
    | succ k =>
      rw [check] at h
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      exact step q (both (hn a) (hy b))

-- These trees were found by testing moves with exact/exact_game.py.
-- Only the literal probes enter the proof. The checker recomputes both
-- updates at every node in the original leaf order.
private def lastProbe (i : Fin 16) : Plan := .probe ⟨0, i⟩ .stop .stop
private def repeatZero : Plan := .probe ⟨0, 0⟩ (lastProbe 0) .stop

private def shared : Plan :=
  .probe ⟨2, 0⟩
    (.probe ⟨1, 2⟩ (.probe ⟨2, 0⟩ (lastProbe 6) .stop) (lastProbe 4))
    (.probe ⟨1, 0⟩ (.probe ⟨1, 0⟩ (lastProbe 2) .stop) repeatZero)

private def noPlan : Plan :=
  .probe ⟨2, 1⟩
    (.probe ⟨3, 0⟩
      (.probe ⟨2, 2⟩
        (.probe ⟨1, 6⟩ (.probe ⟨3, 0⟩ (lastProbe 14) .stop) (lastProbe 12))
        (.probe ⟨1, 4⟩ (lastProbe 10) (lastProbe 8)))
      shared)
    (.probe ⟨1, 2⟩
      (.probe ⟨1, 3⟩
        (.probe ⟨1, 2⟩ (.probe ⟨2, 0⟩ (lastProbe 6) .stop) (lastProbe 4))
        (.probe ⟨0, 6⟩ (.probe ⟨0, 6⟩ .stop (lastProbe 6)) (.probe ⟨0, 6⟩ (lastProbe 6) .stop)))
      (.probe ⟨0, 4⟩
        (.probe ⟨1, 2⟩ (.probe ⟨1, 2⟩ (lastProbe 6) .stop) (.probe ⟨0, 4⟩ .stop (lastProbe 4)))
        (.probe ⟨0, 4⟩ (lastProbe 4) .stop)))

private def yesPlan : Plan :=
  .probe ⟨1, 0⟩
    (.probe ⟨1, 1⟩
      shared
      (.probe ⟨0, 2⟩
        (.probe ⟨0, 3⟩ (.probe ⟨1, 0⟩ (lastProbe 2) .stop) .stop)
        (.probe ⟨0, 2⟩ (lastProbe 2) .stop)))
    (.probe ⟨0, 0⟩
      (.probe ⟨0, 0⟩
        (.probe ⟨1, 0⟩ (.probe ⟨1, 0⟩ (lastProbe 2) .stop) (.probe ⟨0, 0⟩ .stop (lastProbe 0)))
        repeatZero)
      (.probe ⟨0, 0⟩ repeatZero .stop))

theorem quarter_wins : First state quarter 6 := by
  apply both
  · exact sound (t := noPlan) (by decide +kernel)
  · exact sound (t := yesPlan) (by decide +kernel)

end Upper

/-- The unrestricted value of S(4,3,0) is exactly seven. -/
theorem exact_budget : Wins ask k 0 state ↔ 7 ≤ k := by
  constructor
  · intro win
    by_contra! lt
    have bound := demand_le (win.pad (m := 6) (by omega))
    rw [show demand 6 state = 79 by decide +kernel] at bound
    exact (by decide : ¬ 79 ≤ 2 ^ 6) bound
  exact (step quarter quarter_wins).pad

theorem middle_fails : ¬ Wins ask 6 0 (update ask state middle True) := by
  intro win
  have bound := demand_le win
  rw [yes_eq, show demand 6 (child state middle true) = 71 by decide +kernel] at bound
  exact (by decide : ¬ 71 ≤ 2 ^ 6) bound

/-- After no to 0000, the first eight weights are two and the rest one.
Selecting `a` leaves of weight two and `b` of weight one gives affirmative
demand `8 + 5a + b`. Check all 31 prefixes, including the empty prefix. -/
private theorem no_bisection (q : Query 4) :
    demand 5 (child (child state fresh false) q true) ≠ 32 := by
  have all : ∀ h : Fin 5, ∀ i : Fin (2 ^ (4 - h.val)),
      demand 5 (child (child state fresh false) ⟨h, i⟩ true) ≠ 32 := by decide +kernel
  exact all q.height q.idx

theorem fresh_fails : ¬ Wins ask 6 0 (update ask state fresh False) := by
  rw [no_eq]
  intro win
  have tight : demand 6 (child state fresh false) = 64 := by decide +kernel
  rcases win with h | ⟨q, _, next⟩
  · exact (by decide +kernel : ¬ demand 0 (child state fresh false) ≤ 2 ^ 0) (done_le h 0)
  rw [demand_split ask _ q 5] at tight
  have bisect (a b : ℕ) (sum : a + b = 64) (no : a ≤ 32) (yes : b ≤ 32) : b = 32 := by omega
  apply no_bisection q
  rw [← yes_eq]
  exact bisect _ _ tight (demand_le (next False)) (demand_le (next True))

theorem restricted_fails (q : Query 4) (h : Restricted 3 0 q) : ¬ First state q 6 := by
  obtain ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ := q
  change (i = 0 ∧ (d = 0 ∨ d = 3)) ∨ (d + 1 = 0 ∧ i < 2) at h
  rcases h with ⟨rfl, rfl | rfl⟩ | impossible
  · exact fun both => fresh_fails (both False)
  · exact fun both => middle_fails (both True)
  omega

theorem not_exchange : ¬ Exchange := by
  intro exchange
  obtain ⟨q, allowed, win⟩ := exchange 4 3 0 6 (by decide) (by decide)
    (exact_budget.mpr le_rfl) (fun h => (by decide : ¬ 7 ≤ 6) (exact_budget.mp h))
  exact restricted_fails q allowed win

end Max.PrefixExchange
