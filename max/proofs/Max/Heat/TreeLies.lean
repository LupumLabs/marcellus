import Max.Heat.AdaptiveProbes
import Max.Heat.BatchedProbes

/-!
# The cost of one lie on a binary tree

Answer no whenever the probe splits the fresh tree. The first such reply
leaves every leaf of the other child alive with at most one lie spent.
Later splits of the fresh tree miss that sibling, so it survives until
a probe fails to make progress.
These runs have decreasing maximum lengths, giving a triangular bound.
-/

namespace Max.TreeLies

open AdaptiveProbes BatchedProbes
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n k a : ℕ} {w : A → ℕ} {s : Set A}

/-- A complete tree supplies a full set of distinct candidates. -/
theorem leaves (tree : Tree ask n s) :
    ∃ f : Finset A, (f : Set A) ⊆ s ∧ f.card = 2^n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := tree
    exact ⟨{x}, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨l, r, ls, rs, dis, tl, tr, _⟩ := tree
    obtain ⟨u, ul, cu⟩ := ih tl
    obtain ⟨v, vr, cv⟩ := ih tr
    have sep : Disjoint u v := Finset.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp dis (ul hu) (vr hv)
    refine ⟨u ∪ v, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset (ul.trans ls) (vr.trans rs)
    rw [Finset.card_union_of_disjoint sep, cu, cv, Nat.pow_succ, Nat.mul_two]

theorem nonempty (tree : Tree ask n s) : s.Nonempty := by
  obtain ⟨f, sub, eq⟩ := leaves tree
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < f.card from eq.symm ▸ Nat.pow_pos (by decide))
  exact ⟨x, sub hx⟩

/-- Even truthful answer paths must distinguish every live candidate. -/
theorem count (win : Wins ask k 0 w) (f : Finset A) (live : ∀ x ∈ f, 0 < w x) :
    f.card ≤ 2^k := by
  have stop {w : A → ℕ} {f : Finset A} (live : ∀ x ∈ f, 0 < w x) (h : Done w) : f.card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hx hy => h (live _ hx) (live _ hy)
  induction k generalizing w f with
  | zero => exact stop live win
  | succ k ih =>
    rcases win with h | ⟨q, _, next⟩
    · exact (stop live h).trans (Nat.pow_pos (by decide))
    have yes := ih (next True) (f.filter (ask q)) (by
      intro x hx
      obtain ⟨xf, xq⟩ := Finset.mem_filter.mp hx
      simpa [update, xq] using live x xf)
    have no := ih (next False) (f.filter fun x => ¬ask q x) (by
      intro x hx
      obtain ⟨xf, xq⟩ := Finset.mem_filter.mp hx
      simpa [update, xq] using live x xf)
    rw [← Finset.card_filter_add_card_filter_not (ask q), Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add yes no

private theorem height (tree : Tree ask n s) (live : ∀ x ∈ s, 0 < w x)
    (win : Wins ask k 0 w) : n ≤ k := by
  obtain ⟨f, sub, eq⟩ := leaves tree
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← eq]
  exact count win f fun x hx => live x (sub hx)

private theorem extra (tree : Tree ask n s) (live : ∀ x ∈ s, 0 < w x)
    {z : A} (out : z ∉ s) (pos : 0 < w z) (win : Wins ask k 0 w) : n < k := by
  obtain ⟨f, sub, eq⟩ := leaves tree
  have bound := count win (insert z f) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact pos
    exact live x (sub hx))
  rw [Finset.card_insert_of_notMem (fun h => out (sub h)), eq] at bound
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound

def Apart (ask : Q → A → Prop) (l r : Set A) : Prop :=
  Disjoint l r ∧ ∀ q, (∃ x ∈ l, ask q x) → (∃ y ∈ r, ask q y) → ∀ z ∈ l ∪ r, ask q z

/-- A probe is constant on a full-height subtree, or it hits only one
of the two children. -/
theorem query (tree : Tree ask n s) (q : Q) :
    (∃ u ⊆ s, Tree ask n u ∧ ∃ b : Prop, ∀ x ∈ u, ask q x = b) ∨
    (∃ m, n = m+1 ∧ ∃ u v, u ⊆ s ∧ v ⊆ s ∧ Apart ask u v ∧
      Tree ask m u ∧ Tree ask m v ∧ (∀ x ∈ u, ¬ask q x) ∧ ∃ y ∈ v, ask q y) := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := tree
    exact .inl ⟨{x}, Set.singleton_subset_iff.mpr hx, ⟨x, rfl⟩, ask q x, by simp⟩
  | succ n =>
    obtain ⟨u, v, us, vs, dis, tu, tv, cross⟩ := tree
    have full : Tree ask (n+1) (u ∪ v) :=
      ⟨u, v, Set.subset_union_left, Set.subset_union_right, dis, tu, tv, cross⟩
    by_cases l : ∃ x ∈ u, ask q x
    · by_cases r : ∃ y ∈ v, ask q y
      · exact .inl ⟨_, Set.union_subset us vs, full, True, fun x hx => eq_true (cross q l r x hx)⟩
      have rev : Apart ask v u := ⟨dis.symm, fun q h g z hz =>
        cross q g h z (by rwa [Set.union_comm])⟩
      exact .inr ⟨n, rfl, v, u, vs, us, rev, tv, tu, fun x hx h => r ⟨x, hx, h⟩, l⟩
    by_cases r : ∃ y ∈ v, ask q y
    · exact .inr ⟨n, rfl, u, v, us, vs, ⟨dis, cross⟩, tu, tv, fun x hx h => l ⟨x, hx, h⟩, r⟩
    refine .inl ⟨_, Set.union_subset us vs, full, False, fun x hx => eq_false fun h => ?_⟩
    exact hx.elim (fun hu => l ⟨x, hu, h⟩) (fun hv => r ⟨x, hv, h⟩)

/-- An extra fresh candidate costs two bits beyond the live tree's height.
If the query splits that tree, a negative answer preserves the outsider. -/
private theorem fresh_outsider (tree : Tree ask n s) (live : ∀ x ∈ s, 0 < w x)
    {z : A} (out : z ∉ s) (fresh : 1 < w z)
    (apart : ∀ q, ask q z → (∃ x ∈ s, ask q x) → ∀ x ∈ s, ask q x)
    (win : Wins ask k 0 w) : n + 2 ≤ k := by
  induction k generalizing s n w with
  | zero => exact (Nat.not_lt_zero _ (extra tree live out (by omega) win)).elim
  | succ k ih =>
    rcases win with h | ⟨q, _, next⟩
    · exact (Nat.not_lt_zero _ (extra tree live out (by omega) (k := 0) h)).elim
    rcases query tree q with ⟨u, us, tu, b, same⟩ |
      ⟨m, rfl, u, v, us, vs, _, tu, _, miss, y, hy, yes⟩
    · have bound := extra tu (w := update ask w q b) (fun x hx => by
        rw [update, if_pos (same x hx)]
        exact live x (us hx)) (fun h => out (us h)) (by unfold update; split <;> omega) (next b)
      omega
    obtain ⟨x, hx⟩ := nonempty tu
    have no : ¬ask q z := fun h => miss x hx (apart q h ⟨y, vs hy, yes⟩ x (us hx))
    have bound := ih tu (w := update ask w q False) (fun x hx => by
      simpa [update, miss x hx] using live x (us hx)) (fun h => out (us h))
      (by simpa [update, no]) (fun p h hit x hx =>
        apart p h (hit.imp fun _ a => ⟨us a.1, a.2⟩) x (us hx)) (next False)
    omega

/-- Number of fresh digits affordable with e extra probes. -/
def capacity : ℕ → ℕ
  | 0 => 0
  | e+1 => capacity e + e

theorem twice_capacity (e : ℕ) : 2 * capacity e = e * (e-1) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [capacity, Nat.mul_add, ih, Nat.succ_sub_one, Nat.succ_mul e e, Nat.mul_sub, Nat.mul_one]
    have le : e ≤ e*e := by
      cases e with
      | zero => exact le_rfl
      | succ e => exact Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- The first negative answer of a run leaves a spare subtree at its
original height, even as the fresh subtree gets smaller. -/
private def Spare (ask : Q → A → Prop) (w : A → ℕ) (s : Set A) (n a : ℕ) : Prop :=
  a = 0 ∨ ∃ b v, b + 1 = n + a ∧ Apart ask s v ∧ Tree ask b v ∧ ∀ y ∈ v, 0 < w y

private theorem run_bound (tree : Tree ask n s) (fresh : ∀ x ∈ s, 1 < w x)
    (spare : Spare ask w s n a) (win : Wins ask k 0 w) : a ≤ k - n - 1 := by
  rcases spare with rfl | ⟨b, v, size, apart, tv, live⟩
  · exact Nat.zero_le _
  obtain ⟨x, hx⟩ := nonempty tree
  have bound := fresh_outsider tv live (Set.disjoint_left.mp apart.1 hx) (fresh x hx)
    (fun q h hit y hy => apart.2 q ⟨x, hx, h⟩ hit y (.inr hy)) win
  omega

private theorem triangular (tree : Tree ask n s) (fresh : ∀ x ∈ s, 1 < w x)
    (spare : Spare ask w s n a) (win : Wins ask k 0 w) : n + a ≤ capacity (k-n) := by
  induction k generalizing w n s a with
  | zero =>
    have h := height tree (fun x hx => Nat.lt_trans (by decide) (fresh x hx)) win
    have r := run_bound tree fresh spare win
    omega
  | succ k ih =>
    have r := run_bound tree fresh spare win
    rcases win with h | ⟨q, _, next⟩
    · have zero := height tree (fun x hx => Nat.lt_trans (by decide) (fresh x hx)) (k := 0) h
      have none := run_bound tree fresh spare (k := 0) h
      omega
    rcases query tree q with ⟨u, us, tu, b, same⟩ |
      ⟨m, rfl, u, v, us, vs, apart, tu, tv, miss, y, hy, yes⟩
    · have new (x) (hx : x ∈ u) : 1 < update ask w q b x := by
        rw [update, if_pos (same x hx)]
        exact fresh x (us hx)
      have enough := height tu (fun x hx => Nat.lt_trans (by decide) (new x hx)) (next b)
      have bound := ih tu new (.inl rfl) (next b)
      rw [show k+1-n = (k-n)+1 by omega, capacity]
      omega
    have new (x) (hx : x ∈ u) : 1 < update ask w q False x := by
      simpa [update, miss x hx] using fresh x (us hx)
    have keep : Spare ask (update ask w q False) u m (a+1) := by
      right
      rcases spare with rfl | ⟨b, z, size, cross, tz, live⟩
      · refine ⟨m, v, by omega, apart, tv, fun x hx => ?_⟩
        have := fresh x (vs hx)
        unfold update
        split <;> omega
      have sep : Apart ask u z := ⟨cross.1.mono_left us, fun p a h x hx =>
        cross.2 p (a.imp fun _ g => ⟨us g.1, g.2⟩) h x
          (Set.union_subset_union us Set.Subset.rfl hx)⟩
      refine ⟨b, z, by omega, sep, tz, fun x hx => ?_⟩
      obtain ⟨l, hl⟩ := nonempty tu
      have no : ¬ask q x := fun h =>
        miss l hl (cross.2 q ⟨y, vs hy, yes⟩ ⟨x, hx, h⟩ l (.inl (us hl)))
      simpa [update, no] using live x hx
    have bound := ih tu new keep (next False)
    rw [Nat.succ_sub_succ_eq_sub]
    omega

/-- A surviving tree with at least one lie left on each leaf. -/
theorem weighted (tree : Tree ask n s) (fresh : ∀ x ∈ s, 1 < w x)
    (win : Wins ask k 0 w) : n ≤ k ∧ n ≤ capacity (k-n) :=
  ⟨height tree (fun x hx => Nat.lt_trans (by decide) (fresh x hx)) win,
    triangular tree fresh (.inl rfl) win⟩

/-- A fresh subtree and a separate live subtree force both the extra
question and the triangular bound at the fresh subtree's overhead. -/
theorem weighted_apart {b : ℕ} {v : Set A} (tree : Tree ask n s)
    (fresh : ∀ x ∈ s, 1 < w x) (apart : Apart ask s v) (tv : Tree ask b v)
    (live : ∀ y ∈ v, 0 < w y) (le : n ≤ b+1) (win : Wins ask k 0 w) :
    b+2 ≤ k ∧ b+1 ≤ capacity (k-n) := by
  obtain ⟨x, hx⟩ := nonempty tree
  refine ⟨fresh_outsider tv live (Set.disjoint_left.mp apart.1 hx) (fresh x hx)
    (fun q h hit y hy => apart.2 q ⟨x, hx, h⟩ hit y (.inr hy)) win, ?_⟩
  have spare : Spare ask w s n (b+1-n) := .inr ⟨b, v, by omega, apart, tv, live⟩
  simpa only [Nat.add_sub_of_le le] using triangular tree fresh spare win

/-- Any strategy tolerating at least one hidden error has at most
e(e−1)/2 digits of capacity at overhead e, in addition to erasures. -/
theorem necessary {u t : ℕ} (tree : Tree ask n s) (pos : 0 < n) (lies : 0 < t)
    (sol : Sequential ask s k u t) : n + u ≤ k ∧ n ≤ capacity (k-u-n) := by
  have fresh (x) (hx : x ∈ s) : 1 < initial s t x := by simp [initial, hx, lies]
  have live (x) (hx : x ∈ s) : 0 < initial s t x := by simp [initial, hx]
  have hard : ¬Done (initial s t) := fun h => pos.not_ge (height tree live (k := 0) h)
  obtain ⟨_, clean⟩ := Wins.strip sol hard
  obtain ⟨h, bound⟩ := weighted tree fresh clean
  exact ⟨by omega, bound⟩

end Max.TreeLies
