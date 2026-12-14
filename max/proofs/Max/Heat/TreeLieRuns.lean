import Max.Heat.TreeLies

/-! # The first probe that stops splitting a fresh subtree

A single adversarial run gives two necessary budgets. Before its last
probe all original levels retain one fewer lie. Afterwards the remaining
subtree still has its full allowance. -/

namespace Max.TreeLies

open AdaptiveProbes BatchedProbes

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n m k t : ℕ} {w : A → ℕ} {s : Set A}

/-- A full-height witness in a winning state. Other leaves are immaterial. -/
def Feasible (ask : Q → A → Prop) (t n k : ℕ) : Prop :=
  ∃ s w, Tree ask n s ∧ (∀ x ∈ s, t < w x) ∧ Wins ask k 0 w

theorem Feasible.height (win : Feasible ask t n k) : n ≤ k := by
  obtain ⟨s, w, tree, live, ok⟩ := win
  obtain ⟨f, sub, card⟩ := leaves tree
  have bound := count ok f (fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le _) (live x (sub hx)))
  rw [card] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Each choice of a full-height fresh witness leaves an original-height
tree. Its leaves outside the witness have spent at most one lie and are
missed by every probe splitting the fresh region. -/
private def Retained (t : ℕ) (ask : Q → A → Prop) (n m : ℕ) (s : Set A) (w : A → ℕ) : Prop :=
  ∀ v ⊆ s, Tree ask m v → ∃ a, Tree ask n a ∧ ∀ x ∈ a, x ∈ v ∨
    t < w x ∧ ∀ q, ask q x → (∃ y ∈ s, ask q y) → ∀ z ∈ s, ask q z

private theorem start : Retained t ask n n s w :=
  fun a _ tree => ⟨a, tree, fun _ hx => .inl hx⟩

private theorem retain {u v : Set A} {q : Q}
    (old : Retained t ask n (m+1) s w) (fresh : ∀ x ∈ s, t+1 < w x)
    (us : u ⊆ s) (vs : v ⊆ s) (apart : TreeLies.Apart ask u v)
    (tu : Tree ask m u) (tv : Tree ask m v)
    (miss : ∀ x ∈ u, ¬ask q x) (hit : ∃ y ∈ v, ask q y) :
    Retained t ask n m u (update ask w q False) := by
  intro r sub tree
  have both : Tree ask (m+1) (r ∪ v) :=
    ⟨r, v, Set.subset_union_left, Set.subset_union_right, apart.1.mono_left sub, tree, tv,
      fun p l r z hz => apart.2 p (l.imp fun _ h => ⟨sub h.1, h.2⟩) r z
        (Set.union_subset_union sub Set.Subset.rfl hz)⟩
  obtain ⟨a, ta, keep⟩ := old _ (Set.union_subset (sub.trans us) vs) both
  refine ⟨a, ta, fun x hx => ?_⟩
  rcases keep x hx with (ht | hv) | ⟨live, cross⟩
  · exact .inl ht
  · refine .inr ⟨?_, fun p yes l z hz => apart.2 p l ⟨x, hv, yes⟩ z (.inl hz)⟩
    have := fresh x (vs hv)
    unfold update
    split <;> omega
  obtain ⟨z, hz⟩ := TreeLies.nonempty tu
  have no : ¬ask q x := fun yes =>
    miss z hz (cross q yes (hit.imp fun _ h => ⟨vs h.1, h.2⟩) z (us hz))
  exact .inr ⟨by simpa [update, no], fun p yes l y hy =>
    cross p yes (l.imp fun _ h => ⟨us h.1, h.2⟩) y (us hy)⟩

private theorem run (tree : Tree ask m s) (fresh : ∀ x ∈ s, t+1 < w x)
    (old : Retained t ask n m s w) (win : Wins ask k 0 w) (pos : 0 < n) :
    ∃ d ≤ m, d < k ∧ Feasible ask t n (k-d) ∧ Feasible ask (t+1) (m-d) (k-d-1) := by
  induction k generalizing m s w with
  | zero =>
    obtain ⟨a, ta, keep⟩ := old s Set.Subset.rfl tree
    have ok : Feasible ask t n 0 :=
      ⟨a, w, ta, fun x hx => (keep x hx).elim (fun h => Nat.lt_of_succ_lt (fresh x h)) And.left, win⟩
    exact (pos.not_ge ok.height).elim
  | succ k ih =>
    obtain ⟨a, ta, keep⟩ := old s Set.Subset.rfl tree
    have all (x) (hx : x ∈ a) : t < w x :=
      (keep x hx).elim (fun h => Nat.lt_of_succ_lt (fresh x h)) And.left
    have before : Feasible ask t n (k+1) := ⟨a, w, ta, all, win⟩
    rcases win with stop | ⟨q, _, next⟩
    · have ok : Feasible ask t n 0 := ⟨a, w, ta, all, stop⟩
      exact (pos.not_ge ok.height).elim
    rcases query tree q with ⟨u, us, tu, b, same⟩ |
      ⟨d, rfl, u, v, us, vs, apart, tu, tv, miss, hit⟩
    · refine ⟨0, Nat.zero_le _, by omega, before, u, _, tu, ?_, next b⟩
      intro x hx
      rw [update, if_pos (same x hx)]
      exact fresh x (us hx)
    have new (x) (hx : x ∈ u) : t+1 < update ask w q False x := by
      simpa [update, miss x hx] using fresh x (us hx)
    obtain ⟨i, le, lt, lo, hi⟩ :=
      ih tu new (retain old fresh us vs apart tu tv miss hit) (next False)
    exact ⟨i+1, by omega, by omega, by simpa using lo, by simpa using hi⟩

/-- The two witnesses use the same number d of splitting probes.
A constant answer can occur immediately, or after reaching a singleton. -/
theorem Feasible.pause (win : Feasible ask (t+1) n k) (pos : 0 < n) :
    ∃ d ≤ n, d < k ∧ Feasible ask t n (k-d) ∧ Feasible ask (t+1) (n-d) (k-d-1) := by
  obtain ⟨_, _, tree, fresh, ok⟩ := win
  exact run tree fresh start ok pos

end Max.TreeLies
