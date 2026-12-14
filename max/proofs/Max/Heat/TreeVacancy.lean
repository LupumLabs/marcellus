import Max.Heat.TreeLies

/-!
# A single vacancy in a live binary tree

With one question beyond the tree height, a missing leaf can accommodate
one outside candidate that can still explain a false answer. The remaining
outside game must fit into the tree height even if the first probe splits
the tree instead of testing membership.
-/

namespace Max.TreeVacancy

open AdaptiveProbes BatchedProbes TreeLies
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {w v : A → ℕ} {s : Set A}
  {z hole : A} {n : ℕ}

/-- A fresh candidate occurs in both children. At positive depth this
costs at least one more transcript than the number of live candidates. -/
private theorem strict_count (win : Wins ask n 0 w) (pos : 0 < n)
    (f : Finset A) (live : ∀ x ∈ f, 0 < w x) (hz : z ∈ f) (fresh : 1 < w z) :
    f.card < 2^n := by
  cases n with
  | zero => omega
  | succ n =>
    rcases win with stop | ⟨q, _, next⟩
    · have small : f.card ≤ 1 := Finset.card_le_one_iff.mpr fun hx hy =>
        stop (live _ hx) (live _ hy)
      exact lt_of_le_of_lt small (Nat.one_lt_pow pos.ne' (by decide))
    have branch (b : Prop) :
        (insert z ((f.erase z).filter fun x => ask q x = b)).card ≤ 2^n := by
      apply TreeLies.count (next b)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · unfold update
        split <;> omega
      obtain ⟨hx, same⟩ := Finset.mem_filter.mp hx
      rw [update, if_pos same]
      exact live x (Finset.mem_erase.mp hx).2
    have yes := branch True
    have no := branch False
    rw [Finset.card_insert_of_notMem (by simp)] at yes no
    simp only [eq_iff_iff, iff_true, iff_false] at yes no
    have sum := Nat.add_le_add yes no
    rw [show ∀ a b : ℕ, a+1+(b+1) = (a+b)+2 from by intros; omega] at sum
    rw [Finset.card_filter_add_card_filter_not (ask q)] at sum
    rw [Finset.card_erase_of_mem hz] at sum
    rw [Nat.pow_succ]
    omega

/-- The replacement candidate is fresh, so even the missing leaf does
not allow the tree to finish in its own height. -/
theorem lower (tree : Tree ask n s) (pos : 0 < n)
    (live : ∀ x ∈ s, x ≠ hole → 0 < w x) (out : z ∉ s) (fresh : 1 < w z) :
    ¬ Wins ask n 0 w := by
  intro win
  obtain ⟨f, sub, hf⟩ := leaves tree
  have hz : z ∉ f.erase hole := fun h => out (sub (Finset.mem_erase.mp h).2)
  have bound := strict_count win pos (insert z (f.erase hole)) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
    exact live x (sub mem) ne) (Finset.mem_insert_self _ _) fresh
  rw [Finset.card_insert_of_notMem hz, Finset.card_erase_eq_ite] at bound
  split at bound <;> omega

/-- Outside candidates are unaffected by a negative answer whenever
the probe splits the tree. -/
structure Exterior (ask : Q → A → Prop) (s : Set A) (v : A → ℕ) : Prop where
  disjoint : ∀ x ∈ s, v x = 0
  separate : ∀ q, (∃ x, 0 < v x ∧ ask q x) → (∃ y ∈ s, ask q y) → ∀ y ∈ s, ask q y

private theorem constant_case (pos : 0 < n) (sub : v ≤ w) (fresh : 1 < v z)
    (f : Finset A) (size : 2^n ≤ f.card+1) (live : ∀ x ∈ f, 0 < w x)
    (dis : ∀ x ∈ f, v x = 0) {q : Q} {b : Prop} (same : ∀ x ∈ f, ask q x = b)
    (next : ∀ a, Wins ask n 0 (update ask w q a)) :
    Wins ask n 0 v ∧ v z ≤ 2 ∧ ∀ x, x ≠ z → v x ≤ 1 := by
  let t := update ask w q b
  have hz : z ∉ f := fun h => by have := dis z h; omega
  have keep : 0 < t z := by
    have : v z ≤ w z := sub z
    unfold t update
    split <;> omega
  have full (x) (hx : x ∈ insert z f) : 0 < t x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact keep
    rw [show t x = w x from if_pos (same x hx)]
    exact live x hx
  have small : t z ≤ 1 := by
    by_contra! high
    have bound := strict_count (next b) pos _ full (Finset.mem_insert_self z f) high
    rw [Finset.card_insert_of_notMem hz] at bound
    omega
  have gone (x) (ne : x ≠ z) (hx : 0 < v x) : t x = 0 := by
    by_contra! nz
    have out : x ∉ insert z f := by simp [ne, show x ∉ f from fun h => (dis x h).not_gt hx]
    have bound := TreeLies.count (next b) (insert x (insert z f)) (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Nat.pos_of_ne_zero nz
      exact full y hy)
    rw [Finset.card_insert_of_notMem out, Finset.card_insert_of_notMem hz] at bound
    omega
  have miss (x) (hx : 0 < v x) : ask q x ≠ b := by
    intro eq
    have same' : t x = w x := if_pos eq
    have bound : v x ≤ w x := sub x
    by_cases e : x = z
    · subst x
      omega
    have := gone x e hx
    omega
  refine ⟨(next (¬b)).weaken ?_, ?_, ?_⟩
  · intro x
    by_cases hx : 0 < v x
    · have eq : ask q x = (¬b) := by have := miss x hx; apply propext; tauto
      rw [update, if_pos eq]
      exact sub x
    exact le_trans (le_of_not_gt hx) (Nat.zero_le _)
  · have : v z ≤ w z := sub z
    unfold t update at small
    split at small <;> omega
  intro x ne
  by_contra! high
  have eq := gone x ne (by omega)
  have : v x ≤ w x := sub x
  unfold t update at eq
  split at eq <;> omega

/-- One vacancy and one extra question allow at most one exterior
candidate with one lie. The exterior alone must win in n questions. -/
theorem necessary (tree : Tree ask n s) (pos : 0 < n) (outside : Exterior ask s v)
    (live : ∀ x ∈ s, x ≠ hole → 0 < w x) (sub : v ≤ w) (fresh : 1 < v z)
    (win : Wins ask (n+1) 0 w) :
    Wins ask n 0 v ∧ v z ≤ 2 ∧ ∀ x, x ≠ z → v x ≤ 1 := by
  induction n generalizing w s with
  | zero => omega
  | succ n ih =>
    obtain ⟨f, fs, hf⟩ := leaves tree
    have many : 1 < f.card := by rw [hf]; exact Nat.one_lt_pow pos.ne' (by decide)
    obtain ⟨x, hx, ne⟩ := Finset.exists_mem_ne many hole
    rcases win with stop | ⟨q, _, next⟩
    · have eq : x = z := stop (live x (fs hx) ne) ((Nat.zero_lt_one.trans fresh).trans_le (sub z))
      have := outside.disjoint x (fs hx)
      subst x
      omega
    cases n with
    | zero =>
      exact constant_case pos sub fresh {x} (by simp) (by simpa using live x (fs hx) ne)
        (by simpa using outside.disjoint x (fs hx)) (q := q) (b := ask q x) (by simp) next
    | succ n =>
      rcases query tree q with ⟨u, us, tu, b, same⟩ |
        ⟨d, eq, u, _, us, vs, _, tu, _, miss, y, hy, yes⟩
      · obtain ⟨g, gu, hg⟩ := leaves tu
        refine constant_case pos sub fresh (g.erase hole) ?_ ?_ ?_ (q := q) (b := b) ?_ next
        · rw [Finset.card_erase_eq_ite]
          split <;> omega
        · intro l hl
          obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hl
          exact live l (us (gu mem)) diff
        · exact fun l hl => outside.disjoint l (us (gu (Finset.mem_erase.mp hl).2))
        exact fun l hl => same l (gu (Finset.mem_erase.mp hl).2)
      have ed : d = n+1 := by omega
      subst d
      have reduce : v ≤ update ask w q False := by
        intro l
        by_cases hl : 0 < v l
        · have no : ¬ask q l := by
            intro hit
            obtain ⟨a, ha⟩ := nonempty tu
            exact miss a ha (outside.separate q ⟨l, hl, hit⟩ ⟨y, vs hy, yes⟩ a (us ha))
          simpa [update, no] using sub l
        exact le_trans (le_of_not_gt hl) (Nat.zero_le _)
      have smaller : Exterior ask u v :=
        ⟨fun l hl => outside.disjoint l (us hl), fun p hit mid l hl =>
          outside.separate p hit (mid.imp fun _ h => ⟨us h.1, h.2⟩) l (us hl)⟩
      have remain (l) (hl : l ∈ u) (diff : l ≠ hole) : 0 < update ask w q False l := by
        simpa [update, miss l hl] using live l (us hl) diff
      exact ⟨(next False).weaken reduce, (ih tu (by omega) smaller remain reduce (next False)).2⟩

end Max.TreeVacancy
