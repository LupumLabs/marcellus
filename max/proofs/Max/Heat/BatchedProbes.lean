import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Subsingleton

/-! Adaptive identification by batches of yes/no probes on a binary tree.
A probe meeting both children must accept their entire union. -/

namespace Max.BatchedProbes

set_option autoImplicit false

variable {A Q : Type*} (ask : Q → A → Prop)

/-- All candidates give the same answers in this batch. -/
def Agree (b : Finset Q) (s : Set A) : Prop :=
  ∀ q ∈ b, ∀ x ∈ s, ∀ y ∈ s, ask q x → ask q y

/-- The next batch may depend on the answers to the entire previous batch.
The quantifier includes the full set of candidates for each transcript. -/
def Solves : List ℕ → Set A → Prop
  | [], s => s.Subsingleton
  | k :: ks, s => ∃ b : Finset Q, b.card ≤ k ∧
      ∀ t ⊆ s, Agree ask b t → Solves ks t

def bits : List ℕ → ℕ
  | [] => 0
  | k :: ks => (k + 1).log2 + bits ks

/-- A complete binary tree of candidates survives, possibly with edges contracted. -/
def Tree : ℕ → Set A → Prop
  | 0, s => s.Nonempty
  | n + 1, s => ∃ u v : Set A, u ⊆ s ∧ v ⊆ s ∧ Disjoint u v ∧ Tree n u ∧ Tree n v ∧
      ∀ q, (∃ x ∈ u, ask q x) → (∃ y ∈ v, ask q y) → ∀ z ∈ u ∪ v, ask q z

variable {ask} {s : Set A} {n : ℕ}

private theorem Tree.nonempty (h : Tree ask n s) : s.Nonempty := by
  induction n generalizing s with
  | zero => exact h
  | succ _ ih =>
    obtain ⟨_, _, sub, _, _, l, _⟩ := h
    exact (ih l).mono sub

private theorem Tree.distinct (h : Tree ask (n + 1) s) : ¬s.Subsingleton := by
  obtain ⟨_, _, hu, hv, dis, l, r, _⟩ := h
  obtain ⟨x, hx⟩ := l.nonempty
  obtain ⟨y, hy⟩ := r.nonempty
  intro sub
  exact Set.disjoint_left.mp dis hx (sub (hu hx) (hv hy) ▸ hy : x ∈ _)

/-- At the minimum cost, a full tree still survives the all-negative transcript.
This extra conclusion accounts for the transcript shared by the two children. -/
private theorem batch_cost (h d : ℕ) (tree : Tree ask (h + d) s) (b : Finset Q)
    (cut : ∀ t ⊆ s, Agree ask b t → ¬ Tree ask (h + 1) t) :
    2^d ≤ b.card + 1 ∧ (2^d = b.card + 1 →
      ∃ t ⊆ s, Tree ask h t ∧ ∀ q ∈ b, ∀ x ∈ t, ¬ask q x) := by
  classical
  induction d generalizing s b with
  | zero =>
    refine ⟨by simp, fun eq => ⟨s, Set.Subset.rfl, tree, ?_⟩⟩
    have : b = ∅ := Finset.card_eq_zero.mp (by simpa using eq.symm)
    simp [this]
  | succ d ih =>
    obtain ⟨u, v, us, vs, dis, lu, lv, cross⟩ := tree
    let hits (w : Set A) (q : Q) := ∃ x ∈ w, ask q x
    let l := b.filter fun q => hits u q ∧ ¬ hits v q
    let r := b.filter fun q => hits v q ∧ ¬ hits u q
    have hl := ih lu l (by
      intro t tu same
      apply cut t (tu.trans us)
      intro q hq x hx y hy ax
      by_cases hv : hits v q
      · exact cross q ⟨x, tu hx, ax⟩ hv y (.inl (tu hy))
      exact same q (Finset.mem_filter.mpr ⟨hq, ⟨x, tu hx, ax⟩, hv⟩) x hx y hy ax)
    have hr := ih lv r (by
      intro t tv same
      apply cut t (tv.trans vs)
      intro q hq x hx y hy ax
      by_cases hu : hits u q
      · exact cross q hu ⟨x, tv hx, ax⟩ y (.inr (tv hy))
      exact same q (Finset.mem_filter.mpr ⟨hq, ⟨x, tv hx, ax⟩, hu⟩) x hx y hy ax)
    have sub : l ∪ r ⊆ b := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    have card : (l ∪ r).card = l.card + r.card := by
      apply Finset.card_union_of_disjoint
      exact Finset.disjoint_left.mpr fun _ a c =>
        (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp c).2.1
    have enough : 2^(d+1) ≤ l.card + r.card + 1 := by
      rw [Nat.pow_succ]
      by_contra! small
      obtain ⟨a, au, ta, ha⟩ := hl.2 (by omega)
      obtain ⟨c, cv, tc, hc⟩ := hr.2 (by omega)
      apply cut (a ∪ c) (Set.union_subset (au.trans us) (cv.trans vs)) _
        ⟨a, c, Set.subset_union_left, Set.subset_union_right,
          dis.mono au cv, ta, tc, fun q x y => fun z hz =>
            cross q (x.imp fun _ h => ⟨au h.1, h.2⟩) (y.imp fun _ h => ⟨cv h.1, h.2⟩)
              z (Set.union_subset_union au cv hz)⟩
      intro q hq x hx y hy ax
      have ym := Set.union_subset_union au cv hy
      rcases hx with hx | hx
      · by_cases hv : hits v q
        · exact cross q ⟨x, au hx, ax⟩ hv y ym
        exact (ha q (Finset.mem_filter.mpr ⟨hq, ⟨x, au hx, ax⟩, hv⟩) x hx ax).elim
      · by_cases hu : hits u q
        · exact cross q hu ⟨x, cv hx, ax⟩ y ym
        exact (hc q (Finset.mem_filter.mpr ⟨hq, ⟨x, cv hx, ax⟩, hu⟩) x hx ax).elim
    have le := Finset.card_le_card sub
    refine ⟨by omega, fun eq => ?_⟩
    have all := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [Nat.pow_succ] at eq
    by_cases low : 2^d = l.card + 1
    · obtain ⟨a, au, ta, ha⟩ := hl.2 low
      refine ⟨a, au.trans us, ta, fun q hq x hx ax => ?_⟩
      rw [← all, Finset.mem_union] at hq
      exact hq.elim (fun hq => ha q hq x hx ax)
        (fun hq => (Finset.mem_filter.mp hq).2.2 ⟨x, au hx, ax⟩)
    obtain ⟨c, cv, tc, hc⟩ := hr.2 (by omega)
    refine ⟨c, cv.trans vs, tc, fun q hq x hx ax => ?_⟩
    rw [← all, Finset.mem_union] at hq
    exact hq.elim (fun hq => (Finset.mem_filter.mp hq).2.2 ⟨x, cv hx, ax⟩)
      (fun hq => hc q hq x hx ax)

/-- The worst-case guaranteed progress of a batch of k probes is at most
floor(log₂(k + 1)), even when the later batches are fully adaptive. -/
theorem necessary {ks : List ℕ} (sol : Solves ask ks s) (tree : Tree ask n s) :
    n ≤ bits ks := by
  induction ks generalizing n s with
  | nil =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ => exact (tree.distinct sol).elim
  | cons k ks ih =>
    obtain ⟨b, hb, more⟩ := sol
    rw [bits]
    by_contra! small
    let d := (k + 1).log2 + 1
    let h := n - d
    have hd : h + d = n := by unfold h d; omega
    have cost := (batch_cost h d (hd.symm ▸ tree : Tree ask (h+d) s) b (by
      intro t ts same ht
      have := ih (more t ts same) ht
      unfold h d at this
      omega)).1
    exact (Nat.lt_log2_self (n := k+1)).not_ge (cost.trans (Nat.succ_le_succ hb))

end Max.BatchedProbes
