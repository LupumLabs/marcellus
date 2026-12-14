import Max.Heat.HarmonicLiftOutsider

/-!
# Exact dense prefix games

After two splits, a question confined to the fresh quarter either
preserves that quarter or splits it. In the first case keep one older
candidate outside it. In the second case a fourth question can restore
the full tree at one less lie or preserve a half-fresh quarter and an
outsider. In either case the outsider can pay one unit at every level
above height two, up to the remaining credit.

This gives a sharp uniform budget when the allowance is at least the
height minus three, for every represented family selecting the prefix
cuts. Visible erasures add exactly one question apiece.
-/

namespace Max.HarmonicLiftSaturation

open AdaptiveProbes BatchedProbes HarmonicLiftBatches TreeLies HarmonicLiftRoot
open HarmonicLiftOutsider

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n t k : ℕ} {s u v r : Set A} {w : A → ℕ}

/-- The fourth question is the only place that can charge four
probes for one less lie. The other replies retain two arms of the
same height and a separate candidate with at least t weight. -/
private theorem fourth (l : Tree ask (n+1) s) (m : Tree ask (n+1) u)
    (far : Tree ask (n+2) v) (last : Tree ask (n+3) r)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (edge : Apart ask ((s ∪ u) ∪ v) r)
    (fresh : Rich s (t+1) w) (middle : Rich u t w) (older : Rich v t w)
    (oldest : Rich r t w) (win : Wins ask k 0 w)
    (prev : Full ask (n+4) t 0 (n+4+3*t+min t (n+1))) :
    n+2+3*(t+1)+min t n ≤ k := by
  obtain ⟨j, q, rfl, next⟩ := probe l m near fresh middle win
  have keep {a : Set A} (sub : a ⊆ (s ∪ u) ∪ v) (ta : Tree ask (n+1) a)
      (apart : Apart ask s a) {b : Prop}
      (hi : Rich s (t+1) (update ask w q b)) (lo : Rich a t (update ask w q b)) :
      n+2+3*(t+1)+min t n ≤ j+1 := by
    have other := restrict edge (Set.union_subset (fun _ h => .inl (.inl h)) sub) Set.Subset.rfl
    have out := reserve_of_sibling other last oldest (min_le_left t n) q b
    exact (reserve_bounds (min_le_right t n) t).2 l ta apart hi lo out (next b)
  by_cases other : (∃ x ∈ u, ask q x) ∨ ∃ x ∈ v, ask q x
  · obtain ⟨_, _, sub, ta, apart, hi, lo⟩ := spare m far near outer fresh middle older other
    exact keep sub ta apart hi lo
  by_cases outside : ∃ x ∈ r, ask q x
  · have both : ∃ b : Prop, ∀ x ∈ (s ∪ u) ∪ v, ask q x = b := by
      by_cases hit : ∃ x ∈ (s ∪ u) ∪ v, ask q x
      · exact ⟨True, fun x hx => eq_true (edge.2 q hit outside x (.inl hx))⟩
      exact ⟨False, fun x hx => eq_false fun yes => hit ⟨x,hx,yes⟩⟩
    obtain ⟨b, same⟩ := both
    exact keep (fun _ h => .inl (.inr h)) m near
      (fresh.keep fun x hx => same x (.inl (.inl hx)))
      (middle.keep fun x hx => same x (.inl (.inr hx)))
  have entire := merge (merge (merge l m near) far outer) last edge
  have a := middle.miss (q := q) (ask := ask) fun h => other (.inl h)
  have b := older.miss (q := q) (ask := ask) fun h => other (.inr h)
  have all := (((fresh.pay q False).join a).join b).join (oldest.miss outside)
  have := prev entire all (.inl rfl) (next False)
  omega

private theorem third (prev : Full ask (n+4) t 0 (n+4+3*t+min t (n+1))) :
    Inside ask (n+2) t 0 (n+4+3*(t+1)+min (t+1) (n+1)) := by
  intro s u v w k q l m far near outer fresh middle older _ mid off next
  rcases query l q with ⟨a, sub, tree, b, same⟩ |
    ⟨d, eq, a, b, asub, bsub, sep, ta, tb, no, _⟩
  · have out := reserve_of_sibling (restrict near sub Set.Subset.rfl) m middle
      (min_le_left t n) q b
    have := (reserve_bounds (min_le_right t n) t).1 tree ((fresh.sub sub).keep same) out (next b)
    omega
  obtain rfl : n+1 = d := by omega
  have part := Set.union_subset asub bsub
  have outside := restrict outer (Set.union_subset_union part (Set.Subset.refl u)) Set.Subset.rfl
  have := fourth ta tb m far sep (restrict near part Set.Subset.rfl) outside
    ((fresh.sub asub).keep fun x hx => eq_false (no x hx))
    ((fresh.sub bsub).pay q False) (middle.miss mid) (older.miss off) (next False) prev
  omega

/-- The same numerical bound covers a uniform root and a split with
one older child, counting the first question in the second case. -/
theorem bounds (n t : ℕ) :
    Full ask (n+3) (t+1) 0 (n+3+3*(t+1)+min (t+1) n) ∧
      Half ask (n+2) t 0 (n+3+3*(t+1)+min (t+1) n) := by
  induction n generalizing t with
  | zero => exact reserve_bounds (n := 1) (e := 0) (by decide) t
  | succ n ih =>
    have step (a : ℕ) (prev : Full ask (n+4) a 0 (n+4+3*a+min a (n+1))) :
        Full ask (n+4) (a+1) 0 (n+4+3*(a+1)+min (a+1) (n+1)) ∧
          Half ask (n+3) a 0 (n+4+3*(a+1)+min (a+1) (n+1)) := by
      have h : Half ask (n+3) a 0 (n+4+3*(a+1)+min (a+1) (n+1)) :=
        half_step (Full.lower (ih a).1 (by omega)) (Half.lower (ih a).2 (by omega))
          (third prev)
      exact ⟨full_step h (fun hp => (Nat.lt_irrefl 0 hp).elim), h⟩
    induction t with
    | zero => exact step 0 truthful
    | succ t prev => exact step (t+1) prev.1

/-- A complete subtree is sufficient. Other candidates need not have
the same weight, and may already be dead. -/
theorem necessary_tree {u : ℕ} (tr : Tree ask n s) (large : 2 ≤ n)
    (fresh : ∀ x ∈ s, t < w x) (win : Wins ask k u w) :
    n + 3*t + min t (n-3) + u ≤ k := by
  have hard : ¬Done w := by
    intro stop
    have := Feasible.height (ask := ask) (t := t) (k := 0) (n := n) ⟨s,w,tr,fresh,stop⟩
    omega
  obtain ⟨le, clean⟩ := Wins.strip win hard
  by_cases small : n = 2 ∨ t = 0
  · have := HarmonicLiftThreeSurvivors.necessary large (game_of_tree tr fresh clean)
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, t = a+1 := ⟨t-1, by omega⟩
  have := (bounds (ask := ask) m a).1 tr fresh (.inl rfl) clean
  omega

section Words

variable {ask : Q → Word → Prop} {u : ℕ}

/-- Arbitrary adaptive represented probes pay the full lower bound. -/
theorem necessary (model : Represented ask n) (large : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} k u t) :
    n + 3*t + min t (n-3) + u ≤ k := by
  rw [← extensions_nil] at win
  exact necessary_tree (tree [] n (by simpa using model)) large
    (fun x hx => by simp [initial, hx]) win

/-- Every height reaches the root-two line by allowance n-3. -/
theorem sharp (large : 3 ≤ n) : SharpFrom n (n-3) := by
  intro a le j win
  have := necessary (prefix_represented n) (by omega) win
  omega

/-- Above the threshold, even a strategy retaining the full history
cannot improve on two digits at the root and single digits thereafter. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (large : 3 ≤ n) (dense : n ≤ t+3) :
    Sequential ask {x | x.length = n} k u t ↔ 2*n + 3*t - 3 + u ≤ k := by
  by_cases zero : t = 0
  · obtain rfl : n = 3 := by omega
    rw [three_iff sel]
    omega
  exact (sharp large).exact_budget model sel large (by omega) (by omega)

end Words

end Max.HarmonicLiftSaturation
