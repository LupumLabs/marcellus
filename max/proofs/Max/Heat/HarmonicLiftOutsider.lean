import Max.Heat.HarmonicLiftRootExact

/-!
# A full tree with an outside candidate

While a probe splits the inside of a tree, rejection preserves every
candidate apart from it. When a question is constant on the fresh arm,
the outside candidate may have to pay one unit. Thus an outside
weight e can force e extra questions through e successive levels.
-/

namespace Max.HarmonicLiftOutsider

open AdaptiveProbes BatchedProbes TreeLies HarmonicLiftRoot

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n t k e L : ℕ} {s u v r : Set A}
  {w : A → ℕ} {q : Q}

def Rich (s : Set A) (t : ℕ) (w : A → ℕ) : Prop := ∀ x ∈ s, t < w x

theorem Rich.keep {b : Prop} (fresh : Rich s t w) (same : ∀ x ∈ s, ask q x = b) :
    Rich s t (update ask w q b) := by
  intro x hx
  rw [update, if_pos (same x hx)]
  exact fresh x hx

theorem Rich.miss (fresh : Rich s t w) (no : ¬∃ x ∈ s, ask q x) :
    Rich s t (update ask w q False) :=
  fresh.keep fun x hx => eq_false fun hit => no ⟨x,hx,hit⟩

theorem Rich.pay (fresh : Rich s (t+1) w) (q : Q) (b : Prop) :
    Rich s t (update ask w q b) := by
  intro x hx
  have := fresh x hx
  unfold update
  split <;> omega

theorem Rich.sub (fresh : Rich s t w) (sub : r ⊆ s) : Rich r t w :=
  fun x hx => fresh x (sub hx)

theorem Rich.join (a : Rich s t w) (b : Rich u t w) : Rich (s ∪ u) t w :=
  fun x hx => hx.elim (a x) (b x)

theorem restrict {l r : Set A} (sep : Apart ask s u)
    (ls : l ⊆ s) (ru : r ⊆ u) : Apart ask l r :=
  ⟨sep.1.mono ls ru, fun q a b x hx =>
    sep.2 q (a.imp fun _ h => ⟨ls h.1, h.2⟩) (b.imp fun _ h => ⟨ru h.1, h.2⟩)
      x (Set.union_subset_union ls ru hx)⟩

theorem merge (l : Tree ask n s) (r : Tree ask n u) (sep : Apart ask s u) :
    Tree ask (n+1) (s ∪ u) :=
  ⟨s, u, Set.subset_union_left, Set.subset_union_right, sep.1, l, r, sep.2⟩

/-- The zero reserve imposes no condition on the exterior. -/
def Reserve (ask : Q → A → Prop) (s : Set A) (e : ℕ) (w : A → ℕ) : Prop :=
  e = 0 ∨ ∃ z, Apart ask s {z} ∧ e ≤ w z

theorem Reserve.sub (out : Reserve ask s e w) (sub : r ⊆ s) : Reserve ask r e w :=
  out.imp_right fun ⟨z, sep, live⟩ => ⟨z, restrict sep sub Set.Subset.rfl, live⟩

theorem Reserve.pay (out : Reserve ask s e w) (q : Q) (b : Prop) :
    Reserve ask s (e-1) (update ask w q b) := by
  rcases out with rfl | ⟨z, sep, live⟩
  · exact .inl rfl
  exact .inr ⟨z, sep, by unfold update; split <;> omega⟩

theorem Reserve.split (out : Reserve ask s e w) (yes : ∃ x ∈ s, ask q x)
    (no : ∃ y ∈ s, ¬ask q y) : Reserve ask s e (update ask w q False) := by
  rcases out with rfl | ⟨z, sep, live⟩
  · exact .inl rfl
  obtain ⟨y, hy, miss⟩ := no
  have away : ¬ask q z := fun hit => miss (sep.2 q yes ⟨z,rfl,hit⟩ y (.inl hy))
  exact .inr ⟨z, sep, by simpa [update, away]⟩

theorem reserve_of_sibling (sep : Apart ask s u) (tr : Tree ask n u)
    (older : Rich u t w) (le : e ≤ t) (q : Q) (b : Prop) :
    Reserve ask s e (update ask w q b) := by
  obtain ⟨z, hz⟩ := TreeLies.nonempty tr
  have := older z hz
  exact .inr ⟨z, restrict sep Set.Subset.rfl (Set.singleton_subset_iff.mpr hz),
    by unfold update; split <;> omega⟩

/-- L is a necessary budget. On a half-fresh tree count one question
already spent, as if the strategy had first asked about one child. -/
def Full (ask : Q → A → Prop) (n t e L : ℕ) : Prop :=
  ∀ {s w k}, Tree ask n s → Rich s t w → Reserve ask s e w → Wins ask k 0 w → L ≤ k

def Half (ask : Q → A → Prop) (n t e L : ℕ) : Prop :=
  ∀ {s u w k}, Tree ask n s → Tree ask n u → Apart ask s u →
    Rich s (t+1) w → Rich u t w → Reserve ask (s ∪ u) e w → Wins ask k 0 w → L ≤ k+1

theorem probe (tr : Tree ask n s) (other : Tree ask n u) (sep : Apart ask s u)
    (fresh : Rich s t w) (older : Rich u e w) (win : Wins ask k 0 w) :
    ∃ j q, k = j+1 ∧ ∀ a, Wins ask j 0 (update ask w q a) := by
  have hard : ¬Done w := by
    obtain ⟨x, hx⟩ := TreeLies.nonempty tr
    obtain ⟨y, hy⟩ := TreeLies.nonempty other
    intro stop
    have eq : x = y := stop (Nat.zero_lt_of_lt (fresh x hx)) (Nat.zero_lt_of_lt (older y hy))
    exact Set.disjoint_left.mp sep.1 hx (eq.symm ▸ hy)
  cases k with
  | zero => exact (hard win).elim
  | succ j =>
    obtain ⟨q, _, next⟩ := Or.resolve_left win hard
    exact ⟨j, q, rfl, next⟩

/-- A cut hitting either older arm preserves a half-fresh tree.
When it hits the adjacent arm alone use a distant one instead. -/
theorem spare (r : Tree ask n u) (far : Tree ask (n+1) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+1) w) (middle : Rich u t w) (older : Rich v t w)
    (other : (∃ x ∈ u, ask q x) ∨ (∃ x ∈ v, ask q x)) :
    ∃ b a, a ⊆ (s ∪ u) ∪ v ∧ Tree ask n a ∧ Apart ask s a ∧
      Rich s (t+1) (update ask w q b) ∧ Rich a t (update ask w q b) := by
  have both (b : Prop) (all : ∀ x ∈ s ∪ u, ask q x = b) :
      ∃ b a, a ⊆ (s ∪ u) ∪ v ∧ Tree ask n a ∧ Apart ask s a ∧
        Rich s (t+1) (update ask w q b) ∧ Rich a t (update ask w q b) :=
    ⟨b, u, fun _ h => .inl (.inr h), r, near, fresh.keep fun x hx => all x (.inl hx),
      middle.keep fun x hx => all x (.inr hx)⟩
  by_cases outside : ∃ x ∈ v, ask q x
  · by_cases inside : ∃ x ∈ s ∪ u, ask q x
    · exact both True fun x hx => eq_true (outer.2 q inside outside x (.inl hx))
    exact both False fun x hx => eq_false fun h => inside ⟨x, hx, h⟩
  have mid := other.resolve_right outside
  by_cases hit : ∃ x ∈ s, ask q x
  · exact both True fun x hx => eq_true (near.2 q hit mid x hx)
  obtain ⟨z, _, sub, _, _, tz, _, _⟩ := far
  exact ⟨False, z, sub.trans Set.subset_union_right, tz, restrict outer Set.subset_union_left sub,
    fresh.miss hit, (older.miss outside).sub sub⟩

/-- The remaining case after two splits is a third probe confined to
the fresh quarter. Both replies are available in this obligation. -/
def Inside (ask : Q → A → Prop) (n t e L : ℕ) : Prop :=
  ∀ {s u v w k q}, Tree ask n s → Tree ask n u → Tree ask (n+1) v →
    Apart ask s u → Apart ask (s ∪ u) v →
    Rich s (t+1) w → Rich u t w → Rich v t w → Reserve ask ((s ∪ u) ∪ v) e w →
    (¬∃ x ∈ u, ask q x) → (¬∃ x ∈ v, ask q x) →
    (∀ a, Wins ask k 0 (update ask w q a)) → L ≤ k+3

theorem half_step (full : Full ask (n+1) (t+1) (e-1) (L-2))
    (half : Half ask n t (e-1) (L-2)) (inside : Inside ask n t e L) :
    Half ask (n+1) t e L := by
  intro s u w k l r sep fresh older out win
  obtain ⟨j, q, rfl, next⟩ := probe l r sep fresh older win
  rcases query l q with ⟨a, sub, tree, b, same⟩ |
    ⟨d, eq, a, b, asub, bsub, near, ta, tb, no, y, hy, hit⟩
  · have := full tree ((fresh.sub sub).keep same)
      ((out.pay q b).sub (sub.trans Set.subset_union_left)) (next b)
    omega
  obtain rfl : n = d := by omega
  have keep := (fresh.sub asub).keep (q := q) (b := False) (fun x hx => eq_false (no x hx))
  have mid := (fresh.sub bsub).pay (ask := ask) q False
  obtain ⟨x, hx⟩ := TreeLies.nonempty ta
  have miss : ¬∃ z ∈ u, ask q z :=
    fun h => no x hx (sep.2 q ⟨y, bsub hy, hit⟩ h x (.inl (asub hx)))
  have far := older.miss miss
  have across := restrict sep (Set.union_subset asub bsub) Set.Subset.rfl
  have saved := (out.split ⟨y,.inl (bsub hy),hit⟩ ⟨x,.inl (asub hx),no x hx⟩).sub
    (Set.union_subset_union (Set.union_subset asub bsub) (Set.Subset.refl u))
  obtain ⟨i, p, rfl, more⟩ := probe ta tb near keep mid (next False)
  by_cases other : (∃ z ∈ b, ask p z) ∨ (∃ z ∈ u, ask p z)
  · obtain ⟨ans, z, sub, tz, apart, high, low⟩ := spare tb r near across keep mid far other
    have := half ta tz apart high low ((saved.pay p ans).sub
      (Set.union_subset (fun _ h => .inl (.inl h)) sub)) (more ans)
    omega
  exact inside ta tb r near across keep mid far saved
    (fun h => other (.inl h)) (fun h => other (.inr h)) more

theorem full_step (half : Half ask n t e L)
    (lower : 0 < e → Full ask (n+1) (t+1) (e-1) (L-1)) : Full ask (n+1) (t+1) e L := by
  intro s w k tr fresh out win
  obtain ⟨l, r, ls, rs, dis, tl, tr, cross⟩ := tr
  have left := fresh.sub ls
  have right := fresh.sub rs
  have sep : Apart ask l r := ⟨dis, cross⟩
  obtain ⟨j, q, rfl, next⟩ := probe tl tr sep left right win
  rcases query (merge tl tr sep) q with ⟨a, sub, tree, b, same⟩ |
    ⟨d, eq, a, b, asub, bsub, near, ta, tb, no, y, hy, hit⟩
  · have all := (left.join right).sub sub
    have z := (out.pay q b).sub (sub.trans (Set.union_subset ls rs))
    by_cases pos : 0 < e
    · have := lower pos tree (all.keep same) z (next b)
      omega
    obtain ⟨a, b', sa, sb, apart, ha, hb, both⟩ := tree
    exact half ha hb ⟨apart,both⟩ ((all.keep same).sub sa) ((all.sub sb).pay q b)
      (.inl (by omega)) (next b)
  obtain rfl : n = d := by omega
  have keep := ((left.join right).sub asub).keep (q := q) (b := False)
    (fun x hx => eq_false (no x hx))
  have mid := ((left.join right).sub bsub).pay (ask := ask) q False
  obtain ⟨x, hx⟩ := TreeLies.nonempty ta
  have saved := ((out.sub (Set.union_subset ls rs)).split
    ⟨y,bsub hy,hit⟩ ⟨x,asub hx,no x hx⟩).sub (Set.union_subset asub bsub)
  exact half ta tb near keep mid saved (next False)

/-- With truthful inside candidates the outsider still adds its
entire weight. Every negative split preserves that weight. -/
theorem truthful : Full ask n 0 e (n+e) := by
  intro s w k tr fresh out win
  induction k generalizing n s w e with
  | zero =>
    have cost : n ≤ 0 := Feasible.height (ask := ask) (t := 0) ⟨_,_,tr,fresh,win⟩
    rcases out with rfl | ⟨z, sep, live⟩
    · omega
    obtain ⟨x, hx⟩ := TreeLies.nonempty tr
    by_contra! bad
    have eq : x = z := (show Done w from win) (fresh x hx) (show 0 < w z by omega)
    exact Set.disjoint_left.mp sep.1 hx eq
  | succ k ih =>
    rcases win with stop | ⟨q, _, next⟩
    · have := ih tr fresh out (done stop)
      omega
    rcases query tr q with ⟨a, sub, tree, b, same⟩ |
      ⟨d, rfl, a, b, asub, bsub, _, ta, _, no, y, hy, hit⟩
    · have := ih tree ((fresh.sub sub).keep same) ((out.pay q b).sub sub) (next b)
      omega
    obtain ⟨x, hx⟩ := TreeLies.nonempty ta
    have saved := out.split ⟨y,bsub hy,hit⟩ ⟨x,asub hx,no x hx⟩
    have := ih ta ((fresh.sub asub).keep fun z hz => eq_false (no z hz))
      (saved.sub asub) (next False)
    omega

private theorem plain (large : 2 ≤ n) (t : ℕ) : Full ask n t 0 (n+3*t) := by
  intro s w k tr fresh _ win
  exact HarmonicLiftThreeSurvivors.necessary large (game_of_tree tr fresh win)

private theorem plain_half (large : 2 ≤ n+1) (t : ℕ) :
    Half ask n t 0 (n+1+3*(t+1)) := by
  intro s u w k tr other sep fresh older _ win
  exact HarmonicLiftThreeSurvivors.necessary large (game_of_half tr other sep fresh older win)

private theorem restore (prev : Full ask (n+2) t e (L-3))
    (lower : Half ask n t (e-1) (L-2)) : Inside ask n t e L := by
  intro s u v w k q l r far near outer fresh middle older out mid off next
  by_cases hit : ∃ x ∈ s, ask q x
  · obtain ⟨x, hx⟩ := TreeLies.nonempty r
    have saved := out.split (q := q) (hit.imp fun _ h => ⟨.inl (.inl h.1),h.2⟩)
      ⟨x,.inl (.inr hx),fun yes => mid ⟨x,hx,yes⟩⟩
    have := prev (merge (merge l r near) far outer)
      (((fresh.pay q False).join (middle.miss mid)).join (older.miss off)) saved (next False)
    omega
  have := lower l r near (fresh.miss hit) (middle.miss mid)
    ((out.pay q False).sub Set.subset_union_left) (next False)
  omega

theorem Full.lower {m : ℕ} (h : Full ask n t e L) (le : m ≤ L) :
    Full ask n t e m := by
  intro s w k tr fresh out win
  exact le.trans (h tr fresh out win)

theorem Half.lower {m : ℕ} (h : Half ask n t e L) (le : m ≤ L) :
    Half ask n t e m := by
  intro s u w k tr other sep fresh older out win
  exact le.trans (h tr other sep fresh older out win)

/-- For each available level above height two, one further unit of
outside weight adds one question. Both forms are needed in the induction. -/
theorem reserve_bounds (le : e ≤ n) (t : ℕ) :
    Full ask (n+2) (t+1) e (n+2+3*(t+1)+e) ∧
      Half ask (n+1) t e (n+2+3*(t+1)+e) := by
  induction e generalizing n t with
  | zero => exact ⟨plain (by omega) _, plain_half (by omega) _⟩
  | succ e ih =>
    obtain _ | n := n
    · omega
    have step (a : ℕ) (prev : Full ask (n+3) a (e+1) (n+3+3*a+(e+1))) :
        Full ask (n+3) (a+1) (e+1) (n+3+3*(a+1)+(e+1)) ∧
          Half ask (n+2) a (e+1) (n+3+3*(a+1)+(e+1)) := by
      have old := ih (n := n) (by omega) a
      have low := ih (n := n+1) (by omega) a
      have h : Half ask (n+2) a (e+1) (n+3+3*(a+1)+(e+1)) := by
        apply half_step (Full.lower old.1 (by omega)) (Half.lower old.2 (by omega))
        exact restore (prev.lower (by omega)) (Half.lower old.2 (by omega))
      exact ⟨full_step h (fun _ => Full.lower low.1 (by omega)), h⟩
    induction t with
    | zero => exact step 0 truthful
    | succ t prev => exact step (t+1) prev.1

theorem necessary (tr : Tree ask (n+2) s) (fresh : ∀ x ∈ s, t < w x)
    {z : A} (sep : Apart ask s {z}) (win : Wins ask k 0 w) :
    n+2+3*t+min n (w z) ≤ k := by
  have out : Reserve ask s (min n (w z)) w := .inr ⟨z, sep, min_le_right ..⟩
  cases t with
  | zero => exact truthful tr fresh out win
  | succ t => exact (reserve_bounds (min_le_left ..) t).1 tr fresh out win

end Max.HarmonicLiftOutsider
