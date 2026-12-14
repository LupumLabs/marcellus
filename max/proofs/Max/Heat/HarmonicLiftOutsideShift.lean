import Max.Heat.HarmonicLiftSaturation

/-!
# An unbounded shift of the dense threshold

For shift d and height at least capacity (d+3) + 1, every positive allowance t
forces n+3t+min(t+d,n-3) questions. Once t+d reaches n-3 the root-two
strategy attains the bound.

Prove two estimates together. The outside estimate keeps a separate
tree with e lies on each leaf and adds e+d+1 to the three-survivor
bound. When the outside tree becomes truthful, the preceding shift
can still use it. A surviving older arm can also act as a single
outside candidate. If neither is large enough, the height of the
outside tree alone pays for the small case. The uniform estimate
then uses this new outside estimate after two or three splits.
-/

namespace Max.HarmonicLiftOutsideShift

open AdaptiveProbes BatchedProbes TreeLies HarmonicLiftBatches HarmonicLiftRoot
open HarmonicLiftOutsider

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n m t k e d : ℕ} {s u v r : Set A}
  {w : A → ℕ} {q : Q}

/-- The first height above the one-lie obstruction at shift d. -/
def threshold (d : ℕ) : ℕ := capacity (d+3)+1

theorem threshold_succ (d : ℕ) : threshold (d+1) = threshold d + d + 3 := by
  simp only [threshold, capacity]
  omega

theorem tall_enough (d : ℕ) : 4+d ≤ threshold d := by
  induction d with
  | zero => decide
  | succ d ih => rw [threshold_succ]; omega

private theorem triangular {j : ℕ} (large : threshold (d+1) ≤ j)
    {a : ℕ} (room : j ≤ capacity a) : d+5 ≤ a := by
  unfold threshold at large
  by_contra! short
  have mul := Nat.mul_le_mul (show a ≤ d+1+3 by omega) (show a-1 ≤ d+1+3-1 by omega)
  rw [← twice_capacity, ← twice_capacity] at mul
  omega

/-- Unlike a single candidate reserve, e counts lies, so e=0 still
requires a live tree. -/
private def Outer (ask : Q → A → Prop) (s : Set A) (m e : ℕ) (w : A → ℕ) : Prop :=
  ∃ r, Tree ask m r ∧ Apart ask s r ∧ Rich r e w

private theorem Outer.sub (out : Outer ask s m e w) (sub : u ⊆ s) : Outer ask u m e w := by
  obtain ⟨r, tree, sep, live⟩ := out
  exact ⟨r, tree, restrict sep sub Set.Subset.rfl, live⟩

private theorem Outer.pay (out : Outer ask s m e w) (pos : 0 < e) (q : Q) (b : Prop) :
    Outer ask s m (e-1) (update ask w q b) := by
  obtain ⟨r, tree, sep, live⟩ := out
  obtain _ | e := e
  · omega
  exact ⟨r, tree, sep, live.pay q b⟩

private theorem Outer.split (out : Outer ask s m e w) (hit : ∃ x ∈ s, ask q x)
    (miss : ∃ y ∈ s, ¬ask q y) : Outer ask s m e (update ask w q False) := by
  obtain ⟨r, tree, sep, live⟩ := out
  obtain ⟨y, hy, no⟩ := miss
  exact ⟨r, tree, sep, live.miss fun yes => no (sep.2 q hit yes y (.inl hy))⟩

private def Whole (ask : Q → A → Prop) (d n m e t : ℕ) : Prop :=
  ∀ {s w k}, Tree ask n s → Rich s t w → Outer ask s m e w → Wins ask k 0 w →
    n + 3*t + e + d + 1 ≤ k

private def Split (ask : Q → A → Prop) (d n m e t : ℕ) : Prop :=
  ∀ {s u w k}, Tree ask n s → Tree ask n u → Apart ask s u →
    Rich s (t+1) w → Rich u t w → Outer ask (s ∪ u) m e w → Wins ask k 0 w →
    n+1 + 3*(t+1) + e + d + 1 ≤ k+1

private def Local (ask : Q → A → Prop) (d : ℕ) : Prop :=
  ∀ {n t : ℕ}, 1 ≤ n → threshold d ≤ n+1 →
    Full ask (n+1) (t+1) 0 (n+1+3*(t+1)+min (t+1+d) (n+1-3)) ∧
    Half ask n t 0 (n+1+3*(t+1)+min (t+1+d) (n+1-3))

private def External (ask : Q → A → Prop) (d : ℕ) : Prop :=
  ∀ {n m e t : ℕ}, e+d+1 ≤ n → n+2 ≤ m → threshold d ≤ m+1 →
    Whole ask d (n+2) m e (t+1) ∧ Split ask d (n+1) m e t

private theorem whole (eligible : e = 0 → Full ask (n+2) (t+1) 0 (n+2+3*(t+1)+d+1))
    (split : Split ask (d+1) (n+1) m e t)
    (less : 0 < e → Whole ask (d+1) (n+2) m (e-1) (t+1)) : Whole ask (d+1) (n+2) m e (t+1) := by
  intro s w k tr fresh out win
  obtain ⟨l, r, ls, rs, dis, tl, tr, cross⟩ := tr
  have sep : Apart ask l r := ⟨dis,cross⟩
  have both := Set.union_subset ls rs
  obtain ⟨j,q,rfl,next⟩ := probe tl tr sep (fresh.sub ls) (fresh.sub rs) win
  rcases query (merge tl tr sep) q with ⟨a, sub, tree, b, same⟩ |
    ⟨depth, eq, a, b, asub, bsub, near, ta, tb, no, y, hy, hit⟩
  · have keep := (fresh.sub (sub.trans both)).keep same
    by_cases pos : 0 < e
    · have := less pos tree keep ((out.pay pos q b).sub (sub.trans both)) (next b)
      omega
    have := eligible (by omega) tree keep (.inl rfl) (next b)
    omega
  obtain rfl : n+1 = depth := by omega
  obtain ⟨x, hx⟩ := TreeLies.nonempty ta
  have saved := ((out.sub both).split ⟨y,bsub hy,hit⟩ ⟨x,asub hx,no x hx⟩).sub
    (Set.union_subset asub bsub)
  exact split ta tb near ((fresh.sub (asub.trans both)).keep fun z hz => eq_false (no z hz))
    ((fresh.sub (bsub.trans both)).pay q False) saved (next False)

/-- With no outside lies left, a negative split preserves a separate
outside candidate. A constant answer can use a leaf of the older arm. -/
private theorem changed (large : d+2 ≤ n) (old : Split ask d n m 0 t)
    (l : Tree ask n s) (r : Tree ask n u) (far : Tree ask (n+1) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+1) w) (middle : Rich u t w) (older : Rich v t w)
    (out : Outer ask ((s ∪ u) ∪ v) m 0 w) (pos : d+1 ≤ t)
    (next : ∀ a, Wins ask k 0 (update ask w q a))
    (other : (∃ x ∈ u, ask q x) ∨ (∃ x ∈ v, ask q x) ∨ ¬∃ x ∈ s, ask q x) :
    n+1 + 3*(t+1) + (d+1) ≤ k+1 := by
  have h : Half ask n t (d+1) (n+1+3*(t+1)+(d+1)) := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    exact (reserve_bounds (by omega : d+1 ≤ i) t).2
  have both (b : Prop) (same : ∀ x ∈ s ∪ u, ask q x = b) : n+1+3*(t+1)+(d+1) ≤ k+1 :=
    h l r near (fresh.keep fun x hx => same x (.inl hx))
      (middle.keep fun x hx => same x (.inr hx))
      (reserve_of_sibling outer far older pos q b) (next b)
  by_cases wide : ∃ x ∈ v, ask q x
  · by_cases hit : ∃ x ∈ s ∪ u, ask q x
    · exact both True fun x hx => eq_true (outer.2 q hit wide x (.inl hx))
    exact both False fun x hx => eq_false fun yes => hit ⟨x,hx,yes⟩
  by_cases mid : ∃ x ∈ u, ask q x
  · by_cases hit : ∃ x ∈ s, ask q x
    · exact both True fun x hx => eq_true (near.2 q hit mid x hx)
    obtain ⟨x, hx⟩ := TreeLies.nonempty l
    have saved := out.split (q := q) (mid.imp fun _ a => ⟨.inl (.inr a.1),a.2⟩)
      ⟨x,.inl (.inl hx),fun yes => hit ⟨x,hx,yes⟩⟩
    obtain ⟨z, _, sub, _, _, tz, _, _⟩ := far
    exact old l tz (restrict outer Set.subset_union_left sub) (fresh.miss hit)
      ((older.miss wide).sub sub) (saved.sub
        (Set.union_subset (fun _ hx => .inl (.inl hx)) (sub.trans Set.subset_union_right)))
      (next False)
  have miss := (other.resolve_left mid).resolve_left wide
  exact both False fun x hx => eq_false fun yes => hx.elim
    (fun hs => miss ⟨x,hs,yes⟩) (fun hu => mid ⟨x,hu,yes⟩)

/-- Use at most one outside lie if a fresh arm and a neighboring
older arm can both be retained. -/
private theorem spend (l : Tree ask n s) (r : Tree ask n u) (far : Tree ask (n+1) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : Rich s (t+1) w) (middle : Rich u t w) (older : Rich v t w)
    (out : Outer ask ((s ∪ u) ∪ v) m (e+1) w) (old : Split ask (d+1) n m e t)
    (next : ∀ a, Wins ask k 0 (update ask w q a))
    (other : (∃ x ∈ u, ask q x) ∨ (∃ x ∈ v, ask q x) ∨ ¬∃ x ∈ s, ask q x) :
    n+1 + 3*(t+1) + e + (d+1) + 1 ≤ k+1 := by
  by_cases side : (∃ x ∈ u, ask q x) ∨ ∃ x ∈ v, ask q x
  · obtain ⟨b,z,sub,tz,apart,hi,lo⟩ := spare r far near outer fresh middle older side
    exact old l tz apart hi lo ((out.pay (by omega) q b).sub
      (Set.union_subset (fun _ h => .inl (.inl h)) sub)) (next b)
  have mid := fun h => side (.inl h)
  have miss := (other.resolve_left mid).resolve_left fun h => side (.inr h)
  exact old l r near (fresh.miss miss) (middle.miss mid)
    ((out.pay (by omega) q False).sub Set.subset_union_left) (next False)

private theorem advance (large : d+2 ≤ n) (eligible : e = 0 → d+1 ≤ t ∨
      Full ask (n+1) (t+1) 0 (n+1+3*(t+1)+d+1) ∧
      Half ask n t 0 (n+1+3*(t+1)+d+1))
    (alt : e = 0 → Split ask d n m 0 t)
    (prev : Whole ask (d+1) (n+2) m e t)
    (old : 0 < e → Whole ask (d+1) (n+1) m (e-1) (t+1) ∧ Split ask (d+1) n m (e-1) t) :
    Split ask (d+1) (n+1) m e t := by
  intro s u w k l r sep fresh older out win
  obtain ⟨j,q,rfl,next⟩ := probe l r sep fresh older win
  rcases query l q with ⟨a, sub, tree, b, same⟩ |
    ⟨depth, eq, a, b, asub, bsub, near, ta, tb, no, y, hy, hit⟩
  · have keep := (fresh.sub sub).keep same
    by_cases pos : 0 < e
    · have := (old pos).1 tree keep
        ((out.pay pos q b).sub (sub.trans Set.subset_union_left)) (next b)
      omega
    rcases eligible (by omega) with enough | fallback
    case inr =>
      have := fallback.1 tree keep (.inl rfl) (next b)
      omega
    have ext := reserve_of_sibling (restrict sep sub Set.Subset.rfl) r older enough q b
    obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have := (reserve_bounds (by omega : d+1 ≤ i) t).1 tree keep ext (next b)
    omega
  obtain rfl : n = depth := by omega
  obtain ⟨x, hx⟩ := TreeLies.nonempty ta
  have keep := (fresh.sub asub).keep (q := q) (b := False) (fun z hz => eq_false (no z hz))
  have mid := (fresh.sub bsub).pay (ask := ask) q False
  have miss : ¬∃ z ∈ u, ask q z :=
    fun h => no x hx (sep.2 q ⟨y,bsub hy,hit⟩ h x (.inl (asub hx)))
  have far := older.miss miss
  have across := restrict sep (Set.union_subset asub bsub) Set.Subset.rfl
  have saved := (out.split ⟨y,.inl (bsub hy),hit⟩ ⟨x,.inl (asub hx),no x hx⟩).sub
    (Set.union_subset_union (Set.union_subset asub bsub) (Set.Subset.refl u))
  obtain ⟨i,p,rfl,more⟩ := probe ta tb near keep mid (next False)
  by_cases other : (∃ z ∈ b, ask p z) ∨ (∃ z ∈ u, ask p z) ∨ ¬∃ z ∈ a, ask p z
  · by_cases pos : 0 < e
    · obtain _ | e := e
      · omega
      have := spend ta tb r near across keep mid far saved (old pos).2 more other
      omega
    obtain rfl : e = 0 := by omega
    rcases eligible rfl with enough | fallback
    · have := changed large (alt rfl) ta tb r near across keep mid far saved enough more other
      omega
    by_cases side : (∃ z ∈ b, ask p z) ∨ ∃ z ∈ u, ask p z
    · obtain ⟨ans,z,sub,tz,apart,hi,lo⟩ := spare tb r near across keep mid far side
      have := fallback.2 ta tz apart hi lo (.inl rfl) (more ans)
      omega
    have notB := fun h => side (.inl h)
    have notA := (other.resolve_left notB).resolve_left fun h => side (.inr h)
    have := fallback.2 ta tb near (keep.miss notA) (mid.miss notB) (.inl rfl) (more False)
    omega
  push Not at other
  obtain ⟨offB, offU, yes⟩ := other
  have kept := saved.split (q := p) (yes.imp fun _ h => ⟨.inl (.inl h.1),h.2⟩)
    ⟨y,.inl (.inr hy),offB y hy⟩
  have := prev (merge (merge ta tb near) r across)
    (((keep.pay p False).join (mid.miss fun ⟨z,hz,h⟩ => offB z hz h)).join
      (far.miss fun ⟨z,hz,h⟩ => offU z hz h)) kept (more False)
  omega

/-- With a single inside lie, triangular capacity must cover the
outside height plus one. -/
private theorem one (tr : Tree ask n s) (fresh : Rich s 1 w)
    (out : Outer ask s m 0 w) (win : Wins ask k 0 w)
    (room : n ≤ m) (tall : threshold (d+1) ≤ m+1) : n+d+5 ≤ k := by
  obtain ⟨r, tree, sep, live⟩ := out
  have tri := (weighted_apart tr fresh sep tree live (by omega) win).2
  have := triangular tall tri
  omega

/-- For a short inside tree the outside height plus two suffices.
The d-t shift is the weakest prior estimate that can pay for a
constant reply on the fresh child. -/
private theorem gap (large : d+2 ≤ n) (few : t ≤ d) (pos : 0 < t)
    (tall : threshold (d+1) ≤ m+1) (small : n+2 ≤ threshold (d-t)) :
    n+2+3*(t+1)+d+2 ≤ m+2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le few
  obtain _ | t := t
  · omega
  rw [show t+1+j-(t+1) = j by omega] at small
  have jp : 1 ≤ j := by
    by_contra bad
    rw [show j = 0 by omega] at small
    have : threshold 0 = 4 := by decide
    omega
  unfold threshold at *
  have a := twice_capacity (t+1+j+1+3)
  have b := twice_capacity (j+3)
  rw [show t+1+j+1+3-1=t+1+j+3 by omega] at a
  rw [show j+3-1=j+2 by omega] at b
  have aux := Nat.mul_le_mul (show 1 ≤ j+t+1 by omega) (show 1 ≤ t+1 by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm j t,
    Nat.mul_comm j 3, Nat.mul_comm t 3, Nat.mul_comm j 2] at a b aux
  omega

private theorem edge (few : t ≤ d) (tall : threshold (d+1) ≤ m+1) :
    d+4+3*(t+1)+d+2 ≤ m+4 := by
  unfold threshold at tall
  have a := twice_capacity (d+1+3)
  rw [show d+1+3-1 = d+3 by omega] at a
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul,
    Nat.mul_comm d 3] at a
  have : 3*d ≤ d*d+2 := by
    by_cases big : 3 ≤ d
    · have := Nat.mul_le_mul_right d big
      omega
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  omega

/-- At the boundary of the prior estimate, a splitting question
retains the exterior. The next answer must distinguish it from a
candidate with at least one lie. -/
private theorem near_top (pos : 0 < t) (room : n+2 ≤ m) (cost : n+2+3*(t+1)+d+2 ≤ m+4)
    (base : Half ask (n+1) t 0 (n+2+3*(t+1)+d+1)) :
    Split ask (d+1) (n+1) m 0 t := by
  intro s u w k l r sep fresh older out win
  obtain ⟨j,q,rfl,next⟩ := probe l r sep fresh older win
  by_cases constant : ∃ b : Prop, ∀ x ∈ s ∪ u, ask q x = b
  · obtain ⟨b,same⟩ := constant
    have := base l r sep (fresh.keep fun x hx => same x (.inl hx))
      (older.keep fun x hx => same x (.inr hx)) (.inl rfl) (next b)
    omega
  have hit : ∃ x ∈ s ∪ u, ask q x := by
    by_contra bad
    exact constant ⟨False,fun x hx => eq_false fun h => bad ⟨x,hx,h⟩⟩
  have miss : ∃ x ∈ s ∪ u, ¬ask q x := by
    by_contra bad
    push Not at bad
    exact constant ⟨True,fun x hx => eq_true (bad x hx)⟩
  obtain ⟨v,tree,apart,live⟩ := (out.split hit miss).sub Set.subset_union_left
  have rich : Rich s 1 (update ask w q False) := fun x hx =>
    Nat.lt_of_le_of_lt pos (fresh.pay q False x hx)
  have := (weighted_apart l rich apart tree live (by omega) (next False)).1
  omega


/-- Use the preceding shift for the exterior, and any earlier shift
on the inside. Strong induction lets the chosen shift depend on the
inside lie allowance. -/
private theorem external_step (all : ∀ j ≤ d, Local ask j) (prev : External ask d) :
    External ask (d+1) := by
  have old : Local ask d := all d le_rfl
  intro n m e t large room tall
  have prior : threshold d ≤ m := by rw [threshold_succ] at tall; omega
  induction e generalizing n t with
  | zero =>
    induction t with
    | zero =>
      constructor
      · intro s w k tr fresh out win
        have := one tr fresh out win room tall
        omega
      intro s u w k l _ _ fresh _ out win
      have := one l fresh (out.sub Set.subset_union_left) win (by omega) tall
      omega
    | succ t ih =>
      have usePrior (wide : threshold (d-(t+1)) ≤ n+2) :=
        all (d-(t+1)) (by omega) (n := n+1) (t := t+1) (by omega) wide
      by_cases wide : threshold (d-(t+1)) ≤ n+2
      case neg =>
        have few : t+1 ≤ d := by
          by_contra bad
          rw [show d-(t+1) = 0 by omega] at wide
          have : threshold 0 = 4 := by decide
          omega
        have cost := gap (by omega : d+2 ≤ n) few (by omega) tall (by omega)
        constructor
        · intro s w k tr fresh out win
          obtain ⟨r,tree,sep,live⟩ := out
          have := (weighted_apart tr (fun x hx => (show 1 ≤ t+2 by omega).trans_lt (fresh x hx))
            sep tree live (by omega) win).1
          omega
        intro s u w k l _ _ fresh _ out win
        obtain ⟨r,tree,sep,live⟩ := out.sub Set.subset_union_left
        have := (weighted_apart l (fun x hx => (show 1 ≤ t+2 by omega).trans_lt (fresh x hx))
          sep tree live (by omega) win).1
        omega
      have start := usePrior wide
      have base : Full ask (n+2) (t+2) 0 (n+2+3*(t+2)+d+1) := Full.lower start.1 (by omega)
      have h : Split ask (d+1) (n+1) m 0 (t+1) := by
        by_cases ok : d+1 ≤ t+1 ∨ threshold (d-(t+1)) ≤ n+1 ∧ d+3 ≤ n
        case neg =>
          apply near_top (by omega) room _ (Half.lower start.2 (by omega))
          by_cases low : d+3 ≤ n
          · have := gap (by omega : d+2 ≤ n) (by omega : t+1 ≤ d) (by omega) tall (by omega)
            omega
          have := edge (by omega : t+1 ≤ d) tall
          omega
        obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
        have alt := prev (n := i) (e := 0) (t := t+1) (m := m) (by omega) (by omega) (by omega)
        intro l r sep fresh older out win
        refine advance (by omega) ?_ (fun _ => alt.2) ih.1
          (fun h => (Nat.lt_irrefl 0 h).elim) l r sep fresh older out win
        intro _
        rcases ok with enough | ⟨wide',size⟩
        · exact .inl enough
        have h := all (d-(t+1)) (by omega) (n := i+1) (t := t+1) (by omega) wide'
        exact .inr ⟨Full.lower h.1 (by omega), Half.lower h.2 (by omega)⟩
      exact ⟨whole (fun _ => base) h (fun h => (Nat.lt_irrefl 0 h).elim), h⟩
  | succ e ih =>
    obtain _ | n := n
    · omega
    have step (a : ℕ) (lower : Whole ask (d+1) (n+3) m (e+1) a) :
        Whole ask (d+1) (n+3) m (e+1) (a+1) ∧ Split ask (d+1) (n+2) m (e+1) a := by
      have h : Split ask (d+1) (n+2) m (e+1) a :=
        advance (by omega) (fun h => (Nat.succ_ne_zero e h).elim) (fun h => (Nat.succ_ne_zero e h).elim)
          lower (fun _ => ih (n := n) (t := a) (by omega) (by omega))
      exact ⟨whole (fun h => (Nat.succ_ne_zero e h).elim) h (fun _ => (ih (n := n+1) (t := a) (by omega) room).1), h⟩
    induction t with
    | zero =>
      apply step
      intro s w k _ _ out win
      obtain ⟨r, tree, _, live⟩ := out
      obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
      have := (old (n := i) (t := e) (by omega) prior).1 tree live (.inl rfl) win
      omega
    | succ t lower => exact step (t+1) lower.1

/-- A third split leaves an outside tree three levels taller than
the fresh arm's children. Use it on the fourth answer, or restore a
uniform tree with one fewer lie. -/
private theorem confined (ext : External ask (d+1))
    (tall : threshold (d+1) ≤ n+4) (room : t+d+2 ≤ n)
    (prev : Full ask (n+4) (t+1) 0 (n+4+4*(t+1)+(d+1))) :
    Inside ask (n+2) (t+1) 0 (n+4+4*(t+2)+(d+1)) := by
  intro s u v w k q l m far near outer fresh middle older _ mid off next
  have h := ext (n := n) (m := n+3) (t := t+1) (e := t) (by omega) (by omega) tall
  rcases query l q with ⟨a, sub, tree, b, same⟩ |
    ⟨i, eq, a, b, asub, bsub, sep, ta, tb, no, _⟩
  · have := h.1 tree ((fresh.sub sub).keep same)
      ⟨v, far, restrict outer (sub.trans Set.subset_union_left) Set.Subset.rfl,
        older.pay q b⟩ (next b)
    omega
  obtain rfl : n+1 = i := by omega
  have part := Set.union_subset asub bsub
  have edge := restrict outer (Set.union_subset_union part (Set.Subset.refl u)) Set.Subset.rfl
  have across := restrict near part Set.Subset.rfl
  have high := (fresh.sub asub).keep (q := q) (b := False) fun z hz => eq_false (no z hz)
  have low := (fresh.sub bsub).pay (ask := ask) q False
  have old := middle.miss mid
  have out : Outer ask ((a ∪ b) ∪ u) (n+3) (t+1) (update ask w q False) :=
    ⟨v,far,edge,older.miss off⟩
  obtain ⟨j,p,rfl,more⟩ := probe ta tb sep high low (next False)
  by_cases other : (∃ x ∈ b, ask p x) ∨ (∃ x ∈ u, ask p x) ∨ ¬∃ x ∈ a, ask p x
  · have := spend ta tb m sep across high low old out h.2 more other
    omega
  push Not at other
  obtain ⟨missB, missU, hit⟩ := other
  obtain ⟨z,hz⟩ := TreeLies.nonempty tb
  have missV : ¬∃ x ∈ v, ask p x :=
    fun yes => missB z hz (edge.2 p (hit.imp fun _ h => ⟨.inl (.inl h.1),h.2⟩)
      yes z (.inl (.inl (.inr hz))))
  have left := (high.pay p False).join (low.miss (q := p) fun ⟨x,hx,h⟩ => missB x hx h)
  have right := old.miss (q := p) (ask := ask) fun ⟨x,hx,h⟩ => missU x hx h
  have all := (left.join right).join ((older.miss off).miss missV)
  have := prev (merge (merge (merge ta tb sep) m across) far edge) all (.inl rfl) (more False)
  omega

private theorem local_step (old : Local ask d) (ext : External ask (d+1)) :
    Local ask (d+1) := by
  intro n t large tall
  have prev : threshold d ≤ n := by rw [threshold_succ] at tall; omega
  have lower := tall_enough d
  induction t with
  | zero =>
    constructor
    · intro s w k tr fresh _ win
      have := triangular tall (weighted tr fresh win).2
      omega
    intro s u w k l r sep fresh older _ win
    have := triangular tall (weighted_apart l fresh sep r older (by omega) win).2
    omega
  | succ t ih =>
    by_cases dense : n+1-3 ≤ t+2+d
    · have h := old (n := n) (t := t+1) large (by omega)
      exact ⟨Full.lower h.1 (by omega), Half.lower h.2 (by omega)⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
    have h := old (n := i+2) (t := t+1) (by omega) prev
    have half : Half ask (i+3) (t+1) 0 (i+4+3*(t+2)+min (t+2+(d+1)) (i+4-3)) := by
      rw [show i+4+3*(t+2)+min (t+2+(d+1)) (i+4-3) = i+4+4*(t+2)+(d+1) by omega]
      exact half_step (Full.lower h.1 (by omega)) (Half.lower h.2 (by omega))
        (confined ext tall (by omega) (Full.lower ih.1 (by omega)))
    exact ⟨full_step half (fun h => (Nat.lt_irrefl 0 h).elim), half⟩

private theorem series (d : ℕ) : Local ask d ∧ External ask d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
   cases d with
   | zero =>
    constructor
    · intro n t large _
      obtain _ | n := n
      · omega
      obtain _ | n := n
      · exact reserve_bounds (ask := ask) (n := 0) (e := 0) le_rfl t
      exact HarmonicLiftSaturation.bounds n t
    intro n m e t large _ _
    have out {s : Set A} {w : A → ℕ} (live : Outer ask s m e w) : Reserve ask s (e+1) w := by
      obtain ⟨r, tree, sep, fresh⟩ := live
      obtain ⟨z, hz⟩ := TreeLies.nonempty tree
      exact .inr ⟨z, restrict sep Set.Subset.rfl (Set.singleton_subset_iff.mpr hz), fresh z hz⟩
    have orig := reserve_bounds (ask := ask) (n := n) (e := e+1) large t
    constructor
    · intro s w k tr fresh live win
      have := orig.1 tr fresh (out live) win
      omega
    intro s u w k l r sep fresh older live win
    have := orig.2 l r sep fresh older (out live) win
    omega
   | succ d =>
    have prev := ih d (by omega)
    have ext : External ask (d+1) := external_step (fun j hj => (ih j (by omega)).1) prev.2
    exact ⟨local_step prev.1 ext, ext⟩

/-- Outside candidates have e lies each. The shift is paid for by
the height of that tree even when all its answers must be truthful. -/
theorem necessary_outside (tr : Tree ask n s) (other : Tree ask m u) (sep : Apart ask s u)
    (fresh : ∀ x ∈ s, t+1 < w x) (older : ∀ x ∈ u, e < w x)
    (large : e+d+3 ≤ n) (room : n ≤ m) (tall : threshold d ≤ m+1) (win : Wins ask k 0 w) :
    n + 3*(t+1) + e + d + 1 ≤ k := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  exact ((series (ask := ask) d).2 (n := i) (e := e) (t := t) (by omega) room tall).1
    tr fresh ⟨u,other,sep,older⟩ win

/-- Every d passing the quadratic height test is available, even in
a residual containing unrelated candidates outside this tree. -/
theorem necessary_tree {u : ℕ} (tr : Tree ask n s) (large : threshold d ≤ n)
    (tp : 0 < t) (fresh : ∀ x ∈ s, t < w x) (win : Wins ask k u w) :
    n + 3*t + min (t+d) (n-3) + u ≤ k := by
  have enough := tall_enough d
  have hard : ¬Done w := by
    intro stop
    have := Feasible.height (ask := ask) (t := t) (k := 0) (n := n) ⟨s,w,tr,fresh,stop⟩
    omega
  obtain ⟨le, clean⟩ := Wins.strip win hard
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a, t = a+1 := ⟨t-1,by omega⟩
  have := ((series (ask := ask) d).1 (n := i) (t := a) (by omega) large).1 tr fresh
    (.inl rfl) clean
  omega

section Words

variable {ask : Q → Word → Prop} {u : ℕ}

/-- A height-dependent improvement up to the root-two line. -/
theorem necessary (model : Represented ask n) (large : threshold d ≤ n) (tp : 0 < t)
    (win : Sequential ask {x | x.length = n} k u t) :
    n + 3*t + min (t+d) (n-3) + u ≤ k := by
  rw [← extensions_nil] at win
  exact necessary_tree (tree [] n (by simpa using model)) large tp
    (fun x hx => by simp [initial,hx]) win

theorem sharp (large : threshold d ≤ n) : SharpFrom n (n-(d+3)) := by
  intro a le j win
  by_cases pos : 0 < a
  · have := necessary (prefix_represented n) large pos win
    omega
  have enough := tall_enough d
  have := HarmonicLiftThreeSurvivors.necessary (n := n) (by omega) win
  cases d with
  | zero => omega
  | succ d =>
    rw [threshold_succ] at large
    have prev := tall_enough d
    omega

/-- Uniform optimality on a strip extending below one lie per digit. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (height : 3 ≤ n) (large : threshold d ≤ n) (dense : n ≤ t+d+3) :
    Sequential ask {x | x.length = n} k u t ↔ 2*n + 3*t - 3 + u ≤ k := by
  by_cases pos : 0 < t
  · exact (sharp large).exact_budget model sel height (by omega) pos
  cases d with
  | zero => exact HarmonicLiftSaturation.exact_budget model sel height (by omega)
  | succ d =>
    rw [threshold_succ] at large
    have := tall_enough d
    omega

end Words

/-- The shifted lower bound is compatible with the rounded envelope
at every admissible integer height and allowance. -/
theorem rounded_comparison (height : 3 ≤ n) (large : threshold d ≤ n) (tp : 0 < t) :
    n + 3*t + min (t+d) (n-3) ≤ n + 2*t + Rounded.envelope (n-1) t - 2 :=
  necessary (prefix_represented n) large tp (HarmonicLiftRoot.rounded (prefix_selects n)
    height tp 0)

/-- A quadratic height threshold is necessary for any shift valid
at every positive allowance. At the triangular height for overhead
d+3 one lie can be handled one question below the proposed line. -/
theorem obstruction (dp : 0 < d) :
    let h := capacity (d+3)
    Game h 1 (h+d+3) ∧ h+d+3 < h + 3*1 + min (1+d) (h-3) ∧ threshold d = h+1 := by
  dsimp only
  have eq := twice_capacity (d+3)
  constructor
  · apply (HarmonicLiftOneLie.exact_budget (prefix_represented _) (prefix_selects _) _ _).mpr
    rw [show capacity (d+3)+d+3-0-capacity (d+3) = d+3 by omega, eq]
  rw [show d+3-1 = d+2 by omega] at eq
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d 2] at eq
  refine ⟨?_, rfl⟩
  omega

end Max.HarmonicLiftOutsideShift
