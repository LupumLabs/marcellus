import Max.Heat.HarmonicLiftOrbit
import Max.Heat.TreeLieRuns

/-!
# Three questions at the top of a prefix tree

A full tree with a fresh child and a sibling with one fewer lie can
simulate the state after a first bit probe, in either orientation.
After two splitting probes a fresh quarter has two older siblings.
The next probe either restores the whole tree at one fewer lie or
preserves a fresh quarter and an older quarter. This gives a second
way to trade height for credit.
-/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes BatchedProbes HarmonicLiftBatches HarmonicLiftOrbit TreeLies

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n t k : ℕ} {s u v : Set A}
  {w : A → ℕ}

theorem prefix_selects (n : ℕ) : Selects cut n := by
  intro p _
  exact ⟨p, fun x _ => by rw [cut, List.prefix_iff_eq_take, eq_comm]⟩

theorem prefix_represented (n : ℕ) : Represented cut n := by
  intro p
  by_cases fit : p.length ≤ n
  · obtain ⟨⟨a,b,c⟩, test⟩ := mixed_selects n p fit
    exact .inl ⟨a,b,c, fun x lx => by
      rw [cut, List.prefix_iff_eq_take, eq_comm]
      exact (test x lx).symm⟩
  exact .inr fun x lx h => fit (h.length_le.trans_eq lx)

/-- A legal budget on all length-n words with unrestricted prefix probes. -/
def Game (n t k : ℕ) : Prop :=
  Sequential cut {x | x.length = n} k 0 t

private structure Label (ask : Q → A → Prop) (n : ℕ) (s : Set A) (f : Word → A) : Prop where
  mem : ∀ x : Word, x.length = n → f x ∈ s
  inj : ∀ x y : Word, x.length = n → y.length = n → f x = f y → x = y
  cut : ∀ q, ∃ p : Word, ∀ x : Word, x.length = n → (ask q (f x) ↔ p <+: x)

private def pair (b : Bool) (f g : Word → A) : Word → A
  | [] => f []
  | i :: x => if i = b then f x else g x

private theorem join {f g : Word → A} (l : Label ask n s f) (r : Label ask n u g)
    (sep : Apart ask s u) (b : Bool) : Label ask (n+1) (s ∪ u) (pair b f g) := by
  constructor
  · rintro (_ | ⟨i,x⟩) hx
    · simp at hx
    simp only [List.length_cons, Nat.succ.injEq] at hx
    rw [pair]
    split
    · exact .inl (l.mem x hx)
    exact .inr (r.mem x hx)
  · rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) hx hy eq <;> simp at hx hy
    have diff (x y : Word) (hx : x.length = n) (hy : y.length = n) : f x ≠ g y := by
      intro same
      exact Set.disjoint_left.mp sep.1 (l.mem x hx) (same.symm ▸ r.mem y hy)
    cases b <;> cases i <;> cases j <;>
      simp [pair, diff x y hx hy, (diff y x hy hx).symm] at eq ⊢
    all_goals first | exact l.inj x y hx hy eq | exact r.inj x y hx hy eq
  intro q
  by_cases left : ∃ x ∈ s, ask q x
  · by_cases right : ∃ x ∈ u, ask q x
    · refine ⟨[], ?_⟩
      rintro (_ | ⟨i,x⟩) hx
      · simp at hx
      simp only [List.length_cons, Nat.succ.injEq] at hx
      refine iff_of_true (sep.2 q left right _ ?_) List.nil_prefix
      rw [pair]
      split
      · exact .inl (l.mem x hx)
      exact .inr (r.mem x hx)
    obtain ⟨p, test⟩ := l.cut q
    refine ⟨b :: p, ?_⟩
    rintro (_ | ⟨i,x⟩) hx
    · simp at hx
    simp only [List.length_cons, Nat.succ.injEq] at hx
    have no : ¬ask q (g x) := fun h => right ⟨_, r.mem x hx, h⟩
    cases b <;> cases i <;> simp [pair, no, test x hx]
  obtain ⟨p, test⟩ := r.cut q
  refine ⟨(!b) :: p, ?_⟩
  rintro (_ | ⟨i,x⟩) hx
  · simp at hx
  simp only [List.length_cons, Nat.succ.injEq] at hx
  have no : ¬ask q (f x) := fun h => left ⟨_, l.mem x hx, h⟩
  cases b <;> cases i <;> simp [pair, no, test x hx]

private theorem label (tr : Tree ask n s) : ∃ f, Label ask n s f := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := tr
    refine ⟨fun _ => x, fun _ _ => hx, ?_, ?_⟩
    · intro u v hu hv _
      simp [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv]
    intro q
    by_cases yes : ask q x
    · exact ⟨[], by simp [yes]⟩
    exact ⟨[true], fun y hy => by simp [yes, List.length_eq_zero_iff.mp hy]⟩
  | succ n ih =>
    obtain ⟨l, r, ls, rs, dis, tl, tr, cross⟩ := tr
    obtain ⟨f, hf⟩ := ih tl
    obtain ⟨g, hg⟩ := ih tr
    have both := join hf hg ⟨dis, cross⟩ true
    exact ⟨_, fun x hx => Set.union_subset ls rs (both.mem x hx), both.inj, both.cut⟩

private theorem pull {f : Word → A} (lab : Label ask n s f) (win : Wins ask k 0 w)
    {v : Word → ℕ} (le : ∀ x, 0 < v x → x.length = n ∧ v x ≤ w (f x)) :
    Wins cut k 0 v := by
  apply simulate f _ _ _ win
  · exact fun x hx y hy => lab.inj x y (le x hx).1 (le y hy).1
  · intro x
    by_cases live : 0 < v x
    · exact (le x live).2
    omega
  intro q
  obtain ⟨p, test⟩ := lab.cut q
  exact ⟨p, id, fun x hx => propext (test x (le x hx).1)⟩

/-- A strategy on any full tree restricts to one on canonical words. -/
theorem game_of_tree (tr : Tree ask n s) (fresh : ∀ x ∈ s, t < w x)
    (win : Wins ask k 0 w) : Game n t k := by
  obtain ⟨f, lab⟩ := label tr
  apply pull lab win
  intro x hx
  by_cases lx : x.length = n
  · simpa [initial, lx] using fresh (f x) (lab.mem x lx)
  simp [initial, lx] at hx

/-- The fresh arm can represent either answer to a first-bit test. -/
theorem game_of_half (l : Tree ask n s) (r : Tree ask n u) (sep : Apart ask s u)
    (fresh : ∀ x ∈ s, t+1 < w x) (older : ∀ x ∈ u, t < w x)
    (win : Wins ask k 0 w) : Game (n+1) (t+1) (k+1) := by
  obtain ⟨f, lf⟩ := label l
  obtain ⟨g, rg⟩ := label r
  apply step [true]
  intro ans
  classical
  apply pull (join lf rg sep (decide ans)) win
  intro x hx
  have lx : x.length = n+1 := by
    by_contra bad
    simp [update, initial, bad] at hx
  refine ⟨lx, ?_⟩
  obtain _ | ⟨i,x⟩ := x
  · simp at lx
  have len : x.length = n := by simpa using lx
  have hi := fresh _ (lf.mem x len)
  have lo := older _ (rg.mem x len)
  cases i <;> by_cases yes : ans <;>
    simp [pair, initial, update, cut, yes, len] <;> omega

private theorem probe (tr : Tree ask n s) (other : Tree ask n u) (sep : Apart ask s u)
    (fresh : ∀ x ∈ s, t+1 < w x) (older : ∀ x ∈ u, t < w x)
    (win : Wins ask k 0 w) :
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

private theorem away {q : Q} (miss : ¬∃ x ∈ s, ask q x)
    (fresh : ∀ x ∈ s, t < w x) : ∀ x ∈ s, t < update ask w q False x := by
  intro x hx
  have no : ¬ask q x := fun h => miss ⟨x, hx, h⟩
  simpa [update, no] using fresh x hx

private theorem restrict_apart {l r : Set A} (sep : Apart ask s u)
    (ls : l ⊆ s) (ru : r ⊆ u) : Apart ask l r :=
  ⟨sep.1.mono ls ru, fun q a b x hx =>
    sep.2 q (a.imp fun _ h => ⟨ls h.1, h.2⟩) (b.imp fun _ h => ⟨ru h.1, h.2⟩)
      x (Set.union_subset_union ls ru hx)⟩

/-- A question missing the fresh quarter but hitting its immediate
sibling can leave a distant quarter in place of that sibling. -/
private theorem quarter (l : Tree ask n s) (r : Tree ask n u) (far : Tree ask (n+1) v)
    (near : Apart ask s u) (outer : Apart ask (s ∪ u) v)
    (fresh : ∀ x ∈ s, t+1 < w x) (middle : ∀ x ∈ u, t < w x)
    (older : ∀ x ∈ v, t < w x) (win : Wins ask k 0 w) :
    Game (n+1) (t+1) k ∨ ∃ j, k = j+1 ∧ Game (n+2) t j := by
  obtain ⟨j, q, rfl, next⟩ := probe l r near fresh middle win
  have both (b : Prop) (all : ∀ x ∈ s ∪ u, ask q x = b) : Game (n+1) (t+1) (j+1) := by
    apply game_of_half l r near _ _ (next b)
    · intro x hx
      rw [update, if_pos (all x (.inl hx))]
      exact fresh x hx
    intro x hx
    rw [update, if_pos (all x (.inr hx))]
    exact middle x hx
  by_cases outside : ∃ x ∈ v, ask q x
  · left
    by_cases inside : ∃ x ∈ s ∪ u, ask q x
    · exact both True fun x hx => eq_true (outer.2 q inside outside x (.inl hx))
    exact both False fun x hx => eq_false fun h => inside ⟨x, hx, h⟩
  by_cases other : ∃ x ∈ u, ask q x
  · left
    by_cases hit : ∃ x ∈ s, ask q x
    · exact both True fun x hx => eq_true (near.2 q hit other x hx)
    obtain ⟨z, _, sub, _, _, tz, _, _⟩ := far
    exact game_of_half l tz (restrict_apart outer Set.subset_union_left sub)
      (away hit fresh) (fun x hx => away outside older x (sub hx)) (next False)
  right
  have inner : Tree ask (n+1) (s ∪ u) :=
    ⟨s, u, Set.subset_union_left, Set.subset_union_right, near.1, l, r, near.2⟩
  have tr : Tree ask (n+2) ((s ∪ u) ∪ v) :=
    ⟨_, _, Set.subset_union_left, Set.subset_union_right, outer.1, inner, far, outer.2⟩
  refine ⟨j, rfl, game_of_tree tr ?_ (next False)⟩
  rintro x ((hx | hx) | hx)
  · have := fresh x hx
    unfold update
    split <;> omega
  · exact away other middle x hx
  exact away outside older x hx

private theorem half (l : Tree ask (n+1) s) (r : Tree ask (n+1) u) (sep : Apart ask s u)
    (fresh : ∀ x ∈ s, t+1 < w x) (older : ∀ x ∈ u, t < w x)
    (win : Wins ask k 0 w) :
    (∃ j, k = j+1 ∧ Game (n+1) (t+1) j) ∨ (∃ j, k = j+2 ∧ Game (n+2) t j) := by
  obtain ⟨j, q, rfl, next⟩ := probe l r sep fresh older win
  rcases query l q with ⟨a, sub, tree, b, same⟩ |
    ⟨d, eq, a, b, asub, bsub, near, ta, tb, no, y, hy, hit⟩
  · refine .inl ⟨j, rfl, game_of_tree tree ?_ (next b)⟩
    intro x hx
    rw [update, if_pos (same x hx)]
    exact fresh x (sub hx)
  obtain rfl : n = d := by omega
  have keep (x) (hx : x ∈ a) : t+1 < update ask w q False x := by
    simpa [update, no x hx] using fresh x (asub hx)
  have mid (x) (hx : x ∈ b) : t < update ask w q False x := by
    have := fresh x (bsub hx)
    unfold update
    split <;> omega
  have miss : ¬∃ x ∈ u, ask q x := by
    obtain ⟨x, hx⟩ := TreeLies.nonempty ta
    exact fun h => no x hx (sep.2 q ⟨y, bsub hy, hit⟩ h x (.inl (asub hx)))
  rcases quarter ta tb r near (restrict_apart sep (Set.union_subset asub bsub) Set.Subset.rfl)
    keep mid (away miss older) (next False) with yes | ⟨i, rfl, low⟩
  · exact .inl ⟨j, rfl, yes⟩
  exact .inr ⟨i, rfl, low⟩

/-- Every winning budget on a full tree permits either two fewer
questions at one less level or three fewer questions at one less lie. -/
theorem trade (win : Feasible ask (t+1) (n+2) k) :
    (∃ j, k = j+2 ∧ Game (n+1) (t+1) j) ∨ (∃ j, k = j+3 ∧ Game (n+2) t j) := by
  obtain ⟨s, w, ⟨l, r, ls, rs, dis, tl, tr, cross⟩, fresh, ok⟩ := win
  have left (x) (hx : x ∈ l) := fresh x (ls hx)
  have right (x) (hx : x ∈ r) := fresh x (rs hx)
  have sep : Apart ask l r := ⟨dis, cross⟩
  obtain ⟨j, q, rfl, next⟩ :=
    probe tl tr sep left (fun x hx => Nat.lt_of_succ_lt (right x hx)) ok
  have finish {a b : Set A} (ta : Tree ask (n+1) a) (tb : Tree ask (n+1) b)
      (apart : Apart ask a b) (old : ∀ x ∈ b, t+1 < w x)
      (ans : Prop) (keep : ∀ x ∈ a, t+1 < update ask w q ans x) :
      (∃ i, j+1 = i+2 ∧ Game (n+1) (t+1) i) ∨ (∃ i, j+1 = i+3 ∧ Game (n+2) t i) := by
    have pay (x) (hx : x ∈ b) : t < update ask w q ans x := by
      have := old x hx
      unfold update
      split <;> omega
    rcases half ta tb apart keep pay (next ans) with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩
    · exact .inl ⟨i, rfl, h⟩
    exact .inr ⟨i, rfl, h⟩
  by_cases hit : ∃ x ∈ l, ask q x
  · by_cases other : ∃ x ∈ r, ask q x
    · apply finish tl tr sep right True
      intro x hx
      simpa [update, cross q hit other x (.inl hx)] using left x hx
    have rev : Apart ask r l :=
      ⟨dis.symm, fun p a b x hx => cross p b a x (by rwa [Set.union_comm])⟩
    exact finish tr tl rev left False (away other right)
  exact finish tl tr sep right False (away hit left)

end Max.HarmonicLiftRoot
