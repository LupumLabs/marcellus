import Max.Heat.HarmonicLiftAnnulus
import Max.Heat.PrefixHistoryThresholds

/-!
# The five-lie boundary at ten digits

A compressed history can keep an entire older sibling as a reserve.
The largest minimum weight among these siblings pays for a shifted
outside estimate, even when the sibling is several levels higher.
-/

namespace Max.HarmonicLiftBoundary

open BatchedProbes AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftDensity HarmonicLiftOutsider HarmonicLiftOutsideShift
open HarmonicLiftAnnulus PrefixHistory TreeLies

set_option autoImplicit false

variable {n k e : ℕ} {p : Word} {w : Word → ℕ} {s : Trie n}

/-- A full block with minimum weight v, beside a block at least as tall
with minimum weight e. Zero e permits an empty exterior. -/
private def price (n v e : ℕ) : ℕ :=
  if v < 2 ∨ n < 6 then 0 else
    max (if n = 10 ∧ 3 ≤ v ∧ v ≤ 5 then 12 + 4*(v-1) else 0)
      (max (if 7 ≤ n then n + 3*(v-1) + min v (n-3) else 0)
        (if 0 < e then n + 3*(v-1) + 1 + min e (n-3) else 0))

private def Outside (p : Word) (n e : ℕ) (w : Word → ℕ) : Prop :=
  0 < e → ∃ m r, n ≤ m ∧ Tree cut m r ∧ Apart cut (extensions p n) r ∧ Rich r (e-1) w

private theorem price_le (fresh : ∀ x ∈ extensions p n, s.least ≤ w x)
    (out : Outside p n e w) (win : Wins cut k 0 w) : price n s.least e ≤ k := by
  unfold price
  split
  · exact Nat.zero_le _
  have tr := tree p n (prefix_represented _)
  have live : Rich (extensions p n) (s.least-1) w := fun x hx =>
    lt_of_lt_of_le (by omega) (fresh x hx)
  refine max_le ?_ (max_le ?_ ?_)
  · split
    · have bound := cost_le.mpr (game_of_tree tr live win)
      have : n = 10 := by omega
      subst n
      rcases (show s.least - 1 = 2 ∨ s.least - 1 = 3 ∨ s.least - 1 = 4 by omega)
        with h | h | h <;> rw [h] at bound ⊢
      · exact ten_two.trans bound
      · exact ten_three.trans bound
      · exact ten_four.trans bound
    exact Nat.zero_le _
  · split
    · have := necessary_tree tr (d := 1) (by rw [show threshold 1 = 7 by decide]; omega)
        (by omega : 0 < s.least-1) live win
      omega
    exact Nat.zero_le _
  split
  · obtain ⟨m,r,room,other,sep,older⟩ := out (by omega)
    have hi : Rich (extensions p n) (s.least-2+1) w := by
      rwa [show s.least-2+1 = s.least-1 by omega]
    have lo : Rich r (min e (n-3) - 1) w := fun x hx =>
      lt_of_le_of_lt (by omega) (older x hx)
    have := necessary_outside tr other sep hi lo (d := 1) (by omega) room
      (by rw [show threshold 1 = 7 by decide]; omega) win
    omega
  exact Nat.zero_le _

private def extra : {n : ℕ} → Trie n → ℕ → ℕ
  | n, .uniform v, e => price n v e
  | n+1, .fork l r, e => max (price (n+1) (min l.least r.least) e)
      (max (extra l (max e r.least)) (extra r (max e l.least)))

private def Under (w : Word → ℕ) (p : Word) (s : Trie n) : Prop :=
  ∀ x : Word, x.length = n → w (p ++ x) = s.weight x

private theorem Under.fresh (under : Under w p s) :
    ∀ x ∈ extensions p n, s.least ≤ w x := by
  rintro _ ⟨x,len,rfl⟩
  rw [under x len]
  exact Trie.least_le len

private theorem child {parent : Trie (n+1)} (under : Under w p parent)
    (out : Outside p (n+1) e w) (b : Bool) :
    Under w (p ++ [b]) (parent.child b) ∧
      Outside (p ++ [b]) n (max e (parent.child (!b)).least) w := by
  have sub (c : Bool) : Under w (p ++ [c]) (parent.child c) := by
    intro x len
    rw [Trie.weight_child, List.append_assoc]
    exact under (c :: x) (by simp [len])
  refine ⟨sub b, ?_⟩
  rcases le_total (parent.child (!b)).least e with le | le
  · rw [max_eq_left le]
    intro pos
    obtain ⟨m,r,room,other,sep,older⟩ := out pos
    refine ⟨m,r,by omega,other,restrict sep ?_ Set.Subset.rfl,older⟩
    rintro _ ⟨x,len,rfl⟩
    exact ⟨b :: x, by simp [len], by simp⟩
  rw [max_eq_right le]
  intro pos
  refine ⟨n,extensions (p ++ [!b]) n,le_rfl,tree _ _ (prefix_represented _),?_,?_⟩
  · apply HarmonicLiftMixed.apart (prefix_represented (p.length+1+n)) (by simp) (by simp)
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
    cases b <;> simp at eq
  exact fun x hx => lt_of_lt_of_le (by omega) ((sub (!b)).fresh x hx)

private theorem extra_le (under : Under w p s) (out : Outside p n e w)
    (win : Wins cut k 0 w) : extra s e ≤ k := by
  induction s generalizing p e with
  | uniform => exact price_le under.fresh out win
  | fork l r il ir =>
    have left := child under out false
    have right := child under out true
    exact max_le (price_le under.fresh out win) (max_le (il left.1 left.2) (ir right.1 right.2))

/-- Keep both the best single outside candidate and the best complete
outside tree. They need not come from the same sibling. -/
def lower (s : Trie n) := max (s.reserve 0) (extra s 0)

theorem lower_le (win : Wins cut k 0 s.weight) : lower s ≤ k :=
  max_le (Trie.reserve_le win)
    (extra_le (p := []) (fun _ _ => rfl) (fun h => (Nat.lt_irrefl 0 h).elim) win)

-- The best single outsider gives 21. The whole sibling forces one more.
example : let s : Trie 7 := .fork (.uniform 5) (.uniform 3)
    s.reserve 0 = 21 ∧ lower s = 22 ∧ ¬ Wins cut 21 0 s.weight := by
  refine ⟨by decide, by decide, fun win => ?_⟩
  exact (by decide : ¬ lower (Trie.fork (n := 6) (.uniform 5) (.uniform 3)) ≤ 21)
    (lower_le win)

/-- Heuristic for proposing covers only. Prefer an immediate obstruction,
then the larger lower bound. At odd budgets break ties in favor of
the larger peak. The checker verifies each proposed answer. -/
private def choose (s : Trie n) (k : ℕ) (p : Word) : Bool :=
  let no := s.reply p false
  let yes := s.reply p true
  let a := lower no
  let b := lower yes
  a < k && (a < b || (a == b && k % 2 == 1 && no.peak < yes.peak))

/-- A rejection covers all descendants. Of the acceptances, only the
deepest are needed. The empty prefix also needs an accepting cover. -/
private def front (s : Trie n) (k : ℕ) : List (Word × Bool) :=
  let moves := s.probes.foldl (fun (ms : List (Word × Bool)) p =>
    if p.isEmpty || ms.any (fun (q,b) => !b && decide (q <+: p)) then ms else
    (p,choose s k p) :: ms) []
  let kept := moves.filter fun (p,b) =>
    !b || !moves.any (fun (q,c) => c && p != q && decide (p <+: q))
  if kept.any Prod.snd then kept else ([false],true) :: kept

private def search : ℕ → Trie n → Option Refutation
  | 0, _ => none
  | k+1, s => do
    if k+1 < lower s then return .over
    let moves ← (front s (k+1)).mapM fun (p,b) => do
      return (p,b,← search k (s.reply p b))
    return .split moves

/-- A uniform start with at least one lie has the same price, up to one
question, as keeping one fresh half. The first probe of the given strategy
can have any depth. Rotate it into the left half and reject that whole half. -/
theorem half_iff {t : ℕ} :
    Game (n+1) (t+1) (k+1) ↔ Wins cut k 0
      (Trie.fork (n := n) (.uniform (t+1)) (.uniform (t+2))).weight := by
  constructor
  · let s : Trie (n+1) := .uniform (t+2)
    have init : initial {x : Word | x.length = n+1} (t+1) = s.weight := by
      funext x
      simp [s, initial, Trie.weight]
    rw [Game, Sequential, init]
    intro win
    have live : ¬Done s.weight := by
      intro stop
      have pos (b : Bool) : 0 < s.weight (b :: List.replicate n false) := by
        simp [s, Trie.weight]
      have := stop (pos false) (pos true)
      simp at this
    obtain ⟨q,pos,_,_,_,_,next⟩ := nonconstant s.support live win
    cases q with
    | nil => simp at pos
    | cons b q =>
      have half : Wins cut k 0 (s.reply (false :: q) false).weight := by
        rw [← s.physical (ask := cut) (q := false :: q) (fun _ _ => Iff.rfl) false]
        exact (equivalent s.support (fun x y hx hy _ _ => by simp [s, Trie.weight, hx, hy])
          (List.nil_prefix (l := b :: q)) (List.nil_prefix (l := false :: q)) rfl _).mp (next _)
      have cover : Covers (false :: q) false [false] := ⟨q,rfl⟩
      have le := half.weaken (weaken cover)
      simpa [s, Trie.reply, Trie.child, Trie.charge, Trie.join] using le
  intro win
  have sep : Apart cut (extensions [true] n) (extensions [false] n) := by
    apply HarmonicLiftMixed.apart (prefix_represented (n+1)) (by simp [Nat.add_comm]) (by simp [Nat.add_comm])
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
    simp at eq
  refine game_of_half (tree _ _ (prefix_represented _)) (tree _ _ (prefix_represented _))
    sep ?_ ?_ win
  · rintro _ ⟨x,len,rfl⟩
    simp [Trie.weight, len]
  rintro _ ⟨x,len,rfl⟩
  simp [Trie.weight, len]

private def propose : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some cert := search 30 (Trie.fork (n := 9) (.uniform 5) (.uniform 6))
    | throwError "failed to find a ten-digit refutation"
  return Lean.toExpr cert

private def cert : Refutation := by_elab propose

theorem ten_fails : ¬ Game 10 5 31 :=
  fun win => Refutation.excludes lower_le (t := cert) (by decide +kernel) (half_iff.mp win)

/-- The previous height already saturates at five, so the trade extends
the refutation to every larger allowance. -/
theorem ten_sharp : SharpFrom 10 5 := by
  have prev : SharpFrom 9 5 := sharp (n := 9) (d := 1) (by decide)
  exact prev.next.mpr ten_fails

theorem ten_five : cost 10 5 = 32 :=
  le_antisymm (cost_le.mpr (root_two (t := 5) (prefix_selects 10) (by decide) (by decide) 0))
    (ten_sharp 5 le_rfl _ (attained 10 5))

end Max.HarmonicLiftBoundary
