import Max.Heat.HarmonicLiftOneLie
import Max.Heat.TreeBacktrackBudget

/-!
# Backtracking prefix search with any number of lies

Keep the guessed prefixes on a stack. On yes, guess another block.
On no, discard the top prefix and check its parent. The root never
needs testing. At a leaf, stop once the number of extra copies
covers the current credit.

For each possible word, charge one unit for every stack entry it fails
to extend. Together with its remaining lies these charges are at most
the current credit. Popping always frees one unit, even when different
words explain the same negative answer in different ways.
-/

namespace Max.HarmonicLiftBacktrack

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftOneLie TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k t a h j d : ℕ} {p x : Word}
  {past : List Word} {w : Word → ℕ} {b : BacktrackBudget}

/-- Guess d digits below p, even if no candidate still extends p.
Every surviving word that started below p and disagrees with the new
prefix spent at least one unit during these guesses. -/
private theorem extend (sel : Selects ask n) (room : p.length+d ≤ n)
    (next : ∀ s : Word, p <+: s → s.length = p.length+d → ∀ v ≤ w,
      (∀ x : Word, x.length = n → p <+: x → 0 < v x → w x ≤ v x → s <+: x) →
      Wins ask k 0 v) : Wins ask (k+d) 0 w := by
  induction d generalizing p w with
  | zero => exact next p List.prefix_rfl rfl w le_rfl (fun _ _ px _ _ => px)
  | succ d ih =>
    obtain ⟨q, test⟩ := sel (p ++ [true]) (by simp; omega)
    apply step q
    intro ans
    let c := decide ans
    let r := p ++ [c]
    have pr : p <+: r := List.prefix_append ..
    have size : r.length = p.length+1 := by simp [r]
    have sub : update ask w q ans ≤ w := update_le _ _
    apply ih (p := r) (by omega)
    intro s rs len v le agree
    apply next s (pr.trans rs) (by omega) v (le.trans sub)
    intro x lx px live kept
    apply agree x lx _ live ((sub x).trans kept)
    have eq : ask q x = ans := by
      by_contra ne
      have : v x ≤ update ask w q ans x := le x
      rw [update, if_neg ne] at this
      omega
    obtain ⟨y, rfl⟩ := px
    cases y with
    | nil => simp at lx; omega
    | cons i y =>
      have ht := test _ lx
      rw [eq, show (p ++ [true]).length = (p ++ [i]).length by simp,
        show p ++ i :: y = p ++ [i] ++ y by simp, List.take_left] at ht
      have same : i = c := by cases i <;> simp at ht <;> simp [c, ht]
      exact ⟨y, by simp [r, same]⟩

private noncomputable def bad (x : Word) : List Word → ℕ
  | [] => 0
  | p :: past => bad x past + if p <+: x then 0 else 1

/-- The weight is one more than the remaining number of lies. No
condition is imposed on a word that is already impossible. -/
private def Safe (n a : ℕ) (stack : List Word) (w : Word → ℕ) : Prop :=
  ∀ x, 0 < w x → x.length = n ∧ w x + bad x stack ≤ a+1

/-- A positive check reserves credit for one copy of the prefix.
A negative check releases credit and removes the prefix. -/
private theorem replies {q : Q} (valid : Safe n a (p :: past) w)
    (test : ∀ x : Word, x.length = n → (ask q x ↔ p <+: x)) :
    Safe n a (p :: p :: past) (update ask w q True) ∧
    Safe n (a-1) past (update ask w q False) := by
  constructor
  · intro x hx
    obtain ⟨lx, bound⟩ := valid x (hx.trans_le (update_le q True x))
    refine ⟨lx, ?_⟩
    by_cases inside : p <+: x
    · simp [bad, inside, update, (test x lx).mpr inside] at bound ⊢
      omega
    simp [bad, inside, update, (test x lx).not.mpr inside] at bound hx ⊢
    omega
  intro x hx
  obtain ⟨lx, bound⟩ := valid x (hx.trans_le (update_le q False x))
  refine ⟨lx, ?_⟩
  by_cases inside : p <+: x
  · simp [bad, inside, update, (test x lx).mpr inside] at bound hx ⊢
    omega
  simp [bad, inside, update, (test x lx).not.mpr inside] at bound ⊢
  omega

/-- Replace the reserved copy by the actual guess. If the parent
was correct but the guess is wrong, the guesses themselves paid. -/
private theorem guessed {v : Word → ℕ} {s : Word} (valid : Safe n a (p :: p :: past) w)
    (sub : v ≤ w)
    (agree : ∀ x : Word, x.length = n → p <+: x → 0 < v x → w x ≤ v x → s <+: x) :
    Safe n a (s :: p :: past) v := by
  intro x hx
  have le : v x ≤ w x := sub x
  obtain ⟨lx, bound⟩ := valid x (hx.trans_le le)
  refine ⟨lx, ?_⟩
  by_cases old : p <+: x
  · have := agree x lx old hx
    by_cases new : s <+: x
    · simp [bad, old, new] at bound ⊢
      omega
    have paid : ¬ w x ≤ v x := fun h => new (this h)
    simp [bad, old, new] at bound ⊢
    omega
  simp [bad, old] at bound ⊢
  split <;> omega

/-- The last three indices count unguessed digits, extra leaf copies
and current credit. A push remembers the credit that chose its width.
An independently chosen first block carries a restart strategy for
every possible credit at which that block might be popped. -/
private inductive Path (b : BacktrackBudget) (n : ℕ) (ask : Q → Word → Prop) :
    Word → List Word → ℕ → ℕ → ℕ → Prop
  | root {a : ℕ} : Path b n ask [] [] n 0 a
  | enter {p : Word} {h a : ℕ} (size : p.length + h = n)
      (restart : ∀ i, 0 < i → i ≤ a →
        Sequential ask {x | x.length = n} (b.price h i - 1) 0 (i-1)) :
      Path b n ask p [[]] h 0 a
  | push {p s : Word} {past : List Word} {h a A : ℕ}
      (prev : Path b n ask p past h 0 A) (hp : 0 < h) (credit : 0 < A) (le : a ≤ A)
      (pre : p <+: s) (size : s.length = p.length + b.width h A) :
      Path b n ask s (p :: past) (h-b.width h A) 0 a
  | mark {p : Word} {past : List Word} {j a A : ℕ}
      (prev : Path b n ask p past 0 j A) (le : a ≤ A) :
      Path b n ask p (p :: past) 0 (j+1) a

private theorem Path.lower (path : Path b n ask p past h j a) {a' : ℕ} (le : a' ≤ a) :
    Path b n ask p past h j a' := by
  cases path with
  | root => exact .root
  | enter size restart => exact .enter size fun i ip ia => restart i ip (ia.trans le)
  | push prev hp credit old pre size => exact .push prev hp credit (le.trans old) pre size
  | mark prev old => exact .mark prev (le.trans old)

private theorem Path.data (path : Path b n ask p past h j a) :
    p.length + h = n ∧ (0 < h → j = 0) ∧
      ∀ x : Word, ¬p <+: x → j+1 ≤ bad x (p :: past) := by
  induction path with
  | root => exact ⟨by simp, fun _ => rfl, fun _ no => (no List.nil_prefix).elim⟩
  | enter size _ => exact ⟨size, fun _ => rfl, fun x no => by simp [bad, no]⟩
  | push prev hp credit le pre size ih =>
    have := (b.size _ _ hp credit).2
    exact ⟨by omega, fun _ => rfl, fun x no => by simp [bad, no]⟩
  | mark prev le ih =>
    refine ⟨ih.1, by omega, fun x no => ?_⟩
    have := ih.2.2 x no
    rw [bad, if_neg no]
    omega

private theorem exact_leaf (path : Path b n ask p past 0 j a) (enough : a ≤ j)
    (valid : Safe n a (p :: past) w) : Done w := by
  apply finished (p := p)
  intro x hx
  obtain ⟨lx, bound⟩ := valid x hx
  apply (prefix_iff (lx.trans path.data.1.symm)).mp
  apply Eq.symm
  apply List.prefix_iff_eq_take.mp
  by_contra miss
  have := path.data.2.2 x miss
  omega

private theorem truthful (sel : Selects ask n) (size : p.length+h = n)
    (valid : Safe n 0 (p :: past) w) : Wins ask h 0 w := by
  apply clean sel size
  · intro x
    by_cases live : 0 < w x
    · have := (valid x live).2
      omega
    omega
  intro x hx
  obtain ⟨lx, bound⟩ := valid x hx
  apply (prefix_iff (lx.trans size.symm)).mp
  apply Eq.symm
  apply List.prefix_iff_eq_take.mp
  by_contra miss
  rw [bad, if_neg miss] at bound
  omega

/-- Keep the potential inequality additive to avoid truncated subtraction.
Popping a duplicate loses its discount but releases two units of price. -/
private theorem play (sel : Selects ask n) (path : Path b n ask p past h j a)
    (valid : Safe n a (p :: past) w)
    (room : b.price h a ≤ k + j) : Wins ask k 0 w := by
  induction k using Nat.strong_induction_on generalizing p past h j a w with
  | h k ih =>
    by_cases last : h = 0 ∧ a ≤ j
    · obtain ⟨rfl, enough⟩ := last
      exact done (exact_leaf path enough valid)
    have copies := path.data.2.1
    by_cases free : a = 0
    · subst a
      exact (truthful sel path.data.1 valid).pad ((b.clean h).trans (by omega))
    have available : 0 < k := by
      have := b.floor h a
      omega
    have advance {v : Word → ℕ} (safe : Safe n a (p :: p :: past) v) :
        Wins ask (k-1) 0 v := by
      by_cases endword : h = 0
      · subst h
        exact ih (k-1) (by omega) (.mark path le_rfl) safe (by omega)
      have hp : 0 < h := by omega
      have enough := b.push h a hp (by omega)
      obtain rfl := copies hp
      have fits := (b.size h a hp (by omega)).2
      have len := path.data.1
      apply Wins.pad (k := (k-1-b.width h a) + b.width h a) _ (by omega)
      apply extend sel (by omega : p.length + b.width h a ≤ n)
      intro s ps size z sub agree
      exact ih _ (by omega) (.push path hp (by omega) le_rfl ps size)
        (guessed safe sub agree) (by omega)
    by_cases root : p = []
    · subst p
      apply (advance _).pad (Nat.sub_le _ _)
      simpa [Safe, bad] using valid
    obtain ⟨q, test⟩ := sel p (by have := path.data.1; omega)
    have cut (x : Word) (lx : x.length = n) : ask q x ↔ p <+: x := by
      rw [test x lx, List.prefix_iff_eq_take, eq_comm]
    obtain ⟨yes, no⟩ := replies valid cut
    apply Wins.pad (k := k-1+1) _ (by omega)
    apply step q
    intro ans
    by_cases hit : ans
    · rw [eq_true hit]
      exact advance yes
    rw [eq_false hit]
    cases path with
    | root => exact (root rfl).elim
    | enter _ restart =>
      apply ((restart a (by omega) le_rfl).pad (m := k-1) (by omega)).weaken
      intro x
      by_cases live : 0 < update ask w q False x
      · obtain ⟨lx, bound⟩ := no x live
        simpa [initial, lx, bad] using bound
      exact (Nat.eq_zero_of_not_pos live).le.trans (Nat.zero_le _)
    | push prev hp _ le _ _ =>
      have cost := b.pop _ _ _ hp (show 0 < a by omega) le
      exact ih _ (by omega) (prev.lower (by omega)) no (by omega)
    | mark prev le =>
      have cost := b.dummy _ (show 0 < a by omega)
      exact ih _ (by omega) (prev.lower (by omega)) no (by omega)

private theorem initial_safe (n t : ℕ) :
    Safe n t [[]] (initial {x : Word | x.length = n} t) := by
  intro x hx
  by_cases lx : x.length = n
  · simp [initial, lx, bad]
  simp [initial, lx] at hx

/-- A visible erasure retries the current probe. -/
theorem adaptive (sel : Selects ask n) (b : BacktrackBudget) (t u : ℕ) :
    Sequential ask {x | x.length = n} (b.price n t + u) u t :=
  (play sel (Path.root (b := b)) (initial_safe n t) le_rfl).retry u

/-- The root may choose a different width from the rest of the stack.
After popping that block, any strategy at the reduced credit suffices,
even if it uses a different budget or has no stack at all. -/
theorem root_block (sel : Selects ask n) (b : BacktrackBudget) (width : d ≤ n)
    (restart : ∀ i, 0 < i → i ≤ t →
      Sequential ask {x | x.length = n} (b.price (n-d) i - 1) 0 (i-1)) :
    Sequential ask {x | x.length = n} (b.price (n-d) t + d) 0 t := by
  apply extend (p := []) sel (by simpa)
  intro s _ size v sub agree
  have safe : Safe n t [[], []] (initial {x : Word | x.length = n} t) := by
    simpa [Safe, bad] using initial_safe n t
  simp only [List.length_nil, zero_add] at size
  exact play sel (.enter (by omega) restart) (guessed safe sub agree) le_rfl

/-- At positive height and credit the first push is available. Guess
its digits immediately, saving the question reserved for a root test. -/
theorem adaptive_pos (sel : Selects ask n) (b : BacktrackBudget) {t : ℕ}
    (np : 0 < n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (b.price n t - 1 + u) u t := by
  have price := b.push n t np tp
  apply Wins.retry
  apply Wins.pad (k := b.price (n-b.width n t) t + b.width n t) _ (by omega)
  apply root_block sel b (b.size n t np tp).2
  intro i ip le
  have := b.pop n i t np ip le
  exact (adaptive sel b (i-1) 0).pad (by omega)

/-- Before erasures, using maximum block width d. -/
def fixedCost (n t d : ℕ) : ℕ :=
  if n = 0 ∨ t = 0 then n else n + (n+d-1)/d + (d+2)*t - 2

theorem fixed (sel : Selects ask n) (dp : 0 < d) (t u : ℕ) :
    Sequential ask {x | x.length = n} (fixedCost n t d + u) u t := by
  by_cases np : n = 0
  · subst n
    apply done
    intro x hx y hy
    have hx := List.length_eq_zero_iff.mp ((initial_safe 0 t x hx).1)
    have hy := List.length_eq_zero_iff.mp ((initial_safe 0 t y hy).1)
    exact hx.trans hy.symm
  by_cases tp : t = 0
  · subst t
    simpa [fixedCost, discountedFixed] using adaptive sel (discountedFixed d dp) 0 u
  simpa [fixedCost, np, tp, discountedFixed, fixedBudget, Nat.sub_sub] using
    adaptive_pos sel (discountedFixed d dp) (Nat.pos_of_ne_zero np) (Nat.pos_of_ne_zero tp) u

theorem sufficient (sel : Selects ask n) (b : BacktrackBudget) (t u : ℕ) :
    Sequential ask {x | x.length = n} (b.price n t + t + u) u t :=
  ((adaptive sel b t 0).pad (Nat.le_add_right _ t)).retry u

theorem sufficient_pos (sel : Selects ask n) (b : BacktrackBudget) {t : ℕ}
    (np : 0 < n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (b.price n t + t - 1 + u) u t :=
  ((adaptive_pos sel b np tp 0).pad (m := b.price n t + t - 1) (by omega)).retry u

end Max.HarmonicLiftBacktrack
