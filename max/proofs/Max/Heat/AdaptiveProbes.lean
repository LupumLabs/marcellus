import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Subsingleton

/-!
# Sequential identification with hidden errors and visible erasures

A positive weight is one plus the number of additional lies the candidate
could explain. A zero weight excludes the candidate permanently. After each
probe, the adversary can return either bit or spend one erasure. The strategy
may stop as soon as at most one candidate remains.
-/

namespace Max.AdaptiveProbes

open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} (ask : Q → A → Prop)

def Done (w : A → ℕ) : Prop := {x | 0 < w x}.Subsingleton

/-- A disagreement spends one unit of the candidate's allowance. -/
noncomputable def update (w : A → ℕ) (q : Q) (b : Prop) (x : A) : ℕ :=
  if ask q x = b then w x else w x - 1

/-- Worst-case guarantee with k remaining experiments and u remaining erasures. -/
def Wins : ℕ → ℕ → (A → ℕ) → Prop
  | 0, _, w => Done w
  | k + 1, u, w => Done w ∨ ∃ q,
      (0 < u → Wins k (u-1) w) ∧ ∀ b, Wins k u (update ask w q b)

noncomputable def initial (s : Set A) (t : ℕ) (x : A) := if x ∈ s then t+1 else 0

def Sequential (s : Set A) (k u t : ℕ) : Prop := Wins ask k u (initial s t)

variable {ask} {w : A → ℕ} {k u t : ℕ} {a : Finset A}

theorem update_le (q : Q) (b : Prop) (x : A) : update ask w q b x ≤ w x := by
  unfold update
  split <;> omega

theorem done (h : Done w) : Wins ask k u w := by
  cases k with
  | zero => exact h
  | succ => exact .inl h

theorem step (q : Q) (h : ∀ b, Wins ask k 0 (update ask w q b)) : Wins ask (k+1) 0 w :=
  .inr ⟨q, fun h => (Nat.lt_irrefl _ h).elim, h⟩

/-- Removing candidates or reducing their allowances preserves a strategy,
including the continuations after erasures. -/
theorem Wins.weaken {v : A → ℕ} (win : Wins ask k u w) (le : v ≤ w) : Wins ask k u v := by
  have finish {w v : A → ℕ} (h : Done w) (sub : v ≤ w) : Done v :=
    fun _ hx _ hy => h (lt_of_lt_of_le hx (sub _)) (lt_of_lt_of_le hy (sub _))
  induction k generalizing w v u with
  | zero => exact finish win le
  | succ k ih =>
    rcases win with h | ⟨q, erase, next⟩
    · exact done (finish h le)
    refine .inr ⟨q, fun hu => ih (erase hu) le, fun b => ih (next b) ?_⟩
    intro x
    unfold update
    split
    · exact le x
    exact Nat.sub_le_sub_right (le x) _

theorem Wins.pad {m : ℕ} (win : Wins ask k 0 w) (le : k ≤ m) : Wins ask m 0 w := by
  induction k generalizing m w with
  | zero => exact done win
  | succ k ih =>
    obtain _ | m := m
    · omega
    rcases win with h | ⟨q, _, more⟩
    · exact done h
    exact step q fun b => ih (more b) (Nat.le_of_succ_le_succ le)

/-- All candidates outside a proposed set have weight at most m, so m
affirmative answers certify membership. One negative answer puts every
candidate below the old maximum weight t+1, allowing a restart. -/
theorem confirm {m : ℕ} (q : Q) (cap : ∀ x, w x ≤ t+1)
    (outside : ∀ x, ¬ask q x → w x ≤ m) (le : m ≤ t)
    (accept : ∀ v ≤ w, (∀ x, 0 < v x → ask q x) → Wins ask k 0 v)
    (restart : ∀ v ≤ w, (∀ x, v x ≤ t) → Wins ask k 0 v) :
    Wins ask (k+m) 0 w := by
  induction m generalizing w with
  | zero =>
    apply accept w le_rfl
    intro x hx
    by_contra no
    exact (outside x no).not_gt hx
  | succ m ih =>
    apply step q
    intro b
    have sub : update ask w q b ≤ w := update_le _ _
    by_cases yes : b
    · apply ih (fun x => (sub x).trans (cap x)) _ (by omega)
        (fun v hv => accept v (hv.trans sub)) (fun v hv => restart v (hv.trans sub))
      intro x no
      have size := outside x no
      rw [update, if_neg (show ask q x ≠ b from fun eq => no (eq.mpr yes))]
      omega
    refine (restart _ sub ?_).pad (Nat.le_add_right _ _)
    intro x
    by_cases hit : ask q x
    · have size := cap x
      rw [update, if_neg (show ask q x ≠ b from fun eq => yes (eq.mp hit))]
      omega
    exact (sub x).trans ((outside x hit).trans le)

/-- Retry the current probe after every erasure. -/
theorem Wins.retry (win : Wins ask k 0 w) (u : ℕ) : Wins ask (k+u) u w := by
  induction k generalizing w u with
  | zero => exact done win
  | succ k ih =>
    induction u with
    | zero => exact win
    | succ u more =>
      rcases win with finished | ⟨q, _, next⟩
      · exact done finished
      rw [Nat.add_succ]
      refine .inr ⟨q, fun _ => more, fun b => ?_⟩
      rw [Nat.succ_add, ← Nat.add_succ]
      exact ih (next b) _

/-- An adversary can spend every erasure before revealing a single bit. -/
theorem Wins.strip (win : Wins ask k u w) (h : ¬ Done w) :
    u ≤ k ∧ Wins ask (k-u) 0 w := by
  induction k generalizing u with
  | zero => exact (h win).elim
  | succ k ih =>
    cases u with
    | zero => exact ⟨Nat.zero_le _, win⟩
    | succ u =>
      obtain ⟨_, erase, _⟩ := Or.resolve_left win h
      have prev := ih (erase (Nat.succ_pos _))
      exact ⟨Nat.succ_le_succ prev.1, by rw [Nat.succ_sub_succ_eq_sub]; exact prev.2⟩

/-- Tightness at a nonterminal residual prices erasures exactly. -/
theorem Wins.price (win : Wins ask (k+1) 0 w) (lose : ¬ Wins ask k 0 w)
    (m u : ℕ) : Wins ask m u w ↔ k+1+u ≤ m := by
  constructor
  · intro play
    obtain ⟨_, clean⟩ := play.strip (fun h => lose (done h))
    by_contra! short
    exact lose (clean.pad (by omega))
  intro room
  have enough := (win.pad (m := m-u) (by omega)).retry u
  rwa [Nat.sub_add_cancel (by omega : u ≤ m)] at enough

private theorem two (sub : ∀ x, 0 < w x → x ∈ a) (h : ¬ Done w) :
    ∃ x ∈ a, ∃ y ∈ a, x ≠ y ∧ 0 < w x ∧ 0 < w y := by
  by_contra none
  exact h fun x hx y hy => by
    by_contra ne
    exact none ⟨x, sub x hx, y, sub y hy, ne, hx, hy⟩

/-- Whenever two live candidates remain, separate them. Either reply
strictly decreases the total weight. -/
theorem sufficient (sep : ∀ x ∈ a, ∀ y ∈ a, x ≠ y → ∃ q, ask q x ≠ ask q y)
    (sub : ∀ x, 0 < w x → x ∈ a) (bound : ∑ x ∈ a, w x ≤ k + 1) :
    Wins ask k 0 w := by
  induction k generalizing w with
  | zero =>
    by_cases h : Done w
    · exact h
    obtain ⟨x, hx, y, hy, ne, px, py⟩ := two sub h
    have le : w y ≤ ∑ i ∈ a.erase x, w i :=
      Finset.single_le_sum (f := w) (fun i _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne.symm, hy⟩)
    rw [← a.sum_erase_add w hx] at bound
    omega
  | succ k ih =>
    by_cases h : Done w
    · exact done h
    obtain ⟨x, hx, y, hy, ne, px, py⟩ := two sub h
    obtain ⟨q, diff⟩ := sep x hx y hy ne
    apply step q
    intro b
    apply ih (fun i hi => sub i (hi.trans_le (update_le q b i)))
    refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.sum_lt_sum (fun i _ => update_le q b i) ?_) bound)
    by_cases eq : ask q x = b
    · have no : ask q y ≠ b := fun e => diff (eq.trans e.symm)
      exact ⟨y, hy, by rw [update, if_neg no]; omega⟩
    exact ⟨x, hx, by rw [update, if_neg eq]; omega⟩

/-- For singleton probes, answer no unless this would eliminate the
penultimate candidate. In the two-candidate endgame spend a unit from
the candidate with at least two left. -/
theorem singleton_necessary
    (unique : ∀ q, {x ∈ (a : Set A) | ask q x}.Subsingleton)
    (many : 1 < a.card) (pos : ∀ x ∈ a, 0 < w x) (win : Wins ask k 0 w) :
    ∑ x ∈ a, w x ≤ k+1 := by
  induction k generalizing w a with
  | zero =>
    obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp many
    exact (ne (win (pos x hx) (pos y hy))).elim
  | succ k ih =>
    rcases win with finished | ⟨q, _, next⟩
    · obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp many
      exact (ne (finished (pos x hx) (pos y hy))).elim
    by_cases hit : ∃ x ∈ a, ask q x
    · obtain ⟨x, hx, yes⟩ := hit
      let r := a.erase x
      have other (y : A) (hy : y ∈ r) : ¬ask q y := fun h =>
        (Finset.mem_erase.mp hy).1 (unique q ⟨(Finset.mem_erase.mp hy).2, h⟩ ⟨hx, yes⟩)
      have same (y : A) (hy : y ∈ r) : update ask w q False y = w y := by
        simp [update, other y hy]
      have eq : ∑ y ∈ r, update ask w q False y = ∑ y ∈ r, w y := Finset.sum_congr rfl same
      rw [← a.sum_erase_add w hx]
      change ∑ z ∈ r, w z + w x ≤ _
      by_cases large : 1 < w x
      · have px (z : A) (hz : z ∈ a) : 0 < update ask w q False z := by
          by_cases sameX : z = x
          · subst z
            simp [update, yes]; omega
          rw [same z (Finset.mem_erase.mpr ⟨sameX, hz⟩)]
          exact pos z hz
        have prev := ih unique many px (next False)
        rw [← a.sum_erase_add _ hx, eq, update, if_neg (show ask q x ≠ False by simp [yes])] at prev
        omega
      by_cases enough : 1 < r.card
      · have prev := ih (a := r) (fun q => (unique q).anti fun _ h =>
          ⟨Finset.mem_of_mem_erase h.1, h.2⟩) enough
          (fun z hz => (same z hz).symm ▸ pos z (Finset.mem_of_mem_erase hz)) (next False)
        rw [eq] at prev
        omega
      have one : r.card = 1 := by
        unfold r at *
        rw [Finset.card_erase_of_mem hx] at enough ⊢
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp one
      have yr : y ∈ r := by simp [hy]
      rw [hy, Finset.sum_singleton]
      by_cases high : 1 < w y
      · have px (z : A) (hz : z ∈ a) : 0 < update ask w q True z := by
          by_cases sameX : z = x
          · subst z
            simpa [update, yes] using pos x hx
          have zr : z ∈ r := Finset.mem_erase.mpr ⟨sameX, hz⟩
          rw [hy, Finset.mem_singleton] at zr
          subst z
          simp [update, other y yr]; omega
        have prev := ih unique many px (next True)
        rw [← a.sum_erase_add _ hx, show a.erase x = {y} from hy, Finset.sum_singleton] at prev
        simp [update, other y yr, yes] at prev
        omega
      omega
    push Not at hit
    have eq (x : A) (hx : x ∈ a) : update ask w q False x = w x := by
      simp [update, hit x hx]
    have prev := ih unique many (fun z hz => (eq z hz).symm ▸ pos z hz) (next False)
    rw [Finset.sum_congr rfl eq] at prev
    exact prev.trans (Nat.le_succ _)

/-- Hidden errors cost one extra test per candidate. Known erasures cost
one extra test each, independent of the number of candidates. -/
theorem singleton_budget (unique : ∀ q, {x ∈ (a : Set A) | ask q x}.Subsingleton)
    (cover : ∀ x ∈ a, ∃ q, ask q x) :
    Sequential ask ↑a k u t ↔ a.card ≤ 1 ∨ a.card * (t+1) + u ≤ k+1 := by
  have pos (x : A) (hx : x ∈ a) : 0 < initial (a : Set A) t x := by simp [initial, hx]
  have sub (x : A) (hx : 0 < initial (a : Set A) t x) : x ∈ a := by
    by_contra h
    simp [initial, h] at hx
  have total : ∑ x ∈ a, initial (a : Set A) t x = a.card * (t+1) :=
    Finset.sum_const_nat fun x hx => by simp [initial, hx]
  by_cases small : a.card ≤ 1
  · exact iff_of_true (done fun x hx y hy =>
      Finset.card_le_one_iff.mp small (sub _ hx) (sub _ hy)) (.inl small)
  rw [or_iff_right small]
  constructor
  · intro win
    have many := Nat.lt_of_not_ge small
    obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp many
    obtain ⟨le, clean⟩ := Wins.strip win fun h => ne (h (pos x hx) (pos y hy))
    have bound := singleton_necessary unique many pos clean
    rw [total] at bound
    omega
  intro bound
  have enough : u ≤ k := by
    have pos : 0 < a.card * (t+1) := Nat.mul_pos (by omega) (by omega)
    omega
  have sep (x : A) (hx : x ∈ a) (y : A) (hy : y ∈ a) (ne : x ≠ y) :
      ∃ q, ask q x ≠ ask q y := by
    obtain ⟨q, hit⟩ := cover x hx
    exact ⟨q, fun eq => ne (unique q ⟨hx, hit⟩ ⟨hy, eq.mp hit⟩)⟩
  have clean := sufficient (k := k-u) sep sub (by rw [total]; omega)
  simpa only [Sequential, Nat.sub_add_cancel enough] using clean.retry u

end Max.AdaptiveProbes
