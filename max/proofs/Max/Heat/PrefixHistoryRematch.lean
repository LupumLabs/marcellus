import Max.Heat.PrefixHistoryReplay

/-! # Reply rematching at a finite horizon

The physical and reference words may have different lengths. A reply table
can send both physical answers to the harder reference child. At a stop,
decode the physical residual itself. -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRobust

set_option autoImplicit false

variable {n m l h k : ℕ} {a : Trie n} {b : Trie m} {c : Trie l}

namespace Trie

private theorem wins_sum (s : Trie n) (le : ∑ x ∈ words n, s.weight x ≤ k+1) :
    Wins cut k 0 s.weight := by
  refine sufficient (a := words n) ?_ (fun x hx => mem_words.mpr (s.support x hx)) le
  intro x hx y hy ne
  refine ⟨x, fun eq => ne ?_⟩
  have hit : x <+: y := eq.mp List.prefix_rfl
  exact hit.eq_of_length ((mem_words.mp hx).trans (mem_words.mp hy).symm)

private theorem finite (s : Trie n) : ∃ j, Wins cut j 0 s.weight :=
  ⟨_, s.wins_sum (Nat.le_succ _)⟩

/-- Least winning budget with no erasures. -/
noncomputable def price (s : Trie n) : ℕ := by
  classical
  exact Nat.find s.finite

theorem price_le_iff (s : Trie n) : s.price ≤ k ↔ Wins cut k 0 s.weight := by
  classical
  exact ⟨fun le => (Nat.find_spec s.finite).pad le, Nat.find_min' s.finite⟩

theorem price_zero_iff (s : Trie n) : s.price = 0 ↔ Done s.weight := by
  rw [← Nat.le_zero, price_le_iff]
  rfl

private theorem optimal (live : ¬ Done a.weight) :
    ∃ p : Word, p.length ≤ n ∧ ∀ r, (a.reply p r).price < a.price := by
  have win := a.price_le_iff.mp le_rfl
  cases eq : a.price with
  | zero => exact (live (a.price_zero_iff.mp eq)).elim
  | succ j =>
    rw [eq] at win
    obtain ⟨p, mem, both⟩ := winning_probe live win
    exact ⟨p, legal mem, fun r => Nat.lt_succ_of_le ((a.reply p r).price_le_iff.mpr (both r))⟩

private theorem hard_reply (s : Trie n) (p : Word) :
    ∃ r, s.price ≤ (s.reply p r).price + 1 := by
  have no := (s.reply p false).price_le_iff.mp
    (le_max_left _ (s.reply p true).price)
  have yes := (s.reply p true).price_le_iff.mp
    (le_max_right (s.reply p false).price _)
  have le := s.price_le_iff.mpr (step p (Policy.replies (p := p)
    (fun _ _ => Iff.rfl) no yes))
  rcases le_total (s.reply p false).price (s.reply p true).price with lt | ge
  · exact ⟨true, by rwa [max_eq_right lt] at le⟩
  exact ⟨false, by rwa [max_eq_left ge] at le⟩

private def witness : {n : ℕ} → Trie n → Word
  | n, .uniform _ => List.replicate n false
  | _, .fork l r =>
    if l.peak < r.peak then true :: r.witness else false :: l.witness

private theorem weight_witness (s : Trie n) : s.weight s.witness = s.peak := by
  induction s with
  | uniform => simp [witness, weight, peak]
  | fork l r il ir =>
    rw [witness, peak]
    split
    · next lt => rw [weight, ir, max_eq_right lt.le]
    next ge => rw [weight, il, max_eq_left (le_of_not_gt ge)]

/-- Decode on the physical trie at a stop. Zero peak marks an
impossible transcript. -/
def decode (s : Trie n) (_ : Done s.weight) : Option Word :=
  if s.peak = 0 then none else some s.witness

theorem decode_none (s : Trie n) (stop : Done s.weight) : s.decode stop = none ↔ ∀ x, s.weight x = 0 := by
  simp only [decode, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  exact ⟨fun eq x => Nat.eq_zero_of_le_zero ((s.weight_le x).trans_eq eq),
    fun zero => s.weight_witness.symm.trans (zero _)⟩

theorem decode_some (stop : Done a.weight) (x : Word) :
    a.decode stop = some x ↔ 0 < a.weight x := by
  unfold decode
  split
  · next eq => simp [Nat.eq_zero_of_le_zero ((a.weight_le x).trans_eq eq)]
  next ne =>
    have live : 0 < a.weight a.witness := a.weight_witness.symm ▸ Nat.pos_of_ne_zero ne
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ live, fun hx => stop live hx⟩

/-- Keep the lighter candidate unchanged and spend at most one
unit on the heavier one. This lower bound ignores all other words. -/
theorem pair_bound {w : Word → ℕ} {x y : Word} (ne : x ≠ y)
    (hx : 0 < w x) (hy : 0 < w y) (win : Wins cut k 0 w) : w x + w y ≤ k+1 := by
  induction k generalizing w with
  | zero => exact (ne (win hx hy)).elim
  | succ k ih =>
    obtain ⟨q, _, next⟩ := Or.resolve_left win (fun stop => ne (stop hx hy))
    by_cases big : 1 < w x
    · have same : update cut w q (cut q y) y = w y := by simp [update]
      have le : w x - 1 ≤ update cut w q (cut q y) x := by unfold update; split <;> omega
      have := ih (by omega) (by omega) (next (cut q y))
      omega
    by_cases large : 1 < w y
    · have same : update cut w q (cut q x) x = w x := by simp [update]
      have le : w y - 1 ≤ update cut w q (cut q x) y := by unfold update; split <;> omega
      have := ih (by omega) (by omega) (next (cut q x))
      omega
    omega

def two (u v : ℕ) : Trie 1 := .fork (.uniform u) (.uniform v)

theorem price_two {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (two u v).price = u+v-1 := by
  apply Nat.le_antisymm
  · apply ((two u v).price_le_iff).mpr
    apply wins_sum
    have eq : words 1 = {[false], [true]} := by decide +kernel
    simp [eq, two, weight]
    omega
  have win := (two u v).price_le_iff.mp le_rfl
  have le := pair_bound (x := [false]) (y := [true]) (by decide)
    (show 0 < (two u v).weight [false] from hu) hv win
  change u + v ≤ (two u v).price + 1 at le
  omega

end Trie

/-- Challenge every legal reference prefix, then commit to a legal physical
prefix and a table before seeing the physical reply. -/
def Rematch : ℕ → Trie n → Trie m → Prop
  | 0, a, b => Done b.weight → Done a.weight
  | h+1, a, b => Done a.weight ∨ ¬ Done b.weight ∧
      ∀ q : Word, q.length ≤ m → ∃ p : Word, p.length ≤ n ∧
        ∃ g : Bool → Bool, ∀ r, Rematch h (a.reply p r) (b.reply q (g r))

namespace Rematch

theorem terminal (rel : Rematch h a b) (stop : Done b.weight) : Done a.weight := by
  cases h with
  | zero => exact rel stop
  | succ => exact rel.resolve_right fun next => next.1 stop

theorem transport (rel : Rematch h a b) (le : k ≤ h) (win : Wins cut k 0 b.weight) :
    Wins cut k 0 a.weight := by
  induction h generalizing a b k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact rel win
  | succ h ih =>
    cases k with
    | zero => exact rel.terminal win
    | succ k =>
      rcases rel with stop | ⟨live, challenge⟩
      · exact done stop
      obtain ⟨q, mem, both⟩ := Trie.winning_probe live win
      obtain ⟨p, _, g, next⟩ := challenge q (Trie.legal mem)
      have child (r) := ih (next r) (Nat.le_of_succ_le_succ le) (both (g r))
      exact step p (Policy.replies (p := p) (fun _ _ => Iff.rfl) (child false) (child true))

/-- Visible erasures spend budget without advancing the pair game. -/
theorem transport_erasures {u : ℕ} (rel : Rematch h a b) (le : k-u ≤ h)
    (win : Wins cut k u b.weight) : Wins cut k u a.weight := by
  by_cases stop : Done b.weight
  · exact done (rel.terminal stop)
  obtain ⟨room, clean⟩ := win.strip stop
  simpa only [Nat.sub_add_cancel room] using (rel.transport le clean).retry u

/-- Beyond the horizon a hard reference reply suffices even if the
physical state is more expensive. -/
theorem of_price (le : min a.price (h+1) ≤ min b.price (h+1)) : Rematch h a b := by
  induction h generalizing a b with
  | zero =>
    intro stop
    have := b.price_zero_iff.mpr stop
    exact a.price_zero_iff.mp (by omega)
  | succ h ih =>
    by_cases stop : Done a.weight
    · exact .inl stop
    have live : ¬ Done b.weight := by
      rw [← b.price_zero_iff]
      have := mt a.price_zero_iff.mp stop
      omega
    obtain ⟨p, legal, both⟩ := Trie.optimal stop
    refine .inr ⟨live, fun q _ => ?_⟩
    obtain ⟨t, hard⟩ := b.hard_reply q
    exact ⟨p, legal, fun _ => t, fun r => ih (b := b.reply q t) (by have := both r; omega)⟩

private theorem compare_price (lift : ∀ j ≤ h, Wins cut j 0 b.weight → Wins cut j 0 a.weight) :
    min a.price (h+1) ≤ min b.price (h+1) := by
  by_cases le : b.price ≤ h
  · have := a.price_le_iff.mpr (lift _ le (b.price_le_iff.mp le_rfl))
    omega
  omega

theorem iff_price : Rematch h a b ↔ min a.price (h+1) ≤ min b.price (h+1) :=
  ⟨fun rel => compare_price fun _ => rel.transport, of_price⟩

theorem iff_wins :
    Rematch h a b ↔ ∀ j ≤ h, Wins cut j 0 b.weight → Wins cut j 0 a.weight :=
  ⟨fun rel _ => rel.transport, fun lift => of_price (compare_price lift)⟩

theorem refl (a : Trie n) : Rematch h a a := iff_price.mpr le_rfl

theorem trans (ab : Rematch h a b) (bc : Rematch h b c) : Rematch h a c :=
  iff_wins.mpr fun _ le win => ab.transport le (bc.transport le win)

theorem mono (rel : Rematch h a b) (le : k ≤ h) : Rematch k a b :=
  iff_wins.mpr fun _ hj => rel.transport (hj.trans le)

theorem decode (rel : Rematch h a b) (stop : Done b.weight) (x : Word) :
    a.decode (rel.terminal stop) = some x ↔ 0 < a.weight x :=
  Trie.decode_some (rel.terminal stop) x

/-- A reference impossibility flag can coincide with a unique
physical answer, even with an arbitrarily long horizon. -/
theorem impossible_reference (h : ℕ) :
    let a : Trie 1 := .fork (.uniform 1) (.uniform 0)
    let b : Trie 1 := .uniform 0
    Rematch h a b ∧ ∃ (ha : Done a.weight) (hb : Done b.weight),
      a.decode ha = some [false] ∧ b.decode hb = none := by
  intro a b
  have stop : Done a.weight := a.done_iff.mpr (by decide +kernel)
  exact ⟨iff_wins.mpr (fun _ _ _ => done stop), stop, b.done_iff.mpr (by decide +kernel), rfl, rfl⟩

/-- A complete recognizer also decides the original budget problem.
Only two live reference words are needed. -/
theorem iff_two (pos : 0 < h) : Rematch h a (Trie.two h 1) ↔ Wins cut h 0 a.weight := by
  rw [iff_price, Trie.price_two pos (by decide), ← Trie.price_le_iff]
  omega

/-- Both prices are three. For the indicated legal challenge, no
surjective first table works, even with unrestricted rematching later. -/
theorem constant_required (h : ℕ) :
    let a := Trie.two 2 2
    let b := Trie.two 3 1
    Rematch (h+1) a b ∧ ∀ (p : Word) (g : Bool → Bool),
      (∀ r, Rematch h (a.reply p r) (b.reply [false] (g r))) → ¬ Function.Surjective g := by
  intro a b
  constructor
  · rw [iff_price]
    unfold a b
    rw [Trie.price_two (by decide) (by decide), Trie.price_two (by decide) (by decide)]
  intro p g next onto
  obtain ⟨r, eq⟩ := onto true
  have stop : Done (b.reply [false] (g r)).weight := by
    rw [eq, Trie.done_iff]
    decide +kernel
  have live (x : Word) (hx : a.weight x = 2) : 0 < (a.reply p r).weight x := by
    rw [Trie.weight_reply, hx]
    split <;> decide
  exact (show [false] ≠ [true] by decide)
    ((next r).terminal stop (live _ rfl) (live _ rfl))

end Rematch
end Max.PrefixHistory
