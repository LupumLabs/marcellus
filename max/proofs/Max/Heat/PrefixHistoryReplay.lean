import Max.Heat.PrefixHistoryOrbits
import Max.Heat.PrefixHistoryPolicy

/-! # Positive and negative certificates for arbitrary prefix histories

One winning move must handle both replies. A refutation covers each
representative with a losing reply, possibly using a smaller residual
state. No leaf permutation or search cutoff is trusted. -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k u : ℕ} {s : Trie n}

/-- A successful strategy can use only the representative probes. -/
theorem Policy.complete (win : Wins cut k 0 s.weight) : ∃ plan, Policy.accepts s k plan = true := by
  induction k generalizing s with
  | zero => exact ⟨.stop, decide_eq_true (s.done_iff.mp win)⟩
  | succ k ih =>
    by_cases stop : Done s.weight
    · exact ⟨.stop, decide_eq_true (s.done_iff.mp stop)⟩
    obtain ⟨p, mem, both⟩ := Trie.winning_probe stop win
    obtain ⟨no, left⟩ := ih (both false)
    obtain ⟨yes, right⟩ := ih (both true)
    exact ⟨.query p no yes, by simp [accepts, Trie.legal mem, left, right]⟩

theorem Policy.iff_win (model : Represented ask n) (sel : Selects ask n) :
    (∃ plan, accepts s k plan = true) ↔ Wins ask k 0 s.weight :=
  ⟨fun ⟨_, ok⟩ => sound sel ok, fun win => complete (to_cut model s.support win)⟩

/-- Accepting a narrower cut or rejecting a wider one only lowers weights. -/
def Covers (p : Word) (b : Bool) (q : Word) : Prop :=
  if b then p <+: q else q <+: p

instance (p q : Word) (b : Bool) : Decidable (Covers p b q) := by
  unfold Covers
  split <;> infer_instance

theorem weaken {p q : Word} {b : Bool} (covers : Covers p b q) :
    (s.reply q b).weight ≤ (s.reply p b).weight := by
  intro x
  rw [Trie.weight_reply, Trie.weight_reply]
  cases b
  · by_cases hit : p <+: x
    · simp [hit, (show q <+: p from covers).trans hit]
    simp [hit]
    split <;> omega
  by_cases hit : q <+: x
  · simp [hit, (show p <+: q from covers).trans hit]
  simp [hit]
  split <;> omega

inductive Refutation where
  | over
  | split (moves : List (Word × Bool × Refutation))

namespace Refutation

/-- A move may cover several cuts. Every listed child is checked. -/
def check (bound : Trie n → ℕ) : ℕ → Trie n → Refutation → Bool
  | k, s, .over => decide (2^k < s.volume k ∨ k < bound s)
  | 0, _, .split _ => false
  | k+1, s, .split moves =>
    decide (1 < s.volume 0) &&
    decide (∀ p ∈ s.probes, ∃ t ∈ moves, Covers p t.2.1 t.1) &&
    moves.all fun t => decide (t.1.length ≤ n) && check bound k (s.reply t.1 t.2.1) t.2.2

/-- By default leaves close solely by the transcript count. -/
abbrev accepts : ℕ → Trie n → Refutation → Bool := check (fun _ => 0)

theorem excludes {bound : Trie n → ℕ}
    (le : ∀ {s : Trie n} {k}, Wins cut k 0 s.weight → bound s ≤ k)
    {t : Refutation} (ok : check bound k s t = true) :
    ¬ Wins cut k 0 s.weight := by
  intro win
  induction k generalizing s t with
  | zero =>
    cases t with
    | over =>
      exact (of_decide_eq_true ok).elim
        (fun h => h.not_ge (Trie.volume_le win)) (fun h => h.not_ge (le win))
    | split => contradiction
  | succ k ih =>
    cases t with
    | over =>
      exact (of_decide_eq_true ok).elim
        (fun h => h.not_ge (Trie.volume_le win)) (fun h => h.not_ge (le win))
    | split moves =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      have live : ¬Done s.weight := fun h => ok.1.1.not_ge (s.done_iff.mp h)
      obtain ⟨p, mem, both⟩ := Trie.winning_probe live win
      obtain ⟨⟨q,b,next⟩, h, covers⟩ := ok.1.2 p mem
      exact ih (ok.2 _ h).2 ((both b).weaken (weaken covers))

theorem sound (model : Represented ask n) {t : Refutation} (ok : accepts k s t = true) :
    ¬ Wins ask k 0 s.weight :=
  fun win => excludes (fun _ => Nat.zero_le _) ok (to_cut model s.support win)

/-- Listing one reply per representative always suffices. -/
theorem complete (lose : ¬ Wins cut k 0 s.weight) : ∃ t, accepts k s t = true := by
  classical
  have live : 1 < s.volume 0 := lt_of_not_ge fun h => lose (done (s.done_iff.mpr h))
  induction k generalizing s with
  | zero => exact ⟨.over, decide_eq_true (.inl live)⟩
  | succ k ih =>
    have bad (p : Word) : ∃ b : Bool, ¬ Wins cut k 0 (s.reply p b).weight := by
      by_contra! both
      exact lose (step p (Policy.replies (p := p) (fun _ _ => Iff.rfl) (both false) (both true)))
    choose b loses using bad
    have next (p : Word) : ∃ t, accepts k (s.reply p (b p)) t = true :=
      ih (loses p) (lt_of_not_ge fun h => loses p (done ((Trie.done_iff _).mpr h)))
    choose t valid using next
    let move (p : Word) := (p, b p, t p)
    refine ⟨.split (s.probes.map move), ?_⟩
    simp only [accepts, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨live, fun p mem => ⟨move p, List.mem_map_of_mem mem, ?_⟩⟩, ?_⟩
    · simp [Covers, move]
    intro a mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ⟨Trie.legal hp, valid p⟩

theorem iff_lose (model : Represented ask n) (sel : Selects ask n) :
    (∃ t, accepts k s t = true) ↔ ¬ Wins ask k 0 s.weight :=
  ⟨fun ⟨_, ok⟩ => sound model ok, fun lose => complete (fun win => lose (of_cut sel s.support win))⟩

end Refutation

/-- One missing cover invalidates a split even when every listed
child overflows. An overlong test cannot repair it. -/
example : let s : Trie 1 := .uniform 2
    Refutation.accepts 1 s (.split [([],true,.over)]) = false ∧
    Refutation.accepts 1 s (.split [([],true,.over),([false],false,.over)]) = true ∧
    Refutation.accepts 1 s (.split [([],true,.over),([false],false,.over),
      ([false,false],false,.over)]) = false := by decide +kernel

/-- A win and a refutation at the preceding budget give the exact price
of this residual, including any visible erasures. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    {plan : Policy} {t : Refutation} (upper : plan.accepts s (k+1) = true)
    (lower : t.accepts k s = true) (m u : ℕ) :
    Wins ask m u s.weight ↔ k+1+u ≤ m :=
  Wins.price (Policy.sound sel upper) (Refutation.sound model lower) m u

end Max.PrefixHistory
