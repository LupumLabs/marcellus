import Max.Heat.PrefixHistoryReplay

/-! # Proposing refutations by transcript demand

Prefer the heavier child of each probe. Keep only the widest rejections
and the narrowest acceptances. Replay checks the result independently.
The heuristic may fail even when the budget is impossible. -/

namespace Max.PrefixHistory.Refutation

open AdaptiveProbes HarmonicLiftBatches

set_option autoImplicit false

variable {n : ℕ}

/-- Compare demand after spending one probe. Break ties in favor of yes. -/
def frontier (s : Trie n) (k : ℕ) : List (Word × Bool) :=
  let replies := s.probes.map fun p =>
    (p, decide ((s.reply p false).volume k ≤ (s.reply p true).volume k))
  replies.filter fun (p,b) =>
    !replies.any fun (q,c) => b == c && p != q && decide (Covers p b q)

/-- Stop at the first solved child. Failure of this heuristic says
nothing about other choices of replies. -/
def greedy? (bound : Trie n → ℕ) : ℕ → Trie n → Option Refutation
  | 0, s => if s.volume 0 ≤ 1 then none else some .over
  | k+1, s => do
    guard (1 < s.volume 0)
    if 2^(k+1) < s.volume (k+1) ∨ k+1 < bound s then return .over
    let moves ← (frontier s k).mapM fun (p,b) => do
      return (p,b,← greedy? bound k (s.reply p b))
    return .split moves

-- Both consistent replies can preserve the same singleton indefinitely.
example : greedy? (fun _ => 0) 30 ((Trie.uniform (n := 1) 1).reply [false] true) = none := by
  rfl

end Max.PrefixHistory.Refutation

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches

set_option autoImplicit false

/-- Accept 01 twice and reject 00. In lexical order the weights are 1,4,2,2. -/
def uneven : Trie 2 :=
  (((Trie.uniform 4).reply [false,true] true).reply [false,true] true).reply [false,false] false

private def distinguish : ℕ → Policy
  | 0 => .stop
  | k+1 => .query [false,false] .stop (distinguish k)

private def heavy : Policy :=
  .query [false]
    (.query [false] (.query [false] (.truthful []) .stop) .stop)
    (distinguish 4)

/-- The heavier reply can be the only affordable one. The two volumes
are both below capacity, yet the smaller branch needs a sixth question. -/
theorem heavier_wins {Q : Type*} {ask : Q → Word → Prop}
    (model : Represented ask 2) (sel : Selects ask 2) :
    let s := uneven
    (s.reply [false] true).volume 5 = 29 ∧
      (s.reply [false] false).volume 5 = 28 ∧
      Wins ask 5 0 (s.reply [false] true).weight ∧
      ¬ Wins ask 5 0 (s.reply [false] false).weight := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact Policy.sound (plan := heavy) sel (by decide +kernel)
  exact Refutation.sound model (t := (Refutation.greedy? (fun _ => 0) 5
    (uneven.reply [false] false)).getD .over)
    (by decide +kernel)

end Max.PrefixHistory
