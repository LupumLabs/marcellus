import Max.Heat.HarmonicLiftResetExamples
import Max.Heat.HarmonicLiftResetWidth
import Max.Heat.PrefixHistorySplit

/-! # Replay obligations for accepted blocks

Two positive readings encode the extremal weights. This is a way to
construct the residual, with no additional charge to the opening. -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftReset HarmonicLiftDensity

set_option autoImplicit false

variable {n r t k m : ℕ} {s : Trie m} {f : Word → Word}

def checkpoint (n r t : ℕ) : Trie n :=
  let p := List.replicate r false
  ((Trie.uniform (t+1)).reply p true).reply p true

theorem checkpoint_weight (n r t : ℕ) :
    (checkpoint n r t).weight = accepted n (List.replicate r false) t := by
  funext x
  simp only [checkpoint, Trie.weight_reply, Trie.weight, accepted, decide_eq_true_eq]
  split_ifs <;> omega

theorem checkpoint_iff :
    Accepted n r t k ↔ ∃ plan, Policy.accepts (checkpoint n r t) k plan = true := by
  rw [Policy.iff_win (prefix_represented _) (prefix_selects _), checkpoint_weight]
  rfl

/-- Use a harder reference policy, possibly at a different height. -/
theorem checkpoint_win (map : Embeds (checkpoint n r t) s f)
    {plan : Policy} (ok : plan.accepts s k = true) : Accepted n r t k := by
  rw [Accepted, ← checkpoint_weight]
  exact map.transport (Policy.sound (prefix_selects _) ok)

/-- A refutation transfers in the opposite direction. -/
theorem checkpoint_loss (map : Embeds s (checkpoint n r t) f)
    {cert : Refutation} (ok : cert.accepts k s = true) : ¬Accepted n r t k := by
  rw [Accepted, ← checkpoint_weight]
  exact fun win => Refutation.sound (prefix_represented _) ok (map.transport win)

theorem prices_of_policy {plan : Policy} (ok : plan.accepts (checkpoint 10 4 3) 18 = true) :
    (cost 9 3 = 22 ∧ cost 9 4 = 26) ∧ (cost 10 3 = 24 ∧ cost 10 4 = 28) :=
  prices (checkpoint_iff.mpr ⟨plan, ok⟩)

theorem fourteen_iff :
    Saving 14 8 ↔ cost 14 7 = 45 ∧ ∃ plan, Policy.accepts (checkpoint 14 2 8) 45 plan = true := by
  rw [fourteen, checkpoint_iff]

end Max.PrefixHistory
