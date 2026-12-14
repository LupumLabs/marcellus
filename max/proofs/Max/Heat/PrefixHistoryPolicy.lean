import Max.Heat.PrefixHistoryVolume
import Max.Heat.HarmonicLiftRolling

/-! # Replay of prefix policies on compressed histories

A certificate names physical probes. The checker derives the two resulting
states itself. Leaves can invoke a truthful or a mixed one-lie strategy. -/

namespace Max.PrefixHistory

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRolling

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k : ℕ} {s : Trie n}

namespace Trie

def peak : {n : ℕ} → Trie n → ℕ
  | _, .uniform v => v
  | _, .fork l r => max l.peak r.peak

theorem weight_le (s : Trie n) (x : Word) : s.weight x ≤ s.peak := by
  induction s generalizing x with
  | uniform => simp only [weight, peak]; split <;> omega
  | fork l r il ir =>
    cases x with
    | nil => exact Nat.zero_le _
    | cons b x =>
      cases b
      · exact (il x).trans (le_max_left ..)
      · exact (ir x).trans (le_max_right ..)

/-- Maximum weight outside the proposed region. -/
def outside : {n : ℕ} → Trie n → Word → ℕ
  | _, _, [] => 0
  | 0, s, _ :: _ => s.peak
  | _+1, s, b :: p => max (s.child (!b)).peak ((s.child b).outside p)

theorem confined {x p : Word} (h : s.outside p < s.weight x) : p <+: x := by
  induction p generalizing n x with
  | nil => exact List.nil_prefix
  | cons b p ih =>
    cases n with
    | zero => exact ((s.weight_le x).not_gt h).elim
    | succ n =>
      cases x with
      | nil => have := s.support [] (Nat.zero_lt_of_lt h); simp at this
      | cons c x =>
        rw [outside, max_lt_iff, ← weight_child] at h
        by_cases eq : c = b
        · subst c
          exact List.cons_prefix_cons.mpr ⟨rfl, ih h.2⟩
        have flip : c = !b := by cases c <;> cases b <;> simp_all
        rw [flip] at h
        exact ((weight_le _ _).not_gt h.1).elim

theorem inside {x p : Word} (h : s.outside p < s.weight x) :
    x ∈ extensions p (n-p.length) := by
  have size := s.support x (Nat.zero_lt_of_lt h)
  obtain ⟨y, rfl⟩ := confined h
  rw [List.length_append] at size
  exact ⟨y, by omega, rfl⟩

end Trie

inductive Policy where
  | stop
  | truthful (live : Word)
  | mixed (live heavy : Word)
  | query (probe : Word) (no yes : Policy)

namespace Policy

def accepts (s : Trie n) (k : ℕ) : Policy → Bool
  | .stop => decide (s.volume 0 ≤ 1)
  | .truthful p => decide (p.length ≤ n ∧ n-p.length ≤ k ∧ s.peak ≤ 1 ∧ s.outside p = 0)
  | .mixed p q =>
    let h := n-q.length
    let m := n-p.length
    decide (p.length ≤ q.length ∧ q.length ≤ n ∧ m+1 ≤ k ∧
      2*m ≤ (k-h)*(k-h-1) ∧ s.peak ≤ 2 ∧ s.outside p = 0 ∧ s.outside q ≤ 1)
  | .query p no yes =>
    decide (p.length ≤ n ∧ 0 < k) &&
      accepts (s.reply p false) (k-1) no && accepts (s.reply p true) (k-1) yes

/-- A designated physical query can represent many experimental probes. -/
theorem replies {q : Q} {p : Word} (test : ∀ x : Word, x.length = n → (ask q x ↔ p <+: x))
    (no : Wins ask k 0 (s.reply p false).weight) (yes : Wins ask k 0 (s.reply p true).weight) :
    ∀ b, Wins ask k 0 (update ask s.weight q b) := by
  intro b
  by_cases hit : b
  · rw [eq_true hit, show True = (true = true) by simp, s.physical test]
    exact yes
  rw [eq_false hit, show False = (false = true) by simp, s.physical test]
  exact no

theorem sound {plan : Policy} (sel : Selects ask n) (ok : accepts s k plan = true) :
    Wins ask k 0 s.weight := by
  induction plan generalizing s k with
  | stop => exact done (s.done_iff.mpr (of_decide_eq_true ok))
  | truthful p =>
    obtain ⟨len, room, cap, all⟩ := of_decide_eq_true ok
    exact (HarmonicLiftOneLie.clean (p := p) sel (by omega : p.length + (n-p.length) = n)
      (fun x => (s.weight_le x).trans cap) (fun _ hx => Trie.inside (all.symm ▸ hx))).pad room
  | mixed p q =>
    simp only [accepts, decide_eq_true_eq] at ok
    obtain ⟨le, len, room, tri, cap, all, heavy⟩ := ok
    apply Wins.pad (k := max (n-p.length+1) (n-q.length+(k-(n-q.length)))) _ (by omega)
    apply mixed_budget sel (by omega : p.length+(n-p.length) = n)
      (by omega : q.length+(n-q.length) = n) (by omega) tri
    exact ⟨fun x => (s.weight_le x).trans cap, fun _ hx => Trie.inside (all.symm ▸ hx),
      fun _ hx => Trie.inside (heavy.trans_lt hx)⟩
  | query p no yes left right =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨len, pos⟩, l⟩, r⟩ := ok
    obtain ⟨q, test⟩ := sel p len
    apply Wins.pad (k := k-1+1) _ (by omega)
    apply step q
    exact replies (p := p) (fun x hx => by rw [test x hx, List.prefix_iff_eq_take, eq_comm])
      (left l) (right r)

end Policy
end Max.PrefixHistory
