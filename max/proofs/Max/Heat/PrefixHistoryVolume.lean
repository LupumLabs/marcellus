import Max.Heat.PrefixHistory
import Max.Heat.PrefixBall
import Max.Heat.HarmonicLiftRobust

/-! # Counting compatible answer strings without expanding uniform blocks -/

namespace Max.PrefixHistory.Trie

open HarmonicLiftBatches HarmonicLiftRobust AdaptiveProbes
open PrefixExchange (ball ball_zero fastBall fastBall_eq)

set_option autoImplicit false

variable {n k : ℕ}

/-- Multiplicity counts physical words, even when all share one weight. -/
def volume (k : ℕ) : {n : ℕ} → Trie n → ℕ
  | n, .uniform v => 2^n * fastBall k v
  | _, .fork l r => l.volume k + r.volume k

private theorem children (n : ℕ) (f : Word → ℕ) :
    ∑ x ∈ words (n+1), f x =
      (∑ x ∈ words n, f (false :: x)) + ∑ x ∈ words n, f (true :: x) := by
  have eq : words (n+1) = (words n).image (false :: ·) ∪ (words n).image (true :: ·) := by
    ext x
    cases x with
    | nil => simp [mem_words]
    | cons b x => cases b <;> simp [mem_words]
  have disj : Disjoint ((words n).image (false :: ·)) ((words n).image (true :: ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    simp at hy
  rw [eq, Finset.sum_union disj, Finset.sum_image List.cons_injective.injOn,
    Finset.sum_image List.cons_injective.injOn]

theorem volume_eq (s : Trie n) (k : ℕ) :
    s.volume k = ∑ x ∈ words n, ball k (s.weight x) := by
  induction s with
  | @uniform n v =>
    rw [volume, fastBall_eq, ← words_card]
    exact (Finset.sum_const_nat fun x hx => by simp [weight, mem_words.mp hx]).symm
  | fork l r il ir =>
    rw [children, volume, il, ir]
    simp only [weight]

/-- At horizon zero this counts live words. Zero and one both permit stopping. -/
theorem done_iff (s : Trie n) : Done s.weight ↔ s.volume 0 ≤ 1 := by
  rw [volume_eq]
  constructor
  · intro h
    by_cases live : ∃ x, 0 < s.weight x
    · obtain ⟨x, hx⟩ := live
      rw [Finset.sum_eq_single_of_mem x (mem_words.mpr (s.support x hx)), ball, if_pos hx]
      intro y _ ne
      simp [ball, show ¬0 < s.weight y from fun hy => ne (h hy hx)]
    push Not at live
    simp [fun x => Nat.eq_zero_of_le_zero (live x), ball_zero]
  intro bound x hx y hy
  change 0 < s.weight x at hx
  change 0 < s.weight y at hy
  by_contra ne
  have le := Finset.single_le_sum (f := fun z => ball 0 (s.weight z)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne, mem_words.mpr (s.support x hx)⟩)
  rw [← Finset.sum_erase_add _ _ (mem_words.mpr (s.support y hy))] at bound
  rw [ball, if_pos hx] at le
  rw [ball, if_pos hy] at bound
  omega

/-- The sphere bound applies to any binary question family. -/
theorem volume_le {Q : Type*} {ask : Q → Word → Prop} {s : Trie n}
    (win : Wins ask k 0 s.weight) : s.volume k ≤ 2^k := by
  let probe (q : Q) (x : ↥(words n)) := ask q x.val
  have restrict {v : Word → ℕ} (h : Wins ask k 0 v) :
      Wins probe k 0 (fun x => v x.val) := by
    have finish {w : Word → ℕ} (d : Done w) : Done (fun x : ↥(words n) => w x.val) :=
      fun _ hx _ hy => Subtype.ext (d hx hy)
    clear win
    induction k generalizing v with
    | zero => exact finish h
    | succ k ih =>
      rcases h with stop | ⟨q, _, next⟩
      · exact done (finish stop)
      exact step q fun b => ih (next b)
  have bound := PrefixExchange.demand_le (restrict win)
  rw [volume_eq, ← Finset.sum_attach]
  exact bound

end Max.PrefixHistory.Trie
