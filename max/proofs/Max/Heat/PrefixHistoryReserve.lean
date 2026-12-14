import Max.Heat.PrefixHistoryReplay
import Max.Heat.HarmonicLiftSaturation
import Max.Heat.HarmonicLiftMixed

/-! # Structural lower bounds on a compressed residual

A subtree carries the lie allowance shared by all its words. The
largest weight outside it can also force questions. Descending into
one child adds the other child to the exterior. -/

namespace Max.PrefixHistory.Trie

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftOutsider TreeLies

set_option autoImplicit false

variable {n k e : ℕ} {s : Trie n}

def least : {n : ℕ} → Trie n → ℕ
  | _, .uniform v => v
  | _, .fork l r => min l.least r.least

theorem least_le {x : Word} (h : x.length = n) : s.least ≤ s.weight x := by
  induction s generalizing x with
  | uniform => simp [least, weight, h]
  | fork l r il ir =>
    obtain _ | ⟨b,x⟩ := x
    · simp at h
    cases b
    · exact (min_le_left ..).trans (il (by simpa using h))
    exact (min_le_right ..).trans (ir (by simpa using h))

theorem peak_attained (s : Trie n) : ∃ x : Word, x.length = n ∧ s.weight x = s.peak := by
  induction s with
  | @uniform n v => exact ⟨List.replicate n false, by simp, by simp [weight, peak]⟩
  | fork l r il ir =>
    rcases le_total l.peak r.peak with le | le
    · obtain ⟨x,h,eq⟩ := ir
      exact ⟨true :: x, by simp [h], by simp [weight, peak, eq, le]⟩
    obtain ⟨x,h,eq⟩ := il
    exact ⟨false :: x, by simp [h], by simp [weight, peak, eq, le]⟩

private def localCost (n v e : ℕ) : ℕ :=
  if v = 0 then 0 else if v = 1 ∨ n < 2 then n + e
  else n + 3*(v-1) + max (min (n-2) e) (min (n-3) (v-1))

def reserve : {n : ℕ} → Trie n → ℕ → ℕ
  | n, .uniform v, e => localCost n v e
  | n+1, .fork l r, e => max (localCost (n+1) (min l.least r.least) e)
      (max (l.reserve (max e r.peak)) (r.reserve (max e l.peak)))

variable {p : Word} {w : Word → ℕ}

private def Under (w : Word → ℕ) (p : Word) (s : Trie n) : Prop :=
  ∀ x : Word, x.length = n → w (p ++ x) = s.weight x

private theorem base (under : Under w p s) (out : Reserve cut (extensions p n) e w)
    (win : Wins cut k 0 w) : localCost n s.least e ≤ k := by
  have tr := tree p n (prefix_represented _)
  have fresh {a : ℕ} (lt : a < s.least) : Rich (extensions p n) a w := by
    rintro _ ⟨x, len, rfl⟩
    rw [under x len]
    exact lt.trans_le (least_le len)
  unfold localCost
  split
  · exact Nat.zero_le _
  split
  · exact truthful tr (fresh (by omega)) out win
  obtain _ | _ | n := n
  · omega
  · omega
  have h := fresh (a := s.least-1) (by omega)
  have dense := HarmonicLiftSaturation.necessary_tree tr (by omega) h win
  rcases out with rfl | ⟨z,sep,le⟩
  · omega
  have := necessary tr h sep win
  omega

private theorem descend {parent : Trie (n+1)} (under : Under w p parent)
    (out : Reserve cut (extensions p (n+1)) e w) (b : Bool) :
    Under w (p ++ [b]) (parent.child b) ∧
      Reserve cut (extensions (p ++ [b]) n) (max e (parent.child (!b)).peak) w := by
  constructor
  · intro x len
    rw [weight_child, List.append_assoc]
    exact under (b :: x) (by simp [len])
  rcases le_total (parent.child (!b)).peak e with le | le
  · rw [max_eq_left le]
    apply out.sub
    rintro _ ⟨x,len,rfl⟩
    exact ⟨b :: x, by simp [len], by simp⟩
  rw [max_eq_right le]
  have sep : Apart cut (extensions (p ++ [b]) n) (extensions (p ++ [!b]) n) := by
    apply HarmonicLiftMixed.apart (prefix_represented (p.length+1+n)) (by simp) (by simp)
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
    cases b <;> simp at eq
  obtain ⟨x,len,eq⟩ := (parent.child (!b)).peak_attained
  refine .inr ⟨p ++ (!b) :: x, restrict sep Set.Subset.rfl
    (Set.singleton_subset_iff.mpr ⟨x,len,by simp⟩), ?_⟩
  rw [under _ (by simp [len]), ← weight_child, eq]

private theorem under_bound (under : Under w p s) (out : Reserve cut (extensions p n) e w)
    (win : Wins cut k 0 w) : s.reserve e ≤ k := by
  induction s generalizing p e with
  | uniform => exact base under out win
  | fork l r il ir =>
    have left := descend under out false
    have right := descend under out true
    exact max_le (base under out win) (max_le (il left.1 left.2) (ir right.1 right.2))

theorem reserve_le (win : Wins cut k 0 s.weight) : s.reserve 0 ≤ k :=
  under_bound (p := []) (fun _ _ => rfl) (.inl rfl) win

-- Volume fills the budget exactly. The structural bound still excludes it.
example : let s : Trie 4 := .uniform 2
    s.volume 7 = 128 ∧ s.reserve 0 = 8 ∧ Refutation.accepts 7 s .over = false ∧
    ¬ Wins cut 7 0 s.weight := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Refutation.excludes (bound := fun s => s.reserve 0) reserve_le (t := .over) (by decide)

-- Descending left exposes a truthful sibling, which costs the seventh probe.
example : let s : Trie 4 := .fork (.uniform 2) (.uniform 1)
    s.volume 6 = 64 ∧ s.reserve 0 = 7 := by decide

end Max.PrefixHistory.Trie
