import Max.Heat.HarmonicLiftMixed

/-!
# Halving one of two heavy prefixes

Ask for one child of the larger prefix. Acceptance leaves only that
child heavy. Rejection allows the same strategy on the other child,
with the smaller island unchanged as an upper bound. At the triangular
boundary ask for the whole remaining prefix.
-/

namespace Max.HarmonicLiftHalving

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftOneLie
open HarmonicLiftRolling TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h s b e : ℕ}
  {r a p : Word} {w : Word → ℕ}

private theorem length_eq (len : a.length + h = n) {x : Word} (hx : x ∈ extensions a h) :
    x.length = n := by
  obtain ⟨v, hv, rfl⟩ := hx
  simp [hv, len]

private theorem select (sel : Selects ask n) (len : a.length + h = n) :
    ∃ q, ∀ x : Word, x.length = n → (ask q x ↔ x ∈ extensions a h) := by
  obtain ⟨q, test⟩ := sel a (by omega)
  exact ⟨q, fun x lx => (test x lx).trans (prefix_iff (lx.trans len.symm))⟩

private theorem agree {q : Q} {ans : Prop} {x : Word} {k : ℕ}
    (cap : w x ≤ k+1) (high : k < update ask w q ans x) : ask q x = ans := by
  by_contra miss
  rw [update, if_neg miss] at high
  omega

/-- Two truthful blocks can be searched as the arms of a single binary fork. -/
private theorem truthful (sel : Selects ask n) (large : a.length + h = n)
    (small : p.length + s = n) (le : s ≤ h) (cap : ∀ x, w x ≤ 1)
    (live : ∀ x, 0 < w x → x ∈ extensions a h ∪ extensions p s) :
    Wins ask (h+1) 0 w := by
  obtain ⟨q, test⟩ := select sel large
  apply step q
  intro ans
  have sub : update ask w q ans ≤ w := update_le _ _
  have bound (x) := (sub x).trans (cap x)
  have hit (x) (hx : 0 < update ask w q ans x) : ask q x = ans := agree (cap x) hx
  by_cases yes : ans
  · apply clean sel large bound
    intro x hx
    rcases live x (hx.trans_le (sub x)) with left | right
    · exact left
    exact (test x (length_eq small right)).mp ((hit x hx).mpr yes)
  refine (clean sel small bound ?_).pad le
  intro x hx
  rcases live x (hx.trans_le (sub x)) with left | right
  · exact (yes ((hit x hx).mp ((test x (length_eq large left)).mpr left))).elim
  exact right

/-- A heavy block and a truthful island fit in the budget for a mixed
tree of height h+1. Guess up to e-2 digits in the heavy block. After a
positive check the remaining digits fit at overhead e-1. A rejection
leaves two truthful blocks, which need only one extra separating probe. -/
theorem mixed_pair (sel : Selects ask n) (large : a.length + h = n)
    (small : p.length + s = n) (le : s ≤ h) (room : h+1 ≤ capacity e)
    (cap : ∀ x, w x ≤ 2)
    (live : ∀ x, 0 < w x → x ∈ extensions a h ∪ extensions p s)
    (heavy : ∀ x, 1 < w x → x ∈ extensions a h) :
    Wins ask (h+e) 0 w := by
  obtain _ | e := e
  · rw [capacity] at room
    omega
  rw [capacity] at room
  let d := min h (e-1)
  have dm : d ≤ h := min_le_left _ _
  have left : h-d ≤ capacity e := by unfold d; omega
  have cost : h+1 ≤ h-d+e := by
    have pos : e ≠ 0 := by
      rintro rfl
      rw [capacity] at room
      omega
    unfold d
    omega
  have len (x) (hx : 0 < w x) : x.length = n := by
    rcases live x hx with ha | hp
    · exact length_eq large ha
    exact length_eq small hp
  rw [show h+(e+1) = (h-d+e)+1+d by omega]
  apply guess (t := 1) sel large dm cap heavy
  intro t ht v sub all
  have size : t.length + (h-d) = n := by omega
  obtain ⟨q, test⟩ := select sel size
  apply confirm (t := 1) q (fun x => (sub x).trans (cap x)) _ le_rfl
  · intro z zv pos
    refine decreasing sel size left (fun x => ((zv.trans sub) x).trans (cap x)) ?_
    intro x hx
    exact (test x (len x (hx.trans_le ((zv.trans sub) x)))).mp (pos x hx)
  · intro z zv smaller
    exact (truthful sel large small le smaller fun x hx =>
      live x (hx.trans_le ((zv.trans sub) x))).pad cost
  intro x no
  by_contra! high
  exact no ((test x (length_eq size (all x high))).mpr (all x high))

/-- A physical prefix test and winning continuations with k probes left. -/
def First (ask : Q → Word → Prop) (n k : ℕ) (w : Word → ℕ) (a : Word) : Prop :=
  ∃ q, (∀ x : Word, x.length = n → (ask q x ↔ x.take a.length = a)) ∧
    ∀ ans, Wins ask k 0 (update ask w q ans)

theorem First.wins {k : ℕ} (first : First ask n k w a) : Wins ask (k+1) 0 w := by
  obtain ⟨q, _, next⟩ := first
  exact step q next

/-- After acceptance, survivors outside the queried prefix must have
been heavy. After rejection, no heavy candidate in the prefix remains. -/
theorem query {k : ℕ} (sel : Selects ask n) (size : a.length + h = n)
    (cap : ∀ x, w x ≤ 2) (len : ∀ x : Word, 0 < w x → x.length = n)
    (yes : ∀ v ≤ w, (∀ x, 0 < v x → x ∈ extensions a h ∨ 1 < w x) →
      (∀ x, 1 < v x → x ∈ extensions a h) → Wins ask k 0 v)
    (no : ∀ v ≤ w, (∀ x, 1 < v x → x ∉ extensions a h) → Wins ask k 0 v) :
    First ask n k w a := by
  obtain ⟨q, probe⟩ := sel a (by omega)
  have test (x : Word) (lx : x.length = n) : ask q x ↔ x ∈ extensions a h :=
    (probe x lx).trans (prefix_iff (lx.trans size.symm))
  refine ⟨q, probe, ?_⟩
  intro ans
  have sub : update ask w q ans ≤ w := update_le _ _
  have inside (x) (hx : 0 < update ask w q ans x) :=
    test x (len x (hx.trans_le (sub x)))
  by_cases pos : ans
  · apply yes _ sub
    · intro x hx
      by_cases high : 1 < w x
      · exact .inr high
      exact .inl ((inside x hx).mp ((agree (le_of_not_gt high) hx).mpr pos))
    intro x hx
    exact (inside x (by omega)).mp ((agree (cap x) hx).mpr pos)
  apply no _ sub
  intro x hx ha
  exact pos ((agree (cap x) hx).mp ((inside x (by omega)).mpr ha))

theorem sibling {x : Word} (mem : x ∈ extensions a (h+1))
    (miss : x ∉ extensions (a ++ [false]) h) : x ∈ extensions (a ++ [true]) h := by
  obtain ⟨v, hv, rfl⟩ := mem
  cases v with
  | nil => simp at hv
  | cons bit v =>
    cases bit
    · exact (miss ⟨v, by simpa using hv, by simp⟩).elim
    exact ⟨v, by simpa using hv, by simp⟩

/-- Halve the large heavy prefix down to height b-1, then ask for
the whole prefix. The two blocks may be placed anywhere. Only upper
bounds on the weights and support are needed. -/
theorem sufficient (sel : Selects ask n) (outer : r.length + m = n)
    (large : a.length + h = n) (small : p.length + s = n)
    (room : m ≤ capacity e) (boundary : b = capacity (e-1))
    (slack : m+3 ≤ b+e) (island : s+2 ≤ b) (start : b ≤ h+1) (within : h ≤ m)
    (cap : ∀ x, w x ≤ 2) (live : ∀ x, 0 < w x → x ∈ extensions r m)
    (heavy : ∀ x, 1 < w x → x ∈ extensions a h ∪ extensions p s) :
    Wins ask (h+e) 0 w := by
  have fits : 2*m ≤ e*(e-1) := by rw [← twice_capacity]; omega
  induction h generalizing a w with
  | zero => omega
  | succ h ih =>
    have len (x) (hx : 0 < w x) := length_eq outer (live x hx)
    by_cases last : h+1+1 = b
    · rw [show h+1+e = (h+1+(e-1))+1 by omega]
      refine (query sel large cap len ?_ ?_).wins
      · intro v sub remain high
        refine mixed_pair sel large small (by omega) (by omega)
          (fun x => (sub x).trans (cap x)) ?_ high
        intro x hx
        rcases remain x hx with ha | old
        · exact .inl ha
        exact heavy x old
      intro v sub miss
      apply Wins.pad _ (show max (m+1) (s+e) ≤ h+1+(e-1) by omega)
      refine mixed_budget sel outer small (by omega) fits
        ⟨fun x => (sub x).trans (cap x), fun x hx => live x (hx.trans_le (sub x)), ?_⟩
      intro x hx
      exact (heavy x (hx.trans_le (sub x))).resolve_left (miss x hx)
    have child (bit : Bool) : (a ++ [bit]).length + h = n := by simp; omega
    rw [show h+1+e = h+e+1 by omega]
    refine (query sel (child false) cap len ?_ ?_).wins
    · intro v sub _ high
      exact (mixed_budget sel outer (child false) (by omega) fits
        ⟨fun x => (sub x).trans (cap x), fun x hx => live x (hx.trans_le (sub x)), high⟩).pad
        (by omega)
    intro v sub miss
    refine ih (child true) (by omega) (by omega) (fun x => (sub x).trans (cap x))
      (fun x hx => live x (hx.trans_le (sub x))) ?_
    intro x hx
    rcases heavy x (hx.trans_le (sub x)) with ha | hp
    · exact .inl (sibling ha (miss x hx))
    exact .inr hp

end Max.HarmonicLiftHalving
