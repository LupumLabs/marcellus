import Max.Heat.HarmonicLiftTerminal

/-!
# Forced negative replies above the triangular boundary

A constant probe on the large heavy prefix leaves that prefix heavy
alongside a live outsider on one reply. This costs too much. Every
winning probe therefore splits the prefix, and its negative reply
preserves the whole support, the island and an untouched heavy child.
-/

namespace Max.HarmonicLiftForced

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftTerminal TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h b e s : ℕ}
  {r a p : Word} {w : Word → ℕ} {q : Q}

private theorem size (len : a.length + h = n) {x : Word} (hx : x ∈ extensions a h) :
    x.length = n := by
  obtain ⟨v, hv, rfl⟩ := hx
  simp [hv, len]

private theorem child (a : Word) (bit : Bool) (h : ℕ) :
    extensions (a ++ [bit]) h ⊆ extensions a (h+1) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨bit :: v, by simp [hv], by simp⟩

private theorem untouched (model : Represented ask n) (large : a.length + (h+1) = n)
    (miss : ∃ x ∈ extensions a (h+1), ¬ ask q x) :
    ∃ bit : Bool, ∀ x ∈ extensions (a ++ [bit]) h, ¬ ask q x := by
  by_cases left : ∃ x ∈ extensions (a ++ [false]) h, ask q x
  case neg => exact ⟨false, fun x hx yes => left ⟨x, hx, yes⟩⟩
  refine ⟨true, fun y hy yes => ?_⟩
  have len (bit : Bool) : (a ++ [bit]).length + h = n := by simp; omega
  have dis : Disjoint (extensions (a ++ [false]) h) (extensions (a ++ [true]) h) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, eq⟩
    simp at eq
  have both := (HarmonicLiftMixed.apart model (len false) (len true) dis).2 q left ⟨y, hy, yes⟩
  obtain ⟨z, ⟨_ | ⟨bit, u⟩, hu, rfl⟩, no⟩ := miss
  · simp at hu
  apply no
  apply both
  cases bit
  · exact .inl ⟨u, by simpa using hu, by simp⟩
  exact .inr ⟨u, by simpa using hu, by simp⟩

/-- Every affordable first probe splits the heavy prefix. The rejection
keeps every valid exterior leaf at its old weight and one child heavy. -/
theorem forced (model : Represented ask n) (large : a.length + (h+1) = n)
    (small : p.length + s = n) (start : capacity (e-1) ≤ h+1)
    (sep : Disjoint (extensions a (h+1)) (extensions p s))
    (fresh : ∀ x ∈ extensions a (h+1), 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (next : ∀ ans, Wins ask (h+e) 0 (update ask w q ans)) :
    (∃ x ∈ extensions a (h+1), ask q x) ∧
    (∃ x ∈ extensions a (h+1), ¬ ask q x) ∧
    (∀ x : Word, x.length = n → x ∉ extensions a (h+1) → ¬ ask q x) ∧
    ∃ bit : Bool, ∀ x ∈ extensions (a ++ [bit]) h, ¬ ask q x := by
  obtain ⟨z, hz⟩ := TreeLies.nonempty (tree p s (ask := ask) (by rwa [small]))
  have apart := point_apart model large (size small hz) (Set.disjoint_left.mp sep.symm hz)
  have tr := tree a (h+1) (ask := ask) (by rwa [large])
  have bad (ans : Prop) (same : ∀ x ∈ extensions a (h+1), ask q x = ans) : False := by
    have keep (x) (hx : x ∈ extensions a (h+1)) : 1 < update ask w q ans x := by
      rw [update, if_pos (same x hx)]
      exact fresh x hx
    have pos : 0 < update ask w q ans z := by
      have := other z hz
      unfold update
      split <;> omega
    have bound := (HarmonicLiftConsecutive.outsider tr apart keep pos (next ans)).2
    rw [show h+e-(h+1) = e-1 by omega] at bound
    omega
  have hit : ∃ x ∈ extensions a (h+1), ask q x := by
    by_contra empty
    exact bad False fun x hx => eq_false fun yes => empty ⟨x, hx, yes⟩
  have miss : ∃ x ∈ extensions a (h+1), ¬ ask q x := by
    by_contra all
    exact bad True fun x hx => eq_true (by by_contra no; exact all ⟨x, hx, no⟩)
  exact ⟨hit, miss, fun _ => miss_outside model large hit miss, untouched model large miss⟩

/-- Follow actual negative successors to height b-1. The final child's
parent is still disjoint from the island, including when h = b. -/
theorem terminal (model : Represented ask n) (outer : r.length + m = n)
    (large : a.length + h = n) (small : p.length + s = n)
    (boundary : b = capacity (e-1)) (pos : 0 < b) (start : b ≤ h)
    (sep : Disjoint (extensions a h) (extensions p s))
    (live : ∀ x ∈ extensions r m, 0 < w x)
    (fresh : ∀ x ∈ extensions a h, 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (win : Wins ask (h+e) 0 w) :
    ∃ (c : Word) (v : Word → ℕ), a <+: c ∧ c.length + (b-1) = n ∧
      Disjoint (extensions c.dropLast b) (extensions p s) ∧
      (∀ x ∈ extensions r m, 0 < v x) ∧
      (∀ x ∈ extensions c (b-1), 1 < v x) ∧ (∀ x ∈ extensions p s, 1 < v x) ∧
      Wins ask (b-1+e) 0 v := by
  induction h generalizing a w with
  | zero => omega
  | succ h ih =>
    rw [show h+1+e = h+e+1 by omega] at win
    rcases win with stop | ⟨q, _, next⟩
    · obtain ⟨x, hx⟩ := TreeLies.nonempty (tree a (h+1) (ask := ask) (by rwa [large]))
      obtain ⟨y, hy⟩ := TreeLies.nonempty (tree p s (ask := ask) (by rwa [small]))
      have eq : x = y := stop (lt_trans Nat.zero_lt_one (fresh x hx))
        (lt_trans Nat.zero_lt_one (other y hy))
      exact (Set.disjoint_left.mp sep hx (eq.symm ▸ hy)).elim
    obtain ⟨_, _, outside, bit, miss⟩ :=
      forced model large small (by omega) sep fresh other next
    have all (x) (hx : x ∈ extensions r m) : 0 < update ask w q False x := by
      by_cases ha : x ∈ extensions a (h+1)
      · have := fresh x ha
        unfold update
        split <;> omega
      simpa [update, outside x (size outer hx) ha] using live x hx
    have left (x) (hx : x ∈ extensions (a ++ [bit]) h) : 1 < update ask w q False x := by
      simpa [update, miss x hx] using fresh x (child a bit h hx)
    have island (x) (hx : x ∈ extensions p s) : 1 < update ask w q False x := by
      have no := outside x (size small hx) (Set.disjoint_left.mp sep.symm hx)
      simpa [update, no] using other x hx
    have len : (a ++ [bit]).length + h = n := by simp; omega
    by_cases last : b = h+1
    · rw [last]
      exact ⟨a ++ [bit], _, List.prefix_append .., len, by simpa using sep, all, left,
        island, next False⟩
    obtain ⟨c, v, below, rest⟩ := ih len (by omega) (sep.mono_left (child a bit h))
      all left island (next False)
    exact ⟨c, v, (List.prefix_append ..).trans below, rest⟩

/-- The terminal obstructions apply to every winning strategy, with
arbitrary additional candidates and allowances. -/
theorem necessary (model : Represented ask n) (outer : r.length + m = n)
    (large : a.length + h = n) (small : p.length + s = n)
    (boundary : b = capacity (e-1)) (pos : 0 < b) (start : b ≤ h)
    (inside : r <+: a) (nested : r <+: p) (sep : Disjoint (extensions a h) (extensions p s))
    (live : ∀ x ∈ extensions r m, 0 < w x)
    (fresh : ∀ x ∈ extensions a h, 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (win : Wins ask (h+e) 0 w) : s+2 ≤ b ∧ m+3 ≤ b+e := by
  have tall : b < m := by
    by_contra! short
    have eq := inside.eq_of_length_le (by omega)
    obtain ⟨x, hx⟩ := TreeLies.nonempty (tree p s (ask := ask) (by rwa [small]))
    have px : p <+: x := by obtain ⟨u, _, rfl⟩ := hx; exact List.prefix_append ..
    apply Set.disjoint_left.mp sep.symm hx
    apply (HarmonicLiftAdaptive.prefix_iff ((size small hx).trans large.symm)).mp
    exact (List.prefix_iff_eq_take.mp ((eq ▸ nested : a <+: p).trans px)).symm
  obtain ⟨c, v, below, len, dis, all, left, island, finish⟩ :=
    terminal model outer large small boundary pos start sep live fresh other win
  exact HarmonicLiftTerminal.necessary model outer len small boundary pos tall
    (inside.trans below) nested dis all left island finish

end Max.HarmonicLiftForced
