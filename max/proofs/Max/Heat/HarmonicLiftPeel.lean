import Max.Heat.HarmonicLiftConsecutive
import Max.Heat.HarmonicLiftDesignConverse

/-!
# Exchanging a winning first probe for a whole heavy child

The ancestor has height h+2. One child is fully heavy and its sibling
contains a heavy block of height h. At the lower budget in the gap,
every winning probe lies inside the heavy child. Asking for that child
in full can only help on rejection, and acceptance fits a mixed tree.
-/

namespace Max.HarmonicLiftPeel

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftDesign
open HarmonicLiftRolling TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {m h e : ℕ} {p : Word} {bit : Bool}
  {w : Word → ℕ} {q : Q}

/-- The two heavy blocks need no prescribed location or orientation.
Only the opposite top half must be live outside the ancestor. -/
structure Shell (m h : ℕ) (p : Word) (bit : Bool) (w : Word → ℕ) : Prop where
  size : p.length + (h+2) = m
  cap : ∀ x, w x ≤ 2
  valid : ∀ x, 0 < w x → x.length = m
  inside : ∀ x, 1 < w x → x ∈ extensions p (h+2)
  opposite : ∀ x : Word, x.length = m → x.take 1 ≠ p.take 1 → 0 < w x
  large : ∀ x ∈ extensions (p ++ [bit]) (h+1), 1 < w x
  small : ∃ v : Word, v.length + h = m ∧
    Disjoint (extensions (p ++ [bit]) (h+1)) (extensions v h) ∧
    ∀ x ∈ extensions v h, 1 < w x

private theorem Shell.child (state : Shell m h p bit w) :
    (p ++ [bit]).length + (h+1) = m := by
  have := state.size
  simp
  omega

private theorem parent {x : Word} (hx : x ∈ extensions p (h+2)) : p <+: x := by
  obtain ⟨u, _, rfl⟩ := hx
  exact List.prefix_append ..

/-- A constant reply preserving the ancestor would retain both consecutive
blocks. The gap puts their combined cost above the child budget. -/
private theorem split (model : Represented ask m) (state : Shell m h p bit w)
    (high : capacity (e-1) < m) (room : h+2 ≤ capacity (e-1)) (gap : m+2 ≤ h+2+e)
    {ans : Prop} (win : Wins ask (h+e) 0 (update ask w q ans))
    (same : ∀ x, 1 < w x → ask q x = ans) : False := by
  obtain ⟨v, size, dis, fresh⟩ := state.small
  have keep (x) (hx : 1 < w x) : 1 < update ask w q ans x := by
    rw [update, if_pos (same x hx)]
    exact hx
  have bound := (HarmonicLiftConsecutive.necessary model state.child size dis
    (fun x hx => keep x (state.large x hx)) (fun x hx => keep x (fresh x hx)) win).2
  rw [show h+e-(h+2) = e-2 by omega] at bound
  have step : capacity (e-1) = capacity (e-2) + (e-2) := by
    rw [show e-1 = e-2+1 by omega, capacity]
  omega

/-- Every probe winning on both replies accepts only leaves in the
large child. In particular this covers probes missing both heavy blocks. -/
theorem confined (model : Represented ask m) (state : Shell m h p bit w)
    (high : capacity (e-1) < m) (room : h+2 ≤ capacity (e-1)) (gap : m+2 ≤ h+2+e)
    (next : ∀ ans, Wins ask (h+e) 0 (update ask w q ans)) :
    ∀ x : Word, x.length = m → ask q x → x ∈ extensions (p ++ [bit]) (h+1) := by
  have hit : ∃ x, 1 < w x ∧ ask q x := by
    by_contra miss
    exact split model state high room gap (next False)
      fun x hx => eq_false fun yes => miss ⟨x, hx, yes⟩
  obtain ⟨x, hx, yes⟩ := hit
  have lx := state.valid x (by omega)
  obtain ⟨c, _, region⟩ := positive_eq_region model q ⟨x, lx, yes⟩
  have test (y : Word) (ly : y.length = m) : ask q y ↔ c <+: y := by
    have eq := Set.ext_iff.mp region y
    simpa [positive, PrefixDesign.Design.region, ly, List.prefix_iff_eq_take, eq_comm] using eq
  have above : ¬ c <+: p := by
    intro cp
    exact split model state high room gap (next True) fun y hy =>
      eq_true ((test y (state.valid y (by omega))).mpr (cp.trans (parent (state.inside y hy))))
  have below := (List.prefix_or_prefix_of_prefix ((test x lx).mp yes)
    (parent (state.inside x hx))).resolve_left above
  have touches : ∃ y ∈ extensions (p ++ [bit]) (h+1), ask q y := by
    by_contra miss
    have proper : 0 < p.length := by have := state.size; omega
    have same {z : Word} (pz : p <+: z) : z.take 1 = p.take 1 := by
      obtain ⟨u, rfl⟩ := pz
      exact List.take_append_of_le_length proper
    have live (z) (hz : z ∈ extensions [] m) (opp : z.take 1 ≠ (p ++ [bit]).take 1) :
        0 < update ask w q False z := by
      rw [extensions_nil] at hz
      rw [same (List.prefix_append ..)] at opp
      have no : ¬ask q z := fun hq => opp (same (below.trans ((test z hz).mp hq)))
      simpa [update, no] using state.opposite z hz opp
    have keep (y) (hy : y ∈ extensions (p ++ [bit]) (h+1)) :
        1 < update ask w q False y := by
      have no : ¬ask q y := fun hq => miss ⟨y, hy, hq⟩
      simpa [update, no] using state.large y hy
    have bound := (HarmonicLiftMixed.necessary_opposite model (by simp : [].length + m = m)
      state.child List.nil_prefix (by omega) live keep (next False)).2
    rw [show h+e-(h+1) = e-1 by omega, ← twice_capacity] at bound
    omega
  obtain ⟨y, hy, yq⟩ := touches
  have ly := state.valid y (lt_trans Nat.zero_lt_one (state.large y hy))
  have py := List.prefix_iff_eq_take.mpr ((prefix_iff (ly.trans state.child.symm)).mpr hy).symm
  have longer : p.length < c.length := by
    by_contra! short
    exact above (List.prefix_of_prefix_length_le ((test x lx).mp yes)
      (parent (state.inside x hx)) short)
  have child := List.prefix_of_prefix_length_le py ((test y ly).mp yq) (by simpa using longer)
  intro z lz zq
  exact (prefix_iff (lz.trans state.child.symm)).mp
    (List.prefix_iff_eq_take.mp (child.trans ((test z lz).mp zq))).symm

/-- Acceptance of the whole child leaves only the ancestor live and
only the child heavy. -/
private theorem accept (sel : Selects ask m) (state : Shell m h p bit w)
    (high : capacity (e-1) < m) (room : h+2 ≤ capacity (e-1)) (gap : m+2 ≤ h+2+e)
    (test : ∀ x : Word, x.length = m → (ask q x ↔ x.take (p ++ [bit]).length = p ++ [bit])) :
    Wins ask (h+e) 0 (update ask w q True) := by
  have hit (x) (hx : 0 < w x) (yes : ask q x) : x ∈ extensions (p ++ [bit]) (h+1) :=
    (prefix_iff ((state.valid x hx).trans state.child.symm)).mp ((test x (state.valid x hx)).mp yes)
  have fits : 2*(h+2) ≤ (e-1)*(e-1-1) := by rw [← twice_capacity]; omega
  apply Wins.pad _ (show max (h+2+1) (h+1+(e-1)) ≤ h+e by omega)
  refine mixed_budget sel state.size state.child (by omega) fits
    ⟨fun x => (update_le q True x).trans (state.cap x), ?_, ?_⟩
  · intro x hx
    by_cases yes : ask q x
    · obtain ⟨u, hu, rfl⟩ := hit x (hx.trans_le (update_le q True x)) yes
      exact ⟨bit :: u, by simp [hu], by simp⟩
    simp [update, yes] at hx
    exact state.inside x (by omega)
  intro x hx
  apply hit x (lt_trans Nat.zero_lt_one (hx.trans_le (update_le q True x)))
  by_contra miss
  have := state.cap x
  simp [update, miss] at hx
  omega

/-- Replace an unrestricted winning first move by the whole child.
The witness for that prefix can be any probe supplied by Selects. -/
theorem exchange (model : Represented ask m) (sel : Selects ask m)
    (state : Shell m h p bit w) (high : capacity (e-1) < m) (room : h+2 ≤ capacity (e-1))
    (gap : m+2 ≤ h+2+e)
    (test : ∀ x : Word, x.length = m → (ask q x ↔ x.take (p ++ [bit]).length = p ++ [bit]))
    (win : Wins ask (h+e+1) 0 w) (ans : Prop) :
    Wins ask (h+e) 0 (update ask w q ans) := by
  by_cases yes : ans
  · rw [eq_true yes]
    exact accept sel state high room gap test
  rw [eq_false yes]
  rcases win with stop | ⟨r, _, next⟩
  · exact (done stop).weaken (update_le q False)
  have sub := confined model state high room gap next
  apply (next False).weaken
  intro x
  by_cases live : 0 < w x
  · by_cases hit : ask r x
    · have lx := state.valid x live
      have both := (test x lx).mpr ((prefix_iff (lx.trans state.child.symm)).mpr (sub x lx hit))
      simp [update, hit, both]
    simpa [update, hit] using (update_le (ask := ask) (w := w) q False x)
  simp [update, Nat.eq_zero_of_not_pos live]

/-- The rejection of the whole child is the only remaining decision. -/
theorem peel (model : Represented ask m) (sel : Selects ask m)
    (state : Shell m h p bit w) (high : capacity (e-1) < m) (room : h+2 ≤ capacity (e-1))
    (gap : m+2 ≤ h+2+e)
    (test : ∀ x : Word, x.length = m → (ask q x ↔ x.take (p ++ [bit]).length = p ++ [bit])) :
    Wins ask (h+e+1) 0 w ↔ Wins ask (h+e) 0 (update ask w q False) := by
  refine ⟨fun win => exchange model sel state high room gap test win False, ?_⟩
  intro no
  apply step q
  intro ans
  by_cases yes : ans
  · rw [eq_true yes]
    exact accept sel state high room gap test
  rwa [eq_false yes]

end Max.HarmonicLiftPeel
