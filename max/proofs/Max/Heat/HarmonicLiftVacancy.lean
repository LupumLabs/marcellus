import Max.Heat.HarmonicLiftMixed
import Max.Heat.TreeVacancy

/-!
# Exact contraction of a prefix with one missing leaf

A positive answer to the prefix leaves a truthful game with one outsider.
At each digit ask for the sibling away from the vacancy. A negative reply
keeps the outsider alongside the child containing the vacancy.
-/

namespace Max.HarmonicLiftVacancy

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust HarmonicLiftAdaptive
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m : ℕ}
  {p z hole : Word} {w : Word → ℕ}

private theorem length_eq (len : p.length + m = n) {x : Word} (hx : x ∈ extensions p m) :
    x.length = n := by
  obtain ⟨u, hu, rfl⟩ := hx
  simp [hu, len]

private theorem children (b : Bool) {x : Word} (hx : x ∈ extensions p (m+1)) :
    x ∈ extensions (p ++ [b]) m ∨ x ∈ extensions (p ++ [!b]) m := by
  obtain ⟨u, hu, rfl⟩ := hx
  cases u with
  | nil => simp at hu
  | cons a v =>
    have hv : v.length = m := by simpa using hu
    rcases show a = b ∨ a = !b by cases a <;> cases b <;> decide with rfl | eq
    · exact .inl ⟨v, hv, by simp⟩
    exact .inr ⟨v, hv, by simp [eq]⟩

/-- A truthful outsider can fill any unused leaf, even when no prefix
can test the union of the outsider and the occupied part of that child. -/
theorem replace_leaf (sel : Selects ask n) (len : p.length + m = n)
    (inside : hole ∈ extensions p m) (outside : z ∉ extensions p m) (lz : z.length = n)
    (cap : ∀ x, w x ≤ 1)
    (support : ∀ x, 0 < w x → x = z ∨ x ∈ extensions p m ∧ x ≠ hole) :
    Wins ask m 0 w := by
  induction m generalizing p w with
  | zero =>
    have only (x) (hx : 0 < w x) : x = z := by
      rcases support x hx with h | ⟨mem, ne⟩
      · exact h
      obtain ⟨a, ha, rfl⟩ := mem
      obtain ⟨b, hb, rfl⟩ := inside
      exact (ne (by simp [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb])).elim
    exact done fun x hx y hy => (only x hx).trans (only y hy).symm
  | succ m ih =>
    obtain ⟨u, hu, eq⟩ := inside
    cases u with
    | nil => simp at hu
    | cons b u =>
      have side : (p ++ [!b]).length + m = n := by simp; omega
      have sub (a : Bool) : extensions (p ++ [a]) m ⊆ extensions p (m+1) := by
        rintro x ⟨v, hv, rfl⟩
        exact ⟨a :: v, by simp [hv], by simp⟩
      obtain ⟨q, test⟩ := sel (p ++ [!b]) (by omega)
      have region (x) (hx : 0 < w x) : ask q x ↔ x ∈ extensions (p ++ [!b]) m := by
        have lx : x.length = n := (support x hx).elim (fun h => h.symm ▸ lz)
          (fun h => length_eq len h.1)
        exact (test x lx).trans (prefix_iff (lx.trans side.symm))
      apply step q
      intro ans
      have keep (x) (hx : 0 < update ask w q ans x) : ask q x = ans := by
        have := cap x
        unfold update at hx
        split at hx <;> first | assumption | omega
      have bounded (x) := (update_le (ask := ask) (w := w) q ans x).trans (cap x)
      by_cases yes : ans
      · apply HarmonicLiftOneLie.clean sel side bounded
        exact fun x hx => (region x (hx.trans_le (update_le q ans x))).mp ((keep x hx).mpr yes)
      refine ih (p := p ++ [b]) (by simp; omega) ⟨u, by simpa using hu, by simp [eq]⟩
        (fun h => outside (sub b h)) bounded ?_
      intro x hx
      have live := hx.trans_le (update_le q ans x)
      rcases support x live with h | ⟨mem, ne⟩
      · exact .inl h
      exact .inr ⟨(children b mem).resolve_right fun hit =>
        yes ((keep x hx).mp ((region x live).mpr hit)), ne⟩

/-- The exterior keeps its original allowances. -/
noncomputable def exterior (p : Word) (m : ℕ) (w : Word → ℕ) (x : Word) : ℕ :=
  if x ∈ extensions p m then 0 else w x

/-- The height is positive and the exterior has a candidate with a spare
lie. At height plus one the exterior must fit in the height, and that
candidate must be the only one with a spare lie, with exactly one. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (pos : 0 < m) (valid : ∀ x, 0 < w x → x.length = n)
    (inside : hole ∈ extensions p m) (empty : w hole = 0)
    (truth : ∀ x ∈ extensions p m, x ≠ hole → w x = 1)
    (outside : z ∉ extensions p m) (fresh : 1 < w z) :
    Wins ask (m+1) 0 w ↔ Wins ask m 0 (exterior p m w) ∧
      w z = 2 ∧ ∀ x, x ≠ z → w x ≤ 1 := by
  let v := exterior p m w
  have sub : v ≤ w := by
    intro x
    change v x ≤ w x
    unfold v exterior
    split <;> omega
  have vz : v z = w z := if_neg outside
  obtain ⟨q, test⟩ := sel p (by omega)
  have region (x) (hx : 0 < w x) : ask q x ↔ x ∈ extensions p m :=
    (test x (valid x hx)).trans (prefix_iff ((valid x hx).trans len.symm))
  have live (x) (hx : x ∈ extensions p m) (ne : x ≠ hole) : 0 < w x := by
    rw [truth x hx ne]; decide
  constructor
  · intro win
    have sep : TreeVacancy.Exterior ask (extensions p m) v := by
      refine ⟨fun x hx => if_pos hx, ?_⟩
      rintro t ⟨x, hx, hit⟩ ⟨y, hy, other⟩ a ha
      have out : x ∉ extensions p m := fun h => (show v x = 0 from if_pos h).not_gt hx
      have yes (l) (hl : l ∈ extensions p m) : ask q l :=
        (test l (length_eq len hl)).mpr ((prefix_iff ((length_eq len hl).trans len.symm)).mpr hl)
      have wx := hx.trans_le (sub x)
      exact HarmonicLiftParity.laminar model q t y (mem_words.mpr (length_eq len hy))
        a (mem_words.mpr (length_eq len ha)) x (mem_words.mpr (valid x wx))
        (yes y hy) (yes a ha) other hit (fun h => out ((region x wx).mp h))
    obtain ⟨cost, cap, unique⟩ := TreeVacancy.necessary (tree p m (ask := ask) (by rwa [len]))
      pos sep live sub (z := z) (by rwa [vz]) win
    refine ⟨cost, by omega, fun x ne => ?_⟩
    by_cases mem : x ∈ extensions p m
    · by_cases eq : x = hole
      · simp [eq, empty]
      exact (truth x mem eq).le
    simpa [v, exterior, mem] using unique x ne
  rintro ⟨rest, two, unique⟩
  apply step q
  intro b
  by_cases yes : b
  · refine replace_leaf sel len inside outside (valid z (by omega)) ?_ ?_
    · intro x
      by_cases eq : x = z
      · subst x
        have no := (region z (by omega)).not.mpr outside
        simp [update, no, yes, two]
      exact (update_le q b x).trans (unique x eq)
    intro x hx
    have wx := hx.trans_le (update_le q b x)
    by_cases eq : x = z
    · exact .inl eq
    have bound := unique x eq
    have hit : ask q x := by
      by_contra no
      simp [update, no, yes] at hx
      omega
    exact .inr ⟨(region x wx).mp hit, fun e => by subst x; omega⟩
  apply rest.weaken
  intro x
  by_cases mem : x ∈ extensions p m
  · by_cases eq : x = hole
    · exact (update_le q b x).trans (by simp [eq, empty])
    have hit := (region x (live x mem eq)).mpr mem
    simp [update, hit, yes, truth x mem eq]
  simpa [exterior, mem] using (update_le (ask := ask) (w := w) q b x)

end Max.HarmonicLiftVacancy
