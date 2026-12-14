import Max.Heat.HarmonicLiftDesign

/-!
# Every represented probe batch has a unique prefix design

All nonempty positive regions are prefixes. At a binary split, either
all hits stay in one child, or laminarity forces both children to be
accepted in full. Silent probes disappear from the design.
-/

namespace Max.HarmonicLiftDesign

open HarmonicLiftBatches HarmonicLiftRobust PrefixDesign PrefixDesign.Design
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k : ℕ}

private theorem children {p : Word} (lt : p.length < n) {x : Word} (hx : x ∈ region n p) :
    x ∈ region n (p ++ [false]) ∨ x ∈ region n (p ++ [true]) := by
  have len : (x.drop p.length).length ≠ 0 := by rw [List.length_drop, hx.1]; omega
  have eq := List.take_append_drop p.length x
  rw [hx.2] at eq
  cases tail : x.drop p.length with
  | nil => exact (len (by rw [tail]; rfl)).elim
  | cons b u =>
    rw [tail, ← List.singleton_append, ← List.append_assoc] at eq
    have child : x ∈ region n (p ++ [b]) := ⟨hx.1, by rw [← eq, List.take_left]⟩
    cases b
    · exact .inl child
    exact .inr child

/-- Any represented probe that hits a ladder tests one prefix. -/
theorem positive_eq_region (model : Represented ask n) (q : Q)
    (nonempty : (positive ask n q).Nonempty) :
    ∃ p : Word, p.length ≤ n ∧ positive ask n q = region n p := by
  let s := positive ask n q
  obtain ⟨x, hx⟩ := nonempty
  rcases model q with ⟨a, b, c, test⟩ | empty
  case inr => exact (empty x hx.1 hx.2).elim
  have fill {p : Word} (len : p.length ≤ n) (hit : ∃ z ∈ s, z ∈ region n p)
      (out : ¬s ⊆ region n p) : region n p ⊆ s := by
    obtain ⟨z, hz, zp⟩ := hit
    obtain ⟨y, hy, miss⟩ := Set.not_subset.mp out
    obtain ⟨r, hr⟩ := mixed_selects n p len
    have lam := HarmonicLiftParity.laminar (ask := mixed) (n := n)
      (fun ⟨d, e, f⟩ => .inl ⟨d, e, f, fun _ _ => Iff.rfl⟩)
    intro w hw
    refine ⟨hw.1, (test w hw.1).mpr ?_⟩
    exact lam r (a, b, c) z (mem_words.mpr hz.1) w (mem_words.mpr hw.1) y (mem_words.mpr hy.1)
      ((hr z hz.1).mpr zp.2) ((hr w hw.1).mpr hw.2)
      ((test z hz.1).mp hz.2) ((test y hy.1).mp hy.2)
      (fun hit => miss ⟨hy.1, (hr y hy.1).mp hit⟩)
  suffices find : ∀ m, ∀ p : Word, p.length + m = n → s ⊆ region n p →
      ∃ v : Word, v.length ≤ n ∧ s = region n v from
    find n [] (by simp) (fun _ h => ⟨h.1, rfl⟩)
  intro m
  induction m with
  | zero =>
    intro p len sub
    refine ⟨p, by omega, Set.Subset.antisymm sub ?_⟩
    intro y hy
    have eq {z} (hz : z ∈ region n p) : z = p := by
      simpa [List.take_of_length_le (show z.length ≤ p.length by rw [hz.1]; omega)] using hz.2
    rwa [(eq hy).trans (eq (sub hx)).symm]
  | succ m ih =>
    intro p len sub
    have size (b : Bool) : (p ++ [b]).length + m = n := by simp; omega
    by_cases left : s ⊆ region n (p ++ [false])
    · exact ih _ (size false) left
    by_cases right : s ⊆ region n (p ++ [true])
    · exact ih _ (size true) right
    have split := fun {z} (hz : z ∈ region n p) => children (by omega) hz
    obtain ⟨u, hu, missL⟩ := Set.not_subset.mp left
    obtain ⟨v, hv, missR⟩ := Set.not_subset.mp right
    refine ⟨p, by omega, Set.Subset.antisymm sub (fun _ h => ?_)⟩
    rcases split h with hl | hr
    · exact fill (Nat.le.intro (size false)) ⟨v, hv, (split (sub hv)).resolve_right missR⟩ left hl
    exact fill (Nat.le.intro (size true)) ⟨u, hu, (split (sub hu)).resolve_left missL⟩ right hr

private theorem no_tests (n : ℕ) : ∃ T : Design n, T.prefixes = 0 := by
  induction n with
  | zero => exact ⟨leaf 0, rfl⟩
  | succ n ih =>
    obtain ⟨T, h⟩ := ih
    exact ⟨fork 0 T T, by simp [prefixes, h]⟩

private theorem add_test (T : Design n) {p : Word} (hp : p.length ≤ n) :
    ∃ U : Design n, U.prefixes = p ::ₘ T.prefixes := by
  induction T generalizing p with
  | leaf w =>
    simp at hp
    exact ⟨leaf (w+1), by rw [hp, prefixes, prefixes, Multiset.replicate_succ]⟩
  | fork w l r il ir =>
    cases p with
    | nil => exact ⟨fork (w+1) l r, by simp [prefixes, Multiset.replicate_succ]⟩
    | cons b p =>
      simp at hp
      cases b
      · obtain ⟨a, ha⟩ := il hp
        exact ⟨fork w a r, by simp [prefixes, ha]⟩
      obtain ⟨b, hb⟩ := ir hp
      exact ⟨fork w l b, by simp [prefixes, hb]⟩

private theorem assemble (s : Multiset (Set Word))
    (valid : ∀ z ∈ s, ∃ p : Word, p.length ≤ n ∧ z = region n p) :
    ∃ T : Design n, s = T.regions := by
  induction s using Multiset.induction_on with
  | empty =>
    obtain ⟨T, h⟩ := no_tests n
    exact ⟨T, by simp [regions, h]⟩
  | cons z s ih =>
    obtain ⟨p, hp, rfl⟩ := valid z (by simp)
    obtain ⟨T, rfl⟩ := ih (fun y hy => valid y (Multiset.mem_cons_of_mem hy))
    obtain ⟨U, hu⟩ := add_test T hp
    exact ⟨U, by simp [regions, hu]⟩

/-- A represented batch gives one design, retaining exactly the nonempty tests. -/
theorem of_represented (model : Represented ask n) (q : Fin k → Q) :
    ∃ T : Design n, Realizes ask q T := by
  apply assemble
  intro s hs
  obtain ⟨mem, hit⟩ := Multiset.mem_filter.mp hs
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp mem
  exact positive_eq_region model (q i) hit

theorem unique_of_represented (model : Represented ask n) (q : Fin k → Q) :
    ∃! T : Design n, Realizes ask q T := by
  obtain ⟨T, h⟩ := of_represented model q
  exact ⟨T, h, fun _ g => regions_injective (Eq.trans (Eq.symm g) h)⟩

end Max.HarmonicLiftDesign
