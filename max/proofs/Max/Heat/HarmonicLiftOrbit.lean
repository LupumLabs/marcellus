import Max.Heat.AdaptiveProbes
import Max.Heat.HarmonicLiftDesignConverse

/-!
# Symmetries of adaptive harmonic lift tests

A strategy only needs to simulate readings on live candidates. Prefix tests thus
give the same game as a represented family selecting every prefix. Inside a
uniform region, a prefix-preserving involution identifies moves of equal depth,
with the orientation of both replies preserved.
-/

namespace Max.HarmonicLiftOrbit

open AdaptiveProbes HarmonicLiftBatches

set_option autoImplicit false

def cut (p x : Word) : Prop := p <+: x

/-- Transfer a strategy along an injection of the live candidates. Each old
reading must be recoverable from a new one on this set. The recovery may be
constant, so probes with empty positive regions need no special game rule. -/
theorem simulate {A B Q R : Type*} {ask : Q → A → Prop} {test : R → B → Prop}
    {w : A → ℕ} {v : B → ℕ} {k u : ℕ} (f : B → A)
    (inj : Set.InjOn f {x | 0 < v x}) (bound : ∀ x, v x ≤ w (f x))
    (cover : ∀ q, ∃ r, ∃ g : Prop → Prop, ∀ x, 0 < v x → ask q (f x) = g (test r x))
    (win : Wins ask k u w) : Wins test k u v := by
  have finish {w : A → ℕ} {v : B → ℕ} (h : Done w)
      (inj : Set.InjOn f {x | 0 < v x}) (le : ∀ x, v x ≤ w (f x)) : Done v :=
    fun x hx y hy => inj hx hy (h (lt_of_lt_of_le hx (le x)) (lt_of_lt_of_le hy (le y)))
  induction k generalizing w v u with
  | zero => exact finish win inj bound
  | succ k ih =>
    rcases win with stop | ⟨q, erase, more⟩
    · exact done (finish stop inj bound)
    obtain ⟨r, g, read⟩ := cover q
    refine .inr ⟨r, fun hu => ih inj bound cover (erase hu), fun b => ?_⟩
    have live (x) (hx : 0 < update test v r b x) : 0 < v x :=
      hx.trans_le (update_le r b x)
    refine ih (inj.mono (fun x hx => live x hx)) ?_ ?_ (more (g b))
    · intro x
      by_cases hx : 0 < v x
      · have le := bound x
        unfold update
        split
        · next eq => rwa [if_pos ((read x hx).trans (congrArg g eq))]
        split <;> omega
      exact (update_le r b x).trans ((Nat.le_of_not_gt hx).trans (Nat.zero_le _))
    intro p
    obtain ⟨s, h, hs⟩ := cover p
    exact ⟨s, h, fun x hx => hs x (live x hx)⟩

variable {Q : Type*} {ask : Q → Word → Prop} {n k u : ℕ} {w : Word → ℕ}

/-- Simulate all represented probes on states supported at the prescribed depth. -/
theorem to_cut (model : Represented ask n) (support : ∀ x, 0 < w x → x.length = n)
    (win : Wins ask k u w) : Wins cut k u w := by
  refine simulate id (fun _ _ _ _ h => h) (fun _ => le_rfl) ?_ win
  intro q
  by_cases hit : (HarmonicLiftDesign.positive ask n q).Nonempty
  · obtain ⟨p, _, eq⟩ := HarmonicLiftDesign.positive_eq_region model q hit
    refine ⟨p, id, fun x hx => propext ?_⟩
    simpa [HarmonicLiftDesign.positive, PrefixDesign.Design.region, support x hx,
      cut, List.prefix_iff_eq_take, eq_comm] using Set.ext_iff.mp eq x
  exact ⟨[], fun _ => False, fun x hx =>
    propext (iff_false_intro fun yes => hit ⟨x, support x hx, yes⟩)⟩

/-- An overlong prefix accepts nothing and can be simulated by ignoring a reading. -/
theorem of_cut (sel : Selects ask n) (support : ∀ x, 0 < w x → x.length = n)
    (win : Wins cut k u w) : Wins ask k u w := by
  refine simulate id (fun _ _ _ _ h => h) (fun _ => le_rfl) ?_ win
  intro p
  by_cases hp : p.length ≤ n
  · obtain ⟨q, test⟩ := sel p hp
    refine ⟨q, id, fun x hx => propext ?_⟩
    simpa [cut, List.prefix_iff_eq_take, eq_comm] using (test x (support x hx)).symm
  obtain ⟨q, _⟩ := sel [] (Nat.zero_le _)
  refine ⟨q, fun _ => False, fun x hx => propext (iff_false_intro ?_)⟩
  intro hit
  exact hp ((List.IsPrefix.length_le hit).trans_eq (support x hx))

theorem wins_iff (model : Represented ask n) (sel : Selects ask n)
    (support : ∀ x, 0 < w x → x.length = n) :
    Wins ask k u w ↔ Wins cut k u w :=
  ⟨to_cut model support, of_cut sel support⟩

/-- A symmetry of the whole prefix tree, localized to the region rooted at r.
Along r, recurse only into its child. Below r, swap the prescribed digits and
apply the same suffix symmetry to both children. -/
theorem swap {r p q : Word} (rp : r <+: p) (rq : r <+: q) (len : p.length = q.length) :
    ∃ f : Word → Word, Function.Involutive f ∧ (∀ x, (f x).length = x.length) ∧
      (∀ x y, x <+: y → f x <+: f y) ∧ (∀ x, ¬r <+: x → f x = x) ∧ f p = q := by
  induction p generalizing q r with
  | nil =>
    obtain rfl : q = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨id, fun _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ _ => rfl, rfl⟩
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons b q =>
      obtain ⟨f, inv, size, pref, fixed, move⟩ :=
        ih (r := r.drop 1) (q := q) (rp.drop 1) (rq.drop 1) (by simpa using len)
      have same : r ≠ [] → a = b := by
        cases r with
        | nil => simp
        | cons c r =>
          exact fun _ => (List.cons_prefix_cons.mp rp).1.symm.trans (List.cons_prefix_cons.mp rq).1
      let g : Word → Word
        | [] => []
        | c :: x => Equiv.swap a b c :: (if r = [] ∨ c = a then f x else x)
      refine ⟨g, ?_, ?_, ?_, ?_, by simp [g, move]⟩
      · intro x
        cases x with
        | nil => rfl
        | cons c x =>
          by_cases h : r = []
          · simp [g, h, inv x]
          by_cases e : c = a <;> simp [g, h, e, ← same h, inv x]
      · intro x
        cases x with
        | nil => rfl
        | cons c x =>
          simp only [g, List.length_cons]
          split <;> simp [size]
      · intro x y h
        cases x with
        | nil => exact List.nil_prefix
        | cons c x =>
          cases y with
          | nil => simp at h
          | cons d y =>
            obtain ⟨rfl, hy⟩ := List.cons_prefix_cons.mp h
            simp only [g, List.cons_prefix_cons, true_and]
            split
            · exact pref x y hy
            exact hy
      · intro x hx
        cases x with
        | nil => rfl
        | cons c x =>
          have ne : r ≠ [] := fun h => hx (h.symm ▸ List.nil_prefix)
          have eq := same ne
          by_cases e : c = a
          · have out : ¬r.drop 1 <+: x := by
              cases r with
              | nil => exact (ne rfl).elim
              | cons d r =>
                exact fun h => hx (List.cons_prefix_cons.mpr
                  ⟨(List.cons_prefix_cons.mp rp).1.trans e.symm, h⟩)
            simp [g, fixed x out, eq]
          simp [g, ne, e, ← eq]

private theorem cut_swap {f : Word → Word} (inv : Function.Involutive f)
    (pref : ∀ x y, x <+: y → f x <+: f y) (p x : Word) :
    cut p (f x) = cut (f p) x := by
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [cut, inv x] using pref _ _ h
  simpa only [cut, inv p] using pref _ _ h

/-- An involutive prefix symmetry carries the whole game, including erasures. -/
theorem wins_swap {v : Word → ℕ} {f : Word → Word}
    (inv : Function.Involutive f) (pref : ∀ x y, x <+: y → f x <+: f y)
    (weights : ∀ x, w (f x) = v x) : Wins cut k u w ↔ Wins cut k u v := by
  have cover (q : Word) (x : Word) := cut_swap inv pref q x
  constructor
  · exact simulate f inv.injective.injOn (fun x => (weights x).ge)
      fun q => ⟨f q, id, fun x _ => cover q x⟩
  exact simulate f inv.injective.injOn (fun x => by rw [← weights, inv x])
    fun q => ⟨f q, id, fun x _ => cover q x⟩

/-- A single representative per depth inside a uniform block suffices.
The same involution works for both replies, with no change to the erasure budget. -/
theorem equivalent {r p q : Word} (support : ∀ x, 0 < w x → x.length = n)
    (uniform : ∀ x y : Word, x.length = n → y.length = n → r <+: x → r <+: y → w x = w y)
    (rp : r <+: p) (rq : r <+: q) (len : p.length = q.length) (b : Prop) :
    Wins cut k u (update cut w p b) ↔ Wins cut k u (update cut w q b) := by
  obtain ⟨f, inv, size, pref, fixed, move⟩ := swap rp rq len
  have same (x : Word) : w (f x) = w x := by
    by_cases inside : r <+: x
    · by_cases hx : x.length = n
      · apply uniform _ _ ((size x).trans hx) hx _ inside
        by_contra out
        exact out ((inv x).symm.trans (fixed (f x) out) ▸ inside)
      have zero (y : Word) (hy : y.length ≠ n) : w y = 0 :=
        Nat.eq_zero_of_not_pos fun h => hy (support y h)
      rw [zero x hx, zero (f x) (by rwa [size])]
    rw [fixed x inside]
  apply wins_swap inv pref
  intro x
  rw [update, update, same, cut_swap inv pref, move]

/-- A winning move can separate two live candidates. If the chosen cut is
constant on the live set, one reply leaves the state unchanged. The strategy
for that reply also works after either answer to a live singleton query. -/
theorem nonconstant (support : ∀ x, 0 < w x → x.length = n)
    (live : ¬ Done w) (win : Wins cut (k+1) u w) :
    ∃ p : Word, 0 < p.length ∧ p.length ≤ n ∧
      (∃ x, 0 < w x ∧ p <+: x) ∧ (∃ y, 0 < w y ∧ ¬p <+: y) ∧
      (0 < u → Wins cut k (u-1) w) ∧ ∀ b, Wins cut k u (update cut w p b) := by
  obtain ⟨q, erase, more⟩ := Or.resolve_left win live
  suffices split : ∃ p x y : Word, 0 < w x ∧ 0 < w y ∧ p <+: x ∧ ¬p <+: y ∧
      ∀ b, Wins cut k u (update cut w p b) by
    obtain ⟨p, x, y, hx, hy, hit, miss, next⟩ := split
    have ne : p ≠ [] := fun e => miss (e.symm ▸ List.nil_prefix)
    exact ⟨p, List.length_pos_iff.mpr ne, hit.length_le.trans_eq (support x hx),
      ⟨x, hx, hit⟩, ⟨y, hy, miss⟩, erase, next⟩
  by_cases both : ∃ x y, 0 < w x ∧ 0 < w y ∧ cut q x ∧ ¬cut q y
  · obtain ⟨x, y, hx, hy, yes, no⟩ := both
    exact ⟨q, x, y, hx, hy, yes, no, more⟩
  have pair : ∃ x y, 0 < w x ∧ 0 < w y ∧ x ≠ y := by
    by_contra none
    exact live fun x hx y hy => by_contra fun h => none ⟨x, y, hx, hy, h⟩
  obtain ⟨x, y, hx, hy, ne⟩ := pair
  have same : Wins cut k u w := by
    apply (more (cut q x)).weaken
    intro z
    by_cases hz : 0 < w z
    · have agree : cut q z = cut q x := by
        apply propext
        exact ⟨fun yes => by_contra fun no => both ⟨z, x, hz, hx, yes, no⟩,
          fun yes => by_contra fun no => both ⟨x, z, hx, hz, yes, no⟩⟩
      rw [update, if_pos agree]
    exact (Nat.le_of_not_gt hz).trans (Nat.zero_le _)
  exact ⟨x, x, y, hx, hy, List.prefix_rfl,
    fun h => ne (h.eq_of_length ((support x hx).trans (support y hy).symm)),
    fun b => same.weaken (update_le x b)⟩

end Max.HarmonicLiftOrbit
