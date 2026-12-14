import Max.Heat.HarmonicLiftPools
import Max.Heat.PrefixDesign

/-!
# Prefix multiplicities and fixed batches of ladder probes

A design records every prefix once per occurrence. Its nearest leaf
minimizes the number of positive readings. A pair in opposite children
differs in exactly the sum of their positive readings below the split.
-/

namespace Max

open HarmonicLiftBatches HarmonicLiftRobust ParityProbes RobustProbes
open scoped Classical

set_option autoImplicit false

namespace PrefixDesign.Design

variable {n : ℕ}

/-- Prefixes tested by a design, retaining repetitions and forgetting order. -/
def prefixes : {n : ℕ} → Design n → Multiset Word
  | _, leaf w => Multiset.replicate w []
  | _, fork w l r => Multiset.replicate w [] +
      l.prefixes.map (false :: ·) + r.prefixes.map (true :: ·)

theorem card_prefixes (T : Design n) : T.prefixes.card = T.cost := by
  induction T <;> simp [prefixes, cost, *]

theorem length_le {T : Design n} {p : Word} (hp : p ∈ T.prefixes) : p.length ≤ n := by
  induction T generalizing p with
  | leaf w => simp only [prefixes, Multiset.mem_replicate] at hp; simp [hp.2]
  | fork w l r il ir =>
    simp only [prefixes, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map] at hp
    rcases hp with (⟨_, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · simp
    · exact Nat.succ_le_succ (il hp)
    exact Nat.succ_le_succ (ir hp)

private theorem count_root (w : ℕ) (l r : Design n) :
    (fork w l r).prefixes.count [] = w := by
  simp [prefixes]

private theorem count_left (w : ℕ) (l r : Design n) (p : Word) :
    (fork w l r).prefixes.count (false :: p) = l.prefixes.count p := by
  simp [prefixes, Multiset.count_replicate, Multiset.count_map_eq_count' _ _ List.cons_injective]

private theorem count_right (w : ℕ) (l r : Design n) (p : Word) :
    (fork w l r).prefixes.count (true :: p) = r.prefixes.count p := by
  simp [prefixes, Multiset.count_replicate, Multiset.count_map_eq_count' _ _ List.cons_injective]

theorem prefixes_injective : Function.Injective (prefixes (n := n)) := by
  intro T U eq
  induction T with
  | leaf w =>
    cases U with
    | leaf v => simpa [card_prefixes, cost] using congrArg Multiset.card eq
  | fork w l r il ir =>
    cases U with
    | fork v a b =>
      have root := Multiset.ext.mp eq []
      rw [count_root, count_root] at root
      have hl : l = a := il (Multiset.ext.mpr fun p => by
        simpa only [count_left] using Multiset.ext.mp eq (false :: p))
      have hr : r = b := ir (Multiset.ext.mpr fun p => by
        simpa only [count_right] using Multiset.ext.mp eq (true :: p))
      rw [root, hl, hr]

/-- Each occurrence is identified by the set of ladders on which it reads one. -/
def region (n : ℕ) (p : Word) : Set Word := {w | w.length = n ∧ w.take p.length = p}

def regions (T : Design n) : Multiset (Set Word) := T.prefixes.map (region n)

theorem region_nonempty {p : Word} (hp : p.length ≤ n) : (region n p).Nonempty :=
  ⟨p ++ List.replicate (n - p.length) false, by simp [Nat.add_sub_of_le hp], List.take_left⟩

private theorem region_unique {p q : Word} (hp : p.length ≤ n) (hq : q.length ≤ n)
    (h : region n p = region n q) : p = q := by
  induction n generalizing p q with
  | zero => simp at hp hq; rw [hp, hq]
  | succ n ih =>
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons b q =>
        have yes : ((!b) :: List.replicate n false) ∈ region (n+1) [] := by simp [region]
        rw [h] at yes
        simp [region] at yes
    | cons b p =>
      cases q with
      | nil =>
        have yes : ((!b) :: List.replicate n false) ∈ region (n+1) [] := by simp [region]
        rw [← h] at yes
        simp [region] at yes
      | cons c q =>
        obtain ⟨w, hw⟩ := region_nonempty hp
        have also := h ▸ hw
        cases w with
        | nil => simp [region] at hw
        | cons a w =>
          simp [region] at hw also
          have bc := hw.2.1.symm.trans also.2.1
          subst c
          congr 1
          refine ih (by simpa using hp) (by simpa using hq) ?_
          ext x
          simpa [region] using Set.ext_iff.mp h (b :: x)

theorem regions_injective : Function.Injective (regions (n := n)) := by
  intro T U h
  let recover (s : Set Word) := if hit : ∃ p, List.length p ≤ n ∧ region n p = s then
    hit.choose else []
  have inv (V : Design n) : V.regions.map recover = V.prefixes := by
    rw [regions, Multiset.map_map, ← Multiset.map_id V.prefixes]
    apply Multiset.map_congr (Multiset.map_id _)
    intro p hp
    have ex : ∃ q, List.length q ≤ n ∧ region n q = region n p := ⟨p, length_le hp, rfl⟩
    dsimp [recover]
    rw [dif_pos ex]
    exact region_unique ex.choose_spec.1 (length_le hp) ex.choose_spec.2
  exact prefixes_injective ((inv T).symm.trans ((congrArg (Multiset.map recover) h).trans (inv U)))

private def hits (T : Design n) (x : Word) :=
  T.prefixes.countP fun p => x.take p.length = p

private noncomputable def diff (T : Design n) (x y : Word) :=
  T.prefixes.countP fun p => (x.take p.length = p) ≠ (y.take p.length = p)

private theorem count_root_test (w : ℕ) (P : Word → Prop) [DecidablePred P] :
    (Multiset.replicate w []).countP P = if P [] then w else 0 := by
  induction w with
  | zero => simp
  | succ w ih => rw [Multiset.replicate_succ, Multiset.countP_cons, ih]; split <;> simp

private theorem hits_left (w : ℕ) (l r : Design n) (x : Word) :
    (fork w l r).hits (false :: x) = w + l.hits x := by
  simp [hits, prefixes, Multiset.countP_add, count_root_test, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

private theorem hits_right (w : ℕ) (l r : Design n) (x : Word) :
    (fork w l r).hits (true :: x) = w + r.hits x := by
  simp [hits, prefixes, Multiset.countP_add, count_root_test, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

private theorem diff_left (w : ℕ) (l r : Design n) (x y : Word) :
    (fork w l r).diff (false :: x) (false :: y) = l.diff x y := by
  simp [diff, prefixes, Multiset.countP_add, count_root_test, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

private theorem diff_right (w : ℕ) (l r : Design n) (x y : Word) :
    (fork w l r).diff (true :: x) (true :: y) = r.diff x y := by
  simp [diff, prefixes, Multiset.countP_add, count_root_test, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

private theorem diff_cross (w : ℕ) (l r : Design n) (x y : Word) :
    (fork w l r).diff (false :: x) (true :: y) = l.hits x + r.hits y := by
  simp [diff, hits, prefixes, Multiset.countP_add, count_root_test, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]

private theorem near_le (T : Design n) {x : Word} (hx : x.length = n) : T.near ≤ T.hits x := by
  induction T generalizing x with
  | leaf w => simp [near, hits, prefixes, count_root_test]
  | fork w l r il ir =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      rw [near]
      cases b
      · rw [hits_left]
        exact Nat.add_le_add_left ((min_le_left _ _).trans (il hx)) _
      rw [hits_right]
      exact Nat.add_le_add_left ((min_le_right _ _).trans (ir hx)) _

private theorem nearest (T : Design n) : ∃ x : Word, x.length = n ∧ T.hits x = T.near := by
  induction T with
  | leaf w => exact ⟨[], rfl, by simp [hits, near, prefixes, count_root_test]⟩
  | fork w l r il ir =>
    rcases le_total l.near r.near with h | h
    · obtain ⟨x, hx, e⟩ := il
      exact ⟨false :: x, by simp [hx], by rw [hits_left, near, min_eq_left h, e]⟩
    obtain ⟨x, hx, e⟩ := ir
    exact ⟨true :: x, by simp [hx], by rw [hits_right, near, min_eq_right h, e]⟩

private theorem separated_iff (T : Design n) (d : ℕ) :
    T.Separated d ↔ ∀ x : Word, x.length = n → ∀ y : Word, y.length = n →
      x ≠ y → d ≤ T.diff x y := by
  induction T with
  | leaf w => simp [Separated]
  | fork w l r il ir =>
    rw [Separated, il, ir]
    constructor
    · rintro ⟨hl, hr, cross⟩ (_ | ⟨b, x⟩) hx (_ | ⟨c, y⟩) hy ne
      all_goals simp only [List.length_nil, List.length_cons, Nat.succ.injEq,
        Nat.zero_ne_add_one] at hx hy
      cases b <;> cases c
      · rw [diff_left]
        exact hl x hx y hy (fun h => ne (h ▸ rfl))
      · rw [diff_cross]
        exact cross.trans (Nat.add_le_add (l.near_le hx) (r.near_le hy))
      · have symm {m : ℕ} (V : Design m) (a b : Word) : V.diff a b = V.diff b a :=
          Multiset.countP_congr rfl fun _ _ => propext ne_comm
        rw [symm, diff_cross]
        exact cross.trans (Nat.add_le_add (l.near_le hy) (r.near_le hx))
      rw [diff_right]
      exact hr x hx y hy (fun h => ne (h ▸ rfl))
    intro h
    refine ⟨fun x hx y hy ne => ?_, fun x hx y hy ne => ?_, ?_⟩
    · rw [← diff_left w l r]
      exact h _ (by simp [hx]) _ (by simp [hy]) (by simp [ne])
    · rw [← diff_right w l r]
      exact h _ (by simp [hx]) _ (by simp [hy]) (by simp [ne])
    obtain ⟨x, hx, ex⟩ := l.nearest
    obtain ⟨y, hy, ey⟩ := r.nearest
    rw [← ex, ← ey, ← diff_cross w l r]
    exact h _ (by simp [hx]) _ (by simp [hy]) (by simp)

end PrefixDesign.Design

namespace HarmonicLiftDesign

open PrefixDesign PrefixDesign.Design

variable {Q : Type*} {ask : Q → Word → Prop} {n k : ℕ} {T : Design n} {q : Fin k → Q}

def positive (ask : Q → Word → Prop) (n : ℕ) (p : Q) : Set Word :=
  {w | w.length = n ∧ ask p w}

/-- Forget order and physical implementation. A probe accepting no words
cannot distinguish pools, so discard those positions. -/
noncomputable def profile (ask : Q → Word → Prop) (q : Fin k → Q) (n : ℕ) :
    Multiset (Set Word) :=
  (Finset.univ.val.map (positive ask n ∘ q)).filter Set.Nonempty

def Realizes (ask : Q → Word → Prop) (q : Fin k → Q) (T : Design n) : Prop :=
  profile ask q n = T.regions

theorem Realizes.cost_le (h : Realizes ask q T) : T.cost ≤ k := by
  rw [← card_prefixes, ← Multiset.card_map (region n), ← regions, ← h]
  apply (Multiset.card_le_card (Multiset.filter_le ..)).trans
  simp

/-- The design has the full batch size exactly when no position is silent. -/
theorem Realizes.cost_eq_iff (h : Realizes ask q T) :
    T.cost = k ↔ ∀ i, (positive ask n (q i)).Nonempty := by
  let tests := Finset.univ.val.map (positive ask n ∘ q)
  have size : tests.card = k := by simp [tests]
  have eq : T.cost = tests.countP Set.Nonempty := by
    rw [Multiset.countP_eq_card_filter]
    change T.cost = (profile ask q n).card
    rw [h, regions, Multiset.card_map, card_prefixes]
  conv_lhs => rw [eq, ← size, Multiset.countP_eq_card]
  simp [tests]

private theorem enumerate (s : Multiset Word) (size : s.card = k) :
    ∃ p : Fin k → Word, Finset.univ.val.map p = s := by
  rw [← Multiset.length_toList] at size
  subst k
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

/-- One fixed probe per occurrence, including every repetition of the empty prefix. -/
theorem realize (sel : Selects ask n) (T : Design n) :
    ∃ q : Fin T.cost → Q, Realizes ask q T := by
  obtain ⟨p, hp⟩ := enumerate T.prefixes T.card_prefixes
  have valid (i) : (p i).length ≤ n := length_le (T := T) (by
    rw [← hp]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
  choose q test using fun i => sel (p i) (valid i)
  have eq : positive ask n ∘ q = region n ∘ p := by
    funext i
    ext w
    exact and_congr_right (test i w)
  refine ⟨q, ?_⟩
  rw [Realizes, profile, eq, ← Multiset.map_map, hp, regions]
  apply Multiset.filter_eq_self.mpr
  intro _ hs
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hs
  exact region_nonempty (length_le ha)

/-- Count positions satisfying a property that cannot hold for a silent probe. -/
private theorem count_iff (h : Realizes ask q T) (d : ℕ) (P : Set Word → Prop)
    (active : ∀ s, P s → s.Nonempty) :
    (∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, P (positive ask n (q i))) ↔
      d ≤ T.prefixes.countP (fun p => P (region n p)) := by
  have eq := congrArg (Multiset.countP P) h
  rw [profile, Multiset.countP_filter, Multiset.countP_map, regions, Multiset.countP_map] at eq
  simp only [Function.comp_apply, and_iff_left_of_imp (active _)] at eq
  rw [Multiset.countP_eq_card_filter, ← eq, ← Finset.filter_val]
  constructor
  · rintro ⟨f, le, hits⟩
    exact le.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hits i hi⟩)
  exact fun le => ⟨_, le, fun _ hi => (Finset.mem_filter.mp hi).2⟩

theorem Realizes.distance_iff (h : Realizes ask q T) (d : ℕ) :
    Distance ask q ↑(words n) d ↔ T.Separated d := by
  rw [Distance, words_eq, separated_iff]
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun y => forall_congr' fun hy => forall_congr' fun _ => ?_
  have active (s : Set Word) (ne : (x ∈ s) ≠ (y ∈ s)) : s.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty] at ne
    simp at ne
  simpa [positive, region, hx, hy, diff] using count_iff h d _ active

theorem Realizes.positive_iff (h : Realizes ask q T) (d : ℕ) :
    (∀ x ∈ words n, ∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, ask (q i) x) ↔
      d ≤ T.near := by
  have eq (x : Word) (hx : x.length = n) :
      (∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, ask (q i) x) ↔ d ≤ T.hits x := by
    simpa [positive, region, hx, hits] using
      count_iff h d (fun s => x ∈ s) (fun _ yes => ⟨x, yes⟩)
  constructor
  · intro all
    obtain ⟨x, hx, e⟩ := T.nearest
    rw [← e]
    exact (eq x hx).mp (all x (mem_words.mpr hx))
  exact fun le x hx => (eq x (mem_words.mp hx)).mpr (le.trans (T.near_le (mem_words.mp hx)))

/-- With known pool parity only the distances between leaves matter. -/
theorem Realizes.pools_iff (h : Realizes ask q T) (model : Represented ask n)
    (r : Fin 2) (u t : ℕ) :
    Corrects (parity ask) q (pools ↑(words n) r) u t ↔ T.Separated (u + 2*t + 1) := by
  rw [corrects_iff, ParityProbes.pools_iff (HarmonicLiftParity.laminar model).compatible,
    h.distance_iff]

/-- The empty pool also has to be far enough from the nearest singleton. -/
theorem Realizes.unrestricted_iff (h : Realizes ask q T) (model : Represented ask n)
    (u t : ℕ) :
    Corrects (parity ask) q (unrestricted (words n)) u t ↔
      T.Separated (u + 2*t + 1) ∧ u + 2*t + 1 ≤ T.near := by
  rw [corrects_iff, ParityProbes.unrestricted_iff (HarmonicLiftParity.laminar model),
    h.distance_iff, h.positive_iff]

end HarmonicLiftDesign
end Max
