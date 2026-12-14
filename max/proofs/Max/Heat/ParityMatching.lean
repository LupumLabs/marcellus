import Max.Heat.BatchedProbes
import Mathlib.Data.Nat.Find

/-!
# Simultaneous matchings for compatible splits

Pair leaves inside the smallest clusters holding at least two leaves.
The same pairing minimizes the number of separated pairs for every probe.
Two probes realizing all four outcomes are the only obstruction.
Otherwise, complementing some probes makes the family laminar.
-/

namespace Max.ParityProbes

open BatchedProbes
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {s : Set A} {a : Finset A}

/-- On the candidate set, intersecting positive regions are nested. -/
def Laminar (ask : Q → A → Prop) (s : Set A) : Prop :=
  ∀ p q, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    ask p x → ask p y → ask q x → ask q z → ¬ask p z → ask q y

theorem Laminar.mono {t : Set A} (h : Laminar ask s) (sub : t ⊆ s) : Laminar ask t :=
  fun p q x hx y hy z hz => h p q x (sub hx) y (sub hy) z (sub hz)

/-- A tree need not use all its candidates. The leaves it does use carry
a laminar family. -/
theorem tree_leaves {n : ℕ} (tree : Tree ask n s) :
    ∃ f : Finset A, (f : Set A) ⊆ s ∧ f.card = 2^n ∧ Laminar ask ↑f := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := tree
    refine ⟨{x}, by simpa, by simp, ?_⟩
    simp [Laminar]
    exact fun _ _ _ hq _ => hq
  | succ n ih =>
    obtain ⟨l, r, ls, rs, dis, tl, tr, cross⟩ := tree
    obtain ⟨u, ul, cu, lu⟩ := ih tl
    obtain ⟨v, vr, cv, lv⟩ := ih tr
    have sep : Disjoint u v := Finset.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp dis (ul hu) (vr hv)
    refine ⟨u ∪ v, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset (ul.trans ls) (vr.trans rs)
    · rw [Finset.card_union_of_disjoint sep, cu, cv, Nat.pow_succ, Nat.mul_two]
    rw [Finset.coe_union]
    intro p q x hx y hy z hz px py qx qz pz
    have sub := Set.union_subset_union ul vr
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · rcases hz with hz | hz
        · exact lu p q x hx y hy z hz px py qx qz pz
        exact cross q ⟨x, ul hx, qx⟩ ⟨z, vr hz, qz⟩ y (.inl (ul hy))
      exact (pz (cross p ⟨x, ul hx, px⟩ ⟨y, vr hy, py⟩ z (sub hz))).elim
    rcases hy with hy | hy
    · exact (pz (cross p ⟨y, ul hy, py⟩ ⟨x, vr hx, px⟩ z (sub hz))).elim
    rcases hz with hz | hz
    · exact cross q ⟨z, ul hz, qz⟩ ⟨x, vr hx, qx⟩ y (.inr (vr hy))
    exact lv p q x hx y hy z hz px py qx qz pz

/-- One bit for the entire pool, before any faults. -/
def parity (ask : Q → A → Prop) (q : Q) (a : Finset A) : Prop :=
  (a.filter (ask q)).card % 2 = 1

/-- Unordered pairs are recorded in an arbitrary order and orientation. -/
inductive Pairs : Finset A → List (A × A) → Prop
  | nil : Pairs ∅ []
  | cons {x y : A} {a : Finset A} {m : List (A × A)} :
      x ≠ y → x ∉ a → y ∉ a → Pairs a m → Pairs (insert x (insert y a)) ((x, y) :: m)

noncomputable def crossings (ask : Q → A → Prop) (q : Q) : List (A × A) → ℕ
  | [] => 0
  | (x, y) :: m => (if ask q x ≠ ask q y then 1 else 0) + crossings ask q m

private theorem insert_hits (p : A → Prop) {x : A} (hx : x ∉ a) :
    ((insert x a).filter p).card = (if p x then 1 else 0) + (a.filter p).card := by
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1), Nat.add_comm]
  exact (Nat.zero_add _).symm

theorem Pairs.mod_two {m : List (A × A)} (h : Pairs a m) (ask : Q → A → Prop) (q : Q) :
    crossings ask q m % 2 = (a.filter (ask q)).card % 2 := by
  induction h with
  | nil => simp [crossings]
  | @cons x y a m ne hx hy _ ih =>
    rw [crossings, insert_hits _ (show x ∉ insert y a by simp [ne, hx]), insert_hits _ hy]
    by_cases px : ask q x <;> by_cases py : ask q y <;> simp [px, py] <;> omega

/-- Choose two leaves in a smallest positive region containing at least two.
A probe separating them can contain no other remaining leaf. -/
theorem isolated (lam : Laminar ask ↑a) (size : 1 < a.card) :
    ∃ x ∈ a, ∃ y ∈ a, x ≠ y ∧ ∀ q, ask q x ≠ ask q y →
      ∀ z ∈ a, z ≠ x → z ≠ y → ¬ask q z := by
  let hits := fun p => a.filter (ask p)
  have all (x y : A) (hx : x ∈ a) (hy : y ∈ a)
      (base : (∃ q, 1 < (hits q).card) → ∃ p, ask p x ∧ ask p y ∧
        ∀ q, 1 < (hits q).card → (hits p).card ≤ (hits q).card) :
      ∀ q, ask q x → ¬ask q y → ∀ z ∈ a, z ≠ x → ¬ask q z := by
    intro q qx qy z hz zx qz
    have two : 1 < (hits q).card := Finset.one_lt_card.mpr
      ⟨z, Finset.mem_filter.mpr ⟨hz, qz⟩, x, Finset.mem_filter.mpr ⟨hx, qx⟩, zx⟩
    obtain ⟨p, px, py, small⟩ := base ⟨q, two⟩
    have sub : hits q ⊆ hits p := by
      intro w hw
      obtain ⟨ha, qw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨ha, lam q p x hx w ha y hy qx qw px py qy⟩
    have eq := Finset.eq_of_subset_of_card_le sub (small q two)
    exact qy (Finset.mem_filter.mp (show y ∈ hits q from eq.symm ▸ Finset.mem_filter.mpr ⟨hy, py⟩)).2
  have pair : ∃ x ∈ a, ∃ y ∈ a, x ≠ y ∧
      ((∃ q, 1 < (hits q).card) → ∃ p, ask p x ∧ ask p y ∧
        ∀ q, 1 < (hits q).card → (hits p).card ≤ (hits q).card) := by
    by_cases some : ∃ q, 1 < (hits q).card
    · have ex : ∃ n, ∃ q, 1 < (hits q).card ∧ (hits q).card = n := by
        obtain ⟨q, h⟩ := some
        exact ⟨_, q, h, rfl⟩
      obtain ⟨p, hp, eq⟩ := Nat.find_spec ex
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp hp
      obtain ⟨xa, px⟩ := Finset.mem_filter.mp hx
      obtain ⟨ya, py⟩ := Finset.mem_filter.mp hy
      exact ⟨x, xa, y, ya, ne, fun _ => ⟨p, px, py, fun q h =>
        eq.le.trans (Nat.find_min' ex ⟨q, h, rfl⟩)⟩⟩
    obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp size
    exact ⟨x, hx, y, hy, ne, fun h => (some h).elim⟩
  obtain ⟨x, hx, y, hy, ne, best⟩ := pair
  refine ⟨x, hx, y, hy, ne, ?_⟩
  intro q diff z hz zx zy
  by_cases qx : ask q x
  · exact all x y hx hy best q qx (by simpa [qx] using diff) z hz zx
  exact all y x hy hx (fun h => (best h).imp fun _ hb => ⟨hb.2.1, hb.1, hb.2.2⟩)
    q (by simpa [qx] using diff) qx z hz zy

/-- A single pairing attains the parity lower bound at every probe,
even if infinitely many probes are available. -/
theorem simultaneous (lam : Laminar ask ↑a) (even : a.card % 2 = 0) :
    ∃ m, Pairs a m ∧ ∀ q, crossings ask q m = (a.filter (ask q)).card % 2 := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases zero : a.card = 0
    · rw [Finset.card_eq_zero.mp zero]
      exact ⟨[], .nil, by simp [crossings]⟩
    obtain ⟨x, hx, y, hy, ne, iso⟩ := isolated lam (by omega)
    have ym : y ∈ a.erase x := Finset.mem_erase.mpr ⟨ne.symm, hy⟩
    let r := (a.erase x).erase y
    have sub : r ⊂ a := (Finset.erase_ssubset ym).trans (Finset.erase_ssubset hx)
    have size : r.card % 2 = 0 := by
      unfold r
      rw [Finset.card_erase_of_mem ym, Finset.card_erase_of_mem hx]
      omega
    obtain ⟨m, h, exacts⟩ := ih r sub (lam.mono (Finset.coe_subset.mpr sub.1)) size
    have pairs : Pairs a ((x, y) :: m) := by
      have eq : insert x (insert y r) = a := by
        unfold r
        rw [Finset.insert_erase ym, Finset.insert_erase hx]
      rw [← eq]
      exact .cons ne (by simp [r]) (by simp [r]) h
    refine ⟨_, pairs, fun q => ?_⟩
    rw [← pairs.mod_two ask q, crossings, exacts]
    split
    · rename_i diff
      have none : r.filter (ask q) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hr, qz⟩ := Finset.mem_filter.mp hz
        obtain ⟨zy, hz⟩ := Finset.mem_erase.mp hr
        obtain ⟨zx, ha⟩ := Finset.mem_erase.mp hz
        exact iso q diff z ha zx zy qz
      rw [none]
      simp
    omega

/-- Two probe splits are compatible when one of the four intersections is empty. -/
def Compatible (ask : Q → A → Prop) (s : Set A) : Prop :=
  ∀ p q, ∀ w ∈ s, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    ¬ask p w → ¬ask q w → ask p x → ask q x → ask p y → ¬ask q y → ¬ask p z → ¬ask q z

theorem Laminar.compatible (lam : Laminar ask s) : Compatible ask s := by
  intro p q _ _ x hx y hy z hz _ _ px qx py qy pz qz
  exact qy (lam p q x hx y hy z hz px py qx qz pz)

private def orient (ask : Q → A → Prop) (o : A) (q : Q) (x : A) :=
  ask q x ≠ ask q o

/-- Orient all splits away from one candidate. -/
private theorem rooted (ok : Compatible ask s) {o : A} (ho : o ∈ s) :
    Laminar (orient ask o) s := by
  intro p q x hx y hy z hz px py qx qz pz
  by_contra qy
  by_cases hp : ask p o <;> by_cases hq : ask q o <;>
    simp [orient, hp, hq] at px py qx qz pz qy
  · exact ok p q x hx o ho z hz y hy px qx hp hq pz qz py qy
  · exact ok p q y hy z hz o ho x hx py qy pz qz hp hq px qx
  · exact ok p q z hz y hy x hx o ho pz qz py qy px qx hp hq
  exact ok p q o ho x hx y hy z hz hp hq px qx py qy pz qz

private theorem orient_ne (ask : Q → A → Prop) (o : A) (p : Q) (x y : A) :
    orient ask o p x ≠ orient ask o p y ↔ ask p x ≠ ask p y := by
  by_cases hp : ask p o <;> simp [orient, hp, eq_iff_iff]
  tauto

private theorem orient_crossings (ask : Q → A → Prop) (o : A) (p : Q) (m : List (A × A)) :
    crossings (orient ask o) p m = crossings ask p m := by
  induction m with
  | nil => rfl
  | cons xy m ih => simp only [crossings, orient_ne, ih]

/-- Each finite even set admits one pairing optimal for every probe. -/
def Matches (ask : Q → A → Prop) (s : Set A) : Prop :=
  ∀ a : Finset A, (a : Set A) ⊆ s → a.card % 2 = 0 →
    ∃ m, Pairs a m ∧ ∀ p, crossings ask p m = (a.filter (ask p)).card % 2

theorem Compatible.matches (ok : Compatible ask s) : Matches ask s := by
  intro a sub even
  rcases a.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨[], .nil, by simp [crossings]⟩
  obtain ⟨m, pair, eq⟩ := simultaneous ((rooted ok (sub ho)).mono sub) even
  refine ⟨m, pair, fun p => ?_⟩
  rw [← pair.mod_two, ← orient_crossings ask o, eq, Nat.mod_mod]

private theorem matched_pair {m : List (A × A)} (pair : Pairs a m) (ne : a.Nonempty)
    (p q : Q) (hp : crossings ask p m = 0) (hq : crossings ask q m = 0) :
    ∃ x ∈ a, ∃ y ∈ a, x ≠ y ∧ ask p x = ask p y ∧ ask q x = ask q y := by
  cases pair with
  | nil => simp at ne
  | @cons x y _ _ diff _ _ _ =>
    refine ⟨x, by simp, y, by simp, diff, ?_, ?_⟩
    · by_contra h; simp [crossings, h] at hp
    by_contra h; simp [crossings, h] at hq

/-- Testing even sets of size four already forces compatibility. -/
theorem matches_iff : Matches ask s ↔ Compatible ask s := by
  refine ⟨fun matchings => ?_, Compatible.matches⟩
  intro p q w hw x hx y hy z hz pw qw px qx py qy pz qz
  have wx : w ≠ x := by grind
  have wy : w ≠ y := by grind
  have wz : w ≠ z := by grind
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  let a : Finset A := {w,x,y,z}
  have sub : (a : Set A) ⊆ s := by
    intro i hi
    simp [a] at hi
    grind
  obtain ⟨m, pair, eq⟩ := matchings a sub (by simp [a, wx, wy, wz, xy, xz, yz])
  have hp : crossings ask p m = 0 := by
    rw [eq]
    simp [a, Finset.filter_insert, Finset.filter_singleton, px, py, pz, pw, xy]
  have hq : crossings ask q m = 0 := by
    rw [eq]
    simp [a, Finset.filter_insert, Finset.filter_singleton, qx, qy, qz, qw, xz]
  obtain ⟨u, hu, v, hv, ne, ep, eq⟩ := matched_pair pair (by simp [a]) p q hp hq
  simp only [a, Finset.mem_insert, Finset.mem_singleton] at hu hv
  grind

end Max.ParityProbes
