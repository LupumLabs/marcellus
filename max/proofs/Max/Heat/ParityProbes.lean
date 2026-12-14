import Max.Heat.ParityMatching
import Max.Heat.RobustProbes
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parity readings on compatible splits

The distance between two parity transcripts is a minimum matching cost
on the symmetric difference, with singleton transcript distances as costs.
-/

namespace Max.ParityProbes

open RobustProbes
open scoped Classical symmDiff

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {s : Set A} {a b : Finset A} {k d : ℕ}

/-- The Hamming distance of two singleton transcripts. -/
noncomputable def dist (ask : Q → A → Prop) (q : Fin k → Q) (x y : A) : ℕ :=
  (Finset.univ.filter fun i => ask (q i) x ≠ ask (q i) y).card

noncomputable def cost (ask : Q → A → Prop) (q : Fin k → Q) (m : List (A × A)) : ℕ :=
  (m.map fun p => dist ask q p.1 p.2).sum

private theorem cost_eq (ask : Q → A → Prop) (q : Fin k → Q) (m : List (A × A)) :
    cost ask q m = ∑ i, crossings ask (q i) m := by
  induction m with
  | nil => simp [cost, crossings]
  | cons p m ih =>
    rw [cost, List.map_cons, List.sum_cons, dist, Finset.card_filter]
    simp only [crossings, Finset.sum_add_distrib, ← ih]
    rfl

private theorem diff_size (a b : Finset A) :
    (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have sep : Disjoint (a \ b) (b \ a) :=
    Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint sep]
  have l := Finset.card_sdiff_add_card_inter a b
  have r := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm] at r
  omega

theorem changed (ask : Q → A → Prop) (q : Q) (a b : Finset A) :
    parity ask q a ≠ parity ask q b ↔ parity ask q (a ∆ b) := by
  have eq : (a ∆ b).filter (ask q) = (a.filter (ask q)) ∆ (b.filter (ask q)) := by
    ext
    simp only [Finset.symmDiff_def, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold parity
  rw [eq, ne_eq, eq_iff_iff]
  have h := diff_size (a.filter (ask q)) (b.filter (ask q))
  omega

theorem diff_subset (ha : (a : Set A) ⊆ s) (hb : (b : Set A) ⊆ s) :
    (↑(a ∆ b) : Set A) ⊆ s := by
  rw [Finset.symmDiff_def, Finset.coe_union]
  exact Set.union_subset ((Finset.coe_subset.mpr Finset.sdiff_subset).trans ha)
    ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hb)

/-- The pooled distance is the minimum cost of matching changed leaves. -/
theorem minimum_cost (ok : Compatible ask s) (ha : (a : Set A) ⊆ s) (hb : (b : Set A) ⊆ s)
    (same : a.card % 2 = b.card % 2) (q : Fin k → Q) :
    ∃ m, Pairs (a ∆ b) m ∧ cost ask q m = dist (parity ask) q a b ∧
      ∀ l, Pairs (a ∆ b) l → cost ask q m ≤ cost ask q l := by
  have even : (a ∆ b).card % 2 = 0 := by have := diff_size a b; omega
  obtain ⟨m, pairs, exacts⟩ := ok.matches _ (diff_subset ha hb) even
  refine ⟨m, pairs, ?_, ?_⟩
  · rw [cost_eq, dist, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [exacts, if_congr (changed ask (q i) a b) rfl rfl]
    unfold parity
    split <;> omega
  intro l hl
  rw [cost_eq, cost_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [exacts, ← hl.mod_two ask (q i)]
  exact Nat.mod_le _ _

variable {q : Fin k → Q}

private theorem distance_iff : Distance ask q s d ↔
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ dist ask q x y := by
  constructor
  · intro h x hx y hy ne
    obtain ⟨f, size, sep⟩ := h x hx y hy ne
    exact size.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, sep i hi⟩)
  exact fun h x hx y hy ne => ⟨_, h x hx y hy ne, fun _ hi => (Finset.mem_filter.mp hi).2⟩

private theorem Pairs.charge {m : List (A × A)} (h : Pairs a m)
    (sub : (a : Set A) ⊆ s) (hd : Distance ask q s d) :
    a.card / 2 * d ≤ cost ask q m := by
  induction h with
  | nil => simp
  | @cons x y a m ne hx hy _ ih =>
    have xmem : x ∈ insert x (insert y a) := by simp
    have ymem : y ∈ insert x (insert y a) := by simp
    have sep := distance_iff.mp hd x (sub xmem) y (sub ymem) ne
    have rest := ih (fun z hz => sub (by simp [show z ∈ a from hz]))
    rw [Finset.card_insert_of_notMem (by simp [ne, hx]), Finset.card_insert_of_notMem hy,
      show (a.card + 1 + 1) / 2 = 1 + a.card / 2 by omega, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add sep rest

/-- Every two changed members cost another full singleton distance. -/
theorem stability (ok : Compatible ask s) (ha : (a : Set A) ⊆ s) (hb : (b : Set A) ⊆ s)
    (same : a.card % 2 = b.card % 2) (hd : Distance ask q s d) :
    (a ∆ b).card / 2 * d ≤ dist (parity ask) q a b := by
  obtain ⟨m, h, eq, _⟩ := minimum_cost ok ha hb same q
  rw [← eq]
  exact h.charge (diff_subset ha hb) hd

theorem parity_pair {x y : A} (ne : x ≠ y) (p : Q) :
    parity ask p {x,y} ↔ ask p x ≠ ask p y := by
  rw [parity]
  by_cases px : ask p x <;> by_cases py : ask p y <;>
    simp [Finset.filter_insert, Finset.filter_singleton, px, py, ne]

/-- All pool sizes in the family have the same parity. Every exchange
of two candidates is witnessed somewhere in the family. -/
theorem distance_equiv (ok : Compatible ask s) {f : Set (Finset A)}
    (valid : ∀ a ∈ f, (a : Set A) ⊆ s)
    (same : ∀ a ∈ f, ∀ b ∈ f, a.card % 2 = b.card % 2)
    (rich : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ a ∈ f, ∃ b ∈ f, a ∆ b = {x,y}) :
    Distance (parity ask) q f d ↔ Distance ask q s d := by
  constructor
  · intro h x hx y hy ne
    obtain ⟨a, ha, b, hb, eq⟩ := rich x hx y hy ne
    have diff : a ≠ b := fun e => by simpa [e] using eq.symm
    obtain ⟨g, size, sep⟩ := h a ha b hb diff
    exact ⟨g, size, fun i hi => (parity_pair ne (q i)).mp (eq ▸ (changed _ _ _ _).mp (sep i hi))⟩
  intro h
  apply distance_iff.mpr
  intro a ha b hb ne
  have pos : 0 < (a ∆ b).card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt Finset.symmDiff_eq_empty.mp ne))
  have eq := same a ha b hb
  have large : 1 ≤ (a ∆ b).card / 2 := by have := diff_size a b; omega
  exact (Nat.le_mul_of_pos_left d large).trans
    (stability ok (valid a ha) (valid b hb) eq h)

/-- Either known parity allows all single exchanges. -/
def pools (s : Set A) (r : Fin 2) : Set (Finset A) :=
  {a | (a : Set A) ⊆ s ∧ a.card % 2 = r.val}

theorem pools_iff (ok : Compatible ask s) (r : Fin 2) :
    Distance (parity ask) q (pools s r) d ↔ Distance ask q s d := by
  apply distance_equiv ok (fun _ h => h.1) (fun _ ha _ hb => ha.2.trans hb.2.symm)
  intro x hx y hy ne
  by_cases zero : r.val = 0
  · refine ⟨{x,y}, ⟨?_, by simp [ne, zero]⟩, ∅, ⟨by simp, by simp [zero]⟩, by simp⟩
    simpa using Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have one : r.val = 1 := by omega
  refine ⟨{x}, ⟨by simpa, by simp [one]⟩, {y}, ⟨by simpa, by simp [one]⟩, ?_⟩
  ext z
  simp only [Finset.symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_insert]
  grind

/-- Singleton guarantees transfer on every candidate restriction exactly
for compatible splits. Two noiseless readings detect any obstruction. -/
theorem transfer_iff :
    (∀ t ⊆ s, ∀ (k u e : ℕ) (q : Fin k → Q) (r : Fin 2),
      Corrects (parity ask) q (pools t r) u e ↔ Corrects ask q t u e) ↔ Compatible ask s := by
  constructor
  · intro transfer p q w hw x hx y hy z hz pw qw px qx py qy pz qz
    let t : Set A := {w,x,y,z}
    have sub : t ⊆ s := by
      intro i hi
      simp [t] at hi
      grind
    let batch : Fin 2 → Q := fun i => if i = 0 then p else q
    have sep : Distance ask batch t 1 := by
      intro i hi j hj ne
      by_cases h : ask p i = ask p j
      · refine ⟨{1}, by simp, ?_⟩
        simp [t] at hi hj
        simp [batch]
        grind
      exact ⟨{0}, by simp, by simpa [batch] using h⟩
    have pooled := corrects_iff.mp ((transfer t sub 2 0 0 batch 0).mpr (corrects_iff.mpr sep))
    have wx : w ≠ x := by grind
    have yz : y ≠ z := by grind
    have left : ({w,x} : Finset A) ∈ pools t 0 :=
      ⟨by intro i hi; simp [t]; simp at hi; grind, by simp [wx]⟩
    have right : ({y,z} : Finset A) ∈ pools t 0 :=
      ⟨by intro i hi; simp [t]; simp at hi; grind, by simp [yz]⟩
    have diff : ({w,x} : Finset A) ≠ {y,z} := by
      intro he
      have mem : w ∈ ({y,z} : Finset A) := he ▸ (by simp : w ∈ ({w,x} : Finset A))
      simp at mem
      grind
    obtain ⟨f, size, hit⟩ := pooled _ left _ right diff
    obtain ⟨i, hi⟩ := Finset.card_pos.mp size
    apply hit i hi
    by_cases hi : i = 0 <;> simp [batch, hi, parity, Finset.filter_insert, Finset.filter_singleton,
      pw, qw, px, qx, py, qy, pz, qz]
  intro ok t sub k u e q r
  have ht : Compatible ask t := fun p q w hw x hx y hy z hz =>
    ok p q w (sub hw) x (sub hx) y (sub hy) z (sub hz)
  rw [corrects_iff, corrects_iff, pools_iff ht]

def fixed (a : Finset A) (m : ℕ) : Set (Finset A) := {b | b ⊆ a ∧ b.card = m}

theorem fixed_extreme {m u t : ℕ} (edge : m = 0 ∨ m = a.card) :
    Corrects (parity ask) q (fixed a m) u t := by
  intro e _ y b hb c hc
  obtain ⟨⟨ba, sizeB⟩, _⟩ := hb
  obtain ⟨⟨ca, sizeC⟩, _⟩ := hc
  rcases edge with rfl | rfl
  · rw [Finset.card_eq_zero.mp sizeB, Finset.card_eq_zero.mp sizeC]
  rw [Finset.eq_of_subset_of_card_le ba sizeB.ge, Finset.eq_of_subset_of_card_le ca sizeC.ge]

/-- Every nontrivial prescribed pool size gives the same distance criterion. -/
theorem fixed_iff (ok : Compatible ask ↑a) {m : ℕ} (pos : 0 < m) (small : m < a.card) :
    Distance (parity ask) q (fixed a m) d ↔ Distance ask q ↑a d := by
  apply distance_equiv ok (fun _ h => Finset.coe_subset.mpr h.1)
    (fun _ ha _ hb => by rw [ha.2, hb.2])
  intro x hx y hy ne
  have ym : y ∈ a.erase x := Finset.mem_erase.mpr ⟨ne.symm, hy⟩
  obtain ⟨b, sub, size⟩ := Finset.exists_subset_card_eq
    (show m - 1 ≤ ((a.erase x).erase y).card by
      rw [Finset.card_erase_of_mem ym, Finset.card_erase_of_mem hx]
      omega)
  have ba : b ⊆ a := sub.trans ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
  have xb : x ∉ b := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (sub h)).2).1 rfl
  have yb : y ∉ b := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
  refine ⟨insert x b, ⟨Finset.insert_subset hx ba, ?_⟩,
    insert y b, ⟨Finset.insert_subset hy ba, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem xb, size, Nat.sub_add_cancel pos]
  · rw [Finset.card_insert_of_notMem yb, size, Nat.sub_add_cancel pos]
  ext z
  simp only [Finset.symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_insert]
  grind

end Max.ParityProbes
