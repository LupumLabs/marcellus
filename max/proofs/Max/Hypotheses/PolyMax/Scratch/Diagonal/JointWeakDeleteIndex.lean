import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStable

/-! # Exact loss accounting in disjoint open regions

The signed degree transports the cardinality minus twice the
smaller orientation class. Both endpoints are globally regular.
Every old root inside a retained region enters the accounting,
including any roots outside the original selection.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIndex

open Electrostatics Challenge Index JointWeakDeleteRegion Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {P : Fin m → Space} {Q : Fin m → ℝ}
  {U : Set Space} {x : Space} {ι : Type*} [Fintype ι] {V : ι → Set Space}

def Regular (p : Fin n → Space) (q : Fin n → ℝ) :=
  ∀ x, Equilibrium p q x → Nondegenerate p q x

def all (p : Fin n → Space) (q : Fin n → ℝ) :=
  (isolated_equilibria_finite p q).1.toFinset

def part (p : Fin n → Space) (q : Fin n → ℝ) (U : Set Space) :=
  (all p q).filter fun x => x ∈ U

def minority (p : Fin n → Space) (q : Fin n → ℝ) (U : Set Space) :=
  minorityCount p q (part p q U)

theorem mem_all : x ∈ all p q ↔ x ∈ isolatedLocus p q :=
  Set.Finite.mem_toFinset _

theorem mem (r : Regular p q) : x ∈ part p q U ↔ x ∈ U ∧ Equilibrium p q x := by
  rw [part,mem_filter,mem_all]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h =>
    ⟨⟨h.2,(r x h.2).isolated.mono fun _ kill eq => kill eq.2⟩,h.1⟩⟩

theorem zeros (r : Regular p q) (h : Away p U) (x : Space) :
    x ∈ part p q U ↔ x ∈ U ∧ field p q x = 0 := by
  rw [mem r]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,h _ (subset_closure e.1),e.2⟩⟩

theorem regular (r : Regular p q) (U : Set Space) :
    ∀ x ∈ part p q U, Nondegenerate p q x :=
  fun x hx => r x ((mem r).mp hx).2

theorem preserve (a : Regular p q) (b : Regular P Q) (h : Region p q P Q U) :
    signed p q (part p q U) = signed P Q (part P Q U) :=
  degree h (zeros a h.before) (zeros b h.after) (regular a U) (regular b U)

theorem balance (a : Regular p q) (b : Regular P Q) (h : Region p q P Q U) :
    (part p q U).card + 2 * minority P Q U = (part P Q U).card + 2 * minority p q U := by
  have old := card_eq_minority_add_imbalance _ (regular a U)
  have new := card_eq_minority_add_imbalance _ (regular b U)
  have e := preserve a b h
  unfold signed at e
  rw [e] at old
  unfold minority
  exact_mod_cast (show ((part p q U).card : ℝ) + 2 * minorityCount P Q (part P Q U) =
    (part P Q U).card + 2 * (minorityCount p q (part p q U) : ℝ) by linarith)

theorem total (regions : ∀ i, Region p q P Q (V i))
    (a : Regular p q) (b : Regular P Q) :
    (∑ i, (part p q (V i)).card) + 2 * ∑ i, minority P Q (V i) =
    (∑ i, (part P Q (V i)).card) + 2 * ∑ i, minority p q (V i) := by
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => balance a b (regions i)

theorem cardinal (p : Fin n → Space) (q : Fin n → ℝ)
    (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∑ i, (part p q (V i)).card = (univ.biUnion fun i => part p q (V i)).card := by
  symm
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun y hi hj => Set.disjoint_left.mp (sep ne)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem price (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∑ i, (part p q (V i)).card ≤ maxCount n := by
  have sub : ↑(univ.biUnion fun i => part p q (V i)) ⊆ isolatedLocus p q := by
    intro y hy
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hy
    exact mem_all.mp (mem_filter.mp hit).1
  have h := (Set.encard_mono sub).trans (isolated_le_maxCount hp hq)
  rwa [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe,← cardinal p q sep] at h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIndex
