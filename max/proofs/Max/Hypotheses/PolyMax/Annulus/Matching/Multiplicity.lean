import Max.Hypotheses.PolyMax.Annulus.Matching.Edges
import Max.Hypotheses.PolyMax.Annulus.Matching.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Unit edges counted with multiplicity

Several labels may have the same pattern. At each edge, count the smaller
endpoint multiplicity. Equivalently, sum the unweighted edge counts over
all positive multiplicity levels.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset

set_option autoImplicit false

variable {n k C : ℕ} {R : Set (Set (Fin n))}

/-- Number of labels from `S` with a prescribed sample pattern. -/
def mass (S : Finset (Fin n)) (p : Fin n → Finset (Fin k)) (u : Finset (Fin k)) :=
  (S.filter fun i => p i = u).card

/-- Unit edges in one direction counted with the smaller endpoint multiplicity. -/
def edgeMass (S : Finset (Fin n)) (p : Fin n → Finset (Fin k)) (j : Fin k) :=
  ∑ u : Finset (Fin k) with j ∈ u, min (mass S p u) (mass S p (u.erase j))

private def layer (S : Finset (Fin n)) (p : Fin n → Finset (Fin k)) (t : ℕ) :=
  univ.filter fun u => t < mass S p u

private theorem count_layers {x m : ℕ} (hx : x ≤ m) :
    (∑ t ∈ range m, if t < x then 1 else 0) = x := by
  rw [← card_filter]
  have eq : (range m).filter (· < x) = range x := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le hx
  rw [eq, card_range]

private theorem layer_size (S : Finset (Fin n)) (p : Fin n → Finset (Fin k)) :
    ∑ t ∈ range S.card, (layer S p t).card = S.card := by
  simp_rw [layer, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ u, mass S p u := sum_congr rfl fun u _ => count_layers (card_filter_le _ _)
    _ = _ := by
      simp_rw [mass, card_filter]
      rw [sum_comm]
      simp

private theorem layer_edges (S : Finset (Fin n)) (p : Fin n → Finset (Fin k)) (j : Fin k) :
    ∑ t ∈ range S.card, (edges (layer S p t) j).card = edgeMass S p j := by
  have eq (t : ℕ) : edges (layer S p t) j =
      (univ.filter fun u : Finset (Fin k) => j ∈ u).filter fun u =>
        t < min (mass S p u) (mass S p (u.erase j)) := by
    ext u
    simp only [mem_edges, layer, mem_filter, mem_univ, true_and, lt_min_iff, and_left_comm]
  simp_rw [eq, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ =>
    count_layers ((min_le_left _ _).trans (card_filter_le _ _))

/-- The VC edge bound for a multiset of sample patterns. -/
theorem Cubic.sum_edgeMass (h : Cubic R C) (S : Finset (Fin n))
    (s : Fin k → Set (Fin n)) (allowed : ∀ j, s j ∈ R) :
    ∑ j, edgeMass S (pattern s) j ≤ dimension C * S.card := by
  let p := pattern s
  have sub (t : ℕ) : layer S p t ⊆ univ.image p := by
    intro u hu
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hu).2)
    exact mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩
  simp_rw [← layer_edges]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range S.card, dimension C * (layer S p t).card :=
      sum_le_sum fun t _ => sum_edges_le fun _ sh =>
        h.pattern_dimension s allowed (sh.mono_left (sub t))
    _ = _ := by rw [← mul_sum, layer_size]

variable {S T : Finset (Fin n)} {p : Fin n → Finset (Fin k)}
  {x y : Fin n} {j : Fin k}

private theorem mass_mono (sub : S ⊆ T) (p : Fin n → Finset (Fin k)) (u : Finset (Fin k)) :
    mass S p u ≤ mass T p u :=
  card_le_card (filter_subset_filter _ sub)

theorem edgeMass_mono (sub : S ⊆ T) (p : Fin n → Finset (Fin k)) (j : Fin k) :
    edgeMass S p j ≤ edgeMass T p j :=
  sum_le_sum fun _ _ => min_le_min (mass_mono sub p _) (mass_mono sub p _)

private theorem mass_grows (sub : S ⊆ T) (p : Fin n → Finset (Fin k))
    (hx : x ∈ T) (out : x ∉ S) : mass S p (p x) + 1 ≤ mass T p (p x) :=
  card_lt_card (ssubset_iff_of_subset (filter_subset_filter _ sub) |>.mpr
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩, fun h => out (mem_filter.mp h).1⟩)

/-- Adding two labels with patterns differing only at `j` contributes at
least one additional match in that coordinate. -/
theorem edgeMass_grow (sub : S ⊆ T) (hx : x ∈ T) (hy : y ∈ T) (ox : x ∉ S) (oy : y ∉ S)
    (hi : j ∈ p x) (he : (p x).erase j = p y) :
    edgeMass S p j + 1 ≤ edgeMass T p j := by
  have hx' := mass_grows sub p hx ox
  have hy' := mass_grows sub p hy oy
  apply Nat.succ_le_iff.mpr
  refine sum_lt_sum (fun _ _ => min_le_min (mass_mono sub p _) (mass_mono sub p _))
    ⟨p x, mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
  rw [he]
  exact lt_min ((min_le_left _ _).trans_lt hx') ((min_le_right _ _).trans_lt hy')

end Max.Hypotheses.PolyMax.Annulus.Matching
