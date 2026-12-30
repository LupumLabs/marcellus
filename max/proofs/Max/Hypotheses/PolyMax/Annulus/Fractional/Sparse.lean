import Max.Hypotheses.PolyMax.Annulus.Fractional.Path
import Max.Hypotheses.PolyMax.Annulus.Path

/-! # Truncating a path at a small set of deep distances -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Path

variable {m k : ℕ} {f : Fin m → ℝ} {b B : ℝ}

/-- One crossing budget for all levels of a scalar observable. -/
def Levels (f : Fin m → ℝ) (k : ℕ) : Prop :=
  ∀ t, crossings {i | f i ≤ t} ≤ k

private theorem empty_levels (k : ℕ) : crossings (∅ : Set (Fin m)) ≤ k := by
  simp [crossings]

theorem Levels.floor (h : Levels f k) (b : ℝ) : Levels (fun i => max b (f i)) k := by
  intro t
  by_cases le : b ≤ t
  · simpa [max_le_iff,le] using h t
  simpa [max_le_iff,le] using (empty_levels (m := m) k)

theorem Levels.shift (h : Levels f k) (b : ℝ) : Levels (fun i => b + f i) k := by
  intro t
  simpa only [← le_sub_iff_add_le'] using h (t-b)

theorem Levels.sum (h : Levels f k) (hb : 0 < b) (le : b ≤ B)
    (lo : ∀ i, b ≤ f i) (hi : ∀ i, f i ≤ B) :
    ∑ i, |Real.log (f (src i)) - Real.log (f (dst i))| ≤ (k:ℝ) * Real.log (B/b) :=
  log_change hb le lo hi h

/-- Each removed vertex is incident to at most two edges. -/
theorem except_three (s : Finset (Fin m)) (small : s.card ≤ 3)
    {F G : Fin (m-1) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (pos : ∀ i, 0 ≤ G i) (all : ∀ i, F i ≤ c)
    (away : ∀ i, src i ∉ s → dst i ∉ s → F i ≤ G i) :
    ∑ i, F i ≤ ∑ i, G i + 6*c := by
  let a := Finset.univ.filter (fun i => src i ∈ s)
  let b := Finset.univ.filter (fun i => dst i ∈ s)
  have ha : a.card ≤ s.card := by
    apply card_le_card_of_injOn src (fun _ h => (mem_filter.mp h).2)
    exact fun i _ j _ e => Fin.ext (congrArg (@Fin.val m) e)
  have hb : b.card ≤ s.card := by
    apply card_le_card_of_injOn dst (fun _ h => (mem_filter.mp h).2)
    exact fun i _ j _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have count : (a ∪ b).card ≤ 6 := (card_union_le a b).trans (by omega)
  have each (i) : F i ≤ G i + if i ∈ a ∪ b then c else 0 := by
    split_ifs with h
    · exact (all i).trans (le_add_of_nonneg_left (pos i))
    simp only [a,b,mem_union,mem_filter,mem_univ,true_and,not_or] at h
    exact (away i h.1 h.2).trans_eq (add_zero _).symm
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [sum_add_distrib,← sum_filter,show (Finset.univ.filter fun i => i ∈ a ∪ b) = a ∪ b
    by ext; simp,sum_const,nsmul_eq_mul]
  gcongr
  exact_mod_cast count

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
