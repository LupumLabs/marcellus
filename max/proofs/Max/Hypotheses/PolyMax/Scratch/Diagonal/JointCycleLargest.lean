import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleAccount

/-! # Choose any largest family returning at the prescribed precision

The choice only maximizes the number of returning edges. It can
be made once for all retained subsets, with the same uniform bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleLargest

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority
open JointCycleEnds JointCyclePairing JointCycleCover JointCycleAccount Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j}

def Largest (M : Matching r d) (L : ℕ) (G : Finset (Plus p q i j)) :=
  Closed M L G ∧ ∀ F, Closed M L F → F.card ≤ G.card

theorem exists_largest (M : Matching r d) (L : ℕ) : ∃ G, Largest M L G := by
  let A := (univ : Finset (Plus p q i j)).powerset.filter (Closed M L)
  have zero : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    Equiv.refl _,fun a => (notMem_empty _ a.property).elim⟩
  obtain ⟨G,h,le⟩ := A.exists_max_image card ⟨∅,zero⟩
  exact ⟨G,(mem_filter.mp h).2,fun F hf =>
    le F (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hf⟩)⟩

theorem exceptions (H a : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} {M : Matching r d}
      {G}, Largest M (H*(m+1)^a) G → (univ \ G).card ≤ K*(m+1)^(8+6*a) := by
  obtain ⟨K,h⟩ := precision H a
  refine ⟨K,?_⟩
  intro m _ p q i j r d M G ok
  obtain ⟨F,perm,pay,_⟩ := h M
  rw [card_sdiff_of_subset (subset_univ _)] at pay ⊢
  exact (Nat.sub_le_sub_left (ok.2 F perm) _).trans pay

theorem price (H a : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j} {M : Matching r d}
      {G}, Largest M (H*(m+1)^a) G → ∀ T, JointMixedPacking.count p q i j T ≤
        (returned r d T G).card + K*(m+1)^(8+6*a) := by
  obtain ⟨K,h⟩ := exceptions H a
  refine ⟨K,?_⟩
  intro m _ p q i j r d M G ok T
  rw [cardinality r d]
  exact (fee r d T G).trans (Nat.add_le_add_left (h ok) _)

theorem combine {A B K d n v w M : ℕ} (hn : 0 < n) (b : n*v ≤ A*M+B*n^d)
    (low : w ≤ K*n^50) :
    n*(v+w) ≤ A*M + (B+K)*n^(max d 51) := by
  have small := Nat.mul_le_mul_left n low
  rw [mul_left_comm,← pow_succ',show (50:ℕ)+1 = 51 by decide] at small
  rw [mul_add,add_mul,← add_assoc]
  exact Nat.add_le_add (b.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left ..))) _))
    (small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right ..))))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleLargest
