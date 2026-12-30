import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularPrice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetwork
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlicePrice

/-! # Remove the components with a regular observation before thinning

Test all four maximal minors. The cost is charged once per donor
and per requested positive capacity, independently of how many
times a component is observed.
Removing these components first lets subsequent sparsity tests
act on the population that still needs to be counted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedQuiet

open Electrostatics JointMixedNetwork JointMixedRegions JointMixedMinority JointMixedStar
open JointWeakDeleteGeneric JointWeakDeleteTips
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)}

def Flag (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (C : Block) :=
  JointMixedRegularPrice.Exposed p q i j m C ∨ JointMixedSlicePrice.Visible p q i j m C

def flagged (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (T : Finset Space) :=
  (mixed p q i j T).filter (Flag p q i j m)

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ m : ℕ, ∀ T : Finset Space,
      (flagged p q i j m T).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,f⟩ := JointMixedRegularPrice.count
  obtain ⟨L,g⟩ := JointMixedSlicePrice.count
  refine ⟨K+L,?_⟩
  intro n _ p q i j r d m T
  have sub : flagged p q i j m T ⊆ JointMixedRegularPrice.exposed p q i j m T ∪
      JointMixedSlicePrice.allSeen p q i j m T := by
    intro C hc
    obtain ⟨mix,yes|yes⟩ := Finset.mem_filter.mp hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mix,yes⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mix,yes⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add (f r d m T) (g r d m T)).trans_eq (by ring)))

def seen (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (I : Finset (Fin n)) (a : ℕ × ℕ) : Finset (Edge n) :=
  if 0 < a.2 then I.sigma fun i => flagged p q i j a.1 T else ∅

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (S : Finset (ℕ × ℕ)),
        (S.biUnion (seen p q j T I)).card ≤ I.card*(K*n) * ∑ a ∈ S, (a.1+1)^3*a.2 := by
  obtain ⟨K,pay⟩ := count
  refine ⟨K,?_⟩
  intro n _ p q j I r big hi T S
  rw [Finset.mul_sum]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro a _
  rw [seen]
  split
  · rename_i pos
    rw [Finset.card_sigma]
    have b (i) (h : i ∈ I) := pay r (show Directed q i j from
      ⟨(Finset.mem_erase.mp (hi h)).1,big i⟩) a.1 T
    refine (Finset.sum_le_sum b).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact (Nat.le_mul_of_pos_right _ pos).trans_eq (by ring)
  simp

theorem quiet {S : Finset (ℕ × ℕ)} {e : Edge n} (h : e.1 ∈ I)
    (g : e.2 ∈ mixed p q e.1 j T) (miss : e ∉ S.biUnion (seen p q j T I)) :
    ∀ a ∈ S, 0 < a.2 → ¬ Flag p q e.1 j a.1 e.2 := by
  intro a ha pos pass
  apply miss
  refine Finset.mem_biUnion.mpr ⟨a,ha,?_⟩
  rw [seen,if_pos pos]
  exact Finset.mem_sigma.mpr ⟨h,Finset.mem_filter.mpr ⟨g,pass⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedQuiet
