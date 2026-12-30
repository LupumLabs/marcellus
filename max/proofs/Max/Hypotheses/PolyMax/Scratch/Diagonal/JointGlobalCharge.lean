import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalNested
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSectionPrice

/-! # What the initial minority term of K261 already costs

Each nonsingleton fibre lies in one of the original initial cells.
After discarding cells with small minority, the other cells still
account for half the original population up to the precision cost
and the actual number of deleted roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCharge

open Electrostatics JointGlobalPartition JointGlobalMinority JointGlobalNested
open JointMixedStationary JointMixedRepeat JointMixedConfinement JointMixedSectionPrice
open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n l a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Finset Space} {U : Set Space}

theorem inside (active : ∃ i, q i ≠ 0) (L : ℕ) :
    fiber T (label p q L) U ⊆ inCell T U := by
  intro x hx
  obtain ⟨ht,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ht,own active _ _⟩

theorem spatial (h : Inventory p q S) (sub : T ⊆ S) (l : ℕ) :
    smaller p q T (label p q (bits n l)) ≤
      ∑ U ∈ cells p q T l, Index.minorityCount p q (inCell T U) := by
  let f := label p q (bits n l)
  calc
    _ ≤ ∑ U ∈ cells p q T l, Index.minorityCount p q (fiber T f U) := by
      refine sum_le_sum_of_ne_zero ?_
      intro U hu nz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      by_cases yes : x ∈ small p q (bits n l)
      · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,yes⟩,by simp [label,yes]⟩
      have le : (fiber T f (f x)).card ≤ 1 := by
        have one : f x = {x} := by simp [f,label,yes]
        refine card_le_one.mpr fun y hy z hz => ?_
        have atx : ∀ w ∈ fiber T f (f x), w = x := by
          intro w hw
          have hit : w ∈ f x := (mem_filter.mp (inside h.live _ hw)).2
          rwa [one,Set.mem_singleton_iff] at hit
        exact (atx y hy).trans (atx z hz).symm
      have parts := Index.card_partition (fiber T f (f x)) fun _ hw =>
        h.regular _ (sub (mem_filter.mp hw).1)
      exfalso
      apply nz
      change Index.minorityCount p q (fiber T f (f x)) = 0
      unfold Index.minorityCount
      omega
    _ ≤ _ := by
      refine sum_le_sum fun U _ => ?_
      exact min_le_min (card_le_card (filter_subset_filter _ (inside h.live _)))
        (card_le_card (filter_subset_filter _ (inside h.live _)))

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (a l : ℕ) :
    ∑ U ∈ cells p q T l, Index.minorityCount p q (inCell T U) ≤
      charge p q T a l + (cells p q T l).card * n^(JointMixedScaleBudget.order a - 3*l) := by
  let b := n^(JointMixedScaleBudget.order a - 3*l)
  let f := fun U => Index.minorityCount p q (inCell T U)
  let P := fun U => b < f U
  rw [← sum_filter_add_sum_filter_not _ P f]
  refine Nat.add_le_add_left ?_ _
  exact (sum_le_card_nsmul _ f b (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)).trans
    (Nat.mul_le_mul_right b (card_filter_le ..))

theorem omitted {K : ℕ} (sz : (cells p q T l).card ≤ K * n * (bits n l+1)^3)
    (le : 3*l ≤ JointMixedScaleBudget.order a) :
    (cells p q T l).card * n^(JointMixedScaleBudget.order a - 3*l) ≤
      K * 87^3 * n^(JointMixedScaleBudget.order a+1) := by
  have one : 1 ≤ n^l := Nat.one_le_pow _ _ (NeZero.pos n)
  have size : (cells p q T l).card ≤ K*n*(87*n^l)^3 := by
    refine sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    unfold bits
    omega
  apply (Nat.mul_le_mul_right _ size).trans
  rw [show K*n*(87*n^l)^3 = K*87^3*n*n^(3*l) by ring, mul_assoc _ (n^(3*l)),
    ← pow_add, Nat.add_sub_of_le le, pow_succ]
  exact le_of_eq (by ring)

theorem large :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {S T : Finset Space}, Inventory p q S → T ⊆ S → ∀ a l : ℕ, l ≤ a →
      S.card ≤ 2*charge p q T a l + 2*(S \ T).card +
        cost n (finer (bits n l)) + K*n^(JointMixedScaleBudget.order a+1) := by
  obtain ⟨K,inv⟩ := JointMixedStationary.inventory
  refine ⟨2*(K*87^3),?_⟩
  intro n _ p q S T h sub a l le
  have lim : 3*l ≤ JointMixedScaleBudget.order a := by unfold JointMixedScaleBudget.order; omega
  have pay := omitted (p := p) (q := q) (T := T) (l := l) (inv (p := p) h.live _ _) lim
  have price := (spatial h sub l).trans ((split p q T a l).trans (Nat.add_le_add_left pay _))
  have rest := full h sub (same h (bits n l))
  rw [mul_assoc 2 (K*87^3)]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCharge
