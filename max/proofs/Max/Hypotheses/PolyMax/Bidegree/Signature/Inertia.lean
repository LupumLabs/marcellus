import Max.Hypotheses.PolyMax.Bidegree.Signature.Index

/-! # Signed discrepancy from the two indices -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι : Type} {D : ι → Degree} {F : Point α β → ι → ℝ}
  {cost total d : Degree} {K : Kernel α β} {k m : ℕ} {a b : G.Weight}


theorem Diagonal.discrepancy [Finite α] [Finite β]
    {J : Type} [Fintype J] {x : J → Point α β} (s : Diagonal G F K m)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (red : Spans D F d k) (le : d ≤ h) (bound : PairBound cost total K)
    (split : ∀ a b : Degree, a+b+cost ≤ total → a ≤ d ∨ b ≤ d)
    (large : (1,1) ≤ h) (rows : ∀ i, D i ≤ h) (fits : total ≤ h)
    (inj : Function.Injective x) (exactly : ∀ z, F z = 0 ↔ z ∈ range x) :
    |∑ i, if 0 < K (x i) (x i) then (1:ℝ) else -1| ≤ 2*k-m := by
  classical
  let P := fun i => 0 < K (x i) (x i)
  let A := Finset.univ.filter P
  let B := Finset.univ.filter fun i => ¬P i
  have plus := s.index deg red le bound split large rows fits inj exactly A
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have nbound : PairBound cost total (-K) := by simpa using bound.smul (-1)
  have minus := s.neg.index deg red le nbound split large rows fits inj exactly B (by
    intro i hi
    have hn : ¬P i := (Finset.mem_filter.mp hi).2
    have ne := s.nz _ (G.solution deg rows ((exactly _).mpr (mem_range_self i)))
    rw [G.pair_atom bound fits,Complex.ofReal_ne_zero] at ne
    exact neg_pos.mpr ((le_of_not_gt hn).lt_of_ne ne))
  have count : A.card + B.card = Fintype.card J :=
    (Finset.card_filter_add_card_filter_not P).trans Finset.card_univ
  have sum : (∑ i, if 0 < K (x i) (x i) then (1:ℝ) else -1) =
      (A.card:ℝ) - B.card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    change (∑ i ∈ A, if P i then (1:ℝ) else -1) + (∑ i ∈ B, if P i then (1:ℝ) else -1) = _
    rw [Finset.sum_congr (s₂ := A) (g := fun _ => (1:ℝ)) rfl
          (fun _ hi => if_pos (Finset.mem_filter.mp hi).2),
        Finset.sum_congr (s₂ := B) (g := fun _ => (-1:ℝ)) rfl
          (fun _ hi => if_neg (Finset.mem_filter.mp hi).2)]
    simp [sub_eq_add_neg]
  rw [sum,abs_le]
  have ub : (m:ℝ) + 2*A.card ≤ Fintype.card J + 2*(k:ℝ) := by exact_mod_cast plus
  have lb : (m:ℝ) + 2*B.card ≤ Fintype.card J + 2*(k:ℝ) := by exact_mod_cast minus
  have total : (A.card:ℝ) + B.card = Fintype.card J := by exact_mod_cast count
  constructor <;> linarith only [ub,lb,total]

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
