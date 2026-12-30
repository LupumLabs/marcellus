import Max.Hypotheses.PolyMax.Meridian.Signs.Gap
import Max.Hypotheses.PolyMax.Meridian.Orders.Balance

/-! # A sign-change budget for off-axis equilibria

Every pair of consecutive charges of the same sign spends an odd
positive number of orders in its axial gap. Only sign changes remain
available for off-axis points and the order at infinity.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Orders

open Finset

set_option autoImplicit false

variable {n : ℕ} {a q : Fin (n+1) → ℝ}

theorem sum_gapOrder_le (S : Orders a q) (ha : StrictMono a) :
    ∑ i, S.gapOrder i ≤ ∑ z ∈ S.roots with z.im = 0, S.order z := by
  classical
  let T := fun i : Fin n =>
    S.roots.filter fun z => z.im = 0 ∧ z.re ∈ Set.Ioo (a i.castSucc) (a i.succ)
  have separate {i j : Fin n} {z : ℂ} (hi : z ∈ T i) (hj : z ∈ T j) : ¬i < j := by
    intro lt
    have le : i.succ ≤ j.castSucc := lt
    have a1 := (mem_filter.mp hi).2.2.2
    have a2 := (mem_filter.mp hj).2.2.1
    exact a1.not_ge ((ha.monotone le).trans a2.le)
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne (le_antisymm (le_of_not_gt (separate hj hi)) (le_of_not_gt (separate hi hj)))
  change ∑ i, ∑ z ∈ T i, S.order z ≤ _
  rw [← sum_biUnion dis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro z hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩

/-- Each circle contributes two spatial orders per unit of multiplicity.
Neutrality incurs the additional order at infinity on the left. -/
theorem off_axis_le_changes (S : Orders a q) (ha : StrictMono a) (nz : ∀ i, q i ≠ 0) :
    (∑ z ∈ S.roots with z.im ≠ 0, S.order z) + S.infinity ≤
      (univ.filter fun i : Fin n => q i.castSucc * q i.succ < 0).card := by
  let changes := fun i : Fin n => q i.castSucc * q i.succ < 0
  have cover (i : Fin n) : 1 ≤ (if changes i then 1 else 0) + S.gapOrder i := by
    split
    · omega
    · rename_i same
      have pos : S.gapOrder i ≠ 0 := by
        intro z
        apply same
        simpa only [z,pow_zero,mul_one] using S.gap_sign ha nz i
      omega
  have lower := sum_le_sum (s := univ) fun i _ => cover i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← sum_filter, sum_const, smul_eq_mul, mul_one] at lower
  have gap := S.sum_gapOrder_le ha
  have budget := S.balance ha.injective nz
  rw [← sum_filter_add_sum_filter_not S.roots (fun z => z.im = 0)] at budget
  refine Nat.le_of_add_le_add_right (le_trans ?_ lower)
  rw [add_comm, ← add_assoc]
  exact (Nat.add_le_add_right (Nat.add_le_add_right gap _) _).trans
    (Nat.le_of_eq (Nat.succ.inj budget))

end Max.Hypotheses.PolyMax.Meridian.Orders
