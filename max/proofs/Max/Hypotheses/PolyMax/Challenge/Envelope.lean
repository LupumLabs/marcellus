import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail
import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Realization.Bounds
import Max.Hypotheses.PolyMax.Sheet.Parity

/-! # Unconditional bounds on the extremal count -/

namespace Max.Hypotheses.PolyMax.Challenge

set_option autoImplicit false

/-- Cubic examples and a cubic sign average. The upper bound still loses
a factor exponential in the number of sites for a single signing. -/
theorem window {n : ℕ} (hn : 0 < n) :
    (n-3)^3 ≤ 96 * maxCount n + 16*n ∧
    maxCount n ≤ 2^n * Sheet.degree n ^ 3 := by
  have tight : IsolatedBound maxCount :=
    (bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr fun _ _ => le_rfl)
  refine ⟨Realization.cubic_linear tight n,?_⟩
  suffices upper : IsolatedBound fun m => 2^m * Sheet.degree m ^ 3 from
    (bound_iff_maxCount _).mp ((bound_iff_isolated _).mpr upper) n hn
  intro m hm p q hp hq S sub
  have le := Set.ncard_le_ncard sub (isolated_equilibria_finite p q).1
  rw [Set.ncard_coe_finset] at le
  exact le.trans (Sheet.single hp ⟨0,hm⟩ (hq _))

/-- A regular maximizing certificate supplies at least the extremal count
of isolated equilibria. -/
theorem attained {n : ℕ} (hn : 0 < n) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      maxCount n ≤ (isolatedLocus p q).ncard := by
  obtain ⟨C,_,pos,_,_,size⟩ := maxCount_certified 0 hn
  have sub := le_isolated (equilibria (charges C) (sites C)) fun x hx =>
    ⟨hx,pos.regular x hx⟩
  have le := (Set.encard_mono sub).trans_eq
    (isolated_equilibria_finite (sites C) (charges C)).1.cast_ncard_eq.symm
  rw [size,ENat.coe_le_coe] at le
  exact ⟨sites C,charges C,pos.injective,pos.active,le⟩

/-- The two-block count removes the auxiliary roots at all n poles and
at infinity. It is valid for n = 1 as well. -/
theorem corrected_window {n : ℕ} (hn : 0 < n) :
    (n-3)^3 ≤ 96 * maxCount n + 16*n ∧
    16 * maxCount n ≤ 2^n * Sheet.cubic n := by
  obtain ⟨_,_,hp,hq,le⟩ := attained hn
  exact ⟨(window hn).1,(Nat.mul_le_mul_left 16 le).trans (Sheet.worst hn hp hq)⟩

/-- The parity cut includes the pole and infinity allowances on every
sheet in the class, even when only one sheet is of interest. -/
theorem parity_bound {n : ℕ} (hn : 0 < n) :
    maxCount n + 2^(n-2) * (n+1) ≤ Sheet.Parity.budget n := by
  obtain ⟨_,_,hp,hq,le⟩ := attained hn
  exact (Nat.add_le_add_right le _).trans (Sheet.Parity.single hn hp hq)

/-- Leading coefficient 9/32 after factoring out 2^n n³. Take the better
of this estimate and the corrected full count at each n. -/
theorem parity_window {n : ℕ} (hn : 0 < n) :
    (n-3)^3 ≤ 96 * maxCount n + 16*n ∧
    32 * maxCount n ≤ 2^n * min (2 * Sheet.cubic n) (Bidegree.Truncated.envelope n) := by
  have a := (corrected_window hn).2
  have b := Bidegree.Truncated.cut_le (n-1)
  rw [Nat.sub_add_cancel hn] at b
  refine ⟨(window hn).1,?_⟩
  rw [mul_min]
  refine le_min ?_ ?_
  · rw [mul_left_comm (2^n) 2]
    omega
  exact (Nat.mul_le_mul_left 32 ((Nat.le_add_right ..).trans (parity_bound hn))).trans b

/-- A sufficient crossover, without claiming the first improving site count. -/
theorem parity_improves {n : ℕ} (hn : 1226 ≤ n) :
    16 * Sheet.Parity.budget n < 2^n * Sheet.cubic n :=
  Bidegree.Truncated.cut_improves hn

end Max.Hypotheses.PolyMax.Challenge
