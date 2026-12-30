import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentAxis
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentIsolation

/-! # A one-dimensional interpolation count without a straight-line hypothesis

The tested sample lies in a small normalized box. Its coordinates reduce
to one coordinate in the moment operator norm. If m tests are insufficient,
then the weighted sum of the m-th powers of the axial radii, divided by
the individual absolute relative determinants, must exceed 2^−22. A common
derivative cutoff gives a linear count in the remaining precision.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRank

open BranchFlatMoment HeightMomentAxis HeightMomentIsolation Electrostatics LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {R : ℝ} {j : Fin 3}
  {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem weighted (live : ∃ i, q i ≠ 0) (box : UnitBox v) (fit : Fit v j)
    (pos : 0 < R) (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (tiny : ∀ a i, 64*R ≤ dist (point c R v a) (p i))
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c R v i)|)
    (budget : 2^22 * (∑ i, |v i j|^m * b i) ≤ 1) :
    Fintype.card ι ≤ m := by
  have one : Function.Injective v := fun i k eq => inj (by simp [point,eq])
  apply HeightMomentAxis.rank one box fit
  intro u M hm hM
  have atom (a : ι) : |u a| ≤ b a * (2^21*M) := by
    have weight := large a
    have nonneg : 0 ≤ b a :=
      (pos_of_mul_pos_left (zero_lt_one.trans_le weight) (abs_nonneg _)).le
    have h := isolate live box pos inj roots a (tiny a) hm hM
    refine (le_mul_of_one_le_right (abs_nonneg (u a)) weight).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h nonneg
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg (abs_nonneg _) m)).trans ?_
  simp only [← mul_assoc, ← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRank
