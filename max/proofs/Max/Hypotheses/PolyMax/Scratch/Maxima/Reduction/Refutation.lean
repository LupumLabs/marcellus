import Max.Hypotheses.PolyMax.Offplane.Split.Six
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Compensation

/-! # The first premise of P7 fails for four positive sites

Apply the direct library certificate, including both local maxima, to
the exact statement S1. The two sides each contain two positive sites.
The example does not establish that the total count exceeds four.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Refutation

open Challenge Statement Offplane.Split Offplane.Split.Check
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e x y : Space}

theorem frame (h : SplitPair p q k l v e x y) : Frame p k l v 0 e :=
  ⟨h.unit,h.level,h.inj.ne h.distinct,h.tangent,h.perpendicular,h.nonzero⟩

theorem signs (h : SplitPair p q k l v e x y) : TwoNegative q k l :=
  ⟨h.distinct,h.first,h.second,h.rest⟩

theorem counted {b : ℝ} (h : Peak.Maximum p q v b x) : x ∈ maxima p q v b :=
  ⟨h.crit,h.plane,h.down⟩

theorem analytic {b : ℝ} (h : Peak.Maximum p q v b x) :
    Local.NondegenerateMax p q v b x ∧ HasNondegenerateHessianAt (potential q p) x :=
  ⟨Local.nondegenerateMax_of_mem (counted h),h.regular⟩

theorem opposite (h : SplitPair p q k l v e x y) : ¬NoOpposite (maxima p q v 0) (p k) e :=
  fun a => a x (counted h.left) y (counted h.right) h.above h.below

/-- Unconditional negation of the original side-exclusion statement. -/
theorem not_s1 : ¬S1 :=
  fun a => opposite Six.counterexample
    (a Six.counterexample.inj (signs Six.counterexample) (frame Six.counterexample))

open Chart Derivatives Six

def P := sites site
def Q := charges strength
def E := transverse (site 0) (site 1)

theorem strict_sides :
    sources P Q (P 0) E = {2,5} ∧ sources P Q (P 0) (-E) = {3,4} := by
  have height (i : Fin 6) :
      ⟪E,P i - P 0⟫ = (Chart.side (site 0) (site 1) (site i) : ℝ) :=
    orientation _ _ _
  have h := signs counterexample
  have up (i : Fin 6) : i ∈ sources P Q (P 0) E ↔
      (i ≠ 0 ∧ i ≠ 1) ∧ 0 < Chart.side (site 0) (site 1) (site i) := by
    change (i ∈ positive Q ∧ 0 < ⟪E,P i - P 0⟫) ↔ _
    rw [height,Count.positive_iff (q := Q) h]
    norm_cast
  have dn (i : Fin 6) : i ∈ sources P Q (P 0) (-E) ↔
      (i ≠ 0 ∧ i ≠ 1) ∧ Chart.side (site 0) (site 1) (site i) < 0 := by
    change (i ∈ positive Q ∧ 0 < ⟪-E,P i - P 0⟫) ↔ _
    rw [inner_neg_left,neg_pos,height,Count.positive_iff (q := Q) h]
    norm_cast
  constructor
  · ext i
    rw [up]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    revert i
    decide +kernel
  ext i
  rw [dn]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  revert i
  decide +kernel

theorem counts :
    (positive Q).encard = 4 ∧ (sources P Q (P 0) E).encard = 2 ∧
      (sources P Q (P 0) (-E)).encard = 2 ∧ axial P Q (P 0) E = ∅ := by
  have total : (positive Q).encard = 4 :=
    Count.positive_count_eq (m := 4) (signs counterexample)
  have up : (sources P Q (P 0) E).encard = 2 := by
    rw [strict_sides.1,Set.encard_pair (by decide)]
  have dn : (sources P Q (P 0) (-E)).encard = 2 := by
    rw [strict_sides.2,Set.encard_pair (by decide)]
  refine ⟨total,up,dn,?_⟩
  rw [Count.source_count P Q (P 0) E,up,dn] at total
  apply Set.encard_eq_zero.mp
  apply (ENat.addLECancellable_of_ne_top (by decide : (2+2 : ℕ∞) ≠ ⊤)).inj.mp
  rw [total,add_zero]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Refutation
