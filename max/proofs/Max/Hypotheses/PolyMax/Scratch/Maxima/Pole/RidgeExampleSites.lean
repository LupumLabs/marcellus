import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleData
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeOverlap

/-! # Location and signs of the six-site example

The positive side is the left of the oriented line from the first to
the second negative site. Both candidates are on that side, as is the
pole with label 2. The three other positive sites are strictly opposite.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleSites

open Set Ridge RidgeBoxPlane RidgeFar RidgeExampleData
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Rotate the displacement between the two negative sites by a right angle. -/
def e : Space := pt (c 0 - c 1) (a 1 - a 0)

/-- The entire open side containing the two candidate maxima. -/
def U := side p 0 e

theorem inj : Function.Injective p := by
  have ax : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a]
  intro i j h
  exact ax (pt_eq.mp h).1

theorem q_left : q 0 < 0 := by
  have hw : wl 0 < 0 := by norm_num [wl, numerator, denom, pack]
  exact mul_neg_of_neg_of_pos hw (pow_pos (dist_pos.mpr (away_left _)) _)

theorem q_right : q 1 < 0 := by
  have hw : wl 1 < 0 := by norm_num [wl, numerator, denom, pack]
  exact mul_neg_of_neg_of_pos hw (pow_pos (dist_pos.mpr (away_left _)) _)

theorem positive (i : Fin 6) (hi : i ≠ 0) (hj : i ≠ 1) : 0 < q i := by
  have hw : 0 < wl i := by
    fin_cases i <;> first | exact False.elim (hi rfl) | exact False.elim (hj rfl) |
      norm_num [wl, numerator, denom, pack]
  exact mul_pos hw (pow_pos (dist_pos.mpr (away_left _)) _)

/-- The three remaining sources are strictly far. -/
theorem below (i : Fin 6) (hi : i ≠ 0) (hj : i ≠ 1) (hk : i ≠ 2) :
    ⟪e, p i - p 0⟫ < 0 := by
  rw [e, p, sites, sites, pt_sub, pt_inner]
  fin_cases i <;> first
    | exact False.elim (hi rfl)
    | exact False.elim (hj rfl)
    | exact False.elim (hk rfl)
    | norm_num [a, c]

/-- The exact one-near-site hypotheses of the pole problem. -/
theorem single : Single p q 0 1 2 normal e 0 := by
  refine ⟨⟨unit, fun _ => flat .., inj.ne (by decide), flat .., ?_, ?_⟩,
    inj, q_left, q_right, by decide, by decide, positive, ?_,
    fun j hi hj hk => (below j hi hj hk).le⟩
  · rw [e, p, sites, sites, pt_sub, pt_inner]
    ring
  · norm_num [e, pt_zero, a, c]
  · change 0 < ⟪e, p 2 - p 0⟫
    rw [e, p, sites, sites, pt_sub, pt_inner, show a 2 = -31163078117 / 28270034944 from rfl,
      show c 2 = 4957762425 / 7067508736 from rfl]
    norm_num [a, c]

/-- A working rectangle, embedded in the strict half-space. -/
theorem in_side {x y : ℝ} (hx : x ≤ 1 / 2) (hy : -(1 / 4) ≤ y) : pt x y ∈ U := by
  change 0 < ⟪e, pt x y - p 0⟫
  rw [e, p, sites, pt_sub, pt_inner]
  norm_num [a, c]
  linarith

theorem left_mem : left ∈ U := in_side (by norm_num [δ]) (by norm_num)
theorem right_mem : right ∈ U := in_side (by norm_num [δ]) (by norm_num)

/-- The example attains at least two maxima on the side with just one positive site. -/
theorem at_least_two : 2 ≤ {x ∈ U | Maximum p q normal 0 x}.encard := by
  have h : ({left, right} : Set Space) ⊆ {x ∈ U | Maximum p q normal 0 x} := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨left_mem, both.1⟩
    · exact ⟨right_mem, both.2⟩
  exact (encard_pair distinct).symm.trans_le (encard_mono h)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleSites
