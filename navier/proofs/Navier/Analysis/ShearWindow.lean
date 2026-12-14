import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# A single interval of advantage from three calibrated readings

Allow arbitrary nonnegative detector pairs, including a nonclosed set.
The same set must be used at every weight. Loss at one positive weight
bounds both detectors separately.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Set

set_option autoImplicit false
noncomputable section

variable {h : ℝ}

/-- A fixed set of attainable calibrated detector energy pairs, reweighted
without changing the competitors. -/
def weighted (P : Set (ℝ × ℝ)) (w : ℝ) : Set ℝ := (fun z => z.1 + w * z.2) '' P

def secondExcess (P : Set (ℝ × ℝ)) (h w : ℝ) : ℝ := sSup (weighted P w) - h ^ 4 * w

structure DetectorGap (P : Set (ℝ × ℝ)) (h μ : ℝ) : Prop where
  nonempty : P.Nonempty
  bounded : ∃ K, ∀ z ∈ P, z.1 ≤ K
  margin : 0 < μ
  second : ∀ z ∈ P, z.2 ∈ Icc (0 : ℝ) (h ^ 4 - μ)

variable {P : Set (ℝ × ℝ)} {μ u w : ℝ}

namespace DetectorGap

variable (g : DetectorGap P h μ)

include g

theorem bdd (w : ℝ) : BddAbove (weighted P w) := by
  obtain ⟨K, cap⟩ := g.bounded
  refine ⟨K + |w| * (h ^ 4 - μ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact add_le_add (cap _ hz) (mul_le_mul (le_abs_self _) (g.second z hz).2
    (g.second z hz).1 (abs_nonneg _))

/-- Both secant bounds hold even if neither supremum is attained. -/
theorem secant (le : u ≤ w) :
    (w - u) * μ ≤ secondExcess P h u - secondExcess P h w ∧
      secondExcess P h u - secondExcess P h w ≤ (w - u) * h ^ 4 := by
  have below (r : ℝ) (z : ℝ × ℝ) (hz : z ∈ P) : z.1 + r * z.2 ≤ sSup (weighted P r) :=
    le_csSup (g.bdd r) ⟨z, hz, rfl⟩
  have ne (r : ℝ) : (weighted P r).Nonempty := g.nonempty.image _
  have hi : sSup (weighted P w) ≤ sSup (weighted P u) + (w - u) * (h ^ 4 - μ) := by
    apply csSup_le (ne w)
    rintro _ ⟨z, hz, rfl⟩
    linarith only [below u z hz, mul_le_mul_of_nonneg_left (g.second z hz).2 (sub_nonneg.mpr le)]
  have lo : sSup (weighted P u) ≤ sSup (weighted P w) := by
    apply csSup_le (ne u)
    rintro _ ⟨z, hz, rfl⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right le (g.second z hz).1) _).trans
      (below w z hz)
  unfold secondExcess
  constructor <;> linarith only [hi, lo]

theorem strict : StrictAnti (secondExcess P h) := by
  intro u w lt
  exact sub_pos.mp ((mul_pos (sub_pos.mpr lt) g.margin).trans_le (g.secant lt.le).1)

theorem continuous : Continuous (secondExcess P h) := by
  have mono (u w : ℝ) (le : u ≤ w) :
      dist (secondExcess P h u) (secondExcess P h w) ≤ h ^ 4 * dist u w := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (g.strict.antitone le)),
      abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr le), mul_comm]
    exact (g.secant le).2
  apply LipschitzWith.continuous (K := ⟨h ^ 4, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u w
  rcases le_total u w with le | le
  · exact mono u w le
  · rw [dist_comm, dist_comm u]
    exact mono w u le

end DetectorGap

theorem DetectorGap.of_loss (ne : P.Nonempty) (energy : ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (pos : 0 < w) (bdd : BddAbove (weighted P w)) (loss : sSup (weighted P w) < h ^ 4 * w) :
    DetectorGap P h (h ^ 4 - sSup (weighted P w) / w) := by
  have cap (z : ℝ × ℝ) (hz : z ∈ P) : z.1 + w * z.2 ≤ sSup (weighted P w) :=
    le_csSup bdd ⟨z, hz, rfl⟩
  refine ⟨ne, ⟨sSup (weighted P w), fun z hz => ?_⟩, sub_pos.mpr ((div_lt_iff₀ pos).mpr loss),
    fun z hz => ⟨(energy z hz).2, ?_⟩⟩
  · exact (le_add_of_nonneg_right (mul_nonneg pos.le (energy z hz).2)).trans (cap z hz)
  · rw [sub_sub_cancel, le_div_iff₀ pos]
    linarith only [cap z hz, (energy z hz).1]

/-- A uniform first-channel deficit makes any nonnegative excess strictly
positive at every larger weight. The supremum need not be attained. -/
private theorem DetectorGap.rise (g : DetectorGap P h μ) {K : ℝ} (small : K < h ^ 4)
    (cap : ∀ z ∈ P, z.1 ≤ K) (pos : 0 ≤ u) (lt : u < w)
    (win : h ^ 4 ≤ sSup (weighted P u)) : h ^ 4 < sSup (weighted P w) := by
  by_contra! lose
  have bound : sSup (weighted P u) ≤ (u * h ^ 4 + (w - u) * K) / w := by
    apply csSup_le (g.nonempty.image _)
    rintro _ ⟨z, hz, rfl⟩
    have hi : z.1 + w * z.2 ≤ h ^ 4 := (le_csSup (g.bdd w) ⟨z, hz, rfl⟩).trans lose
    rw [le_div_iff₀ (pos.trans_lt lt)]
    linarith only [mul_le_mul_of_nonneg_left hi pos,
      mul_le_mul_of_nonneg_left (cap z hz) (sub_nonneg.mpr lt.le)]
  linarith only [(le_div_iff₀ (pos.trans_lt lt)).mp (win.trans bound),
    mul_lt_mul_of_pos_left small (sub_pos.mpr lt)]

/-- Signs at a, b, c determine the topology of the entire winning set. -/
theorem advantage_window {a b c : ℝ} (ne : P.Nonempty) (energy : ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hc : 1 < c) (bdd : BddAbove (weighted P c))
    (left : sSup (weighted P a) < h ^ 4) (middle : h ^ 4 < sSup (weighted P b))
    (right : sSup (weighted P c) < h ^ 4 * c) :
    ∃ l ∈ Ioo a b, ∃ r ∈ Ioo (1 : ℝ) c, ∀ w ≥ (0 : ℝ),
      (h ^ 4 * max 1 w < sSup (weighted P w) ↔ w ∈ Ioo l r) ∧
      (sSup (weighted P w) = h ^ 4 * max 1 w ↔ w = l ∨ w = r) := by
  have g := DetectorGap.of_loss ne energy (zero_lt_one.trans hc) bdd right
  have cont : Continuous (fun u => sSup (weighted P u)) := by
    have eq : (fun u => sSup (weighted P u)) = secondExcess P h + fun u => h ^ 4 * u := by
      ext u
      simp [secondExcess]
    rw [eq]
    exact g.continuous.add (by fun_prop)
  obtain ⟨l, hl, hit⟩ := intermediate_value_Ioo hab.le cont.continuousOn
    (show h ^ 4 ∈ Ioo _ _ from ⟨left, middle⟩)
  have cap (z : ℝ × ℝ) (hz : z ∈ P) : z.1 ≤ sSup (weighted P a) :=
    (le_add_of_nonneg_right (mul_nonneg ha (energy z hz).2)).trans
      (le_csSup (g.bdd a) ⟨z, hz, rfl⟩)
  have pos := ha.trans_lt hl.1
  have low := hl.2.trans_le hb
  have above (w : ℝ) (hw : l < w) := g.rise left cap pos.le hw hit.ge
  have one : 0 < secondExcess P h 1 := by
    rw [secondExcess, mul_one]
    exact sub_pos.mpr (above 1 low)
  obtain ⟨r, hr, zero⟩ := intermediate_value_Ioo' hc.le g.continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨sub_neg.mpr right, one⟩)
  refine ⟨l, hl, r, hr, ?_⟩
  intro w hw
  rcases le_total w 1 with le | le
  · have wr := le.trans_lt hr.1
    rw [max_eq_left le, mul_one, mem_Ioo, and_iff_left wr, or_iff_left wr.ne]
    rcases lt_trichotomy w l with lt | eq | lt
    · have lose : sSup (weighted P w) < h ^ 4 := by
        by_contra! win
        exact (g.rise left cap hw lt win).ne hit.symm
      simp [lose.ne, lose.not_gt, lt.ne, lt.not_gt]
    · subst w
      simp [hit]
    · simp [lt, lt.ne', (above w lt).ne', above w lt]
  · have lw := low.trans_le le
    rw [max_eq_right le, mem_Ioo, and_iff_right lw, or_iff_right lw.ne', ← sub_pos,
      ← sub_eq_zero]
    change (0 < secondExcess P h w ↔ _) ∧ (secondExcess P h w = 0 ↔ _)
    rw [← zero]
    exact ⟨g.strict.lt_iff_gt, g.strict.injective.eq_iff⟩

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.DetectorGap.secant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.DetectorGap.secant

/-- info: 'Navier.Shear.Nonlinear.Crossover.DetectorGap.of_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.DetectorGap.of_loss

/-- info: 'Navier.Shear.Nonlinear.Crossover.advantage_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.advantage_window
