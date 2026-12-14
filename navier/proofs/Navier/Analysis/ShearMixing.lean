import Navier.Analysis.ShearWindow
import Mathlib.Tactic.FieldSimp

/-!
# Pure second output and extinction of the first detector

The threshold is the least slope of a line supporting the attainable
energies at (0,V). A tie at the switch requires a second contact point.
No convexity, closedness or smooth envelope is assumed.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Set

set_option autoImplicit false
noncomputable section

variable {P : Set (ℝ × ℝ)} {V r w u K δ H : ℝ}

/-- A finite upper certificate. At zero second-channel deficit this
requires zero first energy, a case a quotient test would miss. -/
structure PureBound (P : Set (ℝ × ℝ)) (V K : ℝ) : Prop where
  pure : (0, V) ∈ P
  energy : ∀ z ∈ P, 0 ≤ z.1 ∧ z.2 ∈ Icc (0 : ℝ) V
  nonneg : 0 ≤ K
  cap : ∀ z ∈ P, z.1 ≤ K * (V - z.2)

structure MixingThreshold (P : Set (ℝ × ℝ)) (V r : ℝ) : Prop extends PureBound P V r where
  sharp : ∀ u ∈ Ico (0 : ℝ) r, ∃ z ∈ P, u * (V - z.2) < z.1

/-- Zero sets the convention for the single point (0,V). -/
def slopes (P : Set (ℝ × ℝ)) (V : ℝ) : Set ℝ :=
  insert 0 ((fun z => z.1 / (V - z.2)) '' {z ∈ P | z.2 < V})

namespace PureBound

variable (b : PureBound P V K)

include b

theorem bdd (w : ℝ) : BddAbove (weighted P w) := by
  refine ⟨(K + |w|) * V, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := (b.energy z hz).2
  rw [add_mul]
  exact add_le_add ((b.cap z hz).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ h.1) b.nonneg))
    (mul_le_mul (le_abs_self _) h.2 h.1 (abs_nonneg _))

theorem slope_cap : K ∈ upperBounds (slopes P V) := by
  rintro x (rfl | ⟨z, ⟨hz, lt⟩, rfl⟩)
  · exact b.nonneg
  exact (div_le_iff₀ (sub_pos.mpr lt)).mpr (b.cap z hz)

theorem threshold : MixingThreshold P V (sSup (slopes P V)) := by
  have lub := isLUB_csSup (s := slopes P V) ⟨0, Or.inl rfl⟩ ⟨K, b.slope_cap⟩
  refine ⟨⟨b.pure, b.energy, lub.1 (Or.inl rfl), ?_⟩, ?_⟩
  · intro z hz
    rcases (b.energy z hz).2.2.eq_or_lt with eq | lt
    · simpa [eq] using b.cap z hz
    exact (div_le_iff₀ (sub_pos.mpr lt)).mp (lub.1 (Or.inr ⟨z, ⟨hz, lt⟩, rfl⟩))
  · intro u hu
    by_contra! h
    apply hu.2.not_ge
    apply lub.2
    rintro x (rfl | ⟨z, ⟨hz, lt⟩, rfl⟩)
    · exact hu.1
    exact (div_le_iff₀ (sub_pos.mpr lt)).mpr (h z hz)

/-- A near winner above a certified slope has small measured leakage
and a small second-energy deficit, even when no maximum was computed. -/
theorem leakage {z : ℝ × ℝ} (hz : z ∈ P) (hw : K < w)
    (near : w * V - δ ≤ z.1 + w * z.2) :
    (w - K) * (V - z.2) ≤ δ ∧ (w - K) * z.1 ≤ K * δ := by
  have gap : (w - K) * (V - z.2) ≤ δ := by linarith only [near, b.cap z hz]
  exact ⟨gap, by linarith only [mul_le_mul_of_nonneg_left gap b.nonneg,
    mul_le_mul_of_nonneg_left (b.cap z hz) (sub_nonneg.mpr hw.le)]⟩

end PureBound

namespace MixingThreshold

variable (m : MixingThreshold P V r)

include m

theorem least (b : PureBound P V K) : r ≤ K := by
  by_contra! lt
  obtain ⟨z, hz, win⟩ := m.sharp K ⟨b.nonneg, lt⟩
  exact win.not_ge (b.cap z hz)

theorem switch (hw : 0 ≤ w) :
    (sSup (weighted P w) = w * V ↔ r ≤ w) ∧
    (w * V < sSup (weighted P w) ↔ w < r) := by
  have pure : w * V ∈ weighted P w := ⟨(0, V), m.pure, zero_add _⟩
  rcases lt_or_ge w r with lt | ge
  · obtain ⟨z, hz, win⟩ := m.sharp w ⟨hw, lt⟩
    have greater : w * V < sSup (weighted P w) :=
      lt_of_lt_of_le (show w * V < z.1 + w * z.2 by linarith only [win])
        (le_csSup (m.bdd w) ⟨z, hz, rfl⟩)
    simp [lt, lt.not_ge, greater, greater.ne']
  · have eq : sSup (weighted P w) = w * V := by
      refine (csSup_le ⟨_, pure⟩ ?_).antisymm (le_csSup (m.bdd w) pure)
      rintro _ ⟨z, hz, rfl⟩
      linarith only [m.cap z hz, mul_le_mul_of_nonneg_right ge
        (sub_nonneg.mpr (m.energy z hz).2.2)]
    simp [eq, ge, ge.not_gt]

theorem pure_above {z : ℝ × ℝ} (hz : z ∈ P) (hw : r < w)
    (win : w * V ≤ z.1 + w * z.2) : z = (0, V) := by
  have gap := m.leakage hz hw (δ := 0) (by simpa using win)
  have pos := sub_pos.mpr hw
  have h := m.energy z hz
  exact Prod.ext (h.1.antisymm' (le_of_not_gt fun hx =>
    (mul_pos pos hx).not_ge (by simpa using gap.2))) (h.2.2.antisymm
      (le_of_not_gt fun hy => (mul_pos pos (sub_pos.mpr hy)).not_ge gap.1))

theorem tie_iff {z : ℝ × ℝ} (hz : z ∈ P) (other : z ≠ (0, V)) :
    z.1 + r * z.2 = sSup (weighted P r) ↔ z.2 < V ∧ z.1 / (V - z.2) = r := by
  rw [(m.switch m.nonneg).1.mpr le_rfl]
  have lt : z.2 < V := by
    refine lt_of_le_of_ne (m.energy z hz).2.2 fun eq => other ?_
    exact Prod.ext ((show z.1 ≤ 0 by simpa [eq] using m.cap z hz).antisymm
      (m.energy z hz).1) eq
  rw [and_iff_right lt, div_eq_iff (sub_pos.mpr lt).ne']
  constructor <;> intro eq <;> linarith only [eq]

/-- A tie with linear theory at u > 1 forces a later switch if the
isolated second detector loses. The distance is controlled by H - V. -/
theorem separation (hu : 0 < u) (loss : V < H)
    (tie : sSup (weighted P u) = u * H) : u < r ∧ u * H ≤ r * V := by
  have lt := (m.switch hu.le).2.mp (tie ▸ mul_lt_mul_of_pos_left loss hu)
  refine ⟨lt, tie ▸ csSup_le (show (weighted P u).Nonempty from ⟨_, ⟨(0,V), m.pure, rfl⟩⟩) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  linarith only [m.cap z hz, mul_le_mul_of_nonneg_right lt.le (m.energy z hz).2.1]

end MixingThreshold

/-- Both observed energies stay positive between the upper advantage
boundary and the guaranteed lower bound on the mixing threshold. -/
theorem PureBound.mixed_below {z : ℝ × ℝ} (b : PureBound P V K)
    (hz : z ∈ P) (first : ∀ y ∈ P, y.1 ≤ H) (loss : V < H)
    (hu : 1 < u) (tie : sSup (weighted P u) = u * H) (later : u < w)
    (near : sSup (weighted P w) - δ ≤ z.1 + w * z.2)
    (small : δ < min (u * H - w * V) ((u - 1) * H)) :
    sSup (weighted P w) < w * H ∧ 0 < z.1 ∧ 0 < z.2 := by
  have ne (s : ℝ) : (weighted P s).Nonempty := ⟨_, ⟨(0,V), b.pure, rfl⟩⟩
  have lo : u * H ≤ sSup (weighted P w) := by
    rw [← tie]
    apply csSup_le (ne u)
    rintro _ ⟨y, hy, rfl⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right later.le (b.energy y hy).2.1) _).trans
      (le_csSup (b.bdd w) ⟨y, hy, rfl⟩)
  have hi : sSup (weighted P w) ≤ u * H + (w - u) * V := by
    apply csSup_le (ne w)
    rintro _ ⟨y, hy, rfl⟩
    have cap : y.1 + u * y.2 ≤ u * H := tie ▸ le_csSup (b.bdd u) ⟨y, hy, rfl⟩
    linarith only [cap, mul_le_mul_of_nonneg_left (b.energy y hy).2.2 (sub_nonneg.mpr later.le)]
  have wp := (zero_lt_one.trans hu).trans later
  obtain ⟨a, c⟩ := lt_min_iff.mp small
  refine ⟨by linarith only [hi, mul_lt_mul_of_pos_left loss (sub_pos.mpr later)], ?_, ?_⟩
  · linarith only [a, lo, near, mul_le_mul_of_nonneg_left (b.energy z hz).2.2 wp.le]
  · exact pos_of_mul_pos_right (by linarith only [c, lo, near, first z hz] : 0 < w * z.2) wp.le

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.PureBound.threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.PureBound.threshold

/-- info: 'Navier.Shear.Nonlinear.Crossover.PureBound.leakage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.PureBound.leakage

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.least' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.least

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.switch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.switch

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.pure_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.pure_above

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.tie_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.tie_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.MixingThreshold.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.MixingThreshold.separation

/-- info: 'Navier.Shear.Nonlinear.Crossover.PureBound.mixed_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.PureBound.mixed_below
