import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailStrip

/-! # Remove nearly perpendicular bearings once per original start

Every nonflat start has a transverse eigenaxis before any bearings
are chosen. Only bearings bad for all such choices are charged.
Personal areas add with multiplicity. On the physical remainder each
incoming label avoids its own exclusion.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailDebit

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open JointTailNamed JointTailPlane JointTailChord JointTailMass JointTailSweep
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {x y : Space} {τ : ℝ}

def hidden (_s : Sample p q 0 z) (L K : ℕ) (j : Fin m) :=
  {a ∈ RayBudget.square | ¬BranchSpectrum.Flat p q (z j) L ∧
    ∀ e, Axis p q (z j) e → Transverse p q (z j) e L → prone e a K}

omit [NeZero n] in
theorem price (s : Sample p q 0 z) (hk : 3 ≤ K) (L : ℕ) (j : Fin m) :
    (2:ℝ≥0∞)^K * volume (hidden s L K j) ≤ 16 := by
  rcases BranchSpectrum.alternative (s.reg j).off q L with flat|⟨e,axis,tr⟩
  · have empty : hidden s L K j = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h.2.1 flat
    rw [empty,measure_empty,mul_zero]
    exact bot_le
  have sub : hidden s L K j ⊆ JointTailStrip.blind e K := fun _ h => ⟨h.1,h.2.2 e axis tr⟩
  exact (mul_le_mul_right (measure_mono sub) _).trans (JointTailStrip.charged axis.1 hk)

def angular (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  bypass s τ d L K ∩ marked s (JointTailMass.cover (hidden s L K))

def residue (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  remaining s (hidden s L K) (bypass s τ d L K)

def due (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  RayApart.charge p q (residue s τ d L K)

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L : ℕ) (hk : 3 ≤ K) :
    (2:ℝ≥0∞)^K * RayApart.charge p q (angular s τ d L K) ≤ 16*m := by
  have dom : bypass s τ d L K ⊆ Domain p q := fun _ h => RayReached.sub s h.1.1.1
  apply (mul_le_mul_right (bound hp hq dom s (hidden s L K)) ((2:ℝ≥0∞)^K)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ => price s hk L j).trans_eq
  simp [mul_comm]

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L : ℕ) (hk : 3 ≤ K) :
    unpaid s τ d = due s τ d L K + RayApart.charge p q (angular s τ d L K) +
      RayApart.charge p q (JointTailGrid.paid s τ d L K) ∧
    (2:ℝ≥0∞)^K * RayApart.charge p q (angular s τ d L K) ≤ 16*m ∧
    RayApart.charge p q (JointTailGrid.paid s τ d L K) ≤ (bill n L K : ℝ≥0∞) := by
  obtain ⟨eq,fee⟩ := JointTailGrid.split hp hq s τ d L K
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have dom : bypass s τ d L K ⊆ Domain p q := fun _ h => RayReached.sub s h.1.1.1
  have B := trim A sdiff_subset (JointTailGrid.measured hp hq s τ d L K)
  refine ⟨?_,debit hp hq s τ d L hk,fee⟩
  rw [eq,left,JointTailMass.split s (hidden s L K) dom B]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailDebit
