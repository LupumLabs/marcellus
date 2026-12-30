import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailLong

/-! # An upper bound in the units of the original angular integral

Inside the unpaid set, the long excursions have charge at most the
number of planes plus sixteen times the sample size divided by 2^K.
The exact remainder removes only the stated physical class. A second
version uses the larger measured debit and its smaller remainder.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPrice

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open JointTailNamed JointTailPlane JointTailChord JointTailMass JointTailSweep
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open JointTailDebit JointTailLong Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {C τ : ℝ}

def spent (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) := core s τ d \ residue s τ d L K

def amount (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  RayApart.charge p q (spent s τ d L K)

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    unpaid s τ d = due s τ d L K + amount s τ d L K := by
  have dom : core s τ d ⊆ Domain p q := fun _ h => RayReached.sub s h.1.1
  have sub : residue s τ d L K ⊆ core s τ d := fun _ h => h.1.1
  have ms : MeasurableSet (residue s τ d L K) := JointTailMass.measured s _
    (JointTailGrid.measured hp hq s τ d L K)
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  rw [unpaid,RayApart.charge,RayIntegral.angular A dom RayBudget.measurable,
    RayApart.split A dom sub ms,add_comm]
  rfl

theorem total (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L : ℕ) (hk : 3 ≤ K) :
    (2:ℝ≥0∞)^K * amount s τ d L K ≤ 16*m + 2^K * (bill n L K : ℝ≥0∞) := by
  obtain ⟨eq,ang,plane⟩ := JointTailDebit.split hp hq s τ d L hk
  have sub : residue s τ d L K ⊆ tail s d := fun _ h => h.1.1.1
  have finite : due s τ d L K ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top m)
    ((RayApart.mono p q sub).trans (JointCoulomb.actual hp hq s d).1)
  rw [split hp hq s,add_assoc] at eq
  rw [(ENNReal.add_right_inj finite).mp eq,mul_add]
  exact add_le_add ang (mul_le_mul_right plane _)

theorem excursions (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b) (hk : 3 ≤ K)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) :
    unpaid s τ d = RayApart.charge p q (core s τ d \ long s τ d L K) +
      RayApart.charge p q (long s τ d L K) ∧
    (2:ℝ≥0∞)^K * RayApart.charge p q (long s τ d L K) ≤
      16*m + 2^K * (bill n L K : ℝ≥0∞) := by
  have dom : core s τ d ⊆ Domain p q := fun _ h => RayReached.sub s h.1.1
  have sub : long s τ d L K ⊆ core s τ d := fun _ h => h.1
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have le := RayApart.mono p q (JointTailLong.sub hp hq h bounds fee hd s)
  refine ⟨?_,(mul_le_mul_right le _).trans (total hp hq s τ d L hk)⟩
  rw [unpaid,RayApart.charge,RayIntegral.angular A dom RayBudget.measurable,
    RayApart.split A dom sub (JointTailLong.measured hp hq s τ d L K)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPrice
