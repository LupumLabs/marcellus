import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGeneric
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss

/-! # The missed mass tends to zero for one generic array

The open paid zones need not be nested. We charge the union of all
later misses instead. Its decreasing limit is null by ordinary
contact on almost every direction. Continuity from above uses finite
mass for the actual starts. The required cutoff may depend on the array.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTail

open Electrostatics Challenge RayFoldZone RayAtlas RaySurface RayIntegral RayReached
open RayAngle Set MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m b L k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {z : Fin m → Space}

def missed (p : Fin n → Space) (q : Fin n → ℝ) (b L : ℕ) :=
  ⋃ k ≥ L, (zone p q k b)ᶜ

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (b L : ℕ) :
    MeasurableSet (missed p q b L) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (RayFoldZone.isOpen ..).measurableSet.compl

theorem contains (h : L ≤ k) : (zone p q k b)ᶜ ⊆ missed p q b L :=
  fun _ hx => mem_iUnion₂.mpr ⟨k,h,hx⟩

theorem antitone (p : Fin n → Space) (q : Fin n → ℝ) (b : ℕ) :
    Antitone (missed p q b) := by
  intro j k le
  exact iUnion₂_subset fun _ h => contains (le.trans h)

theorem null (good : RayTwistGeneric.Regular (p,q)) (sub : S ⊆ Domain p q)
    (A : Atlas S) (b : ℕ) :
    RaySpatial.mass p q A (⋂ L, missed p q b L) = 0 := by
  rw [RaySpatial.apply A sub (MeasurableSet.iInter (measurable p q b)),RayApart.charge]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [good] with a ha
  have empty : (S ∩ ⋂ L, missed p q b L) ∩ bearing p q ⁻¹' {a} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨hx,late⟩,bear⟩
    have atX := sub hx
    obtain ⟨v,u⟩ := ha x (position.mpr ⟨atX,bear⟩)
    obtain ⟨L,all⟩ := eventually_atTop.1 (RayFoldSignal.eventual atX.1 u.axis
      (norm_pos_iff.mp u.live) (abs_pos.mp u.simple))
    obtain ⟨k,le,no⟩ := mem_iUnion₂.mp (mem_iInter.mp late L)
    exact no (includes (all k le) b)
  simp [RayPartition.number,empty]

theorem limit (good : RayTwistGeneric.Regular (p,q)) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Level.Sample p q 0 z) (A : Atlas (ends s)) (b : ℕ) :
    Tendsto (fun L => RaySpatial.mass p q A (missed p q b L)) atTop (𝓝 0) := by
  have up := (RayFinite.actual hp hq 0 s A).1
  have total : RaySpatial.mass p q A univ ≤ m := by
    rw [RaySpatial.apply A (sub s) MeasurableSet.univ,inter_univ,RayApart.charge,
      angular A (sub s) RayBudget.measurable]
    exact up
  rw [← null good (sub s) A b]
  refine tendsto_measure_iInter_atTop (fun L => (measurable p q b L).nullMeasurableSet)
    (antitone p q b) ⟨0,?_⟩
  exact ((measure_mono (subset_univ _)).trans total).trans_lt (by simp) |>.ne

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTail
