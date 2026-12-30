import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransport
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointUniversal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentMiss

/-! # Simultaneous signed, support and fold tests on an unsplit field

Here the exceptional direction cost is independent of any initial
sample. We pay for the controlled parts of the critical set. Only
positions actually reached by the named rows are used afterwards.
The measure refers to the open unit square in slope coordinates.
At the same depth we also pay for the grouped derivative test on
every transport plan. Its universal radius shift is chosen once.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScreen

open Electrostatics Level RaySurface RayAngle RayAtlas RayDirection RayReached
open RaySignedPlan RaySignedList RaySignedOrders JointAssignment JointTransport JointUniversal
open Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {n m L J b l : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {π : ι → Plan n l} {x : Space} {a : Plane}

def moment : ℝ := RayMomentPhysical.universal.choose

def shift : ℕ := RayMomentPhysical.universal.choose_spec.choose

theorem valid : RayMomentPhysical.Budget moment shift :=
  RayMomentPhysical.universal.choose_spec.choose_spec

def screen (p : Fin n → Space) (q : Fin n → ℝ)
    (π : ι → Plan n l) (L b : ℕ) (D : ℝ) :=
  RayFoldLoss.paid p q L b D ∪ discard p q π L ∪ RayMomentZone.zone p q π L shift

def cost (n L b c : ℕ) :=
  RayFoldZone.price n L b + RayClusterLine.price n L + (2^L)^2 * fee n c +
    RayMomentZone.price n L shift c

structure Severe (p : Fin n → Space) (q : Fin n → ℝ) (π : ι → Plan n l)
    (L b : ℕ) (D : ℝ) (x : Space) : Prop where
  hard : RayFoldHard.Hard p q L b D x
  refuses : ∀ (a : ι) (i : Fin n) (s : Finset (Fin n)), RaySplit.Layout p x (p i) s →
    ¬ Budget p (remain q (π a)) (π a) x (p i) s (2^L * ‖field p q x‖)
  outside : x ∉ RayMomentZone.zone p q π L shift

omit [Fintype ι] in
theorem Severe.grouped (h : Severe p q π L b D x) (a : ι) (i : Fin n) (s : Finset (Fin n))
    (layout : RaySplit.Layout p x (p i) s) (e : Space) (axis : RayNormal.Axis p q x e)
    (live : 0 < RayFoldSignal.cubic p q x e) :
    let S := RayMomentBase.gauge p (remain q (π a)) (π a) x (p i) s
    let κ := RayFoldSignal.cubic p q x e
    2^L * (κ * ‖Resolution.BranchCuspImplicit.J p q x‖) <
      8 * ‖Resolution.BranchCuspImplicit.H p q x‖ * S ∨
      2^L * (Resolution.SplitScale.gap p x * κ) < S :=
  RayMomentMiss.either h.outside a layout axis live

theorem severe (legal : x ∈ Domain p q) (miss : x ∉ screen p q π L b D) :
    Severe p q π L b D x := by
  have d : x ∉ discard p q π L := fun h => miss (Or.inl (Or.inr h))
  exact ⟨hard legal (fun h => miss (Or.inl (Or.inl h))) d,fails legal d,
    fun h => miss (Or.inr h)⟩

theorem charge (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (B : Atlas (Domain p q)) (π : ι → Plan n l) (L : ℕ) :
    RaySpatial.mass p q B (screen p q π L b D) ≤ cost n L b (Fintype.card ι) := by
  have cl : RaySpatial.mass p q B (RayClusterZone.zone p q L D) ≤ RayClusterLine.price n L := by
    rw [RaySpatial.apply B (Subset.refl _) (RayClusterZone.isOpen ..).measurableSet]
    exact RayClusterLine.charge hd ⟨0,hq 0⟩ inter_subset_right inter_subset_left
  rw [cost,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  refine (measure_union_le ..).trans (add_le_add ?_
    (RayMomentZone.estimate valid (Subset.refl _) B π L))
  refine (measure_union_le ..).trans (add_le_add ?_
    (JointTransport.estimate hp hq net (Subset.refl _) B π L))
  exact (measure_union_le ..).trans (add_le_add
    (RayFoldZone.estimate hc ⟨0,hq 0⟩ (Subset.refl _) B L) cl)

theorem bound (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (π : ι → Plan n l) (L J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square |
      ¬Serve p q (screen p q π L b D) J a} ≤ cost n L b (Fintype.card ι) := by
  obtain ⟨B⟩ := exists_atlas hp hq 0
  have mg : MeasurableSet (screen p q π L b D) :=
    (((RayFoldZone.isOpen ..).union (RayClusterZone.isOpen ..)).measurableSet.union
      (JointTransport.measurable ..)).union (RayMomentZone.isOpen ..).measurableSet
  exact (exceptional hp hq B mg J).trans (charge hc hd hp hq net B π L)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScreen
