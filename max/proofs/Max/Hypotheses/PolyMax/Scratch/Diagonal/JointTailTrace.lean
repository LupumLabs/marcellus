import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSlice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMotion

/-! # Unpaid angular mass forces a loss of directional control everywhere

The set is the closure of the original lift at its actual terminal
field. The directional test fails at every observation and for every
signed plan with the specified precision. This includes the initial point, every
interior regular point and the critical limit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailTrace

open Electrostatics RaySurface RayAngle RayTrace JointWeakFloor JointWeakUse
open Resolution.SplitScale Resolution.BranchCuspImplicit RaySignedPlan
open RayShiftMixedCost RayShiftMixedRate RayShiftMixedBall RayShiftMixedTravel
open Level JointTailChart JointTailNamed JointTailSlice RayIntegral Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d b k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x y c : Space} {a : Plane} {τ C : ℝ} {M : Menu n}

def path (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) :=
  Prod.snd '' closure (route p q x c)

theorem connected (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cp : 0 < c 0) (ea : angle c = a) (ok : Protected p q τ d M a x) :
    Trace p q τ d a (path p q x c) := by
  have data (v) (w) (h : (v,w) ∈ closure (route p q x c)) :
      (∀ i, w ≠ p i) ∧ 0 ≤ field p q w 0 ∧ field p q w = field p q w 0 • dir a ∧
        Pays p q τ d w := by
    obtain ⟨off,val⟩ := JointWeakPath.values hp hq h
    obtain ⟨key,checked⟩ := (ok c cp ea v w).2 h
    refine ⟨off,?_,?_,checked.pays⟩
    · rw [val,PiLp.smul_apply,smul_eq_mul]
      exact mul_nonneg v.property.1 cp.le
    rw [val,PiLp.smul_apply,smul_eq_mul,mul_smul,← ea,← RayAngle.recover cp.ne']
  have conn : IsPreconnected (route p q x c) := isPreconnected_connectedComponentIn
  refine ⟨conn.closure.image _ continuous_snd.continuousOn,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨v,w⟩,h,rfl⟩
    exact (data v w h).1
  · rintro _ ⟨⟨v,w⟩,h,rfl⟩
    exact (data v w h).2.1
  · rintro _ ⟨⟨v,w⟩,h,rfl⟩
    exact (data v w h).2.2.1
  · rintro _ ⟨⟨v,w⟩,h,rfl⟩
    exact (data v w h).2.2.2

def Difficult (s : Sample p q 0 z) (k : ℕ) (y : Space) :=
  (∃ j, arrives s j y) ∧
    ∀ j, arrives s j y → ∀ x ∈ path p q (z j) (field p q y),
      bearing p q y ∉ RayShiftMixed.directions p q x k

theorem difficult (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (h : Floor p q τ)
    (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (s : Sample p q 0 z) (mem : y ∈ core s τ d) : Difficult s k y := by
  have dom := RayReached.sub s mem.1.1
  obtain ⟨M,valid⟩ := menu p q d
  refine ⟨((RayReached.iff s).mp mem.1.1).2,?_⟩
  intro j arr
  have out := JointTailMass.skip s (marks s τ d) mem arr
  have all := protect hp hq h.pos valid mem.1.2.1 out
  have tr := connected hp hq dom.2 rfl all
  have endpt : y ∈ path p q (z j) (field p q y) := ⟨(1,y),arr,rfl⟩
  exact JointTailMotion.obstruction tr h bounds fee hd endpt dom.1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailTrace
