import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPanel
import Max.Hypotheses.PolyMax.Diagonal.JointMixedCage

/-! # A linear matching for each of linearly many senders

Of n=2m+2 labels, exclude the receiver and its radial mate.
For each of the 2m remaining senders, in the same original list
of 2m named starts, at least m−3 positive and m−3 negative
starts form matched pairs. Every pair lies on a compact connected
part of the actual equilibrium set before the prescribed deadline.
The matching is allowed to depend on the sender and receiver.
The common bearing and endpoint choices are independent of both.

For a largest receiver every sender outside its pair is legal.
The other member of that pair is the only untested alternative.
All accounting here is before sparse exclusion. The selected
sample is strictly below the maximum and does not exhaust even
the ball. There is no claim of a common first stop, nor a bound
on how many new roots the charge transfer can create.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMatched

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open JointWeakUse JointWeakDebit RaySurface MeasureTheory
open BranchPairsRaySendReceipt JointPolynomialCrowd JointPolynomialPrice
open BranchPairsRaySendBudget
open BranchPairsRaySendOppose BranchPairsRaySendLinear
open RayCount JointTailNamed BranchPairsRaySendCredit
open BranchPairsRaySendRectangle RayAngle RayDirection
open BranchPairsRaySendBearing
open BranchPairsRaySendReplay BranchPairsRaySendGuard Metric Set
open BranchPairsRaySendCage
open BranchPairsRaySendFixture
open BranchPairsRaySendFringe
open BranchPairsRaySendLinked BranchPairsRaySendPanel

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ : ℝ} {b : Table a z s R h δ} {i j : Fin (N m)}

theorem full (f : Fixture a z s ε η R h δ b) (hi : i ∈ donors j) :
    Matched b.sample η i j := by
  obtain ⟨K,t,c,sub,ball⟩ := packet f hi
  obtain ⟨k,u,v,eq,iu,iv,pairs⟩ :=
    JointMixedCage.pair (p := a.1) (q := a.2) (Q := merge a.2 i j)
      c.compact c.positive c.guard c.regular
  exact BranchPairsRaySendLinked.restrict f c sub ball (u := u) (v := v) eq iu iv pairs

theorem pairs (f : Fixture a z s ε η R h δ b) (hi : i ∈ donors j) :
    ∃ u v : Fin (m-3) → Space, Function.Injective u ∧ Function.Injective v ∧
      ∀ l, u l ∈ rows b.sample ∧ v l ∈ rows b.sample ∧ Link a.1 a.2 i j η (u l) (v l) := by
  obtain ⟨u,v,iu,iv,h⟩ := full f hi
  exact ⟨u,v,iu,iv,fun l => ⟨(h l).1,(h l).2.1,(h l).2.2.1⟩⟩

theorem actual (m : ℕ) (hn : 128 ≤ N m) (ep : 0 < ε) (hp : 0 < η)
    {H : Data (N m) → Prop} (freq : Frequent H) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (s R h δ : ℝ) (b : Table a z s R h δ),
      H a ∧ Fixture a z s ε η R h δ b ∧
      (rows b.sample).card < Challenge.maxCount (N m) ∧
      (∃ τ, Floor a.1 a.2 τ) ∧ (∃ j, Hub a.2 j) ∧
      ∀ τ, Floor a.1 a.2 τ → ∀ P : Plane → Prop, (∀ᵐ w ∂volume, P w) →
        ∃ w F, P w ∧ Panel b.sample τ w F ∧
          ∀ j, Hub a.2 j → (donors j).card = 2*m ∧
            ∀ i ∈ donors j, i ≠ j ∧ |a.2 i| ≤ |a.2 j| ∧ Display b.sample τ η w F i j := by
  obtain ⟨a,z,s,R,h,δ,b,extra,f⟩ := BranchPairsRaySendFixture.actual m hn ep hp freq
  have e := f.proof.eligible
  refine ⟨a,z,s,R,h,δ,b,extra,f,?_,exists_floor e.1 e.2 f.proof.nonneutral,largest _,?_⟩
  · rw [JointTailCensus.count]
    exact lt_trans (Nat.lt_succ_self _) f.proof.short
  intro τ floor P ae
  obtain ⟨w,F,prop,panel⟩ := BranchPairsRaySendPanel.choose f floor ae
  refine ⟨w,F,prop,panel,fun j big => ⟨total j,fun i hi => ?_⟩⟩
  exact ⟨(legal big hi).1,(legal big hi).2,display (b := b) panel (full f hi)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMatched
