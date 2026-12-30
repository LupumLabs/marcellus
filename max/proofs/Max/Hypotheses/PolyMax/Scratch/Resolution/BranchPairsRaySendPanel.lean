import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinked

/-! # One ordinary bearing for every pair under every transfer

One map on the original starts selects pre-sparse reached positions.
It is injective on each determinant sign. It can identify a positive
start with a negative one, and the proof uses only the two separate
injections. Its choice precedes the matching and every physical
sender and receiver.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPanel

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
open BranchPairsRaySendLinked

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ τ : ℝ} {b : Table a z s R h δ} {i j : Fin (N m)}
  {w : Plane} {F : Space → Space}

structure Panel (v : Sample a.1 a.2 0 z) (τ : ℝ) (w : Plane) (F : Space → Space) : Prop where
  square : w ∈ RayBudget.square
  ordinary : Good a.1 a.2 (dir w)
  strong : ∀ x ∈ rows v, heavy v τ x
  reached : ∀ x ∈ rows v, Contact v τ w x (F x)
  inj : ∀ σ, Set.InjOn F {x | x ∈ rows v ∧ side σ (fderiv ℝ (field a.1 a.2) x).det}

theorem choose (f : Fixture a z s ε η R h δ b) (floor : Floor a.1 a.2 τ)
    {P : Plane → Prop} (ae : ∀ᵐ w ∂volume, P w) :
    ∃ w F, P w ∧ Panel b.sample τ w F := by
  obtain ⟨U,σ,test⟩ := BranchPairsRaySendReplay.test f.large b f.proof
  obtain ⟨w,sq,ordinary,prop,points,_⟩ := test.panel τ floor P ae
  choose! F ok using points
  refine ⟨w,F,prop,sq,ordinary,test.strong τ floor,ok,?_⟩
  intro χ x hx y hy eq
  exact distinct b.sample ordinary hx.1 hy.1 (σ := χ) hx.2 hy.2
    (eq ▸ ok x hx.1) (ok y hy.1)

def Display (v : Sample a.1 a.2 0 z) (τ η : ℝ) (w : Plane) (F : Space → Space)
    (i j : Fin (N m)) :=
  ∃ u v' : Fin (m-3) → Space, Function.Injective u ∧ Function.Injective v' ∧
    Function.Injective (F ∘ u) ∧ Function.Injective (F ∘ v') ∧
    ∀ l, u l ∈ rows v ∧ v' l ∈ rows v ∧ Link a.1 a.2 i j η (u l) (v' l) ∧
      Loses a.1 a.2 i j (u l) η ∧ Loses a.1 a.2 i j (v' l) η ∧
      Contact v τ w (u l) (F (u l)) ∧ Contact v τ w (v' l) (F (v' l))

theorem display (panel : Panel b.sample τ w F) (links : Matched b.sample η i j) :
    Display b.sample τ η w F i j := by
  obtain ⟨u,v,iu,iv,h⟩ := links
  refine ⟨u,v,iu,iv,?_,?_,fun l => ?_⟩
  · exact fun l r e => iu (panel.inj true ⟨(h l).1,(h l).2.2.1.2.2.1⟩
      ⟨(h r).1,(h r).2.2.1.2.2.1⟩ e)
  · exact fun l r e => iv (panel.inj false ⟨(h l).2.1,(h l).2.2.1.2.2.2.1⟩
      ⟨(h r).2.1,(h r).2.2.1.2.2.2.1⟩ e)
  obtain ⟨a,b,link,lost,fall⟩ := h l
  exact ⟨a,b,link,lost,fall,panel.reached _ a,panel.reached _ b⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPanel
