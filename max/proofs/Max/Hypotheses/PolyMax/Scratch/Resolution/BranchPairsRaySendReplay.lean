import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBearing

/-! # One signed rectangle with high original-root weights

Take M=2m original labels, n=M+2 physical sites and a receiver
of maximum absolute strength. Before the sparse exclusion these
same labels give at least (M−9)(m−2) angular-weighted transfer
losses even with the opposing determinant sign imposed. At least
m−2 starts have that sign in common and all of them stop under
every sender in a fixed set of at least m−2 labels.

The sample, starts and sign precede the receiver, positive floor
and bearing. Every row passes the ⌊n/4⌋ high-weight test. On a
single good bearing the rectangle uses distinct genuine reached
positions, with one endpoint for each selected start and no choice
depending on the donor. Additional dense preparation of the array
and almost-everywhere restrictions on the bearing are allowed.

These are original regular losses, not a net loss of global roots.
The count is before the later sparse removal. The M named starts
are a proper subinventory, even within the local ball.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReplay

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

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {s ε η R h δ τ : ℝ}
  {U : Finset Space} {σ : Bool}

abbrev priority (n : ℕ) := n/4

def heavy {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {u : Fin k → Space}
    (v : Sample p q 0 u) (τ : ℝ) (x : Space) :=
  (↑(priority n):ℝ≥0∞) * (1-BranchPairsRaySendTrace.weight v τ (linear n) (bits n) (bits n) x) < 1

structure Test (v : Sample a.1 a.2 0 z) (η : ℝ) (U : Finset Space) (σ : Bool) : Prop where
  losses : Block v η U σ
  price : ∀ τ, Floor a.1 a.2 τ → ∀ j, ((2*m-9 : ℕ) : ℝ≥0∞) * (↑(m-2 : ℕ) : ℝ≥0∞) ≤ signed v τ j η
  strong : ∀ τ, Floor a.1 a.2 τ → ∀ x ∈ rows v, heavy v τ x
  panel : ∀ τ, Floor a.1 a.2 τ → ∀ P : Plane → Prop, (∀ᵐ w ∂volume, P w) →
    ∃ w ∈ RayBudget.square, Good a.1 a.2 (dir w) ∧ P w ∧
      (∀ x ∈ rows v, ∃ y, Contact v τ w x y) ∧
      ∃ f : Space → Space, Set.InjOn f U ∧ ∀ x ∈ U, Contact v τ w x (f x)

theorem test (hn : 128 ≤ N m) (b : Basin a z (bill (N m) s (linear (N m))) R h δ)
    (r : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b) :
    ∃ U σ, Test b.sample η U σ := by
  obtain ⟨T,χ,block⟩ := rectangle hn b r
  refine ⟨T,χ,block,fun _ floor => pay hn b r floor,fun t floor x hx =>
    high hn ((r.all t floor).weight x hx),?_⟩
  intro t floor P full
  obtain ⟨w,view,good,hp⟩ := BranchPairsRaySendBearing.pick b r floor full
  refine ⟨w,view.1.1,good,hp,?_,BranchPairsRaySendBearing.lift b r floor block view good⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,mem,eq,arr⟩ := (r.all t floor).owner i w view
  exact ⟨y,⟨mem,arr⟩,eq⟩

theorem actual (m : ℕ) (hn : 128 ≤ N m) (ep : 0 < ε) (hp : 0 < η)
    {H : Data (N m) → Prop} (freq : Frequent H) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (s R h δ : ℝ),
      0 < s ∧ 0 < R ∧ 0 < h ∧ 0 < δ ∧ H a ∧
      ∃ b : Basin a z (bill (N m) s (linear (N m))) R h δ,
        Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b ∧
        ∃ U σ, Test b.sample η U σ := by
  obtain ⟨s,sp,_,choose⟩ := dense m hn ep
  obtain ⟨a,z,R,h,δ,rp,pos,dp,extra,b,r,_⟩ := choose η hp H freq
  exact ⟨a,z,s,R,h,δ,sp,rp,pos,dp,extra,b,r,test hn b r⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReplay
