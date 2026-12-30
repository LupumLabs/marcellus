import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCredit
import Max.Hypotheses.PolyMax.Diagonal.JointMixedParity

/-! # A common rectangular set of genuinely stopped branches

The retained starts have one original determinant sign. The donor
set for any largest receiving label consists of every other-pair
label with opposing sign. This set is fixed before selecting a
bearing or a price floor. Every donor in it stops every chosen start
before the same prescribed deadline.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRectangle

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

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {s ε η R h δ τ : ℝ}
  {x : Space} {σ : Bool}

def face (a : Data (N m)) (σ : Bool) (x : Space) :=
  side σ (fderiv ℝ (field a.1 a.2) x).det

def pool (q : Fin (N m) → ℝ) (j : Fin (N m)) (σ : Bool) :=
  (donors j).filter fun i => decide (q i < 0) = σ

theorem same (f : face a σ x) (j : Fin (N m)) : against a.1 a.2 j x ↔ decide (a.2 j < 0) = σ := by
  cases σ
  · change (fderiv ℝ (field a.1 a.2) x).det < 0 at f
    simp [against,f,f.not_gt]
  change 0 < (fderiv ℝ (field a.1 a.2) x).det at f
  simp [against,f,f.not_gt]

theorem portion (v : Sample a.1 a.2 0 z) (T : Finset Space) (sub : T ⊆ rows v)
    (many : 2*m-5 ≤ T.card) :
    ∃ (U : Finset Space) (σ : Bool), U ⊆ T ∧ m-2 ≤ U.card ∧ ∀ x ∈ U, face a σ x := by
  have split := Finset.card_filter_add_card_filter_not (s := T) (face a true)
  by_cases enough : m-2 ≤ (T.filter (face a true)).card
  · exact ⟨_,true,Finset.filter_subset _ _,enough,fun _ h => (Finset.mem_filter.mp h).2⟩
  refine ⟨T.filter (fun x => ¬face a true x),false,Finset.filter_subset _ _,by omega,?_⟩
  intro x hx
  obtain ⟨mem,no⟩ := Finset.mem_filter.mp hx
  have root := regular v x (sub mem)
  have nz := (LinearEquiv.ofBijective (fderiv ℝ (field a.1 a.2) x).toLinearMap
    root.2).isUnit_det'.ne_zero
  change (fderiv ℝ (field a.1 a.2) x).det ≠ 0 at nz
  exact nz.lt_or_gt.resolve_right no

structure Block (v : Sample a.1 a.2 0 z) (η : ℝ) (U : Finset Space) (σ : Bool) : Prop where
  sub : U ⊆ rows v
  size : m-2 ≤ U.card
  side : ∀ x ∈ U, face a σ x
  many : ∀ j : Fin (N m), m-2 ≤ (pool a.2 j σ).card
  stops : ∀ x ∈ U, ∀ j : Fin (N m), ∀ i ∈ pool a.2 j σ,
    Loses a.1 a.2 i j x η ∧ against a.1 a.2 i x

theorem rectangle (hn : 128 ≤ N m)
    (b : Basin a z (bill (N m) s (linear (N m))) R h δ)
    (r : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b) :
    ∃ U σ, Block b.sample η U σ := by
  obtain ⟨T,sub,many,fall⟩ := r.common
  obtain ⟨U,χ,sub',size,orient⟩ := portion b.sample T sub many
  refine ⟨U,χ,sub'.trans sub,size,orient,?_,?_⟩
  · obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < U.card by unfold N at hn; omega)
    intro j
    have eq := BranchPairsRaySendOppose.minimum r.regular (regular b.sample y (sub (sub' hy))) j
    simpa only [same (orient y hy),pool] using eq
  intro y hy j i hi
  obtain ⟨d,opp⟩ := Finset.mem_filter.mp hi
  exact ⟨(Finset.mem_filter.mp (fall y (sub' hy) j d)).2,(same (orient y hy) i).mpr opp⟩

theorem legal {j i : Fin (N m)} (big : Hub a.2 j) (mem : i ∈ pool a.2 j σ) :
    i ≠ j ∧ |a.2 i| ≤ |a.2 j| :=
  BranchPairsRaySendProduct.legal big (Finset.mem_filter.mp mem).1

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRectangle
