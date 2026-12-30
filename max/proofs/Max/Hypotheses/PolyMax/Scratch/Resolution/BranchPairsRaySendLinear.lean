import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBudget

/-! # Quadratic weighted losses of original strip roots before sparse removal

Fix an even number n=2m+2≥128 of sites, any positive tolerance
for the initial comparison and any positive deadline for transfer.
Choose the actual linear depth and bit indices used for the
polynomial residual. On one regular nonneutral perturbation of the
strip the same M=2m named starts work at every certified floor.

* The starts incur no initial losses at that floor. Their personal
  regular exclusions cost less than 4/n per start in angular area.
* Every name has an actual endpoint outside all the charged regular,
  plane, hidden-angle and annular parts on one common aperture of area
  greater than 1−4/n. Contacts of two starts need not be distinct.
* At least M−5 of these very names lose their regular continuation
  before the transfer deadline for every one of the M donors in
  other pairs. Choose any largest receiver after the data are fixed.
  The resulting weighted product is at least M(M−9).

The last comparison is immediately **before** the sparse-component
removal. The supplied sample has fewer than n roots, so the n^51
cutoff removes all these incidences. This rules out a universal
constant per name at the earlier stage, even with arbitrary additional
dense regular preparation. It gives no contradiction to a polynomial
additive cost or to a claim restricted to a full maximizing inventory.
The full inventory outside the local ball is not counted here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinear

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

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {ε η : ℝ} {H : Data (N m) → Prop}

def Result (a : Data (N m)) (z : Fin (2*m) → Space) (s ε η R h δ : ℝ) :=
  let n := N m
  ∃ b : Basin a z (bill n s (linear n)) R h δ,
    Receipt a z s ε η (linear n) (debit n) (bits n) (bits n) R h δ b ∧
    (∃ j, Hub a.2 j) ∧
    ∀ τ, Floor a.1 a.2 τ → ∀ j : Fin n,
      ((2*m-9 : ℕ) : ℝ≥0∞) * (2*m : ℕ) ≤
        product b.sample τ (linear n) (bits n) (bits n) j η

theorem dense (m : ℕ) (hn : 128 ≤ N m) (ep : 0 < ε) :
    ∃ s > 0, s ≤ 1 ∧ ∀ η > 0, ∀ H : Data (N m) → Prop, Frequent H →
      ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
        0 < R ∧ 0 < h ∧ 0 < δ ∧ H a ∧ Result a z s ε η R h δ := by
  have mp : 0 < m := by unfold N at hn; omega
  obtain ⟨e,big⟩ := pow_unbounded_of_one_lt (250/ε) (by norm_num : (1:ℝ) < 2)
  have hi := ((div_lt_iff₀ ep).mp big).le
  obtain ⟨s,sp,sl,pick⟩ := BranchPairsRaySendChoose.choose m e mp
  refine ⟨s,sp,sl,fun η hp H freq => ?_⟩
  let n := N m
  obtain ⟨gp,gs⟩ := BranchPairsRayWeakReplay.size (debit n)
  obtain ⟨a,z,R,h,δ,rp,pos,dp,aux,test,b,stay,fall⟩ := pick (linear n)
    (bits n) (bits n) (bill n s (linear n)) _ _ gp gs hp H freq
  have all := receipt mp sp pos hi (height hn).ge test b stay fall
  exact ⟨a,z,R,h,δ,rp,pos,dp,aux,b,all,largest a.2,fun τ floor =>
    BranchPairsRaySendBudget.price hn b.sample (all.all τ floor)⟩

theorem actual (m : ℕ) (hn : 128 ≤ N m) (ep : 0 < ε) (hp : 0 < η) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (s R h δ : ℝ),
      0 < s ∧ 0 < R ∧ 0 < h ∧ 0 < δ ∧ Result a z s ε η R h δ := by
  obtain ⟨s,sp,_,pick⟩ := dense m hn ep
  obtain ⟨a,z,R,h,δ,rp,pos,dp,_,proof⟩ := pick η hp _ (generic (by omega))
  exact ⟨a,z,s,R,h,δ,sp,rp,pos,dp,proof⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinear
