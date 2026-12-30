import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendProduct
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendChoose
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRefusal

/-! # A common set of stopped roots under every receiving-column test

A single list survives every certified floor at this depth.
The same sublist of at least 2m−5 names loses under every one
of 2m single-label transfers into any chosen largest receiver.
The product is a sum over original roots, so distinct receivers
or terminal positions do not create additional summands.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReceipt

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open JointWeakUse JointWeakDebit RaySurface MeasureTheory

set_option autoImplicit false
noncomputable section


variable {m e d J L K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ τ : ℝ}

structure Bill (v : Sample a.1 a.2 0 z) (τ : ℝ) (d J L K : ℕ) (η : ℝ) : Prop where
  initial : keep a.1 a.2 τ d J (rows v) = rows v
  joint : volume (omitted a.1 a.2 τ d (rows v)) ≤ ((2:ℝ≥0∞)^(J+3))⁻¹
  debit : ∑ j, volume (JointWeakEntry.exposed a.1 a.2 τ d (z j)) ≤
    ((2*m:ℕ):ℝ≥0∞) / 2^(J+3)
  window : volume (aperture v τ d L K (width J)) = ENNReal.ofReal (1-width J)
  owner : ∀ j, ∀ w ∈ aperture v τ d L K (width J),
    ∃ y ∈ RayPruneSectionDebit.rest v τ d L K,
      bearing a.1 a.2 y = w ∧ JointTailNamed.arrives v j y
  weight : ∀ x ∈ rows v, ENNReal.ofReal (1-width J) ≤
    BranchPairsRaySendTrace.weight v τ d L K x
  paid : ∀ j, ((2*m-5 : ℕ) : ℝ≥0∞) * (2*m : ℕ) * ENNReal.ofReal (1-width J) ≤
    product v τ d L K j η

structure Receipt (a : Data (N m)) (z : Fin (2*m) → Space) (s ε η : ℝ)
    (d J L K : ℕ) (R h δ : ℝ) (b : Basin a z (bill (N m) s d) R h δ) : Prop where
  eligible : JointPolynomialGate.Eligible a
  nonneutral : (∑ i, a.2 i) ≠ 0
  regular : Generic a
  local_size : (BranchCircleCone.roots a 0 R).encard = ↑(2*m+1)
  short : 2*m+1 < Challenge.maxCount (N m)
  replay : ∃ M, Record a z ε s d J M R h δ b
  common : ∃ T ⊆ rows b.sample, 2*m-5 ≤ T.card ∧
    ∀ x ∈ T, ∀ j : Fin (N m), donors j ⊆ stops a.1 a.2 j x η
  all : ∀ τ, Floor a.1 a.2 τ → Bill b.sample τ d J L K η

theorem receipt (mp : 0 < m) (sp : 0 < s) (hp : 0 < h)
    (hi : 250 ≤ 2^e * ε) (room : 2 ≤ (2:ℝ)^K * width J)
    (test : Replay (Fit e s d L K (width J)) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ)
    (stay : Stays a z h (width J)) (fall : All a h η) :
    Receipt a z s ε η d J L K R h δ b := by
  have layout := layout_of test
  have reg := test.1.1.regular
  obtain ⟨M,ok⟩ := JointWeakUse.menu a.1 a.2 d
  have common := shared hp test.1.1 b fall
  refine ⟨⟨reg.1.inj,reg.1.active,reg.1.initial⟩,net layout,reg,test.1.1.exact_count,
    BranchPairsRayFocusRefusal.short mp,⟨M,certify sp hp hi layout b stay ok⟩,common,?_⟩
  intro τ floor
  have gp := (BranchPairsRayWeakReplay.size J).1
  have mass : ∀ x ∈ rows b.sample, ENNReal.ofReal (1-width J) ≤
      BranchPairsRaySendTrace.weight b.sample τ d L K x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact BranchPairsRaySendTrace.amount sp gp room test b stay floor j
  refine ⟨BranchPairsRayWeakOutside.retain sp hp layout b floor stay (pay J),
    (BranchPairsRayWeakOutside.shared sp layout floor stay).trans_eq (price J),?_,
    area sp gp room test b stay floor,fun j _ => BranchPairsRaySendTrace.owner test b stay j,
    mass,?_⟩
  · rw [div_eq_mul_inv,← price]
    exact BranchPairsRayWeakOutside.total sp layout floor stay
  obtain ⟨T,sub,many,loss⟩ := common
  exact fun j => lower b.sample T sub many j (fun x hx => loss x hx j) mass

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReceipt
