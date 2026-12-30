import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFixture

/-! # How many connected pairs remain on the original list?

The 2m selected roots lie inside a ball containing exactly 2m+1.
Consequently a disjoint matching of roots in any compact part of
the ball loses at most one pair when restricted to the sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFringe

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

set_option autoImplicit false
noncomputable section


variable {m k l : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ : ℝ} {b : Table a z s R h δ}

theorem one (f : Fixture a z s ε η R h δ b) :
    (BranchCircleCone.roots a 0 R \ (↑(rows b.sample) : Set Space)).Subsingleton := by
  have incl : (↑(rows b.sample) : Set Space) ⊆ BranchCircleCone.roots a 0 R := by
    rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact b.marked j
  have eq := encard_sdiff_add_encard_of_subset incl
  rw [encard_coe_eq_coe_finsetCard,JointTailCensus.count,f.proof.local_size] at eq
  rw [← encard_le_one_iff_subsingleton,
    ← ENat.add_le_add_iff_right (ENat.coe_ne_top (2*m))]
  rw [eq,add_comm]
  simp

theorem trim {T V : Set Space} {p q : Fin k → Space}
    (fringe : (V \ T).Subsingleton) (ip : Function.Injective p) (iq : Function.Injective q)
    (apart : ∀ i j, p i ≠ q j) (both : ∀ i, p i ∈ V ∧ q i ∈ V) (n : l+1 ≤ k) :
    ∃ e : Fin l → Fin k, Function.Injective e ∧ ∀ i, p (e i) ∈ T ∧ q (e i) ∈ T := by
  let good (i : Fin k) := p i ∈ T ∧ q i ∈ T
  let U := Finset.univ.filter good
  have lost : (Finset.univ.filter fun i => ¬good i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have bad (i : Fin k) (h : i ∈ Finset.univ.filter fun i => ¬good i) :
        p i ∈ V \ T ∨ q i ∈ V \ T := by
      by_cases hp : p i ∈ T
      · exact Or.inr ⟨(both i).2,fun hq => (Finset.mem_filter.mp h).2 ⟨hp,hq⟩⟩
      exact Or.inl ⟨(both i).1,hp⟩
    rcases bad i hi with a|a <;> rcases bad j hj with c|c
    · exact ip (fringe a c)
    · exact (apart i j (fringe a c)).elim
    · exact (apart j i (fringe c a)).elim
    · exact iq (fringe a c)
  have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  rw [Finset.card_univ,Fintype.card_fin] at eq
  have len : l ≤ U.card := by unfold U; omega
  exact ⟨fun i => (U.equivFin.symm (Fin.castLE len i)).val,Subtype.val_injective.comp
    (U.equivFin.symm.injective.comp (Fin.castLE_injective len)),
    fun i => (Finset.mem_filter.mp (U.equivFin.symm (Fin.castLE len i)).property).2⟩

theorem enough {T : Set Space} (f : Fixture a z s ε η R h δ b)
    (sub : (↑(names h z) : Set Space) ⊆ T) (eq : T.encard = ↑(2*k : ℕ)) :
    m-3+1 ≤ k := by
  have lower := encard_mono sub
  rw [encard_coe_eq_coe_finsetCard,eq,ENat.coe_le_coe] at lower
  have nr := many f
  have hm := f.large
  unfold N at hm
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFringe
