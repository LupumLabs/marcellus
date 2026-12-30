import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHilbert
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRuling

/-! # Counting directions spoiled by adaptive sets of bounded degree

Only one contact anywhere in a direction is required to spoil it.
The budget applies to the union with no assumption on its overlaps.
An algebraic superset suffices, but that superset must itself have
null field bearings on the actual critical locus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCover

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRuling

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

variable {α : Type*} {Z : Set Space}

/-- The containing zero set has null field bearings on the physical domain. -/
def Cheap (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (Z : Set Space) : Prop :=
  ∃ T, Z ⊆ T ∧ Cut (tests d) T ∧ Absent p q T

theorem coprime (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d) (sub : Z ⊆ locus P Q) :
    Cheap p q d Z :=
  ⟨_,sub,cut dp dq,JointCoprime.absent p q hp hq cop⟩

theorem ruled (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (C : Cut (tests d) Z)
    {f g : α → ℝ → Space} [Countable α] (sub : Z ⊆ ⋃ i, rulings (f i) (g i)) :
    Cheap p q d Z :=
  ⟨_,Subset.rfl,C,JointNull.countable _ sub fun _ => lines hp hq net ..⟩

theorem bound (h : Charged p q tests B I U g) (cheap : Cheap p q d Z) :
    6 * (hits U g I Z).card ≤ (d+1)*(d+2)*(d+3) := by
  obtain ⟨T,sub,ct,thin⟩ := cheap
  have inc : hits U g I Z ⊆ hits U g I T := by
    intro j hj
    obtain ⟨hj,x,hx,ok⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,x,hx,sub ok⟩
  exact (Nat.mul_le_mul_left 6
    ((Finset.card_le_card inc).trans (JointHits.cost h ct thin (fd _)))).trans
      (JointPolynomial.cost d)

theorem total [Fintype α] (h : Charged p q tests B I U g)
    {T : α → Set Space} {d : α → ℕ} (ok : ∀ i, Cheap p q (d i) (T i)) :
    6 * (hits U g I (⋃ i, T i)).card ≤ ∑ i, (d i+1)*(d i+2)*(d i+3) := by
  have sub : hits U g I (⋃ i, T i) ⊆ Finset.univ.biUnion fun i => hits U g I (T i) := by
    intro j hj
    obtain ⟨hj,x,hx,hit⟩ := Finset.mem_filter.mp hj
    obtain ⟨i,hi⟩ := mem_iUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hj,x,hx,hi⟩⟩
  apply (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bound h (ok i)

theorem many [Fintype α] (h : Charged p q tests B I U g)
    {T : α → Set Space} (ok : ∀ i, Cheap p q d (T i)) :
    ∃ J ⊆ I, 6*I.card ≤ Fintype.card α * (d+3)^3 + 6*J.card ∧
      ∀ j ∈ J, ∀ x ∈ U, ∀ i, g j x ∉ T i := by
  let R := hits U g I (⋃ i, T i)
  have le := total h ok
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at le
  have cap : 6*R.card ≤ Fintype.card α * (d+3)^3 := by
    apply le.trans
    apply Nat.mul_le_mul_left
    rw [pow_succ,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨I \ R,Finset.sdiff_subset,?_,?_⟩
  · have add := Finset.card_sdiff_add_card_eq_card (show R ⊆ I from Finset.filter_subset ..)
    omega
  intro j hj x hx i e
  obtain ⟨inside,miss⟩ := Finset.mem_sdiff.mp hj
  exact miss (Finset.mem_filter.mpr ⟨inside,x,hx,mem_iUnion.mpr ⟨i,e⟩⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCover
