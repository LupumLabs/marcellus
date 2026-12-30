import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFace
import Max.Hypotheses.PolyMax.Resolution.HeightApolloniusBarrier

/-! # Polynomial count for a countable transverse cut of the critical locus

The projection coordinate can change from point to point. The cost
counts all real components, singular zeros of the spatial determinant
and all repeated choices of sites in its expansion. Countability of
the locally full cut is upgraded to an explicit finite bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCritical

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial JointBlocks
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusSheet
open Resolution.HeightApolloniusCount Resolution.HeightApolloniusVelocity
open Set Filter Topology MeasureTheory MvPolynomial
open JointFace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}

def price (n d : ℕ) :=
  3 * (HeightApolloniusCount.price (d+6) (n^3) * HeightApolloniusBarrier.charge d (2*n))

theorem finite (h : Full p q P Q S) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (T : Finset Space) (sub : (T : Set Space) ⊆ S) : T.card ≤ price n d := by
  classical
  let B := T.image vec.symm
  have rep {z : Point} (hz : z ∈ B) : vec z ∈ S := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [vec.apply_symm_apply]
    exact sub hy
  let A := fun i => B.filter fun z => z ∈ HeightApolloniusSheet.locus P Q (guard p) i
  have cap (i : Fin 3) : (A i).card ≤ HeightApolloniusCount.price (d+6) (n^3) *
      HeightApolloniusBarrier.charge d (2*n) := by
    apply HeightApolloniusBarrier.count dp dq (guard_degree p) (A i) (k := i)
      (fun _ e => (Finset.mem_filter.mp e).2)
    intro I f G live U hit
    exact JointFace.count h G dp dq live U fun s hs =>
      ⟨(hit s hs).1,rep (Finset.mem_filter.mp (hit s hs).2).1⟩
  have cover : B ⊆ Finset.univ.biUnion A := by
    intro z hz
    have eq := h.equations (rep hz)
    have tr := h.transverse _ (rep hz)
    rw [JointPolynomial.locus,mem_setOf_eq,vec.symm_apply_apply] at eq
    rw [vec.symm_apply_apply] at tr
    obtain ⟨i,hi⟩ := tr
    have off := (clear z p).mpr (h.physical _ (rep hz)).1
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hz,eq.1,eq.2,hi,off⟩⟩
  have size : B.card = T.card := Finset.card_image_of_injective _ vec.symm.injective
  rw [← size]
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun i _ => cap i)).trans_eq (by simp [price])

theorem bound (h : Full p q P Q S) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d) :
    S.encard ≤ (↑(price n d) : ℕ∞) := by
  by_contra! high
  have step : ((price n d + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr high
  obtain ⟨T,sub,size⟩ := exists_subset_encard_eq step
  have fin := finite_of_encard_eq_coe size
  have le := finite h dp dq fin.toFinset (by simpa using sub)
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at size
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCritical
