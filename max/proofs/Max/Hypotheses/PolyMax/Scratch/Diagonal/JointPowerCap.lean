import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPower

/-! # Counting every spatial component of a power-sum level cut

The second factor depends on the number of poles rather than the
number of terms. For transport to the angular estimate we can use
any N at least the pole count with at least the cube root of the
term count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerCap

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial JointBlocks
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusSheet
open Resolution.HeightApolloniusCount Resolution.HeightApolloniusVelocity
open Set Filter Topology MeasureTheory MvPolynomial
open JointPower

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n N d H : ℕ} {p : Fin n → Space} {S : Set Space}
  {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ} {g : Space → ℝ}

def cost (n a d : ℕ) :=
  3 * (HeightApolloniusCount.price (d+6) a * HeightApolloniusBarrier.charge d (2*n))

theorem compare {a : ℕ} (hn : n ≤ N) (ha : a ≤ N^3) (d : ℕ) :
    cost n a d ≤ JointCritical.price N d := by
  unfold cost JointCritical.price HeightApolloniusCount.price Curve.budget
    HeightApolloniusBarrier.charge
  gcongr

theorem finite (A : System ι p g H) (high : H ≤ d+6) (h : Cut p g P Q S)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (T : Finset Space) (sub : (T : Set Space) ⊆ S) :
    T.card ≤ cost n (Fintype.card ι) d := by
  classical
  let B := T.image vec.symm
  have rep {z : Point} (hz : z ∈ B) : vec z ∈ S := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [vec.apply_symm_apply]
    exact sub hy
  let U := fun i => B.filter fun z => z ∈ HeightApolloniusSheet.locus P Q (guard p) i
  have cap (i : Fin 3) : (U i).card ≤ HeightApolloniusCount.price (d+6) (Fintype.card ι) *
      HeightApolloniusBarrier.charge d (2*n) := by
    apply HeightApolloniusBarrier.count dp dq (guard_degree p) (U i) (k := i)
      (fun _ e => (Finset.mem_filter.mp e).2)
    intro I f G live U hit
    exact JointPower.count A high h G dp dq live U fun s hs =>
      ⟨(hit s hs).1,rep (Finset.mem_filter.mp (hit s hs).2).1⟩
  have cover : B ⊆ Finset.univ.biUnion U := by
    intro z hz
    have eq := h.equations (rep hz)
    have tr := h.transverse _ (rep hz)
    rw [JointPolynomial.locus,mem_setOf_eq,vec.symm_apply_apply] at eq
    rw [vec.symm_apply_apply] at tr
    obtain ⟨i,hi⟩ := tr
    have off := (clear z p).mpr (h.off _ (rep hz))
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hz,eq.1,eq.2,hi,off⟩⟩
  have size : B.card = T.card := Finset.card_image_of_injective _ vec.symm.injective
  rw [← size]
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun i _ => cap i)).trans_eq (by simp [cost])

theorem bound (A : System ι p g H) (high : H ≤ d+6) (h : Cut p g P Q S)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d) :
    S.encard ≤ (↑(cost n (Fintype.card ι) d) : ℕ∞) := by
  by_contra! big
  have step : ((cost n (Fintype.card ι) d + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr big
  obtain ⟨T,sub,size⟩ := exists_subset_encard_eq step
  have fin := finite_of_encard_eq_coe size
  have le := finite A high h dp dq fin.toFinset (by simpa using sub)
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at size
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerCap
