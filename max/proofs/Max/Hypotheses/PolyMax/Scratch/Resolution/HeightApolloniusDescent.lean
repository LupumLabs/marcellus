import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOmit
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCross

/-! # Removing derivative multiplicities on the sample

For each nonzero equation take a single chain of partial derivatives
ending in a nonzero constant. At any zero, the last consecutive
vanishing member has nonzero gradient. If the equation omits a
coordinate, the entire chain omits that coordinate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDescent

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusOmit
open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {α : Type*} {y : α → Point} {P Q : Poly} {x : Point} {j l k : Fin 3} {N : ℕ}

theorem chain {P : Poly} (hp : P ≠ 0) (zero : pderiv k P = 0) :
    ∃ T : Finset Poly, T.card ≤ P.totalDegree ∧
      (∀ A ∈ T, A.totalDegree ≤ P.totalDegree ∧ pderiv k A = 0) ∧
      ∀ x : Point, eval x P = 0 →
        ∃ A ∈ T, eval x A = 0 ∧ ∃ i, eval x (pderiv i A) ≠ 0 := by
  classical
  by_cases pos : 0 < P.totalDegree
  · obtain ⟨i,nz,lower⟩ := HarmonicForm.exists_partial pos
    have same : pderiv k (pderiv i P) = 0 := by
      rw [HarmonicForm.partial_comm,zero,map_zero]
    obtain ⟨T,cap,good,cover⟩ := chain nz same
    refine ⟨insert P T,(card_insert_le ..).trans (by omega),?_,?_⟩
    · intro A h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨le_rfl,zero⟩
      exact ⟨(good A h).1.trans (by omega),(good A h).2⟩
    intro x h
    by_cases miss : eval x (pderiv i P) = 0
    · obtain ⟨A,hA,small,high⟩ := cover x miss
      exact ⟨A,mem_insert_of_mem hA,small,high⟩
    exact ⟨P,mem_insert_self ..,h,i,miss⟩
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos pos)
  refine ⟨∅,by simp,by simp,fun z hz => False.elim (hp ?_)⟩
  rw [eq,eval_C] at hz
  exact eq.trans (by rw [hz,map_zero])
termination_by P.totalDegree
decreasing_by omega

theorem table (low : Thin y N) (k : Fin 3) :
    ∃ T : Finset Poly, T.card ≤ N+1 ∧
      (∀ A ∈ T, A.totalDegree ≤ N+1 ∧ pderiv k A = 0) ∧
      ∀ z, ∃ A ∈ T, eval (y z) A = 0 ∧ ∃ i, eval (y z) (pderiv i A) ≠ 0 := by
  obtain ⟨A,nz,deg,zero,hit⟩ := omit_coord low k
  obtain ⟨T,size,good,get⟩ := chain nz zero
  exact ⟨T,size.trans deg,fun B h => ⟨(good B h).1.trans deg,(good B h).2⟩,
    fun z => get _ (hit z)⟩

theorem independent (a : eval x (pderiv j P) ≠ 0) (b : pderiv j Q = 0)
    (c : eval x (pderiv l Q) ≠ 0) : Transverse P Q x := by
  have ne : eval x (minor P Q j l) ≠ 0 := by
    rw [minor,b,mul_zero,sub_zero,map_mul]
    exact mul_ne_zero a c
  by_contra! bad
  have all (r : Fin 3) : eval x (normal P Q r) = 0 := not_not.mp fun hn => bad ⟨r,hn⟩
  have h0 : eval x (minor P Q 1 2) = 0 := all 0
  have h1 : eval x (minor P Q 2 0) = 0 := all 1
  have h2 : eval x (minor P Q 0 1) = 0 := all 2
  simp only [minor,map_sub,map_mul,sub_eq_zero] at h0 h1 h2
  apply ne
  rw [minor,map_sub,map_mul,map_mul,sub_eq_zero]
  fin_cases j <;> fin_cases l <;>
    first | rfl | exact h0 | exact h1 | exact h2 |
      exact h0.symm | exact h1.symm | exact h2.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDescent
