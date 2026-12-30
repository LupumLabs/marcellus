import Max.Hypotheses.PolyMax.Sheet.Reference.Correction

/-! # Counting strict acceptances by signed discrepancy

Use the sign of the correction polynomial and the sign of its product
with the detector. A small downward shift of the latter factor treats
every tie as a rejection.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Monic Filter Topology
open Bidegree (constant)
open Orthant (strict strict_mul)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}
variable {J : Type*} [Fintype J] {χ : J → ℝ} {M : ℝ}

/-- The signed test bound at the enlarged degree including the correction. -/
def Discrepancy (j : Fin n) (E : Finset (Fin n)) (z : J → Point j E)
    (χ : J → ℝ) (M : ℝ) : Prop :=
  ∀ P ∈ block j E (23*n+24,12), (∀ i, P (z i) ≠ 0) → |∑ i, χ i * strict (P (z i))| ≤ M

private theorem realize {P : Point j E → ℝ} {b : Bidegree.Degree}
    (dP : P ∈ block j E b) (z : J → Point j E) :
    ∃ Q ∈ block j E b, (∀ i, Q (z i) ≠ 0) ∧ ∀ i, strict (Q (z i)) = strict (P (z i)) := by
  have shift : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, P (z i) - r ≠ 0 ∧
      strict (P (z i) - r) = strict (P (z i)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : 0 < P (z i)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr
      have hp : 0 < P (z i) - r := sub_pos.mpr hr
      exact ⟨hp.ne',by simp [strict,h,hp]⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : P (z i) - r < 0 := sub_neg.mpr ((le_of_not_gt h).trans_lt hr)
    exact ⟨hn.ne,by simp [strict,h,hn.not_gt]⟩
  obtain ⟨r,hr⟩ := shift.exists
  exact ⟨_,(block j E b).sub_mem dP (constant r _),fun i => (hr i).1,fun i => (hr i).2⟩

private theorem signed {z : J → Point j E} {P A : Point j E → ℝ}
    (dP : P ∈ block j E (n,0)) (dA : A ∈ block j E (16*n+20,12))
    (nz : ∀ i, P (z i) ≠ 0) (eq : ∀ i, 0 < A (z i) → χ i * strict (P (z i)) = 1)
    (bound : Discrepancy j E z χ M) :
    (∑ i, if 0 < A (z i) then (1 : ℝ) else 0) ≤ M := by
  obtain ⟨Q,dQ,nq,hq⟩ := realize dA z
  have le : ((n,0) : Bidegree.Degree) + (16*n+20,12) ≤ (23*n+24,12) := by
    refine ⟨?_,le_rfl⟩
    simp only [Prod.fst_add]
    omega
  have first := (abs_le.mp (bound P
    (Bidegree.mono ((show ((n,0) : Bidegree.Degree) ≤ (n,0) + (16*n+20,12)
      from le_self_add).trans le) dP) nz)).2
  have second := (abs_le.mp (bound _ (mul_mem dP dQ le)
    (fun i => mul_ne_zero (nz i) (nq i)))).2
  have both : 2 * (∑ i, if 0 < A (z i) then (1 : ℝ) else 0) =
      ∑ i, (χ i * strict (P (z i)) + χ i * strict (P (z i) * Q (z i))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [strict_mul (nz i) (nq i),hq,← mul_assoc]
    by_cases hit : 0 < A (z i)
    · rw [if_pos hit,show strict (A (z i)) = 1 from if_pos hit,eq i hit]
      norm_num
    rw [if_neg hit,show strict (A (z i)) = -1 from if_neg hit]
    ring
  rw [sum_add_distrib] at both
  linarith only [first,second,both]

/-- One discrepancy budget suffices for the whole block, independently
of whether the geometric cover selects it at a given point. -/
theorem block_count {z : J → Relative.Point j} (ht : 0 < t)
    (graph : ∀ i, ∃ s x, s j = true ∧ z i = Relative.lift p j t s x ∧
      χ i = ∏ k : Relative.Ratio j, polarity (s k.val))
    (hj : j ∉ E) (ref : ∀ i ∈ E, h i ∉ E) (a : Fin n → ℝ)
    (bound : Discrepancy j E (fun i => Monic.encode p j E t (z i)) χ M) :
    (∑ i, if 0 < detector p j E a h t (Monic.encode p j E t (z i)) then (1 : ℝ) else 0) ≤ M := by
  refine signed (correction_mem (p := p) (h := h) (t := t)) detector_mem ?_ ?_ bound
  · intro i
    obtain ⟨s,x,hs,hz,_⟩ := graph i
    rw [hz]
    exact (correction_lift ht hs ref).1
  intro i
  obtain ⟨s,x,hs,hz,hw⟩ := graph i
  rw [hz,hw]
  exact parity ht hs hj ref

end
end Max.Hypotheses.PolyMax.Sheet.Reference
