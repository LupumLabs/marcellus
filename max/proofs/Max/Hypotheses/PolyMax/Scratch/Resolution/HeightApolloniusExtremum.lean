import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusZeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # One isolated critical point per occupied real sheet

A barrier is positive at a chosen observation and vanishes on the
boundary of the live locus. A compact positive superlevel within that
sheet has a peak. If the tangential derivative vanished identically,
the entire sheet would be compact, contradicting its open coordinate
projection. No choices of distinct critical values are required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExtremum

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet HeightApolloniusVelocity
open HeightApolloniusZeros MvPolynomial Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {P Q W B : Poly} {k : Fin 3} {x : Point} {K : Set Point}

theorem compact (hx : x ∈ locus P Q W k) (start : 0 < eval x B) (box : IsCompact K)
    (live : ∀ y, 0 < eval y B → y ∈ K ∧ eval y (normal P Q k) ≠ 0 ∧ eval y W ≠ 0) :
    IsCompact (sheet P Q W k x ∩ {y | eval x B ≤ eval y B}) := by
  let L := sheet P Q W k x
  let U := {y | eval x B ≤ eval y B}
  have sub : L ⊆ locus P Q W k := connectedComponentIn_subset ..
  refine box.of_isClosed_subset (isClosed_of_closure_subset fun y hy => ?_)
    (fun y h => (live y (start.trans_le h.2)).1)
  have hi : y ∈ U := closure_minimal (inter_subset_right (s := L))
    (isClosed_le continuous_const B.continuous_eval) hy
  have near : y ∈ closure L := closure_mono inter_subset_left hy
  have eq {A : Poly} (h : ∀ z ∈ L, eval z A = 0) : eval y A = 0 :=
    closure_minimal (t := {z | eval z A = 0}) (fun z hz => h z hz)
      (isClosed_eq A.continuous_eval continuous_const) near
  have good : y ∈ locus P Q W k :=
    ⟨eq (fun _ h => (sub h).1),eq (fun _ h => (sub h).2.1),
      (live _ (start.trans_le hi)).2⟩
  have conn : IsPreconnected (insert y L) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..)
      (insert_subset near subset_closure)
  exact ⟨conn.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset good sub) (mem_insert ..),hi⟩

theorem peak (hx : x ∈ locus P Q W k) (start : 0 < eval x B) (box : IsCompact K)
    (live : ∀ y, 0 < eval y B → y ∈ K ∧ eval y (normal P Q k) ≠ 0 ∧ eval y W ≠ 0) :
    ∃ y ∈ sheet P Q W k x, Isolated P Q (tangent (normal P Q) B) y := by
  let L := sheet P Q W k x
  let U := L ∩ {y | eval x B ≤ eval y B}
  have ck : IsCompact U := compact hx start box live
  have mem : x ∈ U := ⟨mem_connectedComponentIn hx,show eval x B ≤ eval x B from le_rfl⟩
  obtain ⟨I,f,C,left,right⟩ := chart P Q W k x
  obtain ⟨y,hy,top⟩ := ck.exists_isMaxOn ⟨x,mem⟩ B.continuous_eval.continuousOn
  obtain ⟨ht,atY⟩ := right y hy.1
  have max : IsLocalMax (observe f B) (y k) := by
    filter_upwards [C.op.eventually_mem ht] with t ht'
    change eval (f t) B ≤ eval (f (y k)) B
    rw [atY]
    exact (le_total (eval x B) (eval (f t) B)).elim
      (fun le => top ⟨left t ht',le⟩) (fun le => le.trans hy.2)
  have d := max.hasDerivAt_eq_zero (slope C ht B)
  have cut := (div_eq_zero_iff.mp d).resolve_right (C.live _ ht)
  refine ⟨y,hy.1,atY ▸ cuts C ?seen ht cut⟩
  by_contra! none
  have der (s : ℝ) (hs : s ∈ I) : HasDerivAt (observe f B) 0 s := by
    simpa only [none s hs,zero_div] using slope C hs B
  have all (s : ℝ) (hs : s ∈ I) : f s ∈ U := by
    have eq := C.op.is_const_of_deriv_eq_zero C.con
      (fun z hz => (der z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (der z hz).deriv) hs ht
    change eval (f s) B = eval (f (y k)) B at eq
    rw [atY] at eq
    exact ⟨left _ hs,le_trans hy.2 eq.symm.le⟩
  obtain ⟨z,hz,last⟩ := ck.exists_isMaxOn ⟨x,mem⟩ (projected k).continuousOn
  have high : IsLocalMax (fun t : ℝ => t) (z k) := by
    filter_upwards [C.op.eventually_mem (right _ hz.1).1] with s hs
    exact (C.right s hs).symm.le.trans (last (all s hs))
  exact one_ne_zero (high.hasDerivAt_eq_zero (hasDerivAt_id' _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExtremum
