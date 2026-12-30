import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTrace
import Mathlib.Data.Set.Card.Arithmetic

/-! # Charging whole graph components to the two spheres

Each occupied real component has a leftmost parameter in the
frontier, including components consisting of just one parameter.
Thus a fixed cost per component is paid at most four times.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPiece

open Electrostatics RayPruneSectionGraph RayPruneSectionTrace Set Metric
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R u : ℝ} {A : Set ℝ}

theorem least (cp : IsCompact A) (hu : u ∈ A) :
    ∃ v ∈ frontier A, u ∈ connectedComponentIn A v := by
  have self := mem_connectedComponentIn hu
  have sub := connectedComponentIn_subset A u
  have pre : IsPreconnected (connectedComponentIn A u) := isPreconnected_connectedComponentIn
  have cl : IsClosed (connectedComponentIn A u) :=
    isClosed_of_closure_subset (pre.closure.subset_connectedComponentIn
      (subset_closure self) (closure_minimal sub cp.isClosed))
  obtain ⟨v,hv,low⟩ := (cp.of_isClosed_subset cl sub).exists_isMinOn
    ⟨u,self⟩ continuousOn_id
  have eq := connectedComponentIn_eq hv
  refine ⟨v,⟨subset_closure (sub hv),?_⟩,eq ▸ self⟩
  intro hi
  obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have bar : Icc (v-ε/2) v ⊆ A := by
    intro t ht
    apply inside
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have same := isPreconnected_Icc.subset_connectedComponentIn
    (right_mem_Icc.mpr (by linarith : v-ε/2 ≤ v)) bar
  rw [← eq] at same
  have bad : v ≤ v-ε/2 := low (same (left_mem_Icc.mpr (by linarith)))
  linarith

theorem four (h : Complete f r R) {T : Set ℝ} (sub : T ⊆ patch f r R)
    (cap : ∀ v ∈ frontier (patch f r R),
      (T ∩ connectedComponentIn (patch f r R) v).encard ≤ d) :
    T.encard ≤ ↑(4*d : ℕ) := by
  let S := frontier (patch f r R)
  have edge : S.encard ≤ ↑(4 : ℕ) := by simpa using boundary h
  letI := (finite_of_encard_le_coe edge).fintype
  let B (v : S) := T ∩ connectedComponentIn (patch f r R) v.val
  have cover : T ⊆ ⋃ v : S, B v := by
    intro t ht
    obtain ⟨v,hv,mem⟩ := least (compact h) (sub ht)
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,ht,mem⟩
  have size : Fintype.card S ≤ 4 := by
    rw [encard_eq_coe_toFinset_card S] at edge
    simpa using ENat.coe_le_coe.mp edge
  apply (encard_mono cover).trans ((encard_iUnion_le_of_fintype B).trans _)
  apply (Finset.sum_le_sum (fun v _ => cap v.val v.property)).trans
  simpa using (ENat.coe_le_coe.mpr (Nat.mul_le_mul_right d size))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPiece
