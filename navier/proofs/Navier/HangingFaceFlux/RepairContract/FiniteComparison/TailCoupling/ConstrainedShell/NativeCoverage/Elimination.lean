import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Traces

/-! Canonical elimination of the actual hanging, vertex, ordinary and interior traces. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial RectangularSweep RangeCertificate PhysicalStreamEdges PhysicalMovingQuotient
open RectangularSweep.Reflection (State)
open NativeUnitMass.Comparison (bubble_span)

theorem edge_recipe (q : ℝ[X]) : edgeState q = ![
    singleTensor 0 X q + singleTensor 1 (1-X) (DegreeEdgeTraceRepair.restrict q).1 +
      singleTensor 3 (1-X) (DegreeEdgeTraceRepair.restrict q).2,
    singleTensor 1 X q+singleTensor 2 (1-X) q,
    singleTensor 3 X q+singleTensor 4 (1-X) q,
    singleTensor 1 q X+singleTensor 3 q (1-X),
    singleTensor 2 q X+singleTensor 4 q (1-X)] := by
  simp only [edgeState,ramp_pos,ramp_neg]
  rfl

theorem vertex_recipe : vertexState =
    singleTensor 1 X X+singleTensor 2 (1-X) X+singleTensor 3 X (1-X)+singleTensor 4 (1-X) (1-X) := by
  simp only [vertexState,ramp_pos,ramp_neg]
  rfl

def edgeMap (r : Fin 5) : ℝ[X] →ₗ[ℝ] State where
  toFun q := edgeState q r
  map_add' q v := by
    apply view_injective
    ext c s t
    fin_cases r <;> simp [edge_recipe,view_singleTensor,eval_add,mul_add,add_mul] <;>
      split_ifs <;> ring
  map_smul' a q := by
    apply view_injective
    ext c s t
    fin_cases r <;> simp [edge_recipe,view_singleTensor,eval_smul,smul_eq_mul] <;>
      split_ifs <;> ring

theorem edge_capped {p : ℕ} (hp : 1 ≤ p) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ p) (r : Fin 5) :
    edgeState q r ∈ capped p := by
  obtain ⟨hl,hu⟩ := DegreeEdgeTraceRepair.restrict_mem_degree hq
  obtain ⟨hx,hy⟩ := affine_caps p hp
  fin_cases r <;> rw [edge_recipe] <;> dsimp <;>
    repeat first | apply Submodule.add_mem | exact single_mem _ hx hq | exact single_mem _ hy hq |
      exact single_mem _ hy hl | exact single_mem _ hy hu | exact single_mem _ hq hx | exact single_mem _ hq hy

theorem vertex_capped {p : ℕ} (hp : 1 ≤ p) : vertexState ∈ capped p := by
  obtain ⟨hx,hy⟩ := affine_caps p hp
  rw [vertex_recipe]
  exact add_mem (add_mem (add_mem (single_mem _ hx hx) (single_mem _ hy hx)) (single_mem _ hx hy))
    (single_mem _ hy hy)

theorem field_capped {n : ℕ} {u : State} (hu : u ∈ capped (n+1)) :
    Reflection.field u ∈ (evaluate n).range := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨c,f,g,hf,hg,rfl⟩ := hu
    exact ⟨_,(rotTensor_eq_evaluate c hf hg).symm⟩
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu

abbrev target (n : ℕ) := streamSpan n ⊔ (evaluate n).range

theorem edge_target (n : ℕ) {q : ℝ[X]} (hq : q ∈ degreeLE ℝ (n+2))
    (h₀ : q.eval 0=0) (h₁ : q.eval 1=0) (r : Fin 5) : Reflection.field (edgeState q r) ∈ target n := by
  let S := ((target n).comap Reflection.field).comap (edgeMap r)
  change q ∈ S
  apply bubble_span (n+1) S _ q (natDegree_le_of_degree_le (mem_degreeLE.mp hq)) h₀ h₁
  intro j hj
  change Reflection.field (edgeState (PhysicalTerminal.bubble j) r) ∈ target n
  rw [bubble_eq_J]
  by_cases e : j=n
  · subst j
    exact (le_sup_left : streamSpan n ≤ target n) (Submodule.subset_span ⟨Sum.inr r,rfl⟩ : edge (J (n+2)) r ∈ streamSpan n)
  · apply (le_sup_right : (evaluate n).range ≤ target n)
    apply field_capped (edge_capped (by omega) _ r)
    exact mem_degreeLE.mpr ((mem_degreeLE.mp (J_degree _)).trans (by exact_mod_cast (show j+2≤n+1 by omega)))

theorem corners {u : State} (hg : u ∈ Reflection.Glued) (hc : ∀ t ∈ unit, view u 0 1 t=0)
    (hv : view u 1 1 1=0) (c : Fin 5) :
    view u c 0 0=0 ∧ view u c 0 1=0 ∧ view u c 1 0=0 ∧ view u c 1 1=0 := by
  have z : (0:ℝ) ∈ unit := by constructor <;> norm_num
  have o : (1:ℝ) ∈ unit := by constructor <;> norm_num
  have m : (1/2:ℝ) ∈ unit := by constructor <;> norm_num
  obtain ⟨w0,s0,n0,l0,r0,e0,f0,g0,h0,a0,b0,c0,d0,e0',f0'⟩ := (glued_iff u).1 hg 0 z
  obtain ⟨w1,s1,n1,l1,r1,e1,f1,g1,h1,a1,b1,c1,d1,e1',f1'⟩ := (glued_iff u).1 hg 1 o
  have midpoint := hc _ m
  have low := hc _ z
  have high := hc _ o
  norm_num at a0 b0 a1 b1
  fin_cases c
  · exact ⟨w0,w1,low,high⟩
  · exact ⟨l0,a1.symm.trans midpoint,l1,hv⟩
  · exact ⟨r0,c1.symm.trans hv,r1,e1⟩
  · exact ⟨b0.symm.trans midpoint,h0,f1'.symm.trans hv,h1⟩
  · exact ⟨d0.symm.trans (c1.symm.trans hv),g0,f0,f1⟩

theorem view_hanging (q : ℝ[X]) (c : Fin 5) (s t : ℝ) : view (edgeState q 0) c s t =
    ![s*q.eval t,(1-s)*q.eval (t/2),0,(1-s)*q.eval ((1+t)/2),0] c := by
  fin_cases c <;> simp [edge_recipe,view_singleTensor,(restrict_values q t).1,(restrict_values q t).2]

theorem view_vertex (c : Fin 5) (s t : ℝ) : view vertexState c s t =
    ![0,s*t,(1-s)*t,s*(1-t),(1-s)*(1-t)] c := by
  fin_cases c <;> simp [vertex_recipe,view_singleTensor]

def ordinary (a b d e : ℝ[X]) : State :=
  edgeState a 1+edgeState b 2+edgeState d 3+edgeState e 4

theorem view_ordinary (a b d e : ℝ[X]) (c : Fin 5) (s t : ℝ) : view (ordinary a b d e) c s t =
    ![0,s*a.eval t+t*d.eval s,(1-s)*a.eval t+t*e.eval s,
      s*b.eval t+(1-t)*d.eval s,(1-s)*b.eval t+(1-t)*e.eval s] c := by
  fin_cases c <;> simp [ordinary,edge_recipe,view_singleTensor] <;> ring

theorem ordinary_remainder (n : ℕ) {u : State} (hu : u ∈ capped (n+2)) (hg : u ∈ Reflection.Glued)
    (hc : ∀ t ∈ unit, view u 0 1 t=0) (hv : view u 1 1 1=0) :
    Reflection.field u ∈ target n := by
  obtain ⟨a,ha,ea⟩ := (slices hu 1 1).1
  obtain ⟨b,hb,eb⟩ := (slices hu 3 1).1
  obtain ⟨d,hd,ed⟩ := (slices hu 1 1).2
  obtain ⟨e,he,ee⟩ := (slices hu 2 1).2
  have cp := corners hg hc hv
  have a₀ : a.eval 0=0 := (ea 0).trans (cp 1).2.2.1
  have a₁ : a.eval 1=0 := (ea 1).trans (cp 1).2.2.2
  have b₀ : b.eval 0=0 := (eb 0).trans (cp 3).2.2.1
  have b₁ : b.eval 1=0 := (eb 1).trans (cp 3).2.2.2
  have d₀ : d.eval 0=0 := (ed 0).trans (cp 1).2.1
  have d₁ : d.eval 1=0 := (ed 1).trans (cp 1).2.2.2
  have e₀ : e.eval 0=0 := (ee 0).trans (cp 2).2.1
  have e₁ : e.eval 1=0 := (ee 1).trans (cp 2).2.2.2
  let w := ordinary a b d e
  have cw : w ∈ capped (n+2) := add_mem (add_mem (add_mem (edge_capped (by omega) ha 1)
    (edge_capped (by omega) hb 2)) (edge_capped (by omega) hd 3)) (edge_capped (by omega) he 4)
  have mw : Reflection.field w ∈ target n := by
    dsimp only [w,ordinary]
    simp only [map_add]
    exact add_mem (add_mem (add_mem (edge_target n ha a₀ a₁ 1) (edge_target n hb b₀ b₁ 2))
      (edge_target n hd d₀ d₁ 3)) (edge_target n he e₀ e₁ 4)
  have hz : ZeroFaces (u-w) := by
    apply zero_faces_of_unit (sub_mem hu cw)
    intro c t ht
    have R := (glued_iff u).1 hg t ht
    have lo := hc (t/2) (by obtain ⟨l,h⟩ := ht; constructor <;> linarith)
    have hi := hc ((1+t)/2) (by obtain ⟨l,h⟩ := ht; constructor <;> linarith)
    fin_cases c <;>
      simp [w,view_ordinary,a₀,a₁,b₀,b₁,d₀,d₁,e₀,e₁,ea,eb,ed,ee,R.coarseWest,hc t ht,
        R.coarseSouth,R.coarseNorth,R.lowLeftSouth,R.lowRightSouth,R.lowRightEast,R.highRightEast,
        R.highRightNorth,R.highLeftNorth,← R.hangLow,← R.hangHigh,lo,hi,← R.verticalLow,
        ← R.horizontalRight,R.verticalHigh,← R.horizontalLeft]
  have rem : Reflection.field (u-w) ∈ target n := (le_sup_left : streamSpan n ≤ target n) (zero_faces_mem n (sub_mem hu cw) hz)
  simpa only [map_sub,sub_add_cancel] using add_mem rem mw

/-- Every glued intact-cell stream at the registered degree pairs with terminal fields through
the existing bubbles and five top-edge columns. -/
theorem capped_glued_field (n : ℕ) {u : State} (hu : u ∈ capped (n+2)) (hg : u ∈ Reflection.Glued) :
    Reflection.field u ∈ streamSpan n ⊔ (evaluate n).range := by
  obtain ⟨q,hq,eqn⟩ := (slices hu 0 1).1
  have root := (glued_iff u).1 hg 1 (by constructor <;> norm_num)
  have q₀ : q.eval 0=0 := (eqn 0).trans root.coarseSouth
  have q₁ : q.eval 1=0 := (eqn 1).trans root.coarseNorth
  let w := u-edgeState q 0
  let a := view w 1 1 1
  let v := w-a • vertexState
  have cv : v ∈ capped (n+2) := sub_mem (sub_mem hu (edge_capped (by omega) hq 0))
    (Submodule.smul_mem _ _ (vertex_capped (by omega)))
  have gv : v ∈ Reflection.Glued := sub_mem (sub_mem hg (edgeState_glued q₀ q₁ 0))
    (Submodule.smul_mem _ _ vertexState_glued)
  have hc (t : ℝ) (_ : t ∈ unit) : view v 0 1 t=0 := by
    simp [v,w,view_vertex,view_hanging,eqn]
  have hv : view v 1 1 1=0 := by simp [v,a,view_vertex]
  have mv := ordinary_remainder n cv gv hc hv
  have mt : a • Reflection.field vertexState ∈ target n := Submodule.smul_mem _ _ <|
    (le_sup_right : (evaluate n).range ≤ target n) (field_capped (vertex_capped (by omega)))
  have mh := edge_target n hq q₀ q₁ 0
  simpa only [v,w,map_sub,map_smul,sub_add_cancel] using add_mem (add_mem mv mt) mh

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
