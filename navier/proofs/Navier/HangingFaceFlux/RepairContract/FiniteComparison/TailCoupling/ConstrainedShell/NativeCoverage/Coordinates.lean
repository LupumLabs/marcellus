import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.Comparison

/-! Tensor streams on the intact cells, their reference traces and the cell-interior remainder. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial RectangularSweep RangeCertificate PhysicalStreamEdges PhysicalMovingQuotient
open NativeUnitMass.Comparison (bubble_span)
open RectangularSweep.Reflection (State square)
open PhysicalTerminal (bubble)

abbrev Reference := Fin 5 → ℝ → ℝ → ℝ

def view : State →ₗ[ℝ] Reference where
  toFun u c s t := let K := square (packetCellToSweep c)
    (u (packetCellToSweep c)).val ⟨K.left+K.side*s,K.bottom+K.side*t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem view_injective : Function.Injective view := by
  intro u v h
  funext d
  apply Subtype.ext
  funext z
  obtain ⟨c,rfl⟩ := packetCellToSweep.surjective d
  let K := square (packetCellToSweep c)
  have hv := congrFun (congrFun (congrFun h c) ((z.re-K.left)/K.side)) ((z.im-K.bottom)/K.side)
  change (u _).val ⟨K.left+K.side*((z.re-K.left)/K.side),K.bottom+K.side*((z.im-K.bottom)/K.side)⟩ = _ at hv
  simpa [mul_div_cancel₀ _ K.side_pos.ne',mul_comm K.side,div_mul_cancel₀ _ K.side_pos.ne',view,K] using hv

def singleTensor (c : Fin 5) (f g : ℝ[X]) : State :=
  Pi.single (packetCellToSweep c) (tensorStream c f g)

theorem field_singleTensor (c : Fin 5) (f g : ℝ[X]) :
    Reflection.field (singleTensor c f g) = rotTensor c f g := rfl

theorem view_singleTensor (c d : Fin 5) (f g : ℝ[X]) (s t : ℝ) :
    view (singleTensor c f g) d s t = if d=c then f.eval s*g.eval t else 0 := by
  by_cases h : d=c
  · subst d
    let K := square (packetCellToSweep c)
    simp only [view,LinearMap.coe_mk,AddHom.coe_mk,singleTensor,Pi.single_eq_same,if_true]
    change f.eval ((K.left+K.side*s-K.left)/K.side)*g.eval ((K.bottom+K.side*t-K.bottom)/K.side) = _
    rw [add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel_left₀ _ K.side_pos.ne',
      mul_div_cancel_left₀ _ K.side_pos.ne']
  · simp [view,singleTensor,h]

def tensorMap (c : Fin 5) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] State :=
  LinearMap.mk₂ ℝ (singleTensor c)
    (fun f g h => view_injective (by ext d s t; simp [view_singleTensor,eval_add,add_mul]; split <;> ring))
    (fun a f g => view_injective (by ext d s t; simp [view_singleTensor,eval_smul,smul_eq_mul]; split <;> ring))
    (fun f g h => view_injective (by ext d s t; simp [view_singleTensor,eval_add,mul_add]; split <;> ring))
    (fun a f g => view_injective (by ext d s t; simp [view_singleTensor,eval_smul,smul_eq_mul]; split <;> ring))

def capped (p : ℕ) := Submodule.span ℝ
  {u : State | ∃ (c : Fin 5) (f g : ℝ[X]), f ∈ degreeLE ℝ p ∧ g ∈ degreeLE ℝ p ∧ u=singleTensor c f g}

theorem single_mem {p : ℕ} (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ p) (hg : g ∈ degreeLE ℝ p) : singleTensor c f g ∈ capped p :=
  Submodule.subset_span ⟨c,f,g,hf,hg,rfl⟩

def clearEnds (f : ℝ[X]) : ℝ[X] := f-f.eval 0 • (1-X)-f.eval 1 • X

theorem clearEnds_zero (f : ℝ[X]) : (clearEnds f).eval 0=0 ∧ (clearEnds f).eval 1=0 := by
  simp [clearEnds,eval_smul,smul_eq_mul]

theorem affine_caps (p : ℕ) (hp : 1 ≤ p) : (X:ℝ[X]) ∈ degreeLE ℝ p ∧ (1-X:ℝ[X]) ∈ degreeLE ℝ p := by
  have hX : (X:ℝ[X]) ∈ degreeLE ℝ p := mem_degreeLE.mpr (degree_X_le.trans (by exact_mod_cast hp))
  exact ⟨hX,(degreeLE ℝ p).sub_mem (mem_degreeLE.mpr (by simp)) hX⟩

theorem clearEnds_caps {p : ℕ} (hp : 1 ≤ p) {f : ℝ[X]} (hf : f ∈ degreeLE ℝ p) :
    clearEnds f ∈ degreeLE ℝ p :=
  (degreeLE ℝ p).sub_mem ((degreeLE ℝ p).sub_mem hf ((degreeLE ℝ p).smul_mem _ (affine_caps p hp).2))
    ((degreeLE ℝ p).smul_mem _ (affine_caps p hp).1)

theorem bubble_eq_J (j : ℕ) : bubble j = J (j+2) := by
  simp [bubble,J,L,Strip.increasingMode,DegreeEdgeTraceRepair.mode,EndpointRecovery.mode,
    EndpointRecovery.rescale,smul_eq_C_mul]

theorem endpoint_tensor_mem (n : ℕ) (c : Fin 5) {f g : ℝ[X]}
    (hf : f ∈ degreeLE ℝ (n+2)) (hg : g ∈ degreeLE ℝ (n+2))
    (f0 : f.eval 0=0) (f1 : f.eval 1=0) (g0 : g.eval 0=0) (g1 : g.eval 1=0) :
    Reflection.field (singleTensor c f g) ∈ streamSpan n := by
  let S := (streamSpan n).comap Reflection.field
  have right (i : Fin (n+1)) : singleTensor c (bubble i) g ∈ S := by
    apply bubble_span (n+1) (S.comap (tensorMap c (bubble i)))
      (fun j hj => ?_) g (natDegree_le_of_degree_le (mem_degreeLE.mp hg)) g0 g1
    change Reflection.field (singleTensor c (bubble i) (bubble j)) ∈ streamSpan n
    rw [field_singleTensor,← rotBubble_eq_rotTensor n c i ⟨j,hj⟩]
    exact Submodule.subset_span ⟨Sum.inl (c,i,⟨j,hj⟩),rfl⟩
  exact bubble_span (n+1) (S.comap ((tensorMap c).flip g)) (fun j hj => right ⟨j,hj⟩)
    f (natDegree_le_of_degree_le (mem_degreeLE.mp hf)) f0 f1

/-- Subtract the linear interpolant in each coordinate. -/
def interior : Reference →ₗ[ℝ] Reference :=
  let removeFirst : Reference →ₗ[ℝ] Reference := {
    toFun u c s t := u c s t-(1-s)*u c 0 t-s*u c 1 t
    map_add' u v := by ext c s t; simp; ring
    map_smul' a u := by ext c s t; simp; ring }
  let removeSecond : Reference →ₗ[ℝ] Reference := {
    toFun u c s t := u c s t-(1-t)*u c s 0-t*u c s 1
    map_add' u v := by ext c s t; simp; ring
    map_smul' a u := by ext c s t; simp; ring }
  removeSecond.comp removeFirst

theorem interior_tensor (c : Fin 5) (f g : ℝ[X]) : interior (view (singleTensor c f g)) =
    view (singleTensor c (clearEnds f) (clearEnds g)) := by
  ext d s t
  simp only [interior,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,view_singleTensor,
    clearEnds,eval_sub,eval_smul,eval_X,eval_one,smul_eq_mul]
  split <;> ring

theorem interior_lift (n : ℕ) {u : State} (hu : u ∈ capped (n+2)) :
    ∃ b : State, view b = interior (view u) ∧ Reflection.field b ∈ streamSpan n := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨c,f,g,hf,hg,rfl⟩ := hu
    exact ⟨_,(interior_tensor c f g).symm,endpoint_tensor_mem n c
      (clearEnds_caps (p := n+2) (by omega) hf) (clearEnds_caps (p := n+2) (by omega) hg)
      (clearEnds_zero f).1 (clearEnds_zero f).2 (clearEnds_zero g).1 (clearEnds_zero g).2⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨b,hb,mb⟩ := hu
    obtain ⟨e,he,me⟩ := hv
    exact ⟨b+e,by rw [map_add,map_add,map_add,hb,he],by rw [map_add]; exact add_mem mb me⟩
  | smul a u _ hu =>
    obtain ⟨b,hb,mb⟩ := hu
    exact ⟨a • b,by rw [map_smul,map_smul,map_smul,hb],by rw [map_smul]; exact Submodule.smul_mem _ a mb⟩

def ZeroFaces (u : State) : Prop := ∀ c t, view u c 0 t=0 ∧ view u c 1 t=0 ∧
  view u c t 0=0 ∧ view u c t 1=0

theorem zero_faces_mem (n : ℕ) {u : State} (hu : u ∈ capped (n+2)) (hz : ZeroFaces u) :
    Reflection.field u ∈ streamSpan n := by
  obtain ⟨b,hb,hm⟩ := interior_lift n hu
  have eqn : interior (view u) = view u := by
    ext c s t
    simp [interior,(hz c _).1,(hz c _).2.1,(hz c _).2.2.1,(hz c _).2.2.2]
  exact (view_injective (hb.trans eqn)) ▸ hm

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
