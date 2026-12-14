import Navier.HangingFaceFlux.RepairContract.RectangularSweep
import Navier.HangingFaceFlux.FrozenTrace.Flux

/-! Piecewise C¹ streams on the physical five-cell patch, with the measured L² curl. -/

open MeasureTheory InnerProductSpace Set

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
open FrozenTrace (Square)
noncomputable section

def smooth : Submodule ℝ (ℂ → ℝ) where
  carrier := {u | ContDiff ℝ 1 u}
  zero_mem' := (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => (0 : ℝ)))
  add_mem' := fun {a b} ha hb => (show ContDiff ℝ 1 a from ha).add (show ContDiff ℝ 1 b from hb)
  smul_mem' := fun a u hu => (show ContDiff ℝ 1 u from hu).const_smul a

abbrev Stream := ↥smooth
theorem stream_smooth (u : Stream) : ContDiff ℝ 1 u.val := u.property

abbrev State := Cell → Stream

def square : Cell → Square := ![⟨0,0,1,by norm_num⟩,⟨1,0,1/2,by norm_num⟩,
  ⟨3/2,0,1/2,by norm_num⟩,⟨3/2,1/2,1/2,by norm_num⟩,⟨1,1/2,1/2,by norm_num⟩]

abbrev V (c : Cell) : Type :=  Lp ℂ 2 (volume.restrict (square c).cell)

/-- Physical stream curl uses the convention (∂y, −∂x). -/
def rot (u : Stream) (z : ℂ) : ℂ := ⟨fderiv ℝ u.val z Complex.I,-fderiv ℝ u.val z 1⟩

theorem rot_continuous (u : Stream) : Continuous (rot u) := by
  have hu : ContDiff ℝ 1 u.val := u.property
  have h := hu.continuous_fderiv (by norm_num)
  change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
  fun_prop

private theorem mem (c : Cell) (u : Stream) : MemLp (rot u) 2 (volume.restrict (square c).cell) :=
  (memLp_two_iff_integrable_sq_norm (rot_continuous u).aestronglyMeasurable).2
    ((square c).integrable_cell ((rot_continuous u).norm.pow 2).continuousOn)

def fieldCell (c : Cell) : Stream →ₗ[ℝ] V c where
  toFun u := (mem c u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mem c (u+v)).coeFn_toLp, (Lp.coeFn_add ((mem c u).toLp _) ((mem c v).toLp _)),
      (mem c u).coeFn_toLp,(mem c v).coeFn_toLp] with z h hs hu hv
    rw [h,hs,Pi.add_apply,hu,hv]
    change rot ⟨u.val+v.val,_⟩ z = _
    simp [rot,fderiv_add ((stream_smooth u).differentiable one_ne_zero z)
      ((stream_smooth v).differentiable one_ne_zero z),add_apply,Complex.ext_iff,add_comm]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [(mem c (a • u)).coeFn_toLp,Lp.coeFn_smul a ((mem c u).toLp _),
      (mem c u).coeFn_toLp] with z h hs hu
    simp only [RingHom.id_apply]
    rw [h,hs,Pi.smul_apply,hu]
    change rot ⟨a • u.val,_⟩ z = a • rot u z
    simp [rot,fderiv_const_smul_field,Complex.ext_iff,smul_apply]

def field : State →ₗ[ℝ] Broken V where
  toFun u := WithLp.toLp 2 (fun c => fieldCell c (u c))
  map_add' u v := PiLp.ext (fun c => (fieldCell c).map_add (u c) (v c))
  map_smul' a u := PiLp.ext (fun c => (fieldCell c).map_smul a (u c))

@[simp] theorem field_apply (u : State) (c : Cell) : field u c = fieldCell c (u c) := rfl

theorem cell_energy (c : Cell) (u : Stream) :
    ‖fieldCell c u‖^2 = ∫ z in (square c).cell, ‖rot u z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem c u).coeFn_toLp] with z h
  change inner ℝ ((mem c u).toLp _ z) ((mem c u).toLp _ z) = _
  rw [h,real_inner_self_eq_norm_sq]

/-- Each coordinate is unchanged or reflected by x ↦ d−x. -/
def axis (d : Option ℝ) (x : ℝ) := d.elim x (· - x)
def chart (a b : Option ℝ) (z : ℂ) : ℂ := ⟨axis a z.re,axis b z.im⟩

def reflect (u : Stream) (a b : Option ℝ) : Stream := ⟨u.val ∘ chart a b, by
  apply (stream_smooth u).comp
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  cases a <;> cases b <;> dsimp [axis] <;> fun_prop⟩

def extend (i : Fin 4) (u : Stream) : State :=
  ![![u,reflect u (some 2) none,reflect u (some 2) none,reflect u (some 2) none,reflect u (some 2) none],
    ![0,u,reflect u (some 3) none,reflect u (some 3) (some 1),reflect u none (some 1)],
    ![0,0,u,reflect u none (some 1),0],
    ![0,0,0,u,reflect u (some 3) none]] i

theorem extend_earlier (i : Fin 4) (u : Stream) (c : Cell) (h : c < i.castSucc) : extend i u c = 0 := by
  fin_cases i <;> fin_cases c <;> first | rfl | contradiction

theorem extend_current (i : Fin 4) (u : Stream) : extend i u i.castSucc = u := by fin_cases i <;> rfl

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection
