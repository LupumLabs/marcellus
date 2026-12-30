import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Singular
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # An axially symmetric principal field has no singular direction

The infinitesimal rotation relation constrains any singular direction
to the axis. Its next principal field would be radial in the normal
plane, impossible by homogeneity and zero trace.
-/

namespace Max.Hypotheses.PolyMax.CircleSites

open Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H K : Space → Space} {x v w d m : Space} {k l : ℕ}

/-- Invariance of the potential under rotations of the `m,d` plane. -/
def Rotation (H : Space → Space) (m d : Space) : Prop :=
  ∀ y, ⟪m,y⟫ * ⟪d,H y⟫ = ⟪d,y⟫ * ⟪m,H y⟫

private theorem on_axis (a : Principal f x H k) (rot : Rotation H m d)
    (b : Principal H v K l) (hv : v ≠ 0) (hm : ‖m‖ = 1) (hd : ‖d‖ = 1)
    (orth : ⟪m,d⟫ = 0) : ⟪m,v⟫ = 0 ∧ ⟪d,v⟫ = 0 := by
  let w := ⟪m,v⟫ • d - ⟪d,v⟫ • m
  have zero : w = 0 := by
    refine singular_normal a b hv (fun z => ?_) ?_
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hy := (ht.smul (tendsto_const_nhds (x := z))).const_add v
      rw [zero_smul,add_zero] at hy
      have hc (y : Space) := tendsto_const_nhds (x := y) (f := 𝓝[>] (0 : ℝ))
      have lhs := ((hc m).inner (𝕜 := ℝ) hy).mul ((hc d).inner (𝕜 := ℝ) (b.rescale z))
      have rhs := ((hc d).inner (𝕜 := ℝ) hy).mul ((hc m).inner (𝕜 := ℝ) (b.rescale z))
      unfold w
      rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        sub_eq_zero]
      apply tendsto_nhds_unique lhs
      apply rhs.congr'
      filter_upwards with t
      simp only [real_inner_smul_right,← mul_left_comm (t ^ l)⁻¹,rot _]
    · simp [w,inner_sub_left,real_inner_smul_left,mul_comm]
  have hm' : ⟪d,m⟫ = 0 := inner_eq_zero_symm.mp orth
  constructor
  · have eq : ⟪w,d⟫ = 0 := by rw [zero,inner_zero_left]
    simpa [w,inner_sub_left,real_inner_smul_left,orth,real_inner_self_eq_norm_sq,hd] using eq
  · have eq : ⟪w,m⟫ = 0 := by rw [zero,inner_zero_left]
    simpa [w,inner_sub_left,real_inner_smul_left,hm',real_inner_self_eq_norm_sq,hm] using eq

private theorem inherits (rot : Rotation H m d) (b : Principal H v K l)
    (mv : ⟪m,v⟫ = 0) (dv : ⟪d,v⟫ = 0) : Rotation K m d := by
  intro z
  have hc (y : Space) := tendsto_const_nhds (x := y) (f := 𝓝[>] (0 : ℝ))
  have lhs := ((hc d).inner (𝕜 := ℝ) (b.rescale z)).const_mul ⟪m,z⟫
  have rhs := ((hc m).inner (𝕜 := ℝ) (b.rescale z)).const_mul ⟪d,z⟫
  apply tendsto_nhds_unique lhs
  apply rhs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have eq := rot (v + t • z)
  simp only [inner_add_right,mv,dv,zero_add,real_inner_smul_right,mul_assoc] at eq
  have eq' := mul_left_cancel₀ ht.ne' eq
  simp only [real_inner_smul_right,← mul_left_comm (t ^ l)⁻¹,eq']

private theorem radial_derivative (a : Principal f x H k) (rot : Rotation H m d)
    (hm : ‖m‖ = 1) (hd : ‖d‖ = 1) (orth : ⟪m,d⟫ = 0) :
    ⟪d,fderiv ℝ H m d⟫ = ⟪m,H m⟫ := by
  have h (u w : Space) :=
    (innerSL ℝ u).hasFDerivAt.mul ((innerSL ℝ w).hasFDerivAt.comp m
      (a.analytic m).differentiableAt.hasFDerivAt)
  have e := h m d
  have eq : (innerSL ℝ m : Space → ℝ) * ((innerSL ℝ d) ∘ H) =
      (innerSL ℝ d : Space → ℝ) * ((innerSL ℝ m) ∘ H) := funext rot
  rw [eq] at e
  have val := DFunLike.congr_fun (e.unique (h d m)) d
  simpa [real_inner_self_eq_norm_sq,hm,hd,orth,inner_eq_zero_symm.mp orth] using val

private theorem radial_zero (a : Principal f x H k) (vunit : ‖v‖ = 1)
    (b : Principal H v K l) (rot : Rotation K m d)
    (hm : ‖m‖ = 1) (hd : ‖d‖ = 1) (orth : ⟪m,d⟫ = 0)
    (mv : ⟪m,v⟫ = 0) (dv : ⟪d,v⟫ = 0) : K m = 0 := by
  let A : Fin 3 → Space := ![m,d,v]
  have mo := inner_eq_zero_symm.mp orth
  have vm := inner_eq_zero_symm.mp mv
  have vd := inner_eq_zero_symm.mp dv
  have h : Orthonormal ℝ (univ.restrict A) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,_⟩ ⟨j,_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Set.restrict,A,hm,hd,vunit,orth,mv,dv,mo,vm,vd]
  obtain ⟨e,he⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  have e0 : e 0 = m := he 0 (mem_univ _)
  have e1 : e 1 = d := he 1 (mem_univ _)
  have e2 : e 2 = v := he 2 (mem_univ _)
  have tr := b.trace m
  rw [LinearMap.trace_eq_sum_inner _ e,Fin.sum_univ_three,e0,e1,e2] at tr
  simp only [ContinuousLinearMap.coe_coe,b.euler,real_inner_smul_right,a.axis b,
    radial_derivative b rot hm hd orth,inner_zero_right,add_zero] at tr
  have mk : ⟪m,K m⟫ = 0 := by
    have eq : ((l : ℝ) + 1) * ⟪m,K m⟫ = 0 := by rw [add_mul,one_mul,tr]
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  have dk : ⟪d,K m⟫ = 0 := by
    simpa [mo,real_inner_self_eq_norm_sq,hm] using rot m
  have vk : ⟪v,K m⟫ = 0 := inner_eq_zero_symm.mp (a.horizontal b m)
  have norm := e.sum_inner_mul_inner (K m) (K m)
  rw [Fin.sum_univ_three,e0,e1,e2,mk,dk,vk] at norm
  simpa using norm.symm

private theorem unit_nonzero (a : Principal f x H k) (rot : Rotation H m d)
    (hm : ‖m‖ = 1) (hd : ‖d‖ = 1) (orth : ⟪m,d⟫ = 0)
    (hu : ‖v‖ = 1) : H v ≠ 0 := by
  intro zero
  have hv : v ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨K,l,b⟩ := next_principal a zero
  obtain ⟨mv,dv⟩ := on_axis a rot b hv hm hd orth
  have perp (y) : ⟪v,K y⟫ = 0 := inner_eq_zero_symm.mp (a.horizontal b y)
  exact nonzero_in_plane b perp hv (show m ≠ 0 by rintro rfl; simp at hm)
    (inner_eq_zero_symm.mp mv) (radial_zero a hu b (inherits rot b mv dv) hm hd orth mv dv)

/-- A nonzero harmonic principal field satisfying the rotation equation
is nowhere zero on the sphere. -/
theorem Rotation.nonzero (rot : Rotation H m d) (a : Principal f x H k)
    (hm : ‖m‖ = 1) (hd : d ≠ 0) (orth : ⟪m,d⟫ = 0) (v : Space) (hv : v ≠ 0) :
    H v ≠ 0 := by
  have unit (w : Space) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have rot' : Rotation H m (‖d‖⁻¹ • d) := by
    intro y
    rw [real_inner_smul_left,real_inner_smul_left,mul_left_comm,rot y,mul_assoc]
  intro zero
  exact unit_nonzero a rot' hm (unit d hd) (by rw [real_inner_smul_right,orth,mul_zero]) (unit v hv)
    (by rw [a.hom,zero,smul_zero])

end
end Max.Hypotheses.PolyMax.CircleSites
