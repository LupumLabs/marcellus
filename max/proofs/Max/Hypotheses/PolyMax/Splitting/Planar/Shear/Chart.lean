import Max.Hypotheses.PolyMax.Splitting.Planar.Hit

/-! # Planar charts preserving a common direction of translation

The transverse vector w is orthogonal to v. The actual second chart
direction is w + h′(y) v, which never vanishes even if h′(0) ≠ 0.
Injectivity and detection of vector zeros are global algebraic facts.
Only analyticity of the chart requires a neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

structure Frame (E : Submodule ℝ Space) (v : Space) where
  w : Space
  ne : v ≠ 0
  mem : v ∈ E
  other : w ∈ E
  unit : ‖w‖ = 1
  orth : ⟪w,v⟫ = 0
  detect : ∀ u ∈ E, ⟪v,u⟫ = 0 → ⟪w,u⟫ = 0 → u = 0

structure Chart (E : Submodule ℝ Space) (a v : Space) extends Frame E v where
  h : ℝ → ℝ
  start : h 0 = 0
  analytic : AnalyticAt ℝ h 0

variable {E : Submodule ℝ Space} {a v : Space}

theorem frame (dim : Module.finrank ℝ E = 2) (mem : v ∈ E) (ne : v ≠ 0) :
    Nonempty (Frame E v) := by
  let b : E := ⟨v,mem⟩
  have nb : b ≠ 0 := fun z => ne (congrArg Subtype.val z)
  obtain ⟨w,unit,ker⟩ := PlaneTarget.normal (ℝ ∙ b)
    (by rw [dim,finrank_span_singleton nb])
  have ort : ⟪w,b⟫ = 0 := by
    have m : b ∈ (ℝ ∙ w)ᗮ := ker ▸ Submodule.mem_span_singleton_self b
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp m
  refine ⟨⟨w,ne,mem,w.property,unit,ort,?_⟩⟩
  intro u hu vert flat
  let z : E := ⟨u,hu⟩
  have m : z ∈ ℝ ∙ b := by
    rw [ker]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr flat
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp m
  have eq : t • v = u := congrArg Subtype.val ht
  rw [← eq,real_inner_smul_right] at vert
  have tz := (mul_eq_zero.mp vert).resolve_right (inner_self_ne_zero.mpr ne)
  rw [← eq,tz,zero_smul]

namespace Chart

variable (C : Chart E a v)

def point (z : ℝ × ℝ) : Space := a + (z.1 + C.h z.2) • v + z.2 • C.w

def tangent (y : ℝ) : Space := C.w + deriv C.h y • v

def first (f : Space → Space) (z : ℝ × ℝ) : ℝ := ⟪v,f (C.point z)⟫

def second (f : Space → Space) (z : ℝ × ℝ) : ℝ := ⟪C.tangent z.2,f (C.point z)⟫

def value (f : Space → Space) (z : ℝ × ℝ) : ℝ × ℝ :=
  (C.first f z,C.second f z)

@[simp] theorem point_zero : C.point 0 = a := by simp [point,C.start]

theorem point_add (z : ℝ × ℝ) (s : ℝ) :
    C.point (z.1+s,z.2) = C.point z + s • v := by
  simp only [point,add_smul]
  abel

theorem tangent_mem (y : ℝ) : C.tangent y ∈ E :=
  E.add_mem C.other (E.smul_mem _ C.mem)

theorem tangent_ne (y : ℝ) : C.tangent y ≠ 0 := by
  intro eq
  have h := congrArg (fun u => ⟪C.w,u⟫) eq
  simp [tangent,inner_add_right,real_inner_smul_right,C.orth,C.unit] at h

theorem injective : Function.Injective C.point := by
  rintro ⟨x,y⟩ ⟨u,t⟩ eq
  have e := congrArg (fun b => ⟪C.w,b⟫) eq
  simp [point,inner_add_right,real_inner_smul_right,C.orth,C.unit] at e
  subst t
  simp only [point,add_left_inj,add_right_inj] at eq
  exact Prod.ext (add_right_cancel (smul_left_injective ℝ C.ne eq)) rfl

theorem point_mem {A : AffineSubspace ℝ Space} (ha : a ∈ A) (dir : E = A.direction)
    (z : ℝ × ℝ) : C.point z ∈ A := by
  have m : (z.1+C.h z.2) • v + z.2 • C.w ∈ A.direction := by
    rw [← dir]
    exact E.add_mem (E.smul_mem _ C.mem) (E.smul_mem _ C.other)
  rw [point,add_assoc,add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction m ha

theorem value_zero_iff {f : Space → Space} {z : ℝ × ℝ} (m : f (C.point z) ∈ E) :
    C.value f z = 0 ↔ f (C.point z) = 0 := by
  constructor
  · intro eq
    have x : ⟪v,f (C.point z)⟫ = 0 := congrArg Prod.fst eq
    have y : ⟪C.tangent z.2,f (C.point z)⟫ = 0 := congrArg Prod.snd eq
    exact C.detect _ m x (by simpa [tangent,inner_add_left,real_inner_smul_left,x] using y)
  · intro hz
    simp [value,first,second,hz]

theorem point_analytic {z : ℝ × ℝ} (good : AnalyticAt ℝ C.h z.2) :
    AnalyticAt ℝ C.point z := by
  unfold point
  exact (analyticAt_const.add ((analyticAt_fst.add (good.comp analyticAt_snd)).smul
    analyticAt_const)).add (analyticAt_snd.smul analyticAt_const)

theorem tangent_analytic {y : ℝ} (good : AnalyticAt ℝ C.h y) :
    AnalyticAt ℝ C.tangent y :=
  analyticAt_const.add (good.deriv.smul analyticAt_const)

theorem point_tendsto : Tendsto C.point (𝓝 0) (𝓝 a) :=
  by simpa only [C.point_zero] using (C.point_analytic (z := 0) C.analytic).continuousAt.tendsto

end Chart
end
end Max.Hypotheses.PolyMax.Shear
