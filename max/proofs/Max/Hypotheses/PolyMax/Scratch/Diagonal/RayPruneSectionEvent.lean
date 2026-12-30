import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAnalytic

/-! # The scalar test for a regular lift and a singular event

The event function is the derivative of the height on any analytic
continuation of the annular graph, including at a bounding sphere.
It vanishes exactly where the spatial field derivative is singular.
No regularity of the scalar inverse is assumed in deriving the test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEvent

open Electrostatics RayAngle RayPruneSectionGraph RayPruneSectionLift
open RayPruneSectionAnalytic Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} (f : Frame p q)
  {u : ℝ} {g : ℝ → Pair}

def tangent (u : ℝ) : Pair :=
  Function.invFun (fderiv ℝ (system f) (values f u)) (1,0)

def rate (u : ℝ) := (tangent f u).1

theorem equation (hu : u ∈ domain f) :
    fderiv ℝ (system f) (values f u) (tangent f u) = (1,0) :=
  Function.rightInverse_invFun (full f (z := values f u) (point f hu).1.1).2 _

theorem derivative (hu : u ∈ domain f) (G : Germ f u g) : deriv g u = tangent f u := by
  have hz : (g u).2 ∈ region f := by rw [G.through]; exact (point f hu).1.1
  have h := (smooth f hz).differentiableAt.hasFDerivAt.comp_hasDerivAt u
    G.smooth.differentiableAt.hasDerivAt
  have id : HasDerivAt axis (1,0) u := (hasDerivAt_id u).prodMk (hasDerivAt_const _ _)
  have eq := h.unique (id.congr_of_eventuallyEq G.physical)
  rw [G.through] at eq hz
  exact (full f hz).1 (eq.trans (equation f hu).symm)

theorem scalar (hu : u ∈ domain f) (G : Germ f u g) :
    HasDerivAt (Prod.fst ∘ g) (rate f u) u := by
  have h := G.smooth.differentiableAt.hasDerivAt
  rw [derivative f hu G] at h
  exact (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt u h

theorem regular (hu : u ∈ domain f) :
    Function.Bijective (fderiv ℝ (field p q) (location f u)) ↔ rate f u ≠ 0 := by
  have hz : (values f u).2 ∈ region f := (point f hu).1.1
  have eq := equation f hu
  constructor
  · intro bij zero
    rw [differential f hz,show (tangent f u).1 = 0 from zero,zero_smul,sub_zero] at eq
    have h : (tangent f u).2 = 0 := bij.1 ((congrArg Prod.snd eq).trans (map_zero _).symm)
    rw [h,inner_zero_right] at eq
    exact zero_ne_one (congrArg Prod.fst eq)
  intro nz
  let J := fderiv ℝ (field p q) (location f u)
  have mono : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro v hv
    have same : ((0:ℝ),v) = ⟪f.e,v⟫ • tangent f u := by
      apply (full f hz).1
      rw [map_smul,eq,differential f hz]
      change (_,J v - (0:ℝ) • dir f.a) = _
      rw [hv,zero_smul,sub_zero]
      exact Prod.ext (mul_one _).symm (smul_zero _).symm
    have high : ⟪f.e,v⟫ * rate f u = 0 := congrArg Prod.fst same.symm
    rw [(mul_eq_zero.mp high).resolve_right nz,zero_smul] at same
    exact congrArg Prod.snd same
  exact ⟨mono,(LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp mono⟩

theorem root (hu : u ∈ domain f) :
    Nondegenerate p q (location f u) ↔ height f u = 0 ∧ rate f u ≠ 0 := by
  rw [Nondegenerate,regular f hu,Equilibrium,exact_height f hu,smul_eq_zero]
  simp [off f (point f hu).1.1,live]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEvent
