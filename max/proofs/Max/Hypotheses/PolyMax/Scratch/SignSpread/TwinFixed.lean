import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinField

/-! # The first two derivatives at fixed strength

Hold the reversal time fixed while differentiating in the physical
chart. The scale appears once in the axial eigenvalue and twice in
the spatial cubic. Both equations use the actual Coulomb field on
an open set disjoint from all source sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFixed

open Electrostatics ReplaySites TwinField TwinAway TwinLayout TwinSites Filter Topology

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g : Fin m} {u δ : ℝ}

theorem speed (g : Fin m) (δ u : ℝ) : HasDerivAt (along g δ) (δ • axis) u := by
  have h := (((hasDerivAt_id' u).const_mul δ).const_add (center g)).smul_const axis
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact vector (location g δ x)

def read (g : Fin m) (δ : ℝ) (q : Fin (count m k) → ℝ) (u : ℝ) :=
  field (sites m k δ) q (along g δ u) 0

def eigen (g : Fin m) (δ : ℝ) (q : Fin (count m k) → ℝ) (u : ℝ) :=
  jacobian (sites m k δ) q (along g δ u) axis 0

def cubic (g : Fin m) (δ : ℝ) (q : Fin (count m k) → ℝ) (u : ℝ) :=
  FoldDetRate.cubic (sites m k δ) q (along g δ u) axis

theorem first (a : Room g δ u) (q : Fin (count m k) → ℝ) :
    HasDerivAt (read g δ q) (δ*eigen g δ q u) u := by
  have c : HasFDerivAt (field (sites m k δ) q) (jacobian (sites m k δ) q (along g δ u))
      (along g δ u) := (hasStrictFDerivAt_field (a.off k)).hasFDerivAt
  have d := c.comp_hasDerivAt u (speed g δ u)
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  have l := L.hasFDerivAt.comp_hasDerivAt u d
  rw [map_smul,map_smul] at l
  exact l

theorem second (a : Room g δ u) (q : Fin (count m k) → ℝ) :
    HasDerivAt (deriv (read g δ q)) (δ^2*cubic g δ q u) u := by
  have d := FoldTangent.along (x := along g δ u) (a.off k) q rfl
    (speed g δ u) (hasDerivAt_const u axis)
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  have l := L.hasFDerivAt.comp_hasDerivAt u d
  rw [map_zero,add_zero,FoldTangent.second,map_smul,_root_.smul_apply,map_smul]
    at l
  have s : HasDerivAt (eigen g δ q) (δ*cubic g δ q u) u := by
    rw [cubic,FoldDetRate.cubic,ReplayKernel.inner]
    exact l
  rw [sq,mul_assoc]
  refine (s.const_mul δ).congr_of_eventuallyEq ?_
  filter_upwards [a.around] with v h
  exact (first h q).deriv

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFixed
