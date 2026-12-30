import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWall

/-! # Uniform separation of the limiting faces from the bias equation

The demanded bias in units of the local inverse square is u.
At the small inverse radius, three powers of h cancel in the
second coordinate before taking the zero-scale limit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinFaces

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric SignSpread.StableCompact
open BranchPairsRayTwinRadii BranchPairsRayTwinModel BranchPairsRayTwinOld
open Set hiding center
open BranchPairsRayTwinCount Diagonal JointPolynomialGate Level
open BranchPairsRayTwinBracket RaySurface RayAngle
open BranchPairsRayTwinWall

set_option autoImplicit false
noncomputable section


def value (h : ℝ) (i : Bool) (a : Plane) (r u : ℝ) :=
  let k := window h i
  (k*r*(u*k^2)/((k*r)^3-axial h))^2 +
  (if i then r*(u*a.1-(3+h))/(2+r^3)
    else r*(u*a.1-(3+h)*h^2)/(2*h^3+r^3))^2 +
  (k*r*(u*k^2*a.2-(3+h))/(2+(k*r)^3))^2

variable {U r u h : ℝ} {a : Plane}

theorem initial (up : 0 < U) (small : U ≤ 1/10^8)
    (ha : a ∈ angles) (edge : (r,u) ∈ wall U) (i : Bool) :
    value 0 i a r u < 1 := by
  cases i
  · simp [value,window,axial]
    have bd := BranchPairsRayTwinWall.first edge.1.1 edge.1.2.1
    have sec := BranchPairsRayTwinWall.second edge.1.1 edge.1.2.1 ha.1
    exact lt_of_le_of_lt (add_le_add_left (add_le_add bd sec) _) (save up small edge ha.2)
  simp [value,window,axial]
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith only [save up small edge ha.1,sq_nonneg (32*u),sq_nonneg (2*u)]

theorem regular (hr : r ∈ radii) (i : Bool) (u : ℝ) (a : Plane) :
    ContinuousAt (fun e : ℝ × Plane × ℝ × ℝ =>
      value e.1 i e.2.1 e.2.2.1 e.2.2.2) (0,a,r,u) := by
  obtain ⟨rp,_,cube⟩ := BranchPairsRayTwinWall.bound hr
  have ne : r^3-2 ≠ 0 := by linarith
  cases i <;> simp only [value,window,axial,Bool.false_eq_true,if_false,if_true] <;>
    fun_prop (disch := first | positivity | simp [ne] | norm_num)

theorem faces (up : 0 < U) (small : U ≤ 1/10^8) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, ∀ a ∈ angles, ∀ r u,
      (r,u) ∈ wall U → value h i a r u < 1 := by
  apply eventually_all.mpr
  intro i
  have e : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ angles ×ˢ wall U,
      value h i x.1 x.2.1 x.2.2 < 1 := by
    apply uniform (test := fun w : ℝ × Plane × ℝ × ℝ =>
      value w.1 i w.2.1 w.2.2.1 w.2.2.2 < 1)
      ((isCompact_Icc.prod isCompact_Icc).prod (compact U))
    rintro ⟨a,r,u⟩ ⟨ha,edge⟩
    exact (regular edge.1.1 i u a).eventually (gt_mem_nhds (initial up small ha edge i))
  exact e.mono fun _ eh a ha r u edge => eh (a,r,u) ⟨ha,edge⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinFaces
