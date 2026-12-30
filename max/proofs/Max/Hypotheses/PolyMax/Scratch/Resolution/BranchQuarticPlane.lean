import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTriad

/-! # A single uniformly conditioned real plane for the cubic vector field

At a nonzero quartic response, choose one rotation and one scalar
before seeing any finite samples. On the two-dimensional section the
last two vector coordinates have the displayed sparse cubic form.
After normalizing at the peak, both elimination denominators are
at least 1/16 in absolute value.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPlane

open BranchQuarticTensor BranchQuarticLine BranchQuarticPeak BranchQuarticNodal
open BranchQuarticChoice BranchBinarySlice HeightMomentFrame
open BranchHarmonicPeak (basis_inner)

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {u : Fin n → Space} {b : Fin n → ℝ}

/-- One aligned frame with a normalized first coefficient. -/
structure Aligned (u : Fin n → Space) (b : Fin n → ℝ) : Prop extends Peak u b where
  node : odd u b (basis 2) = 0
  good : Good (middle u b (basis 2)) (quart u b (basis 2))

theorem rotate_peak (one : ∀ i, ‖u i‖ = 1) (peak : Peak u b) :
    ∃ U : Frame, Aligned (U ∘ u) b := by
  obtain ⟨v,node⟩ := find u b
  obtain ⟨U,h,zero,_,_⟩ := transport node peak
  have unit (i) : ‖(U ∘ u) i‖ = 1 := by rw [Function.comp_apply,U.norm_map,one]
  obtain ⟨w,nd,good⟩ := BranchQuarticTriad.select unit h zero
  obtain ⟨V,p,z,c,e⟩ := transport nd h
  have g : Good (middle (V ∘ U ∘ u) b (basis 2)) (quart (V ∘ U ∘ u) b (basis 2)) := by
    rw [c,e]
    exact good
  exact ⟨U.trans V,p,z,g⟩

theorem adapted (one : ∀ i, ‖u i‖ = 1) (high : BranchQuarticPeak.Large u b K) :
    ∃ (U : Frame) (r : ℝ), |r| ≤ 2^K ∧ Aligned (U ∘ u) (r • b) := by
  obtain ⟨U,r,small,peak⟩ := BranchQuarticPeak.normalize high
  obtain ⟨V,h⟩ := rotate_peak (fun i => by rw [Function.comp_apply,U.norm_map,one]) peak
  exact ⟨U.trans V,r,small,h⟩

def first (c y z : ℝ) := y^3 + 3*c*y*z^2

def second (c e y z : ℝ) := 3*c*y^2*z + e*z^3

def sectionVec (y z : ℝ) := y • basis 1 + z • basis 2

theorem upper (h : Aligned u b) (y z : ℝ) :
    form u b (basis 1) (sectionVec y z) (sectionVec y z) (sectionVec y z) =
      first (middle u b (basis 2)) y z := by
  have p := h.value
  have q := h.node
  unfold quart at p
  unfold odd at q
  rw [sectionVec,triple,p,q,h.axis 2 (by decide),first,middle]
  ring

theorem lower (h : Aligned u b) (y z : ℝ) :
    form u b (basis 2) (sectionVec y z) (sectionVec y z) (sectionVec y z) =
      second (middle u b (basis 2)) (quart u b (basis 2)) y z := by
  have q := h.node
  unfold odd at q
  simp only [sectionVec,triple,swap₁ u b (basis 2) (basis 1),
    swap₂ u b (basis 1) (basis 2) (basis 1),
    swap₃ u b (basis 1) (basis 1) (basis 2) (basis 1),q,h.axis 2 (by decide),second,
    middle,quart]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPlane
