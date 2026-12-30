import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffSlope
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPoint
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeArcs

/-! # The slope test along the physical radius graph -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBranch

open Electrostatics Challenge Function Filter Topology Ridge RidgeBranch RidgeArcs
open RidgeBoxTest RidgeBoxValid RidgeBoxPlane RidgeBoxField RidgeDiff RidgeDiffSlope
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Horizontal coordinate of the curve. -/
def abscissa (γ : ℝ → Space) (r : ℝ) := ⟪γ r, pt 1 0⟫

/-- Vertical coordinate of the curve. -/
def ordinate (γ : ℝ → Space) (r : ℝ) := ⟪γ r, pt 0 1⟫

variable {P : Fin 6 → Site ℝ} {γ : ℝ → Space} {I : Set ℝ} {r x y : ℝ}

theorem coord_x (eq : γ r = pt x y) : abscissa γ r = x := by
  rw [abscissa, eq, pt_inner, mul_one, mul_zero, add_zero]

theorem coord_y (eq : γ r = pt x y) : ordinate γ r = y := by
  rw [ordinate, eq, pt_inner, mul_one, mul_zero, zero_add]

private theorem force {q : ℝ} (he : pt x y ∈ equilibria (update (strengths P) 2 q) (loc P))
    (rad : dist (pt x y) (loc P 2) = r) :
    (rows reals P x y).F * r ^ 3 + q * (x - (P 2).a) = 0 := by
  have h := congrArg (fun z => ⟪z, pt 1 0⟫) (mem_iff.mp he).2
  have eq : ⟪pt x y - loc P 2, pt 1 0⟫ = x - (P 2).a := by
    rw [loc, pt_sub, pt_inner, mul_one, mul_zero, add_zero]
  have hn := (dist_pos.mpr ((mem_iff.mp he).1 2)).trans_eq rad
  change ⟪field (loc P) (update (strengths P) 2 q) (pt x y), pt 1 0⟫ = ⟪(0 : Space), _⟫ at h
  rw [field_change _ _ _ q 0, inner_add_left, real_inner_smul_left, eq, sub_zero,
    rad, inner_zero_left] at h
  rw [RidgeDiffFirst.F_eq, background_eq, bg]
  field_simp at h
  simpa only [mul_zero] using h

variable (h : Branch (loc P) (strengths P) 2 normal 0 γ I) (hr : r ∈ I)

include h hr

theorem coordinate : γ r = pt (abscissa γ r) (ordinate γ r) := by
  obtain ⟨x, y, eq⟩ := coords (h.point r hr).2.1
  rw [coord_x eq, coord_y eq, eq]

theorem equations :
    Equations P (abscissa γ) (ordinate γ) (strength (loc P) (strengths P) 2 γ) r := by
  have rad := h.rad r hr
  have he := (along h hr).self_of_nhds
  have hp := h.point r hr
  rw [coordinate h hr] at rad hp
  change γ r ∈ equilibria (update _ _ _) _ at he
  have he' : pt (abscissa γ r) (ordinate γ r) ∈
      equilibria (update (strengths P) 2 (strength (loc P) (strengths P) 2 γ r)) (loc P) :=
    (coordinate h hr) ▸ he
  refine ⟨?_, ?_, force he' rad⟩
  · conv_rhs => rw [← rad, loc, dist_sq, sep]
    ring
  rw [RidgeDiffFirst.B_eq]
  exact hp.2.2.1 _ (flat ..) (RidgeBoxPoint.tangent (P := P))

theorem motion (hx : 0 < abscissa γ r - (P 2).a)
    (est : Bounds P (abscissa γ r) (ordinate γ r)) :
    Motion (fun z => G reals P (abscissa γ z) (ordinate γ z))
      (fun z => DG reals P (abscissa γ z) (ordinate γ z))
      (fun z => DDG reals P (abscissa γ z) (ordinate γ z))
      (strength (loc P) (strengths P) 2 γ) r := by
  have ok (i) : 0 < RidgeBoxTest.radius (abscissa γ r) (ordinate γ r) (P i) := by
    have hp := pow_pos (dist_pos.mpr ((h.point r hr).1 i)) 2
    rw [coordinate h hr, loc, dist_sq, sep, sq, sq] at hp
    exact hp
  have diff := (h.smooth r hr).differentiableAt one_ne_zero
  exact RidgeDiffSlope.motion (radius_pos h hr) hx ok est
    (diff.inner ℝ (differentiableAt_const _)) (diff.inner ℝ (differentiableAt_const _))
    ((strength_smooth h hr).differentiableAt one_ne_zero)
    (Eventually.mono (h.isOpen.mem_nhds hr) fun _ hs => equations h hs)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBranch
