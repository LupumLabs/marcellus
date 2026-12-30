import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPlane
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

/-! # Stable elimination on the selected plane

Write f = y³ + 3 c y z² and g = 3 c y² z + e z³. The two combinations
y g − 3 c z f and e z f − 3 c y g control y z³ and y³ z respectively.
Multiplication by a coordinate then controls the two pure fifth
powers. The threshold 1/8192 includes the second division by e.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticEliminate

open BranchFlatCost BranchQuarticPlane BranchQuarticChoice

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {c e r A : ℝ} {f : ι → ℝ}

/-- The normalized two-component residuals on finite signed tests. -/
structure Fit (v : ι → Space) (c e : ℝ) : Prop where
  good : Good c e
  fst : Cost v (fun i => first c (v i 1) (v i 2)) (1/8192)
  snd : Cost v (fun i => second c e (v i 1) (v i 2)) (1/8192)

theorem divide (lo : 1/16 ≤ |r|) (h : Cost v (fun i => r * f i) A) : Cost v f (16*A) := by
  have p : 0 < |r| := lt_of_lt_of_le (by norm_num) lo
  have b : |r⁻¹| ≤ 16 := by rw [abs_inv,← one_div,div_le_iff₀ p]; linarith
  exact ((h.scale r⁻¹).mono (mul_le_mul_of_nonneg_right b h.pos)).congr
    fun i => inv_mul_cancel_left₀ (abs_pos.mp p) _

private theorem triple (fit : Fit v c e) (h : Cost v f A) :
    Cost v (fun i => 3*c * f i) (3*A) := by
  apply (h.scale (3*c)).mono
  apply mul_le_mul_of_nonneg_right _ h.pos
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [fit.good.bounds.first]

theorem mixed (fit : Fit v c e) : Cost v (fun i => v i 1 * v i 2^3) (1/128) ∧
    Cost v (fun i => v i 1^3 * v i 2) (1/128) := by
  have a := ((coord v 1).mul fit.snd).sub (triple fit ((coord v 2).mul fit.fst))
  have d := fit.good.right
  constructor
  · have h : Cost v (fun i => (e-9*c^2) * (v i 1 * v i 2^3)) (1/2048) := by
      refine (a.mono (by norm_num)).congr fun i => ?_
      unfold first second
      ring
    exact (divide d h).mono (by norm_num)
  have b := (((coord v 2).mul fit.fst).scale e).sub (triple fit ((coord v 1).mul fit.snd))
  have h : Cost v (fun i => (e-9*c^2) * (v i 1^3 * v i 2)) (1/2048) := by
    refine (b.mono (by linarith only [fit.good.bounds.axial])).congr fun i => ?_
    unfold first second
    ring
  exact (divide d h).mono (by norm_num)

theorem fifth (fit : Fit v c e) :
    Cost v (fun i => v i 1^5) (1/2) ∧ Cost v (fun i => v i 2^5) (1/2) := by
  obtain ⟨x,y⟩ := mixed fit
  constructor
  · have a := ((power v 1 2).mul fit.fst).sub (triple fit ((coord v 2).mul y))
    refine (a.mono (by norm_num)).congr fun i => ?_
    unfold first
    ring
  have a := ((power v 2 2).mul fit.snd).sub (triple fit ((coord v 1).mul x))
  have d : Cost v (fun i => e * (v i 2^5)) (1/32) := by
    refine (a.mono (by norm_num)).congr fun i => ?_
    unfold second
    ring
  exact (divide fit.good.left d).mono (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticEliminate
