import Max.Hypotheses.Electrostatics.KernelJetsCubicLayers
import Max.Hypotheses.Electrostatics.KernelTwoLayer

/-! # A two-layer separator for a band of cubics at every radius

The outer zero set lies on the coordinate meridians or in the equatorial
strip. On the singular locus the fourth layer alone is positive too.
After factoring out r⁴ the inner test interpolates between these bounds.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

open JetControl

set_option autoImplicit false
noncomputable section

/-- On a meridian the last term is zero. In the strip it can only cost
something when the coefficient is positive, which narrows the strip. -/
private theorem band_bound {t p : ℝ} (hi : t ≤ 1)
    (hp : 0 ≤ p) (cap : p ≤ 2 * (1 - t)^2) (site : p = 0 ∨ t ≤ 1/16) :
    1/32 ≤ (6 - 3*t + 60*t^2 - 55*t^3)/8 - (22*t - 1)*p := by
  have cubic : 0 ≤ 60*t^2 - 55*t^3 := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hi)]
  by_cases cost : 0 < (22*t - 1)*p
  · have ht := site.resolve_left (by rintro rfl; simp at cost)
    have pos := pos_of_mul_pos_left cost hp
    have small : (1-t)^2 ≤ (21/22 : ℝ)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have loss := mul_le_mul (show 22*t-1 ≤ 3/8 by linarith)
      (show p ≤ 2*(21/22)^2 by linarith) hp (by norm_num)
    linarith
  · linarith

theorem even_outer {c : ℝ} (hc : |c| ≤ 1/4) (u : UnitNode Ambient)
    (zero : f c u.val = 0) : 1/32 ≤ H₄ u.val + H₆ u.val := by
  let t := u.val 2 ^ 2
  let p := 8 * u.val 0 ^ 2 * u.val 1 ^ 2
  have hi : t ≤ 1 := by unfold t; nlinarith [sphere_eq u]
  have cap : p ≤ 2 * (1 - t)^2 := by
    rw [show 1 - t = u.val 0 ^ 2 + u.val 1 ^ 2 by unfold t; linarith [sphere_eq u]]
    unfold p
    nlinarith [sq_nonneg (u.val 0 ^ 2 - u.val 1 ^ 2)]
  have site : p = 0 ∨ t ≤ 1/16 := by
    rw [f_apply] at zero
    rcases mul_eq_zero.mp zero with h | h
    · left
      rcases mul_eq_zero.mp h with hx | hy <;> simp [p, *]
    · right
      unfold t
      rw [sub_eq_zero.mp h, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans (by norm_num)
  refine (band_bound hi (by unfold p; positivity) cap site).trans_eq ?_
  rw [H₄_apply, H₆_apply, R_apply]
  unfold t p P₄ P₆
  ring

private theorem leading {c : ℝ} (hc : |c| ≤ 1/4) {u : UnitNode Ambient}
    (sing : Singular c u) : 1 ≤ H₄ u.val := by
  rw [H₄_apply, R_apply]
  rcases sing with ⟨hx, _, hz | hz⟩ | ⟨hxy, hz⟩
  · norm_num [P₄, hx, hz]
  · norm_num [P₄, hx, hz]
  have zero : 8 * u.val 0 ^ 2 * u.val 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hxy with h | h <;> simp [h]
  have small : c^2 ≤ 1/16 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans (by norm_num)
  rw [zero, hz]
  unfold P₄
  nlinarith [sq_nonneg (c^2)]

variable {ι κ : Type*}
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r c : ℝ} {D : ℕ}

/-- No nonzero member of this cubic family can vanish on the active outer
support and have zero first jets at every active inner direction. -/
theorem band_detection [Fintype ι] [Fintype κ] (mom : TwoRadius x y w v r D) (budget : 6 ≤ D)
    (hc : |c| ≤ 1/4) (outer : ∀ i, 0 < w i → f c (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y 3 (restrict (f_mem c)) i ≠ 0 := by
  by_contra! hj
  refine mom.two_layer_obstruction H₄_layer H₆_layer (by decide) (by omega)
    (show (0 : ℝ) < 1/32 by norm_num) (fun i hi => even_outer hc _ (outer i hi)) ?_
  intro i hi
  have jet := hj i hi
  exact ⟨zero_le_one.trans (leading hc ((jet_iff c y i).mp jet)),
    even_outer hc (y i) (congrArg Prod.fst jet)⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
