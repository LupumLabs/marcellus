import Max.Hypotheses.Electrostatics.KernelJetsReproduceLayers
import Max.Hypotheses.Electrostatics.KernelTwoLayer

/-! # First jets for two meridians with an arbitrary extra factor

Only the location of the extra zeros matters. Repeated factors and
nonzonal factors need no transversality condition inside the strip.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

def leading (u : Ambient) : ℝ := 19 * P₄ (u 2)

def trailing (u : Ambient) : ℝ := 7 * (11 * u 2 ^ 2 - 1) * R u

private def north : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem leading_layer : Band.Layer 3 leading := by
  unfold leading
  simpa [north, EuclideanSpace.inner_single_left, Pi.smul_def] using
    (P₄_layer north).smul 19

theorem trailing_layer : Band.Layer 5 trailing := by
  have eq : trailing = (7/2:ℝ) • H₆ + (7:ℝ) • (fun z => P₆ ⟪north.val,z⟫) := by
    funext u
    simp [north, EuclideanSpace.inner_single_left, trailing, H₆]
    ring
  rw [eq]
  exact (H₆_layer.smul _).add ((P₆_layer north).smul _)

theorem strip_leading (u : Ambient) (small : u 2 ^ 2 ≤ 1/10) :
    133/160 ≤ leading u := by
  unfold leading P₄
  nlinarith [mul_nonneg (sub_nonneg.mpr small)
    (show 0 ≤ 53/2 - 35 * u 2 ^ 2 by linarith)]

private theorem meridian_bound (z : ℝ) :
    1/8 ≤ 19 * P₄ z + 7 * (11 * z^2 - 1) * (1 - z^2)^2 := by
  have pos : 0 ≤ 616 * z^4 - 623 * z^2 + 158 := by
    nlinarith [sq_nonneg (176 * z^2 - 89)]
  unfold P₄
  nlinarith only [mul_nonneg (sq_nonneg z) pos]

/-- A uniform bound on the entire zero set, including all longitudes
in the strip. The worst longitude switches at squared height 1/11. -/
theorem outer_bound (u : UnitNode Ambient)
    (site : xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10) :
    1/8 ≤ leading u.val + trailing u.val := by
  by_cases cost : 0 < (11*u.val 2^2 - 1) * (xy u.val)^2
  · have small := site.resolve_left (by intro h; simp [h] at cost)
    have pos := pos_of_mul_pos_left cost (sq_nonneg _)
    have lo : -1 ≤ R u.val := by
      rw [R_apply]
      have eq : 1 - u.val 2 ^ 2 = u.val 0 ^ 2 + u.val 1 ^ 2 := by linarith [sphere_eq u]
      have cap : (1 - u.val 2 ^ 2)^2 ≤ 1 := by
        nlinarith [sq_nonneg (u.val 2), mul_nonneg (sq_nonneg (u.val 2))
          (show 0 ≤ 1 - u.val 2 ^ 2 by linarith)]
      rw [eq] at cap ⊢
      nlinarith [sq_nonneg (u.val 0^2 - u.val 1^2)]
    unfold trailing
    nlinarith [strip_leading u.val small, mul_nonneg pos.le (show 0 ≤ R u.val + 1 by linarith)]
  · simp only [xy, Pi.mul_apply, coord] at cost
    unfold leading trailing R
    nlinarith only [meridian_bound (u.val 2), le_of_not_gt cost]

variable {ι κ : Type*} {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D n : ℕ} {F : Ambient → ℝ}

/-- A zero jet forces either a pole or a zero of the extra factor. -/
theorem singular_site (hF : F ∈ space Ambient n) (i : ι)
    (jet : firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i = 0) :
    (y i).val 2 ^ 2 = 1 ∨ F (y i).val = 0 := by
  by_cases hz : F (y i).val = 0
  · exact Or.inr hz
  have pole := pole_of_factor_ne hF (y i) hz (congrArg Prod.fst jet) fun v => by
    rw [← (firstJet_restrict y (mul_mem xy_mem hF) i v).2, jet]
    rfl
  left
  rcases pole.2.2 with h | h <;> norm_num [h]

/-- Only the leading sign needs the smaller singular locus. -/
theorem detect_pair [Fintype ι] [Fintype κ] (mom : TwoRadius x y w v r D)
    {g h : Ambient → ℝ} {i j : ℕ} {b : ℝ}
    (hg : Band.Layer i g) (hh : Band.Layer j h) (order : i ≤ j) (budget : j < D) (hb : 0 < b)
    (hF : F ∈ space Ambient n)
    (sum : ∀ u : UnitNode Ambient, xy u.val = 0 ∨ F u.val = 0 → b ≤ g u.val + h u.val)
    (lead : ∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ F u.val = 0 → 0 ≤ g u.val)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  by_contra! hj
  refine mom.two_layer_obstruction hg hh order budget hb
    (fun i hi => sum _ (mul_eq_zero.mp (outer i hi))) ?_
  intro i hi
  have zero : (xy * F) (y i).val = 0 := congrArg Prod.fst (hj i hi)
  exact ⟨lead _ (singular_site hF i (hj i hi)), sum _ (mul_eq_zero.mp zero)⟩

/-- The degree budget pays for the separator only. Neither the degree nor
the vanishing multiplicities of the additional factor enter the bound. -/
theorem detection [Fintype ι] [Fintype κ] (mom : TwoRadius x y w v r D) (budget : 6 ≤ D)
    (hF : F ∈ space Ambient n) (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ 1/10)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  refine detect_pair mom leading_layer trailing_layer (by decide) (by omega)
    (show (0:ℝ) < 1/8 by norm_num) hF
    (fun u h => outer_bound u (h.imp_right (strip u))) ?_ outer
  rintro u (pole | hz)
  · unfold leading P₄
    rw [show u.val 2 ^ 4 = (u.val 2 ^ 2)^2 by ring, pole]
    norm_num
  · exact (by norm_num : (0:ℝ) ≤ 133/160).trans (strip_leading _ (strip _ hz))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
