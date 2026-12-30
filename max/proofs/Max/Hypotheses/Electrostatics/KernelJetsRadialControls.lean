import Max.Hypotheses.Electrostatics.KernelJetsHalfBounds
import Max.Hypotheses.Electrostatics.KernelJetsRadialBounds
import Max.Hypotheses.Electrostatics.KernelJetsTripleSharp

/-! # Scope of fixed-radius separation -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open JetControl Cubic
set_option autoImplicit false
noncomputable section

/-- Excluding every controlled triple still permits separation at every radius. -/
theorem beyond_prefixes :
    (¬ ∃ i j k, i ≤ j ∧ j ≤ k ∧ StripTriple i j k (1/5)) ∧
    ∀ q : ℝ, 0 < q → q ≤ 1 → (Radial.profile q).Separates q (1/5) := by
  refine ⟨mt triple_threshold.mp (by linarith [tripleThreshold_bounds.2]), ?_⟩
  intro q hq hq' t a ht ht' lo hi
  have wide : (1:ℝ)/5 ≤ 1/5 + q/1000 := by linarith
  exact ⟨fun site => Radial.outer hq hq' ht ht' lo hi (site.imp_right (·.trans wide)),
    fun site => Radial.inner hq hq' ht ht' lo hi (site.imp_right (·.trans wide))⟩

namespace Half

/-- At a smaller physical radius the same inner pole changes sign. -/
theorem wrong_radius : profile.value (1/4) 1 0 = 13/32 ∧ profile.value (1/16) 1 0 < 0 := by
  norm_num [profile, OcticProfile.value, P₂, symFour, symSix, symEight, P₈]

/-- Increasing just the order-eight coefficient passes every outer axis
and diagonal and the entire inner test, yet fails inside the equator. -/
theorem longitude_failure :
    ∃ c : OcticProfile,
      (∀ t a : ℝ, a^2 = (1-t)^4 → 0 ≤ t → t ≤ 1 → a = (1-t)^2 ∨ t ≤ 1/4 →
        0 < c.value 1 t a) ∧
      (∀ t a : ℝ, 0 ≤ t → t ≤ 1 → -(1-t)^2 ≤ a → a ≤ (1-t)^2 →
        t = 1 ∨ t ≤ 1/4 → 0 < c.value (1/4) t a) ∧
      ∃ u : UnitNode Ambient, u.val 2 ^ 2 = 0 ∧ c.value 1 0 (R u.val) < 0 := by
  let c := { profile with eightEight := 17 }
  have changeJ (p t a : ℝ) :
      c.value p t a = profile.value p t a + p^4 * (2*a^2 - (1-t)^4) := by
    unfold c OcticProfile.value profile symEight
    ring
  refine ⟨c, ?_, ?_, ?_⟩
  · intro t a axis ht ht' site
    have bounds : |a| = (1-t)^2 := by
      apply (sq_eq_sq₀ (abs_nonneg _) (sq_nonneg _)).mp
      rw [sq_abs, axis]
      ring
    obtain ⟨lo,hi⟩ := abs_le.mp bounds.le
    rw [changeJ, axis]
    linarith only [outer ht ht' lo hi site, show 0 ≤ (1-t)^4 by positivity]
  · intro t a ht ht' lo hi site
    have small : (1-t)^4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [changeJ]
    linarith only [inner ht ht' lo hi site, small, sq_nonneg a]
  · obtain ⟨u,hz,hr,-⟩ := exists_longitude (t := 0) (q := 1/5)
      le_rfl zero_le_one (by norm_num) (by norm_num)
    refine ⟨u,hz,?_⟩
    rw [hr]
    norm_num [c, profile, OcticProfile.value, longitude, P₂, symFour, symSix, symEight, P₈]

end Half
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
